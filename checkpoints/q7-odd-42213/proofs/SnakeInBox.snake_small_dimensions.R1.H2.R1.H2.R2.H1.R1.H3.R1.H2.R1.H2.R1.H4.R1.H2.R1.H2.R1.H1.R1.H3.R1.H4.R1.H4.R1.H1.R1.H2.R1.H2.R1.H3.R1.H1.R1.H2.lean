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
private def s2740116 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469269532) (lf 155653) (lf 155653)) (lf 7315234853) (lf 963883583311200390) (lf 62129722662989)) (node (node (lf 783713206245908614) (lf 98967321215016) (lf 783713206245908614) (lf 783713206245908614)) (lf 3557187603) (lf 132506252353741) (lf 1007735)) (node (node (lf 981886983952629915) (lf 1597547) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325083) (lf 16980353243) (lf 17114816699)) (node (lf 6641602578041397330052) (lf 140200686117047) (lf 4280131071041755430948) (lf 3211543))) (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 1053962173398220994) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 4279914871868140847124) (lf 16443482309) (lf 2023635)) (node (node (lf 1302559) (lf 17046683720) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 69825498701903) (lf 9445872513899808129212)) (node (lf 127005875314855) (lf 35738356260913) (lf 4353927054535982366758) (lf 3195179))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 14832738445) (lf 140203907735759)) (node (node (lf 1286293) (lf 117659958689846) (lf 1286293) (lf 1286293)) (lf 855785096552530086) (lf 122060220809414) (lf 16980549861)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 140202833862863) (lf 9445881521099734106302)) (node (lf 3837174995301750325256) (lf 141300197695665) (lf 62129454243881) (lf 3227987))) (node (node (node (lf 9731907717) (lf 14362632278) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 16040845519) (lf 132507192107217)) (node (node (lf 1507476) (lf 12885778496) (lf 1507476) (lf 1507476)) (lf 4362543145) (lf 14832853147) (lf 17114783975)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 35738356146207) (lf 436900847076114464) (lf 1157564759124213952)) (node (lf 10994736881380318609442) (lf 55530505183301) (lf 132506789388457) (lf 85771570872336)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 3837283095438648967176) (lf 68726792429645)) (node (node (lf 2951623176328392572936) (lf 13087604776) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550840499) (lf 1008921229322190992) (lf 1007699)) (node (node (lf 18143888236565) (lf 16912449603) (lf 18143888236565) (lf 18143888236565)) (lf 9224227824150620029082) (lf 15101304989) (lf 68727732019293)) (node (lf 1368103) (lf 105015911309471) (lf 130307766132933) (lf 3195163))) (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 6241755205) (lf 69826572574823)) (node (node (lf 945853788618653843) (lf 123157382692916) (lf 945853788618653843) (lf 945853788618653843)) (lf 9002857885867424759972) (lf 134155184259220) (lf 2056371)) (node (node (lf 52229017165847) (lf 14362173526) (lf 52229017165847) (lf 52229017165847)) (lf 68723570745373) (lf 69825364451359) (lf 69827243663455)) (node (lf 127005875298439) (lf 292768064666533936) (lf 131407143297191) (lf 3326251))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 6376005711) (lf 140203773452463)) (node (node (lf 99516339626117) (lf 12214689846) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974287311014) (lf 1108007568553951430) (lf 16443547829)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 139100905906333) (lf 122610245099679) (lf 9408965512754617893054)) (node (lf 101716705222821) (lf 1153027620231119024) (lf 7584161893) (lf 3318163))) (node (node (node (lf 9887797121271134789636) (lf 15302156388) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132504104607917) (lf 1712209) (lf 132507057660081)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 12953526455) (lf 16846119067) (lf 16577781943)) (node (lf 55528088969221) (lf 69823216705591) (lf 1153045214564942032) (lf 3195139)) (node (lf 1925293) (lf 15369543813) (lf 131957033566376) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 10469572636) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 1679555) (lf 139104396091621)) (node (node (lf 936845489248256140) (lf 125355600674856) (lf 936845489248256140) (lf 936845489248256140)) (lf 12550824083) (lf 1761491) (lf 4501537042519412064306)) (node (node (lf 51131384602653) (lf 14362001480) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 16980353229) (lf 563017031416119356)) (node (lf 56628540153895) (lf 140200551833775) (lf 9003074085041039229092) (lf 3178789))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 3984911095072614285324) (lf 69826438291535)) (node (node (lf 1243008891726479364) (lf 15772057652) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 9002857885867424645268) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 104464276209806) (lf 139652339056726) (lf 104464276209806) (lf 104464276209806)) (lf 103916399665309) (lf 69825364353055) (lf 572024230805094494)) (node (lf 8486322024707295297670) (lf 106115691421873) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 7449731087) (lf 9372022478413690945710)) (node (node (lf 30238650327059) (lf 139650191573046) (lf 30238650327059) (lf 30238650327059)) (lf 31339772813353) (lf 794697) (lf 974935)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 9298010295745849426076) (lf 140202699579551) (lf 141304358904033)) (node (lf 128104984289417) (lf 581699) (lf 7047258153) (lf 3178861))) (node (node (node (lf 112710479093893) (lf 1335403) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607889) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 68725718605853) (lf 8389615707)) (node (lf 99517413531813) (lf 69823216672799) (lf 6913040483) (lf 3293443)) (node (lf 1532067) (lf 56629748359175) (lf 876643) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 1794255) (lf 139104396091565)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 4279914871868140961828) (lf 14430134419) (lf 2007251)) (node (node (lf 846763051944411276) (lf 876616) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738221977629) (lf 1826911) (lf 139104127525053)) (node (lf 88859811084653856798556166) (lf 9371810785588751548590) (lf 61029942616103) (lf 3211559))) (node (node (node (lf 13221666949) (lf 125354929586206) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 14832738501) (lf 110621361574202983892762670)) (node (node (lf 10537312403) (lf 105565330604086) (lf 10537312403) (lf 10537312403)) (lf 4353710855362368126998) (lf 52232641372183) (lf 958517)) (node (node (lf 35736342749213) (lf 15772418144) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 123710025195679) (lf 572022031244836926)) (node (lf 26940786647049) (lf 141300197744817) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 1597603) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 14027448463) (lf 508967238281003088)) (node (node (lf 47832446984199) (lf 117660629778496) (lf 47832446984199) (lf 47832446984199)) (lf 3825655849) (lf 6376087635) (lf 8523800631)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 69823350956091) (lf 9371950412022486253726) (lf 141304224686273)) (node (lf 8560118005452542083208) (lf 1630403) (lf 7047028777) (lf 3342703))) (node (node (node (lf 96216999387271) (lf 16912449571) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497320592) (lf 62127843385361) (lf 9445818463007429755056)) (node (node (lf 120407194820755) (lf 15302418532) (lf 120407194820755) (lf 120407194820755)) (lf 4501284810151336230938) (lf 12839366271999406604316) (lf 17114833147)) (node (lf 125906229469349) (lf 106115691405471) (lf 1876069) (lf 3326217)) (node (lf 3288703013) (lf 127008023109831) (lf 1925347) (lf 131951059927056))))) (node (node (node (node (node (lf 286725) (lf 10940022812) (lf 286725) (lf 286725)) (lf 7315365933) (lf 1035941177349128326) (lf 62129722662957)) (node (node (lf 927837190414786694) (lf 100066832859176) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 123709085556881) (lf 974931)) (node (node (lf 981886983818403986) (lf 1925315) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845889723) (lf 14832853149) (lf 16846119099)) (node (lf 8412490009117514285188) (lf 106115691307167) (lf 4280113054993776934948) (lf 3227927))) (node (node (node (lf 1409392645) (lf 10603487262) (lf 1409392645) (lf 1409392645)) (lf 7449468967) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 14832672917) (lf 2023603)) (node (node (lf 18144022454295) (lf 123159664394326) (lf 18144022454295) (lf 18144022454295)) (lf 33538661785629) (lf 69825498701855) (lf 9335178535360133824700)) (node (lf 127004935774343) (lf 35738356260897) (lf 135805726957799) (lf 3244331))) (node (node (node (lf 2582715319200744800263) (lf 139648580960286) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 62126769446959) (lf 15906480269) (lf 140203907735727)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (lf 9076653869361651925158) (lf 135254830145746) (lf 2072821)) (node (node (lf 35736342732817) (lf 15772450916) (lf 35736342732817) (lf 35736342732817)) (lf 103915996946589) (lf 123710025097375) (lf 9445881521099733975230)) (node (lf 3837174995301750308872) (lf 9445602264933595545776) (lf 7047274569) (lf 3277139))) (node (node (node (lf 11342520453) (lf 15033172003) (lf 11342520453) (lf 11342520453)) (lf 106114751766697) (lf 14966972559) (lf 141303419363537)) (node (node (lf 12349243528) (lf 15772155968) (lf 12349243528) (lf 12349243528)) (lf 106115288719541) (lf 16846151899) (lf 17114783959)) (node (node (lf 29140078370853) (lf 139654083887216) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 1153045214564942032) (lf 1157564758318907584)) (node (lf 1433773) (lf 55530236715013) (lf 131957033582820) (lf 86871082516496)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 745551) (lf 68726792429613)) (node (node (lf 114908697059465) (lf 11274879016) (lf 114908697059465) (lf 114908697059465)) (lf 12148170899) (lf 1080978823360118928) (lf 1007667)) (node (node (lf 51129237069845) (lf 16913031292) (lf 51129237069845) (lf 51129237069845)) (lf 1548349) (lf 139103322218701) (lf 68727329366109)) (node (lf 30239724216359) (lf 140200551866551) (lf 128108474179749) (lf 3244315))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 7315497029) (lf 62129856897103)) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 9002857885867424759956) (lf 134154513055892) (lf 1859795)) (node (node (lf 52229017165839) (lf 15772336214) (lf 52229017165839) (lf 52229017165839)) (lf 106115557187765) (lf 69825364418639) (lf 69827243663423)) (node (lf 6715398561535624495238) (lf 292768064666533920) (lf 9076870068535266394310) (lf 3178801))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 7449747535) (lf 131407143362735)) (node (node (lf 10537312389) (lf 15772074038) (lf 10537312389) (lf 10537312389)) (lf 1107989974220161190) (lf 6510272585) (lf 2007221)) (node (node (lf 10625756950164884652048) (lf 15435915366) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7084401006900703232156) (lf 140202699612319) (lf 141304359002353)) (node (lf 97318121808009) (lf 1153027620096901296) (lf 62129454227529) (lf 3228003))) (node (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 62127843434569) (lf 141303419314353)) (node (node (lf 10404368998033204142098) (lf 589891) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639145) (lf 9224371956933029675162) (lf 16577650871)) (node (lf 55528894341157) (lf 69823216705567) (lf 140752589668560) (lf 3227907)) (node (lf 1433763) (lf 1026932878448541828) (lf 1925227) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 1794253) (lf 132507057823949)) (node (node (lf 936845489248256136) (lf 126455112319016) (lf 936845489248256136) (lf 936845489248256136)) (lf 6863008549520194945170) (lf 1794259) (lf 2023669)) (node (node (lf 33537050976269) (lf 15033172040) (lf 33537050976269) (lf 33537050976269)) (lf 68723570860085) (lf 14832738461) (lf 563017031415988284)) (node (lf 56627600613383) (lf 140200551833759) (lf 9003056068993060733092) (lf 3195173))) (node (node (node (lf 11074117765) (lf 10603790366) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 14027432133) (lf 69826438291503)) (node (node (lf 10537312403) (lf 131953475846196) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 6376054855) (lf 2007157)) (node (node (lf 122056462254222) (lf 125359358771296) (lf 122056462254222) (lf 122056462254222)) (lf 139100906021045) (lf 105784551419033653416149022) (lf 572024230805094462)) (node (lf 1384489) (lf 141300197744829) (lf 1908841) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 12886237248) (lf 40134925950983) (lf 40134925950983)) (lf 91880723694654925561987088) (lf 14027448519) (lf 1974385)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 1794139) (lf 974903)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 1564735) (lf 140202699514015) (lf 141304358904001)) (node (lf 6789194545579406164104) (lf 680003) (lf 57731139051561) (lf 3309933))) (node (node (node (lf 918828891648401540) (lf 1925283) (lf 918828891648401540) (lf 918828891648401540)) (lf 7084346957107568115856) (lf 53331750395921) (lf 8892402629997261095088)) (node (node (lf 120407194837147) (lf 15033172035) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992488) (lf 68725987057741) (lf 8389615675)) (node (lf 95119098552453) (lf 69823216607263) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 1925307) (lf 56630687948871) (lf 1007723) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 15771861020) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 1925327) (lf 132507057627309)) (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (lf 4279914871868140961812) (lf 14698569875) (lf 2007219)) (node (node (lf 990878240020267148) (lf 1925192) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723839311925) (lf 69825498701915) (lf 9445872513900345131228)) (node (lf 100617059377319) (lf 9371810785588751483038) (lf 4353927054535982596166) (lf 3227943))) (node (node (node (lf 13221798021) (lf 126454441230366) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 15906480325) (lf 140203907735783)) (node (node (lf 12147925139) (lf 12214362166) (lf 12147925139) (lf 12147925139)) (lf 4353683833214512447510) (lf 4353854987594686316566) (lf 8389566565)) (node (node (lf 53328528793629) (lf 131956428636256) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 123710025162959) (lf 141304358756543)) (node (lf 2066251531580122365960) (lf 106115557171377) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 9740205138888510980100) (lf 589859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030849705) (lf 14966972615) (lf 508967238281003056)) (node (node (lf 10256777031044682629126) (lf 123158187999296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737953542185) (lf 8255168603) (lf 7986798679)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 35738356211759) (lf 1843297) (lf 141304224555201)) (node (lf 8560118009301034123400) (lf 1728707) (lf 132506789404901) (lf 3252619))) (node (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 62128917192721) (lf 1007733)) (node (node (lf 120409073901723) (lf 15435874371) (lf 120409073901723) (lf 120409073901723)) (lf 12819341499) (lf 15101305051) (lf 16980599003)) (node (lf 125905424130181) (lf 140200686117051) (lf 59930162520101) (lf 3178765)) (node (lf 4094042157) (lf 118211393151111) (lf 2056427) (lf 138548129792016))))) (node (node (node (node (node (lf 155655) (lf 92369446043676) (lf 155655) (lf 155655)) (lf 11879686309) (lf 5436416071) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 105564391079976) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 132506252353681) (lf 974899)) (node (node (lf 981886983952621714) (lf 16107044931) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824091) (lf 15101305037) (lf 9372081034554964132026)) (node (lf 8412526037914533249156) (lf 140200686117039) (lf 4280131071041755185188) (lf 3277079))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 12080185396) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 134155184259268) (lf 2056419)) (node (node (lf 34636831121435) (lf 125358687682646) (lf 34636831121435) (lf 34636831121435)) (lf 68723570810925) (lf 69825364451415) (lf 9445872510601273245884)) (node (lf 127005875364007) (lf 35738356162593) (lf 131407277777095) (lf 3260715))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 1695823) (lf 132507191861423)) (node (node (lf 1220741) (lf 125356540198966) (lf 1220741) (lf 1220741)) (lf 1107989974287311026) (lf 135254360342726) (lf 16980549813)) (node (node (lf 53328528777233) (lf 131956697071716) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971885) (lf 140202833862815) (lf 9445881521099197104318)) (node (lf 101716705222823) (lf 1153027620231151800) (lf 7047274537) (lf 3178845))) (node (node (node (lf 11342585993) (lf 15033720928) (lf 11342585993) (lf 11342585993)) (lf 132503030833321) (lf 16040714383) (lf 141303419347177)) (node (node (lf 1507464) (lf 131954281152576) (lf 1507464) (lf 1507464)) (lf 12416639157) (lf 14967070875) (lf 17114783927)) (node (node (lf 29139809902597) (lf 139654889193596) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956063) (lf 123709958095056) (lf 3162371)) (node (lf 1417379) (lf 15369609413) (lf 128108541542568) (lf 9663963152)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 12175328519692063703106) (lf 110016382146554406048989228)) (node (node (lf 792713258540826760) (lf 117659019165736) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550856883) (lf 1728595) (lf 811059)) (node (node (lf 51129505521685) (lf 17046683715) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026805) (lf 123709890863261) (lf 68726792364093)) (node (lf 56628003282983) (lf 140200551866527) (lf 130307497435301) (lf 3211553))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 7315628109) (lf 69826572574799)) (node (node (lf 29139004465171) (lf 126455917625396) (lf 29139004465171) (lf 29139004465171)) (lf 9002839869819446395028) (lf 1098999269451923604) (lf 1859763)) (node (node (lf 3468267126628559306766) (lf 131955757547606) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 106115557187741) (lf 52232641437727) (lf 69826975227999)) (node (lf 8486322024707362447522) (lf 292768064398032928) (lf 9076870068535266394278) (lf 3211569))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 12147990677) (lf 131953610063926) (lf 12147990677) (lf 12147990677)) (lf 1515577) (lf 794711) (lf 1040503)) (node (node (lf 10625756967207516225564) (lf 15772467302) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9298023808194401697964) (lf 140202699579599) (lf 141304359002337)) (node (lf 128104984289445) (lf 1597507) (lf 62129454227497) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 62128917192783) (lf 132506789224625)) (node (node (lf 10404369013426366930962) (lf 1597512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953526453) (lf 1810525) (lf 2056315)) (node (lf 55528894275589) (lf 34638307647519) (lf 140752589652176) (lf 3252619)) (node (lf 1532079) (lf 1630279) (lf 893035) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 1925325) (lf 132507057823917)) (node (node (lf 936845489248239752) (lf 15771959336) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 1728659) (lf 2056437)) (node (node (lf 103914386186389) (lf 15301640264) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860061) (lf 16980353181) (lf 563017030879117372)) (node (lf 56628540203047) (lf 140200551768223) (lf 9003074083391570215076) (lf 3227941))) (node (node (node (lf 13221601413) (lf 117658348077086) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 2287648496959042666518) (lf 6376054807) (lf 1024117)) (node (node (lf 122058542669978) (lf 126458870415456) (lf 122058542669978) (lf 122058542669978)) (lf 139100906021021) (lf 123710025195735) (lf 572024230804963390)) (node (lf 26940786663461) (lf 106115691389105) (lf 62129454243941) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 1597475) (lf 22541129293829) (lf 22541129293829)) (lf 91882494582086001678942224) (lf 14966989007) (lf 62129856946257)) (node (node (lf 30238650327047) (lf 13087801408) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558569) (lf 6376104027) (lf 8523800679)) (node (node (lf 417827) (lf 16107044971) (lf 417827) (lf 417827)) (lf 35738356244535) (lf 8265145767599913156766) (lf 141304358772929)) (node (lf 8560118009301034123428) (lf 811075) (lf 7584161865) (lf 3211631))) (node (node (node (lf 918828892453707908) (lf 16107044899) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320616) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 68725987057693) (lf 8523833435)) (node (lf 125905692598437) (lf 96114251522628260181950494) (lf 15504023779) (lf 3326211)) (node (lf 1053944579064430754) (lf 56630151012359) (lf 1941739) (lf 126453501706256)))) (node (node (node (node (lf 873787397950718084) (lf 131951865233436) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719375) (lf 1794243) (lf 139104127590605)) (node (node (lf 5570207763) (lf 100067638165556) (lf 5570207763) (lf 5570207763)) (lf 4279896855820162596884) (lf 14832787653) (lf 2056439)) (node (node (lf 990895282651873428) (lf 16107044936) (lf 990895282651873428) (lf 990895282651873428)) (lf 35738221912093) (lf 69825498701911) (lf 9445872513900345131196)) (node (lf 127005338443943) (lf 9371806279240076607646) (lf 4353927054535982596134) (lf 3309863))) (node (node (node (lf 1105927) (lf 15771877406) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 13758931085) (lf 132507192058063)) (node (node (lf 10537312389) (lf 13087719478) (lf 10537312389) (lf 10537312389)) (lf 4353710855362368028694) (lf 135804653068487) (lf 8389566517)) (node (node (lf 35736342749201) (lf 138553498501216) (lf 35736342749201) (lf 35736342749201)) (lf 106115557073053) (lf 140202833862871) (lf 140204578824383)) (node (lf 3837174995301750325284) (lf 141300197728441) (lf 7584161895) (lf 3293515))) (node (node (node (lf 9731907719) (lf 1335368) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 16040714439) (lf 508967238012370992)) (node (node (lf 12349243528) (lf 125357211287616) (lf 12349243528) (lf 12349243528)) (lf 4362543157) (lf 6376087579) (lf 7986798647)) (node (node (lf 1466531) (lf 17046683755) (lf 1466531) (lf 1466531)) (lf 35738356211743) (lf 53332690051153) (lf 141303419248833)) (node (lf 8560118009301034107016) (lf 1859779) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 113810124972175) (lf 17046683683) (lf 113810124972175) (lf 113810124972175)) (lf 3691421747) (lf 132506252353743) (lf 958563)) (node (node (lf 837756402579759250) (lf 15436636262) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107379) (lf 139103322218715) (lf 16980598971)) (node (lf 125906229502117) (lf 106115691372719) (lf 59930162274341) (lf 3178773)) (node (lf 7315267629) (lf 127007486173319) (lf 1941613) (lf 139647641436176))))) (node (node (node (node (node (lf 286727) (lf 98966515908636) (lf 286727) (lf 286727)) (lf 12685025453) (lf 4899528713) (lf 68727060930605)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 1080987069898670284) (lf 1007715)) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 16980386013) (lf 2072701)) (node (lf 8412526040113556504708) (lf 140200686117023) (lf 125909316706469) (lf 3293463))) (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 7315529805) (lf 1957999)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 6936804533563976614036) (lf 120960373522580) (lf 2056403)) (node (node (lf 52229017165851) (lf 126458199326806) (lf 52229017165851) (lf 52229017165851)) (lf 68723570810909) (lf 52232909938719) (lf 2089087)) (node (lf 127005338427527) (lf 35738221944865) (lf 128108608413863) (lf 3309867))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 5436465223) (lf 140203773452495)) (node (node (lf 1482901) (lf 126456051843126) (lf 1482901) (lf 1482901)) (lf 1107986675685277862) (lf 135254830145734) (lf 2007269)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 140202699612375) (lf 9445881518900173848766)) (node (lf 97318121824393) (lf 1153027620231151792) (lf 57731273269289) (lf 3211615))) (node (node (node (lf 756683911430455428) (lf 15301640227) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751766673) (lf 8781650092566125265038) (lf 141303419347121)) (node (node (lf 12349243528) (lf 138551351017536) (lf 12349243528) (lf 12349243528)) (lf 106115288719529) (lf 14698569883) (lf 16577781975)) (node (lf 55528894308389) (lf 34638576148511) (lf 140752589668572) (lf 3187075)) (node (lf 1532077) (lf 13758931077) (lf 131957033582760) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 1695949) (lf 110016824868412175078228012)) (node (node (lf 936828446616682632) (lf 123156577386536) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282388627) (lf 12470404365078690807826) (lf 679987)) (node (node (lf 33537319477261) (lf 17047249022) (lf 33537319477261) (lf 33537319477261)) (lf 68723839311931) (lf 139103322218653) (lf 563017031416119388)) (node (lf 30239321546759) (lf 105015642808479) (lf 9003074085041039229124) (lf 3293473))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 7315496973) (lf 69826572574767)) (node (node (lf 29139004465157) (lf 12080472116) (lf 29139004465157) (lf 29139004465157)) (lf 9002857884217955877012) (lf 134155184144532) (lf 1728691)) (node (node (lf 122608365592731) (lf 138552827412566) (lf 122608365592731) (lf 122608365592731)) (lf 139101174472891) (lf 69825364418591) (lf 69826438225983)) (node (lf 8486285992611741450374) (lf 292766964886405152) (lf 9076843046387410583718) (lf 3277119))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 12147925125) (lf 138550679928886) (lf 12147925125) (lf 12147925125)) (lf 35737953558581) (lf 712777) (lf 974951)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 122609976598687) (lf 141304359002305)) (node (lf 128105521225897) (lf 565315) (lf 7047258185) (lf 3342691))) (node (node (node (lf 112711552868493) (lf 1925155) (lf 112711552868493) (lf 112711552868493)) (lf 132503030800529) (lf 62127843418185) (lf 9445818464107210014928)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 12416622761) (lf 68725987057755) (lf 8523849851)) (node (lf 88255274378863047984037892) (lf 69823216672815) (lf 1859683) (lf 3260675)) (node (lf 1925295) (lf 56630687899719) (lf 909419) (lf 9664266256)))) (node (node (node (node (lf 1597575) (lf 125354795368476) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 1695939) (lf 139104396091597)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 2213861519564692815892) (lf 14698602707) (lf 2007267)) (node (node (lf 103914386186381) (lf 15435874376) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977645) (lf 9298167940976811278492) (lf 563013732344234044)) (node (lf 56628540137479) (lf 7084410014100092207262) (lf 1892455) (lf 3309861))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 15906513101) (lf 110621361578709332567638062)) (node (node (lf 1220755) (lf 139650057355316) (lf 1220755) (lf 1220755)) (lf 4353710855362368127014) (lf 52232641470487) (lf 958565)) (node (node (lf 122058542669966) (lf 15033262176) (lf 122058542669966) (lf 122058542669966)) (lf 106115557138605) (lf 140202833862875) (lf 572024230268092478)) (node (lf 22542605918217) (lf 141300197744825) (lf 7047274597) (lf 3195211))) (node (node (node (lf 40134925950981) (lf 1335363) (lf 40134925950981) (lf 40134925950981)) (lf 91882494649641645491191824) (lf 16040730831) (lf 62129856946225)) (node (node (lf 47832447049751) (lf 12885491776) (lf 47832447049751) (lf 47832447049751)) (lf 4362543159) (lf 6241869907) (lf 8523800663)) (node (node (lf 811043) (lf 16108052592) (lf 811043) (lf 811043)) (lf 35738356244511) (lf 9371954918371161129118) (lf 141304224686305)) (node (lf 8560081976655523119240) (lf 1614019) (lf 7584161833) (lf 3285391))) (node (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (lf 8855234388183685070992) (lf 53331750363153) (lf 9445818464106941382832)) (node (node (lf 102815008776339) (lf 15301640259) (lf 102815008776339) (lf 102815008776339)) (lf 4228358203) (lf 68725718491165) (lf 8523833403)) (node (lf 99517145063557) (lf 106115691405495) (lf 8634112179769926238370) (lf 3350935)) (node (lf 1417261) (lf 98531217785703672605851654) (lf 1958123) (lf 15771762704)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1925339) (lf 139104127590573)) (node (node (lf 5570224147) (lf 105565196386356) (lf 5570224147) (lf 5570224147)) (lf 4279914870218672078868) (lf 14161584277) (lf 2023651)) (node (node (lf 990895282651824268) (lf 16912449608) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723839311917) (lf 53332690001951) (lf 9445872513900345000124)) (node (lf 100616656707719) (lf 1581121) (lf 4353900032388126785574) (lf 3162411))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 15906611405) (lf 132507192058031)) (node (node (lf 12147990677) (lf 12214403126) (lf 12147990677) (lf 12147990677)) (lf 105015777091751) (lf 1108007568553951430) (lf 7852564533)) (node (node (lf 53328528793617) (lf 139653010145376) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472877) (lf 123710025162911) (lf 9445881521099734106334)) (node (lf 3837174991453258285064) (lf 141300197728433) (lf 62129454243913) (lf 3342667))) (node (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 13893165199) (lf 508966138500743216)) (node (node (lf 1212552) (lf 126456722931776) (lf 1212552) (lf 1212552)) (lf 3825639465) (lf 14967087323) (lf 7986667575)) (node (node (lf 1859747) (lf 17047576702) (lf 1859747) (lf 1859747)) (lf 69823350956087) (lf 53332690051105) (lf 1157564759124345024)) (node (lf 385059) (lf 1613893) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 113810124955783) (lf 17046986878) (lf 113810124955783) (lf 113810124955783)) (lf 3959857203) (lf 123709085573265) (lf 958515)) (node (node (lf 981871590655615122) (lf 1925187) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107355) (lf 123709890977949) (lf 17114816731)) (node (lf 125906229436549) (lf 106115691372703) (lf 4280131071041755430980) (lf 3293461)) (node (lf 4094009381) (lf 127008023044231) (lf 68727060930661) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259e09c835d0755 0x25a602e80610039 0xb0616086a30591 0xa9e153869b0561) (w 0x1cd2158c2870589 0x1b641b882c98dde 0x82c106811892d7 0xdec1c281f492db)) (q (w 0x1a0c344873486f7 0x25c63aa856c92df 0x1c824b9c43d00e5 0x12fa390c7250d2a) (w 0xaea392c6e30a9a 0x25aa4bac59f0d1a 0x62c15b49778a46 0x1e8c0b781e106de))) (q (q (w 0x1dac3b3876d0f22 0x25e636c80090eca 0x25ee35186ad0b59 0x1cfa4bec6290e65) (w 0xfaa4bfc6a10d4e 0x129425486110072 0x124c36186fb0e36 0x47c17f81049303)) (q (w 0x1a6425349838236 0x1a9c25444a7895e 0x2616361871b095f 0x35c4c3c27d0571) (w 0x1b0c37c871a9313 0x263637184c29317 0x131a4c7c6ef0e25 0x40a260c4c10d42)))) (q (q (q (w 0x22aa4c8c28f051a 0x264e45988b50c22 0x22124cac69d0e35 0x7d24cbc2ef05da) (w 0x166a1bcc3790706 0x1d3c38f49998ae2 0x31c254499b8df2 0x2374308898a933b)) (q (w 0x267e47388e911ca 0x1c7a3dbc7df0f6d 0x1d542b349a18df2 0x7d24d2c5451347) (w 0x15444c649a7872a 0x19724d5c4911353 0xe4c16049ad8b7a 0x1b941c982c4935f))) (q (q (w 0x221417588b89363 0xba417888829367 0xb4c14e49b39366 0x26de37582c4936b) (w 0x130a4dcc6ef0e61 0x1bbc39949bb8a7e 0x26fe37c871c937b 0x7d24cec6cb1339)) (q (w 0x5640b881791286 0x27061af873482e3 0x1e224d0c74d1341 0x1b3439947898fbe) (w 0x271606388069387 0x7d23c0c78101b5 0x9f44da49c784c6 0x88415b49b58d72))))) (q (q (q (q (w 0x19fc14b4221844a 0x31c44042258542 0xa8606388a4852f 0x1e1a33fc6110e41) (w 0xbc444047738ee6 0x22da3c3c997113e 0x1b3439a4997818e 0x272e37687349393)) (q (w 0x10343d387c90f79 0x67c16349cd83c2 0x274619d871e939f 0x1ea60f087770f51) (w 0xb124e9c4910951 0x67c16049d58dca 0x276614782c493af 0x7d24edc68d0b05))) (q (q (w 0x1f6c3c149dd8dfa 0x271606089c48f07 0x277e28a86c30951 0x278644082eb1139) (w 0x278417782e51105 0x278e10281f493c3 0xeb24f2c6170e41 0xe2c0fa49e786be)) (q (w 0x27a62b885828717 0x27ae0ac815b03b1 0x13024f6c5fd0e41 0x1bd439a49ef8a7e) (w 0x1a8435782c693e3 0x27d637d84ea93e7 0xb1a4fbc50b0ac5 0x1e9c0f049f98dca)))) (q (q (q (w 0x1b0c28389a08f4f 0x27f62a2856a93f7 0xe724ffc6290e71 0x1082500c2fb0462) (w 0x15b422d84df0872 0x18a42cd4a038ad6 0x39a503c571140b 0x20c400e4a09817e)) (q (w 0x1bac1634831904a 0x282e0ad815d109e 0x283627a83270e25 0x1c4a507c1670449) (w 0xd7c15b4a1189da 0x1c0c3584a138db2 0x10343db87d48e07 0xeb250bc635142b))) (q (q (w 0x1be439f4a1986ca 0x1e8c3ed876a9437 0xd140fa4a1d8012 0xc8438943338666) (w 0x288613e8298943f 0xada511c6870b01 0x289e1678a2584fa 0xd240fa4a298db2)) (q (w 0xc041cc4349866a 0x1dd2515c1370266 0xa2c05447758eee 0xe2410581f48eef) (w 0xa1c15882ad0556 0x28be14686b0945b 0x1734518c1670379 0x28ce14681f48b9b)))))) (q (q (q (q (q (w 0x28a251ac6ef0e1d 0xdc439a4a2986be 0x28e61bb83c4946f 0x28ee46285ff1199) (w 0x19c4229861b0841 0x19ba51ec3d90cee 0x262251fc6770412 0x28fc31249898dbe)) (q (w 0x1c040fa46258cde 0x290e30387109483 0x22522c6570e21 0x19ba3b5c76d0ed6) (w 0x17fc48e44898912 0x10ac387476d922a 0x69451982c4948f 0xa1c1544a4982b6))) (q (q (w 0x29360ce81f49497 0x78250eca1d03c1 0x1a3415b47a38f46 0x2946343857e949f) (w 0x7d23dcc7b90819 0xcc40fa432b8656 0x9342e643318686 0x294e10582aa8b9b)) (q (w 0x295623a847b0fdd 0x1cd252bc61f0b21 0x1d940044a598d16 0x17ec52047658ece) (w 0x1b7c1ae82bc8ecf 0x296e37c87409483 0xad615e86850569 0x12a215ec27d0575)))) (q (q (q (w 0x164a52ec0ab09da 0xdc441f4a5f87d2 0x1aec2ff870e94c3 0x29961c9874894c7) (w 0x299e0b385d3037d 0x472534c5190985 0x1ac0484a6b81de 0x29be345871294db)) (q (w 0x99c0484a718536 0x29d61f484a694e7 0xa3c05c80ef0151 0xe343a44a77892a) (w 0x270636c89c094f3 0x47253dc5150951 0xd7451340f381e6 0x29fe24884c294fb))) (q (q (w 0x1ac2540c4ed0e1d 0x1c42182c307060a 0x1f1a183c607064a 0xd323dbc40d0f6e) (w 0x1c0453c47c785fe 0x29e612583ae8e03 0xcaa541c3271015 0x14fc2b2432b866e)) (q (w 0x2a1e1ef84a6950b 0x12aa544c4530ac9 0xd9439a4a8b8922 0x1a342c04a8d8a5e) (w 0x19c2548c29d151f 0x212549c677086e 0x18a43984a958466 0x78c0f3839a952f))))) (q (q (q (q (w 0x8bc10382769533 0x12fa54dc3c9078a 0x18a432e4a9d8a76 0x2a8624c84c4953f) (w 0x14f43a14aa38dd6 0xcaa552c6eb0702 0x7d2553c33b12b6 0x1672196c32d067a)) (q (w 0x13c163433d8ae2 0x2aae22e864e9553 0x2ab631886331399 0xa7a557c5750b59) (w 0x11c072429f864e 0x2ace314859c9563 0x30c073802f0559 0x2ade297896a956b))) (q (q (w 0xcb255cc25f0791 0x2aee1e483cb06fa 0x97c0fa832d1471 0x166a55ecabb04d2) (w 0x11f42b54abf8d0e 0x2b0e29f856a9583 0x2b1623e853b0ad5 0x13fe29a84ff0acd)) (q (w 0xb22563c5ff0e21 0xb40334ac986a6 0x39407082c7008e 0x2b3601680e09597) (w 0x13b42534acf81ca 0x2b4e11583c895a3 0xddc1be826903e9 0x167a56ac3c50796)))) (q (q (q (w 0x2b662b88ad787de 0x19c256dc6b5131d 0x13b456d4add8eba 0x2b861bb81f495bf) (w 0xb22184c0f10611 0xe041614ae38d9a 0x1a642614ae58dca 0x2ba635384c295cf)) (q (w 0x131c0528aa90039 0x1d5455244c78986 0x2bae37482b0954b 0x2bb62ec85c5122d) (w 0x19a577c2cd01c1 0x2bba578c0750122 0x184438e4aef818e 0x2bd638e895a95e7))) (q (q (w 0x232a4ffc6cd13fd 0x8b44f14af785b2 0x2be602485ae93c7 0x12aa57dc0c701c1) (w 0x14645714afd818e 0x2c0631489b895ff 0x2c0e34b86ad0559 0x2bf2582c6e70b61)) (q (w 0x15b2583c6cb0922 0x1dd40044b09886e 0x2c2e37085ac8eeb 0x15d42ed86e70b5d) (w 0x2c3e12f832a961b 0xb0a588c4790cbd 0x20f2569c37d15a6 0xdfc589cae30a5e))))))) (q (q (q (q (q (q (w 0x6a41634b1586a6 0xf241be832a962f 0xbec1cd4b198796 0xe2e1c8838a9637) (w 0x2c76364817f0559 0xa1c1588231058d 0x2a7e23c8a9e963f 0xac61588b1f1635)) (q (w 0x2632529ca530559 0x18a432d4b1b8a7a 0xb8416c88b89643 0x2c96190898e9647) (w 0x47a593c22b0581 0x1bbc54640338066 0x28b41584a8d8dae 0xac614382ab163e))) (q (q (w 0xb22516c6db15b1 0x1d9c3a04ad98a5e 0x2cae05286b09653 0x282a596c3790791) (w 0x31c1564b2f8566 0x2cc6365815902ba 0xf22599c5070951 0x7d4593c37d164e)) (q (w 0xb343ad833f065e 0xb7c45882e1113e 0x14642b34b3595de 0x2ce62768ae3166f) (w 0x11c1608adb06a6 0x39456780b7003a 0x7259dc8a301c2 0xb0405b8b3d808e)))) (q (q (q (w 0x2cfe07080e5159e 0x228c59d88b70702 0xecc59f4b3b8616 0xb8444f82cd1676) (w 0x2bbc59a88b51146 0xcbc0fa43b385be 0xe041624b35867e 0x1314024801c9677)) (q (w 0x2cfe37586af051e 0x1a6c38e8ae31169 0x99c1048acb0d52 0x22dc41481f50a5e) (w 0xe041bf837706fa 0x6cc1e583c506a6 0x22c4170889f059a 0x2b2e1d98aef05be))) (q (q (w 0xdfc571852f1051 0x2b3c59e4b4186a6 0x133c4524b3d81ca 0x2cf45a082c09687) (w 0x22d445b80e1016e 0xb34565875b0eaa 0xb7c45182e1113e 0x82438e4acb95de)) (q (w 0xdf45a081f5116a 0x22c41e583c506ee 0x1b9445b869d0d26 0xa841278a9e967b) (w 0x39405b89690fd2 0x2cf43ae88b301c2 0x1ba445b88ad0b8a 0x227c1668acb0dca))))) (q (q (q (q (w 0x2bbc16f88a305c2 0x120c53943b38766 0x108454a806700de 0x11c29a853b03ea) (w 0x131c1bf837706fa 0x2b3c59f82c5058e 0x229c37580e101ca 0x227c45188b10766)) (q (w 0xb340d982df05c2 0x7b41a843b395de 0x15d42d544c783c6 0x29ce01884aa92d3) (w 0x1a4c565c0c501ce 0xb6444e4b3d8d42 0x162438d4b3f85be 0x2bbc1d98b3e9683))) (q (q (w 0xecc16f884a8767 0xc8440443b395de 0x190c3b34aef919e 0x20625a2c7470e86) (w 0x20425a3c9510642 0x24725a4c91f0642 0x26c25a5c5d90bae 0x269c5a24b4d850e)) (q (w 0x269e370863b0e02 0x2c3e58c8b0f15a9 0xcde19b82690795 0x1d163a2869d0e8d) (w 0x2a523a3c03512e5 0x56c0d649738096 0xa4e0ae8292835b 0x1942382c5fb0e09)))) (q (q (q (w 0x17dc32646518bee 0x100e1ec84028c9b 0x10022bbc3dd0aed 0xf5c1f5440187b2) (w 0x6ae0ad81aa87d7 0x6ba0d8c15b0361 0x17dc32741af82b6 0x18862fa86208c9f)) (q (w 0x60a311c5f50c45 0x5640c0418382b2 0x6160ac81848303 0x2d320c3c159030d) (w 0x5644f14a9585ca 0x2aae2fb8aaa93c7 0x1832307c5ed0c1d 0x54c0cc460d8bda))) (q (q (w 0x123e1e9848e8333 0x18da1fbc3d107ed 0x17bc31c46378bde 0x18d62f786348c73) (w 0x5ba2b9c5f10ae5 0x1b0452b416f82a2 0x297e3638a5e94af 0x28b257ec6cb15f9)) (q (w 0x1b544be45b98b72 0x173616d85cc945b 0x280a520c0d71481 0x1ba45244a0387ae) (w 0x28f60f48a3c9493 0x283a4c0c41d1301 0x1b6439a4b1985b6 0x2ab62f78aac968b)))))) (q (q (q (q (q (w 0x25e22dfc5bf153d 0x1dc4004497982a2 0x1da63b480088ee3 0x782004c76f0011) (w 0x1e840f0476f8f3e 0x7863d281e08f3f 0x10323d0c7b50819 0x1ef420647a58f76)) (q (w 0x10363df840c8f6b 0x123a3ddc7c1091d 0x1f2c2b9448f8f86 0x1efe3e785728f7b) (w 0x1dba2b9c7cd0ae5 0x1f743d0476f8fba 0x1e4e3ef87928f43 0x1e7a3b4c7df0ed1))) (q (q (w 0x1f6c3ca479f8fbe 0x1e6e3ed879a8f2b 0x1ef23ddc7db0f75 0x1f5c00447bd8fb6) (w 0x7863eb81e08013 0x1dfa3d2c7d70f49 0x1f243c7477f8f92 0x1dc63e487708f1f)) (q (w 0x1de23dac7c90f69 0x240c00e47798f62 0x105e20b801c8f63 0x721edc3db0039) (w 0x215400e43d787ae 0x1f0e480801c8f83 0x721e6c3cd0039 0xf7400e43d987b2)))) (q (q (q (w 0x1046208801c87bb 0x7220ec41d0039 0x23e400e47c99112 0x1f36476801c8f97) (w 0x723e7c8d50039 0x243c00e47d79216 0x1f76483801c8fb7 0x723efc8f10039)) (q (w 0x23f400e4855917a 0x22f647a801c9113 0x72451c8a30039 0x203c00e47ed8fda) (w 0x6e00d8420803b 0x1082407c8590841 0x5c21040118022 0x1086439880e802f))) (q (q (w 0x15da3d8c8730f61 0x53c3e0457782be 0x1f0e43887c28f83 0xf721e6c8570799) (w 0x55c3df43dd82be 0x15ce0ab85728f7f 0x1f223dec1570f79 0x21a43e547c9908e)) (q (w 0x1f3642e87cc8f97 0x1f5a3e7c8530f9d 0x21fc3ed47d790f6 0x1f7643b87dc8fb7) (w 0x21523efc8610fbd 0x21b4444480f909e 0x216643288bc90ab 0x1fb2444c84b1145))))) (q (q (q (q (w 0x200c00e47e78fce 0x1fb652482c0803b 0x2a42401c4131301 0x17f42ca48a382ce) (w 0x12ac27686ab0e2e 0x262245ec6c7094e 0x59c2c248d586ba 0x59c4ed829891db)) (q (w 0xc6418d881e91e3 0x17642e8891491eb 0xa0413f8a1c91f3 0x23f6112829b02ca) (w 0xeba478c6bf11e1 0x1af456349018632 0xd7406b82b89207 0x242e35d8ac6920f))) (q (q (w 0x684487c6e90b5d 0x184c240866e9303 0x14dc2a0801693b7 0x2a46109871e9493) (w 0x10ec3538a9f8c42 0x261436184a9094e 0x8b413c49858a0e 0x2b1e102818684f3)) (q (w 0x2d361b882d31311 0xb4c5a7c27d0535 0x5e414582ac96a3 0x2d561c589d496a7) (w 0xb745abc3650755 0x240616e890096b3 0x2d6e05b80c50f91 0x2d7612885ff1621)))) (q (q (q (w 0x22725acc31916b1 0x1ed25afc2d705ba 0x22b2293c52d0a4e 0x23425b0c8b30c52) (w 0xeb25b1c36506ba 0xb5c4b34b6584a2 0x2da60bb82ac96cf 0x2dae46285c91199)) (q (w 0x2db649085cf1291 0x2dbe41c85cf1065 0x2dc62e485d51229 0x2dce46285cf117d) (w 0x2dd64a385c912c1 0x2dde18d8321100d 0x2de64f9819f07b5 0x251a54fca9f0e35))) (q (q (w 0x158a5bdc6b50d6e 0x2dfe2a08b7d88fa 0x129c4ce849507ad 0x20cc1ae88be9703) (w 0x1adc35c88aa9707 0x129421d8a9e970b 0x1b0c4c586f9170f 0x173c4554b898a0e)) (q (w 0x173c48f4b8b914a 0xb3c46a4b8d928e 0x2c462ea8b1091ab 0x16b25c7c31912cd) (w 0x1afc14c4b918342 0xe141e44b9382ce 0x9741338ae0972b 0xf22570c3cb078a)))))))) (q (q (q (q (q (q (q (w 0x2cd412e8b9786fa 0xf7c2564ae195c2 0x240c3458b929733 0x1604343870e9207) (w 0x5842c14b9b8d76 0x1c7c10489dc973b 0x64c50e42098e42 0x1be43a149dd831a)) (q (w 0x99c12e81f4973f 0x27c628d89f084bb 0xc225d0c1910679 0x5440de42898512) (w 0x12640544ba382a6 0x183a5d3c28b174b 0xae2307c7b50fa6 0x1b8c5cf47d3850a))) (q (q (w 0x292e1718a4a9753 0xeba5d5c6fd0e3d 0x6442cf4bad863a 0x1ce25d8c571175f) (w 0x12a25d9c3710a46 0x6c3e74bb5819e 0xada5dbc011002e 0x63c15d4bb98d16)) (q (w 0x4400b87da9777 0xe1c1e34bbd92be 0x2f061b58734977f 0x2f0e2f685ef0cb1) (w 0x5440ab858110cd 0x24242ff857e978b 0x2f1e1e783d511ee 0x17b42f9871112b1)))) (q (q (q (w 0x2f2e377890a9793 0x2f3621e803507d5 0x1b2c066811f095a 0x2f462f9870e979f) (w 0x1c4a5e9c54f0981 0x87c3994bd58de6 0x1d3c4df4bd78436 0x8645dc8bd697b3)) (q (w 0x1d4c5df4bb98436 0x95c3b787aa977f 0x1616013858484af 0x2f6e14382e30555) (w 0x2e7a5eec74b1435 0x17c42c04bdf8726 0x2f8e346859e97c3 0x2f425f2c21b056d))) (q (q (w 0x5440df4bd18bda 0xc3c5ea4be782a6 0x2fae020859e97d3 0x2faa5f6c5710b01) (w 0x18ec33b4beb807e 0x2fbe2b8857e8cef 0x1612076c0ed0259 0x17bc398412d82d2)) (q (w 0x1bdc4e445858be6 0x1d3c4724bf186b2 0x1d644b14bf38e96 0x25925f9cbf311d2) (w 0x2fcc4b088e70ea6 0x2fd631d874497e7 0xeaa5fbc4910959 0x17f438d4bf98616))))) (q (q (q (q (w 0x2f862f68be097f7 0x182c5fec1fb0e21 0x30061ac83aa97ff 0x15ee384857b0d21) (w 0xf5a384ca510e21 0x8740764a518076 0x3ae3c480ea81db 0x8763058a2317fd)) (q (w 0x1f2a3c4c025037d 0x2ffe008801b002e 0x702601c6cf0679 0x2a9a602c2cb0312) (w 0xb2a553c33b10f6 0x5645284c078352 0x302628c84c094a3 0x130a5dbc8e3176d))) (q (q (w 0xfb46044c0b8d5e 0x303e37b8732981b 0x145e25584390a2d 0x3002608c7d90c69) (w 0x9143d34c01861e 0xd8c1d64c13847e 0x18fc0d285ac982b 0x2e863698ba0982f)) (q (w 0x6c00880170fbd 0x1ebc1ba4c199256 0x1ce4340873686eb 0x97c1bd8b288e6f) (w 0x2f6a39cc75304d2 0xce63658339019a 0xfaa3d7c3ed0981 0x2ca625484ab0872)))) (q (q (q (w 0x1c7260dc00d0176 0x441f54c1d8dfa 0x12a42558439183f 0x1cfc35285aa9843) (w 0x287e27a8a1e9847 0x3096290851b0f71 0x2ef64af801b1779 0x20ca613c6d90e65)) (q (w 0x2eba614c9210aa2 0x97c0fa4c2b8dba 0x30943984c2d84d2 0x30be1ff84c4984b) (w 0x16bc2d582350355 0x15de2fc8576846b 0x6f2618c35d0759 0x8e43264c338322))) (q (q (w 0xf6a5d4cba91436 0x19043124c358932 0x30de036811e8c4b 0x30e630b85111315) (w 0x1d2261dc4570c9d 0x18242bf4c3d872e 0xfaa61fc6bb07c2 0x65415b4c418876)) (q (w 0xaea621c6dd06b6 0x65c2cf4c45832e 0x1c421fac6dd07ea 0x11742014c478636) (w 0x3640cc45a58b4a 0x24c01580749893 0xd7c1d54c4b8122 0x4cc11b8082989b)))))) (q (q (q (q (q (w 0x106429c8c4f826a 0x2c0636a8b0098a3 0x296a629c64d0e81 0x14644e44c558dca) (w 0x31663ab871a98af 0x129a62dc29701c1 0x184438d4c5d8a0e 0x13140248b5a98bf)) (q (w 0x1bac24880e101ca 0x2cd46168b9698c3 0x2c5a631cad5065e 0x17fc3844b178dd2) (w 0x1c2635d870898cb 0x18ec39c4c678bfe 0xc2c50847398dc2 0x31ae024840298d3))) (q (q (w 0x223257cc04715f1 0xbc52f4c6d899e 0x31c6636888a98df 0x318444182d318b5) (w 0x319262dc2cd18e2 0x296a630c6bf0636 0x1d646314c658e9e 0x31d603d813098e7)) (q (w 0x100a63bc9f30989 0x31ee2618c7988b6 0xf1263ec2c91131 0xcf263fc33706f6) (w 0x170c449433d832a 0x13444454c819116 0x321652981829907 0x1cd2643c5bd1641)))) (q (q (q (w 0x1b2c1554c898dee 0x18540be85909917 0x323e2ea8896991b 0xb22648c5750b21) (w 0x124426246d78dae 0x2a5e36a8a969927 0x1c8264ac4910949 0x1bbc4e14c978a0e)) (q (w 0x54c0aa82b69387 0x23dc2e48bc69933 0x24343778908978f 0x159c3aa875b1937) (w 0x9f436982b8993b 0x32862ba86b0993f 0x1a42651c31b1205 0xe42544ca58dde))) (q (q (w 0x2841e64ca7894a 0x291652287329953 0x32a2655c27d0d21 0x139c2548ca9818a) (w 0x24243618cad89c2 0x32c636588a0995f 0x18ec47d85b70b35 0x1bbc486873f0c4e)) (q (w 0xf445e389050d22 0x1ad438383d507a6 0x2282659c6c711ee 0x1ad4655c99d1956) (w 0x159c64e875b1212 0x327636983d507a6 0x12a265ac32716a1 0x15fa65bc4c30d26))))) (q (q (q (q (w 0xf541e786b70b92 0x241c26188ee9973 0x32e62ff8cb89977 0x1d4465ecca51219) (w 0x9f41ea83d30ac6 0x13942748cb28ac7 0x22ec369827d0d26 0x24143638bc69967)) (q (w 0x1bbc4868cb30ea2 0xf541e9827d0d22 0x1ad438388bb0da6 0x2f1e6568cb1195e) (w 0x139c65686930985 0x13344774cad89ca 0x2f1e5e388f3195a 0x1cfa656c5d10b05))) (q (q (w 0x2d9a657c6e10c76 0x13444754cb18636 0x243265fc8f31967 0x1a4465d86ef0a7a) (w 0x9f44dd8909105e 0x228434986b30d86 0x1244654899d0952 0xb5c36983d507a6)) (q (w 0x330623485649977 0x260a544c53b1511 0x4f450c407180e2 0x331626788ea9987) (w 0x129c663c03101bd 0x332e66288ee9993 0x22ec65f88d31976 0x33362a087449977)))) (q (q (q (w 0x6c1808ccf8c82 0x15aa668c0ff0202 0x441e64cd38a7a 0x335e23e8cd58036) (w 0x334266cc8ff086a 0x1d444fe85050a12 0x1ad459249fd91fe 0x141c2848909101a)) (q (w 0x33644fe890d09da 0x234c5e38cbf1976 0x2c9618c829a93fb 0x5ec0bf82f301cd) (w 0x188c3558595005e 0x40c1f481e70956 0x2f1e3638bc7079a 0x334658d84cf11dd))) (q (q (w 0x29c475898f121a 0xc8465c88f7178e 0x14142848909101a 0x32fc65d84ed0a0e) (w 0x27f64fe890511a6 0x2f1e35a85071211 0x32ec5e38ca913f9 0x116409b49fd997e)) (q (w 0x2d4e3648b529977 0x336665482ed01c1 0x131266dc4d111e5 0x59c6564cdd8dce) (w 0x32b635c83d5079e 0x141c58d8cbd1211 0xf4c47584d111e6 0x1ae413e86d307aa))))))) (q (q (q (q (q (q (w 0x32f62488cd91142 0x22ea66fccad11ed 0x32f666589fd197a 0x326a670c2f101c1) (w 0x12a464e86c30a7a 0x134447788f30922 0x1a444758ca9099e 0xf4c66c88a104fa)) (q (w 0x16c264dc6d307aa 0xf445d74c9d8c8e 0x32f464d4baf87aa 0x335a64dc9fd1176) (w 0x33644504ca98902 0x27f64fe8c9b0d72 0x1d1264dc5450e89 0x1c8a65ec6410aa6))) (q (q (w 0x1c7266bc6c30a2a 0x187c36086f9067e 0x338e376869099b3 0x2cca672c3270535) (w 0x1b644864ce78d86 0xf4c37686f90d22 0xac06f4ce987aa 0x15aa015c0bd023e)) (q (w 0x116c2624ceb88fe 0x19406e4ced8986 0x12a421c84aa99df 0x145e28b84a899e3) (w 0x2eba679c3f90e49 0xeb25d7c6dd0b8e 0x23fc6544cf58496 0x270637789c09953)))) (q (q (q (w 0x130267bc505094d 0x142c00b8cf987f6 0xd740a083ac99f7 0x33fe308859099fb) (w 0x3406308861707d5 0x139422a8481002d 0xa6a681c5670ada 0x341613e86bd059e)) (q (w 0xa6c0b080ab1179 0x2ac14d4d078532 0x17c17881da9a13 0x1b0c0608a7a9a17) (w 0x12a2686c49114f7 0x2d42687c4e709c2 0x1b0462f4d118632 0x344e353871e98bf))) (q (q (w 0x3fe272853f01fd 0x340a574c69d15d1 0x2c243904d038eae 0x4c68680fe9a2b) (w 0x2414502890c9a2f 0x33ec2b38d030e9a 0x170c1ea88ff07a2 0x130447583ff11f6)) (q (w 0x340e3ad856699f7 0x2ac688c6b91a21 0x343c450880d1a33 0x340c469899d14f6) (w 0x139c27084c30d26 0x33144778d1719f6 0x23cc45d86d313fa 0x1bbc6554cfb9966))))) (q (q (q (q (w 0xf541e9898d121a 0x242466586b50da6 0x138627084e509ce 0x1a4c06085090951) (w 0x124426084c501fe 0x3fc240856489cb 0x28b40608505120a 0xfec47d80df002e)) (q (w 0xd7c27283ff0092 0x124458d890d0dde 0x4c47f84cf11de 0x22ec4fe84e111d6) (w 0x33ec4848cb311e6 0x133c27288ee81ff 0x221a270c0130092 0xffc17888fb175e))) (q (q (w 0x133c47784e501ca 0x2032270c4e10026 0x138447544e5996a 0x139e31489c289c3) (w 0x23cc07f84e111a5 0x3fe45d89fd1966 0x332a270c26d0cf1 0x32a247dc99d0922)) (q (w 0x12444ce49fd802e 0x32a626788ef175f 0x2e9a655c0c701c5 0x12542544ba7816a) (w 0x335600b8cd4996b 0x33ee0ea82310791 0x307268bc143075d 0x23fc4fe4c1d8c22)))) (q (q (q (w 0x12ea4fec43508fa 0x150c477882f01ae 0x14641e983d1158a 0x335647f8cd49a37) (w 0x27f466a8d1b0ad5 0x141468dc4fb0da6 0x34763ae88bb11f6 0x203268fc22d0ce9)) (q (w 0x1bbc38983210a12 0x1d5c3a88909121a 0x14145e384ed1a36 0x23ec45d8d1d11a6) (w 0x23ee29d8cf891a7 0x2e9c66a83e9079a 0x23bc27d8505160e 0x1d6c4e84bc7899e))) (q (q (w 0x346e02880de93a3 0x32a268ec5071951 0x3fc65c88f7178e 0x24144758d1d1212) (w 0x1b0457948d391a6 0x14d429d8cd495e7 0x32a61af83a8978f 0x347629b86ff09d5)) (q (w 0x348622a84570e89 0x11422c808b189d 0x23aa045c13301be 0x243445e849d19a2) (w 0x1a4414c86ef02c2 0xf541e98b510156 0x203419386b904fa 0xb4c65c88f70a12)))))) (q (q (q (q (q (w 0x116636985071212 0x12761ea83d31949 0x24343a885410ad5 0x335422c8905093a) (w 0x141c27d85051212 0x127635c827d0da6 0x13ec4fe84591209 0x13044774459893a)) (q (w 0x115422988eb099e 0x203618c8b66893b 0x228422c849d0ac9 0x24345a688ee893b) (w 0x150c2a0853b105e 0x1c8a24ec8a1093a 0x9f45a8830b19d2 0x1294055843b0d72))) (q (q (w 0x242436189fd9666 0x20bc4868cd512d6 0x124429f853d0a6a 0x116428c8cc511de) (w 0x22ec469849d1142 0x1294353871a905f 0x24363618433086e 0x27d666a849313e9)) (q (w 0xf4c2498ce309d5 0x158a1e9c6b907aa 0x1b4c65c89050902 0x30427245638d72) (w 0x23dc1f284a70156 0x20bc1e98cd50ac6 0x9f435c8459093a 0x22ec36988d31142)))) (q (q (q (w 0x12444fe43d381fe 0x1b0c22c8cc511de 0x20bc1e9890913ea 0x228422c80ff093a) (w 0x290a07fc8bb11a6 0xd7c15c43d3863e 0x94423c865c88b3 0x125e24b84c2893b)) (q (w 0x1972272c0b70799 0xc6c14c4563849a 0x22ee1a98134905f 0x19c2272c0c509c9) (w 0x19c2469c67908ae 0xdc45a249098c8a 0x27f60d985e493eb 0x23aa07fc0ff197d))) (q (q (w 0x5041d54a438b9e 0x274e06389d2968b 0x336a627c3530595 0x1bac53f4ca5978e) (w 0x23ac65280ff1973 0x12942828cda994b 0x23ac65284910d8e 0x331614782c6994b)) (q (w 0xeaa652cca51995 0x6840ec4cd18632 0xf541e88a0499ab 0x19fe3ab867e99b7) (w 0x1c6a671c6eb0595 0x1b0437c86110e96 0x32b6656888699d3 0x23da691c3810581))))) (q (q (q (q (w 0xb12521cca51486 0x1a6c5544d258d5e 0x141425384a509ca 0x124426184c5178e) (w 0x23ac26788ef0dd6 0x32ce65988f301fe 0x3fc65982eb1959 0x1292656cca511ee)) (q (w 0x262a659c5070d86 0xb1a693c5070e9a 0x1b2c1564d298342 0x290c5ce8d2b818e) (w 0x32b4450828705ca 0xf3c65288f70d6e 0x38a1e7c0ff07aa 0x38247bc0310072))) (q (q (w 0x12463b44e589ca 0x394521c6eb008e 0x139607f84e5173b 0x2402652c27b0535) (w 0x13946654cad8496 0x2f1c1f28cde89cb 0x23bc37584910986 0x228444388eb099e)) (q (w 0x3fc27282e505d6 0x155a1e7ccbf079e 0x4e45ac44e58826 0x2d6629e873e910f) (w 0xb2a532c6e514c9 0x18925e3c6e50726 0x18963a8840f08fa 0x30d2144c38d0511)))) (q (q (q (w 0x1b9c26084c307fe 0x30d6117864e871b 0x16aa4e3c259138d 0x13542064cbf8dc2) (w 0x1ba45174ccb885a 0xda41b789cc945f 0x34b601d818099bf 0x40a697c5751301)) (q (w 0x17544a743018602 0xe2c62a4d318b86 0x34ce17d81f498ab 0x34d638f871b0426) (w 0x1c4401287751995 0x332e14c87130536 0x4ca69bc2e90581 0x1bbc50643018602))) (q (q (w 0x34be2ee8d2e941b 0x193269cc2010e2d 0xa62232c23b08ca 0x2b4a326c3251a72) (w 0x7b41a64ad38d52 0x111c1fb4d3983c6 0x5440aa882e888f 0x10bc034482f8d7a)) (q (w 0x10be3ea863480d3 0x55c0a986db15ad 0x34ee2ff8bc495af 0x21aa69ec4cf10b5) (w 0x1bac6494d3f9566 0x1b2c0678b689a83 0x350e09c83aa96d3 0x9345d14d458642))))))))) (q (q (q (q (q (q (q (q (w 0x3526268885a9a8f 0x34fe0ab81531a7d 0x1f025e2c5fd1789 0x2aba6a5c0b50186) (w 0x12140494aaf834a 0x35361728afa8127 0x5540a982d71425 0x351e2eb8d469a9f)) (q (w 0x21146a8c5d910b5 0x1b1428389d29aa7 0x5e43088c9093a7 0x173c2e1886710d6) (w 0xab26aac5b30d8a 0x1445f34d578d5e 0x213442282d901ca 0x352c0704d599a9a))) (q (q (w 0x35646a5c0e500be 0x35566aa885a9ab3 0x355443a85d510b5 0x35566ac8d531ab2) (w 0x35663ab8d4710e9 0x4400b801b0f81 0x118c22084df1ab7 0x24c04a856b0ada)) (q (w 0x8f412587e5090a 0x2f9c5d1887500a2 0x35446ac886f1a8e 0xbbc176884510a2) (w 0x296a220cd55059a 0x16a3f2c63b0dc2 0x18dc12587d90ef2 0x167c1f981bf1746)))) (q (q (q (w 0x54c2e28ad70b3a 0x55c0a880070006 0x3524431400383be 0x1c8a02dc441000f) (w 0x13220efc5fd0616 0x2a5a220c7490d4e 0x54c55946378a32 0xbbc677477982ae)) (q (w 0x18c02f87c09567 0x2e8e1778d4a95af 0x15143a88bf510d5 0xd4c41188750006) (w 0x32645208d4710fa 0x54c5d188451a9e 0x353442682d70da6 0x1672001c4cd10c6))) (q (q (w 0x270443e4ba38b8a 0x16c43c85190a7a 0xc42f8d4d109a 0x21ac2e1885a80b7) (w 0x208c2a8844099df 0xd7431383ed0dc6 0x16742cf887d06a6 0x21ac6778d4f1932)) (q (w 0xb5c369815702a6 0xc42f8d4d109a 0x354c02881be8883 0x30c17780df108a) (w 0x53c0a9838d159e 0x353442682d702a2 0x16c001885f0882 0x14244ce4003800e))))) (q (q (q (q (w 0x172469d405b8922 0x392220c6b510ce 0x110443a482380a2 0x219e26888628883) (w 0x2144677c2ed15f5 0xdec55c40038006 0xcde63f83370656 0x2ae62d6845d0801)) (q (w 0x1f0263fc05f01b9 0x34ee1638063051e 0x1ba40d08c7f01ba 0x2f9e68d8be69a8f) (w 0xc42482dd105d 0x18c0b981dc905f 0x66c4e387c103ea 0xb04147828d033e))) (q (q (w 0xe04437814f13aa 0x275651c89c682e7 0x18824f6c30b13d9 0xa72221c443042a) (w 0x2124310c15102aa 0x2ac5434a398006 0x352e1858298950f 0x2cca6a7c2f10789)) (q (w 0x2cce36185071a26 0x340c689c4550ad9 0xc6421d8851002e 0x1bec3e088011966) (w 0x31406080b70d4e 0xc2c5998c970e3e 0x1b0c001884910de 0x2ac0704d558a0e)))) (q (q (q (w 0x21ac2de87789ab3 0x2abe3748aae9abb 0x3192184c28d0611 0x189c43e86e50702) (w 0x55c0a9859d0ef2 0x76c6858d3a9abf 0x9b42ef86e90342 0x116c0d084029a77)) (q (w 0x356e4378d5a9ac3 0x1de62de86cf0ef1 0x1ae40a88d550531 0x219c0aa80031092) (w 0x25ec1be864e90cf 0x31dc16382c107f2 0x34fc6aac6eb0342 0x21440b9887d0d9a))) (q (q (w 0xb4c16e8845109a 0x175443382cd05be 0x34f442f887510b6 0x194269fc0031092) (w 0x1864338867908ae 0x53c1be837703ea 0x66c59a465190de 0x34ec32883c30582)) (q (w 0x2134428817304da 0xb7c16982dd108a 0x2124437814f059a 0xba463141738006) (w 0xf0e69f886f029e 0x19465f380ab0539 0x1ae40a881551aa2 0x34fc0b980031092)))))) (q (q (q (q (q (w 0x131422d801a98c7 0x33c428087c1071a 0x17c03184910952 0xbc44da80ab01c6) (w 0x53c3738c63108a 0xc424815110de 0x21343618d3d10be 0xbc46ac4c638786)) (q (w 0x21240a889b51a77 0xf0e1e1884d0006 0xc42486b90c41 0x2ac2e28be68c43) (w 0x21ac1e188450c42 0xf0e69f817318c6 0xa6418c8d0d1001 0x34f442f815102aa))) (q (q (w 0x214400188490d72 0x5ce69f81730786 0x8f41d083c710a1 0x74a1d0c3530616) (w 0x271c38e820f15ae 0x1a6c1478b3503ea 0xb1c1be83770d52 0x213442881a10582)) (q (w 0xb7c16982dd108a 0x21bc0a78621059a 0x217c37380031092 0x351c42643c39a7a) (w 0xb3416f82d3108a 0x216a310c0031092 0xf0c055862110ce 0x151c2a68d5a8787)))) (q (q (q (w 0x1c7c4df873f087e 0xa642ce830b0c4e 0x55c0a8815502a6 0x16cc00188490d72) (w 0x217c37186cf02e6 0x1de443e86f91a7a 0x1b0c43a83c310d6 0x18862858d14887f)) (q (w 0xb744268d5f10a1 0x21ac367843f05a6 0xc42488750786 0x217a1e1c1730b66) (w 0x1c7221fcd3d1972 0xc2c3538af3178a 0x55414c86c30986 0x1ae469e885f02a2))) (q (q (w 0x5cc2d980031092 0x1ebc2cf485b8786 0x1b4c42d86e710d6 0x54c21f884d05a6) (w 0x212469e885f02ae 0x55e0b985b30006 0x339a0b9c4850ad5 0x12042b6443f8922)) (q (w 0x14d46ad850b10b7 0x55c6a488630a76 0x34f442f88790786 0x32621e1c82f02af) (w 0x211442681bb0742 0x38402882f105d2 0x6ee0a8815301be 0x129c1d0c6c71799))))) (q (q (q (q (w 0x2752433c4a9023e 0x53c5938abb065a 0x2c6c43e414f90de 0x21be69e885f0d9a) (w 0x28e414c80ab0375 0x212435c815102aa 0x2ac14f41bb8006 0x21340a780e11002)) (q (w 0xb3416f82d3108a 0x1ae40a881550376 0x21440ab80031092 0x1a9c552414f8786) (w 0x1b34437884d10fa 0xf0c428814f0da6 0x35244318d3d10be 0x55e1858866829f))) (q (q (w 0x6ee428882f10f1 0x357214fc77910d5 0x34f442f88751aaa 0xf0e17386cd0e4e) (w 0x53c1e1875d000d 0x142436384a88787 0x14046768d5a8ef3 0x124437584a919e2)) (q (w 0x20063618d3d10be 0x13143e0804901c9 0x124440080c5016e 0xb9c69e885f0dd6) (w 0x53c3ae84409003 0x11042ee829e8883 0x1d7443a880110f2 0xf0c0a78d4910c6)))) (q (q (q (w 0xf0e05589b4853f 0xa7c42681511369 0xa7e69d80031092 0xa3c2618d61058d) (w 0x18c3e084991546 0x1bac17580e31486 0x5540a98a13109a 0x214416e8d3d10be)) (q (w 0x2ac0018849053e 0xa7c42882dd053a 0x212435c815102aa 0x1d540dd41538006) (w 0x21f4003814f0e9a 0x53e6a9800782a6 0x1c42282df0ca1 0xc42481550d72))) (q (q (w 0x15ca001c14f02a2 0xf543de400787aa 0x5461ea87be829f 0x1f920a9c74f19b1) (w 0x1d445bf41558e96 0xa7e2db8c028377 0x24321eac271177d 0x1b0460e4441886a)) (q (w 0x194636289d08ae7 0x273a3dec6cb1769 0x1b5466d47bf8dd6 0x1f9628088028f83) (w 0x281a400c6d91765 0x1b7c48345b58b6a 0x20be35f88ec9007 0x306a422c5cb16b9))))))) (q (q (q (q (q (q (w 0x1bac63b48498d96 0x189620d8624909b 0x267a428c6bd1419 0xb8c587485f97e6) (w 0x21ae3a68b8890c7 0x183a437c0c71701 0x1b645dc460f8bda 0x21e63718ba890eb)) (q (w 0x33ea19bc753066d 0x1d6c570487d84b2 0x241e16b8c9e91db 0x872451c6bf1145) (w 0x1c2c2bd421d83f2 0x1c2e17480e08af7 0x2e82486c2e118b5 0x1b542da499f8b76))) (q (q (w 0x212624a88488b6b 0x8724e7c6b916a1 0x282c5bc421d8d76 0x274655186eb098a) (w 0x15c40b386bf0b05 0x281e5768c8093ab 0x47a4eac5b713a9 0x2fac50e44438886)) (q (w 0xa6410d82f70132 0x289415d81bd053a 0xc0c886dd04fa 0x6f40fd82989417) (w 0x282e0c8827d1416 0x9f450580210539 0x282e0df82b301fe 0x15c40c885bb0d7e)))) (q (q (q (w 0x267e4cf85ef02ce 0xaea506c74d1435 0x10ec3904a1d8322 0x2a963728bde9473) (w 0x87c10d8a4f0b39 0xec2c583ea8437 0x250c5ff458b99e2 0x18641a28720949f)) (q (w 0x2aee29e8172868b 0x2b5e02f819f03b1 0x34aa570c0b501c1 0x2c3e06386cb190a) (w 0x24c25a8c4f515b5 0x210a28fc5230a3e 0x147628f88350a3a 0x147e36686d311a1))) (q (q (w 0x2dc44a285cf1239 0x1b4436988c096bb 0x2dfe324874896f3 0x24ba511ca231215) (w 0x13444884b81899a 0x1ffa5d0c4cd1713 0x1f820a2c7e3028a 0x4fe0a2813b027e)) (q (w 0x51623d84771239 0x5c008801b0fcd 0x344c2b344778fee 0x1f8e287872288f7) (w 0x2ea610c82230cb9 0x34ca5d9c4d9091d 0x46c08e82370422 0x36a11bc1350266))))) (q (q (q (q (w 0x2ed615c82b7007e 0x2d4e05d8b531091 0x13025dcc04f0981 0x14fc1c64bc58092) (w 0x27325efc019001a 0x160c2c0842b0c06 0x1494398442b8006 0x14ac4e64be78dea)) (q (w 0x425f9c0030a4a 0x2a925ffc48308fe 0xc5564aa58e9a 0x23f600188fc955b) (w 0x1d924eec00313b9 0xc00447658006 0x1da600187688013 0x1daa3bac0030ee9))) (q (q (w 0xc3b8476b8006 0x1e9e00187a68ee3 0x1e8a3d4c0030f51 0xc3b747a38006) (w 0x1e7e001879e8edf 0x27320f0c00303c1 0xc60949cd8006 0x95e00182569807)) (q (w 0x332a609c00319bd 0x1a1452c40038006 0x17c0cf81da8d0b 0x29666868818833f) (w 0x15fe4e683e10afd 0x1e763b8879d0331 0xd940a082dd0755 0x307626f85569837)))) (q (q (q (w 0x16b2631c97b058d 0x31de2ba81a10bba 0x320649281671119 0x321610782050ce5) (w 0x32660b787710f2d 0x1dac3d3878b01d9 0x5c42c40ed8ee2 0x1e2e49c801b0022)) (q (w 0x126464fc6eb0985 0x28e621c8a389997 0x254a66cc1670539 0x293266dc6cd0d9e) (w 0xb9458f4a4d82b6 0x33ee5e280de99bf 0x1abc35082e90589 0x1e843e284f89a27))) (q (q (w 0xe3420184c09a2b 0xa6c0128c989a67 0x112432c4c998532 0xa6269dc62d0e62) (w 0x16ba0b5c6b902d6 0x34f637381a307fe 0x28ca69fc21f0c69 0x66e1608b550336)) (q (w 0x28ce06182e51639 0x225258ec6e91a51 0x1c72694c95704da 0x351e2fa85fb0d82) (w 0x246a6a4c6e918ed 0x354e3c58d5189a2 0x355620f84150836 0x17d42fd86c30e39)))))) (q (q (q (q (q (w 0x2c6c29f839c9ab7 0x1a4c0f981ef0986 0x14641644d5d8d32 0x1b346b0ccb91abf) (w 0xd4c6ae838112be 0x358e193881a9abb 0xe041bf8b1312bd 0x1002589c92b06a6)) (q (w 0x3942d88d658092 0x232c1698a250312 0x357449586d11626 0x17e420d85f70d26) (w 0x358c4e74d5d86a6 0x232c07080ab0182 0xe72589c4b11626 0x7bc1498bdf1636))) (q (q (w 0x2bfc261429383e6 0xa4c1c0895f1ac7 0x306437384910d62 0x10542fd8d5d1626) (w 0xd4c2fc841f0836 0x256c1da8d55052a 0xa4e1dc83b11ab6 0x70a589c6e91721)) (q (w 0xf0c06e4b9180b2 0x14416f8a25036e 0x35562ed85ac836f 0x293e52781670385) (w 0x1b2c57b80c717b5 0x16b402785aa97b7 0x359e2fc85f71abb 0x22c46b4c3b515f5)))) (q (q (q (w 0x130c60c42938526 0x106c20a85190a5e 0xa1c1634d6b883e 0x17ec362871c9adb) (w 0x64415b4d6f8bea 0x35ce0c881c09ae3 0x1b3c6b8c27d1ae1 0x351c5274d7585be)) (q (w 0x24ac2978ae312b6 0x20f407280511486 0x232c1c0837f12be 0x105416f85c51aea) (w 0x293e1a9841f0836 0x3924c3c2d3130d 0x293c44a8d7780be 0xec41dc83b5047a))) (q (q (w 0x35a44588293129a 0xec620184c48527 0x1ec41dcc0b701c1 0xa4e1da8293149f) (w 0xa4a6b4c4cf1235 0x1222149c3b5159e 0x106c20a85f704e2 0x171469444898bea)) (q (w 0x1bbc4be4d298b7a 0x1641d981c292fb 0x11dc11e891b0912 0x105420f841b04e2) (w 0x17d42fc859102c2 0x13443c54489912a 0x35e620f84150836 0x256c458833b0e39))))) (q (q (q (q (w 0x17d42fd86b50d72 0x256c4c7895e9af7 0x13b4283830b0a7a 0x30642b683c50ad6) (w 0x246c6bc8d7b099e 0x106c14984890cda 0x12266948415083e 0x2bde4658af71865)) (q (w 0x163c2c88afb1a59 0x17d40f484890cd6 0x2e4448d44898bf2 0x17d411e859502c2) (w 0x106c13884770bf2 0x232a5c8c415083e 0xba441e895f12d6 0x306428c853f0a7a))) (q (q (w 0x106c20a84cf0ad6 0x34b42c84c33883e 0x246c619866d05da 0x256c5c88d511272) (w 0xb341e083bb1a8e 0x17e42fa81e90912 0x232a244cd29112a 0x2e460c481910586)) (q (w 0x702244c6c70911 0x22544ab85c11046 0x34a616088ca9867 0x8f461981890322) (w 0x22544a184890526 0x2f6c4584c338782 0x22541df8c3305be 0x2b6c18583c4877f)))) (q (q (q (w 0x11a428c856a97b7 0x35f632e87311867 0x146c60982e91195 0x1cc4302860708da) (w 0x1bbc4be8b210cba 0x170447f85eb0c52 0x179c2c8446d8d9e 0x2c8636385f90bea)) (q (w 0x17ec3a086e515ed 0x309257bc5c10bee 0x2b434584710ed6 0x89414c865d0326) (w 0xb7c00f878b037a 0x206c45881810a0e 0xd0419d871b0616 0x10542fd81e91a8e))) (q (q (w 0x17d42f5841f0836 0x1b3c44a85c111fe 0x18a40b086c71af6 0x15742368bda8327) (w 0x1b3c2e087310cba 0x255a19dc6ef0c52 0x11b64ad86ef1afa 0x256c236833b0f15)) (q (w 0x2bdc4af86290326 0x8f43678b2102c2 0xa4c20f841b082a 0x12244ab85c10b2e) (w 0x64e1df88951286 0x35ca19dc6071399 0xa1c5c843bf85b2 0xefc465446d8dd6)))))))) (q (q (q (q (q (q (q (w 0x7040b388b108da 0xecc41185bb0386 0xa4c11e8d511272 0x106c20f8c19112a) (w 0x28c2236c193082a 0x232c45884718322 0x11b416682e905da 0x22540c985bb047a)) (q (w 0x31407341939ad2 0x122623c891a88db 0x1b8c2aecd691255 0x208e2fd85f70e82) (w 0x354a518c4cd1255 0x107c20d88230eaa 0x26b2411c293082a 0x9ac23b823d0912))) (q (q (w 0x18a420a841f0836 0x257c0c9826d12ae 0x1b843a041939046 0x256c66b881a88ef) (w 0x7bc5538d6e9047 0x34b42c749ad92b6 0x25ac41e4aa78b22 0x273a57bc5190a7e)) (q (w 0x27643d84b218156 0x2e463708c6493b3 0x316a5edc04d026d 0x2d40814c138766) (w 0x12444dd4c25817e 0x246c268893918cb 0x106c2008d2d8dce 0x10026a9c193129a)))) (q (q (q (w 0x2dc1ec4d738836 0x21cc07080e5005a 0x256c6b5896a9af7 0x11dc6ad88cb12be) (w 0x35ec1e083bb05d2 0xa4c2fb85fb0922 0x35cc3738d53107a 0x20f2149c193129a)) (q (w 0xffc2ae43bb97b6 0xa4e0c9894d0526 0x35a449586e71925 0x64e1498193129a) (w 0x206c149c1391431 0x15b455d850912be 0x9d4486866b0cda 0x8f40f781e904e6))) (q (q (w 0x39250cc19311c6 0x286455dc1d1039e 0x24e424889bb107a 0x246c26784d11256) (w 0x106c25884009433 0x356e05b80e29aa7 0x7160e381c501c9 0x17e42fb8a190b5a)) (q (w 0xd94164895a838f 0x19bc4af87570d9a 0x134449c84851636 0x32e448d883d0a32) (w 0x17d42fb84911a5a 0x9cc13a81ab0802 0x16b46b385ab038e 0x7bc2fb81e91432))))) (q (q (q (q (w 0x64c47185f90836 0x71c373855c838f 0xeb40a0883c838f 0x2c3a50cc3530726) (w 0x1c6a587c28705ca 0x34b62fa85fb0d86 0x7bc4a181710b21 0x5c62fc85f503e6)) (q (w 0x2c4e2fc85f71625 0x206a6b5c685056d 0xc644ad8d738fc6 0x32ca6bdc8b10636) (w 0x12446534d7d8922 0x130a6bfc5070d86 0xc5c0b54d8193e6 0x1d8c4be8af482d7))) (q (q (w 0x5243fb826f12ae 0x238c2fa85fb1272 0x71c4a686cf0326 0xc6c45847638e4e) (w 0xbac1604d8392b6 0xc6418d88229b0b 0x208e2fa85fb0616 0x361e4af85510e91)) (q (w 0x17dc2fd853d0e91 0x362616b8ca88e93 0x5c64a186c902e1 0x20f225cc4b90569) (w 0xd4c1ae835f1b0e 0x16026c3c5f70bf6 0x257a0ffc1ff0406 0x8f46c38ca90dc6)))) (q (q (q (w 0x1ec26c3c19311c6 0x2c1a570c05f15c2 0x24ac20a806307d6 0xbbc6554d8b9ad2) (w 0x5c42bc8d8b1957 0x361c6c288ca9b17 0x238c11e83a906a6 0x170c48d4d878326)) (q (w 0xb744118d869b1b 0x64c4718d8b1162 0x1b8c5ac4d878aba 0x27e25acc5f70bf6) (w 0xb7446588b1050e 0x14ac0014d8b85ae 0xab405f834e9b1f 0x2fe0f981e90552))) (q (q (w 0x284a238c5bb08e1 0x2f8e36a819117c6 0x146441e83651391 0x12443758cb91376) (w 0xefc2038be29b23 0x133c4958d911196 0x256c377823d1236 0x9cc242866f0eae)) (q (w 0x7a413a85f70bea 0x22542e2893903de 0x361c48681c7129a 0xb2a203c19311c6) (w 0x332c147853f0736 0x364e37581f303de 0x101a6cac1671285 0x8f450c44079aa2)))))) (q (q (q (q (q (w 0x19ba50cc19311c6 0x17d42fb84850ea2 0x1da41f787809b2f 0x48434682850b3e) (w 0xd4c1cb82b5056e 0x64c47f81f303de 0x1da646581c7129a 0x101c4af8d971af1)) (q (w 0x7a46c3827304ea 0x9ce48d819303de 0xefc02980570ed1 0x8f450c88cb0322) (w 0x24340e3894d0d9e 0x15e0c988e30366 0x1d0437184cb1255 0x16cc02b85f70bf6))) (q (q (w 0x28c202bc91b04e6 0x17dc2fd873f0aa2 0x7bc0f98a19072e 0x1b8c51844078326) (w 0x1d02203c4070997 0x17dc2fd84070996 0x15c44a81cf1b16 0x15e0c988e304e6)) (q (w 0x15c3358abb04e9 0x7a40f7819304e6 0xa1c36480be80af 0xb5c16e88cb1162) (w 0x1b9416140bf91c6 0x273c14d88cb04f6 0xea41a980e70156 0x2fc57d88b10636)))) (q (q (q (w 0x7340e786b50bc6 0x1d3413a895b03a2 0x8f40f781e90cd6 0x9cc0e3819311c6) (w 0x157205fc0571272 0x15c49c80bf16b2 0xd4c1af8d2880af 0x7360e880e4817f)) (q (w 0xfb45f141d184e6 0x71c4a682730b66 0x238c16b805712be 0xaa2203c193112a) (w 0xaa2265c6930d46 0x132c264827b0d32 0x6f418588b102c2 0x101c6c48a131ae2))) (q (q (w 0x1b5413985b3047a 0xb5c02b895f06be 0x22540c8819311c6 0xaa60e3894d03a2) (w 0x64415485191ad5 0x253436a81d1112a 0x15c4af835f038e 0x7460c988e305ae)) (q (w 0x6445f18c0d1ad5 0x7440e788950553 0x9cc2d9835f05ae 0x238c0e3894d0daa) (w 0x74602b895f0326 0x1a64172871d1b05 0x17d42fd84c31b02 0x1792203c30b0dd6))))) (q (q (q (q (w 0x1464164895b1a8e 0x71c4a686d5080e 0x9d433581d11196 0xc2c13981ef03d2) (w 0x64c471823d0752 0x2bd2203c05712be 0x17d42fd830b0636 0x131463580de8993)) (q (w 0x132414d80ab0997 0x1abc14388b10d72 0xd4c165827b0d36 0x7a413a866b080e) (w 0x71c139841b03de 0x232c375819311c6 0x35ec3b1427583a2 0x17d42fd869b050e))) (q (q (w 0x15c4af819311c6 0xeb41d482c70616 0x8f413a81cf017e 0x257c0c988e304e6) (w 0x74446586eb00ae 0xb746b688b080af 0x232c3758057059a 0x15e0c988e303a2)) (q (w 0x1b0c060834b0e45 0x15c2ae40bf8a0e 0x2f8c25c8d6a80af 0x64e0c8835f0daa) (w 0x246c2678d411255 0x7bc0d781ad009e 0x15c0e28057038e 0x1d2465c839680af)))) (q (q (q (w 0x1b8c0f981ef0a7a 0x13c26241ad9356 0x71e3d487d8838b 0x1c420e7c04f0805) (w 0xd7c4be41d18dde 0x232c0c48a2884e7 0x17e42fb8b130b5a 0x101e1f584a484eb)) (q (w 0x38225cc0650fed 0x18044e644c98182 0x2b3c1c6455d8c06 0x1d26237865e8cd7) (w 0x100a139c6d504e5 0x5c444a4763809a 0x1da613f829882e3 0x148629086310e61))) (q (q (w 0x1f423c0c5091509 0x18345eb87d98ede 0x1c441d7842d03fa 0x300437785eb15b6) (w 0x167a4bec6b50d9a 0xd646074a1993ba 0x1b141a387e29463 0x270a542c5f50bf6)) (q (w 0x2a1445846558caa 0x63c3b54abb9036 0x9341d44af58f46 0x1bc426a870e98d7) (w 0x1bcc18987109a53 0xc5c18e8aba9a8f 0x2aee2838d2c863b 0xea2696c1fb1399))))))) (q (q (q (q (q (q (w 0x35b618f82498492 0x16526bcc2431399 0x35ee2fc85f50d82 0x197a6c0c79f0f31) (w 0x109432c4d83884a 0x159a212c6050e1e 0x36040cc4d8789da 0x1e9a6c5c62f1b03)) (q (w 0x28b26cbc36306b2 0xeaa516c629157e 0xc2c3fb8d998286 0x1d5c33a8d6f090a) (w 0x2ac43d84d6f92ae 0x1ac41638499156a 0x17ec6b4892b0dd6 0xa1c17286c50bf2))) (q (q (w 0x256c3ad89ac956b 0xc2c2838722935b 0x366e2fa85fb0752 0x22543fb80651955) (w 0x1b146cd824d04a2 0xd7c4d688e312b6 0x238c4ad8ab51196 0x17d42fb8d6f135a)) (q (w 0xd7c542881b00ae 0x238c4ad8ab51196 0x360c38749ad935a 0xea41878bf30c0a) (w 0x18bc1e988ff0bd6 0x1b3435a86ef0e66 0x195c6c3870e950b 0x1c9c329875f150a)))) (q (q (q (w 0x1bbc39988e30e0e 0x1c3e28c86cd0d6a 0x19cc3d885db1091 0x114041848500c2) (w 0x7bc2fb80c701be 0x28ac02b85f50836 0x1c9c0c9894d03de 0x20f438789570a32)) (q (w 0x232c1af89c1156e 0x1c3e4d688e31a9a 0x2acc06e805f0105 0x3094177841b03de) (w 0xe6420f8a2b026a 0x1c3c44a81ef03e6 0x14643938ab7107a 0x238c6a688cb1382))) (q (q (w 0x1b9c53f4083935a 0x2f8c542c94d0e1f 0x270428c84c107da 0x232c041892b11c6) (w 0x2b82041c9ad1a9a 0x225417780e5159e 0x1ec2041ccef0106 0x26b60728acf178a)) (q (w 0x250c06f86c11655 0x6240e085cd00a2 0x9342fc85fb0596 0x58c4ee4ab3851e) (w 0x17ac0e181c102ca 0x2dc06f49dd91fe 0x25344ee8051156b 0x22c404b8ab30dd2))))) (q (q (q (q (w 0x250a570c8e3049a 0x206c6bd8319141e 0x2ac05e80370072 0x70c6bd8d94941f) (w 0x37c028802f0062 0x93457087b1141e 0xbac44a88e31162 0x2b863ab8aba941f)) (q (w 0x37c08181150fc5 0x1a6c02680490262 0x1ba40d482cb0b62 0x107c0f985f70bf6) (w 0x45600985f90bea 0x7cc2fd81e9017d 0x256c49c80830bea 0x17424487f6817f))) (q (q (w 0x18a432e80bf01be 0x20f45078115129a 0x9341a9836506b2 0x20c4ad8ae112ae) (w 0xbac44a88e31272 0x2fc41183a8817f 0x22545708957049a 0x20c45888e305d6)) (q (w 0x1ec205fc95b1272 0x2b3c5274115816e 0x1226570895a883f 0x2534507c6e90b61) (w 0x1fdc44a824b0b7e 0x246c024805d00be 0x17dc20f80e51562 0x255c05f88e30bf2)))) (q (q (q (w 0x37a05fc9390912 0x32a405582510972 0x255c411841f939e 0x24e404188b10912) (w 0x5940b389788973 0x36240e1831d061a 0x2254179824d036e 0xae406c80d30972)) (q (w 0x2fc465827d06be 0x23fc2f5848912ae 0x24e404188b111c6 0x2aca05fc95b0d9a) (w 0x1bac4718d93057e 0x1ec20dbc2eb112a 0x2f6c26042bf9afe 0xd4c1b2883d0a7e))) (q (q (w 0x7141cd8ce28913 0x7bc34c869b1376 0xc646b986eb03e6 0xafc24483a90616) (w 0xbac44a824d036e 0x22c439385f50bf6 0xe6a0dbc8e30106 0x1ec44ec80a51376)) (q (w 0x39456780e11486 0x1c9c0f981ef036e 0x2b844ab41b78dd6 0x1cda0dbc1b703df) (w 0xfb428c85b51b16 0x1b0426284c31286 0x206c3f186930d32 0xc2c18e8319061a)))))) (q (q (q (q (q (w 0x17ac2fd81b3083e 0xd7c15c803f0bea 0x22c43668a2904fa 0x208c6c442bf8106) (w 0x238c15f8895049a 0x20c45881b71196 0xafe1858b20836f 0x2fc49581b703dd)) (q (w 0x47a05fc93912b6 0xac043807380e6 0x13c440d814b0182 0x1e3c398862d081a) (w 0xd646cb8bf30f52 0x7a41d783a906c6 0x1b3447f85eb082a 0xae54684ed0dde))) (q (q (w 0x1cc4399835917e5 0xf4c01582430cae 0x10b436688ff0bd6 0xae3778711131e) (w 0x6244a686e90595 0xd4c1ac81c113ba 0x62450741b78752 0x25f42bc8a670bca)) (q (w 0x159428c8ae3074a 0x121448d84010ce6 0x1440db824b0fee 0x25c14780b701be) (w 0x17d420d85f70f62 0x263c27680570bf2 0x22c435c84b10636 0x6de44a89570106)))) (q (q (q (w 0x17ac112816311f9 0x1ca0f7c6b911fe 0x43406f881b00ba 0xea41b181ef0156) (w 0x13b420a81e9075e 0x17406f4073807a 0x92c47e87f70156 0xf4039824517ae)) (q (w 0x1bbc47f85eb036e 0x22c435c831b131e 0xbac44a86cd0106 0xe9601884a6863b) (w 0x13b418e80c51991 0x22c435c831b131e 0x2f5c0f7431d8106 0x6dc055803d00e6))) (q (q (w 0x1bbc44a8acf01c2 0xc6c015831d131e 0xd3445886b90d9a 0x20c0f481f30e0e) (w 0x1ce49c88e3017e 0x2b3c070805f0229 0xc7403981b781ca 0x238c18d86b90056)) (q (w 0x2fc383834d1162 0x24e404181e903e6 0xac6c8892a8057 0x2fc47189390dde) (w 0x13540868d148057 0x273c39983ab089e 0xac465835f1382 0xc6c388898f085a))))) (q (q (q (q (w 0x17ac47180bf0dde 0x22c435c86cd11fe 0x2aea015c9390106 0x2ac408a40738eb6) (w 0x2fe1608acf01c2 0x2fa0f4c0cb14e9 0xba4039895b162a 0x3845218114817f)) (q (w 0x2fc49580e5159e 0x18469940bf85d2 0x33ec3ae80df0916 0x13b405585670aca) (w 0x10544398713139e 0xeea08ac6b90836 0x25346b8835306e2 0x2f4059838d0f62))) (q (q (w 0x7be26086cd10e6 0xc43738ae70b29 0x59c4a18d330806 0x17d420d887302c2) (w 0x2a120f9c4c10bf2 0x1440f981bf0322 0x22c40f78cfb01be 0x2cc4d641ef8106)) (q (w 0x7bc44a82f101c2 0x2bdc08a83271036 0x2fc4658d691256 0xac039895b0dde) (w 0xae49c80831162 0xac60982cd036d 0xd408f402b9272 0x20e09e83aa80e7)))) (q (q (q (w 0x24ac5ac87550359 0x24e4015895f1ad2 0x17642e781708057 0x2fe015891b0b66) (w 0x45601585d91235 0x246a0b8cd8d0055 0x363a0d6c02b0baa 0xae436b803f01a6)) (q (w 0x256c377831b1452 0x6b44ab86710eae 0x17d42f585f706be 0x1ae449c805711fe) (w 0x253458988cb04fa 0x16cc08a889502e2 0x1b3405f88b10056 0x175456e8956835b))) (q (q (w 0x15c2fa85f71236 0x15e01585b31272 0x6b449586e704e9 0x253458988cb05a6) (w 0x16cc08a889502e2 0x238c05f88b10056 0x359c6a9405780ae 0x15c4af86e1197e)) (q (w 0x17dc0b8894d0bf2 0x255a05fc02b0b66 0x2d643a8891b0baa 0x15c4af80bf1256) (w 0x1672015c9390056 0x18a454b80578d0e 0x45606c876a817f 0xaa0b8c3550f45)))))))))) (q (q (q (w 0x6d414c402b9aa2 0x1e120d6c3a9144a 0x261a0dbcbb50012 0x15c450541ef8da6) (w 0x5844da41f382ce 0xaf616982bc84eb 0x197218ec35d120d 0x2a921a6c44f0892)) (q (w 0x1a1c39943bb8a8a 0x106e3058710882b 0x1cc220fc6d117cd 0x1c42244c7230dda) (w 0x19644aa44b98de6 0x1796128865e8b7f 0x59c2f5c3190449 0x106e18f841a8beb))) (q (w 0x27322fbc2e91a45 0x2cea2fcc3f3031a 0x6a42d745fb85d2 0xdf40ad81f48c17) (w 0xac16282c706ee 0x1b5e01087888cbb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11419342045013421865759569559259480691822213349382),(3,222108194734179),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,235),(25,8117414159882394960005),(43,4538430527368699109414),(45,123709488013469),(52,9887945740058838016004),(56,544759511306613043529272934533),(57,8117454704923425013893),(65,2398355985748245864465),(69,999914026912923796),(73,8892344050210917433480),(95,38387748713329811161595942),(117,14499546182396724600850),(118,79327204186965461012833467434564999974414723166814212),(121,8117553784115361456276),(127,1491011),(138,119989097627488584571437060),(150,35062833733974056664997893),(159,711654512695975969),(162,131947905556497),(167,218259904036963),(168,224307217989731),(169,1148557008569901229),(170,1148557009375518910),(171,990907377279729725),(181,3726535067654991265837),(183,10773348923201055662084),(184,119687567144360528807575596),(185,1153054010859307153),(192,810742502202318980),(193,1026915284316102788),(194,1026919682362613892),(195,1026919682631049348),(201,314468205850217698272555229225),(204,10847144907794660253702),(205,631420149206582906963197501602),(207,8560118013149794607239),(213,819750800968704134),(214,19608465858292478390265315173784240169),(215,1035923583082487942),(216,1035927981531652230),(219,160627567726430197933219007417690433306628),(221,1148550411231920335),(226,1108003719927357575),(227,1652879341253935148),(230,128105454117033),(231,126457663250599),(232,572025879938302012),(239,9335178535359059173437),(240,1806001728584532012),(244,125908846616709),(247,34088551882774),(249,19275956131821928971878849371556880422),(255,4280113054993776877613),(260,5192923329947815094563755007525026),(269,292185285142941236237894541350),(270,563007134804353069),(272,4353683833214512521231),(274,270246767524872212),(282,609136625549358428175966994566),(283,579423041885843643565534822548),(292,4169256928723025199149),(299,277330607695589446404865884176),(302,8633945523490613641361),(313,4686036006804967137335),(314,90713400713236),(316,8855301951524280041616),(324,77078245219249011094184093),(329,4685765759487552249885),(331,92368976379944),(335,60480052568102),(336,9999810612),(339,846777897163456660),(340,35725578544924562989415428529248985129),(344,42207978943119045691711682398576197780),(346,279253966913847318),(350,531454996156563478),(351,103913848496181),(352,104465954168998),(356,572025880072405054),(384,67103426629303007033049230),(386,9076897086833086128283),(387,4612235521361185251373),(388,75564874335441879613825181),(398,292764215905869846),(405,8633945525140149616802),(406,8633945525139679756445),(408,8633927506343123763357),(409,9335106447525834768546),(411,77077913385024565917687970),(412,106115154485405),(413,20771479616327491572077834781940203566),(414,35667370430758769628995631),(418,9445872508950931742893),(420,9335106447525364908189),(422,508963938873499696),(442,120897230824728158263427102),(444,8633945526239057166495),(445,9408893426020367302818),(453,9408893424920318804130),(454,1040453574143000708),(464,16443285645),(466,120956212289669),(472,9076834030390989144198),(473,15099961385),(476,1507475),(477,1148557008301383839),(479,3837386668332997222408),(481,81917307691044),(486,80273342496835),(487,67),(489,4612235521361185349677),(490,9408924951217557463185),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(501,125358017388676),(506,3837386691974577709063),(507,12027736546106405347334),(512,117661570228358),(513,126457663250566),(515,9003038049645675249796),(518,15053020595190753755202),(520,923326993851793540),(522,572022031244877886),(523,932334193106534532),(525,4612235521360380043309),(526,986377388634980484),(527,69826371084375),(528,119860593524899),(530,37783433390990833404936269),(533,1293597046759004971236982133828322460260745252),(535,14462751817976295047214),(543,139103322169492),(544,140754468610253),(545,72544293960510362747117716),(547,12027736547755672788998),(556,38387748497130637547159574),(562,131957436235919),(566,12349145221),(568,31133566349611409837785129),(571,9445881521099197178046),(573,140752589652175),(580,5132053815797784654234915712122974),(583,1801489334743490578),(587,135254830178519),(590,4169459613796873543697),(595,14765555860),(599,138005085651092),(604,563013732343971899),(608,14899929286),(611,1135011022027219100),(612,1507485),(613,9076834030390989144212),(624,77380144848956864553558185),(626,9371954918370355814558),(627,572025879736934462),(639,1153045214363574429),(651,76171329655755785660235924),(654,1144031963700273247),(655,17047142519),(656,4686022498754864357455),(659,122407650373614628820762655),(686,2292182188181463838263381710028846),(689,4169459613797343305769),(697,9445872508951535780027),(699,15436906723),(701,309520677154868823049275588645),(703,10597091255186772397815503801025967503148503646252),(706,69826908086366),(709,9003060562145381228692),(722,131407277514886),(730,572019281996062790),(732,463926292795432998),(735,8854932610720404930640),(742,4169419059958408093734),(754,4169450606598088564753),(757,2398328960300848750612),(762,30527775274229687845625876),(763,140200686051494),(764,144296839210555928168030771995941166981159),(765,1148553157863202994),(773,74357498236005667501957255),(774,13429734148748914294828),(775,307042076661112988414421516332),(784,1153060607928934588),(785,1135039063399170220),(786,77078319244940828349309135),(794,13503521126143398363182),(795,1004372544080191591),(796,13503584176538181550126),(806,37783211921944217926385709),(807,1144046262788145326),(808,9335178524913699397813),(810,4686036006805369921598),(814,9076667380160534036652),(821,1040453574143180962),(827,77380661380308928101482672),(831,9335137994716412084412),(834,69825297104947),(875,3837174991453258162181),(896,9408947493956987871391),(897,74357940935341590908985522),(898,1144052860663316666),(900,4612172464368527114300),(901,12953510036),(903,15503966423),(912,1153060608667254972),(914,1148536116574019782),(923,69826371108926),(924,77077913385045457242562722),(930,1153061708313116862),(931,108313439240333),(932,4169450606597887303728),(945,126457663250575),(946,1751936540138848260),(947,1148555905367113890),(948,4279914873517609754660),(949,1787965337157812228),(950,1080989263283986504),(951,1751958533056086060),(952,1823994134176776196),(953,3318039),(954,1842008532686258180),(955,945855437886095507),(956,1031448023820116116),(959,3318037),(960,1013428127618293917),(961,3252503),(963,101709120962600),(965,1008926177124515936),(967,3318049),(969,3219749),(970,3252517),(973,3252519),(974,252559716987521837668862312452),(975,1769972931565568044),(976,14352044320389790793794),(977,1783483730447679532),(978,14794766178158820032578),(979,1819512527466643500),(980,1842030525603495980),(983,14899929159),(986,14942340130748496445506),(987,12950091770787864870978),(988,14610298737421724516418),(989,1787978535861379090),(990,120960373399685),(991,7932928714643804070023),(992,572019282063188035),(993,80273342496875),(995,9298023808193998979227),(996,756685010740740136),(997,1026900988382969956),(998,80273342496840),(999,864771401797632064),(1001,4353710855362367897619),(1003,1134987379439861884),(1004,1643872141999194156),(1005,1143994578694602878),(1006,1080944183911415920),(1007,963850593599782998),(1009,76473782561670216627486877),(1010,140754468872411),(1011,657604719426961424),(1014,8634116662475946909868),(1024,572017632325591071),(1025,3210026233591258038303),(1030,292764215905869853),(1031,819735405523927094),(1047,3984965149812410720297),(1048,711649014467035166),(1058,4612194980715517452305),(1060,15302303891),(1062,968382783885336742),(1064,572025878662783005),(1066,1035908187637710950),(1068,1008886589873487968),(1069,1153054010859290829),(1071,66498004196050639363276864),(1073,77380144839928223144255650),(1075,990907379360178324),(1077,9408979020254294057170),(1079,990891434696556676),(1082,571987942693019695),(1084,633902378470248625024578281678),(1086,77379812613882363310842020),(1091,571992890360979485),(1092,810728206269186100),(1105,32644834507256671550906388),(1117,122056462254143),(1118,69218235035286125534937148),(1129,9445818463007429746864),(1130,391848905400557599),(1142,626468390340754003970409906321),(1144,31435797858561011640344617),(1146,1134992872366907445),(1147,13221953669),(1148,15301681193),(1149,123709488226439),(1150,157908631861047200754963323571792169304070),(1152,292763116058705949),(1153,37783101282014371540017193),(1155,292768064330965014),(1156,77380144848956864486310063),(1157,563017031214735420),(1158,11274821689),(1159,8560329705973257527462),(1203,2398346976349900759069),(1204,9076870068535266418886),(1205,572025878461472799),(1206,779213455781740692),(1207,69825297276990),(1208,1148541614803255489),(1209,113260906135695),(1210,292185285143004287182836121622),(1211,572025878662799391),(1212,11601851321933478112127283614826985679610540244996),(1213,1071984270166614182),(1215,1153061708313116883),(1216,8560329705973257527465),(1217,66498963570875804693971084),(1218,9445872508401713160340),(1219,531458844581601302),(1220,3210012722792375951391),(1221,1153061709319864540),(1222,140202632470738),(1223,572025879938170940),(1224,981885336094474395),(1225,8744567407048492089396),(1226,9445872512251077689564),(1227,139647976980532),(1228,4353927054535982620742),(1229,9408979022452780179644),(1230,14765670581),(1231,3800484173536549052457),(1232,9408979022453115945148),(1233,1148541614937571521),(1234,1148541614803132575),(1235,5192928280801277920932169986097311),(1236,140202162667679),(1237,17114521759),(1239,1148519072331514015),(1240,1148519072331612319),(1241,101709120978984),(1242,30240126828564),(1243,968378385838825650),(1244,572025880072536158),(1245,1108009217821393055),(1246,572025880072536126),(1247,9445881522748867313852),(1248,572025878461554743),(1249,69827377872958),(1250,9999646748),(1251,8633945523490613698722),(1252,69827176415294),(1253,1130473333377974334),(1254,262470492037476332793191841836),(1255,32989040254996),(1256,64987068543702455215489078),(1257,139103322169525),(1258,463926291520200745),(1259,855785096552456327),(1261,77380144857964065217847501),(1263,139102315061396),(1264,101708449873960),(1265,1053947328648847525),(1266,9445872508950931939516),(1267,4685765759488022151200),(1268,4280113056093489889316),(1269,1044936279962443912),(1270,1153060607592603709),(1271,123709488152735),(1272,572022030372397118),(1273,116010826260646),(1274,572024229194031135),(1275,9445872500154973159629),(1276,1148519072331612326),(1277,140204712927420),(1278,128108541542441),(1279,572019281996005438),(1280,9371806280889343991966),(1281,9445786931761113522373),(1282,38387748713329811161628742),(1283,15436415081),(1284,101167217746056),(1286,9408979023553500029150),(1288,995364245313847356),(1289,4685765759488022167590),(1290,13540387581146570522690),(1291,2271904730338006202848682145497134),(1292,1315888263718934519309604655732203339942871044),(1293,9445881522749001547998),(1294,35667111960142563879755798),(1295,4612235521360111607837),(1296,4279914871868275204132),(1297,309520072839564499570345345060),(1298,4353710855362368151590),(1299,4353724369459785146406),(1300,571992890495377446),(1301,76774980764688875326267534),(1302,38387748713329811161399358),(1303,75566866777478066511241399),(1304,572022031244599355),(1305,1031424932129947781),(1306,572025879938302044),(1307,4686022498754260033567),(1308,1153060606586691772),(1309,8855464076159572877366),(1310,633898146676441616215547707565),(1311,9445818464106941382829),(1312,3210026233591257939999),(1313,968375087236456583),(1314,2576175541550174941237294320287793),(1315,4612235521359776161861),(1316,9408893443614701092999),(1317,9002880406064719110308),(1318,8634116660276118233255),(1320,108312969494662),(1321,9002839869819446468756),(1322,79172421296209),(1323,9335097462319832473764),(1324,1139537163991171100),(1325,9445881522749001547966),(1326,134154512211989),(1327,1044961022799282309),(1328,8855148793948214386743),(1329,563017031214735452),(1330,9408965508355497320607),(1332,135254360342623),(1333,8117414156583860076691),(1334,7674638263315883761806),(1335,563013731270230067),(1336,37783211921946417150992404),(1337,1098993767732551813),(1338,125908846542981),(1339,100615985537171),(1340,2398346976348961243153),(1341,16980263069),(1342,4353724365611360108575),(1343,16510599383),(1344,995364245313847404),(1345,7084252354570109820981),(1347,14764515349),(1348,1013430876867518663),(1349,134154848600212),(1350,572025877991792671),(1351,4280131071041755045924),(1352,77380587633871627382128813),(1353,9445818464106941358256),(1354,140200014946463),(1355,572024230469492830),(1356,1144019871287582878),(1357,633897844481704544926036197520),(1358,9076811512392852299974),(1359,633901773896676373164203933900),(1360,135254360244371),(1361,118210789040275),(1363,604186074354943536044875022504),(1364,9076694401758298259591),(1365,1144046262788087982),(1366,314470321470415540720478142508),(1367,8781695141208258961583),(1368,12349399175),(1370,1204360),(1371,572025877991710751),(1372,609136625549358436973200851078),(1374,633898146528692004547632316573),(1375,4538430527368699109446),(1376,1153054010859307215),(1377,1153045214095081631),(1378,1153054010859249871),(1379,1026919682966593668),(1380,860257356205703262),(1381,134154512957573),(1382,12349153413),(1383,1507461),(1384,13154549853),(1385,77380513828852892930859183),(1386,633898146528692006746722853026),(1387,8560118013149324804231),(1388,4686036009552672440351),(1389,69827377725500),(1391,121504558719036),(1393,69827377741886),(1394,9408708773487305965734),(1395,135256373706967),(1396,16846143703),(1397,1040435979876753589),(1398,15435898921),(1399,9297978754048064987190),(1400,34564065937773841473771403008355123332),(1401,9445872513900143747260),(1402,17613609726801645310645872814238875652),(1404,9076843046387410083975),(1405,1507509),(1406,14094467253),(1407,122604070346814),(1408,572025879736934494),(1409,1022418282630906004),(1410,8781690634858913120422),(1411,14430011573),(1412,1153051811836035277),(1413,9408911461862038323366),(1414,8892371100950437871782),(1415,1026921332502495364),(1416,508966136420106257),(1419,1040432681274720391),(1420,3726535069854014447636),(1421,140202833797330),(1422,1040432681274720425),(1423,1107986675685302447),(1424,81917643251765),(1425,105565330546729),(1426,35061247097784547854753812),(1427,1153027619828457647),(1428,1099003667498041476),(1430,633896029395834128106962305183),(1431,118209849516195),(1432,12349513891),(1433,1153060607928795284),(1434,9335106449725394895010),(1435,140752589652063),(1436,9445746345482826522686),(1438,16577396869),(1439,100067638190121),(1440,633901773896676369315980345541),(1441,12080308276),(1442,3578961118364319547423),(1443,9298194926832661831741),(1444,1134992872836702269),(1445,16106987561),(1446,572004985123282975),(1447,4279914871868275204116),(1448,572025878662840349),(1449,101167217844371),(1450,77077654905422054654574754),(1451,4685765761687112384543),(1453,92368977051688),(1454,16107995241),(1455,100067638255673),(1456,8855473082259450224692),(1457,1144014365272825887),(1458,4169256928722756567057),(1459,292766964819157021),(1460,828761849185247365),(1461,1080989267109158966),(1462,139653278580841),(1463,125354929627166),(1464,15301746793),(1465,125356540239926),(1466,1135039062794535017),(1467,810733703222796349),(1468,14362787959),(1469,16913301621),(1470,9445818456959444811983),(1471,77078245480481981489201327),(1472,138552827412577),(1473,819741998432395327),(1474,15302295669),(1475,5192923331761572848966106965835986),(1476,14362091606),(1477,125356406022196),(1478,138553766936681),(1479,2398328961401501245469),(1480,9408979019154983493822),(1481,3726512549656854413353),(1482,9445881489759491457199),(1483,9445602261634725052591),(1484,1098999269451530309),(1485,4612172464368527310884),(1486,118209849516167),(1487,9445881522749001416894),(1488,1753185),(1489,4353927053985890770982),(1490,968371786755506323),(1491,118209647952019),(1492,508963937866604583),(1493,9445872510600199241915),(1494,2398328957552673685533),(1495,14765711541),(1496,35667149065325183895003177),(1497,1801492083522560018),(1499,981897982156210240),(1500,122060220457095),(1501,35665377961693286171328519),(1502,1144034165945630846),(1503,9408924951217557602463),(1504,4686022498754260066335),(1505,62129588469840),(1506,122060220211335),(1507,1148518522240155807),(1508,138546250604604),(1509,572025879736918076),(1510,15302434957),(1511,8412706204990915911837),(1512,68727262240860),(1513,118211393142943),(1514,563013731270230075),(1515,572024230804594735),(1516,9408979022453853921468),(1518,9408979023553701462238),(1519,1040455223410417811),(1520,522476387627212836),(1521,314468205850141137078889930793),(1522,35665377961693286708404262),(1524,563013731270271035),(1525,4353900032388126400519),(1526,4280131071041889673252),(1527,4280131071041889673284),(1528,69825297129531),(1530,9445881516150925017278),(1531,1098999269787467924),(1532,851216067862134816),(1533,9445872513900345000045),(1534,4612235521360849674285),(1535,8634089656273022886021),(1536,4686035980413735206944),(1537,14905446628855839596585),(1538,4989943235028163125460161620418568),(1539,9076838520244908998791),(1540,14430027871),(1541,135254830145715),(1542,14429184071),(1543,572022031244574779),(1544,15053047628335000698926),(1545,15100870713),(1546,4685765759487552380960),(1547,74357830281905344559374511),(1548,981902380337037398),(1549,4685909879624235917343),(1550,9371954918371362455710),(1551,8634103167071704154309),(1552,73753109099659451629682836),(1553,633902378211985201893505482950),(1555,572024230267830327),(1556,1004420922859913246),(1557,3837386691973973729321),(1558,8892384591956164354210),(1559,1108012516356276359),(1560,2398328961401165709343),(1561,140752588628049),(1562,1144046262788145329),(1563,8117490733720443977873),(1564,1153061709319905485),(1565,1144046262788169902),(1566,42374213577183544972308164667814297758),(1567,4612154448320548937801),(1568,130307430326404),(1569,3800322043949963690031),(1570,35667111960142563879600135),(1571,4612235521360849805365),(1572,727939573918184966781059522583),(1573,62871669684270893469147278),(1574,4685765761687112572960),(1575,1107986125593821247),(1576,8302021208909202718854),(1577,5192928283521803777459651633201326),(1578,633902378470239620021729198242),(1579,122604070322238),(1580,76473782561672966145056988),(1581,11274756136),(1582,139103322013844),(1583,9445872513900143747292),(1584,37783101295547711215902773),(1585,74357719601440899483492518),(1586,135255031472287),(1587,4612194982366663966780),(1588,995399429887311988),(1589,4169256928723025199145),(1590,117659019059240),(1591,1044961022799061125),(1592,14362673192),(1593,76473450475217251330351266),(1594,855780147139395729),(1595,9076870067985376010409),(1596,126458804101254),(1597,9076834030390989086854),(1598,76168525313752434586665000),(1599,101166412365959),(1600,8412679160296561352741),(1601,11275083816),(1602,8892402627796626940069),(1603,572019282331623472),(1604,572022030170832955),(1605,846777897163571348),(1606,73753367372096930460377261),(1607,1080956276592681000),(1608,9003074085041173471396),(1609,16510542022),(1610,134155184300228),(1611,1153060608667295932),(1612,157907634940050362068058663730895401402374),(1613,9445881514501254660255),(1614,77078097838972647616594086),(1615,122060220809399),(1616,75566940623003906559590578),(1617,37783101282017120319086633),(1618,6604456828933901819924),(1619,134155184259205),(1622,2398315442904628437009),(1623,9445881521099398504670),(1624,4611978782643293773853),(1625,139103322128580),(1626,134155183751315),(1627,999920077985431700),(1628,14899929271),(1629,999914030134444191),(1630,9445881516149314142367),(1631,9408911461862038323398),(1632,123709958094929),(1633,4685765759487552249873),(1634,1107986675685179539),(1635,13221658757),(1636,14765162629),(1637,122060220588179),(1638,9445881514501254799550),(1639,9445881516150522241214),(1640,2398355983549021290525),(1641,1153061707440644304),(1642,70126220762173494038659208),(1643,1139548160517439645),(1644,35062575263357854942568468),(1645,17047535735),(1646,127008023134406),(1647,135252212621487),(1648,12953395348),(1649,968378385771675814),(1650,37783211759812981872107540),(1651,139103322128532),(1652,1148557009375502556),(1653,1153045214564835473),(1654,135254360342735),(1655,1581237),(1656,134154513129620),(1657,1148544913002610895),(1658,2398355983548215984145),(1659,123708817047700),(1660,122060220784775),(1661,122060220301447),(1662,3578961115065449054239),(1663,76473561187228334476247204),(1664,1139543212782297220),(1665,1139534415682830529),(1666,4611978785392207241236),(1667,567035779970073751706629742642),(1668,5497652184511328722994),(1669,8560158541697680457863),(1670,16980304029),(1671,134155116699796),(1672,292764215905853460),(1673,116011430297783),(1674,262472305979671133941301526556),(1675,2398346976349430980625),(1676,671072082297528349),(1677,1212425),(1678,9408852908469007302810),(1679,77380144857966262831538351),(1680,1153061706366836926),(1682,1108001519562064055),(1683,140204713017569),(1684,563013732344258651),(1685,101167217918116),(1686,2150158270771006118243477641109550),(1687,1040457421293019305),(1688,131956831232073),(1689,8191322755907495968900),(1690,5192923331761572821935160869372066),(1691,106115624263846),(1692,1135012671898681519),(1693,38387896309805347112812623),(1694,8560329705974398263431),(1695,13503521126143398363185),(1696,14430027959),(1697,2398355985748245864477),(1698,4611978786491785797661),(1699,563013732343963701),(1700,1071983720276615337),(1701,6973391708208868245540),(1703,1153027620231151785),(1706,74357830308926942525276326),(1707,9002961468658854166676),(1708,1507349),(1709,12349235336),(1710,9076870068535266394247),(1711,1004372544281559102),(1712,7932924180254293934142),(1713,9076766473642228817982),(1714,117661570228361),(1717,38387748627738325342937126),(1718,4612194960923569881133),(1720,35667111987164711735435305),(1722,463904850171043881),(1723,12349415559),(1724,18777495598732707710884520403124232236),(1726,139103322169540),(1727,139103322169477),(1728,262474118076930293647676858374),(1730,104465886945446),(1732,571992890830938160),(1739,14905541226988472623148),(1740,2398355985748245848081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740116,get4 s2740116 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740116 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8923c4c2e5119d 0x2f023d8c163062e 0x18bc39b47f78dee 0x208e1b48c889037) (w 0x59c13e816312f1 0x18ec2ba8cbe907b 0x1b942fd48738bb6 0x1e00386908bf7)) (q (w 0x1da244ac6e50595 0x24c3f447698626 0x232e1228bac9163 0x238e36087190b29) (w 0x23fe3ab875911b5 0x236a48dc75b127d 0x23a2495c74f0e9a 0x70248dc92b1236))) (q (q (w 0xc8c112493980a2 0x18ec23b494382c6 0x15d431d8d54929b 0xe043a149578dc2) (w 0x6442d0495b8dca 0x22a43ab88b292bf 0x1ca4314800692f3 0x1ca610081c2800f)) (q (w 0x163a4bec6a50b1d 0x34c3e949ad8bb6 0x2766126865e8fa7 0xdea4d6c5751359) (w 0xac0fa437b8056 0x27760158a0283eb 0x1fb21bcc02b06f1 0xac1a447ed8056)))) (q (q (q (w 0xcc601583308693 0xcb2195c02b0655 0xac4d3432d8056 0x218e0158862934f) (w 0xe2a4f1c02b13c5 0xac56a438b8056 0x282e0158b2c9407 0xcca507c02b1669)) (q (w 0xac15843338056 0x293e0158b548563 0x822008c02b0021 0xac12e42098056) (w 0x5e015801684bb 0x292200dc02b0035 0xac6104a498056 0x2a160158c1e94cf))) (q (q (w 0xcda552c02b1859 0xac39c43378056 0x2ace0158c728e73 0x23b255dc02b1579) (w 0xac69a48ed8056 0x2b560158c54957b 0x2ffa4e3c02b138d 0xac11b4add8056)) (q (w 0x29360158a4c846f 0x218a015c02b0335 0x44444419b8eba 0x2bde1ad87a695c3) (w 0x222589c68b0e21 0x6c3eb4089829a 0x6c00b8854829b 0x5c5704b158022))))) (q (q (q (q (w 0x98c1bd4ae18036 0xaa595c3c50796 0x1aa43a14b2d8726 0x2cd637283931362) (w 0x1f2259dc32f138d 0xf225aac0110036 0xcfc197837b138e 0x271a595c74f1656)) (q (w 0x2d661e583c506ee 0xcbc50789c7172d 0xc0409b4b5996b2 0x1a2c14c407f80fe) (w 0x5463d481508603 0x53600880170299 0xa6464c81f90751 0xc3418b87a6972f))) (q (q (w 0x2ed61908804975b 0xab2180c3010e25 0x4da5e0c15d02b2 0xe545bf446588ca) (w 0x189c3a243958dc2 0x96c13281f48e8b 0x1ac07881f496ff 0x2f6e1a4811f023a)) (q (w 0x7d23c8c79102dd 0x15521c4c38f0712 0x15565cf8a5b08c2 0x72015c38b0055) (w 0x2f9e008801b002e 0x1aa40d0855318a5 0xe4c4d889af166a 0x82c39045538dca)))) (q (q (q (w 0x8de0778236966b 0x5740ad89f9109d 0x2fce1478b1c93f3 0x7d25aac01716a9) (w 0x90c1d6437786ee 0x1ab44c04bff86b6 0xd4c09b4981963a 0xf2c1318378983f)) (q (w 0x271c5054c219a9e 0x1d6c610833f065e 0xdde1be83769417 0x1cca610c1f9075d) (w 0x6411b4c258c5e 0x34bc5558c76846f 0x80414c4c2d8dd2 0x1ccc69f83a898a7))) (q (q (w 0x2aee3ae8aba98ab 0x31ce3ae875711cd 0x196a63bcbd70751 0x177c4c04c898c5e) (w 0x1844360897c9303 0x16ba4becc5f0bc2 0x2aac2d64ab99572 0x32ae1c88abc9953)) (q (w 0xa1c529865d0561 0x34be6b281da9a47 0x16b269ac17514ad 0x1d9c144463f8c7e) (w 0x3e4628428983ea 0x1916322867481f3 0x2afa628c75718bd 0x17842c84abf8c52)))))) (q (q (q (q (q (w 0x17c3ed4d3f8c22 0x2a7c584871a9a9b 0x1ccc31385ac9613 0x32265eb8c889a9f) (w 0x1cca19dc6050675 0x1b845064d518446 0xe5c3a14a0d8c8e 0x13f42858ae0872f)) (q (w 0x11745bf8d2e9aa7 0x2c744c0828d12f6 0xd8c63b497b8342 0x31de1f785b49303) (w 0xf62697c6470801 0x8ac0d84aa99552 0x18320d8c1dd03b2 0x1e3c3d341dd8fb2))) (q (q (w 0xac0f185528f1f 0xe3c165455385d6 0x355619683ca8fb3 0x352461682390581) (w 0xc5c0b74c2d8342 0x11626b3c29b053a 0x2bda22cc27d059e 0xd244d04af786aa)) (q (w 0xd944ff4d698a1e 0x5d43568d3e9adf 0x1b0459685531362 0xd245bf89088aa7) (w 0x2dfc4694335866a 0x178430883350ae6 0x234e1a4871e866b 0x2cb60ac8d3f10ed)))) (q (q (q (w 0x82241ec1651079 0x59c2c04209845a 0x54c1bd422d8ae2 0x2e7a69fc7430b03) (w 0x2e7e37c874108c2 0x228a6b9c94311f9 0x316a4f6c22513da 0x1b0467f4d7b85be)) (q (w 0x211c2e8886919ff 0x360e2d9815902be 0x76a6c3cb4b1115 0x2e424e3c9eb138e) (w 0x172449949eb8c92 0xddc3f64b919276 0x271e52689c69b17 0x16ba117c22f155d))) (q (q (w 0x14e44c84a4d9952 0x27aa098c1370262 0x2646507833f06f6 0x175c0d98d8310ed) (w 0x4400b87cc93d7 0x15cc5524ca98036 0x360e30c81f48ae7 0x363630c82070ce1)) (q (w 0x7d2631c6e918c5 0x16ec5f643098612 0x2a9c102859097db 0xa0413f8a18840b) (w 0x176c64842818d1a 0x46610a81189433 0xc22648c7711759 0xc26391861f0712))))) (q (q (q (q (w 0xe2638d86a5154d 0x2a7a213c4270c1d 0xbec1a54437886e 0x10de21b871a8c1f) (w 0x295a3ecc1a50fb1 0x2aba52bc61f166a 0x119453246498c92 0x58c14c44658726)) (q (w 0x1f6637487d894cb 0x16ba029c0530381 0xa1c5194a9f87fa 0x275e17589d69467) (w 0x67a56bc2eb15ad 0x1b344dc419f85d6 0x28d635a8a34966b 0x1ec23e9c6df0fa5))) (q (q (w 0x1b6422c47b185b6 0x2cb60af8b2c88b3 0xefa60bc6e9182d 0xb4423843bf8b8a) (w 0x257e36e895e88e3 0x1482183c6bd060d 0xcc414445218daa 0x311e35e8c468513)) (q (w 0x2d6207cc01301f1 0x646c54b5985ce 0x193635e864c9b17 0x27426c7c2d1133d) (w 0xb545f149d18566 0x364636c8d6a97c7 0x1fa335c53f0cd5 0x17b419d40138026)))) (q (q (q (w 0xcee2f6855c80ff 0xac205fc6d5017d 0x65410d42b19782 0x64e16a81928437) (w 0x25ea116c5bb0459 0xbac2a9455d8bbe 0x25ee1678b4e8aa7 0x1a4f3c2d513cd)) (q (w 0xf442fc40078e5a 0xc26360830887a3 0x20f22fcc6d91ae1 0x2f84215472d85a2) (w 0xe35e80028857 0x328a41ec6c11659 0xba46c54b2d85b6 0x4e20c801297c3))) (q (q (w 0x8da651c2f11415 0x1b7410d42378166 0x8b635f822c8437 0x17e2184c3490611) (w 0x1bf46c145f985a2 0x35ba6c1c71f0e42 0x13f45844d8b8a5e 0x1aa41654d938df6)) (q (w 0x71c31c4d958d3a 0x18e61748ab2838f 0x15a2030c06101bd 0x23e44454ab388fe) (w 0x366c2e788909b37 0x323c6c3489191f2 0x27ac4234c8f9696 0x28641058aa693d7))))))) (q (q (q (q (q (q (w 0x16dc4a94d878aea 0xbac0154d9b9292 0xccc5d581f48057 0x16dc48b4bab8d8a) (w 0x170c4a04d9d8b9e 0x2c2a6cecd9d122a 0x56c0af887f0c76 0x24742de89169617)) (q (w 0x27b60b389ec9b3f 0x19fa6d0c6fb0e35 0x368e2ed86111b0e 0x277a6d2c47f0ac9) (w 0x266a6d3c0b9092a 0xdc2534da99322 0x6e60dc82249b57 0x1b0c37c8a911315))) (q (q (w 0x36b612f83c69523 0x36be0ae815b058d 0x24fa60ac23f1829 0x4da6d8c7570e96) (w 0x36d62a18db380fa 0x36de10081f90cbd 0x8261e282090795 0x16c21bac1e106e9)) (q (w 0x2f9a61dcc3b08a6 0x2f9e28a85010a22 0x36e62ba817b14bd 0x10c26ddc43b0949) (w 0xf8630083e108de 0x10c618883230f4d 0xa6a6dec43307d5 0x2e45354dbf84fe)))) (q (q (q (w 0xc5c610822494d7 0x336635f8cd89843 0x312622c8c491451 0x234e361851511a5) (w 0x114c2458add07d5 0x1bb46a74dc18866 0x16c26a7c69d0d4a 0x175432c4dc388ae)) (q (w 0x5c00d83d69b8b 0xfa41f28dc78842 0x6c1ed84ac9b93 0x108400b8011150a) (w 0x2a161ef88f0895b 0x2b826e5c4931b91 0xd2a6e6c5010a22 0xc404742ff85fe))) (q (q (w 0x1e72047c3eb006a 0x28a406c824d0486 0x3122121c4591b12 0x2c23cdc7a30f36) (w 0x1d961e787650efa 0x1df63b280250531 0x31261b7818b1449 0x15b42fe846913b1)) (q (w 0x1dc0984dcf8e36 0x4c61758bf280ef 0xd225f9c0ad0ee1 0x1f8c0d485b10c96) (w 0x1242f485891b92 0x1ba4361801515f2 0x317440880df0f9a 0x124c24a86ab0d4e))))) (q (q (q (q (w 0x162662e8cc719ce 0x21623f1c2e901c9 0xf5a6e8c0b7018a 0x27cc6538cb31aee) (w 0x141c37486c31b5e 0x9e26d7c1310342 0x344400e42799532 0x1e40464a99901e)) (q (w 0x8263ad820880f3 0x90a688c3191029 0x1ae44e78299004a 0x90e22c80d304fa) (w 0x1a5ddc0d91775 0x303c15c8735096e 0x1cb43b883690dee 0x32ca25bc27d1776))) (q (q (w 0x6c21083db07ae 0x1f9424080170022 0x1d5c283856d08f6 0x2a3e5478b929ba7) (w 0x2ac5cc4dd582ce 0x27b636189ed11e2 0x59c4788a870449 0x2e663d48c10950f)) (q (w 0x304605680af0ee1 0x23f26ebc3eb1965 0x30442184dd9807a 0x30463608a188863) (w 0x12926edc27d1725 0x377636185010926 0x28726efc4550ce9 0x176c6c34a1d84fa)))) (q (q (q (w 0x78c0f3839c9b0f 0x108424986b09bc3 0x1ac26f1c15d02be 0x2a442bb834b05fa) (w 0x1554280849319d2 0xbf637c86c302aa 0xd2e30c82070ce9 0x15de45c83191011)) (q (w 0x190c38f88d305f9 0x1b0c2aa8a5b0a02 0x11541a542fd8df2 0x155610c82568697) (w 0x317c4be86fb1b91 0x25f61ef882e91a7 0x191252dc4cf1225 0x317e1978a0f154a))) (q (q (w 0x1b9456a834b1435 0x235441b434b8c82 0x14dc6574ad5997a 0x379e26789209bcb) (w 0x2c3c62e803b1a55 0x2c3e063828705ca 0x5a60b483e30b05 0x32f21f1ca0f1b05)) (q (w 0x173c4894cbd870e 0x14443c54d839266 0x37ae4698de98a02 0x34d45bf890903e9) (w 0x178430886a50dfa 0x9b44848a0e8dfb 0x37b626788d69213 0x31743578b6907d5)))))) (q (q (q (q (q (w 0x141c4ce80c705de 0x1b0c6538dd696d3 0x1bf44694dd78a0e 0x37be6e884a88dfb) (w 0x6c6f8c3db1965 0x29246e484210022 0x18742838d030a6e 0x29ec17f4a499a4e)) (q (w 0x26842498d1d133a 0x129217fc6c30a0e 0x1104210801707ae 0x364c35380c5016e) (w 0x1b0c58489850ada 0x17403c49a18a0e 0x141c23d4079883a 0x364e1fe85b09a3b))) (q (q (w 0x10da0d3c64b034e 0x141c36189711492 0x34c46cf44378df2 0x141c23d89a08c97) (w 0x24e611e893892e3 0x1c7c254830b1a11 0xcd46f549a18d86 0x2d046ee433590ca)) (q (w 0xf6a5a0c6c30df6 0x15045064d098842 0xd161a28baa941b 0x296a0f9c19103e5) (w 0x9846254a5b899a 0x17f4547426183c6 0x1b0c38f898b0616 0xa7a547c6f902ce)))) (q (q (q (w 0xa7e35b8bed036a 0xa7a5d5c4cf1115 0x238a14fcc870c52 0x446e4801b07ba) (w 0x238e2888501002e 0x2fea5f6c2e90791 0x64405f4c4b8dda 0xdd61138374817f)) (q (w 0x312e54b8c4b190d 0x321c2fe85e70711 0x2fea1c4c6c30b2e 0x1b0c4f68dd50d4e) (w 0x63420f842a93db 0x348a0c6c6290ae2 0x335a215c0c705ca 0x2662221c5150886))) (q (q (w 0x9821f9c62b07e6 0x89c31a407b80f6 0x986344896f0e62 0x2404610823f11f9) (w 0x44408689ce8c57 0x1a263be89ce8c6b 0x1cc639b82230f35 0x13823bec0b70fb5)) (q (w 0x34c08a44e18eb2 0xd6c1aa8d8081a7 0x16fa08ac9070576 0x2ffa2dfc5ed0bde) (w 0x170c46b479b85ae 0xf742c7496f91be 0x6c6e48011002e 0x19c43f2844108ae))))) (q (q (q (q (w 0x1b0c136875909c2 0x82c30749998c22 0x145417e834b11c6 0x1d2c6748553137e) (w 0x20f430886c30dca 0x170c49042fd8ca6 0x170c452434b92a6 0x172446e4553915a)) (q (w 0x374c52d48e391ca 0x2ffe26788be97f7 0x308652d8bfb12e1 0x3682524cd1d1491) (w 0x110432c8ca90bfa 0x18a423d856d08d2 0x1b0c2678921123a 0x29265248507191e))) (q (q (w 0x187423d82ff176d 0x2a462838d271522 0x245a524ca491bd9 0x30845248ce9899e) (w 0x37b2524ca5b17f6 0x292652d8a490eb6 0xfcc186818d1241 0x17340b389ed151e)) (q (w 0x133c48e88a5122a 0x1b445c28507079e 0x304c5fd8c8f1756 0x26120c6ca4914b6) (w 0x2fec0c683f3818e 0x1be46e7418d94b6 0x14ac0fb84268b9b 0xe246438563083e)))) (q (q (q (w 0x173449086291896 0x133c445891d049a 0x323c3618707079e 0x296c5fd85790a0e) (w 0x37221c4c18d1492 0x267462e849308f6 0x6341c48507018e 0x2ac66c418d94b6)) (q (w 0x107c51883d08713 0x180c30085b50b3a 0x24842b88629053e 0x222c48e8919122a) (w 0x2fec64786d1099e 0x296c0c6874d1492 0x163c3558cb2853f 0x15942a185391b92))) (q (q (w 0x158c41985fd08d2 0x141c3618d8b190e 0x24744908629049a 0x1d3414f84cf1116) (w 0x2fec2f38c8f031a 0x219a0c6ca4914b6 0x634674429f8182 0x1be43a68b08831b)) (q (w 0x25c21e8c5070d86 0x31dc474441f8eb6 0x239446e83d111ae 0x109e52d8bfb083e) (w 0x167645f8c771199 0x31122e6c3191a85 0x2bdc3d1877101a6 0x27fc48e40d386aa)))))))) (q (q (q (q (q (q (q (w 0xd7c2678459096a 0x16d425989fe8c03 0xd7c259c4cf123a 0x374c1e88921122a) (w 0x109e2678a5b084e 0x180e07280b71a99 0x2fec52d83d11bcd 0x2dc2dc87cc93db)) (q (w 0x275c56780e10312 0xd4c2ce8d8505d6 0x133c48a44b38966 0x2fec4f684b30b3b) (w 0x2412213c18d084e 0x242442f44b38f82 0x1c1c283867f11a6 0x20f430885e10af2))) (q (q (w 0x24245ec45b98ca6 0x16e446d893f1bd6 0x36c430885e10d86 0x230a2dcc653107a) (w 0x24fc6f582fd15aa 0xe7c6d882950962 0x1bf462842fd8b72 0x19fe329883d0a0e)) (q (w 0x26fc3208d8d0c1d 0x24fc19a8deb05fa 0x36c42dc839f0cfe 0xa5436185e10c22) (w 0x2a4468e843685fb 0x82459d83c8866b 0xcd4474887f05e2 0xbf43618a5b0a0e)))) (q (q (q (w 0x24fa21bc4cd1236 0x16e643288db0b02 0x377443e858d0e35 0x156450786fb1682) (w 0x282c23d8d030412 0xcd4474887f05e2 0x246c21b85b90a0e 0x133417e86c30962)) (q (w 0xbfc6e48c5c85fb 0x187c283874d08f6 0x10846f843359a4e 0x2dc06280171b92) (w 0x1d3419a847b05fe 0x349c30f861d0a0e 0xbf41cf8de705ff 0xbf652d818d084e))) (q (q (w 0x235c42e8ca31065 0x1d6c5ac4335899e 0x133c46b88bf10ba 0x10dc5a68334886f) (w 0xcd617e8a5b031a 0x1f3221bc7570cfd 0x2dc06280e500be 0x180445f82eb01c2)) (q (w 0x10dc19a82fd099e 0xbf60c6842714b6 0x5e44ce82ef1aad 0x133c150c8a50542) (w 0x296c28382fd0d86 0x17320c6c18d084e 0x63467442fd86ca 0x16b40278400831b))))) (q (q (q (q (w 0x107c6f643358b56 0x20ba213ca5b1ba6 0x1a9c1ef88f103be 0x141c3618ce718ba) (w 0x3042fa881083bf 0x245445281df0156 0xea20efcc131116 0x133c0ef455986c6)) (q (w 0xf420efca5b084e 0x1cc21e8ca5b1ba6 0xd7c0b584b517e2 0x248413e84591452) (w 0x133c48a8919114a 0x6cc0c6859707a2 0xf4621381df05ae 0x109e45f82eb1b5d))) (q (q (w 0x77c52d818d099e 0x19446f641df87a2 0x77c283899d0d4e 0x1d346f343d194b6) (w 0x296c0ef8bfb07e6 0x370422d856487e7 0x2c1f38235095a 0x124c35586a1018e)) (q (w 0x362211ac5e9133a 0x133c445891d049a 0x8d462087230616 0x2c3c0c686c307e6) (w 0x267435380c718ba 0xf4452d81df0a0e 0x77c5878bff17f6 0x1a9c221423594b6)))) (q (q (q (w 0xf9c63f841087a3 0x2da44248c5d1782 0x77c52d86c305de 0x77e0ef80c7046a) (w 0x77e0ef8bfb16b9 0xaba11ac0990ec9 0x12b639183f38b1a 0xcca25ac3e90b29)) (q (w 0x12d22dcc3d7034e 0xd4c5f644b582fe 0x9f4342825d117e 0x124c38f89a1065e) (w 0x1104654848b0df6 0x11ec490856d0a32 0x1b0c3ad8da91a06 0x3012300c85d0a0e))) (q (q (w 0x339c06f86af00a2 0x1ec46ec87cc8c3f 0x187c05580b7018a 0x22fc1a983630dd2) (w 0xf3c2cb82430752 0x247446b824d1232 0x180417f89211116 0x368c45286b9191e)) (q (w 0x63460985070d86 0x187e26781df14b6 0x304070858905e5 0x235c30f83191022) (w 0x368c45286b90c02 0x141c0ef818d0d86 0x16262678a5b1826 0x37241f485b90959)))))) (q (q (q (q (q (w 0x1abc24a849318ba 0x267406386a10d4e 0x1b0c267885d0b12 0x141c0c681df0aea) (w 0x1944e344ad94b6 0x824220848b065e 0x1d6c178847b0ada 0x2a7a104c5070d86)) (q (w 0x124c1ed8dc90346 0x339c62e86a1092a 0x16262ee8db90aea 0xc6421382dd0485) (w 0x24842c480c11022 0x247410488d705fe 0xf3c267885d0542 0x10dc28385970d86))) (q (q (w 0x15d42ee8d3514b6 0x636256818d03be 0x5b43cf830d0531 0x1afc0cc879d0f32) (w 0x1f4c15c80d902d6 0x366167827d144e 0x77e4aa84750b7d 0x2c6c48c84d1126d)) (q (w 0x8264ae89290922 0x12fa121c1cf0581 0x311c47042a18922 0x52453c42ff915e) (w 0x130c28c8584884f 0x17bc5d144758d9a 0x124423a44ad8be2 0x25a223ac8c90dd6)))) (q (q (q (w 0x1a6425f45898c7a 0x24a423a82088b73 0x16fe0c58af488eb 0x1dac3dc84f10ec9) (w 0x3a417c45f1879e 0x180635e8b4e81d3 0x187e29c84fb0ac9 0x1592328c5431b49)) (q (w 0xcf233fc5431976 0x13c0d5433d8db2 0x21e237ec5ad0b56 0x13f42b347318e9a) (w 0x1f060c688d88f73 0x1ac241ec1431959 0x1c8242fc15d02be 0x1ee219fc619067e))) (q (q (w 0x14dc4ad47218a6a 0x16441068aa690f3 0x23c6366893090fb 0x283a482c3731849) (w 0x2cbc4304909964e 0x22342e889249237 0x25a637584c492b7 0x15b424589090c41)) (q (w 0x23b431c875b08f6 0x63448d463985d2 0x18e628382e90c72 0x1b9c25f86ab0b61) (w 0x114c00b840291db 0x130248dc4c11213 0x35f24d0c53b07f2 0x5c00d842107ae))))) (q (q (q (q (w 0x122a4dfc48315ba 0x14d44df8dd30882 0x141c2b6856708f6 0x14ec67549bf8eb6) (w 0x26563498994938f 0x1c5a2dcc6930b71 0x32fa38ac7150cf6 0x229238bc64707f2)) (q (w 0xbac0e649d789a2 0xa344f18ad7039b 0xbac16086eb058e 0x7340318cd493db) (w 0x2cbc22d840307b2 0xa3416089e3051e 0x27b417586eb058e 0x26de1bf89b6839b))) (q (q (w 0x13e439804f12ad 0x37244f6c5050949 0x28c61748aba9417 0x130a524c32514c9) (w 0x1a7435386ed18ae 0x1a6c3578cf094cb 0x13be277840c94f3 0x2a3e24c828f0151)) (q (w 0x189c31d87330fb5 0x10842a781349523 0x26ac28083990206 0x7c40f581e5069e) (w 0x1f6a09ac43907ae 0x1f5c276898f1356 0x4d41a387d70d6a 0xd745a241358616)))) (q (q (q (w 0x20c409a8bae8733 0x1f3c3ef830b0732 0x27141554135901e 0x10e614a830b0642) (w 0x318a54fc3191835 0x78c0d287ed0472 0x2aee18d8c1a8fdb 0xb141e4828d1549)) (q (w 0x1bcc378807e95ab 0x2b7619683c48de7 0x2bd62a6854715c1 0x32e257bc18d114d) (w 0x2c2c39b8b098a32 0xd4c1ee85ad0c4e 0x5740ad86e90596 0x57c0ad8b049617))) (q (q (w 0x2c3e18d83a8960b 0x5a2593c6111821 0x303c04c85bf0d0e 0x11644da816b1522) (w 0x203c13e835f1452 0x6435c81671616 0x21c442b8015001e 0x57c37385ad0c4e)) (q (w 0x217a0b4c6cd02b6 0x1b9c1af8d4f0922 0x2cba548c6cd02b6 0x1b14548880f05ca) (w 0x24344f581691096 0x2c9c3e5887f0f92 0x16b42d781eb1556 0x57c0c687df0dce))))))) (q (q (q (q (q (q (w 0x3c00c815902b6 0xbac5974169802a 0x1244361885e93d7 0x203c1af8d4f1523) (w 0x21fc366816913d6 0x6343ef86e70f9a 0x5400c800f10f6 0x2cbc407416982b6)) (q (w 0x2c2e37c8a9093d7 0x6343ef86e702d2 0x6400a800f10f6 0x1f6c4d5882482d3) (w 0xb2c407835f06ba 0x57400c8b3b86a6 0x56c3738015001e 0xb3416b89ea9683))) (q (q (w 0x27ae00a800f0032 0x21945a7c53d14fd 0x5400787cd09a2 0x2d044e187db0032) (w 0x56c37385ad0c4e 0x6400a800f02be 0x2ae20b4c86d02d2 0x2ae60af815b002a)) (q (w 0x3c5a0c4cf0f99 0x21845acc019002a 0x3c3e7816916d3 0xaba0b4c019002a) (w 0xc8442589c50d96 0x5640ae830b0636 0x21dc10e8d789747 0x211c2ee85df0f96)))) (q (q (q (w 0x5400780191806 0x21c442b87b50b66 0x2f662168d149757 0x2a425f6c4911ac5) (w 0x2a465f6887b14ca 0x203c432853d1971 0x222400e89cf143e 0x33c405580c70182)) (q (w 0x1a5437686ff0842 0x124400a800f0032 0x32e461e4bed8d6a 0x2fb45a288650a7a) (w 0x20c4585887b1746 0x7ac54887db1356 0x3c3e789eb03e2 0x57459d80150032))) (q (q (w 0x3c00c87cf02b6 0x1edc2994a91802a 0x2c141fc8a908a67 0x1ede4368b690dce) (w 0xd4c1af82cb101d 0x17744344a919386 0x158c32c88470bfe 0x542d28c928cb3)) (q (w 0x21b40b487b70b46 0x19662d986588b4b 0x37241f286ff1bc5 0x93432d85fd0b2a) (w 0x642ee86c70f92 0x57c0ac8015001e 0x1bc45d547c98b66 0x17fc485865b0972))))) (q (q (q (q (w 0x11bc23587c90f96 0x18ec32388770cb2 0x16cc00a800f0032 0x21fa235c5a30c4e) (w 0x2e8c35a846b1522 0x1694430818d10f6 0x5a43db86270b46 0x1f3c0ad815d0f9a)) (q (w 0x21b400a800f0032 0x11ae23084c082d3 0x12e625384ed0e29 0x1bac65c8c790989) (w 0x15f425c45a38922 0xfd43d244b987be 0x135c04e848f0012 0x15c443888570af6))) (q (q (w 0x339c68c801c87eb 0x203c24887cf1a1a 0x3c0b485970b46 0xe5a247c019002a) (w 0x1b8c4d5853d0ea2 0x263c38987db0dda 0x1c2463083f50fba 0x288461f816d0972)) (q (w 0x21ec5d189cf0156 0x9f42688865091e 0x7c40f585a3101e 0x1f3c4f586cf0b2e) (w 0x5400c800f0fbe 0x5a42db85710d72 0x1b8c42f41eb90ba 0x263c38987db0dda)))) (q (q (q (w 0x273c05584a909da 0x6400784911746 0x31321cbc6b9002a 0x219443f83f5828e) (w 0x2ac4128ce71356 0x7454c831912ce 0x203c1cb887b1a1a 0x3c24889eb0b46)) (q (w 0x21a436380150032 0x1f7c0b4859703d6 0x5400780190f9e 0x141c284834e83d7) (w 0xabc172813510ca 0x34ac3658baf15fa 0x12440f5884b018e 0x7c40ac815d03ca))) (q (q (w 0x643e787df13d6 0x2f8a09ac015001e 0x30346c8415d8b8a 0x5760c8835f02ba) (w 0x2bca09acb590269 0x14ca0f2c6f90e96 0x40c09941eb8c62 0x12f4201841908be)) (q (w 0x40e0f880150032 0x72099c45f026d 0x6405580c119ca 0x21720f8c015001e) (w 0xe5e432834f89a2 0x640c687df137e 0x123e09a8015001e 0x114c53f87810205)))))) (q (q (q (q (q (w 0x14fc26080150806 0xd3c4328597104a 0x7c467088468207 0x4d408183711aea) (w 0x21ec16986b904fa 0x114c2014103891e 0x15ac00a82a103e3 0x1b8c09a87550a7a)) (q (w 0x6408187db072e 0x2da42cb8015001e 0x2cbc5a088608207 0x64081880f05d2) (w 0x40e09a8015001e 0x4d442582ed1661 0x1d5466941038206 0x123e1748b2e872f))) (q (q (w 0x240a26bc369181d 0x1424253457b9af6 0x16961b885f88afb 0x159a2fcc4350acd) (w 0x1e0629a865989f6 0x64007810310a9 0x14644b547a5802a 0x36223e4c8310f6f)) (q (w 0x1ad4377835f148a 0x141427d8420904b 0x56c2298dc28843 0x21b42b3842102be) (w 0x4d43aa8103072e 0xd3c43286e30a7a 0x640078b590fbe 0x26ec3e4415f802a)))) (q (q (q (w 0x21fc373849114fe 0x6400780150fbe 0x21b443d848f101e 0xd3c4328103137e) (w 0x3c0af8b590fbe 0xb2a007c0150032 0x4d200ac6eb06fe 0xf64262400f801e)) (q (w 0x3c1a7c3db02bf 0x10861b28ae2872f 0x27bc3c584d11951 0x1bac40783711062) (w 0x105c1ed83d9098a 0x1f260078411083a 0x298a42bc6c70955 0x170405f485f8dde))) (q (q (w 0x215460489fe8b83 0x1f2400783d90dce 0x1b8c0af4397872e 0x3c1ed83970fb6) (w 0xe5e0558ad082bf 0xc541948c891399 0x17a218ac4f709e2 0x1f262d885ab0342)) (q (w 0x105c0af84cf1831 0x1f34007841d0822 0x4e2a1801282bf 0x1ee220ec53b0985) (w 0x18b459a47b98e9a 0x206c3d34869869a 0xca4388486d9b2e 0x1c42438c7a900fe))))) (q (q (q (q (w 0x91e19482470e52 0xca6355869f0985 0x28d469d83151215 0x248a18ac5ff0dde) (w 0x17c3ef47299742 0x5e415280e31092 0x31c64542a582ee 0x243416682a510ef)) (q (w 0x230416e88a7050e 0xa1c1668d2b05ae 0xb5c46082dd114e 0x17c03187de854b) (w 0x240e5378b9290f7 0x12aa2c4c3f90b11 0xec6d5458b8b16 0x2436309858e9217))) (q (q (w 0x2c3a4b3c549092d 0x297411249eb849a 0x17aa522c31b0602 0x29ec67388210156) (w 0x22da2f5ca4512ca 0x1ad435c896513a6 0x37244f68bbc948b 0x1b1c248853b0a6a)) (q (w 0x298e268893e93db 0x2422537ccb913da 0x159c2b584fb0a0a 0x29bc4da88d094ff) (w 0x24840b080ab132e 0x37c4f18af094df 0x4dc07b817902fa 0x2d9c2f58843116e)))) (q (q (q (w 0x29140b082d70642 0x339c4b285091042 0x32e44688cf11212 0x2a422f887f071a) (w 0x13ec6e483fb0fb6 0x130c35184c10952 0x29bc255803b13da 0x2422f5c4910d8e)) (q (w 0xbb403383c110fa 0x38406f856b05e2 0xfec22f85eb11d2 0x13041c68dc91212) (w 0x12a443f89ed09f6 0x16342c3858b19e2 0x29bc24884ab0076 0x134449043fb8d8e))) (q (q (w 0xfec2f5c93f0b0f 0x137c22d8dc887f7 0x1b9c248838d098a 0x16ac23084be88b7) (w 0x117423544bf8dce 0x144c281801088d7 0x1b9c1fc8a9c90ff 0x141427d801093db)) (q (w 0x27a44a94a459216 0x1b2c4cb8b2893d3 0xfec2488185052a 0xdc01780de830b) (w 0x13ec65b402f830a 0x4020c2c4910a6a 0x29be3ed80a9023e 0x2db453783ff13d1))))))))) (q (q (q (q (q (q (q (q (w 0x14fc0f3820b041a 0x128426284c3030e 0x584349869b0d96 0xec1ef89490d6e) (w 0x124459481850922 0x27a2250c5eb0076 0x252435b83df02c2 0xffc3be49e987f6)) (q (w 0x1df624886e7098a 0x12843be8d9b13d1 0x298a250c03b07f6 0x1efc3ed477d9afa) (w 0x208447480b905ce 0xc9c18d88d104f6 0x2ac11289b5053a 0xbc0b08037132e))) (q (q (w 0x27a61fd89490d6e 0xc9c410850914c5 0x13b436588b70602 0x5844f484a70956) (w 0x128449086b70922 0x216a1fdc3fb1292 0x1df44b249e98a0a 0xfee250892107f6)) (q (w 0x1df61698b07116d 0x17ac52286030e15 0x22dc67682dd11d2 0x1bac1668491160e) (w 0x12841fd877d11a2 0x15d4487402f805e 0x128618985be87f7 0xbe0178de71261)))) (q (q (q (w 0x17ae08d87c7023d 0x301a301c3211a2d 0xba45ce477d8dd2 0x291629a84968f8f) (w 0x2082531c5491b91 0x140c2544a6f8182 0x208453d89649523 0x15f254cc31b0632)) (q (w 0x28c1ec457d8182 0xb3c1d54037806e 0x34ca54ec32106be 0x4f467a4ad18a7e) (w 0x2c2e3a88676960b 0x2b82587c5191a65 0x137e26f8455086a 0x13b427a89c50951))) (q (q (w 0x2cc61f28cf6965f 0x130259dc4fb15c1 0x1abc4dd4b4583e2 0x104c286807096b3) (w 0x2da605e80de80e3 0x1d021cec2fb0739 0x216c5704a9b9536 0x2e4e3908ac51aa6)) (q (w 0x2e7623e848115c1 0x2e8e2b3856d0a6a 0x27ba5d5cadf0ad1 0x1714453895f07da) (w 0x525dec8291102 0xfb42d081891816 0x2ef444e89ef0dd6 0x2d842e288a71052))))) (q (q (q (q (w 0x1b544408b010a32 0x321a00ac8b3115a 0x14c403f89cd17fa 0x541b9836b0a52) (w 0x1ad44e184251602 0x2d0c45788a10dde 0x2d8445688810b8a 0x26fc45a40159166)) (q (w 0x565a188a7002a 0x2e8c56289e91675 0x14ca59dc75d0b43 0x2cec00a4ba38252) (w 0x350200acb43114e 0x34842b54bbd87fe 0x2e565ca8d5497db 0xc1435884e90e09))) (q (q (w 0x97c507857289d3 0x1c165a188a68ae7 0x13442d0c5a11151 0x22a25a1c705114a) (w 0xa440544bfb93ae 0x1b1c5058ae097fb 0x130c27186b09417 0x116c25540a38146)) (q (w 0x1b1c24880a30952 0x1622051c5750dce 0x184c4d6445b8dce 0x116c57084e39b92) (w 0x34f46dc88890146 0x17542ba88811166 0x212c45285530bb2 0x13022a9c6c70b66)))) (q (q (q (w 0x154c5c5458989be 0x27b45228a0a8aa7 0x28a505c6e70922 0x30bc44440a3801a) (w 0x282c5fd4b8b8dce 0x2cec190889e9417 0x2cbc25488a9138a 0x12443888a3509da)) (q (w 0x1bbc35a85fd0d8e 0x2cee32985791326 0x1fa257acaf51319 0x5840df8059011a) (w 0x21f42c882050322 0x2f14026889d167e 0x34cc2608cb90652 0x22b436385531096))) (q (q (w 0x22dc59d88811416 0x12441f283e915ea 0x14d45fd4205914a 0x8166e4820510fb) (w 0xf9445b849115e9 0x321422a891a9807 0x11ac34f8591154e 0x10646018b3b19da)) (q (w 0x282c3638491040a 0x7246ad420587ca 0x1b1c2c886730396 0x17f451a89928397) (w 0x2dc25484ed0396 0x11ac67c84531112 0x22dc32986c70af2 0x81424883e515ea)))))) (q (q (q (q (q (w 0x72e1f484c10652 0x16340eb86671685 0x3ec14988288b1b 0x2d7c25189c509d6) (w 0x2dfc0e4889f01c6 0x3ee425823d04da 0x22a4391814717f1 0x10dc6e686fb100e)) (q (w 0x36620e4c6c71a1a 0x24c4e287e90642 0x3ec3388761030a 0x124402f8ae9009a) (w 0x146426089c30c4e 0x34cc45b88b515c6 0x24e28c83290b22 0xd7c0e488b515c6))) (q (q (w 0xbac178878713c2 0x6cc363884b059a 0xf941f48af5116e 0x3ee6e482050922) (w 0xacc1af80931381 0xe7c6e486c71096 0xfa457a88b70e0e 0x24e102849107ca)) (q (w 0x168c0e281cd033d 0x12443758cb913a2 0x24c0e488b4839b 0xf9457a88b706be) (w 0x73444e8dc90922 0x282c1f4820501f6 0x34cc5dc8d0a8127 0x15244b588288393)))) (q (q (q (w 0x266445a81c90a32 0x24c194c89f04da 0xf9457a88b71096 0x73444e8dc90922) (w 0x282c1f4820501f6 0x24c5af83288127 0x212c07d81cd113a 0x2bd445b82051416)) (q (w 0x372424883e507d2 0x3ee26888a88127 0x227c13681c90a6a 0x20a20e4c8a51096) (w 0x73628c85490842 0x34cc5dc805f0b19 0x24c4c981c9039a 0x194c2bc884b1b92))) (q (q (w 0xf941f48af5116e 0xeb2049c2050922 0x227c11e814716be 0x34344cc8673100e) (w 0xdc457188b51326 0x115444e88a91052 0x1bac28c853b0a9e 0x24c676846b0396)) (q (w 0x15e42488af5116e 0x24e10283e50ca6 0x10cc0e4c6c707d5 0x2bda0e5c4a70952) (w 0x7366e684530b12 0x816439804f0801 0x2b82194cb7715b5 0x22a424884fb13da))))) (q (q (q (q (w 0x229426784d1114e 0x1d4c6574437886a 0x11ae5bb8b6688ab 0x22dc1b88b611385) (w 0x27bc392889d1052 0x133c4538cb90922 0x2b845ce8453114a 0x22d421a84df09f6)) (q (w 0x275c4548437039a 0x10de4bf8724839b 0x309a251c45708a6 0xd7c51644df86be) (w 0x327c260889d07da 0x106429a8731116e 0x16f42cb86530926 0x121a2c4caf70d9e))) (q (q (w 0x194c2c484130832 0x129c0e484a8890f 0x201c5b3889e8b13 0x143c6a9830b18be) (w 0x1bb46288af3039a 0x1b3442583710e6a 0xa4a2c6c8b50c22 0x201c2f0823d1826)) (q (w 0x734287866f0cea 0x1cdc376862718a2 0x18e444f83651392 0x22d4308858d113a) (w 0x199e5f58c448b1b 0x2e7a2b9c7590ae5 0x34fa2c0c6e30b02 0x1602398c74f0dc6)))) (q (q (q (w 0xfb42cd45818e9e 0x212e14182f88fd3 0x2f72272c40f09c9 0x21ce320854d0dc6) (w 0x2e4a22dc5db08b5 0x2bdc4eb88a912f2 0x84403a48a78ca6 0x8461788d7680eb)) (q (w 0x7362b581cd0acd 0x331248dc3ff19b9 0xf04578497f8dd6 0x227c07081cd05e2) (w 0x201c080846b03ce 0x339c25488b50a12 0x48444480b70152 0x26660628a729327))) (q (q (w 0x4dc1db8329113d 0x22d427680e1039a 0x20a467384a901de 0x22244c980b70152) (w 0x103c20c845f1332 0x1a8c373840303e2 0x124426084c30d26 0xe920f8ccb9113a)) (q (w 0x108444f4329818a 0x22d44b5889d0e16 0xca444480b719ce 0x14fc57088290a0a) (w 0x7c428c853b0a6a 0x5444f41f18922 0x3504456889d02ba 0x12448d88811826))))))) (q (q (q (q (q (q (w 0x5624881f100be 0x124400a8b1b116d 0x201a00ac9d71152 0x2c6c5fd41f188d6) (w 0x21f46e443a58922 0x1acc2488dcd094a 0x108635a88b5170a 0x2d8444085e10125)) (q (w 0x154c2cf859b0322 0x282c456867d0d9a 0x22741f68093970a 0x12942108cb90982) (w 0xe9445b84911b9a 0x108635a88b50d66 0x18dc235c7e90981 0x22b436688b316c2))) (q (q (w 0x163c2f088808c6f 0x154c2cf80930322 0x22b433e86b30d9a 0x1ad445a86111416) (w 0x1a7c26083ed170a 0x33b4375889d0c6e 0x2e1450584210922 0xe9445b867b0cfa)) (q (w 0x28dc41440938aa6 0x227404985190a9e 0x19ec2108ced0dd6 0xe9445b86cd0922) (w 0x16346208c588127 0x25e46bf85071afa 0x1bb436189d71152 0x1b341648735116a)))) (q (q (q (w 0xe9445b83710ca6 0x8444444421913a 0x38c440889f018a 0xb3459f8b5f1ab6) (w 0x1e1c0724211802a 0x20a429f8bfa8b1b 0x307a31bc5190842 0x1a3444482b7009a)) (q (w 0x37c2cf80c5016e 0x167e1f6858d0322 0xea40a1823d1161 0x287c19088a90756) (w 0x1ace4e280de8cfb 0x37a026c04d0cfa 0x13455a8889018a 0x22d2026c35f0dde))) (q (q (w 0x542cf804d114e 0x1b340498211113a 0x13042a983a5116e 0x18dc26186e7115a) (w 0x1d742d0404d8922 0x37a049c8a9113e 0x141c38f42118182 0x2d9c45a830b12f2)) (q (w 0x24c108880703e2 0x20a421085231152 0x130c349869d009a 0x54248889d0c6e) (w 0x13632983a5116e 0x24e00a87e3113d 0x54359832116a1 0x13445388b50126))))) (q (q (q (q (w 0xb22210c3a5116e 0x22a44dd882906ca 0x229c45a80930842 0x1343758cb90a32) (w 0xe9445b86cd0922 0x7c46b0889c809b 0xd9436680150422 0x7320f8c3a5116e)) (q (w 0x20a44eb88a90a7e 0xe941cf875f03e2 0x257a0e6c707009a 0x2d8405fc0bf181a) (w 0xc544558a0b115a 0x22bc45086b30b1a 0x227402688b3002a 0x22dc36681cd0126))) (q (q (w 0x3ea00ac553074a 0x22d4452889f137e 0x121c4844093802a 0x1b9c2b288ad0866) (w 0x12444f789bb0a7e 0x35ba07dcd7d0a0e 0x22b41b28a2d181a 0x2dc07d8b8b1052)) (q (w 0x275c4548d7f19ce 0x22cc00a88b50126 0xe9445b86cd009a 0x2e9200ac5530922) (w 0x1d744f4404d81ee 0x3de0fd83ac8127 0x2fda07dc6b503a1 0x2fd20e6c6c707d2)))) (q (q (q (w 0x1d2c61c41d18ea6 0x2af411c8a1a83e3 0x193a0fdc6f90e86 0x2f403843a58472) (w 0x1a2c5244071801a 0x23c21e9c6bd07a6 0x63448f44218da2 0x126e24d8702890f)) (q (w 0x69455782390595 0x2ec3bb42398dd2 0x15d43748495060a 0x2ec15743058d92) (w 0x5f42c882130177 0xa1c2ba81a503ea 0x69618280190d92 0x1cf42c886150749))) (q (q (w 0xb1c35881f50546 0xa1c05282390596 0x117418280190d92 0x15d40d285ad121e) (w 0x84c15740a58dd2 0x696364817d0b22 0x2940d2823903e9 0xa1c2ba8019060a)) (q (w 0x2963648c8c8033 0x124c6e4890d002d 0x100416583030d62 0x7d436482870b52) (w 0x2ae42ba8c17014a 0xf5a052c63d0dd2 0x1f7a151c59314be 0xa8c0bf83039682)))))) (q (q (q (q (q (w 0x6405285af0352 0x1ba455c85750d92 0xf640bf82a2814b 0x15d42d685ab0352) (w 0x1ba455c80190d92 0xe960af87dc860b 0x5fe36482a302fe 0x5f40d2849f0b25)) (q (w 0x2aac39e838b0d62 0x6a448782390596 0x1b24143857502fe 0xc143748ab90032) (w 0x2c1a052c305014a 0x29400c82a314a2 0x6600786c90aea 0x5fe37483ff0c15))) (q (q (w 0x662ba80a50032 0x1c8a052c4cf1239 0x5f452541a58a22 0x8e636483770656) (w 0xa8e14382e5162d 0x176c1518a330749 0x2c7c11c40198032 0xb8c00786e915d6)) (q (w 0x294c52782b08473 0x1ba417282a3850e 0x8e611c800f0d92 0x6611c80b50031) (w 0x8e63638dc90b1d 0x6a437483fd1939 0x113c26a8a168353 0x2724399821f0cae)))) (q (q (q (w 0x1c1c5e486cd0752 0x263c3778c47085a 0x105a158c6b50636 0x2d52171c0b7018a) (w 0x1c22182c4fb0a0a 0xa344f1432b8636 0xff6125860286ef 0x10063658a950855)) (q (w 0x2852215c68b1425 0x2b6c3888c55085a 0x135437786cd0d6a 0x113c35a86ef0e26) (w 0xdea2a9c9c315c6 0x1b1c650437b801e 0x167e3718b4e8b1b 0x1efc3758b1d0761))) (q (q (w 0xea40fe87108763 0x1d4c65e41fd863e 0x182e2838de88b43 0x1ee231bc53f1971) (w 0x56401b46578a6e 0x136148804c806f 0x21e225ac6c90969 0x1af46a3467d8dfe)) (q (w 0x1ace36c88228d63 0x135a381c49110ad 0x153425144d78db2 0x69636181a48947) (w 0x31221f1c75907c5 0x1b7c5dd473d85a2 0x17d616d85f48e97 0x12fa3bbc6bd1491))))) (q (q (q (q (w 0x153421b44bf87f2 0xf4e16d83d2886f 0x348a3dcc5ef1731 0x1d6462f47bf9782) (w 0x12b636784ac8fbb 0x376a2bdc1b30af5 0x1af418047e985a2 0x201e36a8a2c8603)) (q (w 0x982151cbc10545 0x1ba43e442618d06 0x1f2635d89028d07 0xac2333c6dd0ccd) (w 0x33b426542b185ba 0xe601c8cc68997 0xc520f9c5bb03e5 0x1b3441243158b92))) (q (q (w 0x36636f80d88b77 0x12da069c6db01a5 0x362446c44b78db2 0x231a36dc9311182) (w 0x17aa36fc8bf0b86 0x17b417f48238e8e 0x1d4437f8de485ff 0xdec09a838a904b)) (q (w 0x1d9c11585ac8717 0x119a115c6e10d4a 0x170c654446788fa 0x170c40c4829962a) (w 0x441d248579022 0x247c2ec889890f3 0x3ec1008a2090fb 0x28d2440c6b5064a)))) (q (q (q (w 0x1ad403f887109f2 0x1e843e2840d0dde 0xf6c4b4880e89f3 0x275449a47a187b2) (w 0x135438947c59266 0x2f940de48718de2 0x22760b38a209113 0x227e27d85051951)) (q (w 0x1d7a450c757192d 0x229623d856508fa 0x2b0a453c0b91969 0x2b422fcc53f0bf2) (w 0x27bc56780e50092 0x63468689269153 0x22b60c689269157 0x112622584491669))) (q (q (w 0x20a225c2d31101 0x20a2041c2dd0636 0x115c46985110a02 0x184427087590ce2) (w 0x281c1368d9d0b66 0x14e432c44e18c96 0x159c21a856a8a73 0x19c635489b08cb3)) (q (w 0xf22354c3e90e05 0x34a381c26d05e2 0x2b4c13b40d39886 0xf241e282071536) (w 0x5943ba42778702 0x22be267891e9053 0x1ae451084311369 0x1d4c33b443185a6)))))))) (q (q (q (q (q (q (q (w 0x22c6457892e8cef 0x22ce24984fb1339 0x22c62828baf1161 0x259445ac7af17c5) (w 0x27b429d89510b3e 0x21f4457892f0922 0xbb417788e71132 0x22cc458814d0f12)) (q (w 0x247a0a6cafb127a 0x5360a6878989a2 0xa1c06180b51551 0x22c634c8d5690fb) (w 0x2c1245bc4991635 0x16dc5f748d386ba 0x94430148f18d6e 0x5600a87048c07))) (q (q (w 0x129a382c4ed1469 0xb5461843e787ce 0x106e35d841a9207 0x1302486c6c71431) (w 0x1d5433e490f8a76 0x7d43b38a2e92d3 0x201c60689fe8ecf 0x25e605e8060900f)) (q (w 0x212a4c9c35b0edd 0x1c0a425c6f706d2 0x171445a49b18ea6 0x271621984a6916b) (w 0x2d924e8c5090ac9 0x2da24ebc35d027a 0x19ac1c682f300c6 0x33ec099840293c3)))) (q (q (q (w 0x117e22f87628267 0x2b023b1c18b1111 0x1f7438e48898a82 0x5417683368e3b) (w 0xcde19389ce85db 0x18ec2ba85db0df9 0xba456a46fd8dc2 0x268e29b89a28fbb)) (q (w 0xa941d549e389f6 0x10a62148a469417 0x285629b85411831 0x15ac27d847d1831) (w 0x309a50bc9e90ace 0x10ae1af81910856 0x1076522841d002d 0x1d0e37086ff0e85))) (q (q (w 0xa8a4fbc75713ed 0x286634c86a105ca 0x67e56b8ac7033d 0x37c070806505e5) (w 0x1f4c1ad8170943f 0x1e5c3ca877f0162 0x3ca058c02502de 0x31d419640f38a06)) (q (w 0xe0c1964117822e 0x44c011806882e3 0xc2c08f40238406 0x239c2ff85cb0e12) (w 0x2394248887f13be 0x44e48d83a480d3 0x18c1f485e30361 0x27b467c841714a2))))) (q (q (q (q (w 0x2d4c2828bb70a76 0x545d788b315fa 0x124442988b905a6 0x67a0d8cc13059a) (w 0x10441f283ff0bc6 0xa1c14784a5194e 0x2edc1d885050d36 0x1bac2628a4519da)) (q (w 0x214c1668c130362 0x2afc54b419f8922 0x35fc05b83a48363 0x20ba1c1c49119ce) (w 0x2cc41ef88dd0bfe 0x4c405b8885094e 0x3141f343b18a0a 0xe0c47383b10822))) (q (q (w 0x540d888df1236 0x2edc3668505133a 0x33b428c83ed11d2 0x32e4262859f148a) (w 0x12442ea88530dd6 0x134446d84cf11b2 0x14141f343b18ca6 0x1c240348a828b97)) (q (w 0xf7c01a88dd0bfe 0x13ec00a84a7039a 0x239c2e58bb71166 0x27b432980c51afe) (w 0x29145db40698922 0xc9c08f880a839b 0x10f42ff87090616 0x2cc425388dd07be)))) (q (q (q (w 0x267400a8ce711ce 0x246c20845e38a0a 0x1a40e685e3016e 0x124442986e713da) (w 0x122428c8ae880d3 0x32cc314843b0e46 0x2c6c47388e90d86 0x273c405830b064e)) (q (w 0x267405580c1002a 0x1b4c24885050bc6 0x1a446f83b11172 0x134446d84cf11b2) (w 0x1eac12941cd8baa 0x11e4202876f12be 0x17f46438dc50436 0x1a7428386290e46))) (q (q (w 0xc4447388e90d26 0x2c6c20e830b0646 0x202c1d289cf064e 0x31c06080b7002a) (w 0x67c24888e10156 0x237c1d888b90ca6 0x236c26788d900d2 0x67e0e685d509a2)) (q (w 0x2c045db851919f1 0x239c58d88e9030a 0x130210dc49119ce 0x1d7c5db853b14fe) (w 0x86c1d288b7030a 0x12440e6819f19ce 0x236403488df0ca6 0x175426888db099e)))))) (q (q (q (q (q (w 0x20b409989ee830b 0x2c041a983710a32 0x23a20cfc8df09ce 0x35fc473819f0b3e) (w 0x22e40348185018a 0x133c46c85d50762 0x34aa034c4d111b6 0x8a20c2c28705ca)) (q (w 0x18cc0ca819f90ea 0x159a0cac36f0442 0x13b43e441cd8a12 0x1c344be84a68437) (w 0x151c24b422989da 0xc8e28b82538dc6 0x249a1d8c32701f5 0xb02202c6d10d9e))) (q (q (w 0x24c48e441d808e 0x20cc56c8920892f 0x178e1a9837f0702 0x1d7433e8ccf1951) (w 0x2cf455384068d9f 0x247a203c6930d3e 0x178e36886390bc6 0x19a424984070fb9)) (q (w 0x11ec2b68ca90cda 0x9a4381885d10c6 0x28443ae82e90792 0x178c36789210dde) (w 0x125c1748a030616 0x217448e875d1222 0x9a631c891f0d6a 0x2b144f487811951)))) (q (q (q (w 0x9a648e875d04d2 0x1c2a203c0b70e15 0x1ac44e644978182 0xce619c80148bc7) (w 0x892334c6c717ed 0xdcc4e642018402 0x634491466d86d6 0x1b3e0c689248d3f)) (q (w 0x25b42c882130231 0x126e24d801a8233 0x1d0a386c68b188d 0x2ac11447438a6e) (w 0x8a60b38b9b1146 0x10de32383f9086d 0x1ea23bfc4830ad9 0x1c3414d47ab863e))) (q (q (w 0x86e10d8a868e1b 0x1f2646c8b2d125d 0x1aee2ff86bb1445 0x20be31d86a508ed) (w 0xf6a05dc28b0175 0x214e06f897900ba 0xf9a42ec9ed14cd 0x3621f3c01110fe)) (q (w 0xc1c2f148638432 0x21fe3238ccc8bc7 0x6b613e82d50359 0x1d2216ac3ed0811) (w 0x18b40ff89cd0676 0x19ec34386f50c5e 0x3fc35987350e6e 0x15fa19dc6d90566))))) (q (q (q (q (w 0x1b640d641ff83fe 0x1282204c6bd0636 0x128615980ff064a 0x2b3c07080b702bd) (w 0x2a420afc4911236 0x12e435d457f8926 0x102225cc5ff0e12 0x1aac594440986be)) (q (w 0x193c11d80908cf7 0x44684423b986a 0x1aee5da88988c9f 0xfce357849f07e5) (w 0x1ef4067890b1aad 0x127e35d8884819f 0x1aee46c83211025 0x1c2600d801710f1))) (q (q (w 0x1d263bf84ff138e 0x193a0a2c1450ff1 0x18b403f464f802e 0x1ef61868d808eff) (w 0x21e628085110e11 0x228e00784371b52 0x6246c082171499 0xa4424d48b78b2e)) (q (w 0x120c29b87088523 0x1c4224dc56d0ace 0x242e35e832518a6 0x2a744c7810d0535) (w 0xc8435e827d059e 0x229e28488a692db 0x12921aac3551325 0x2bec00a497d9b92)))) (q (q (q (w 0x1c9422e8a1a9327 0x2632392c6e30a9a 0x1504182498d8922 0x223c3aa856b0ada) (w 0x159a4e3c89b1906 0x31b429e84a3060a 0x223c3aa89c71116 0x224a251c89b1906)) (q (w 0x222e44b84a309ce 0x224a4e3c0ab066d 0xd4c20a49df93fe 0x105609b86290b36) (w 0xc1448d8b5b0951 0x281c44889ed0d8e 0x339c63e459b8922 0x246c2618b5b0a32))) (q (q (w 0x1b9c4dd882706e2 0x16e2448c6d30922 0x14ec24884a91512 0x221424f8b66940f) (w 0x1d745624a11900a 0x284425183711116 0x127c56d488b9132 0x29fc070889b076e)) (q (w 0x209c4f789a90266 0x281c27685091116 0x124467388990a76 0x14f44b5889a8267) (w 0x12a441385b90a32 0x4cc201830513de 0x12445ad8ce71132 0x1a4c57f8ae6893f))))))) (q (q (q (q (q (q (w 0xc1444d84a906e2 0x209c24881331636 0x9f467288048267 0x2ac14b80c10d7a) (w 0x52099cc5b0266 0x33400a405b80b6 0xa5e24089f6819b 0x1b1c3088dc91359)) (q (w 0x190c68f87408b73 0x201635e8a708c87 0x138a145c28b0029 0x3142e544e38d8e) (w 0x26a60c689589117 0x15f219fc759067d 0xc9c409850900e6 0x1c4c1858cef002a))) (q (q (w 0x340a039c0c50d6a 0x1ce039892f0a0e 0x15f449786bb15b5 0x1cc06f803118ba) (w 0x8543914073818a 0x47c35388530e8e 0x30411b8a7b0afa 0x22a10ac6c30a0e)) (q (w 0xb8c20b8ce7014e 0x22e28385650026 0x50c06389010029 0x120c21987f118ba) (w 0x3064039808a814f 0x136c2698813014e 0x141c2b2886109aa 0x374c496824d0a32)))) (q (q (q (w 0x1ce2928529106a 0xd1c1a4838f05e5 0x10cc60c867f042a 0x1cc060857d01c2) (w 0x146426985070aca 0x14a441a88610366 0x382039c52511b2 0x3064452867f076e)) (q (w 0x15f42b285670866 0x22e41a80c10a12 0xc9c053ccef0029 0x22c40986bb042b) (w 0x24bc35a8871125e 0x14a4393851909a6 0x340c039408b8a4a 0x1ce28c808b0a0e))) (q (q (w 0x52045c3430029 0xaac00a42ad855a 0x31e06380148557 0x52157c2af0029) (w 0x32400a42a7854e 0x2d605a80148193 0x52061c0c30029 0x1b2c00a43438d8a)) (q (w 0x10ce36480148693 0x52177c2ef0029 0xb9400a417782ee 0xa1e143801485cb) (w 0x521a8c29506a1 0x5f400a417982f2 0xbce14a82f282fb 0x61a0c0c2950301))))) (q (q (q (q (w 0xd1c00a4187852a 0x136e4ce8014868f 0x52198c3310029 0x2c1c00a46a795fa) (w 0xcce19980148d8b 0x131a364cb030029 0x21bc00a44c7852a 0x1d1e5e780148d97)) (q (w 0x52424c8490029 0x274c00a486f974e 0x274e14a8d38933b 0x524fbcbaf0029) (w 0x1efc00a4a0799be 0xa2614480148f7f 0x361a0cdc19b0029 0xa543074a11852a))) (q (q (w 0x12d625a80148c1f 0x521a2c3450029 0x282400a44398872 0x21de43b80149413) (w 0xbfa2f5c2950bd5 0xa8c00a42ff852a 0x100620080148547 0x52411c2951045)) (q (w 0x22cc00a40198032 0x5360a680149167 0x52458c8b10029 0x61400a487d90fa) (w 0x278614a89e0830b 0x287a50cca190029 0x2ec00a4295852a 0xfce1f980148177)))) (q (q (q (w 0x70a00ac0cf0029 0x249a067c5d7049e 0x27d441a4a1b8dfa 0x90402949f58dde) (w 0x14c4294866c80a7 0xb2422785328483 0x372336c6ef0e66 0x1e9a06ec3c91272)) (q (w 0x1e1406d836706da 0x1572004c0090ee2 0x1764493888d05ce 0x1c0a1b3c8610b86) (w 0x24c421085191592 0x24c3ae8a17142a 0x2ab22aec639125e 0x284402c8927048e))) (q (q (w 0x13dc36382f50fe2 0x26e4552827109e2 0x86c1e48713124a 0xec457185fd06a6) (w 0x1bbc2ae8c13111a 0x285418584211262 0x285c50188130a32 0x21841748a310126)) (q (w 0x24bc35a875d11de 0x24b413483670c72 0x66e49688610336 0x15041c0875517d9) (w 0xb0455882e2848f 0xb8e43082e90e16 0x142438983271025 0x15d461d436789da)))))) (q (q (q (w 0x33c0e08c810312 0x24443f88059049e 0x264c1b3856508fe 0x18a428c89270dd2) (w 0x304c2eb89c315c6 0x194c35a82e9111a 0x1bbc1be83530336 0xe0431c892f1262)) (q (w 0x15bc35881fe819f 0x1a0c29485ff1796 0x24446168835124a 0xb8c229837f019e) (w 0x1ad417488ef1252 0x1c9c3298639125e 0x249c317862d0c4e 0x33e491819b0c52))) (q (q (w 0xc5407380c11025 0x3524098892510f6 0x18e449788ef1252 0x249c31386cd05d2) (w 0x15fa098c19b0c52 0xec460c88130182 0x24a427c807f0846 0x7fe317862d11de)) (q (w 0xa6c302810b1a29 0x9fc35882f90e26 0x159406781ff0626 0x23bc49485190e5e) (w 0x641b386c70c5a 0x1ad43778629124e 0x248c31c892f0336 0x19f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1393962650317419330517230361919151664936402950),(3,8194407951708271570803958917775410),(4,17614015394803177156301048845757890564),(7,163),(8,119860593524869),(9,1013423726283423879),(10,1098999267706576948),(11,119860593524871),(12,127008962437172),(13,119860593524883),(14,702641815212294172),(17,1207024627612819469),(21,1148518521837527202),(23,17047003262),(25,8117414159882394960005),(27,896314743211597958),(28,1613957),(38,968376734893375635),(39,1148550411634647175),(41,279805883643282784667746746375),(43,4538430527368699109414),(45,123709487816756),(48,9933299845),(52,105560700166208),(56,1013422626704695429),(57,8301998673314919964713),(58,918838238302544004),(59,557130448407167381323044233351),(60,542270936400149693301561327748),(61,72845455396146612872118417),(63,309519165997544756919495245870),(65,4611978786491584471057),(68,47854155157668672190603185715798966280),(69,103915459944500),(71,8412652158497456267406),(73,132506252320961),(81,8523427206779433664659),(82,16107044951),(83,1581108),(88,144296340689155804606675372091763790675989),(90,10000425012),(93,1098981674178469940),(95,532352604456945896481807065129),(97,10000310324),(99,1220660),(100,86321663090740),(102,10537312308),(103,2553726639009178066769449587710187574905192504),(105,1182079706313987707294388861906935219560267780),(108,144296673280162957671179105701973771796520),(110,5192774760820757285420541518618662),(116,36874525164759746403885085),(117,14499546182396724600850),(118,79327204186965461012833467434564999974414723166814212),(121,986391683158745236),(123,2398355986298001793056),(124,1013430323353116816),(125,69827377856572),(127,1491011),(129,1335399),(137,8855477605106101403780),(138,1315888263385856684806939672583268914857951238),(139,477902286114187411420416712845),(140,604184865318429917035959107732),(150,35062833733974056664997893),(152,557137702331037970466404687958),(153,569520428081484892646987456552),(154,1573027),(159,711654512695975969),(162,1080943082923106385),(166,16912449588),(167,218259904036963),(168,32040297805993102333558828),(169,1148557008569901229),(170,1148557009375518910),(171,990907377279729725),(174,64984448741187539872178217),(175,127008022921329),(180,12886237286),(181,3726535067654991265837),(183,10773348923201055662084),(184,7121303503895436451997),(185,1153054010859307153),(187,92919806599220),(188,125905424130100),(190,125905692565556),(191,8560329705974398378119),(192,774711505958502453),(193,1026915284316102788),(194,12282265652),(195,1026915284114505781),(198,2072663),(201,38387232159450402621153321),(202,38387748668267423387238447),(204,10847144907794660253702),(205,8301998709604709433430),(207,314470017726174489085523312654),(210,1139548160517578940),(211,9076838540037728886919),(212,9408879933364500881543),(213,819750800968704134),(214,292188910518474554870438731817),(215,1035923583082487942),(216,38387748713329811161595974),(219,160627567726430197933219007417690433306628),(220,18135953568273414127517705),(221,1148550411231920335),(226,1108003719927357575),(227,311994441502579288907440308268),(228,134703866224772),(229,990907380769390724),(230,140752589668509),(231,126457663250599),(232,9408924972110560370878),(238,277331515939669825596911108140),(239,1080922741421121609),(240,1806001728584532012),(242,1148557009375502524),(244,125908846616709),(245,172881887584468717800025651669693069017118),(247,34088551882774),(248,140204713058509),(249,287234129448912184986275586089),(250,102266259734690),(253,633902378470275654318923940002),(254,37783433390964441904250925),(255,2720982230157017413592495838702696210960433205),(256,4021660454836207198228),(258,9408924972111030304974),(260,8456593494),(264,1286280),(266,106111261188125),(269,37782769240621044768088105),(270,563007134804353069),(272,4353683833214512521231),(274,270246767524872212),(276,309517654655852328145312456745),(277,631425288912419899384035377314),(278,486445391383273513),(279,8560329707621518287023),(282,126113435359428612),(283,999920074226901139),(284,8707908163813708087502),(285,76775645059159007155069068),(288,314468810017930061362114166815),(289,8486430124843791220919),(291,1148541613930717367),(292,4169256928723025199149),(297,17114554583),(299,277330607695589446404865884176),(302,869296994543485073),(304,110621398472192531379150926),(308,1013416031312281672),(313,4686036006804967137335),(314,90713400713236),(315,5192928282312656385221665146339472),(316,76775644847480476873769104),(320,160630891567252740476532354771047632150532),(323,12282388532),(324,77075441242078467832651828),(325,12013690932),(328,74357940935334443680751763),(329,4685765759487552249885),(330,864791193946562613),(331,1139543211977195725),(335,120960373457053),(336,135254830145734),(337,74357940782199960312643636),(338,117653516066873),(339,846777896022474804),(340,35725578544924562989415428529248985129),(341,9002857885867223187508),(342,9002839868169239298100),(343,9002857882567748780084),(344,38388006918186353922916405),(346,279253966913847318),(350,531454996156563478),(351,103913848496181),(352,104465954168998),(356,572025880072405054),(362,7342272559683012689928),(369,7896138814786178048086),(370,12416639028),(374,1148550409083961396),(375,12416524340),(377,864792845495894069),(382,4685765759487887794205),(383,864759856120029237),(384,4612100382582213353508),(385,117657543164036),(386,1013431426019033128),(387,563017031214342189),(388,5132068668962635871980456785469597),(394,314474553264290113420328976413),(398,292764215905869846),(401,631425591365199694334946148500),(404,14765072517),(405,37782916828106974120386613),(406,869298643609600157),(408,851275997957562420),(409,1139514621251829812),(410,74357719601440902302318798),(411,562980193548083220),(412,106115154288692),(413,172882219891470141420192752837758175076400),(414,38387453524891685272084527),(415,1139543211641413805),(417,16980549684),(418,77380587593326032367927348),(419,139100905775156),(420,2007092),(421,139653412798569),(422,508963938873499696),(423,9076766447255224893572),(424,9298010295745312423989),(426,14352044306644888641580),(435,557139818725724312545612447797),(442,311994441502403637526588129310),(443,860288146155643045),(444,869299742987010207),(445,140200686117036),(449,1139542662221324422),(452,5497584628317693558825),(453,140200551833772),(454,1040453574143000708),(458,9408965504507206557855),(459,13154099221),(460,3578961117264539475999),(462,9371806280889344049310),(464,16443285645),(466,131951194325124),(472,572025879400980509),(473,15099961385),(476,1507475),(477,1148557008301383839),(479,463901001410486280),(481,81917307691044),(486,80273342496835),(487,67),(488,76473413554717402019897492),(489,4612194960922965811241),(490,9408924951217557463185),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,4169419074803425943564),(497,76473561187221734990135458),(499,981897979001733253),(501,125358017388676),(505,73753219784623644351103028),(506,38386973733881740836397085),(507,12027736546106405347334),(509,8560329707622524969126),(510,4611978783192244264977),(512,1107986124520022068),(513,126457663250566),(514,15436791927),(515,12953510035),(516,4686035980413466746921),(518,15053020595190753755202),(520,923326993851793540),(522,4503088639864716185844651052032070),(523,932334193106534532),(525,563017030409134125),(526,855785096552194183),(527,1139542662422732993),(528,17047404663),(530,37783433390990833404936269),(531,3578961117264539361297),(532,563017031415865413),(533,38387453520367191903887401),(535,14462751817976295047214),(536,262463237633904823839481896966),(537,16443547700),(539,1153061707843297487),(540,73751264200020962283331636),(543,139103322169492),(544,140754468610253),(545,76473782543651417588211860),(547,12027736547755672788998),(548,69827377635407),(549,572025875844210733),(554,9408965510005369061569),(556,571992890495377430),(557,1085494519158989007),(559,15436669071),(562,77078245453459833969107103),(563,72846562295392469364818062),(565,67103315620048850452799586),(566,12349145221),(568,3800484172986658979881),(570,7181353014),(571,9445881521099197178046),(573,140752589652175),(579,8322211912),(580,5132053815797784654234915712122974),(583,118210453495971),(587,12953510045),(589,77380661375801479445201041),(590,4169459613796873543697),(591,69521536631040634698260520),(592,2535563662182935433296210846433284),(593,106114147401768),(595,14765555860),(598,58830784634918),(599,138005085651092),(601,1080933736537448515),(602,1062975421308510260),(603,95043279612811680457102745054835616510017548264292356),(604,5460799257900835708988),(607,8560329705974398599375),(608,14899929286),(611,1135011021691519029),(612,1507485),(613,1108011966600462484),(619,69826370822199),(621,14765670452),(623,572024230267854903),(624,139103657533545),(625,8892371100950639263949),(626,1144037465621373086),(627,572025879736934462),(628,628949711360505988119847649435),(631,1010196854899879905402200621122),(636,172884213875445636268416117091897860112430),(639,1153045214363574429),(651,76171329655755785660235924),(654,1144031963700273247),(655,17047142519),(656,572024229798355023),(659,122407650373614628820762655),(665,2150173131189928875084353894891550),(668,140752589643935),(681,21104030011616605038728964089338888248),(682,277330607695589446404731625488),(684,4685765761687112515631),(689,4169459613797343305769),(697,9335137994714264248482),(699,7084369465202650300469),(701,4612194980714644938793),(702,15101100189),(703,134155116716180),(704,77078356084376432981581986),(706,69826908086366),(707,17046683745),(708,990907380433846404),(709,1099006416277250196),(710,9224480049372071608498),(717,1013428124933496872),(718,15301640279),(719,17114603735),(720,1148550410023739551),(721,126458267099270),(722,4685936895723972141087),(730,572019281996062790),(732,9335137995816192131278),(733,4686036006802416959543),(735,2150098843603716459575852614696964),(736,4685981958111276490793),(741,123708816654469),(742,2398355983549021282333),(753,170161456479584663999728471862468642512942),(754,4169450606598088564753),(757,623988277804234892915739033653),(760,2535563671855190644012429787316228),(762,3726535066004918345748),(763,140200686051494),(764,1153045214095057055),(765,140200686051506),(768,4611956265195047133204),(769,4612194960923167006737),(773,139103053660256),(774,13429734148748914294828),(775,7084410015748688412725),(783,123709756670111),(784,1153060607928934588),(785,1135039063399170220),(786,77078319244940828349309135),(789,1293587512205800090537105071940895644122775558),(794,418865005472260125),(795,123709488029855),(796,139103321989303),(799,74357830281905344559308966),(801,633902378359595188228338614447),(802,77380144848943670346776751),(804,9408884439714383716527),(805,16108011625),(806,4612100380382988746797),(807,981900731069595794),(808,1013430876330254481),(810,4686036006805369921598),(811,140204712927451),(812,140752589668557),(814,9076667380160534036652),(819,31435871780643096209276935),(820,1031445275376910484),(821,8523409190179820552351),(822,172884213976857684286674505240431135539230),(824,1148555906038292639),(827,77077913376038258994585776),(829,1099003668638892164),(830,9445881507354026451127),(831,1013430876330508447),(834,69825297104947),(836,2352908083755298869982055461175302),(847,139103255052384),(851,14094467124),(852,125908510998661),(857,69825297080375),(861,7896071240446439505981),(866,14430011444),(868,1022418281489924148),(869,990880987457028148),(871,139103523487844),(875,3837174991453258162181),(877,76774685616783690067050544),(879,126456051867702),(889,37783470270965980770877486),(894,77077913371533558110601384),(896,9408947493956987871391),(898,121504558719084),(900,131956026753228),(901,12953510036),(902,309520072654903379856997130260),(903,15503966423),(906,68726725247036),(907,9408884439714182652111),(910,42540427933790804815619321815931297954),(912,1153060607929049303),(914,9445881522746920943823),(916,15034138710),(918,21103644531929143198848045331077283846),(920,631425893818038048723517841570),(923,69826371108926),(924,9408924972108614082722),(926,4686004449718382747689),(929,9445881510652964200638),(930,1153061707239112815),(931,8412706204990915715124),(932,77380107905922524633079953),(933,3209985700644520271879),(945,292185283408942786960655982628),(946,126112335646474244),(947,5172618633494152180603390147264674),(948,4612208468423514431524),(949,1787965337157812228),(950,1080989263283986504),(951,1751958533056086060),(953,3318039),(954,1842008532686258180),(955,4611938249146934599721),(956,1031448023820116116),(958,1040435979809603719),(959,2576175538829833561149505236582446),(960,140752589643991),(961,3252503),(963,101709120962600),(964,16912449633),(965,1008926177124515936),(967,1301598570319036460),(968,14315123785353289572356),(969,3219749),(970,3252517),(973,508942495712141344),(974,252559716987521837668862312452),(975,1769972931565568044),(976,7932829615108083712054),(977,1783483730447679532),(978,1884323),(979,1819512527466643500),(980,1842030525603495980),(981,123617277219031559224901678),(983,14899929159),(984,292763115857453076),(986,14942340130748496445506),(987,1004372544281042975),(988,33854018585804027250196524),(989,1787978535861379090),(990,17614339910880350967769306588158156806),(991,76775866442592694123528244),(992,139102583783488),(993,80273342496875),(994,69521647351997886754103337),(995,118210453495943),(996,623986464415239727803475075113),(997,1026900988382969956),(998,80273342496840),(999,864771401797632064),(1001,391847256200241171),(1003,1134987379439861884),(1004,1040432131183337631),(1005,1143994578694602878),(1006,77380329338894158101143714),(1007,963850593599782998),(1009,12953510024),(1010,140754468872411),(1011,657604719426961424),(1012,454896551404675113),(1014,1044962119492493487),(1019,572022030170808351),(1024,572017632325591071),(1025,3210026233591258038303),(1026,4612100382582213353492),(1027,7932671970977170382910),(1030,292764215905869853),(1031,819735405523927094),(1037,572019281391763503),(1041,5111711973284187454605911764631605),(1042,1148550411634614491),(1044,123615100264526885496700934),(1047,9445881516150925058238),(1048,711649014467035166),(1054,292763115588919313),(1058,4612194980715517452305),(1060,15302025268),(1061,571990141984759834),(1062,968382783885336742),(1064,572025878662783005),(1065,7785255668566660890769),(1066,1035908187637710950),(1067,126454307037212),(1068,1008886589873487968),(1069,1153054010859290829),(1070,604184563050077046374523355284),(1071,572025879736918108),(1073,1182078347511094949242299233910569138758418471),(1075,990907379360178324),(1076,4686036006805034360880),(1077,9408979020254294057170),(1078,1000293939306801620495058288684),(1079,118207835955252),(1080,563013731471810620),(1081,1148557009375387855),(1082,571987942693019695),(1083,103366442500148),(1084,139104328851662),(1085,963863238788849750),(1086,74356280539203978268942388),(1087,9445881510652964102334),(1088,4686035975465664421933),(1091,571992890360979485),(1092,1153061708514468047),(1093,15101173893),(1096,69823768085944291522175016),(1098,1148522370866495654),(1102,35062575281373903055134761),(1103,123709890871368),(1104,1139543212715417788),(1105,633902378470266644921249882305),(1106,76776087717974078922547392),(1107,134155519369363),(1108,8302003220351229903007),(1109,139103657238630),(1110,139103657705574),(1111,16912449623),(1112,950360687451996212),(1113,15101288500),(1114,67103315660577396190797865),(1115,2832529517943985306995213925517512490407485446),(1117,122056462254143),(1118,69218235035286125534937148),(1125,2398328955903137808413),(1129,2398328961400695939089),(1130,391848905400557599),(1137,1080989267780247616),(1142,8781690632659889864870),(1144,59380540940356),(1146,1134992872366907445),(1147,13221953669),(1148,15301681193),(1149,123709488226439),(1150,157908631861047200754963323571792169304070),(1151,1157564208629153856),(1152,292763116058705949),(1153,2398324453952777879583),(1154,4686022498755535036447),(1155,292768064330965014),(1156,1035947775090065607),(1157,4612235488371809861677),(1158,1085497268072390820),(1159,123709488226502),(1165,127008023134343),(1173,1157565308946088000),(1185,2066274051777483743252),(1190,9445881521099398504638),(1195,1148550411634647206),(1197,1026938374059794518),(1199,4058752127206894788649),(1203,135254628819103),(1204,1148541614736023735),(1205,572025878461472799),(1206,4686035980413466746909),(1207,126456722956352),(1208,1153060608935756001),(1209,113260906135695),(1210,292185285143004287182836121622),(1211,572025878662799391),(1212,10537279621),(1213,4279937392065435312148),(1214,9003042553245839540430),(1215,968375087236694163),(1216,38387896309778955612127279),(1217,66498963570875804693971084),(1218,9445872508401713160340),(1219,531458844581601302),(1220,3210012722792375951391),(1221,1153061709319864540),(1222,17114579159),(1223,572025879938170940),(1224,9408979015304142626978),(1225,1507380),(1226,1153060609405583580),(1227,139647976980532),(1228,134154512572549),(1229,9408979022452780179644),(1230,139103322169396),(1231,3800484173536549052457),(1232,127008694264015),(1233,1148541614803345601),(1234,1148541614803132575),(1235,633902378027486230457500319903),(1236,8322375767),(1237,17114521759),(1238,9003096605238333579460),(1239,1148519072331514015),(1240,1148550409084190889),(1241,101709120978984),(1242,30240126828564),(1243,7932969247590541836447),(1244,572025880072536158),(1245,1108009217821393055),(1246,572025880072536126),(1247,139103322169537),(1248,572025878461554743),(1249,69827377872958),(1250,120960306487444),(1251,671105067646361629),(1252,69827176415294),(1253,1130473333377974334),(1254,262470492037476332793191841836),(1255,32989040254996),(1256,123709957996701),(1257,1135012671898640437),(1258,463926291520200745),(1259,4169256925424154566673),(1260,4169450606598088564777),(1261,77380144857964065217847501),(1262,1153045213625245893),(1263,69519433305869225346711592),(1264,38386022470160631745825413878248611893),(1265,140202833830081),(1266,9445872508950931939516),(1267,4685765758937796517920),(1268,140753663434957),(1269,37783101119885884466307113),(1270,1040455223410835663),(1271,123709488152735),(1272,572022030372397118),(1273,116010826260646),(1274,64683361092535831526817847),(1275,14765711412),(1276,140200081907766),(1277,140204712927420),(1278,128108541542441),(1279,572019281996005438),(1280,9371806280889343991966),(1282,38387748713329811161628742),(1283,135252212572212),(1284,101165606961204),(1285,7895593808853931098144),(1286,1148557008704381135),(1287,1139516821281816738),(1288,604187585659801015770145947701),(1289,4685765759488022167590),(1290,9408852910117939150934),(1292,950365086773575732),(1293,5172611205249010710550919364001878),(1294,35667111960142564081082390),(1296,4279914871868275204132),(1298,4353710855362368151590),(1299,4353724369459785146406),(1300,571992890495377446),(1301,76774980764688875326267534),(1306,69827377856604),(1308,1153060606586691772),(1309,8855464076159572877366),(1310,633898146676441616215547707565),(1311,9445818464106941382829),(1312,3210026233591257939999),(1313,968375087236456583),(1314,135255031505111),(1318,628947897750361596845895303334),(1319,9408668240540568223906),(1320,108312969494662),(1322,79172421296209),(1323,77380587552798587014054061),(1324,1139537163991171100),(1325,1835095),(1326,134154512211989),(1327,1044961022799282309),(1328,8855148793948214386743),(1329,8449613206687204286623),(1330,138003138732094),(1331,9003038048546163638420),(1332,135254360342623),(1333,990895282786115731),(1334,7674638263315883761806),(1335,139647976980508),(1338,125908846542981),(1339,100615985537171),(1340,13758783636),(1341,16980263069),(1342,4353724365611360108575),(1343,1153047963545354439),(1344,995364245313847404),(1345,7084252354570109820981),(1346,59543433993684369912799273),(1347,66494757456468487667359785),(1348,1013430876867518663),(1349,134154848600212),(1350,572025877991792671),(1351,968374535534575763),(1353,9445818464106941358256),(1355,572024230469492830),(1356,9371891814639795150901),(1359,4685909879623765975069),(1360,135254360244371),(1361,118210789040275),(1364,609126650177158998776142250116),(1366,314470321470415540720478142508),(1368,12349399175),(1369,9445746397716005118097),(1371,572025877991710751),(1373,4686035998006323879967),(1377,1153045214095081631),(1378,1153054010859249871),(1381,134154512957573),(1382,12349153413),(1383,1507461),(1389,69827377725500),(1390,77378373754333815016538269),(1391,121504558719036),(1393,69827377741886),(1394,9408708773487305965734),(1398,15435898921),(1399,9297978754048064987190),(1401,9445872513900143747260),(1404,9076843046387410083975),(1407,122604070346814),(1408,572025879736934494),(1410,2398355983548215975953),(1412,14429904991),(1413,77077913376038260135559344),(1414,8892371100950437871782),(1415,7933027782287781036127),(1416,508966136420106257),(1417,563013732343971891),(1420,3726535069854014447636),(1424,81917643251765),(1425,105565330546729),(1426,35061247097784547854753812),(1427,1139543212379906212),(1428,1099003667498041476),(1429,9408978994412817555618),(1431,9002956932617996050484),(1432,125909182554260),(1433,1153060607928795284),(1435,140752589652063),(1436,9445746345482826522686),(1442,1035949974516015238),(1443,9298194926832661831741),(1444,1134992872836702269),(1445,16106987561),(1446,572004985123282975),(1450,981897982156013608),(1451,4685765761687112384543),(1452,1108009217821139103),(1453,92368977051688),(1454,16107995241),(1457,1144014365272825887),(1459,292766964819157021),(1461,1080989267109158966),(1462,139653278580841),(1463,125354929627166),(1464,15301746793),(1465,125356540239926),(1466,1135039062794535017),(1468,14362787959),(1469,16913301621),(1470,9445818456959444811983),(1472,138552827412577),(1473,819741998432395327),(1475,5192923331761572848966106965835986),(1476,14362091606),(1478,138553766936681),(1479,2398328961401501245469),(1480,1080989269927731296),(1482,77380661164109754017267869),(1483,1293579345428993992966951144645970544585490438),(1488,1753185),(1489,17614218290707897344691027106951602199),(1490,968371786755506323),(1492,508963937866604583),(1493,77379554490082911488811068),(1494,14905446628856040955950),(1496,35667149065325183895003177),(1497,1801492083522560018),(1502,127008022913159),(1503,9408924951217557602463),(1505,62129588469840),(1506,122060220211335),(1507,1148518522240155807),(1508,138546250604604),(1509,572025879736918076),(1510,15302434957),(1512,68727262240860),(1513,118211393142943),(1514,563013731270230075),(1515,572024230804594735),(1516,269902968640626434001976442908),(1517,626464157218677831915835392145),(1519,1040455223410417811),(1520,1040437629076996243),(1521,38387232159441056772317225),(1523,139103053660188),(1524,563013731270271035),(1528,69825297129531),(1529,122406174444905658178387972),(1534,945858736420978835),(1535,12214526006),(1536,4686035980413735206944),(1542,14429184071),(1545,15100870713),(1546,4685765759487485222944),(1548,981902380337037398),(1550,9371954918371362455710),(1553,633902378211985201893505482950),(1554,4686022498755535159343),(1556,1004420922859913246),(1557,3837386691973973729321),(1561,140752588628049),(1563,8117490733720443977873),(1568,130307430326404),(1569,3800322043949963690031),(1571,563017030878896181),(1575,1107986125593821247),(1580,76473782561672966145056988),(1582,139103322013844),(1585,8781695141205239062694),(1586,135255031472287),(1587,4612194982366663966780),(1588,995399429887311988),(1589,4169256928723025199145),(1591,1044961022799061125),(1592,14362673192),(1593,1157557610485874752),(1597,9076834030390989086854),(1600,8412679160296561352741),(1601,11275083816),(1608,2150098845719558045365482201071620),(1609,16510542022),(1610,134155184300228),(1612,157907634940050362068058663730895401402374),(1613,9445881514501254660255),(1615,122060220809399),(1618,6604456828933901819924),(1619,134155184259205),(1620,119860593524808),(1621,5192928284428645734132113135296674),(1623,9445881521099398504670),(1624,4611978782643293773853),(1628,14899929271),(1632,123709958094929),(1633,4685765759487552249873),(1636,14765162629),(1637,122060220588179),(1639,9445881516150522241214),(1640,2398355983549021290525),(1643,1139548160517439645),(1644,3726494533608876089364),(1645,17047535735),(1649,968378385771675814),(1651,139103322128532),(1652,15435874391),(1654,135254360342735),(1656,134154513129620),(1657,1148544913002610895),(1660,122060220784775),(1661,122060220301447),(1662,3578961115065449054239),(1663,9335137996365948010660),(1664,1139543212782297220),(1666,4611978785392207241236),(1667,567035779970073751706629742642),(1670,16980304029),(1671,134155116699796),(1672,8264843959344669630517),(1673,116011430297783),(1674,262472305979671133941301526556),(1675,2398346976349430980625),(1677,1212425),(1678,140754468741327),(1682,1108001519562064055),(1683,140204713017569),(1684,563013732344258651),(1686,2150158270771006118243477641109550),(1687,9408915964910768808070),(1689,8191322755907495968900),(1691,106115624263846),(1693,38387896309805347112812623),(1696,14430027959),(1698,4611978786491785797661),(1701,6973391708208868245540),(1704,4686022498752112484391),(1708,1507349),(1709,12349235336),(1710,9076870068535266394247),(1711,1004372544281559102),(1714,117661570228361),(1715,48519174853271107922676982811491205124),(1716,77078356151935922735431837),(1717,38387748627738325342937126),(1718,4612194960923569881133),(1720,35667111987164711735435305),(1721,157908631861047200754963323570142096556038),(1722,463904850171043881),(1723,12349415559),(1725,11274756149),(1726,139103322169540),(1727,139103322169477),(1728,262474118076930293647676858374),(1729,125359358812256),(1732,571992890830938160),(1735,463926290647785513),(1737,74357719596934552620417159),(1738,138001461469350),(1740,2398355985748245848081),(1742,15436906601),(1747,16979828883),(1750,9445818439365111021743),(1752,1157564208629399648),(1753,999912929481711761),(1754,1013423728363823249),(1755,508963937866588197),(1757,1099008615971963085),(1758,125358352932996),(1759,4279914873517609754644),(1763,981897982156251268),(1764,125908712800453),(1765,125908243038405),(1768,123155302629472),(1769,16980517089),(1771,1139536065151516876),(1773,3726512549656988655657),(1775,77380144857966263838302384),(1776,1144019320927789214),(1782,12885614656),(1783,9003020035247165194336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740116 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c13f8d590535 0xb241a982e303fe 0x1ad436682e9019e 0x643638639125e) (w 0x248c0cd8629124e 0x372469284a4819f 0x1cc164835305c6 0x641b380cf09a6)) (q (w 0x223437782e90d8e 0x24bc35a86cd0262 0x18a449386e90c72 0xce200cc9230336) (w 0x17fc5e588130452 0x223400c8925062a 0x66c47789290262 0x248c31c892f0d9a))) (q (q (w 0xbdc5eb8d2c8033 0x3ec69d865b1a52 0x1b3421289b91386 0x13e2067c6ef0d6a) (w 0x42e299836b06e6 0x2b3c05b80450fbd 0xba43f180e1026e 0x14a4298810a8263)) (q (w 0x146409888350217 0x270c4dc842506a6 0x24a437786cd0032 0x24bc35a819b11de) (w 0x9da00cc9230c72 0x1c24282849b0056 0xf141e4867d040e 0x1b941c08755048e)))) (q (q (q (w 0x175c00c402b85d2 0x2dc43d888d1826 0xac498870b01ca 0x248c430819b0ca6) (w 0x2c84254401985d2 0x382015c4931166 0x14a098c47b077a 0x1e5c3ba816f031e)) (q (w 0x181437987b5081a 0x1c4c38a80ad0de2 0x24bc029c8130c9a 0x4c427685070a12) (w 0x15e45988709088a 0x2ac32988ef1252 0xb4c35c8299004a 0x6446089cf04fa))) (q (q (w 0x107c49741318ab6 0x2ac32989250972 0x156c00c88c1139e 0x7fe3ad8b328337) (w 0x24a4276850900a5 0x14e012827d11de 0x179c425859702a1 0x17c42c8873d0136)) (q (w 0x1c4c2fe8605111a 0x220407d82f10d22 0x24c401e80e10dde 0x1aac24a87550fbe) (w 0x14c254847b091a 0x7fc49788bd07d2 0x2cc40988709088a 0x940cd85790d8e))))) (q (q (q (q (w 0x1ae4055829902c2 0x24a413e82d3139e 0x156c00c8b791182 0x66a029c0a70ca6) (w 0x13ec459802b0d8e 0x156c00c88c100a6 0x188423d87088057 0x1b1c4be40538eb6)) (q (w 0x1a0402b41318922 0x54618787aa80af 0x1c320cdc0c514e9 0x4d43d041ff8d7a) (w 0x2b8c27881ea849f 0x263a0f5cadb1386 0x13dc56d427789da 0x30aa0f5c32103d6))) (q (q (w 0xc02171c2b70d1a 0x1cfa17bc32705be 0xc0637186ff0a8e 0x22846bf8d011af9) (w 0x24bc31b88ce8673 0x1f021b3c93d1082 0xdf631c882d0c6e 0x1c8423d8a391b8d)) (q (w 0x141c6bf8a0f0eb6 0x230442788b91afa 0x10ec244437d86fa 0x182c3c58519094a) (w 0x1b3467689670986 0x1b0c24886eb141e 0x236c41b88c310ca 0xd9e1b3837d1246)))) (q (q (q (w 0xd9c0c6891f099e 0xd8c1b9836f044e 0x29146e44367842e 0xdf62488d7d19da) (w 0xab220fc53f13c1 0x2412229c6930d46 0x1b7417144898d9a 0x1d144af42e38322)) (q (w 0xae224dc2e306a6 0xaea091c123024a 0x1042092c18f01aa 0x183205ec0bd0166) (w 0x1af43898c47085a 0x64451442bb8636 0x13e605388d889a7 0x1e422aec4ed166d))) (q (q (w 0x54c640435586aa 0x2cac19b892e82a7 0x286c49645f190c2 0x22342eb85c512b6) (w 0x24bc0a9829c8c1b 0x204c2f889cf064e 0x30435c827d05a6 0x384055837b018e)) (q (w 0x2444015872882a7 0x89c512429d8616 0x89e16986d30446 0xa741e287550e51) (w 0x24c40a989b1125a 0x17c62ea8910853b 0x54c4d8892d053a 0xcdc409429d9262)))))) (q (q (q (q (q (w 0x384310c0ab0182 0x64405580dc8c73 0x183406ec927139e 0xf1412f87390616) (w 0xacc43087530792 0x97e44682d902a6 0xf14185899101b9 0x175c31c892f0e9e)) (q (w 0x54c430825f125a 0xa7444682d91262 0x54e02c891081bb 0x37606e839f09f1) (w 0x36a12fc28b0555 0x284c15a8041050a 0x1e0c0c885c505c6 0xa161af87a30f72))) (q (q (w 0x9ec13e85fb1181 0x2efc6408d4a853b 0x249c0c4873912ae 0x1ae44308d75056e) (w 0xad6369888d1af6 0x2a4c2ed8ddb1249 0x152c5df8c190616 0x21840e887390c76)) (q (w 0x7462d083870ea6 0x10424d85450e51 0x1b5c04c81630012 0x24a418589cf0532) (w 0xa7415a875311de 0x1b4c2e28191057a 0x35ec0e889270d72 0x26c4446886105da)))) (q (q (q (w 0x54c1df4041870e 0xf545df87f1047a 0x35ec0e889270082 0xbb41c389b1111a) (w 0x1b943ee404190c2 0xe1c02088c102a7 0x62020c75310c2 0xe040a941d19712)) (q (w 0x24b446c875310c2 0x1b5c0b1800882a7 0x9f435c89cf0532 0x154004429d85a6) (w 0x24bc1df87f10eee 0xf1c0f2823d04e2 0x344492829d0616 0x35d415e81251b1e))) (q (q (w 0x23bc49481910b8a 0x156169827d0ea6 0x1c4464085fd1421 0x1a54376830b0532) (w 0x55423b83c7125e 0x15449387390c76 0x9f435c875310c2 0x244202ac88d05a6)) (q (w 0x15bc23485b105aa 0x9c2fe85830cea 0x1d943708021025a 0x24946408cd90862) (w 0x6240c5863b0dfa 0xae415b892701a2 0xe143068d75024a 0x223402a8353076a))))) (q (q (q (q (w 0x1ae413e82d305e2 0x218449482ed01ba 0x20d43a9872711de 0x23645bc88c10082) (w 0x39a010c92d02a6 0x142449e404185e6 0x233a02ac31b11ea 0x2012096c809064e)) (q (w 0x556193815389ea 0x193a0f2c5070d3d 0x32aa138c4950926 0x2d5214ec6f90e76) (w 0x226a15acac513d2 0x14d415a42bd8b3e 0x220c4428cb90eba 0xad6571896b06ca))) (q (q (w 0x327c44188910265 0x374c44c82b50a32 0xad60908491057a 0x1d7407282f3018d) (w 0x127c53f8bc519f6 0x14fc4f788830dce 0xad441386371376 0xedc17942b58922)) (q (w 0x33ec09b80e5018e 0x127c22f8a7f178a 0x14fc4f788830dce 0xaf624886371376) (w 0x26744df82f301c9 0x4cc24f8899178a 0x27da099c2b3057a 0x31419484a30082)))) (q (q (q (w 0x27b41c68891060a 0xacc24888470266 0xdc444889de8083 0x10428c853d1136) (w 0xad444b82bd104e 0xc140e5856c8083 0x2d6c1c1870b0ebe 0x222c0d88893177a)) (q (w 0x226c38483ed0d9a 0x14f429d85351926 0x220c65c86eb0a32 0xad444b84910082) (w 0x1d4466740418b36 0x1060208c708267 0x223a15ac17d055d 0x30da020c0411906))) (q (q (w 0x1ae459242bd8a26 0xbb61868dbe85ab 0x2882182c3631035 0x3dc1d541f983f2) (w 0x14a4298840c81ef 0x163c5288590870b 0x289401f8986876b 0xf1e28589e4807f)) (q (w 0x406054832f0201 0x34721eac5431565 0xbc402044938eb6 0x1c7c37d80528937) (w 0x141c6e9875b0d86 0x339c05b807880a7 0x1d4384827104ba 0x15b40cd84410916))))))) (q (q (q (q (q (q (w 0xcbc1a08a0f12e2 0x374c007850700a6 0x1c22029c75b0926 0x1abc26d40758c3a) (w 0x45203cc2ef10ee 0x1b4c13e80050132 0x374c1e8411585a6 0x97628780c110ce)) (q (w 0x133c3e083191026 0x14c28380790616 0xa543f840798616 0x24b43a686db04a2) (w 0x273c0558dd3130a 0x94602988d90566 0xbbc00a8d770d95 0x218428386c304a2))) (q (q (w 0x24b200ac4cf00f2 0x94612680799ba6 0x44408783e10a65 0x1cc1a688130272) (w 0xd7c19d825d075a 0x1d3436d89310616 0x9446e9892d12e2 0xacc07f818d1252)) (q (w 0x1f043678c130ab6 0x14c00a80410bb2 0x31c50c84da802b 0x43e314849c80e7) (w 0xdbc36c8d511449 0x1064209848a8223 0xb60168a8a84a3 0x2e9212eca5d0e25)))) (q (q (q (w 0xd7c158432f81de 0x16b469785ae8677 0xf462e9821a8683 0x1c6a1f0c4790bc9) (w 0x1ca220cc6f90e9a 0x54488444180a6 0x2302249c8c108f3 0x230224ec99305ca)) (q (w 0x5e4020449f81ba 0x25dc268883282f3 0x2d414582ac8947 0x152e26888be8a1f) (w 0x1f320a2ca550289 0x2d412f456f89a2 0x17e02f8040816b 0x1c6a12fc50d10b5))) (q (q (w 0x9743004583970e 0x1f1c2d1425d8d7a 0x230c3f489328b37 0x16862a588c28b3f) (w 0x123e407848f0f41 0x1022d7c4d11021 0xcdc49e41d983b2 0x24d426889168b63)) (q (w 0x5160a285608ba7 0x1e2c3058dbb1315 0x1796129854d1256 0x18062888501002d) (w 0x116c2ed8a930f15 0x19d421a89c48c1b 0x1a5423b837b0c36 0x124448d8dd114ce))))) (q (q (q (q (w 0xc0430684370f16 0x18ec3a988650e72 0x1c5c3528454886b 0x296c49144378a9a) (w 0x1e7221ac43508ab 0x218c51344778432 0x153c2a4878a8c1b 0x18e622787b88c37)) (q (w 0xd9c612464f89be 0x8d6012823486cf 0x51e0a381410ffd 0x205232dc2e51325) (w 0x10a447841438286 0x28d2214c6b50c12 0x2eac27683a30caa 0xf1a1d1c4690ad2))) (q (q (w 0x63446043c78eae 0x268c29c8de08c13 0x9f41c4465589f6 0x35ec36187a10956) (w 0xf5c1ed818d0fbe 0xb8a1c4c0410f96 0x1984486467587da 0x1b9c58685ad13ba)) (q (w 0xe9409a87a50eba 0xf5c0ad8a5107ba 0x19f62ed87a48cc3 0x19861eb83a50cc2) (w 0x14141d2875d0ad9 0x36f41f583d7026a 0x133c3ef43d78cc2 0xc0e1eb83028cc3)))) (q (q (q (w 0xc0e181856f10b1 0x21621ebc4cd10b1 0x1bac627468189a2 0xa6c18583ca8d07) (w 0x3c1c4826d05e2 0x1ae43eb83a50eb2 0x2ac053827d05a6 0x184413a859485e3)) (q (w 0x2a2c05582f104eb 0x29c0c687df0f42 0x3c18183dd074a 0xe92178c7d70d86) (w 0x9d618183dd04ea 0x9d43e586bf0535 0x9f416780ab0632 0x34343d08a8b003a))) (q (q (w 0x1f5c361800f0606 0x1f7a13ac2f10f9e 0x1f5c13a82f1831a 0x9d436282f084eb) (w 0x2ea13ac7d70606 0x14f450a40bb8692 0xe2629f861a85e3 0xbfa2cac6d90e79)) (q (w 0x32c1f342ff8be6 0xf9e35e87688197 0x1cc2271c40f09c5 0xb9443e461b8df2) (w 0xb6e16d89ea8d3f 0x71a1c6c00f0719 0xd241f941c78bde 0xb5616e82d487e7)))))) (q (q (q (q (q (w 0x77201fc6d3007d 0xc6c21c41dd8bda 0x1a9616b88748873 0x2cba19ec6330679) (w 0xb5c1cc46b18692 0x1af636e89748733 0x275a08bc171022d 0x18bc3bf417185ae)) (q (w 0x7fe18d81fe8d7f 0xd02039c0a700e5 0xb440f943418dc2 0xc56366831483e7) (w 0x234a36dc2710d4d 0x1bbc4c046f185ae 0x1bf63ac871c8df7 0x228a0d8c6d50361))) (q (q (w 0xb3c66846d58d86 0x160e36185828dff 0x220cac6dd0329 0x8a410d4009879e) (w 0xacc4fc8a4e8453 0x98e13180408dbb 0x102132c2650081 0x9ac020425984b2)) (q (w 0x9b6136804084d7 0x1022f0c5e10081 0x177c02045dd8bba 0xb9e17380408bbf) (w 0x102137c26f0081 0x194020425b84b6 0x18e031804080cb 0x1020bbc1770081)))) (q (q (q (w 0x67402042eb85d6 0x68e0d18040833b 0x1020d0c1a10081 0x5ec020417582ea) (w 0xbbe177804082f7 0x1020eac1d50081 0x76c02041d383a6 0x1060eb804083b7)) (q (w 0x6ba0d5c1b30355 0x6cc0c141af8366 0x6060d981808307 0x179a0ebc1b30bd1) (w 0x6cc03345e78366 0x6ce0d982f280cf 0xa12168c2d1096d 0x2c3c4b542838506))) (q (q (w 0xe942ed85a2850b 0xa1437187da85e7 0x21644f78831069e 0x105c1ec827509a2) (w 0xa16179880f0f9a 0x602179c3030d89 0x83e2c9858f041e 0xc0c14282f30d8e)) (q (w 0x177c0ea428587ba 0x40c0b487a50936 0xd42081c15902b6 0xf2c1e4815985f6) (w 0x40a0adc57d0eba 0x345a081c13504da 0x9bc3e787e705ba 0x74193823d04da))))) (q (q (q (q (w 0x1f3426888590afa 0x5a613a8303074a 0x1e844f78cb11061 0x7433083d904ea) (w 0x1f3426888590afa 0x9be1d281030606 0x378417886e30541 0x1f7c3d089ef0566)) (q (w 0x1d740ad83c9099e 0x5a413787cf0936 0x10443e684d110b2 0xc0c1d2810307b2) (w 0x1a020adc2750e0e 0xc9c00e83030afa 0x56c16f827507a2 0xa1433e820e82d3))) (q (q (w 0xe940b487cb0d8e 0x1f7c0ad83dd0606 0x17643e641698f9a 0x250c0b2828084df) (w 0xc9c05582250536 0x21642be801d0956 0x21541ed83ef0ade 0x1f3410785db0f4a)) (q (w 0xe943e183cd0d8e 0x9d435a83dd0606 0x1b440ad826f05be 0xb7c10d428182d2) (w 0xa043e5815b04de 0xc0c2be801d064e 0x8c40d5401d84ea 0x5a400e83d682b7)))) (q (q (q (w 0xa1c1728876803b 0x104420b86da82d3 0xc0c00e80a7026a 0x3c1ec85aa803b) (w 0x1f6c1ee83a50c76 0x6fc10e8554826b 0x177c09a41ab8386 0x13b44024135874a)) (q (w 0x18c4bf801c843b 0xbac163427585d6 0xd2415742818dd6 0x99412d81f4850b) (w 0xa8618d8d0484cb 0xbce0d082e715c9 0xd3e1af86d90571 0x163c30985f11259))) (q (q (w 0x1b1c1f284a50d56 0xf943638c950b66 0x178433c43a58a0a 0x1204309826d0eba) (w 0x2540228090879b 0x24bc07d8930808b 0xa7e284829e812b 0x53a1ebcab7115d)) (q (w 0x12341f586910af2 0x219c3d1843d006a 0xf661858313023e 0x721edc4f100fd) (w 0x39405b83dd883a 0x11b21f5c2e90e16 0xf7407243ef80c6 0x1046267881087bb)))))))) (q (q (q (q (q (q (q (w 0x105e072805f0039 0x235c1748acf07d5 0x14bc571835306ca 0x63448f83d7117e) (w 0x1e721ebc4cf1066 0xc00f83130b7e 0x289401f80d1071a 0x14c4225862f03de)) (q (w 0x1b344b589c30a32 0x9f4377891911d6 0xb4c1b884e7122e 0x940b743eb923e) (w 0xc4c13f83e70536 0xed20b7c7930f3e 0xb142d3869b051e 0x34dc17484c51236))) (q (q (w 0xd4c1b288d71a26 0x1a1dac5750dd6 0x1afc3da848d04fe 0x18b428c85290986) (w 0x18141da89bd15c6 0x2f2c07d89150bfa 0x1ae4375891911d6 0x2cc00e40078d9a)) (q (w 0xba43858acf0f8e 0xc6c19388d71022 0xfac45f891f000e 0x14a4298807e800f) (w 0x33c1b9836b1602 0x192c48b862909ce 0x24644758653000e 0x123a003c911123e)))) (q (q (q (w 0x12441f7891b0772 0xb7416982df00d2 0xee400e40cf859a 0xed6248891b06e7) (w 0x24f41f5ca6912d5 0x2b3c1da441d9186 0x3f40f68084876b 0xd443384eb011a)) (q (w 0xef41e082510d2a 0x15946538329094e 0x1c2427d85350f02 0x124400680c51116) (w 0x8ec4b985ac801b 0x15b421e83c10122 0x72c253869703ae 0x14146788b3100ce))) (q (q (w 0x14d405b870901be 0x27b4006838d003a 0x126c248891b083a 0x194c3938069076a) (w 0xf5c00386e709a2 0x14243a487fa801b 0x233c49e881f02e2 0xbf41b2875f0562)) (q (w 0x343298727073e 0x33c2cb83cf09a2 0x8a2006c3d7000e 0xd94158408d8bfe) (w 0xa3c565848e81fb 0x1a417482c50d36 0x1244159835306ca 0x1a40b589468397))))) (q (q (q (q (w 0x7dc1478be10b1a 0x108c44589cd003a 0x18bc3168a450e12 0x1a1449e86ed0dea) (w 0x72c16487350e6e 0x32e467685190fee 0x13443298491177a 0x1b3406786e7079e)) (q (w 0x1c00682b308ea 0x11d4085400d87ae 0x139c580842506e2 0x2062067c6ef0c52) (w 0xc1858327053e 0xfc4b580d10a62 0x231c13e837103de 0x24d407e80690b36))) (q (q (w 0x134437780cf1296 0x124435c85d5079e 0x1464343846a8217 0x1b341b889ff0e66) (w 0xfb40d841cb8c52 0x1bac65c8c930a32 0x42c4a881cb119e 0x90a085c0070baa)) (q (w 0x1bac2488c9319da 0x39402f83728363 0xb7c16681d787de 0x361eb800d0216) (w 0xb4c46c80191181 0x14241ec410b85ba 0x204c13e86210afa 0xac00c83271182)))) (q (q (q (w 0x3f446c83070912 0x24bc49186ef019e 0x17541e7800d1252 0x1b3435c800709a2) (w 0x17c108400787ae 0x1fc2006c2b30366 0x23041758b0510a6 0x260c01a87df001a)) (q (w 0x3042be84c90afe 0xd944098a7b1b4e 0x42c029806905fa 0x2e8449186c30a0e) (w 0x1c1eb800f1222 0xbf44ff8818806b 0x329c25480b70226 0x343467685190c16))) (q (q (w 0x194c36184911972 0x33e1b282dd0dd6 0x39207ec3170491 0x1a446b41ed80ca) (w 0xbf4686880880d3 0x33e16e80cf0477 0x90e248891b0705 0x72c68688151032)) (q (w 0x1a416e865305fa 0x34345c788108493 0x33c16e82490baa 0x33e003803500d2) (w 0x12a40728a431ba1 0x1bac1748ced0c16 0x124436189bf1186 0x12a4676860a8493)))))) (q (q (q (q (q (w 0x24d4373891b1ba2 0x1b0c24882490396 0x26fc48985d5137e 0x33e01a8007019e) (w 0x329c25480b70039 0x246c676824990f2 0x194c0e589170dce 0x15ba128c4910d86)) (q (w 0x12a407280b71486 0xba46768879194e 0x1b0c26888bf0dd6 0x12fc124429f8922) (w 0x13845ae891b0aea 0x235c14f82510b66 0x12446868811153e 0x194c06784d10d86))) (q (q (w 0x319a003c035000e 0xd6499893b1722 0x174416f831b0435 0x10d4046893a819f) (w 0x33c46d85d105be 0x174416f808c8493 0x3d607a8bfc84a3 0x12441298ced0f15)) (q (w 0x1b8c2488cec853f 0x94c3c542c99246 0x132a164c9230592 0x343449e86e30492) (w 0x33c436389330692 0x19ca124c0c10922 0x4d42ef80f504ca 0x1b8c393863b1236)))) (q (q (q (w 0x31046de82490996 0x144c06586c7094e 0xb24207841319e2 0x304371849110ca) (w 0x55c01a40f59246 0x144c36384a707be 0x24f4060849119e2 0xd652d89231a1a)) (q (w 0x248c37180f5053e 0xf9425340f594b6 0x179430d41358a26 0x236c24886c710ca) (w 0x24f44e385168493 0x94c41b8b670492 0x296c49184911356 0x92636380f5102a))) (q (q (w 0x167a14fc6e308a9 0x3512124c2b30492 0x1ab449e8ce306a6 0x3724252820f0a22) (w 0x2c24882df0d8e 0x182c54342c98f16 0xb2449980cf127a 0x33b40e285f711b6)) (q (w 0x205412488c30b46 0x26ac41b849105be 0x296c49182530b8e 0x7162cb80f5053e) (w 0x24ac4cd87250c15 0xc6449e88db0d86 0x926248830b064e 0xc8a164c92b0da9))))) (q (q (q (q (w 0x24f42bd89330d8e 0x236c21a893b0592 0x246c6e888150492 0x33c49942c98922) (w 0xdce12985170d8e 0x124448d8dd1127a 0x182c25443838592 0x246c6e883830d86)) (q (w 0x9240e2893519e6 0x205452d89230922 0x27f20e2c91301ea 0x87425243838af2) (w 0x145c0558ced1b92 0xe0c49986c704a6 0x124437182df038a 0x24f407a88150492))) (q (q (w 0x246c6e88372843b 0x3d449e821d0592 0x182c6f7421d8922 0x1b0c2488cf31236) (w 0xdce43985e68593 0x12941298dc913f9 0x1b0c16483730c16 0x11540e28491043a)) (q (w 0x8762488322838b 0x32e412689031185 0x182c439854d1276 0x27dc41b8139043a) (w 0xd2406388151356 0x71422a80a711b6 0x26ac22a41c581ea 0x924652421d906e)))) (q (q (q (w 0x31c55486b905ba 0xfbc07080ab016e 0x205443282eb1926 0x31c1248b668647) (w 0x205409c86fe86e7 0x3821c1c35d01ea 0x248c19188c306e6 0x8740e2829f14b6)) (q (w 0xbba1b9c0f5102a 0xc8c46183730706 0x71414f8a5b1246 0x12e210ec0f5043a) (w 0x39214fc9cf0156 0x236c0e283238936 0x31ec6494373843a 0x12441b9805f0707))) (q (q (w 0x87446d81c5086a 0x24ca1b9c4550dc6 0x1b1c49e88c3053e 0x29e467882c905e6) (w 0x9246e8878b0806 0x94c24c8aa119da 0x17c489801d0baa 0x71407a881500c6)) (q (w 0x1b8c10e88db014e 0x3d61b9893b08aa 0x17742ba817b14bd 0x3d419188da8493) (w 0x20da07ac1c5043a 0x31a415541c592d6 0x71210ec3490952 0xec20e2c5190712))))))) (q (q (q (q (q (q (w 0x1c41b42538bfe 0x236c05380f5127e 0x1f1c2d888c2800f 0x3046e88511102a) (w 0x372467884a50156 0x29c2a4854f0712 0xb2636388db0922 0x1b9c49a845f0829)) (q (w 0x1b3426084c307da 0x12442ea80f5127e 0xc8a179c0071226 0x37442e0832380be) (w 0x1a4c3738a67126a 0x14642a785490922 0x24fc00382f30592 0x299a1b9c8db01ea))) (q (q (w 0x24f448d86c31ba2 0x20542da8315126a 0xdcc262803507da 0x3d449f893711e6) (w 0xe242a785490922 0x1c17982c91266 0x57c2cd40079276 0x236c00388c305d2)) (q (w 0x374407040079276 0x236c17487c7006b 0x7260e484a682bf 0x36ca179c6e719d9) (w 0x37c41b80670a9e 0x35d41f4835306e2 0xf7c17989350f8a 0x1f9467884ab0f16)))) (q (q (q (w 0x3d449f86c311fe 0x57c4618007014e 0xd424d8dd10922 0x36cc033437391b6) (w 0x37c41b86c71332 0x7cc1a983711266 0xbcc0e289351aea 0x24fc35c8937081e)) (q (w 0x29c0af88c301ea 0xd424d8dd10922 0x7161b9893d11b6 0x24cc41b82c90981) (w 0x100c6ba81f306e2 0x24fc35c8937126a 0x29c0af88c301ea 0x71446d80350936))) (q (q (w 0x8540118088838b 0x1e343bd844908a2 0x33640b381ab0452 0x1e7c3b787b907a2) (w 0xb244dc86b31266 0x37c26180510a32 0x165c373841d106e 0xdcc49e8777038a)) (q (w 0xd424d85d90b2a 0x24fc36689371ba2 0xb4c003865301ea 0x29c0af88c304fa) (w 0x8e46d89130922 0x6fc101805904ad 0x59c44e8471045a 0x117c09b40358322))))) (q (q (q (q (w 0xb240d5c4c10113 0xd4c1b480351266 0x24fc49b85951aea 0x1c32986b901ea) (w 0x29c0af88c305a6 0x8c48d89350b86 0x236c41b89130922 0x1e46d80230646)) (q (w 0x130c67c86011329 0x11846ef40358922 0x18442b980350aae 0xdc46b88322806b) (w 0x8c48d8935000e 0x3d449f86cd0922 0x29c0af88c305a6 0x992003c45511b6))) (q (q (w 0xbac14081db051a 0x29ec6888a868047 0xb74067893d0c16 0x9ec16a415f800e) (w 0x2ac0608aa9102a 0xbac0718d5b07de 0x12446498ced02be 0x296c49186eb1b06)) (q (w 0x716499800710ca 0x7ce17280c701c5 0x30440a41c5838a 0x307425482fd0407) (w 0x124465c86c719da 0x3d449f82e103e6 0x20dc37581c5000e 0x85617580e483e7)))) (q (q (q (w 0xf46e841f383e6 0xb8449b88f31ae6 0x1c18c80ab0d72 0x1c07a893f06c6) (w 0x2c243424229842a 0x3d449f822905aa 0x33c410180ab000e 0x32e436384010712)) (q (w 0x71443281f30922 0x263a0e2c4550dd6 0x12a449e84ed00aa 0xbf440a80c114f6) (w 0x3d449f80070d72 0x20dc36384550922 0x80e06380de83e7 0x2ac06082d51029))) (q (q (w 0x230c101827d01be 0x1b120e2c007038a 0x6cc061420387d2 0x3242114c0df01ca) (w 0x5dc153422d81a2 0x12441c140c38186 0x95e0248c9282ef 0x9d2016c0310059)) (q (w 0xb943df40318342 0x33c41c442758692 0x57c49986c703e6 0xc417085d904ea) (w 0x1bac2d18cb919da 0x12440e2800701ea 0x20520afc9131ba2 0x6b418c828d8992)))))) (q (q (q (q (q (w 0x1b341cf86b90366 0x24fc0af88c306be 0x24d2153c00701ea 0x372467686e70552) (w 0x2164594886f1a1e 0xa9c1a486c5005a 0x1b3424881c50bb2 0xd7c16b89131ba2)) (q (w 0x3d449f815f1186 0x5e415642a7800e 0xd2417788490516 0xaa618c8d988517) (w 0x1a8c05480ef102a 0x2ca40f983890986 0xd7c16b849119e2 0x3d449f815f1186))) (q (q (w 0xa2c03287f3000e 0xa9c0e2806310b2 0x2bfc49e41f39ba2 0x7cc34986c30986) (w 0x24fc0af88c306be 0x57e248800701ea 0x24f44f38a7b0285 0x1743f98ae30496)) (q (w 0x2f1428c849100be 0x1246a088c306be 0x3d449f815f038a 0x8c40d74007800e) (w 0x176147897f058a 0x76a003c00708a9 0x50e16082c706ee 0x2a624a84e90151)))) (q (q (q (w 0x57e1af85bb0aa5 0x1f4c621860d172d 0x9f40d6803f0752 0x71616e86d106b6) (w 0x26d20f9c28f0bf5 0x36fa013c029004e 0x71c21240298626 0xf9c414840c838f)) (q (w 0xfea118c07f0c0a 0x52a145c1a10bba 0x52e190830f0f1e 0x26f20a1c14303b1) (w 0x26d20ecc3630c66 0x2600481650dae 0x61a153c16103a5 0x67431f41878416))) (q (q (w 0x1d44c5419d8bbe 0x160430d88790a8e 0x5c00d801c80eb 0x142c27e80118022) (w 0x16412583be8037 0xb2629d8b7c855b 0x27bc47682330101 0xfe4233817319f2)) (q (w 0x1ebc17140818a76 0xec0c042e186e2 0x176c4ed403b94ae 0x2c2c51f822a8303) (w 0x7cc1ee422b8c76 0xb9e173838107de 0x91c1ee888b0e11 0x25a41c082e903e6))))) (q (q (q (q (w 0x91e24d83ca83e7 0xbce43f87430e11 0x421b9c49b0791 0xd4432a83779112) (w 0x91c1b989e905f6 0x29c24d8103172a 0x278c008410384da 0x14dc2b442fb93d2)) (q (w 0x11f4008435189f6 0x9b433b8a930707 0xef631d88250bbe 0x254446785a51081) (w 0x27a400843c192ca 0x11f427d80108793 0xf2e2b589e90ace 0x14e41e8cac50021))) (q (q (w 0xfbc20b43e78bf2 0xf22200c40705d2 0x42206cac50f02 0x42209c5390a86) (w 0x97e56284ff04be 0x10040ea8a0106e5 0x177c136849b048e 0x7561e589e90826)) (q (w 0x10560ba86151219 0x7217dc54105f5 0x107602f841780c6 0x77c48c4435851e) (w 0xbfe17f895883bf 0x10f62a2867108c9 0x264a224c8ab1031 0xdec1e2445185de)))) (q (q (q (w 0x65c35e43c584c6 0x2b720cbc3f101aa 0x2e54131825906f6 0x7fa12cc49b0eaa) (w 0x1ef2131c02903ba 0xe6410c803f01ee 0x29f40a0835d19fa 0xbac018814281ef)) (q (w 0x17742ba817f0342 0xd5401f8c988733 0x6841758c6286ab 0x421f8c63b0bbe) (w 0x18ec3a98301086e 0x10de3708c228603 0x18ec2ef8a930601 0x50a180c26d0ea6))) (q (q (w 0x17741fd83410092 0xd060d086e10aea 0x269c21b82651479 0x18ec37085450e02) (w 0xfee3a888250bbe 0x240221bc44111b1 0x8cc0d744418272 0x7bc11681ac835f)) (q (w 0x49453e835d0316 0x8b6369827d05be 0x8ce360861d0831 0xce0648033055d) (w 0x22e219808b0569 0x10c2064c44d0ac5 0x1b4c16c827d0ec6 0x6440688008855f))))))))) (q (q (q (q (q (q (q (q (w 0xb640928d75143a 0xf72004c27d0da6 0x12c0d742b5959e 0x12e09b84651b2a) (w 0xfda09bc3d30cb5 0x149a064c4470192 0x32425d852d038e 0x63c0a887a70f66)) (q (w 0x1a2c347818b0322 0xc3c06b88031482 0x63e05388b88193 0x13e4ab804f02b5) (w 0x2f520adc27d0eed 0x29c46e41af8626 0x20940c08010838f 0x22e20c0c63b0ea2))) (q (q (w 0x207216cc2dd05a6 0x6921e9c83f101a 0x2ac21d89cf0616 0x1b0c2888cf1094a) (w 0x6c617581b087bb 0x21021fbc5010021 0x239218ec8cf063a 0xc6c12e441980d2)) (q (w 0x113605581fe888f 0x210440f88f516cd 0x160a22ac8cf11ce 0x1be41ee407580ea) (w 0x11860608c3688bf 0x7c4288874f00e9 0x1d600784910df2 0x39c232c0c50039)))) (q (q (q (w 0x68416044679ab6 0x11b617581b108d7 0x3d2238cdc90cd1 0x12264c6853d09a2) (w 0x4fe09f806508cd 0x37242c981750ecd 0x2d7432486c70aea 0x33c20bac00f0b66)) (q (w 0x119e1a48491018e 0x4ec4738d0d1015 0x2a144a3448d8282 0x118423884a70616) (w 0x2372230c0110182 0x190c196448f8436 0x33c4433843b0d2a 0x3c3a980c1094e))) (q (q (w 0xcb628980c1138a 0xc6449e8d0d1029 0xb7446b443b8636 0x343448f44998912) (w 0x22fc14e846c8957 0x247c361851108be 0x15342a380110922 0xa760078489131a)) (q (w 0x24543b683df0655 0x30423884a711ae 0x151c00885130912 0x2042195c98d0a9a) (w 0x54e24480ab02a6 0x122448e84b91229 0x4467886c70636 0x12444c6854d0a8e))))) (q (q (q (q (w 0x235c24c831b02a6 0xcae14e832b0912 0x168467880ab12f5 0x192c0ba831b0d8e) (w 0x1ae400888d716ba 0x14f4248832b053a 0x12244c6854d0a8e 0xd4c0d88b8282eb)) (q (w 0x12244c685510756 0xfc45c183aa8363 0x154446b831b0362 0x247c24c8489131a) (w 0x151c008817503e2 0x5d6244898d0a9a 0x151c0088075123d 0x6c6244898d0a9a))) (q (q (w 0x39a0f8c38108d9 0x14640a2815300ca 0x132440884f5064e 0x22fc169898d0936) (w 0x5d40d8848903e2 0x1b8c191817680cb 0x1960ba80650602 0x2ac58c83e51229)) (q (w 0x144418c8cf1094a 0x235c48f88110d86 0x151c00884910956 0x516244898d0a9a) (w 0x4d40bac0cf1229 0x1b1c0ba41b18182 0x12440d8815319e2 0x26342a685470022)))) (q (q (q (w 0x5d618d82df0912 0x6c657684e311f1 0x514244817511ad 0x5d618d8a82828b) (w 0x247a0a2c14500c9 0x440a280750912 0x7c64c6854d0a8e 0x2ac06081551021)) (q (w 0x94448a86c719e2 0x151c008849105be 0x122448e898d0a9a 0x24540b382f682ab) (w 0x13d40a98cf10d8e 0x1b8c1968811064e 0x15342a380110922 0x55416f8489131a))) (q (q (w 0x1960a2806503e2 0x506614814111ad 0xc8c24d84c9027d 0x20441968154827f) (w 0x1c9c614891f0276 0x1d424484910dc6 0x26342a685470022 0x1c9c0328141027e)) (q (w 0x119c244898d0aa2 0x26342a685470022 0x1964c6853d01ea 0x684011897f0839) (w 0x2646b340238bbe 0x137c23a40758ed6 0x1cda07ac5f30bde 0xb6a09dc36f044e)))))) (q (q (q (q (q (w 0x1a1209fc56306ea 0x26ba0a0c27b0d06 0x3c01141458342 0x54e10f87b88047) (w 0x205a0aac5dd0b21 0x153c53141f18182 0xa761af8806843f 0x4217bc61d0021)) (q (w 0x1032180c47f0906 0x2be4033432b8eae 0x1c841648010865b 0x46a1bac757052e) (w 0x2e40778a6b022e 0x14ec09840b9801e 0x1d7420640ef8a6a 0x46e3ae825e822f))) (q (q (w 0xdbc1108ba9033d 0x144c28180108263 0x7d600781f4833f 0xcc2110c00f06f1) (w 0x3c199425f801e 0xcce0078d328663 0xa221b7c00f0cd5 0x3c6b44289801e)) (q (w 0xc26007830886f3 0x2f6a1c0c00f07c5 0x3c1a243e3801e 0x28e00780a2868b) (w 0x22a20fdc00f03f5 0x3c34f43f1801e 0x11b6007885288bf 0x1b2a238c00f0df9)))) (q (q (q (w 0x3c05e4483801e 0x107e007841e817b 0x99212cc00f04b1 0x3c1154265801e) (w 0xd600780348457 0xdd2007c00f07f5 0x25f21fdc50701de 0x1244676896710f2)) (q (w 0x21e410f84a48913 0x12662488bd30982 0x74a25bc0c50d51 0x9e41ff80e3006e) (w 0x2bc0db4037883a 0x164a0dbc27d015a 0x1a6435588f702f6 0x33e46768ccb003a))) (q (q (w 0x5ee17586eb0a76 0x202011c2eb0045 0x2cc20e40818c7a 0x1daa059c0e501c2) (w 0x20e213cc0d501a2 0x141400843ff8c6e 0x2422077c53b01de 0x12ee4f78ac30bf2)) (q (w 0xfd225fc0ef1971 0xffc49943f58632 0x12be34a84ae87ff 0x5562ba86c702a9) (w 0x17742d644c38bfa 0x1c42262c5750342 0x1386377898f17b2 0xcfc1c082211b59))))) (q (q (q (q (w 0xb3e16783f4867f 0x68416384350285 0x50e17586e90bbe 0xf8a163c0b708c9) (w 0xb1c07043e38a2a 0x2ac40e943238646 0x2de05b82c7083a 0x91c05b820b06f5)) (q (w 0xbac0eb40b786e6 0xbac0a2843c83a7 0x29b40228084828b 0x17ac4e9820700d6) (w 0x1dc3be4045823e 0x1de13884a880d7 0x1b1c453846d0951 0x27442078463011e))) (q (q (w 0xe2a042c0c10afa 0x23e0998641147e 0x3ea099c27d0d11 0x134400341d78986) (w 0x9f41138130840f 0x3602098c6d305a6 0x1ba4262420b807e 0xdee4568950844f)) (q (w 0xe2e40f818d1025 0x1ae40148397035d 0x137c02988e0872f 0x17bc23a895d12b2) (w 0x14c46c440f8be6 0xdac09382f8886b 0x1b34189827f0fee 0x10d449741278dde)))) (q (q (q (w 0xd9a17cc43f04ff 0x1ae414d8d730d16 0xdae0c689648627 0xe1e3aa83871935) (w 0x10d635c8b130535 0x10f624886c704b9 0xd3437a846f1745 0xd9c098879b0276)) (q (w 0x3aa098c6cd0d4a 0x48c084809b09ba 0x2fc43cc89cf0756 0x36040cc830d1096) (w 0xd3c07e803f0262 0x1b3413e8a1306be 0x3ae375837c8137 0x234207ec0211261))) (q (q (w 0x249a084c8c100ca 0x42091c95300ca 0x19449741318a6a 0x102c130413b92ca) (w 0x210a0ccc7bb1766 0x2362130c83500ca 0x24fa1a6c8e900ca 0x20ba1a7c92300ca)) (q (w 0x1b4022436786a6 0xdf6240838280db 0x124425383a10951 0xe8630488ce8707) (w 0x10d2205c7c111cd 0xbb2100c3250402 0xe02176c2dd0d72 0x18440ce82390a02))))))) (q (q (q (q (q (q (w 0x1b9c2ef845b0aea 0x2740cc43258d86 0x1e8c0f0814f0d22 0x1ae420a81f505ea) (w 0x362204ec6cd0ca6 0xc5c16e86b903f2 0x375c53283dc829f 0x666248835f07f6)) (q (w 0xa84510803f0469 0x1ae41af845912da 0x19720f0c31b05ba 0x16e20fcc6eb051e) (w 0x6c01d42f588b6 0x2c9c30886c1135a 0x1d5c22d85750bb6 0xc5e28883f68077))) (q (q (w 0x11f443f808f009d 0x13e3a882050bb6 0x248a047c44912a1 0x14c49f438184fe) (w 0xf7609d838100ca 0x82e1af820b1451 0xfde4a480651249 0x10d6496806512c5)) (q (w 0xd32224c18d0701 0xcac48e43dd87ba 0x118e0c689108657 0x2444232c0651241) (w 0x2084032881288df 0x131627984ee8987 0x2a5a1f3c75d07cd 0x109418384b30482)))) (q (q (q (w 0x194c31485bd09ce 0x2472120c6ef0d72 0x245c4908833001e 0x1ae41008262884b) (w 0x1ddc34583068403 0x17fc22684b884c7 0x1ae468343078636 0x24442e78924889b)) (q (w 0x36745ae80230967 0xe640a1892c89bb 0xd9404144df8dd2 0xf344b783f11076) (w 0x7b452287f50022 0x249c4a7817b0dd6 0x137426f89350246 0x253a041c2eb0b66))) (q (q (w 0xdec4a8893507f6 0x20e04184dd09be 0x192c37483991221 0x20c32985d516e2) (w 0x1c6e9892e8107 0x18c6af833282f7 0xdc45c680df0da6 0x26ec1638b6f087e)) (q (w 0x2dcc248891b13da 0x1945b686e70106 0x216c00840638966 0xcce39080810036) (w 0xcea031c0631b05 0x18c6ce437b879e 0xa640b081d680c7 0x75e13e86b90636))))) (q (q (q (q (w 0x13241b98159048d 0x56624d826d0eba 0x11f4115c22b195d 0x8143a883a505e2) (w 0x56446c81d71262 0x23040bd85b3082a 0x1c085892d00f2 0xa421ccc08300c6)) (q (w 0x246c163801d1662 0x92420a849103ea 0x15d40ce845b0d8e 0xe7412342918dce) (w 0xdbc136875d06e6 0x2f7c20e80de86e7 0xdce24d8372873b 0x26f40b78531085d))) (q (q (w 0x14d407743a592d6 0x2ca124c249071a 0xcdc14640b38936 0x1b9c2ba819d013a) (w 0xcec46d849b04fa 0x4440b787d5079e 0x112c2bc86b90dde 0x230c1698937069e)) (q (w 0xe6403182491276 0x189c26b409d8106 0xfc0c488b70b5a 0x23941af814f1452) (w 0x23344b082d3137e 0x15d41488955086a 0x28820b7c6e700ca 0x2c9c46d81610876)))) (q (q (q (w 0x230c49e82d3064a 0xe6404e816f1276 0x18c04185b30d72 0x1bbc1698446813b) (w 0xa3608b88de833b 0x6763638491033a 0x1c8425d88871075 0x23c4df875711be)) (q (w 0x253c463819d12a2 0x27449a8123124e 0x17c4031c08300c6 0x20c12489128107) (w 0x192c03185d516e2 0x249a031c0630ca6 0x19ea041c92d0286 0x4419a888b0d2e))) (q (q (w 0x2094370863b0c4a 0x273c055833b1262 0xf3c18d80831182 0x24b438389270bbe) (w 0x91c0c381d48107 0x126c136875d07de 0x20c01088d9013b 0x1c493892d02f6)) (q (w 0x2d8c632882a8043 0x1941e7833b0562 0x4ca041c0230dce 0x3442e6850902ae) (w 0x210422a835f01aa 0xb1c21f88cf063a 0x1b9c248891b1376 0x35635c82dd073e)))))) (q (q (q (q (q (w 0xf3c17e81b705a9 0xb741af803f04fa 0x8c04180d482af 0xfc23b83a881ab) (w 0xe744218b6314fa 0x2884055811502da 0xf3c35c831b0542 0x9f40b580650a3e)) (q (w 0x36c4199416b85ba 0xfdc084816b0276 0x35601180d50412 0x1d741b984c7048d) (w 0x8c032811b04da 0x26ec1f5882c8237 0x46c45c849102db 0x8e01186e70e0e))) (q (q (w 0x61e46789bf1171 0xd320cecc730819 0x67438380230236 0xdbc41f402381aa) (w 0xac4466836505d6 0x207206ac3cf0676 0x44c00885cd00e2 0x25fc522883f06a6)) (q (w 0x6841b789f30582 0xb7437382eb1342 0x55c686881c8227 0x3544b08113119a) (w 0x852089c4350d9a 0xe320cec7c70062 0x23344b58519159e 0x25841b7883f033a)))) (q (q (q (w 0x44c47289bf0936 0x8e0108023086a 0xd941628b591075 0x23a089c6eb06a6) (w 0x1fd408982b10552 0xb741e782eb03da 0x7840ab808e8227 0x336c0918113118e)) (q (w 0x253c146808f80ca 0x1c01080230227 0x204c05988d88043 0x1bbc2ff8253188e) (w 0x24bc0e984928047 0x8e49280070046 0x183c0d188950211 0x2ac06082c7139e))) (q (q (w 0x2614357830b0426 0x349c3a6886b13f6 0x194c1cf8307125e 0x8c49889250216) (w 0x126c24f41a3800e 0x24c40d188d905ce 0x8403189270046 0x20e4175836e8047)) (q (w 0x311c5e583651476 0x1bbc18d833b0562 0xb020d1c653079e 0x7b4140884d006e) (w 0xbac0d0836f12fe 0x1b9c632403780ca 0x75411d882a83ab 0xdc16e81a3119e))))) (q (q (q (q (w 0x23c0108653073e 0x26c40841d58046 0x55c16e80f5079e 0x20ca109c0630d9a) (w 0xb7407a83cf0136 0xc14105421580c6 0xe34055851905da 0xb741cf8979052a)) (q (w 0x8ec04d87ee8477 0x84c20f821502e2 0x68c01b81d5029e 0xe7c16e808f01ea) (w 0x843298063079e 0x67401b41718046 0x2374129880a806f 0x68e24d8322833b))) (q (q (w 0x5c6010817100d2 0x8240b582430275 0x194c09180370212 0xdc0d1834c806f) (w 0x8c010817107ee 0x10540ac4021800e 0x1504115402391b2 0x8143a8803788fa)) (q (w 0x2304011833b1262 0x1e40bd85dd09be 0x841e78927125a 0x1e604180d48047) (w 0xe92041c29111c9 0x112c37786b90222 0x20fc16983710d9a 0x46c1b78955119a)))) (q (q (q (w 0x1c1c03c80830936 0x15e42ee84df02de 0x8a03cc0230042 0xa4421a40838226) (w 0x84011808300f2 0xd4c175846a8047 0xf3c19d82b11182 0x1fb45264079924e)) (q (w 0x177417586e90342 0x26c48840838aea 0x42c49483cf00f2 0x1c9c04188c100c6) (w 0x840118653124e 0x204c193802a80f3 0xe0424d84c91222 0xbac1a0408391b2))) (q (q (w 0x7dc08a83548137 0x58401281550c46 0x273c0558b311442 0xf3c35c87070636) (w 0xbda06ac27d0af2 0x24bc6938a0d0cae 0x24c404d88c101aa 0x42c493808300f2)) (q (w 0x194c01080631252 0x92401040238046 0x100446340638046 0x1e4169843c80f3) (w 0x2cc3778819064e 0x23c46f89bf12a2 0x18e011802100c6 0x8c03182490245)))))))) (q (q (q (q (q (q (w 0x2ffa010c0070042 0x2332011c0210286 0x22ba011c02303a6 0x18e010818d06f6) (w 0x1d7404984130795 0x2746f6802080f3 0x8c393800700c6 0x28ea011c021014a)) (q (w 0x194c18d80fb03a6 0x18c0e988ce80c7 0xc12031c021031a 0x3645148ba91866) (w 0xdec5ba89471352 0xe7c3af806306be 0x6343298727079e 0x238a031c021000e))) (q (q (w 0x22e2041cb6b0802 0x23e4d981d30646 0x15f4060811107b1 0x112c14f86ef0a12) (w 0x237447088e7033a 0x9f432986b911c6 0x63436881a305a6 0x23c0318021000e)) (q (w 0x2dca011c02300c6 0x18941e440638286 0x50c46888250ea2 0x1074153408f8bbe) (w 0xb0c13d828f0532 0xebc1d5823d06a6 0x7b441f87f9027a 0xc6c17581a1028a)))) (q (q (q (w 0x258c4b088cd0dc2 0x23e16e86b9011e 0x9f440184cf0849 0x8c0c682dd011e) (w 0xc1a047c021000e 0x12c41d088c516d6 0x1672059c65305ba 0x366010831b053e)) (q (w 0x2ac06088f5139d 0x2dc406c88ae8217 0x63404781d30166 0x18c041408f8042) (w 0x23443aa810280c7 0x258a041c1431172 0x2ce47288cd05ce 0x20c059840100d1))) (q (q (w 0x1c011808f031a 0x2c443f540d98042 0x12e405b823d04d6 0x1d5451d812d117e) (w 0xe8446888c504b2 0x20c05980d91172 0x63425889b300c6 0x23c01080070046)) (q (w 0x20e04e88e880c7 0x20b419a83671311 0x1b8431d800f0c4a 0x177c0418751077a) (w 0x3e169818d0962 0x126c19384c91041 0x258c1b588e9053e 0x47a041cb5d1292))))) (q (q (q (q (w 0x14242be80c1179a 0x239c14f830b02ea 0xf14123409d91ba 0x22ba059c7550936) (w 0x273c055859d0972 0x29404e80b30616 0x18c0078b5d0106 0x1c011818d011e)) (q (w 0x2ac03b400f8042 0x26b4100867f07ca 0x311c41585fd085a 0x13b41a9836306ca) (w 0x1bbc18d8adb0562 0x15e425883cf0742 0x8e32982dd0d8e 0x18e45782dd03ad))) (q (q (w 0x63400381430046 0x76a011c00f0042 0x293422e8d65045e 0x1ba40d082270516) (w 0x20e2ba85dd05d6 0x17f429c847b0471 0x2b6c07d83d709da 0x1d7c25883a10636)) (q (w 0x18c1cf8727031a 0x177425880230106 0x1c007818d0aea 0x37b2011c7270042) (w 0x3c0c6841502b2 0x10640118021000e 0x602011c1a30046 0x107201bc751006e)))) (q (q (q (w 0x13b425480df092a 0x17f40ff87150156 0xdac017831b02aa 0xb7436385dd006e) (w 0x2ffc04d808280c7 0x3c003802300c6 0x352041c0210962 0xb741cf818d05fe)) (q (w 0x3c011808300c6 0x20ca031c021000e 0x18c457408391aa 0x23a2031c021031a) (w 0x177420a803702b2 0x30419b880a806f 0xdc20c408f8156 0x63401180630346))) (q (q (w 0x33a40078021000e 0xc4071400f8042 0x246c16385a105d6 0x8e2ad8ba10922) (w 0xc6237855b040d 0x8e2cb8023001d 0xde2cb84cd001d 0x1b4c16e80f7001d)) (q (w 0x3c01b803080c7 0x8d414d40378b2e 0xf8a04dc6b90532 0x14741c587f10182) (w 0x52428c870f125e 0x86411183ad0e6e 0x26c186820b042e 0x53c509803f01ea)))))) (q (q (q (q (q (w 0x165c007890707ea 0xd7c393827d05ba 0xf3c15880370046 0x8c01b835f0b2e) (w 0x8e2cb800f099a 0x235a01bc5c9053d 0x165c007809d89a2 0x2c2011c1a30046)) (q (w 0xdc6db8c99015a 0x159c2348751123a 0xb4c1e786b90aca 0x1514150831b04fa) (w 0x1e9a01bc8d51066 0x14245f4881117e6 0x24640e2803709da 0xb4c5108025079e))) (q (q (w 0x247c18d89cf0d72 0x34c01f40a5831a 0x9f41e780a5000a 0xb4c51080251232) (w 0x247c18d89cf0d72 0x199c01b4005831a 0x193448584ed0d0e 0xb4c35c8a21000a)) (q (w 0x247c18d891904fa 0x22246544005831a 0x20c3a8853913d2 0x235c49080050c96) (w 0x2e840078007099e 0x842002c1a30046 0x15142848237083a 0x26c15c400f9262)))) (q (q (q (w 0x9f4658835d032e 0x9618d82d30b86 0x1d3411982f10acd 0x24c449781e5002a) (w 0x196460c40379246 0x3e421a87511112 0x37c3f8841d0c06 0x236416982b3052a)) (q (w 0x3c40989310a8a 0xdc3108025106a 0x11bc46c8ba11246 0x8c20280050246) (w 0x3c24d80dc801f 0x27a41bb4005800a 0x22fa007c7510a72 0x20e00284cf03a6))) (q (q (w 0x14052c1d31181 0x18d468a40058106 0x17b4216852b0a4a 0x3ec56d8ae30756) (w 0xb641af831b079e 0x142668bff1bda 0x74c0d1818d115e 0x13542af866c8107)) (q (w 0x3ec56d8ae3085a 0x24a41e780251416 0x294488835f0636 0x8c2028005124e) (w 0x68c46c40a58106 0x102052c083014a 0x1c7c66b82650cca 0x58434886ed0886))))) (q (q (q (w 0x26d407885790ae2 0x27c08e841d00ea 0x36c53580010132 0x10141e786b9106a) (w 0x9f43618023124e 0xb4c1af803f08b2 0x3040028a290312 0x20c052892f0a2a)) (q (w 0x3418140018f2a 0x248c264857d1b4e 0x413c801f1742 0xc345d687a30ee6) (w 0xfc1c5809b0616 0xd7c0ab814f08b2 0x24bc49483cf11b2 0x1413e8195014a))) (w 0x10141698083124e 0x18046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,963875877064974376),(1,1393962650317419330517230361919151664936402950),(2,117656200323112),(3,1835104),(4,2150192940648261366820086462357535),(7,140203907621023),(8,14631420108),(9,1013423726283423879),(10,9335079445721493610551),(11,119860593524871),(12,963876435411075158),(13,139103322218702),(14,9798992004),(16,459419944321720360),(17,15502581800),(18,309520676933381777980219891743),(19,37936842579973),(20,4612208468423514431508),(21,557137702330722682755609075772),(22,134154848116869),(23,17047003262),(24,8456511574),(25,73752592410659408877494324),(26,348491351847953543707536760620921853821063),(27,64682180487388371777822775),(28,1613957),(29,626470506182461410584700559401),(31,279253966913970183),(34,343041183845441343247588703615674467057717),(37,631421964071222995438592581673),(38,968376734893375635),(39,77077913371533560996610089),(41,16980385985),(42,9298154361448183603253),(43,554003234286264358),(45,123709487816756),(46,609136020495963651069638131753),(47,9195020328),(48,9933299845),(49,32040297648342925784186911),(50,2089175),(51,648593671881523241),(52,12885827648),(53,571996307237786004057555607687),(54,343041183845441347177852000468779165425717),(56,1013422626704695429),(57,14765449268),(59,1098999269183553684),(60,132506252222623),(61,72845455396146612872118417),(63,309519165997544756919495245870),(64,9445818460258180980943),(65,117653583077416),(66,8302025739450421846161),(68,1035949973442117791),(69,8449410521610939695156),(70,37783101295547710410498089),(71,7084220829372718178357),(73,132506252320961),(74,9372081014205542219836),(77,18135953568273963010940934),(78,12885696576),(81,1040457422702567571),(82,117656133214248),(83,1581108),(84,628949711360505988117699920019),(90,1098981675520647220),(92,8117436674581996920977),(93,103365100068916),(94,112710479159430),(95,532352604456945896481807065129),(97,846777893941313576),(99,1220660),(100,51839671380778084125626657888182935539409382682179750446298898463),(101,119860593139845),(102,10537312308),(103,563005483121025065),(116,36874525164759746403885085),(117,1139536614907371703),(118,79327204186965461012833467434564999974414723166814212),(119,1031448024693031127),(121,986391683158745236),(122,69826169716801),(125,69827377856572),(126,963839597006733376),(127,1491011),(128,42041257451984714689062427565229244563),(132,100064014549046),(133,1134989024076161077),(135,38387564205356125650427921),(139,132506252402881),(140,604184865318429917035959107732),(145,126452293746774),(146,35665377961693286171402247),(147,4686035977114797482015),(152,1013432526134952140),(153,287220225067785506588129902598),(154,125907839983764),(155,6752071343057886617641),(157,138546921832534),(159,11510719344381012873577388494038086513384818548766),(160,7932924201694904696883),(163,711654509541597217),(165,20771337607261432429258640997132517392),(166,16912449588),(167,571992890495377453),(168,15089999660526313381934),(169,33854018585804027250221100),(171,38387748591711177524289565),(173,4611938250246647554089),(174,64984448741187539872178217),(175,2576175536713881141762049133969463),(180,12617965620),(182,4990029900503500646972960407027767),(185,1153054010859307153),(186,864776898751209525),(187,135255367016582),(188,125905154768936),(189,1085485166262747222),(190,125905692565556),(191,8560329705974398378119),(193,1026915284114505769),(194,12282265652),(195,8302003207153063034934),(198,2072663),(199,100059853537332),(201,38387232159450402621153321),(202,4685936896273862246447),(204,626470505961037377419266678837),(205,15369732229),(207,14832746653),(209,1581096),(210,1139548160517578940),(211,9076838540037728886919),(212,9408879933364500881543),(213,1035949974515859615),(214,292188910518474554870438731817),(215,563013731270221877),(216,1085487370721894441),(217,864792845494951977),(219,160627567726430197933219020928490053738502),(220,18135953568273414127517705),(221,1148550411231920335),(227,125351036977204),(228,1103502868676247684),(229,64984448786244979776741407),(230,140752589668509),(231,126457663250599),(232,117660697682006),(233,1499176),(236,4686036009553746206767),(238,33853944789819433645621292),(239,131948576833633),(240,572025876515315765),(242,139103053725792),(244,125908846616709),(245,172884213733461341402471083840784918888477),(246,12349218856),(247,34088551882774),(248,125354325606428),(249,1148549861475885239),(250,12483674284),(252,7932969247590541787283),(253,77380661434359821083853020),(254,37783433390964441904250925),(256,2535578529251208416404682695884820),(257,125908510875700),(259,1835081),(263,604184865318429929678664278057),(264,1286280),(269,37782769240621044768088105),(270,519990433655269480112784834612),(271,1031446924644360351),(272,106115691282591),(274,270246767524872212),(276,864791193141157929),(278,2353021977261596617894242703106052),(280,11419241682132122102757107653146825179132216885254),(288,38388006967747942606610463),(295,7932964723096904826934),(296,563012082606710825),(299,135254359744647),(301,132503030849576),(302,604178212389030832753479180341),(303,103915527053364),(304,86869875015710),(305,4612194955975163486249),(308,1013416031312281672),(311,657599221734383657),(312,14161658060),(313,4686036006804967137335),(314,1144049557564457012),(315,995365345026801724),(319,1013427572224737344),(321,95042914215101600206511034206175997971371392219029534),(322,846774597487591476),(323,12282388532),(324,9408623198495705374772),(329,4685765759487552249885),(330,864791193946562613),(331,1139543211977195725),(334,64984448786244979776823351),(337,74357940782199960312643636),(338,117653516066873),(341,9002857885867223187508),(342,3800358077694784905233),(343,2150192929464553828238399742648326),(346,104465954168978),(349,901258132033129809411611992108),(350,923341288241266833),(351,103913848496181),(355,1220742),(356,9445818456959310553295),(359,4685909879623900373021),(360,11601962843360800837048674933414710841563989295108),(362,292763116192899092),(364,105565330546741),(365,4612194960923569856553),(368,4503227284614795707067855928631327),(369,31435871654545605244936233),(370,12416639028),(373,12416639016),(374,35738087759892),(375,12415565864),(376,1148541615004549206),(377,77380661375804778315612350),(378,9335137995816192131287),(380,9335065892585374138432),(381,9445881516150522372289),(382,4685765759487887794205),(383,138551350878261),(384,123709689569425),(388,626473226191728011716364329117),(393,95044010419391737808265729554396977246929966034223110),(394,38388006967747942472499229),(395,16980353230),(404,14765072517),(405,1139534415212183624),(406,609136625549358398486132850729),(407,7932901679850490855571),(408,139100905914420),(411,562980193548083220),(412,1139543211977138364),(413,38388006918186353922859061),(414,4685941425715099918383),(415,633901773675301922483341852831),(417,16980549684),(418,9445872508950931685428),(419,139100905775156),(420,2007092),(421,139653412798569),(422,105561572687936),(423,123153758814294),(424,1153061707440677072),(439,1040455223410622623),(442,9335137992517187502295),(444,9408979022453115568285),(446,132506252427473),(448,963838496421363776),(449,120960708673677),(450,123315119551120690450546719),(451,1148548761964257439),(452,1004420928095117408),(453,117658214170652),(454,127008492937348),(458,9408965504507206557855),(459,882774250401234997),(464,117659959001142),(465,5192853998652575074272923622055969),(472,572025879400980509),(473,15099961385),(474,15503909048),(476,1507475),(477,1148557008301383839),(479,463901001410486280),(480,628949710769930917195077296169),(481,81917307691044),(483,1139543211977056444),(485,140753663434974),(487,67),(488,9445818456959176335564),(489,72541379050628161584160821),(490,9445746396615620681873),(491,10604240983),(492,1348743503205765181162919812361889299993723463160056627244),(493,2535581007851997329148947311476765),(494,567521729212760128),(496,4169450606597618802705),(499,1085491219684401311),(505,8744788131264694026292),(507,125352782102614),(510,4611978783192244264977),(511,8412683672143465807902),(513,126457663250566),(514,15436791927),(515,12953510035),(516,4686035980413466746921),(517,117660630089792),(519,1144038008732606550),(520,10469695516),(523,80273543839784),(524,16107700288),(525,563017030409134125),(526,9799016488),(528,17047404663),(531,3578961117264539361297),(532,563017030543646797),(533,38387453520367191903887401),(536,262463237633904823839481896966),(537,16443547700),(538,131949851967574),(539,139102582915136),(540,9002839868166621372477),(541,8265109671722684489781),(543,139103322169492),(544,292763116058697757),(548,1139528361791193152),(550,69218234859597356924837938),(552,426024),(553,1112490274037334068),(554,76169411005187946544332853),(556,571992890495377430),(557,1085494519158989007),(559,1107994922022248500),(560,2810193379723573054963842791888956918918979625),(561,16980295752),(562,14429438024),(563,14430085172),(566,950345842971263121),(567,8456421448),(568,626473226745224938659165888705),(570,7181353014),(572,9335079445721493717047),(573,140752589652175),(577,120955272724532),(579,8322211912),(580,76473634987719826242986143),(582,7932964710999793082399),(583,4624864796390435516673393112293417),(587,12953510045),(588,76473561182723084641681567),(590,117653515976756),(592,2535563662182935433296210846433284),(593,711638568502304823),(595,14765555860),(597,118208037093448),(598,58830784634918),(599,16846127252),(602,1062975421308510260),(603,15369691269),(604,5460799257900835708988),(607,1031448024357462199),(608,14899929286),(609,85770363387932),(610,123315045764145496264917058),(612,1507485),(613,1108011966600462484),(617,4685936901221664596009),(621,14765670452),(624,21104030021520125131759170942168170524),(626,1144037465621373086),(627,572025879736934462),(636,117653516058676),(647,1098979475155214388),(655,17047142519),(656,572024229798355023),(665,2150173131189928875084353894891550),(668,140752589643935),(677,12214607926),(681,21104030011616605038728964089338888248),(684,4685765761687112515631),(686,140752588628061),(699,7084369465202650300469),(702,15101100189),(703,134155116716180),(706,69826908086366),(707,17046683745),(708,990907380433846404),(709,1099006416277250196),(714,571987392802971689),(718,15301640279),(722,4685936895723972141087),(727,10469777436),(741,123708816654469),(745,15436873830),(752,132506789388328),(753,170161456479584663999728471862468642512942),(755,131957033582633),(762,3726535066004918345748),(769,4612194960923167006737),(783,123709756670111),(784,7895877568617414844469),(789,1293587512205800090537105071940895644122775558),(795,123709488029855),(796,33854018585813373099032620),(802,77380144848943670346776751),(807,21103969164386584899639153138088656940),(808,1013430876330254481),(812,140752589668557),(813,1499188),(822,172884213976857684286674505240431135539230),(826,60147896912499983266537513),(831,1013430876330508447),(851,14094467124),(856,945824647734861876),(861,7896071240446439505981),(863,314474553079813667132507963450),(866,14430011444),(868,1022418281489924148),(871,139103523487844),(878,1148519072331612332),(879,126456051867702),(888,292764215100563473),(889,37783470270965980770877486),(893,38388006990243397869436975),(898,121504558719084),(903,15503966423),(906,68726725247036),(912,1153060607929049303),(918,21103644531929143198848045331077283846),(931,8412706204990915715124),(933,3209985700644520271879),(950,1080989263283986504),(951,1751958533056086060),(956,1031448023820116116),(963,101709120962600),(964,16912449633),(975,1769972931565568044),(980,1842030525603495980),(984,292763115857453076),(986,14942340130748496445506),(987,1004372544281042975),(988,33854018585804027250196524),(991,76775866442592694123528244),(992,139102583783488),(995,118210453495943),(996,623986464415239727803475075113),(1004,1040432131183337631),(1007,963850593599782998),(1010,140754468872411),(1012,454896551404675113),(1024,572017632325591071),(1041,5111711973284187454605911764631605),(1054,292763115588919313),(1058,4612194980715517452305),(1064,572025878662783005),(1067,126454307037212),(1070,604184563050077046374523355284),(1071,572025879736918108),(1075,990907379360178324),(1076,4686036006805034360880),(1078,1000293939306801620495058288684),(1080,563013731471810620),(1091,571992890360979485),(1092,1153061708514468047),(1103,123709890871368),(1106,76776087717974078922547392),(1107,134155519369363),(1111,16912449623),(1112,950360687451996212),(1113,15101288500),(1114,67103315660577396190797865),(1117,122056462254143),(1125,2398328955903137808413),(1144,59380540940356),(1146,1134992872366907445),(1148,15301681193),(1149,123709488226439),(1150,157908631861047200754963323571792169304070),(1156,1035947775090065607),(1159,123709488226502),(1165,127008023134343),(1190,9445881521099398504638),(1203,135254628819103),(1205,572025878461472799),(1207,126456722956352),(1209,113260906135695),(1211,572025878662799391),(1215,968375087236694163),(1220,3210012722792375951391),(1227,139647976980532),(1230,139103322169396),(1231,3800484173536549052457),(1234,1148541614803132575),(1243,7932969247590541836447),(1245,1108009217821393055),(1246,572025880072536126),(1247,139103322169537),(1248,572025878461554743),(1249,69827377872958),(1251,671105067646361629),(1252,69827176415294),(1253,1130473333377974334),(1255,32989040254996),(1256,123709957996701),(1258,463926291520200745),(1260,4169450606598088564777),(1268,140753663434957),(1270,1040455223410835663),(1271,123709488152735),(1272,572022030372397118),(1274,64683361092535831526817847),(1275,14765711412),(1282,38387748713329811161628742),(1283,135252212572212),(1284,101165606961204),(1289,4685765759488022167590),(1294,35667111960142564081082390),(1298,4353710855362368151590),(1300,571992890495377446),(1301,76774980764688875326267534),(1306,69827377856604),(1309,8855464076159572877366),(1310,633898146676441616215547707565),(1314,135255031505111),(1324,1139537163991171100),(1325,1835095),(1328,8855148793948214386743),(1330,138003138732094),(1331,9003038048546163638420),(1335,139647976980508),(1339,100615985537171),(1340,13758783636),(1341,16980263069),(1343,1153047963545354439),(1344,995364245313847404),(1347,66494757456468487667359785),(1348,1013430876867518663),(1349,134154848600212),(1350,572025877991792671),(1351,968374535534575763),(1356,9371891814639795150901),(1359,4685909879623765975069),(1360,135254360244371),(1361,118210789040275),(1366,314470321470415540720478142508),(1371,572025877991710751),(1373,4686035998006323879967),(1382,12349153413),(1383,1507461),(1389,69827377725500),(1391,121504558719036),(1393,69827377741886),(1398,15435898921),(1399,9297978754048064987190),(1401,9445872513900143747260),(1404,9076843046387410083975),(1425,105565330546729),(1428,1099003667498041476),(1432,125909182554260),(1436,9445746345482826522686),(1442,1035949974516015238),(1443,9298194926832661831741),(1444,1134992872836702269),(1445,16106987561),(1446,572004985123282975),(1451,4685765761687112384543),(1459,292766964819157021),(1464,15301746793),(1468,14362787959),(1469,16913301621),(1472,138552827412577),(1488,1753185),(1496,35667149065325183895003177),(1502,127008022913159),(1505,62129588469840),(1506,122060220211335),(1507,1148518522240155807),(1508,138546250604604),(1509,572025879736918076),(1512,68727262240860),(1513,118211393142943),(1521,38387232159441056772317225),(1523,139103053660188),(1535,12214526006),(1536,4686035980413735206944),(1542,14429184071),(1546,4685765759487485222944),(1548,981902380337037398),(1550,9371954918371362455710),(1568,130307430326404),(1571,563017030878896181),(1580,76473782561672966145056988),(1582,139103322013844),(1589,4169256928723025199145),(1591,1044961022799061125),(1593,1157557610485874752),(1609,16510542022),(1610,134155184300228),(1628,14899929271),(1632,123709958094929),(1633,4685765759487552249873),(1636,14765162629),(1643,1139548160517439645),(1644,3726494533608876089364),(1645,17047535735),(1651,139103322128532),(1654,135254360342735),(1656,134154513129620),(1661,122060220301447),(1662,3578961115065449054239),(1663,9335137996365948010660),(1670,16980304029),(1677,1212425),(1698,4611978786491785797661),(1710,9076870068535266394247),(1717,38387748627738325342937126),(1718,4612194960923569881133),(1721,157908631861047200754963323570142096556038),(1722,463904850171043881),(1726,139103322169540),(1732,571992890830938160),(1737,74357719596934552620417159),(1754,1013423728363823249),(1758,125358352932996),(1764,125908712800453),(1765,125908243038405),(1769,16980517089),(1782,12885614656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2740116 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24440008053040d 0x604180a5125e 0x7b4496810f0fe1 0xbac0028ba102f6) (w 0x170c05280010742 0x8c04189271222 0x413f82068003 0x605280831222)) (q (w 0xf3c463833b11bd 0x49c0fe87a8800b 0x1ae41b28b57070a 0xc6c16e86ef079e) (w 0x1060328586801b 0x25c01f81b70265 0x37c0d5841d06a6 0x4ec01282610a7e))) (q (q (w 0x1041a78465087e 0xd3454c89cf0156 0x12c41e789530212 0x19466d82d90d72) (w 0x9600084910046 0x132c20e86a3065d 0x42c420881f01be 0x336c25881570922)) (q (w 0x94011800100ca 0x974284817480a7 0x1bbc04786930952 0x2b8a03ac49102da) (w 0x2072006c365001a 0x219a041cd0d0332 0x20c085881f00aa 0xfc04d830b0876)))) (q (q (q (w 0xd7c0ab8459053a 0x8c0328cdb04fa 0x425880210922 0x13440f088be80ab) (w 0x2042041c025013a 0x20c26880531a1a 0x9404e84b102ae 0x4011806519b6)) (q (w 0xf4c308881680a7 0x247c3618d0d0e46 0x1584276842d11e2 0x9c3d6825508e6) (w 0x6540768aad0f3e 0x33f4291880101a2 0x48424680630396 0x2994185830d00a6))) (q (q (w 0x116401f89f10136 0x9f41af8157029e 0x27407a84d1079e 0x8c0328cdb05b2) (w 0x20c00084b1004a 0x2332013c4d1117e 0x27bc6e983ed140a 0xa6c17e868d1056)) (q (w 0x343405588090aee 0x1ae402a88cf087e 0x8c0328cdb05b2 0x42588021004a) (w 0x3201fc027000e 0x1ae418d8713085a 0x2022006c6ef188e 0x2f141a9821103d6))))) (q (q (q (q (w 0x14fc54484030112 0x13b4006882b13de 0x7840ec831b0e26 0xf3c07a803f0dde) (w 0x8c0328cdb0d72 0x1c2588021004a 0xce201fc001004e 0x1d4473843f057e)) (q (w 0x1c01f88b90832 0x416c8025004e 0x8c2558856804b 0x9e16785c30002) (w 0x9c01fca5912a1 0x940008023059e 0x247c1958912804f 0x9c01085bd0b86))) (q (q (w 0x1b7c01280010962 0x8c4b780250046 0x16644de4021804a 0x336c514800506be) (w 0x94011800100ca 0x3043bc40058042 0x1436f40218922 0x8c4b780250046)) (q (w 0x8c012834b004a 0x60d1800100ca 0x1640a89bf103d 0x35ca000c1d30001) (w 0x1ae407a8c150632 0x8e00082df079e 0x134c0f08157007d 0x147c2a584b10002)))) (q (q (q (w 0xed2012c09d00ca 0x9601280010366 0x109c05582950ff9 0xd342488a99139e) (w 0x19425880250212 0x96003800105be 0x9e06081c90afd 0x162405580230b5d)) (q (w 0x155c60e8027028e 0x124403284b109ca 0x132a011c03d0016 0x129201fc6eb0922) (w 0x23d4363821f17ce 0x336414d82d503e2 0x8c108803f0156 0x5dc0e782570282))) (q (q (w 0x324c00082df0d72 0x1464375849119da 0x33242c440239972 0x93a01fc4e5183a) (w 0x14e1598a770196 0x251202ac8510ff5 0x59c11e824d147a 0x169c2d481bf0382)) (q (w 0x7d409782cb0312 0x416f804d151e 0x1f82026c7d90dd6 0x134127806100aa) (w 0x23d421380df00a2 0x1b0c363876100a6 0x259c0088cf114f2 0x8c5de82c7007e)))))) (q (q (q (q (q (w 0x416f82b300ca 0x12446768c931972 0x8e04e80250dd6 0x416f823f0ab1) (w 0x8e0118006804b 0x8c0328041127d 0xb1c01e862a8047 0x416f83cf0d72)) (q (w 0x2ac25882b308ea 0x9447e40418632 0x1ec416f83cf0d72 0x6cc070404d8002) (w 0x11403340538002 0x33b41c183291b7a 0x14242be8ce704ae 0x37c00084910042))) (q (q (w 0x13041f68042808b 0x6d428c812b0252 0xd945ab83a91392 0x14c37580448087) (w 0x10c11240458046 0x12c41598475009a 0xb7c35c829b0d16 0x18dc02240438002)) (q (w 0x116060802300a6 0x11540f0800d1055 0x13647a802501ea 0x94443800d103d) (w 0x291425f400d91ea 0x13b454383ff004b 0x1bac006884115b6 0x8c2ad88f5009a)))) (q (q (q (w 0x416f80f5008a 0xf0c070400d8962 0x221c404822d02ca 0x13600086b9079e) (w 0x1b343ff81571055 0x407a81b3009a 0x12fc62081a4809b 0x2c47d80171afa)) (q (w 0x299416386eb148a 0x10a005c365087e 0x2c18583a90372 0xb7c1b2843f0156) (w 0x114026800d0002 0x2005c4b10046 0x3ac41c4017907a 0x1ffc21f80ab0bea))) (q (q (w 0x4006804d0016 0x2e02280230962 0xfda006c2df07f9 0x416f84bf0436) (w 0x23443758a450962 0x984261831916ce 0x10fa021c0650962 0x2344021813b0082)) (q (w 0x130c18c8b670272 0x194258800b04c2 0xb1a005c0450046 0x6cc07280e10092) (w 0x4011800b13de 0x2e011800b0c6e 0x10606f80670001 0x1cb437b831101d1))))) (q (q (q (q (w 0x49415c82af01a2 0x1b341e7827d06e2 0x123a021c00105be 0x416f8175097e) (w 0x1bac522800b008a 0xbe4473404d8046 0x20b402188b9009a 0x8c470806511d2)) (q (w 0x2c022880b0962 0x23744ea88de80a7 0x35f425f8bbd07be 0x8c3758a450002) (w 0x10c45c804d11ce 0x23a4022880b105a 0xb1c00588e100ca 0x28445d404580a6))) (q (q (w 0x237c024801d1aea 0xdbc07280e1159e 0x400581b31172 0x8c022853f13de) (w 0x2e01180450c6e 0x4248891b15d9 0x11625588108047 0x11bc45f82cf0812)) (q (w 0x42ec84b11226 0xec204891e8093 0x2bb447c846f117e 0x176425880491696) (w 0x112024c00b0002 0x12c42378a9f1576 0x2f40368040808b 0x221c40880710a1a)))) (q (q (q (w 0x291401d80110902 0x1bac41980451226 0x116c25885d908de 0x23e42ba817f1696) (w 0x2c0008aed0b66 0x6c4008403b8092 0x23e422d803b12ce 0x40058b4b15da)) (q (w 0x176446b80490dd6 0x20da005c0010016 0xd3c49a88c30b4a 0x10c40c403b8002) (w 0x267c1b888388083 0x11600082df1aea 0x12631480bf0001 0x1a74351810115e5))) (q (q (w 0x12dc1638177003a 0x26fc0328045006a 0x1d643f2849114f6 0x252c02040358016) (w 0x124453d80351076 0xd600080650782 0xd4c0d5853f040d 0x448f89511aea)) (q (w 0x12a415f833e808b 0x11c2026c6c30eb2 0x6ac34e82210c32 0x2f4c2a78ced1212) (w 0x1f940268511062e 0x124402287590d86 0xd601a80458016 0x241b681630861))))))) (q (q (q (q (q (q (w 0x130c0228261024a 0x254c09d8d751a1a 0x12c41e7803512ba 0x416f80650a3e) (w 0x45c01d403584fa 0xd400584b10946 0x28d421181dc808b 0x153c2a484c50022)) (q (w 0xd4c1b481ab0f52 0x35d44cf8521095a 0xb7c0ad83cf0322 0x174c37780010b2a) (w 0x774382404d8ab6 0x372421186c7094a 0x153c2a483891266 0xd4c1b481ab0a7e))) (q (q (w 0xb7c0ad8d75133e 0x13424880010b2a 0x14c1f3893480a7 0x114329800b009a) (w 0xc9c5374045806a 0x3724363844d1516 0xb7c0d5854f0a92 0xfdc026c0650002)) (q (w 0x35d44cf826106a6 0x1144ae89530012 0x194258803502b6 0xd613e800105be) (w 0x46ba804914c1 0x114020883a808b 0x26fc01d81df1a1a 0x19400584b10782)))) (q (q (q (w 0x3252020c0350002 0x1524008851107ca 0x25840d586c10a9e 0x267c0248353128a) (w 0x15600082df1aea 0x245c4a889bf040d 0xd4005804100aa 0x2a2401380108083)) (q (w 0x12842768423003e 0x8c40018a350bc6 0x14c429480d10982 0x28940f7803b0a32) (w 0x25dc4b581251032 0x252c4a7804306e2 0x12c41e780451076 0x147c2ca803504fa))) (q (q (w 0x1bbc00082df00ca 0x12402940038082 0x20640108206803f 0x2504363825d064e) (w 0x416f8491011a 0xc00f894f122e 0xe01a80410dde 0x240ad84d107b9)) (q (w 0x2c1cf84b105be 0x4032892112ba 0x6ac25e8488803f 0x12c409d86c10932) (w 0xfdc00f8261009a 0x254c6ba899f06a6 0x12c413e80350006 0xe00082df00ca))))) (q (q (q (q (w 0x2c1cf8187040d 0x86001801f917e 0x230a013c0030a95 0x23340058027022e) (w 0x19446880210482 0xc46388c91056 0xd4c27388cc806b 0x14fc53f81ab0eba)) (q (w 0x234401388c313de 0xd400188c700ca 0x1c3a001c0210016 0xb1c3738ced007e) (w 0xc03284911236 0x1e22013c55b0043 0x33b40088cf10d86 0xb1c373802712ce))) (q (q (w 0x9e00184911236 0x19401384a30b0d 0x7405c8066806b 0x16ba01dc0cb033e) (w 0xc9c3f4403f90a2 0xfc26183f70083 0x4467886c70076 0xd44b38ced01be)) (q (w 0x400584b1004e 0x124448d82c70dce 0x118400240278006 0x172c282804300ce) (w 0x103c00880df1082 0x1c3c0108535137e 0x416f806519da 0x124448d82c70dce)))) (q (q (q (w 0x2c1cf83dd0006 0x20fa002c0270962 0x4441c809304a2 0x25ac41b8a4501de) (w 0x4676870f0a32 0x124400186e70016 0x258a010c005004e 0x441fb809304a2)) (q (w 0x43878a4501de 0x2c37380650962 0x841a7849113da 0x9c00184b1000a) (w 0x24f40208932800b 0x33c440a86c30d8e 0x33b406f80110076 0x9c00289671376))) (q (q (w 0x2c248891b058e 0x1600186e70002 0x7a010c3f917a5 0x142a5401f800a) (w 0xd608b800a804f 0x12dc59881310719 0x246c4f688c5058e 0x416f8491011a)) (q (w 0xd4466801f0006 0x1401388c3000a 0x162419480e28007 0x33b42728c1d058e) (w 0xba42488cb90f8e 0x2c032855b0dd6 0xad2002c0070006 0x7e1bf89b7051e)))))) (q (q (q (q (q (w 0x25cc008806f0121 0x7e44bf83f904ce 0x741808aa300ba 0x2b3c07287c700ce) (w 0xba40008005148a 0x7c00186eb0016 0xe005800305d2 0x7410780a31b91)) (q (w 0x16cc01184b70d8e 0x2d2c47c845b0aea 0xe000800315da 0xc41a818d1081) (w 0x2e001840a800b 0xe2a00fc0031741 0x6b407083190182 0xc00086b906be))) (q (q (w 0x9e08580e08047 0x9c0c6803708c5 0x6cc005801f0046 0xc1d0800116f2) (w 0x8e0018b808017 0xc011818d086d 0x22ba011c00b073e 0xe7c01183810892)) (q (w 0x9a005c0030016 0x23c07040238e0e 0x2c00081b30046 0xc26788c08047) (w 0x8e0118027917e 0xf2c03c851913e9 0x20d201ac0030eba 0x35d400483530cfe)))) (q (q (q (w 0x142443383d904e2 0x249440981350afa 0xac046830b064e 0x16543778035125a) (w 0x7c003815b04fa 0xb7c35c86211252 0x2600189110002 0x130c09a82f10399)) (q (w 0xac0468327124a 0x2449880fd0eaa 0x416f86211222 0xc00f8007073e) (w 0xae03c88328013 0x7c00384cf123a 0x19fa01ac009169a 0x15fc008847b076e))) (q (q (w 0x142436381350992 0x20cc40889150182 0x2b405782d0806f 0xf3c35c8337055e) (w 0x413e82df0e96 0xec26780368077 0x416f808d169a 0x14646604037800e)) (q (w 0x2f442c28bc309da 0x1c35c8035006e 0x248201ac009003e 0x24743ae83cb05f6) (w 0x8c2678008806f 0xdc0018b790016 0x8c01a801f000e 0xde0018b790016))))) (q (q (q (q (w 0x204201dc0c10269 0xbcc01d8b31138e 0x24843aa8915122e 0x35c1a98a1d099e) (w 0x194c01a80091312 0x416f8037011a 0x2de4011801f000e 0x15aa01bc00b0006)) (q (w 0xe1c3aa889f08ae 0x20cc49089a50a8a 0xd40048037099e 0x2de4011801f000e) (w 0x26013800b0006 0x13b41f2865100ed 0xa40d783970156 0x1b1c00082df0d72))) (q (q (w 0xc0bd892c8017 0xc5d080068047 0xe3c18486ce804f 0x330c0e1800502ce) (w 0x24001800105be 0x24c41c883788053 0x14402382cb0052 0x7423682110fe2)) (q (w 0x12bc01c86a10d5e 0x3042be88a714f6 0x24bc28386c30012 0x4001827f049a) (w 0xa6013855b0046 0xd662e8dcb19cd 0x2ac163803d0625 0x194454386cf006a)))) (q (q (q (w 0x221c00b80050fe2 0x416f83cf0d9a 0x8c49785071252 0xa440983190ab6) (w 0xde001802704fe 0x24c41dd84410009 0x9340148813006e 0x9c2ad827f0046)) (q (w 0xc49780090002 0xb2c2a1839a800b 0x11c2b281e303ce 0x8440dd847d1046) (w 0x1abc13887df08da 0xfa425488a70d42 0x156c00c86c71662 0x14242be80c10006))) (q (q (w 0xa606780008047 0x6a408285e70231 0x11c3af81e7178e 0x11b4108847b1046) (w 0x1abc35582710fbe 0x8c25488a70afe 0x24943638b3107d2 0x3042be85090052)) (q (w 0x204c00287070002 0x9c2ad801911b2 0x249200cc0030012 0x13c2024023819e) (w 0x9e00180010842 0x2ac014cb311831 0x20d410086510c3e 0x221c37d84ed09ee)))))))) (q (q (q (q (q (q (q (w 0x15e4002832715b6 0x1fc4242800105be 0x1c00c8027002e 0x9e001892d003e) (w 0x1d440b989e905e1 0x5c3f880271262 0x24b400f80070032 0x1400080230006)) (q (w 0x3400c40238006 0x21b2006c001000a 0x13c429987b505da 0x21a43028607021a) (w 0x2541d7844115b6 0x24a416f83cf1262 0x6419387070006 0x9e000824d000a))) (q (q (w 0x11a4163861f0051 0x36d4025813f00d6 0x20d41c985450016 0x241598441026e) (w 0x194c00c81071252 0x249400687f1049a 0x1c1c1cf80010f92 0x1c9c0018007000a)) (q (w 0x1600f8023004e 0xc00281d111b1 0xaf400840058012 0x296c002400d81e6) (w 0x8e0c688ae8033 0x15fc6e44027800a 0x11fc04240298d8e 0x133c3f740378a12)))) (q (q (q (w 0xb2c1a983a90496 0x1a843578211008e 0x3724254801d006e 0x1424453857f07d2) (w 0xb7c00480c10afa 0x9c18d80050002 0x1201bc6c70032 0xde01b8811099e)) (q (w 0x22244f483510021 0xdc2ce403b8ea2 0x9c0008005019e 0x2424b88d6804f) (w 0x104400284cf004e 0x121c0024027800a 0x232c60081dc806f 0x1bec27b8201021a))) (q (q (w 0x1436883b115b6 0xf6193800105be 0x6d43138057122d 0x1bb414c894d0e82) (w 0x1dbc3e882bb0d16 0xd5c1a98361048a 0x3c4198d450882 0x1b940c682ff0ea2)) (q (w 0x9a446b803d1242 0xdc19380190436 0xb7c35c8005004e 0xf648e80090002) (w 0x1bec434835907b5 0xc9c1e783b115b6 0xb7c00286d105b6 0x330201fc001049a))))) (q (q (q (q (w 0x2c6da813f113e 0x24842a289150fde 0xd4c2208833007e 0xacc00b82db049a) (w 0x98c00c821b0012 0xdc1938bc9007a 0x63400082df004e 0xad2005c6b9000a)) (q (w 0x248420383d706fe 0x2c46b82e903e6 0x14004803d0ca6 0x121401d40098032) (w 0x1426780088017 0x17640018462800b 0x2442004c001000a 0x400285d90006))) (q (q (w 0x2adc01588d6802f 0x2bb402789210812 0x1764004891f1696 0x1c00b8001000a) (w 0x1447c8003003e 0x2a3400b40198002 0x6445f826911ae 0x2484004891f0bae)) (q (w 0x1c5768b4b009e 0x142ec8003003e 0x194419640178002 0x142410880290072) (w 0x15d42d980c10afa 0x6445f8aed0dd2 0x142ec80171066 0x9e00f80070002)))) (q (q (q (w 0x31bc00e828f0151 0x242d980df15f2 0x15d45a5804f0d8e 0x6445f8aed0dd2) (w 0x1c00080050bb2 0x14e2001c003003e 0x35746e4861f0cc6 0x314163820f0026)) (q (w 0x5c41980270006 0x2d2c57685750dd2 0x7c00385b30d8e 0x142ec8019117e) (w 0x400288f90002 0xbbc3648cfe8003 0xe00081790bc2 0x35aa002c5191169))) (q (q (w 0xfb45e988330a46 0x245c1af819117c6 0x5344fb8317117e 0x29c59180650a3e) (w 0x161c57684d10002 0x1ec515400980ca 0x2404e401780fa 0x29c06382f50006)) (q (w 0x40a689f70a02 0xbbc2298cec8007 0x424880c702f2 0x24fc0ae89348033) (w 0xbd400188db1186 0x2c8c0328501133a 0x5344fb83170032 0x72001c001014e)))))) (q (q (q (q (q (w 0x1b9c48d83f91542 0x29c0048418803f 0x18a421540098002 0x230c49f893b126a) (w 0x2c8c001800911b6 0x7c00c899d014e 0x80c0a689f7062e 0xe00080650922)) (q (w 0x19400186eb04e9 0x81a001c001018e 0xc0a684631ba6 0xd1c66b40098002) (w 0xd1c1f940198002 0x7ea00cc0010032 0xa4c498874d05e2 0x644098013106a))) (q (q (w 0x120c35080351662 0x136c0cd84af094e 0x9345d0800703ca 0x11441528009125a) (w 0x31c219818d0f82 0x4001814d014e 0x2604582888007 0x38a009c00108a1)) (q (w 0x1a9c1f4801d00be 0x31c17788b10a1e 0x6600081790866 0xc2c67d80bb0039) (w 0x31c5718adb0a32 0x9e00084910d62 0x33ec337870f1689 0x146431385fd0b16)))) (q (q (q (w 0x2b8c4e18a35004e 0x1ac410180c70866 0xd7c00080030922 0x22d435f894e804f) (w 0x146428d830f071a 0x2b8c4e18a3515b6 0x80c1af82b301fe 0x400184910d62)) (q (w 0x1d8400c8ba1004e 0xc38387270ab6 0xa61a98674804f 0x2d1a013c0270139) (w 0x146445a893500b6 0xd7c3838ae315b6 0x7c6e4402b8002 0x124448d801d0146))) (q (q (w 0x7e00082030d8a 0xc4fb84ed0056 0x1aec13b402b8002 0x24b423e89d10aca) (w 0xd7c571851909ce 0x142445240358d6a 0x146401a815f0d76 0x22cc598801115c6)) (q (w 0xd7c01589291246 0xacc07f80030e0e 0x9c06380190e4e 0xa40d5402b8002) (w 0x237c170882d0982 0x176400f88b301de 0xac46b88d911b6 0x9e0008019004e))))) (q (q (q (q (w 0xa12014c55b14b5 0x284c0de827b02c2 0xc3c0a987b90316 0x64c2a981fd0616) (w 0xacc07f89c30bde 0x435a835f0dde 0x136c3508d5c8057 0x229c28481e904de)) (q (w 0x2bb42ba85b30866 0x9dc2b240358002 0x2d2454688330a86 0x1764576863d006a) (w 0x1c1c329847d0056 0x2cc44598011088a 0x400186b5018e 0xc3c03f865e806b))) (q (q (w 0x9341d68d890746 0xac28c85250c5e 0x1d7c5a58ae31386 0xacc07f8707006a) (w 0x22cc00884450e4e 0xa400380c71662 0x37b4000835f0006 0x40538019004e)) (q (w 0x29c5918018804f 0x9c00080298566 0x16c01d8930804f 0x1ff201ac0010986) (w 0x9840078543002e 0xd4083832116ce 0x11f4053834d0566 0x5e00088b30022)))) (q (q (q (w 0x98400f800f1261 0x5c15686f10246 0x31c018834f1662 0xc23780a7069a) (w 0x346c1df40358002 0xd3421a824d006f 0x120a01cc001014e 0x14240c484b51b26)) (q (w 0xf8426181c10bfa 0x1764001860300b2 0x29c1a6824d08de 0x2cc400886470aea) (w 0x24c437088b3018e 0x1bca01ec001003e 0x31ac389871506b6 0x27442b286bb09da))) (q (q (w 0xbc401e87f10602 0xe4091801f1262 0x22cc5988011088a 0xd421a8031069e) (w 0x31c15980ff069a 0x400186b5014e 0x9c00c84cd003f 0x20cc37887ee8063)) (q (w 0x29c46b800f0016 0x31c01b40358002 0x29c46b891d049a 0x32463540378002) (w 0xacc07f835d1ada 0x1abc0d380088073 0x142426d819b0906 0x22cc0638b310022))))))) (q (q (q (q (q (q (w 0x2600086e10aea 0x31ac3f783531b69 0x244088b4907fa 0xdc48b80391066) (w 0x235c01a8b4b123a 0x29c38389211232 0x7c36980030d6a 0x22cc0638b310022)) (q (w 0xc400384cf0002 0xa400c8027003e 0x193c4e040098002 0x663778c151802) (w 0xb9448886eb0545 0x10cc45f80c7014e 0x2bbc56f401f8002 0x1c1c0c7810909b6))) (q (q (w 0x1bac01240278002 0xc248805b004e 0x7e000801f040e 0x7e00f80010939) (w 0x437580c704e9 0x7e004801e804b 0x2ffa014c07f13b1 0x2482004c01f0012)) (q (w 0xc2c27686dd15b6 0x5a4172807302fa 0x41438003030a 0xe00f8009099e) (w 0x2b8a004c00105dd 0xada002c35f000a 0x7e34580570e56 0xaaa018c00109f1)))) (q (q (q (w 0x406640358002 0xe60008342806f 0xa1a01ec0010691 0x43c3403f8002) (w 0x10e000825e8083 0x1d1a022c0010661 0x405340478002 0x12e00087be8093)) (q (w 0xd12026c001132d 0x402d404f8002 0x14e000814c80a3 0x61202ac00108bd) (w 0x44ce40578002 0x16e00088b280b3 0x31a02ec00105c9 0x405a405f8002))) (q (q (w 0x18e000865a80c3 0x281a033c00100e5 0x40b4406b8002 0x1be00080c280db) (w 0x872038c0011411 0x414240738002 0x1de00081c680eb 0x119a019c0010065)) (q (w 0x1edc17040018002 0xc7c31c40798b8a 0x154c57189c3061e 0x1cd460682e280f7) (w 0x2a0200fc191003e 0x146429485670d7e 0x1bbc36c89bd1382 0x12446b407d86be))))) (q (q (q (q (w 0x2ca4016822880ff 0x39a016c05f0922 0x124401e8b29159a 0x22041c00300be) (w 0x20c001803d005a 0x92016c0071742 0x2e8401680858e4e 0x24041402d800e)) (q (w 0xb6024802c8113 0x22e00186cf128d 0xc49280590059 0x154487801a811b) (w 0x174035804b009e 0xb43ab80390e4e 0x214462404b8dd6 0xc0468946809f))) (q (q (w 0x154258808a80ab 0x154002808880ab 0x160018077124a 0x124402f805b10b9) (w 0xb4035c003007a 0xc49280051282 0x160018925009e 0x23e4015852b15c5)) (q (w 0x4c02f807706be 0x160018055000a 0x14462805d01c1 0x9da002c00300be) (w 0x231440b80670642 0x1416682d70992 0xc02a86b500ee 0x13e02c892c800b)))) (q (q (q (w 0x54427040559ba6 0x156c6a28529070a 0x270c2f78ae3005a 0xdc0048034810b) (w 0x2244094035807a 0xc2c348827b006a 0x7ac336887109b2 0x17bc3188429010a)) (q (w 0x16dc19e89c315c6 0xf3c016855b0ae2 0x1bbc1af86b70d9a 0x22600484c8806b) (w 0x22e40c806b1025 0x2404189290aa5 0xd4044808b0642 0xd7c02a8053079e))) (q (q (w 0xa0a01ac02d000a 0xcf42148a13010a 0x113c2f783cf0322 0x106c1af8ae31386) (w 0x1437786b70ba2 0xdc13d80748107 0x6f40458a1302c2 0xe9c18583210316)) (q (w 0x20c00c855300f6 0x17444e185ef0836 0x15402986ef006a 0x141e7802d06be) (w 0x13c02c817a8033 0x9a01ac55b00a6 0x230402888c10922 0x19c21c8ade804f)))))) (q (q (q (q (q (w 0xd4013803f00ba 0x66016803d0032 0x18400888fb0039 0x2401c83c700de) (w 0xf4200ec7570e42 0x14fc14b87570e42 0x33ec1dc8416806b 0x13e004803700e2)) (q (w 0x6c38c847d0c89 0x3162028c0450eae 0x4439a86170dda 0x1441ba82c90a32) (w 0x1b3400e804504b6 0x7601687210072 0x185c28c89cb18b1 0x20400d801106ea))) (q (q (w 0x742e8801f11be 0x1c840c3882d06e2 0x31cc01c804b006a 0xb402486cd00a6) (w 0x299c3518cec8023 0x124402f805b00e6 0xb435b8041007a 0x6e00180110dde)) (q (w 0x1e400ec06b11bd 0x239400d8011005a 0x1400c80310092 0xfb45d8801c8023) (w 0x1744008882d13de 0xc400286cd0036 0x6402488e5005a 0x4401288b88023)))) (q (q (q (w 0x6401887270092 0x661d980128023 0x382008c02d0022 0x2a341d0401b80be) (w 0x4200ec4b11056 0x14ac015401f8046 0x4400285d11382 0x174008805f17fe)) (q (w 0x1600d8013003e 0x238200fc0491015 0x133c03f40258092 0x60a002c0050022) (w 0x47c0198075041a 0x1abc0018037007a 0xb3400d4011808e 0x10e413b4005800a))) (q (q (w 0xc23c402b80ce 0xce029802d00b2 0x14c01980591181 0x157456d4033805a) (w 0x28d201ac02d15c6 0xe649285ff1672 0x13c037838d168d 0x122a004c30b0012)) (q (w 0x21c41c89410042 0x1f44ec814b0bfe 0xeb41d1856b0cb2 0xc7c28c8009049a) (w 0x2b8c2f7862f061e 0x2dec5b889c3006a 0x14329855b04e6 0xb41af8707079e))))) (q (q (q (q (w 0x194c383875f0006 0xe4393839f000a 0x1c1c3af802d06be 0xe7c00286530066) (w 0xb2004c0030e4e 0x18c0048033004e 0x865778bca8013 0x2600480190059)) (q (w 0x6602480690009 0x8e01180098012 0xeb418783a30051 0x18bc28c852518d6) (w 0x9344e18ae310d2 0xb41af80130bae 0x194c1cf875f0012 0x1c9c0118707000a))) (q (q (w 0x1fac1ea800c804f 0xdc00e88bf108a 0x3ec276830b15de 0x9c4628a3b146a) (w 0x1d7c004802d01fe 0x1c1c0028653073e 0x18c00187270046 0x3600180770013)) (q (w 0x6e00480410035 0x9418a8011003d 0x13b45e5830b01fe 0xc002802310be) (w 0x26004801b001a 0x345e5830b00d9 0x260048023000a 0x1446284c90041)))) (q (q (q (w 0xb5c16680230e0e 0xaa002c0030012 0xb3401186b5007a 0x64002803f0012) (w 0x2602488e8800b 0x1c266800508dd 0x360028920800f 0x247400cc37d0075)) (q (w 0x6e006800700b6 0xc008401d840e 0xab400b40118026 0x1ac000805312a6) (w 0x4c468893100b2 0x7400d84cf000a 0x1fc437882608003 0x194084800b001e))) (q (q (w 0x426780050026 0x15a000c01d0036 0x62005c005005e 0x74000800b00b6) (w 0x2600280088003 0x1402484cf0699 0x10a000c01b0002 0x142400884af072a)) (q (w 0x133c21a400b8a8a 0x6002801b0002 0x15f2007c5d70025 0x1db45a488f107be) (w 0x118c02f80530972 0x40078653122a 0x14001800708ca 0x3240058832802f))))))))) (q (q (q (w 0x18c18f8b49117e 0x17c36880530972 0x11bc23189170d6e 0x5c00689151232) (w 0xf3c000800f08ca 0x1400980070766 0x2e10380078006 0x36002800307ed)) (q (w 0x16400180150741 0x23c44a9400380a6 0x24c4545806b07be 0x14006803d009a) (w 0x1aec2848010800b 0x19402f84b90616 0x17fc002839f001e 0x1c0058003001a))) (q (w 0x133c00340018002 0x1fc000c0630002 0x240328031099e 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h60 h64 h75 h76 h80 h100 h106 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2740116 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R Z1813 u100 100),Z2765⟩,⟨⟨(R Z347 u69 69),Z4017,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1245 57),Z2051,(R u57 Z2919 57)⟩,⟨⟨(R Z668 u69 69),Z4093,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1487 85),(R u106 Z2361 106),(R u121 Z3144 121)⟩,⟨Z930,Z1586,(R Z2563 u178 178),Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),Z2802⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1314 u154 154),(R u106 Z2160 106),(R u121 Z2937 121)⟩,⟨⟨Z724,(R Z4113 u100 100),Z724,Z724⟩,Z1516,Z2390,Z3208⟩,⟨Z971,Z1608,(R Z2619 u179 179),Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,(R u101 Z1940 101),Z2840⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4055,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1388 u75 75),(R (R Z2218 u75 75) u108 108),(R u121 Z2977 121)⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1542,Z2416,Z3259⟩,⟨(R Z1014 u148 148),Z1650,Z2654,Z3701⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3998,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1218,(R u101 Z1998 101),Z2888⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),Z4073,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108)⟩,(R u60 Z1412 60),(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨⟨Z883,Z4163,Z883,Z883⟩,Z1561,(R (R Z2459 u64 64) u176 176),(R Z3313 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1724,Z2686,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R Z1841 u164 164),Z2770⟩,⟨⟨(R Z375 u136 136),Z4021,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1268 121),(R Z2059 u100 100),(R u57 Z2924 57)⟩,⟨⟨Z672,Z4099,Z672,Z672⟩,Z1496,(R u106 Z2368 106),Z3166⟩,⟨Z936,Z1591,Z2579,Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),(R u37 Z1910 37),Z2811⟩,⟨⟨(R Z455 u75 75),Z4041,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1336,(R (R u106 Z2166 106) u108 108),(R u121 Z2941 121)⟩,⟨⟨Z731,Z4127,Z731,Z731⟩,Z1520,Z2398,Z3225⟩,⟨Z982,(R (R Z1628 u64 64) u160 160),Z2639,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,(R u37 Z1960 37),Z2850⟩,⟨⟨Z502,Z4059,Z502,Z502⟩,(R Z1392 u75 75),(R Z2222 u75 75),(R u121 Z2981 121)⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,Z1546,Z2421,Z3263⟩,⟨Z1026,(R Z1657 u80 80),(R u60 Z2658 60),Z3756⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4002,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1223,Z2011,Z2901⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,(R u76 Z1426 76),(R u101 Z2322 101),(R u121 Z3040 121)⟩,⟨Z899,Z1566,(R Z2485 u80 80),Z3319⟩,⟨(R u85 Z1064 85),(R u106 Z1758 106),(R (R Z2699 u100 100) u124 124),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3949 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u101 Z1890 101),Z2790⟩,⟨⟨(R Z403 u80 80),Z4026,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1280 121),(R u121 (R u106 Z2093 106) 121),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z687,(R Z4104 u100 100),Z687,Z687⟩,Z1506,(R u106 Z2372 106),(R (R Z3180 u64 64) u190 190)⟩,⟨Z945,Z1597,Z2589,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R Z1931 u166 166),Z2823⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4045,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1340,Z2170,(R u121 Z2945 121)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4132,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1532,Z2402,(R (R Z3232 u64 64) u191 191)⟩,⟨Z988,Z1634,Z2646,Z3613⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,Z1202,(R u37 Z1974 37),Z2858⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,Z1396,(R u60 (R u44 Z2240 44) 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1551,Z2427,Z3298⟩,⟨Z1034,(R u37 (R u1 Z1672 1) 37),(R u60 Z2662 60),Z3810⟩⟩,⟨⟨⟨Z291,Z4007,Z291,Z291⟩,Z1228,Z2025,Z2907⟩,⟨⟨Z647,Z4084,Z647,Z647⟩,(R u76 Z1437 76),Z2339,(R u57 Z3111 57)⟩,⟨Z920,Z1572,(R u57 Z2490 57),Z3325⟩,⟨(R u85 Z1069 85),Z1775,(R u37 (R u21 Z2719 21) 37),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2794⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1310 u154 154),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨(R Z718 u80 80),(R Z4108 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1512,Z2382,Z3204⟩,⟨Z959,Z1601,Z2601,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R u101 Z1936 101),Z2832⟩,⟨⟨(R u106 Z492 106),Z4050,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1364 u155 155),Z2188,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z780,Z4136,Z780,Z780⟩,Z1538,Z2412,(R (R Z3236 u64 64) u191 191)⟩,⟨Z1001,Z1641,Z2650,Z3665⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,Z1213,(R u101 Z1988 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,(R u60 Z1403 60),(R u37 Z2287 37),(R u57 Z3012 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1557,Z2434,Z3305⟩,⟨Z1039,(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3825⟩⟩,⟨⟨⟨Z332,Z4013,Z332,Z332⟩,Z1232,Z2030,Z2911⟩,⟨⟨Z657,Z4088,Z657,Z657⟩,(R Z1470 u157 157),(R Z2351 u42 42),(R u121 Z3132 121)⟩,⟨Z924,Z1582,Z2541,Z3359⟩,⟨(R u21 Z1077 21),Z1808,(R u101 (R u85 Z2745 85) 101),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R Z1814 u100 100),Z2766⟩,⟨⟨(R Z349 u69 69),Z4018,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),Z2052,(R u57 Z2921 57)⟩,⟨⟨(R Z669 u69 69),Z4094,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1488 85),(R u106 Z2362 106),(R u121 Z3150 121)⟩,⟨Z932,Z1587,(R Z2565 u178 178),Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3961,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1142 21),Z1905,Z2803⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,(R u106 Z2161 106),(R u121 Z2938 121)⟩,⟨⟨Z725,Z4124,Z725,Z725⟩,Z1517,Z2392,Z3209⟩,⟨Z972,Z1609,Z2625,Z3521⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3980,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1191,(R u101 Z1941 101),Z2841⟩,⟨⟨(R u76 Z499 76),Z4056,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1389,(R (R Z2219 u75 75) u108 108),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z791,Z4143,Z791,Z791⟩,Z1543,Z2417,Z3260⟩,⟨(R Z1015 u148 148),Z1654,(R u60 Z2655 60),Z3703⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3999,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1219,(R u101 Z1999 101),Z2893⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4074,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,Z1421,(R u101 Z2316 101),(R u121 Z3037 121)⟩,⟨⟨Z894,Z4164,Z894,Z894⟩,Z1562,(R Z2482 u108 108),(R Z3315 u124 124)⟩,⟨(R u85 Z1060 85),Z1728,(R (R Z2694 u100 100) u124 124),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u37 Z1879 37),Z2771⟩,⟨⟨Z386,(R Z4022 u100 100),Z386,Z386⟩,(R u121 Z1271 121),(R Z2060 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z678,Z4100,Z678,Z678⟩,Z1500,Z2369,Z3175⟩,⟨Z941,Z1592,Z2583,Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u37 Z1911 37),Z2812⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,Z1337,(R (R u106 Z2167 106) u108 108),(R u121 Z2942 121)⟩,⟨⟨Z733,Z4128,Z733,Z733⟩,Z1527,Z2399,Z3226⟩,⟨Z983,(R (R Z1629 u64 64) u160 160),Z2641,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,(R u37 Z1961 37),Z2851⟩,⟨⟨(R u106 Z503 106),Z4060,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1393 u75 75),(R u44 Z2228 44),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z799 u12 12),Z4148,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1547,Z2424,Z3292⟩,⟨Z1027,(R Z1658 u80 80),Z2659,Z3769⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,Z1225,Z2017,Z2903⟩,⟨⟨(R Z640 u5 5),(R Z4079 u100 100),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u76 Z1428 76),Z2325,(R u121 Z3041 121)⟩,⟨Z901,Z1569,(R (R Z2486 u80 80) u108 108),Z3321⟩,⟨(R u85 Z1065 85),(R Z1761 u100 100),Z2700,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1891 101),Z2791⟩,⟨⟨(R Z404 u80 80),Z4027,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1282,(R u121 (R u106 Z2096 106) 121),(R u121 Z2930 121)⟩,⟨⟨Z688,(R Z4105 u100 100),Z688,Z688⟩,Z1507,(R u106 Z2373 106),(R (R Z3181 u64 64) u190 190)⟩,⟨Z946,Z1598,Z2591,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3969 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R u101 Z1932 101),Z2824⟩,⟨⟨(R u76 Z486 76),Z4046,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1341,(R u44 Z2175 44),Z2946⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4133,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,Z1533,Z2404,(R (R Z3233 u64 64) u191 191)⟩,⟨Z989,Z1636,Z2647,Z3651⟩⟩,⟨⟨⟨Z151,Z3988,Z151,Z151⟩,Z1203,(R u101 Z1985 101),Z2859⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,(R u60 Z1398 60),Z2276,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1553,Z2428,Z3299⟩,⟨Z1036,(R u37 (R u1 Z1677 1) 37),Z2663,Z3816⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1229,Z2026,Z2908⟩,⟨⟨Z648,Z4085,Z648,Z648⟩,(R Z1442 u124 124),Z2343,(R u57 Z3112 57)⟩,⟨Z921,Z1573,Z2511,Z3326⟩,⟨(R u85 Z1073 85),Z1782,(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3956,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u101 Z1896 101),Z2795⟩,⟨⟨(R u1 Z411 1),Z4033,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1311 u154 154),(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨⟨(R Z719 u80 80),(R Z4109 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1513,Z2385,Z3205⟩,⟨Z967,Z1603,(R Z2615 u179 179),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R u101 Z1937 101),Z2837⟩,⟨⟨(R u106 Z495 106),Z4051,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1365 u155 155),(R Z2196 u171 171),(R u57 Z2951 57)⟩,⟨⟨Z781,Z4137,Z781,Z781⟩,Z1539,Z2413,Z3247⟩,⟨(R Z1010 u148 148),Z1643,Z2651,Z3666⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3993 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1215,(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z534 u12 12),Z4070,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1405,(R u37 Z2290 37),(R u57 Z3013 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1558,Z2435,Z3306⟩,⟨Z1040,(R u101 (R u65 Z1703 65) 101),Z2674,Z3854⟩⟩,⟨⟨⟨Z334,Z4014,Z334,Z334⟩,Z1235,Z2031,(R u57 Z2915 57)⟩,⟨⟨Z660,Z4089,Z660,Z660⟩,(R u85 Z1475 85),(R u106 Z2356 106),(R u121 Z3137 121)⟩,⟨Z925,Z1583,Z2548,Z3372⟩,⟨(R u21 Z1078 21),Z1809,(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3943,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R u44 Z1823 44),Z2767⟩,⟨⟨(R Z352 u69 69),Z4019,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2057,(R u57 Z2922 57)⟩,⟨⟨(R Z670 u69 69),Z4095,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1490 85),(R u106 Z2366 106),Z3155⟩,⟨Z933,Z1588,(R Z2567 u178 178),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3962,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R u37 Z1907 37),Z2804⟩,⟨⟨(R u65 Z441 65),(R Z4038 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1331,(R (R u106 Z2164 106) u108 108),(R u121 Z2939 121)⟩,⟨⟨Z727,Z4125,Z727,Z727⟩,Z1518,Z2394,Z3210⟩,⟨Z980,Z1614,Z2626,Z3522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,Z1958,Z2842⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4057,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R Z1390 u75 75),(R (R Z2220 u75 75) u108 108),(R u121 Z2979 121)⟩,⟨⟨Z792,Z4144,Z792,Z792⟩,Z1544,Z2418,Z3261⟩,⟨Z1020,(R Z1655 u80 80),(R u60 Z2656 60),Z3742⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4000,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1221,(R u101 Z2000 101),Z2896⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),Z4075,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,(R u76 Z1423 76),(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,Z1563,(R (R Z2483 u80 80) u108 108),Z3317⟩,⟨(R u85 Z1061 85),(R u106 Z1755 106),(R (R Z2697 u100 100) u124 124),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),Z2776⟩,⟨⟨(R Z400 u80 80),Z4024,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1274 121),Z2064,(R u57 Z2927 57)⟩,⟨⟨Z684,Z4101,Z684,Z684⟩,Z1501,Z2370,Z3178⟩,⟨Z943,Z1595,Z2586,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R u37 Z1913 37),Z2814⟩,⟨⟨Z465,Z4043,Z465,Z465⟩,Z1338,(R u106 Z2168 106),(R u121 Z2943 121)⟩,⟨⟨(R Z748 u143 143),Z4129,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1529,Z2400,Z3228⟩,⟨Z984,(R (R Z1631 u64 64) u160 160),Z2642,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,(R u37 Z1970 37),Z2855⟩,⟨⟨(R u106 Z504 106),Z4061,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1394,(R u60 (R u44 Z2229 44) 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z800 u12 12),Z4149,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1548,Z2425,Z3293⟩,⟨Z1028,Z1659,Z2660,Z3773⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,Z1226,Z2019,Z2904⟩,⟨⟨(R Z643 u5 5),(R Z4080 u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u76 Z1432 76),Z2329,Z3105⟩,⟨Z903,Z1570,(R (R Z2487 u80 80) u108 108),Z3322⟩,⟨(R u85 Z1066 85),Z1765,(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u101 Z1892 101),Z2792⟩,⟨⟨(R Z405 u80 80),Z4029,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1288,(R u121 (R u106 Z2100 106) 121),(R u121 Z2931 121)⟩,⟨⟨Z703,(R Z4106 u100 100),Z703,Z703⟩,Z1510,(R u106 Z2374 106),(R (R Z3182 u64 64) u190 190)⟩,⟨Z954,Z1599,Z2592,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3971,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u101 Z1933 101),Z2829⟩,⟨⟨(R u76 Z488 76),Z4048,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1362 u155 155),(R u44 Z2177 44),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4134,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1536,Z2409,(R (R Z3234 u64 64) u191 191)⟩,⟨Z990,Z1637,Z2648,Z3661⟩⟩,⟨⟨⟨Z153,Z3990,Z153,Z153⟩,Z1205,(R u101 Z1986 101),Z2862⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,Z1399,(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4154,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1554,Z2430,Z3300⟩,⟨Z1037,(R u37 (R u1 Z1678 1) 37),(R u60 Z2664 60),Z3820⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4009,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1230,Z2028,Z2909⟩,⟨⟨Z650,Z4086,Z650,Z650⟩,Z1447,Z2345,(R u57 Z3117 57)⟩,⟨Z922,Z1579,(R u121 Z2516 121),Z3327⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1784,(R u101 (R u85 Z2736 85) 101),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3957,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1132 21),(R u101 Z1898 101),Z2796⟩,⟨⟨(R u1 Z415 1),Z4034,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1312 u154 154),(R u106 Z2148 106),(R u121 Z2935 121)⟩,⟨⟨(R Z720 u80 80),(R Z4110 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1514,Z2388,Z3206⟩,⟨Z969,Z1605,(R Z2616 u179 179),Z3505⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,Z1182,(R u101 Z1938 101),Z2838⟩,⟨⟨(R u76 Z496 76),Z4052,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1366 u155 155),Z2213,(R u57 Z2953 57)⟩,⟨⟨Z785,Z4139,Z785,Z785⟩,Z1540,Z2414,Z3252⟩,⟨(R Z1011 u148 148),Z1645,(R u60 Z2652 60),Z3668⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3994 u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1216,(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z4071,(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,(R u60 Z1407 60),(R u37 Z2291 37),(R u57 Z3014 57)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4160,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1559,Z2437,Z3310⟩,⟨Z1041,(R u101 (R u65 Z1704 65) 101),Z2677,Z3866⟩⟩,⟨⟨⟨Z335,Z4015,Z335,Z335⟩,(R u57 Z1239 57),Z2045,(R u57 Z2916 57)⟩,⟨⟨(R Z665 u69 69),Z4090,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1478 85),Z2358,(R u121 Z3138 121)⟩,⟨Z927,Z1584,Z2560,Z3412⟩,⟨(R u21 Z1080 21),Z1810,Z2753,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3944,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),(R u44 Z1827 44),Z2768⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,(R u121 Z1265 121),(R Z2058 u100 100),(R u57 Z2923 57)⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,(R u85 Z1493 85),(R u106 Z2367 106),Z3158⟩,⟨Z934,Z1589,Z2577,Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2806⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1335,(R (R u106 Z2165 106) u108 108),(R u121 Z2940 121)⟩,⟨⟨Z728,Z4126,Z728,Z728⟩,Z1519,Z2395,Z3211⟩,⟨Z981,Z1620,Z2630,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R u37 Z1959 37),Z2849⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4058,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R Z1391 u75 75),(R (R Z2221 u75 75) u108 108),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,Z1545,Z2420,Z3262⟩,⟨Z1021,(R Z1656 u80 80),Z2657,Z3752⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4001,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1222,Z2009,Z2900⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4077,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1425,(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨Z898,Z1565,(R (R Z2484 u80 80) u108 108),Z3318⟩,⟨(R u85 Z1062 85),(R u106 Z1756 106),(R (R Z2698 u100 100) u124 124),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u101 Z1889 101),Z2778⟩,⟨⟨(R Z401 u80 80),Z4025,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1277 121),(R Z2086 u42 42),(R u57 Z2928 57)⟩,⟨⟨Z685,Z4102,Z685,Z685⟩,Z1504,Z2371,(R (R Z3179 u64 64) u190 190)⟩,⟨Z944,Z1596,Z2588,Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u37 Z1915 37),Z2815⟩,⟨⟨Z476,Z4044,Z476,Z476⟩,Z1339,(R (R u106 Z2169 106) u108 108),(R u121 Z2944 121)⟩,⟨⟨Z766,Z4131,Z766,Z766⟩,Z1530,Z2401,Z3231⟩,⟨Z985,(R (R Z1632 u64 64) u160 160),Z2644,Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R u37 Z1972 37),Z2856⟩,⟨⟨(R u106 Z505 106),Z4063,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1395,(R u60 (R u44 Z2231 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z830,Z4150,Z830,Z830⟩,Z1550,Z2426,Z3294⟩,⟨Z1033,(R u37 (R u1 Z1666 1) 37),(R u60 Z2661 60),Z3774⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,Z1227,Z2023,Z2906⟩,⟨⟨Z645,Z4083,Z645,Z645⟩,(R u76 Z1434 76),Z2332,(R u57 Z3106 57)⟩,⟨Z906,Z1571,Z2488,Z3323⟩,⟨(R u85 Z1068 85),Z1773,(R u37 (R u21 Z2716 21) 37),(R Z3906 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3953,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u101 Z1894 101),Z2793⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,(R Z1309 u154 154),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨Z705,(R Z4107 u100 100),Z705,Z705⟩,Z1511,Z2379,(R (R Z3184 u64 64) u190 190)⟩,⟨Z956,Z1600,Z2594,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z2830⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4049,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R Z1363 u155 155),Z2183,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4135,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1537,Z2411,(R (R Z3235 u64 64) u191 191)⟩,⟨Z992,Z1639,(R u60 Z2649 60),Z3663⟩⟩,⟨⟨⟨Z157,Z3991,Z157,Z157⟩,Z1206,(R u101 Z1987 101),Z2863⟩,⟨⟨Z531,(R Z4067 u100 100),Z531,Z531⟩,(R u60 Z1401 60),(R u37 Z2281 37),(R u57 Z3011 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4155,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1556,Z2432,Z3304⟩,⟨Z1038,(R u101 (R u65 Z1692 65) 101),(R u60 Z2665 60),Z3823⟩⟩,⟨⟨⟨Z331,Z4010,Z331,Z331⟩,Z1231,Z2029,Z2910⟩,⟨⟨Z656,Z4087,Z656,Z656⟩,(R u21 Z1449 21),Z2349,(R u57 Z3118 57)⟩,⟨Z923,Z1580,Z2537,Z3328⟩,⟨Z1076,Z1788,(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,(R u21 Z1133 21),(R u101 Z1901 101),Z2797⟩,⟨⟨(R u1 Z421 1),Z4035,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1313 u154 154),(R u106 Z2152 106),(R u121 Z2936 121)⟩,⟨⟨(R Z723 u80 80),(R Z4112 u100 100),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1515,Z2389,Z3207⟩,⟨Z970,Z1606,(R Z2618 u179 179),Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,(R u101 Z1939 101),Z2839⟩,⟨⟨(R u76 Z497 76),(R Z4053 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1372,(R Z2217 u108 108),(R u57 Z2955 57)⟩,⟨⟨Z786,Z4140,Z786,Z786⟩,Z1541,Z2415,Z3258⟩,⟨(R Z1013 u148 148),Z1647,Z2653,Z3670⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3997,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1217,(R u101 Z1997 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),Z4072,(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108)⟩,(R u60 Z1409 60),(R u101 Z2304 101),(R u57 Z3015 57)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4161,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1560,Z2439,(R Z3312 u124 124)⟩,⟨(R u21 Z1049 21),Z1712,Z2680,Z3868⟩⟩,⟨⟨⟨Z344,Z4016,Z344,Z344⟩,(R u57 Z1242 57),Z2046,(R u57 Z2918 57)⟩,⟨⟨(R Z666 u69 69),Z4092,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1481 85),Z2359,(R u121 Z3143 121)⟩,⟨Z929,Z1585,(R Z2562 u178 178),Z3418⟩,⟨(R u21 Z1081 21),Z1811,Z2764,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
