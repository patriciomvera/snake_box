import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (lf 56628540153895) (lf 15906513101) (lf 1007735)) (node (node (lf 95117487743109) (lf 1597603) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 1108007568553951382) (lf 1153060609606910140)) (node (node (lf 30238650327047) (lf 109964048269376) (lf 30238650327047) (lf 30238650327047)) (lf 94905178124558541550665754) (lf 140202699579551) (lf 3293453)) (node (node (lf 52228882915351) (lf 17047576702) (lf 52228882915351) (lf 52228882915351)) (lf 1441187619047604256) (lf 893035) (lf 3424585))) (node (node (node (lf 2483200005) (lf 131951059927056) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 62127843434569) (lf 1859795)) (node (node (lf 96216999387271) (lf 16912449571) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833321) (lf 14698569883) (lf 141304358887647)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311917) (lf 13060772241828601151522) (lf 3522845)) (node (lf 18144022470673) (lf 13758963909) (lf 139104396091597) (lf 3277145))) (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 132505178546321) (lf 17114783927)) (node (node (lf 1543675923) (lf 16644374568) (lf 1543675923) (lf 1543675923)) (lf 11363716799950764785700) (lf 16980386013) (lf 141304358904001)) (node (node (lf 50029859676187) (lf 131954818023496) (lf 50029859676187) (lf 50029859676187)) (lf 9298023808193998979228) (lf 131407277777095) (lf 3506473)) (node (lf 123708011454623) (lf 118210990497927) (lf 140203907735783) (lf 3457383))) (node (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 14765670548) (lf 16980598971)) (node (node (lf 1243008891726479364) (lf 139650057355316) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 16711606453) (lf 69825498701855) (lf 3187075)) (node (node (lf 51129505521685) (lf 16644833376) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117051) (lf 16712016103) (lf 3408183)) (node (lf 1368227) (lf 936859236700815496) (lf 132507192107217) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 13758931085) (lf 1007699)) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 6510272585) (lf 2089087)) (node (node (lf 10256777031044682629126) (lf 12885778496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824091) (lf 1843297) (lf 3457297)) (node (node (lf 86441664369572614550765582) (lf 16913465468) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 17248559293) (lf 1941739) (lf 3244363))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (lf 15637815465) (lf 53331750395921) (lf 8523800679)) (node (node (lf 95668115988614) (lf 98967321215016) (lf 95668115988614) (lf 95668115988614)) (lf 8855301943827497320616) (lf 53332555816989) (lf 9445881521099733975230)) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810909) (lf 15637979301) (lf 3293473)) (node (lf 53330676293663) (lf 13490495621) (lf 15906480301) (lf 3318163))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1080987069898653840) (lf 17249018103)) (node (node (lf 82814444134824463330082835) (lf 105565196386356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170901) (lf 16980353229) (lf 141304224751809)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 35738356211759) (lf 9076870068535266394310) (lf 3244331)) (node (lf 123708011454621) (lf 1035937878814244998) (lf 1144046262788374702) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 138549069316126) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 1761367) (lf 2072701)) (node (node (lf 12147925139) (lf 109963377180726) (lf 12147925139) (lf 12147925139)) (lf 2039991) (lf 69825364418591) (lf 3260675)) (node (node (lf 85837127663780156267462668) (lf 15772467302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200551866527) (lf 132506789404873) (lf 3522871)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 141303419347153) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 9663963152) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 8707854109071898083468) (lf 679987)) (node (node (lf 918828892453707908) (lf 15436374118) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446957) (lf 8255135771) (lf 14093884496544902529086)) (node (node (lf 10671546503) (lf 138551351017536) (lf 10671546503) (lf 10671546503)) (lf 35738222026781) (lf 12986944728738600452128) (lf 3211543)) (node (lf 122606218043535) (lf 581699) (lf 1941613) (lf 3359063))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 62128917192721) (lf 7986798647)) (node (node (lf 82209907429036952849055752) (lf 13087604776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187603) (lf 68725987057693) (lf 141304359002361)) (node (node (lf 1319063) (lf 16912449603) (lf 1319063) (lf 1319063)) (lf 139100906021021) (lf 129757540286628) (lf 3309861)) (node (lf 53330676293649) (lf 1613957) (lf 69826572574823) (lf 3490145))) (node (node (node (lf 13355901063) (lf 92369580261406) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 1794259) (lf 2056315)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 141303956250849)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 1908841) (lf 3457327)) (node (lf 123708011454609) (lf 44535120453641) (lf 62129856946225) (lf 3211631))) (node (node (node (lf 13490069641) (lf 12080021539) (lf 13490069641) (lf 13490069641)) (lf 91277957943850287122137102) (lf 52232641372183) (lf 14020088513050675216444)) (node (node (lf 1482901) (lf 12214689846) (lf 1482901) (lf 1482901)) (lf 16711590057) (lf 140202833862875) (lf 3350935)) (node (node (lf 121506572181645) (lf 139653412798566) (lf 121506572181645) (lf 121506572181645)) (lf 7084410014100092207262) (lf 16175145161) (lf 3375425)) (node (lf 11611218085) (lf 1794243) (lf 8892402629997261095088) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 105562780467216) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 7449731087) (lf 2023635)) (node (node (lf 43433863667727) (lf 16107044899) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446929) (lf 14832853147) (lf 141304358985967)) (node (node (lf 14429642887) (lf 14362001475) (lf 14429642887) (lf 14429642887)) (lf 35738221977645) (lf 1153045214564941984) (lf 3244315)) (node (lf 8191210140627843104910) (lf 1630403) (lf 13429788191944845393964) (lf 3539287))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (lf 1433763) (lf 132506252353741) (lf 16712130775)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 123709890977949) (lf 141304358969585)) (node (node (lf 87970997764232) (lf 117661166649416) (lf 87970997764232) (lf 87970997764232)) (lf 139100905906333) (lf 108203214782563847118798886) (lf 3375401)) (node (lf 10805829777) (lf 56629748359175) (lf 69826572574767) (lf 3309923))) (node (node (node (lf 40134925950981) (lf 10603749406) (lf 40134925950981) (lf 40134925950981)) (lf 12684992677) (lf 14698569875) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437512784544503480342) (lf 69825498701911) (lf 9482770506747171700928)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 69823216705567) (lf 62129453998121) (lf 3473717)) (node (lf 319523) (lf 114912455614661) (lf 13577312605488510795824) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 12885426211) (lf 42333143965709) (lf 42333143965709)) (lf 16040468655) (lf 135804653068487) (lf 141304224768221)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 2040001) (lf 140202833862815) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 2031851) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11806208975238779502624) (lf 15638012073) (lf 3506497)) (node (lf 1368103) (lf 7315628109) (lf 974965) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 14027432077) (lf 974931)) (node (node (lf 112709673787525) (lf 13422362659) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 1108003719927611542) (lf 1153060609606779068)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 1008928926708973726) (lf 3211535)) (node (node (lf 52228882882575) (lf 16644964464) (lf 52228882882575) (lf 52228882882575)) (lf 1441187618913386528) (lf 909419) (lf 3539273))) (node (node (node (lf 11074084997) (lf 16644177936) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 62128917192783) (lf 1728691)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 16846119067) (lf 141304358887615)) (node (node (lf 100615985488007) (lf 15436636262) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311901) (lf 1892579) (lf 3359007)) (node (lf 35736342749213) (lf 13758963909) (lf 139104396091565) (lf 3342681))) (node (node (node (lf 9597689991) (lf 10469859356) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 132506252353681) (lf 16577781975)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 11363716799950764785684) (lf 15101304989) (lf 141304358772929)) (node (node (lf 10404369013426366930962) (lf 16644636744) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1564735) (lf 128108608413863) (lf 3522857)) (node (lf 10805813393) (lf 127007083520135) (lf 140203907735727) (lf 3539303))) (node (node (node (lf 11342520455) (lf 126454441230366) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 14094467220) (lf 17114816731)) (node (node (lf 10537312403) (lf 105565330604086) (lf 10537312403) (lf 10537312403)) (lf 1581239) (lf 69825364451415) (lf 3195139)) (node (node (lf 51129505521677) (lf 138553498501216) (lf 51129505521677) (lf 51129505521677)) (lf 140200686117039) (lf 15638257865) (lf 3424567)) (node (lf 1466531) (lf 8560226109437932765320) (lf 132507192107185) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 15906611405) (lf 1007667)) (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446959) (lf 23086153800) (lf 69827243663455)) (node (node (lf 10671546515) (lf 15772155968) (lf 10671546515) (lf 10671546515)) (lf 16845856923) (lf 6510338081) (lf 3490065)) (node (node (lf 122606352326811) (lf 17047683198) (lf 122606352326811) (lf 122606352326811)) (lf 17248559265) (lf 1958123) (lf 3293515))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 62128917192777) (lf 8523800663)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 68725718605853) (lf 9445881521099197104318)) (node (node (lf 7896026205551422750854) (lf 16107724912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570745373) (lf 129757943185604) (lf 3178789)) (node (lf 35736342732817) (lf 1679557) (lf 139104127393965) (lf 3375457))) (node (node (node (lf 11208351879) (lf 139648446742556) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 1728595) (lf 16712130793)) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (lf 12685058213) (lf 14832738461) (lf 141304224686305)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211743) (lf 9076870068535266394278) (lf 3309867)) (node (lf 12953329809) (lf 1035945575395639430) (lf 1144045712696983726) (lf 3309933))) (node (node (node (lf 11342520453) (lf 139648580960286) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 6376054807) (lf 68726792364093)) (node (node (lf 10537312389) (lf 117659958689846) (lf 10537312389) (lf 10537312389)) (lf 1581237) (lf 69825364353055) (lf 3293443)) (node (node (lf 85837127663781805736230924) (lf 131956831289446) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551833775) (lf 132506789404841) (lf 3359035)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 141303419314353) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 6376005711) (lf 111830139851395718072385586)) (node (node (lf 17043571204103) (lf 1925155) (lf 17043571204103) (lf 17043571204103)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 14093884496544902398014)) (node (node (lf 12282224791) (lf 139650862661696) (lf 12282224791) (lf 12282224791)) (lf 68723839311931) (lf 123710025113761) (lf 3277079)) (node (lf 7010483411371519295630) (lf 680003) (lf 68727060930637) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417379) (lf 123709085556937) (lf 7986667575)) (node (node (lf 114908697059465) (lf 109962437656616) (lf 114908697059465) (lf 114908697059465)) (lf 3959873587) (lf 68725718491165) (lf 141304359002353)) (node (node (lf 1237129) (lf 16913031292) (lf 1237129) (lf 1237129)) (lf 139101174472877) (lf 129757942939812) (lf 3162407)) (node (lf 10625756950164884652048) (lf 1630279) (lf 62129856897103) (lf 3514795))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 1728659) (lf 8523849851)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 11437512784544503578662) (lf 1826911) (lf 141303956250817)) (node (node (lf 981886983952629915) (lf 16644751446) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956063) (lf 62129454243913) (lf 3375413)) (node (lf 8265006124671624773776) (lf 7047094345) (lf 62129722695761) (lf 3244399))) (node (node (node (lf 13490266249) (lf 12080930868) (lf 13490266249) (lf 13490266249)) (lf 11879702695) (lf 103367511432038389123694614) (lf 14020088513050138345532)) (node (node (lf 10537312389) (lf 15772074038) (lf 10537312389) (lf 10537312389)) (lf 2039989) (lf 123710025195679) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 16107044971) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9371810785588751548590) (lf 16175145129) (lf 3408193)) (node (lf 11342749829) (lf 128657491853506) (lf 9445818464107209818288) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 9961593105863934074886) (lf 16107462768) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030849705) (lf 14967070931) (lf 141304358985951)) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (lf 35738221977629) (lf 1153045214564843680) (lf 3293467)) (node (lf 8191210140627843072142) (lf 1728707) (lf 16980517101) (lf 3178841))) (node (node (node (lf 2617368583) (lf 109961632350236) (lf 2617368583) (lf 2617368583)) (lf 1532079) (lf 123709085556881) (lf 16712130743)) (node (node (lf 7674638256168252850312) (lf 11275165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 16980353243) (lf 141304358969569)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 108203214755541699262988326) (lf 3408169)) (node (lf 12953329823) (lf 56630687948871) (lf 69826438291535) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 14832787605) (lf 8523833403)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 93696104730988573316399126) (lf 53332690001951) (lf 9482770506746634698944)) (node (node (lf 18143888236565) (lf 15033262176) (lf 18143888236565) (lf 18143888236565)) (lf 34638307647519) (lf 1621357445551800392) (lf 3506485)) (node (lf 417827) (lf 110514274869385) (lf 13577312605488242360368) (lf 3441009))) (node (node (node (lf 24740957888517) (lf 12886237248) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 122609976533143) (lf 141304224653533)) (node (node (lf 30238650327059) (lf 139650191573046) (lf 30238650327059) (lf 30238650327059)) (lf 2039977) (lf 140202699612375) (lf 3383707)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 1441187619047702576) (lf 136905372803273) (lf 3522881)) (node (lf 30239724216359) (lf 7315496973) (lf 1007733) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 14832738501) (lf 974899)) (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 1108007568553853078) (lf 1139548160517701820)) (node (node (lf 47832447049751) (lf 123158187999296) (lf 47832447049751) (lf 47832447049751)) (lf 12685107355) (lf 1144037465621479582) (lf 3244303)) (node (node (lf 86441664369572614550798358) (lf 138554572243056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575585) (lf 876643) (lf 3162443))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 53331750395977) (lf 1126035161941164210)) (node (node (lf 96217938911367) (lf 17046683683) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (node (lf 118208171532423) (lf 1925187) (lf 118208171532423) (lf 118208171532423)) (lf 33538661785629) (lf 15638225093) (lf 3490079)) (node (lf 53328528793629) (lf 1646789) (lf 16980484301) (lf 3539291))) (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1080987069898653896) (lf 16577781943)) (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 11363716796102272647188) (lf 139103322218701) (lf 141304224751857)) (node (node (lf 10404369013426501148690) (lf 138551887888456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356244535) (lf 127008828350631) (lf 3162411)) (node (lf 15100813469) (lf 127008023044231) (lf 140203773452463) (lf 3178857))) (node (node (node (lf 13490004103) (lf 131951999451166) (lf 13490004103) (lf 13490004103)) (lf 3288719399) (lf 120960373522580) (lf 17114816699)) (node (node (lf 1220755) (lf 12214362166) (lf 1220755) (lf 1220755)) (lf 16711688375) (lf 69825364451359) (lf 3227907)) (node (node (lf 51131384569877) (lf 139653010145376) (lf 51131384569877) (lf 51131384569877)) (lf 140200686117023) (lf 15638257833) (lf 3473719)) (node (lf 1859747) (lf 1044945627757707400) (lf 141303419363537) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 14832738445) (lf 811091)) (node (node (lf 774704907479523460) (lf 15033720928) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416605737) (lf 1794139) (lf 69826975227999)) (node (node (lf 12282159251) (lf 131954281152576) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 6510321697) (lf 3490067)) (node (node (lf 105014032031895) (lf 139654889193596) (lf 105014032031895) (lf 105014032031895)) (lf 1597507) (lf 1925347) (lf 3342667))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 53331750363153) (lf 8523800631)) (node (node (lf 82209907429028706310520840) (lf 105564391079976) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3691421747) (lf 68725987057741) (lf 9445881518900173848766)) (node (node (lf 10134659209) (lf 2031683) (lf 10134659209) (lf 10134659209)) (lf 139101174472891) (lf 129757943185572) (lf 3195173)) (node (lf 53328528777233) (lf 13758931077) (lf 9298240007368015970476) (lf 3408225))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 5839151123) (lf 17249018089)) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 16980353181) (lf 141304224686273)) (node (node (lf 120407194820755) (lf 14362173526) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 9076843046387410583718) (lf 3326251)) (node (lf 15100813457) (lf 1646665) (lf 1974385) (lf 3342701))) (node (node (node (lf 13490004101) (lf 11274616867) (lf 13490004101) (lf 13490004101)) (lf 4228243471) (lf 5839052823) (lf 14020088513050675347548)) (node (node (lf 1286293) (lf 123157516910646) (lf 1286293) (lf 1286293)) (lf 16711688373) (lf 105785658228184424664186910) (lf 3318163)) (node (node (lf 88521223397525) (lf 16644882534) (lf 88521223397525) (lf 88521223397525)) (lf 140200551833759) (lf 136904835915977) (lf 3391803)) (node (lf 10773096719422698307588) (lf 1679555) (lf 9445818464107210014928) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 7449747535) (lf 2056439)) (node (node (lf 25840603766799) (lf 1335403) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 14429708439) (lf 13422362691) (lf 14429708439) (lf 14429708439)) (lf 33539064504349) (lf 1153045214564942032) (lf 3293463)) (node (lf 8191075032088930599054) (lf 811075) (lf 68727060930605) (lf 3473751))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 132505178579145) (lf 17114800375)) (node (node (lf 6493974569610265067656) (lf 117659019165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 15101305051) (lf 141304359002337)) (node (node (lf 1319061) (lf 17046683715) (lf 1319061) (lf 1319061)) (lf 139101174472861) (lf 1892455) (lf 3227943)) (node (lf 10805829789) (lf 56630687899719) (lf 62129856897071) (lf 3539297))) (node (node (node (lf 1122313) (lf 100066161770526) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 14698602707) (lf 8389615707)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 11437512784544503578646) (lf 69825498701915) (lf 141303956119745)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576148511) (lf 62129454243881) (lf 3391797)) (node (lf 1335331) (lf 5436416009) (lf 13577312605488510992464) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 12214255651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 122609976631495) (lf 114852565098911132447113276)) (node (node (lf 12147990677) (lf 131953610063926) (lf 12147990677) (lf 12147990677)) (lf 1581225) (lf 140202833862871) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 16108052592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 16712016073) (lf 3440961)) (node (lf 12148121765) (lf 1679437) (lf 9445818464106941382832) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 117657408552976) (lf 872488965) (lf 872488965)) (lf 10920688686960707141640) (lf 1712209) (lf 2056403)) (node (node (lf 9961593105864873598982) (lf 2031651) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 16846151899) (lf 141304358953199)) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311925) (lf 1153045214430625952) (lf 3391773)) (node (lf 8191210140077751713934) (lf 1859779) (lf 16175177933) (lf 3211609))) (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 1925295) (lf 132505178579089) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 15771959336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 14832853149) (lf 141304358969537)) (node (node (lf 17044376608787) (lf 126457259802696) (lf 17044376608787) (lf 17044376608787)) (lf 9298023808194401697964) (lf 108203214782563847118569510) (lf 3424553)) (node (lf 15100813471) (lf 56630687883271) (lf 69826438291503) (lf 3408231))) (node (node (node (lf 9740205138888510980100) (lf 109961766567966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906218149) (lf 14161584277) (lf 17114833147)) (node (node (lf 29139004465171) (lf 16644472884) (lf 29139004465171) (lf 29139004465171)) (lf 9076653868811560468630) (lf 69825498701903) (lf 9482761497348356702400)) (node (node (lf 51129505521691) (lf 15772418144) (lf 51129505521691) (lf 51129505521691)) (lf 69823216672815) (lf 1621357445551554600) (lf 3522869)) (node (lf 811043) (lf 128107132035271) (lf 13577312604388730732592) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 1597475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 1108007568553951430) (lf 141304224522429)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 1116998272919437480) (lf 122610245099679) (lf 3178761)) (node (node (lf 17044242358287) (lf 16913358972) (lf 17044242358287) (lf 17044242358287)) (lf 1441187619047702560) (lf 136904835670185) (lf 3547567)) (node (lf 56628003282983) (lf 14027432133) (lf 958563) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 15906480325) (lf 1007715)) (node (node (lf 112711552868493) (lf 14362001443) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 9076798001593970114710) (lf 1153060608667254972)) (node (node (lf 47832446984199) (lf 126456722931776) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 1144036915530088606) (lf 3293455)) (node (node (lf 86441664369572614550798350) (lf 139654083887216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 17248559295) (lf 1007723) (lf 3195211))) (node (node (node (lf 10000375941) (lf 139647641436176) (lf 10000375941) (lf 10000375941)) (lf 11879653541) (lf 62128917192781) (lf 8389566517)) (node (node (lf 95667176464518) (lf 17046986878) (lf 95667176464518) (lf 95667176464518)) (lf 7084346957107568115856) (lf 1810525) (lf 9445881521099734106302)) (node (node (lf 118209782210711) (lf 1597547) (lf 118209782210711) (lf 118209782210711)) (lf 68723570810925) (lf 15906709701) (lf 3522847)) (node (lf 35736342749201) (lf 13490495621) (lf 16980484269) (lf 3211615))) (node (node (node (lf 11208302727) (lf 16644276252) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 1080978823225868432) (lf 16577650871)) (node (node (lf 5570224147) (lf 100067638165556) (lf 5570224147) (lf 5570224147)) (lf 11363716799950764670996) (lf 123709890863261) (lf 141304224751841)) (node (node (lf 87421711769747) (lf 139651399532616) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956091) (lf 131407143297191) (lf 3195179)) (node (lf 123705863938193) (lf 963880284776317062) (lf 1080995317913796782) (lf 3260777))) (node (node (node (lf 9731907717) (lf 16644292638) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 14765555860) (lf 9372081034554964132026)) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (lf 1499305) (lf 69825364418639) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 15435915366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866551) (lf 136905372803303) (lf 3506487)) (node (lf 1351717) (lf 1044949476249747592) (lf 141303419363505) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 15906480269) (lf 811059)) (node (node (lf 918828891648401540) (lf 15435874339) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672361) (lf 6376104027) (lf 14093884496544902529118)) (node (node (lf 14429642899) (lf 16644571200) (lf 14429642899) (lf 14429642899)) (lf 35738222026805) (lf 6510223393) (lf 3178773)) (node (lf 122606218076311) (lf 565315) (lf 2056427) (lf 3359055))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 62127843385361) (lf 7986798679)) (node (node (lf 82209907429036952849072136) (lf 11274838056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959857203) (lf 53332555702301) (lf 9408965512754617893054)) (node (node (lf 1237141) (lf 2031811) (lf 1237141) (lf 1237141)) (lf 139100906021045) (lf 127558517031076) (lf 3227941)) (node (lf 53330676293661) (lf 13758931077) (lf 1957999) (lf 3473761))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (lf 90673421238059478307602444) (lf 1761491) (lf 140754200477928)) (node (node (lf 12013707411) (lf 109963242962996) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 139103053652125) (lf 141304224555201)) (node (node (lf 837756402579759250) (lf 15772336214) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356146207) (lf 9076870067985174806694) (lf 3457325)) (node (lf 15101075617) (lf 5436416071) (lf 62129856946281) (lf 3162479))) (node (node (node (lf 11342585993) (lf 11275624488) (lf 11342585993) (lf 11342585993)) (lf 7449468943) (lf 52232641470487) (lf 14020088513050675347516)) (node (node (lf 1220741) (lf 126456051843126) (lf 1220741) (lf 1220741)) (lf 1482921) (lf 123710025195735) (lf 3326211)) (node (node (lf 103914386186389) (lf 138553901154406) (lf 103914386186389) (lf 103914386186389)) (lf 140200551768223) (lf 16712081641) (lf 3522875)) (node (lf 10773132750418740527108) (lf 1794253) (lf 9445818464107210014896) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 7449862223) (lf 2023651)) (node (node (lf 43432789811215) (lf 1925283) (lf 43432789811215) (lf 43432789811215)) (lf 62125695639569) (lf 16846135515) (lf 14093884494345342271550)) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (lf 68723570860085) (lf 1013431976714698912) (lf 3162395)) (node (lf 8191210140627843104918) (lf 1614019) (lf 13429734148749316948012) (lf 3490135))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 114912724066449) (lf 16712130791)) (node (node (lf 7674566190327676371080) (lf 123156577386536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 1220745) (lf 17047249022) (lf 1220745) (lf 1220745)) (lf 139100905971885) (lf 108203214782563847118798918) (lf 3309863)) (node (lf 123705863954589) (lf 47833655336967) (lf 69826572574799) (lf 3228003))) (node (node (node (lf 40134925950983) (lf 105563719991326) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 14430134419) (lf 8389615675)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 11437512780695877238806) (lf 53332690001999) (lf 141303419248833)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 57731273269289) (lf 3424565)) (node (lf 303139) (lf 99135754491495030974873608) (lf 13577312605488510992432) (lf 3375473))) (node (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (lf 11879702671) (lf 118211661586583) (lf 14020088509751603462204)) (node (node (lf 12147925125) (lf 16644489270) (lf 12147925125) (lf 12147925125)) (lf 16711688361) (lf 123710025162911) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 2031723) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356260897) (lf 16712016041) (lf 3473729)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 9445818463007429755056) (lf 3441021)))) (node (node (node (node (lf 2483101701) (lf 123154966773776) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 53331750412361) (lf 2056371)) (node (node (lf 87420906365063) (lf 2031779) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 14967070875) (lf 141304358953151)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 35738221912093) (lf 1859683) (lf 3490077)) (node (lf 1318945) (lf 1613893) (lf 16175177901) (lf 3227993))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 132506252353737) (lf 17114783959)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 15101305037) (lf 141304358904033)) (node (node (lf 32437673631771) (lf 13422649416) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401697948) (lf 108203214782563297027211302) (lf 3457321)) (node (lf 123705863954577) (lf 127008023060679) (lf 110620845065368920025317422) (lf 3424615))) (node (node (node (lf 9731907719) (lf 117658348077086) (lf 9731907719) (lf 9731907719)) (lf 12684992653) (lf 14765670596) (lf 16980599003)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 1499317) (lf 53332689936415) (lf 3162371)) (node (node (lf 51129237069845) (lf 131956428636256) (lf 51129237069845) (lf 51129237069845)) (lf 69823216672799) (lf 16175145191) (lf 3359031)) (node (lf 1351843) (lf 1044949476249747652) (lf 141303419363565) (lf 3482023))) (node (node (node (lf 9887797121271134789636) (lf 1335363) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 999917328870719638) (lf 1153060609606910172)) (node (node (lf 47832446984211) (lf 13087801408) (lf 47832446984211) (lf 47832446984211)) (lf 8254873627) (lf 140202699612319) (lf 3178765)) (node (node (lf 34636696870935) (lf 17046683755) (lf 34636696870935) (lf 34636696870935)) (lf 11806208975238779502624) (lf 9150666052579047833768) (lf 3375433)) (node (lf 30239321546759) (lf 14832771277) (lf 958515) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x263e0d1834b06f9 0xd7c4c8c6530d25 0x96c0b949938c5a 0xd8c121499584b2) (w 0x1824349436186c2 0x1b400c43638c06 0x1b0c28e460380ca 0x2666204808e932f)) (q (w 0x1d7a3c8c8010f21 0x13844c9499b9002 0x267e3fa87f2933b 0x7ec16949a18f5a) (w 0x7b4117835d1347 0x1b84373872b0e92 0x18b400286df0dca 0x269e14280a6934b))) (q (q (w 0x19fa4d4c5b10d21 0x26b632f89ab8b36 0x5b60b680cd029d 0x5d40bc830502ad) (w 0x1a4c30582d4935f 0x1bdc40287671363 0x1bd63c987970dea 0x118401780e70031)) (q (w 0x187423049b388be 0xab416a49b58cfe 0x19fa4dcc105136f 0x18fc24049bb8cba) (w 0xf224dfc115137b 0x270623f84810c86 0x1fc44e1c8010ffd 0x18ac27486710d26)))) (q (q (q (w 0x44400c49c58ca6 0x186424249c78216 0x267c3ec447f88fe 0x272e2ea866d1393) (w 0xade15c82b702a9 0x273648782fb1159 0x23844e7c6b11375 0x24124e8c8dd11be)) (q (w 0x24424e9c6c90d8e 0x27564e989630daa 0x118238ec7f50e39 0x1fd43b949d781e2) (w 0x276e17c89cc93b3 0x277635e86b11221 0x27744c686c91225 0x277e3f7878693bb))) (q (q (w 0x27344ed82f51181 0x276e32e8682939b 0x1bee37d87e30c25 0x23023f1c6c30a31) (w 0x193a177c2ef05e6 0x1fac3ab49e18d62 0x113c28089bc8eaf 0x278e468885311c2)) (q (w 0x26244c586b7121d 0x266c3a949dd93ba 0x279e1d283e493cb 0x27a61d2859b0a55) (w 0x1ec24f5c5790a55 0x27643aa47b18f66 0x27be3d8851093db 0xbfc0a249f19012))))) (q (q (q (q (w 0x1eb428841458922 0x12461df848285ff 0x117a4f9c4f70901 0xbec46e49f58742) (w 0x1a02177c2ef1152 0xf0424249f78cba 0x1a4a242c63f0a02 0x20043b849f9869a)) (q (w 0x27f635a89da93f7 0x20ba4ffc99b0ee1 0x20c2500c84705f6 0x1c440844a0381e2) (w 0x281e1d08466940b 0x14aa504c1b50329 0xab415f4a0b8cf6 0xb1c2ff82be941b))) (q (q (w 0x18d431c8956857f 0x283e07888a8858f 0x1eec508c8010fad 0x285607888dc9427) (w 0x1c5250bc59b0d0d 0x1bdc38f46ed8dda 0x1c5607888e08def 0xfac3a587a90f15)) (q (w 0x1bc43a6471f845e 0x113c230474d845e 0x286e315898a9433 0x4e24dfc501137d) (w 0x3b45014a1d836a 0x287e26684609407 0x288625e84cb07e5 0x288e1f283fd07cd)))) (q (q (q (w 0x62512c7f50ea9 0x23da497c89f125e 0x90a513c2e705f6 0x27ec3ff436786ce) (w 0xe0a514c38113f7 0x6d44304a2b93da 0x130428c4a2d838a 0x71409c4a2f837a)) (q (w 0x28ce27b847e9463 0x1a4a51ac8010f75 0x197c2524a378cb2 0x28ee26285149473) (w 0x146a3a5c74b045d 0x258251ec1bd09f2 0x1ffa51fc8b705f6 0x126428c47ff9422))) (q (q (w 0x125420283f29423 0x11640a584a49483 0x18a44fd89a88297 0x464087801888b3) (w 0x213c42d80189487 0x45408c810f10b7 0x246c4e3885e948b 0xaea4e3ca451112)) (q (w 0xbdc17682130476 0x27fc1be4a4583c2 0x1fde3ab87f6948f 0x19c24d9ca211365) (w 0x12c433847f78fee 0x281e2658a069443 0xe841f483ff08cd 0x114422983f30c06)))))) (q (q (q (q (q (w 0x29261d284628c07 0x62301c3990c06 0x180c525c0ef01ca 0x164429646038732) (w 0x7843014a4d83ce 0x253c301c54300a6 0xe641e34a4f877e 0x2862529c05314a3)) (q (w 0xec42314a55894e 0xeb424b84d094af 0x189423184611366 0x43c4d9ca430576) (w 0x113c4e08a43825e 0xbcc16785090732 0x118c52084609383 0x1a6c3334a419496))) (q (q (w 0x199e11e823b093a 0xe644e084751481 0x1fc234dc23d0476 0x11dc4d949c19336) (w 0x14241cc812f021e 0x290424049b3859e 0x18743574a41889e 0x19c2525c501137e)) (q (w 0x1fc41be8a598a1a 0xb4c3af88010ee2 0x296e329834d0c5a 0x18b433889c105a5) (w 0x14aa4e0c653069a 0x11141fe8a5d8802 0xb3c34d821294bf 0x1a6e10b805303c2)))) (q (q (q (w 0x298617482f3118d 0x84c520823b1485 0x113c0f082e911e6 0x298415e82170a12) (w 0x1a6e02983990d36 0x118415d86790c49 0x113c520812f021e 0x84c11d823d0cf3)) (q (w 0x85c0f082e905e6 0x298e1d5845e9487 0x14c1cc8a430d35 0x290e1a682d28d37) (w 0x294a532c77106f9 0x18dc2a28a4f0d36 0xd3452382d28d37 0x19e44d94a678c5a))) (q (q (w 0x84c45e823b1482 0xba417982fb1156 0x294c02981e10732 0x1a6c31b8545149e) (w 0x1a6e4ec87f28cf3 0x19e432749b386fa 0x1cea33cc5430c6e 0x1dd24ecc7550fea)) (q (w 0x1e62520c73d0fd6 0x293e3b484730df2 0x14b429583b103ed 0x11a45284a538b5a) (w 0xbec109823d0c06 0xba433c805303c2 0xc743138a5a8c07 0x29a61d2852e8cf3))))) (q (q (q (q (w 0xca425887f70581 0x132453147f78c4e 0xfac4ef87d094c7 0x79c29649df8b7e) (w 0x1e4e3f5879294d7 0x1a923c0c7eb0f01 0x1fac3b14a6d8cba 0x1a4c1698763900a)) (q (w 0x1d243f486e494df 0x9742d64a71800a 0x90a539c52b0a5e 0x1fac39e4337866e) (w 0xcda3edc7db0e7b 0x1fcc338432f865e 0xec453943378de6 0x29de15682c094eb))) (q (q (w 0x290a53cc627063a 0x16942954a438c5a 0x29f615682d294f7 0xce41214a7f8c5a) (w 0xc1c1b943318662 0x1bba540c19b032a 0x1ecc3cb46ef8de2 0x1e5e1a68a7e8de3)) (q (w 0x29ba53fc6530ce1 0x194c31684e106be 0x2a163f886709507 0xdf2543c9b30ce1) (w 0x2a2e1618a8993da 0x2a362fa82570bd9 0x90a4dcc6331371 0x1a6c33746658cca)))) (q (q (q (w 0x2a3e18e86270706 0x19ba548c5950cdd 0xab45334a938ba2 0x1b9c3728004952b) (w 0x1b9e205852a8dcb 0x1e1437087c90b2d 0x1be43a14a9787d6 0x1da637c87688e87)) (q (w 0x1be43ae4a9985a6 0x29c6538822e8ebb 0xb4a3a4c749045d 0x1e241f54a9b8c1e) (w 0x2a7634d86768f13 0x26123eec7df0fb9 0x261a54fc6b10d72 0x2a7e54f898d0d8a))) (q (q (w 0x291631282e51489 0x1dec2ee86f90fc1 0x2a8606a82ba8df3 0x12551c60b0d25) (w 0x1cfa36fc6e10dbe 0x163c33246e18fbe 0x18cc1a582d88ccb 0x2a9632e86a68e7f)) (q (w 0xb4616c860505a1 0x118216cc2ad05ad 0xfca553c0db094e 0x118c23084050976) (w 0x2aa61cc83c7089e 0x2a1a555c3b10a5d 0x194c533834d0bfe 0x2abe1b686ae955b))))))) (q (q (q (q (q (q (w 0x19ba558ca4714f9 0x51c0bb4a4d949a 0xb0c30586709567 0x1bcc3aa87f3156b) (w 0x1c5e3f687168de7 0xfa255bc3b108cd 0xe9422f4ab9874a 0x22d426c88c49577)) (q (w 0x114c15c8624957b 0x39c0a380d8957f 0x1fec3ad8ab481b3 0x100c22247fb8c4e) (w 0x1ce2222c0bb016a 0xa4c4124ab59002 0x2b0e17d88c29583 0xb02562c34b14f9))) (q (q (w 0x113c2404a899512 0xc2c1848624958f 0x2b2e1568a829593 0x2b362ca83270cdd) (w 0x2a8423a86670c49 0x8ec08a81930336 0xcf6182833c88eb 0x20d2333c2930705)) (q (w 0x8d41a04acf8652 0x2794161433f867e 0xe044ff82d08683 0x18dc2a1864e93cb) (w 0x2b4e31b864e95a3 0x14bc01185a903ed 0x10cc1d183e90a56 0x67c23a886a95ab)))) (q (q (q (w 0x23ec1bd83830696 0x2b5e203852c88eb 0x1d5416081e70a5e 0xf1c23a87730fea) (w 0x189c15e839915aa 0xab4363898d063a 0x231414a82e911f6 0x244c368898705f6)) (q (w 0x9f413d8a530daa 0xba417d82130462 0x1b1c4c0805303c2 0x150c31b82bd0da2) (w 0x2b4430189650a8a 0x2b5617988e088eb 0x1f6c111447588ea 0x100403683e88fb7))) (q (q (w 0xe8c297852b03ee 0xb043008a4c95b3 0x1d7c3aa87f314fa 0x1dc43b988010fea) (w 0x292c430834b06f6 0xab45298ad9078e 0x7e44698627063a 0x2574029839903c2)) (q (w 0x257c14a821712c6 0x84c118827b05e6 0x18dc0f082e911da 0x151c2a2854300a6) (w 0x241435c82170d62 0x11d435d86030d7a 0x113c23143c795a2 0x1aec3018a3e8a87))))) (q (q (q (q (w 0xf1e1e38ad108ea 0x11d627483530d25 0x1c7a2a2c5b10d1d 0x176a2a3c13f0282) (w 0x1fac40247558ffe 0x1584291854c8ebf 0x13bc23e47f38c6e 0x48449747ff88aa)) (q (w 0x293627c86a89497 0x1c7a529c25b02f1 0x14ea568c5bb0b7a 0x138c38f4ad98c1a) (w 0xfdc2ca835706ba 0x175c348868f0826 0x1fac3eb88050bb6 0x14f43dd87bf1002))) (q (q (w 0x16c431486530402 0x2b6e306847287ef 0x11ca4c9c4e91325 0x1d943ca82db0c22) (w 0x2b76303853685b7 0xd7c08284e905b5 0x1314219851c85b7 0xf461e885da95bf)) (q (w 0x1efa570c575128d 0x134c28d475f8ebe 0x1f063ef87c095c7 0x1462572c4f70a35) (w 0x2ad43dd4ae78972 0x24c04a8a708f77 0x6140c4813f027a 0x14a423141a18342)))) (q (q (q (w 0x263427488688a53 0x16442984ab592aa 0x2bae2cd868095d3 0x15324bec68112f9) (w 0x134c0cd4aed8092 0x2bc6078846295df 0x272633689c90bb9 0x2bc2579c61b0d4d)) (q (w 0x100428e4af5889e 0x2be6207809095ef 0x11fa377c6ef0009 0x95c2984afb89ea) (w 0x27161a989c495fb 0x1a9a1b3c36b06cd 0x27ec34b436b8b5e 0xf9a1bfc5b106fe))) (q (q (w 0x1bc42394aff8786 0xa541bf4b019012 0x13a41a9837e9607 0xa541498820960b) (w 0x1dee3be877a960f 0x2c2641282971309 0x2c2e023804b0169 0x11823dfc7eb0f7d)) (q (w 0x134c28c47eb8982 0xccc1968242961b 0x2c460128462961f 0x2c4e40c82971219) (w 0x19fa393c77d0e4d 0x194c3484b158a4e 0x11d63298474962f 0x1ab435485c30cc9)))))) (q (q (q (q (q (w 0x2c661a186a88b87 0x130458dc59b1369 0x11d41a98a28963b 0x21a408288f89453) (w 0x90c1b486a8963f 0x18543564b218cca 0xac4cc46ab8d56 0xaee0f182ba8d5b)) (q (w 0xf2a2e5c58b0b95 0x162c2e343cb8732 0xf261cc83c88b8f 0x852109c1e10425) (w 0x162c2e4421583c2 0x16b62c485ac8b93 0x193a0fbc1df03ed 0xc2455049998c72))) (q (q (w 0x16662c085988613 0x8222cbc5810b2d 0x764106420983b2 0x82e0ec820a841b) (w 0x14822dfc5830b7d 0x75c0f645218b0a 0x7be0eb81ee83db 0x26a2242c1250909)) (q (w 0x18b44fc4aa18c52 0x1cfe082873e93f3 0xb6a23ac62b08e9 0x18b437a42db8c5a) (w 0x29be3168a6e8deb 0x2c0a582c62f1609 0x18a41bf4b038c52 0x28a63158a2886ff)))) (q (q (q (w 0xfca568c58315a1 0x15541fb40138026 0x26960eb89a487ef 0x12375c6eb0009) (w 0x1ba400246e38dc6 0x32638680c8800b 0x8ba374c745045d 0x1d3c127422f8e8e)) (q (w 0x9c63a88270849f 0xc02386c76b0601 0x1dbc18047458eda 0x1d1e3c283ea8603) (w 0xfaa3a7c78707d5 0x1e341f547518f16 0x106e3c7841a87d7 0x1482249c7a50925))) (q (q (w 0x1ee4290476b8f6e 0x1db63f286128a43 0x1c8a309c7e70c25 0x200438647239002) (w 0x106e400841a8e1b 0x1db23a2c7f50e89 0x1f7c384476d8fea 0x93e3ef824e8e13)) (q (w 0x1c2a138c7df04e1 0x1ecc392470b8f66 0x3263d980c88e4b 0xc02390c77d0e41) (w 0x1fb439943018efa 0x1dbe3f687ce8e67 0x1d1a374c7ed0dd1 0x1fbc39647478fda))))) (q (q (q (q (w 0x1b8e3f786e28e5b 0x1d3a117c7ef045d 0x1fa4397474f8fde 0x1cd63f487348e5f) (w 0x1daa3bec7e90f3d 0x1f543e3476b8fd2 0x163ea80048f0b 0x1c1a380c7a90e01)) (q (w 0x1ea438d47078f52 0x1ca63d487288e37 0x1d42375c7a90dd5 0xe6c00c47518f52) (w 0xe5e1cb80188737 0x623c3c87d0031 0xe3400c478b924e 0xe661cc8018871b))) (q (q (w 0x621cec39d0031 0xfc400c43ed87da 0x1e36458801887e3 0x623c7c9170031) (w 0x24cc00c479f91fe 0x1ea649b80188f4b 0x623d9c92b0031 0x239c00c47b79236)) (q (w 0x1f1e49180188f73 0x623e7c91f0031 0x20e400c47d5919a 0x5e00b83f28033) (w 0xfca3efc88107e5 0x225c3ef400d801a 0x78e0f1830887e7 0x1e2a0eac1d50f0d)))) (q (q (q (w 0x21fc1c64309912a 0xe760f2839c871b 0x1daa290c1dd0a41 0x21bc3c6476b83ba) (w 0x1e2e442878e8f0f 0x1e923c6c87b0f3d 0x229c3d4478f9146 0x1e9644d87b28f3f)) (q (w 0x1ee23d4c8890f6d 0x22443e347b390ee 0x1ee644687ce8f6f 0x623e3c8730fa9) (w 0x2ba433b4019905a 0x119c23184a70c42 0x26e44ff83788f9f 0xc7442443798696))) (q (q (w 0xabc53847d58636 0xb0c0f587df8562 0x15c455c47e5857e 0x5c49747e7887e) (w 0x1fa64bc800d0026 0x1fb608b810d125d 0x1fbe1a5810505a9 0x264c405876905a9)) (q (w 0x1fd608282ad06be 0x17b62ce84390bd9 0x26e2400c4f10025 0x3bc3c3482d86be) (w 0xa0c1b8483981ca 0x21ee32e8a6d0d52 0x21f646d85b111a9 0x22061a9834b11f5)))))))) (q (q (q (q (q (q (q (w 0x221618e83231061 0x26e21bcc31b06f1 0xd2c1a0c2ad0682 0x45c08687c6912f) (w 0x45e2668686821b 0x22c60fe820314e1 0x90a466c65d0d51 0x28da14ec2a3053a)) (q (w 0x109c1f542a389aa 0xa541c144238846 0x16042c185d691cf 0x7640eb821e91ff) (w 0x1d443e58598922f 0x246e15a82d48f97 0x1fa248fc63f1199 0x27c1cb492389f6))) (q (q (w 0x14041b2891e924f 0x1024048492b8d6e 0x24de100853a9267 0x264e1af84e10d2d) (w 0x120c26980f91361 0x1a0a51bc62d08fa 0x13244fa4ab98816 0x2ba627e87e893eb)) (q (w 0x3400980170f19 0x2c960ff82d69647 0x260400680130f3d 0xd661ac8692964f) (w 0x612041c0830179 0x270c4d84b298e4e 0x26c63da87ab0ed2 0x16042c3866f12f5)))) (q (q (q (w 0x25ee06d84608b0f 0x1aba595c6570ce1 0x4944974b2d8c7e 0x4a45254b2f823e) (w 0x190c1df847c9497 0x2cce307853a9663 0x14ea595c3131655 0x21a259ac03f0082)) (q (w 0xb4a59bc98d0a02 0x17042fa4b398686 0x2cee04d81888beb 0x1cce3e487330419) (w 0x124259ec031072d 0x77c59e4b3f889e 0x2d0609382dc967b 0x2c8a5a1c4d308fd))) (q (q (w 0xecc5a14b239216 0x2d1632d86909687 0x2d1e231840509a1 0x5c00680130f51) (w 0x290411147a9929e 0x12025a4c3811483 0xdf2525c6471496 0x1dd41be4b4b8ef6)) (q (w 0x1a5c3008694969b 0x1a5e1c089fb0d2b 0x1a52330c6610d09 0x2ba423f4b4f8ebe) (w 0x182c4fc4b51965e 0x2d4e4cd89c305aa 0x1b0636083610b85 0x2cc25aac9c30d25))))) (q (q (q (q (w 0x1ef429d4b31889e 0x2d6621a87e896af 0xd344d9c9b314fd 0x2d760098b3c96b7) (w 0x2a1a5afc7690f85 0x2c9a543c4b10646 0x1a42593c981002e 0x140442e4b618c5a)) (q (w 0x140442c4b63928e 0x13f45914b65926a 0x2da635889f696cf 0x162c2c786a51301) (w 0x2db6318893696d7 0x2dbe3b8899b05a9 0x2d5a5a9c62d16a5 0x2d4a5abc6310402))) (q (q (w 0x26c25b8c34b09c2 0x2a741c149b18c5a 0x2d4a54ec3210b2a 0x9fc1094b53869a) (w 0x11225b9c54d0a92 0xe025bac3e71446 0x2dde1a68b530ee2 0x171a5bcc0e908c5)) (q (w 0x247c5368b7b8506 0x2ae655c8b68923f 0x116632984590701 0x1a3a5bec4570735) (w 0x13244dd4b7f8ca6 0xd4c34b4b818b42 0x1ae43274b8389c2 0x8141694b858c6a)))) (q (q (q (w 0xb5a5c3c6310692 0xff43f44b89840e 0x2e3627d847c9717 0xf1e2a483c70a95) (w 0x19ba5c7c6350d12 0x15041e44b91863a 0x2e4e06881568a83 0x272e2d886531395)) (q (w 0x65c0ca8281014d 0x2e5e3b68802972b 0x2e6631a85c70d4d 0x9c20681710121) (w 0x9e05b80bb04aa 0x5c62cd86cb0cfd 0x1a925cdc4c108cd 0x1241e44b9d8a82))) (q (q (w 0x2e8608a89f2973f 0x2aaa576c04715d9 0x26842884ba38046 0x2e9608d84809343) (w 0xcde32983371005 0x2e9e25883291322 0x120a5d4c0650735 0x18e422b8bab8792)) (q (w 0x2ebe2d88694975b 0x1a4a5d8c6170a5d 0x284c29e4bb38cb6 0x1524301854a976b) (w 0x2ede291852c8c07 0x2ee62b085230a55 0x119a5ddc44f0905 0x3a43c34bbd874a)))))) (q (q (q (q (q (w 0x148c30140e981ee 0x22e407bc6370ac2 0x15163148544977f 0x23325e0c44f08bd) (w 0x13043434bc38c6a 0x2f1e21f851a978b 0x2f260ec81db05a5 0x14625e5c5230c49)) (q (w 0xbc2304bcd8daa 0x73c5e6402f88be 0x2f461d8838c979f 0x2f4e27486f508e5) (w 0x11845eac0cd0719 0x2f5e24c84a1005e 0x24525ecc5750c9d 0x2a4c3484bdb8912))) (q (q (w 0x1dcc40187f106f6 0xab418e876d0df6 0xd3432983950726 0x2f762d780f69527) (w 0x13a45804bdf8d2a 0xe4c1c8810508ea 0x6f428c4b018c66 0x2f525f1c6c717c3)) (q (w 0xe9c2334bd581de 0x1bec5324be581e6 0x1afc49a8653069a 0xe4c28b8515033e) (w 0x299618e82ad072a 0x2f9e31e85c10d49 0x26fa594cb290f31 0x1bec5424be9889e)))) (q (q (q (w 0xe541c982ad063a 0x2fae2278a48950b 0x5424d7c089135d 0x2f4a5f6c1c5037a) (w 0x2f4e08283930722 0xe4c1c88b2908e5 0x5c006838c9653 0x2fc6524891497df)) (q (w 0x7da5f9c6430905 0x51c41b4bf584ba 0x1246321849097ef 0x24de1ca8391126d) (w 0x1aaa5fcc43917dd 0x13343424bfb89f2 0x1974199868097fb 0x1cbc0f643338b4e))) (q (q (w 0x334079838c97ff 0x2fde5fb88589803 0x2e6a601c75d0585 0xc140aa8c010762) (w 0x1304017861d0d06 0x2ca2602c38d0d8e 0x193a603c10509b6 0x122448a85751416)) (q (w 0x1864310844f1232 0x3bc5e8846308ce 0x282e1c68c05123a 0x24a25e8c5a50d09) (w 0x2f5c5054c058ade 0x18e42404a0b925a 0x302e49280169813 0x2f4660584c917a1))))) (q (q (q (q (w 0x2fc2605c57b1709 0x6bc5fb4bf18912 0x18cc6034bf78352 0x1bec3a982c2980f) (w 0x33406b87ea981b 0x24642828480981f 0x24d4316885917a6 0x15bc21e85f697a7)) (q (w 0x206c49485a50d8a 0xbc44578293052a 0xe0418d82871196 0x5c405877b06fa) (w 0x120449284d30d26 0x2fc41a6862d1232 0x2fdc5e98147106e 0x3341a68c0f123a))) (q (q (w 0x2f4e49a80d101ae 0x5c5f8c4c91431 0x304617c88fc981f 0x1854328865d17a6) (w 0x15dc4574bd197a2 0x2f0e3588bc297a7 0x2484609c56d15a5 0x299c2448201122a)) (q (w 0x118448e867d17ee 0xc3406b80cd0fd6 0x232c15682fb115e 0x1494231467d85e6) (w 0x1ac432e86250c9e 0x33433e89350c6a 0x35647e80d501ae 0xbe406a8c0f1231)))) (q (q (q (w 0x282c5e880cd124a 0x3564968bd711ca 0x286233ec40508c5 0x1182505c44f168e) (w 0x2d1c230467d8cfa 0x2f460368bda968f 0x29d41d886e708cd 0x1b9e492864d0d72)) (q (w 0x1aa40c7818b0271 0x194c49a8bd10dce 0x189c17c88fd150a 0x54418382f31196) (w 0x35c1cd863302aa 0x246430c861d0c42 0x12c45ea8a0b168e 0x2474498887f106e))) (q (q (w 0x63c0c686a88317 0xd2c603412b8256 0x6360cf81b510b2 0x194c49a86e70255) (w 0xbcc4658627150a 0x4ec5e8818d0272 0xe3460080d51262 0x188430e8619125a)) (q (w 0x239422789190c66 0x4ac2538ab68257 0xe3460082f911fa 0xe346008a57125a) (w 0x2f5c49680d50316 0x232a095c91d11ca 0x19f400b418d85e6 0x62c600812b01ae))))))) (q (q (q (q (q (q (w 0x24b45eb88e5124a 0x155c49b412b81aa 0x2dbc1be418b8c62 0x1b9e1498380831f) (w 0x23f446582011589 0xbec17c82f3115e 0x291c5624a0b8c62 0x2fe2523c34b063a)) (q (w 0xc1c2e14bd1924a 0x28f40e28153046a 0x54e43f8bd10a36 0x29925eac65313f1) (w 0x2a1449484a717a2 0xbcc46586271526 0x193a5e8c6530c5a 0x293a5fbc6350d76))) (q (q (w 0xd2c08289b90c66 0x13e427a88591232 0x2fe626983930722 0x2e5e3298b9717a9) (w 0x134c5fc89350c5a 0x189c15683950726 0xdec3288b189803 0x1f0c3de877b0eda)) (q (w 0x2454490818b0c62 0xa5432785750ac2 0x18d435d81531252 0xc746008bd1126a) (w 0x22bc46582ad0c4e 0xe541c982fb05e6 0x1db63af853682a7 0xe541c885b11542)))) (q (q (q (w 0x2f5c0a988e49633 0x24b409580d51262 0x16c43b6854481ab 0x4ae32983950722) (w 0x3546084153980a 0x159c32740d5925a 0x13a4594476d8c6e 0x15845694bd186be)) (q (w 0x301e2b0864e97af 0x303e32786391231 0x193a60ac4bf08cd 0x15844904c178c6a) (w 0x11f402884809833 0x5ec0a98b649837 0x4c33e80ed02a2 0x134c24f83c51242))) (q (q (w 0x4642278c1b0906 0x35400789251262 0x4a0a9c5510c72 0x113c60d849f14c6) (w 0x249406a81530c72 0xd2c0d4838082a7 0x18e42278c1a983b 0x30862aa8b18983f)) (q (w 0x19f43e180db1805 0xc7448a80130316 0x232c1e082ad0c4e 0x249408c82f30906) (w 0x22ba601c44f0c72 0x127c6018c2385f6 0x15540954c03983e 0x1b4c35e8929126a))))) (q (q (q (q (w 0x18e417b88af0c9e 0x307c2698c0311fa 0xd345a7853685ef 0x24a447e89350b62) (w 0x300e36286c90d62 0x22ba58cc34d1631 0x300a612c9290aaa 0x3092601c3950722)) (q (w 0x193c3628c0305f6 0x307c26982f71262 0x54c31c80d511ca 0x152410785c885ef) (w 0x1154009420f8a9a 0x13c31c8a230906 0x1b443274a23808e 0x83c612c6391807))) (q (q (w 0xf142a6804f15f6 0x18e45dd420f8c72 0x309e2cd852c95f7 0x148c2a6804f15f5) (w 0x54c17b8921078a 0x11fa0a9c63901aa 0x15342a4804f0d42 0xf1431c864f0a46)) (q (w 0x2bee027848285ef 0x248449a856105ed 0x23940a986310c5a 0x1aec603415381aa) (w 0xd2c47e42f78c6e 0x18cc0cf81c91652 0x16a40fb4b29820a 0x14ac614c52f180f)))) (q (q (q (w 0x189425080130756 0x1a6417d82f303c6 0x1c492852301ee 0xbdc48e863701aa) (w 0x2f6a615cbd70ac2 0x1944f34c2d8ada 0x30b424489150786 0x2a4e3138a9293cf)) (q (w 0x24a447e8c2f831a 0x1b1c36886d51262 0x24d431989e7123a 0x30c60db851893cf) (w 0x239461589e717ad 0x279e0a9891901aa 0x23f432985531631 0x1b5449a89311252))) (q (q (w 0x2c6635d86c70da2 0x186434182cd0fd5 0xb36260864f0c2a 0x2f12165c2cb0a59) (w 0x4c0aa85a5060a 0x21645f180ed093e 0x1f0c3b482d7020a 0x15dc4578201126e)) (q (w 0x18cc58c800f124a 0x130417988cb055a 0x24844948553123a 0x53c24f8be29857) (w 0x1a0c182816f02aa 0x3c615864f0c2a 0x130449086331632 0x149c3274be3923a)))))) (q (q (q (q (q (w 0x26d45cd8c2b8c32 0x2c645f18c338fd6 0x247426086331242 0xc140b7815497c7) (w 0x2f8c4d68b1d142e 0x247458c800f0982 0x4a0b7c9210c66 0x146428e849f0872)) (q (w 0x126425f8012963b 0x4aa5f1c91d124a 0x13e449489350aa6 0x6f428c8b1d09a6) (w 0x2e62095c633124a 0x141c11d830b060e 0x146458e849f02ae 0x18d42e14157801e))) (q (q (w 0xc1c5808447126a 0x53c47e8515046a 0x73c0e683ef093e 0x216443f8bed038a) (w 0x127c59481508617 0x170e42c813b09a6 0x2f8c095830b02ad 0xf3458c816f1262)) (q (w 0x2474319800f124a 0x1aa2095c9191242 0x18d40b7c6a516f6 0xc2c5e889348617) (w 0x10cc21f80130946 0x55c0cf85c30a2a 0x18cc007813b124a 0x4140958915123a)))) (q (q (q (w 0x4a0abc91910b2 0x55c24c8151098e 0x54648e800f124a 0x24d44988b0111f9) (w 0x54435d86c70daa 0x54648e891910b2 0x232c61082f1115d 0x23f43298a93069a)) (q (w 0x1b5449a89311252 0x55e35d86c70da2 0x24a4253843f14c9 0x189c6008a93150a) (w 0x194c31982f31196 0x1da452144a39822 0x308429f860b0f86 0x8041ca83910b62))) (q (q (w 0x130455d453f869a 0x128c498864f0c32 0x2474095891502ae 0x246431989e71242) (w 0x170e47280d502a6 0x4c24f84991799 0x22ba532c1c115be 0x15ec2be89290a7e)) (q (w 0x24c453288fd0b86 0x55c0a889250946 0x248448e812b122a 0x54c48c863313ce) (w 0x2f620a8c8e501aa 0x55c0a889350c6a 0x35448e812b122a 0x23940a989190c66))))) (q (q (q (q (w 0x29ba06ac9e71242 0x22bc1a682ad0402 0xbcc17d88fd1196 0x4ae26c865305f2) (w 0x15d40958c171269 0x27a449441519262 0x23f417d88af0a7e 0x185c31a893505f2)) (q (w 0x15d40abc6330c9e 0x23940a9891902a2 0x2f6c06a89e71242 0x54606a81531232) (w 0x23f2251c4d917a9 0x194c1a689310d92 0x13642d885450d2a 0xab431382c28b87))) (q (q (w 0x1b14095893093d3 0x170c3af89368257 0x18cc09589290aaa 0x79c06d87ce8257) (w 0x1d744cf82c10586 0xe941568627063a 0x24dc46587c30f7a 0x23f4498855505e6)) (q (w 0x1ae435e86b11252 0x122448a812b126a 0x4ae17d88af0c66 0x1f3c2e1c0db0585) (w 0xe941568627063a 0x1af649882f31196 0x248406a812b02a1 0x23940a9891913ce)))) (q (q (q (w 0x4ae0768a1e81ab 0xe2c09c4151889e 0xe2e19482c282a7 0x279e250849908c1) (w 0x1a1a532c3c307c9 0x27fc3f74af795ee 0x71442c8837131e 0x127c5084b19837a)) (q (w 0x35606a892c9423 0x2aea58eca691229 0x113c4eb4b29889e 0x2e660788bbc96f7) (w 0x2fba5e6c45308c1 0x16b25e8c9250026 0x114c5244be384c6 0x2fbe2778bd097db))) (q (q (w 0x305e27886630949 0x4e402180b31729 0x194c5424043832a 0x414527882c8167) (w 0x117c30e867e905b 0x28e2527c3fd0802 0x28e65278bd108a2 0x24c4494862d185d)) (q (w 0x1b1c36888fd126a 0x12fc28a8bcf0d76 0x2a4e3168a92950b 0x24d4498892911fa) (w 0x1aec36386d10daa 0x141c09a8bf0972b 0x23f46008bf91262 0x2e5428e81cf037a))))))))) (q (q (q (q (q (q (q (q (w 0x2a1425f82f31196 0x2a16472892d07de 0x2a425f8c29516ed 0x36c52a4a918642) (w 0x2fe6318893694ab 0x3006156834d05a9 0x3042569cad31259 0xbec610c8af0a7e)) (q (w 0x248449688e50c62 0x18d449a4ad395a6 0x24b4569c64f15a6 0x2b1451e8858985f) (w 0xbe446588e511fa 0x80449b87c30ed2 0x30bc2a882f30c62 0x24d45e988e5125a))) (q (q (w 0x24b249bc92d185e 0x24b46108c2f0aee 0x24de4728631126e 0x308614c842f0bb5) (w 0x24b461789371831 0x24d44168858926f 0xe4c1c884f109e6 0x2fbc48c8bd109a6)) (q (w 0x20da416c631031a 0x2ab442c8323036e 0x246416689311602 0x15bc5c28c25126a) (w 0xbb445788fd0402 0x2ca0dbc19f05e2 0x2e1449889350c4e 0xbe447e84a70982)))) (q (q (q (w 0x23944658631125a 0x146c25381b70ade 0x1db4490882d0a2a 0x24b454289371252) (w 0x9842d641b791ca 0x23945ca818c859b 0x12920dbc92d036e 0x115460d42f1896a)) (q (w 0xc7458c8518905b 0x23f446582ad172a 0x12d42288bcf13ae 0x239441689190c66) (w 0x3941c64937925a 0x11440178461150b 0x24de5e88937096a 0x35430a861905e1))) (q (q (w 0x2f42178cbd1126e 0x6dc06a8a39096e 0x24b417889310d8e 0x24de31b8bca85e3) (w 0xb5410082ab1242 0x11cc3cc876905a2 0x24d442c810506be 0x126c278849d09e6)) (q (w 0x2fbc48c8bd10c66 0xe4c1c882f109a6 0x24b4611892d11ca 0x62c5dc892085e3) (w 0x16c1eb877f146a 0x22bc2ac838f0722 0x107449688e505f6 0x10cc48a840107fa))))) (q (q (q (q (w 0x10ec40d84391252 0x30620dbc1b705e2 0x239417d88af0316 0x2fe4490418b8f82) (w 0x24542be856d115e 0x154447287c10316 0x282c29f8b648317 0xbe42278c0911fa)) (q (w 0xb5c07c84891232 0x62c3b286310402 0x6dc48e8575122a 0x239417988cb055a) (w 0x24720c5cbd31832 0x176a178c1b717b6 0x62c569438f852a 0x143c3ee85d88317))) (q (q (w 0x1a5434b8591100e 0x3dc1d285af1772 0x14fc4908489122a 0x18cc17d88af052a) (w 0xbe447e834d09b2 0x126e47281b7123a 0xb0424481e71639 0xa541bd8773144a)) (q (w 0x22bc1568627063a 0x24c417982fb1196 0x6dc48e82f911fa 0x62c24d89350d62) (w 0x2474616852311ca 0xc74160457d836e 0x79c53c88ca8eff 0x148c4988a6905e6)))) (q (q (q (w 0x24d435882f911fa 0x1d74472818b0936 0x6dc48e8bdb0f32 0x29cc20584669037) (w 0x65c1d281351772 0x11cc24480f9122a 0x3dc42c86a11036 0x15f41a1834b0a46)) (q (w 0xe4c4928391185a 0x239431985cd01aa 0x6dc48e82f911fa 0x62c24d89350d62) (w 0x87c0f386bc81ab 0x1ef43a1875d133e 0x8042aa853b0f86 0xe4417d88af052a))) (q (q (w 0x23f44728633072a 0x126c49a86b105f2 0x35449083918316 0x3560db891d17b6) (w 0x1dcc0f38a250581 0xa54285838314d2 0x22bc1568627063a 0x148c17982fb1196)) (q (w 0x23942ba83911242 0x6dc48e82f911fa 0x126c49a86b11262 0x65a06ac0d50316) (w 0x3545ed43918686 0x2dca06ac1b7123a 0xefc31c87f31446 0x15f6291849b8ada)))))) (q (q (q (q (q (w 0x2a1229fc62d0a7d 0x28dc1e28aa901de 0xdf43b8899b1386 0x54441b831b035e) (w 0x18e40db891d124a 0xd3406a8919089e 0x1b2447e86b1126a 0x2f7a35ec8e50316)) (q (w 0x134c16a87691016 0x1af42488b3101f2 0x113c15681b7123a 0xd3431680d51232) (w 0x1b2447e86b1126a 0x308a248c8e50316 0x24d424889210a7e 0x62c36486b111fa))) (q (q (w 0x266c505449191ca 0x6a41a5837d0ee2 0x246448e8be910b2 0x24c418e88e501aa) (w 0x6dc24883750db6 0x14fe608818b0b9a 0xe34077867d14e9 0x302460d8bcb01a6)) (q (w 0x148c07b86a10d32 0x248417c86db0c9a 0x249422784910a7e 0x62c2e681b7123a) (w 0x63406a89190c72 0x24d431680b281ab 0x2ce36986b911fa 0x129c3ae85c31431)))) (q (q (q (w 0xc7431380b30c26 0x23f4498862d0ca6 0x2e1436986c5126a 0xbcc46582ad1332) (w 0x15ec47283950726 0x2e5a0c5c0d51252 0x24741ca839309b2 0x23941568633036e)) (q (w 0x302c49a438d8c4e 0x246406a8929071a 0x24820c6c18d0316 0x239432781570c6e) (w 0x1b140c589190af6 0x63449880d51252 0x35460241579822 0x6360768a188317))) (q (q (w 0x2cc25384b1106e 0x239417988cb0c4e 0x1b1449881b7123a 0x2462059c0d51252) (w 0x6dc48e80b30912 0xbc2059c157122a 0x62c0598c0f02ae 0x3560d7837c8167)) (q (w 0x11f20abc0ef14ad 0x2cc496418b8792 0x6de07c82d68167 0x1202178c1371491) (w 0x46c563438d88aa 0x2fd429543938c8e 0x14fe31084918a5e 0x285a2e1c0e517d9))))) (q (q (q (q (w 0x191c16e46138d96 0x166c359867e8d7b 0x130422f481b8cba 0x130435a89ba906f) (w 0x2cc174892c90b3 0x83639a820c91cb 0x2aba39ac25b03ed 0xf145be48fd8c82)) (q (w 0x2486321847f0902 0xb5c1a280c114e1 0xfaa492c2d3170e 0x2cfa494c3f9091e) (w 0xd7438f4a0b8c86 0xc40fb4a2386ae 0x14b42958259146f 0x285c33f861b1473))) (q (q (w 0x822538c6c50b36 0x82629b853b04d6 0x29e60d881a9101d 0x2a162ff85f905a9) (w 0xcc612183310cc1 0x4a183c30702a9 0xc0c12146618866 0x1a0c33f82611553)) (q (w 0x33c16482ba955f 0x8437789288593 0xb0433882c30cde 0x1f7e3ef82c29253) (w 0x2b4e31f84551719 0x2882580c1111439 0x7b2510c6530652 0x1bac3978107164a)))) (q (q (q (w 0x19da58cc74b0e92 0xa142e34b1d849a 0xc9c58e82c09663 0x245a58ec99f144a) (w 0xed414a853b0f76 0x15842b7888f1132 0x1eee0ee81d90aa2 0x1dfe0eb81db0efd)) (q (w 0x2b1a59fc2e910e9 0x13644438b658c72 0x21d41a68a6f09a6 0x21e40ed81d905d2) (w 0x67c09c4b7d8ca6 0x1dc410e838100aa 0xd343b2899b0dc2 0x21b443a82951486))) (q (q (w 0x76c0ec82fb05d2 0x1bc4364b8d83ae 0x204614c82951022 0x226443c80db1719) (w 0xbe45be88a10d8a 0xc74515877e96fb 0x8744ec877e9457 0xbec438886d0c4e)) (q (w 0x2e560eb81d905e6 0xbe443c80551022 0x1ac445086b91132 0x28aa408cb7d114a) (w 0x67c17988710c4e 0x28ae17c88790272 0x28ac14a82fb10d9 0x1ac444c88a11022))))))) (q (q (q (q (q (q (w 0x21e45be88a50d72 0x2292408c0db05f2 0x1b4435d8899171a 0xbe443c88111116) (w 0x1dc41bd481181b6 0x16c42b6888e9457 0xecc1d3889907ca 0x228423988830d8a)) (q (w 0x26441b186950912 0x2df6319834d09b2 0x21c23bfc6270efd 0x22843bf8b8d85e6) (w 0x2df445286b1172f 0x1d8451282f910f2 0x1da440587670de2 0x76c0ec863305ae))) (q (q (w 0x222c3638b968de3 0xb5c3b08a250de2 0x21d444381d50c66 0x44c08a810b0222) (w 0xbe443c81db03b2 0x2fc20eac13301f2 0x222c44c84e10352 0x1ac436386c5114a)) (q (w 0x1d84512877f1142 0x21b443a834b05a2 0x21340ec82fb05d2 0xbe443c80f903aa) (w 0x16fa0eac811171a 0xed429d46f18fa2 0x7740ec862f1023 0x2df60d1837c909b)))) (q (q (q (w 0x2ea5c6c4f5158d 0x245a5cbc443039a 0x26644434bcb852a 0x223c4268882979f) (w 0x2292426c5670af6 0x16bc2d88343154a 0x22725e4c5391792 0x2f2c4364bd185e6)) (q (w 0x2d3e5a7853897a7 0x2eda5edc7630d21 0x28d429c4bdf8b22 0x194c26c868e97df) (w 0x2fd617c889c97e3 0x21c4512877f10f2 0x1dfc4384bf997a2 0x30265128c0597a2))) (q (q (w 0x2132607c2f910f1 0x20aa426cb850aa2 0x1aec076888b035e 0x67c02a864f0272) (w 0x2f2c1c18b950aa2 0x21b44268899052a 0x21c418e82fb0c6a 0x1e5c452889d17a2)) (q (w 0x1dcc5e8887110f2 0xb5c07c87bd0e76 0x7645fc876110ea 0x2272426cbf503b6) (w 0x2e3a426c84d05d2 0x1eec4414b958b82 0x266c3cb8c0e8f77 0xc3406d82bf0ea6))))) (q (q (q (q (w 0x1a0c2308875114a 0x185430c863b0c6a 0x76436384c10c9e 0x22845e8887103ae) (w 0x13344154bcb909a 0xb04186831b0d06 0x1d845378a250bf6 0x229426c8a43069a)) (q (w 0x185431d863510ea 0x21c40eb81db03b2 0x222c42688a117a2 0x193c17c88791796) (w 0x28942fd82c48c77 0x290c1a6876114de 0x21c40eb81db03b2 0x13640ea8b3f17a2))) (q (q (w 0x228431d86b1114a 0x21e45e5888b109a 0x21362bb863b85f2 0x303c31d85750f75) (w 0x18ee44e884d10da 0x18ec44e8633167d 0x1eee2b38b848c77 0x193a426c5671729)) (q (w 0x1ff43384b3f8ade 0x129c0c64b958ca6 0x1ff44158a7f1797 0x1dfc329875d0fee) (w 0x222c4528627063a 0x1b1436886b91142 0x18ec44381d703b6 0x26623bfcbd110e2)))) (q (q (q (w 0x221c3bf888b8ade 0x18ec5e7477f8c76 0x15bc3bf88790da6 0x7545e488748da7) (w 0xafc174888f0bf2 0x28d43ac85610582 0x245c39c86e11336 0xbe443c82950636)) (q (w 0x4ac415857710da 0x7740eb81db03b2 0x226431c8bd110e2 0x18ec443844f0da6) (w 0x15dc5e941d98aa2 0x1b4c44c8c090e76 0x303c0ec88a10aa2 0xc6c095882a83b3))) (q (q (w 0x75c60282bf1142 0x221c2278bd110e2 0x15f444741d78c76 0x245c2ac85551106) (w 0xa540eb87590dc2 0xba443c81d510da 0x7644cc82f905f6 0x226431d88871126)) (q (w 0x172c2f741d58da6 0x7662628af683af 0x76e0e684430a35 0x2d1a0eec0ed1491) (w 0x1d7c2a2463b81de 0x7560ea889c8da7 0x1daa290c3950a41 0x103c5f14395872a)))))) (q (q (q (q (q (w 0xcce35b83328ed7 0x293a301c6370c05 0x18e44f9477f87fe 0x21b625d89ac9057) (w 0x1fba438c62d1325 0x68c1bc47ef8c66 0x21d60078bac86f3 0x288243cc65d1571)) (q (w 0x16043e548838c4e 0x221e0d78a868f97 0x2e0a447c63f123d 0xa4454e48938352) (w 0x21e635888789133 0x29c244ec62b17e1 0x189c5d348a18ade 0x245e3148b4e914b))) (q (q (w 0x14e248fc01716b9 0x18bc4b649939536 0x14de1da8536935b 0x27ce08c810f0f3d) (w 0x288607f82b505ad 0x293e27084db12ad 0x293c42f84d910d5 0x1a7434c8624949f)) (q (w 0x17162e286ae8d3b 0x29c647b863312a5 0x29b233cc2ad0cf1 0x9ac2ed4a878d62) (w 0xd945264a9b84ca 0x2a761908670949b 0x18b41568b6f06f5 0x97c5544ab9869a)))) (q (q (q (w 0x28240ba81770502 0xfc0844281832e 0x11fa504c2d505a6 0x1a52022c0450092) (w 0xefc3ff47558eaa 0x41416847ff8c86 0x138c3474aa986be 0x139c38f46598cb2)) (q (w 0x3257bc1d509c6 0x1b143274b4f8876 0x7540d04b5d8c72 0x151e0ea85468343) (w 0x2b421fbc1d507ed 0x7543f24ad183aa 0x22c60ea88b08fcb 0x1236fc1d50dbd))) (q (q (w 0x754371400583aa 0x1bbe0ea86ee8dc7 0x1baa372c1d50dc9 0x7543a546eb83aa) (w 0x1d360ea874c8e97 0x1ba23a4c1d50e91 0x75411746e983aa 0x1c7e0ea871e845f)) (q (w 0x288a492c1d51249 0x7543ef4a2383aa 0x24a60ea89288fbf 0x140a0eac1d51631) (w 0x39c3c34503892a 0x2a8e3028aa29633 0x25b25b7c4af0a21 0x260a1bfc37f0aca))))) (q (q (q (q (w 0x2a2a1bfc37f0ae6 0x1a4c2fd8aa30352 0x254a5c1c35309c2 0x144424484a71432) (w 0x1cc4118943085a 0x129c1984ba780de 0x79409c851103a6 0x166c411852d0852)) (q (w 0x260c1f582a50536 0xdfc2d885bb0456 0x1cdc12282470416 0x1b9437586ef0e92) (w 0x30408081f904d6 0x289c5a9879701f2 0xdd44bc8989174e 0x1a542c1850902f6))) (q (q (w 0x1a4c32d82a31322 0x79c10b80db09c2 0x1ec43b8899b0042 0xd4c5c1837d0ef2) (w 0x82a0e9c8e50352 0x1bba105c6eb0e6e 0x3740c281870072 0x61a14dc0df02be)) (q (w 0xb02198c1850072 0x1a4c2fd81d30eae 0x2d341a984e11546 0x14120e9c3530352) (w 0x1d5e230837f892a 0x2d36323844f158e 0x2e9e28486890236 0x15c44b685b11305)))) (q (q (q (w 0x29243108a690ac6 0x26925d6c4891286 0x23dc5a980c10202 0x7a45d68953174e) (w 0x2a8c0bd88e51182 0x1a4c32d86950b06 0x266c06d835309c2 0xb0401081e70ee2)) (q (w 0x74c1be8773144a 0x1a4c2fd8aa30352 0x74e5c1835309c2 0x2d725d3c6eb0e95) (w 0x10b45b74bad8aea 0x1e8c04d81430916 0x1bbc38287190f12 0x1e143d047198dca))) (q (q (w 0x1e223d1c48b0aba 0x10ac213848b0efa 0x2dbe17d8bbe884f 0xbec5dfc2e91155) (w 0x30406181849793 0x50c38b870e8187 0x7a45e4414381c2 0x1a4c32d85830dd2)) (q (w 0x1a540d4818904de 0x2dba38bc4e106a6 0xec2a3853b03d2 0x1c641e98425079e) (w 0x9bc2c185af0916 0x10a404d403b8832 0xf437287050f12 0x1c5c3cd803b08e6)))))))) (q (q (q (q (q (q (q (w 0x10640a1815f0a22 0x2dc40c2818904de 0x84303858306c6 0x6a40618a350f22) (w 0x196c34a82a30e46 0xee1a984e10d26 0x16fc0f4855d0411 0xf63e985830e92)) (q (w 0x26e0f6855b0445 0x99c13587c50e56 0x17401e822d0b7a 0x105421187890852) (w 0xf63e286fd0b06 0x1e2402ec419030d 0xf428884af02be 0x1b9437586ef0e6e))) (q (q (w 0x1fbc244846d0206 0xa8c34a85831546 0x384349865b0c0e 0x13840d480c30e1e) (w 0xfaa01ec02106a6 0x12bc0af829b00ba 0x2d245b7405d8b06 0x2cd401f85bf04ce)) (q (w 0x1e243a786e50fa2 0x109c1e9842507aa 0x122c02e8511082a 0x1c3c3cd80e1007a) (w 0x8430385830b5e 0x30c34a82a30d26 0xf61a984e10352 0x8b42de82670135)))) (q (q (q (w 0x7a43d18b3480bb 0x1e1402e87490b7e 0x1e743d0877d0e5a 0x109c3a384250916) (w 0x50c0af8511082a 0xfc01b8039030e 0xf43b786df0206 0x8430385830076)) (q (w 0x266c0d480c3146a 0x196c34a82a30e46 0x23941a984e10d26 0x1dd43bc873d0f62) (w 0xd4c0d4837d0ee2 0x6a454481d31706 0x138434985fb1546 0xee429d403b86a6))) (q (q (w 0x46c06d8b4c807b 0x254c47b85091516 0x26e17488ee80bb 0x18a4316805d01ee) (w 0x16bc01d85f90c56 0x5ec34486951546 0xee0d484e106a6 0xec02ecb4b1015)) (q (w 0x17c201dc1a906a6 0x1cc2061c25d04a2 0x2a1a081c1ed0dd6 0x10ac3aa41438c6a) (w 0x61621585da82f7 0x74e31a863712e1 0x5c00680130f71 0x183c29c41ed92ba))))) (q (q (q (q (w 0x99e5ed8a7c8413 0xa6e10285bd06ba 0x5e2151c1cf0a39 0x552130c26304c2) (w 0x40a06bc0d70942 0x40e16082c30042 0x19c14e80810169 0x8c411d833a8103)) (q (w 0xb544ff898e87a7 0x3bc23343eb8696 0x1245284415874e 0x109e1008a7c884b) (w 0x62a214c6531351 0x122e31c8c1f089e 0x1472250c5950e3d 0x276416041d183a2))) (q (q (w 0x15844b4455b844a 0x14b451b852a8abb 0x16342c482370b7f 0x4140d48b76846f) (w 0x38c1cc458d89b2 0x17c60e1813901d6 0x1bbe4e18aa305a5 0xba37ec44f106d)) (q (w 0xb42382c4c1089e 0x18d44f0447188e2 0xc3c18c874c8e2f 0x1cb64f6837a8e33) (w 0xf9a11bc2f3046d 0x1b8c50243e780e2 0x1cbe39787488dc7 0x25f239bcb3305a5)))) (q (q (q (w 0x16242c7830d063a 0x11c63b484708b13 0xf823a3c05315f5 0x14c1e4474f874a) (w 0x1dbe2da871e8eab 0x1df64cd82951455 0x40a11bc2fb046d 0x109c16182d50182)) (q (w 0x1e5c5488207055a 0x1da43298627063a 0x200c4cf880b0eba 0x25d23c2c34d0852) (w 0x14da3c8c2370ade 0x3b4268479b9426 0xdea3cec45f08c6 0x109c2ae47a1861a))) (q (q (w 0x18cc2aec7711336 0xa542c4894f06f6 0xdc445e88d90a02 0xba417d82f311e6) (w 0xd0c3c882f91216 0x163c4c08b6b0d4e 0x1934120823d0b16 0x1e1211ec2370c96)) (q (w 0x27ec1bd42418c52 0x163e31484290b17 0x8da325c04d0791 0x15741bd46a78ade) (w 0x16243538975052a 0x22f446c862d069a 0xbec179890b11e6 0x193411e82f905d2)))))) (q (q (q (q (q (w 0xb40fb4237846e 0x15761c48178847b 0x1a3a2c4c2af0581 0x1f2226ec4dd0b76) (w 0x47406c45bb8dd2 0x2d1206cc4530572 0x7fc372411d868e 0xa541bd42b98e92)) (q (w 0x1e160288a508d4f 0xdea3c8c6530a89 0x1d2a3d1c3210522 0x2a823e2c351068e) (w 0x1f4e2d887d195ba 0x14e245ec0f3156d 0x16c42a288d98c0e 0x242e08386e491e7))) (q (q (w 0xb024a7cbff0e91 0x1d741bd8a7d0432 0x1c4a4aec77b0ed2 0x1b9a4b4ca09000a) (w 0x1340ca49758362 0x8de11b897892fb 0x104e20b84130bb5 0x17724bcc2950445)) (q (w 0x8343a449818532 0x7a418c82be841b 0xd6632d83589353 0x1a524f0c2490449) (w 0xd5c5d949ed8b72 0xab40f489a4940b 0x1bee29086fa934b 0x1622504c3f90b31)))) (q (q (q (w 0x9b404e4317862e 0x1626305866c84db 0x1cd2509c1bd1051 0x28ae29887358052) (w 0xafa51bc8b10a71 0x322543c1e9064a 0x80429e4a9181fe 0x4f407e80c895f7)) (q (w 0x1a2c2d886fa8193 0x4f630d852a81fb 0x246a345c55f0a55 0x169c0fb46fb81fe) (w 0x2cce14a85dc9237 0x5960b2816106f9 0xd82345c5230d15 0x8dc1214361846e))) (q (q (w 0x4e11b80128487 0x29ca53ac23714e9 0x8dc1b34a73846e 0x2c3e11b8b0e86cf) (w 0x2c82197c237065d 0x8dc0064b21846e 0xa7611b829c801b 0x200200bc237002d)) (q (w 0x8dc3604801846e 0x2abe11b8aae8d83 0x15f224dc2370935 0x8dc330457d846e) (w 0x2d2e11b8b4e8cc3 0x247a140c2370501 0x8dc040491f846e 0x8de12681ee8103))))) (q (q (q (q (w 0x9360f38287043d 0x1d2a5a6c00d0f8d 0x5c3d94b4f8692 0x5c3c74b6b801a) (w 0x5c00987b696df 0x4c5a64b71801a 0x1e1a5bbc017169b 0x90a5c1c00d002e)) (q (w 0x169c4fb424386de 0x2f2618e86769767 0x2dba5e7c60b0581 0xdea5b7c00d0026) (w 0x40e1608103048e 0x19c2123c323105d 0x2cc40cd4bcf979e 0x18f41b785c497a3))) (q (q (w 0x28b4509883e8b8b 0x6d40dc880c9427 0x20a40e1880e901b 0x3ac3dc480d901a) (w 0x15e41f2480f81c6 0x2f8e1a18a7c97a7 0xf8a0a3c1470501 0x13fc0f643e38802)) (q (w 0x2f4e0398bd297e3 0x2e0a5fac5b50bad 0x4c5b54b838026 0x51e085814696d7) (w 0x51a5fcc5b90d21 0x13cc5bb4147802a 0x15cc2cd813c97ff 0x17242a5413d9356)))) (q (q (q (w 0x10a43af853c980b 0x2cc40cc475f8b62 0x276e35889da8333 0x30260858111125d) (w 0x9ee13e827b0335 0x1472607c43b0fd1 0x16c456e4c118886 0x9d613a819a95bb)) (q (w 0x16b260cc10b0f65 0x30b62968c23880e 0x1dec3f04c2f8a5e 0x30de2d7854a986b) (w 0x30e62da82050a71 0x5a250c5930941 0xe0261dc4b9098e 0x1444be4c3d986a))) (q (q (w 0x30fe135869092fb 0x31062ce83a30a65 0x2d32621c4f10fd1 0x2dda5a6c4b91876) (w 0xf9261dc4b7098a 0x2cc43574c458796 0x1d7408146af8336 0x44460c4b318ef6)) (q (w 0x444085879e9833 0x16ee2dd8596988f 0x14720ccc63d0331 0x6645264c498872) (w 0xffc3f486631422 0x1aac0e085190a36 0x1fba0ccc36509f2 0x18cc47741c1855a))))))) (q (q (q (q (q (q (w 0x13e46184a4d8c5e 0x312e0a481749863 0xdea626c5a50fd1 0x13143f44c4f8df2) (w 0xd245d34c51896e 0x29442a74c53868a 0x2d3e1a28b4e98ab 0x3da62bc353175d)) (q (w 0x7ac4d24c598b92 0xcce1998360934b 0x29445b94c5b8d52 0x317e54387e498bb) (w 0xdbc1978bb31641 0x18bc29b432f919a 0x14de12c81f686df 0x2336295891b0a5d))) (q (q (w 0x23ca027c04f0a99 0xada48dca351386 0x2c860cd819309e6 0x5c00680130f15) (w 0x29ee1d18a7a9767 0x5e40a4808b0fd1 0x27ec551408b82ee 0x185c51c8aea82ef)) (q (w 0x15bc362859b0c2a 0x28e600381f693f7 0x2a8e2df82510a59 0x1a4c347834715a1) (w 0x90e1b482428d1f 0x2eda568c9c313f1 0x171c5524aeb8abe 0x2dc13b82a8976f)))) (q (q (q (w 0x133c33f4277817a 0x8d41b944cf8b4a 0x109c3b18bae86e7 0x318e4d282c098c3) (w 0xcea632c1c50a39 0x162c5504c678606 0x23fc3cd89668b17 0x14c22c2c5830b0a)) (q (w 0x13145ff479b84b2 0x6f4363851d0a36 0x1dbe2d9876e91ff 0xdb40898bd111f9) (w 0x259e0f482c091fb 0xb0a0bbc1771515 0x1cb6156834d0e5a 0x31525e8c05f125d))) (q (q (w 0x24ca052c0a5050a 0x44c60c49338056 0x31062b88c409833 0x288232cc62b0cb1) (w 0x18cc37d4a218c66 0x30063168c008df7 0x10a262ac6d1178d 0x18c421344298c52)) (q (w 0x2bee3188afa884f 0x2a42566c6271599 0x18a426e42b5856a 0x32622680c889bb) (w 0x2f22548c6271721 0x18c461c4b918c4e 0x2c763138b1c9793 0xa6a040c00b0101))))) (q (q (q (q (w 0x1604250429b8c5a 0x66636181988943 0x1dba48dc6291235 0x9f405245838b06) (w 0xa060da8280814b 0x3f23b7c62911e5 0x18b463040fd8d1a 0x1a3e314868e8d1b)) (q (w 0x752479c6311249 0x189c49441d58c66 0xad622682b4924b 0x51a040c1cb0101) (w 0xcbc43d414781c6 0x11360d18b04865f 0x21ee0cf84d318a9 0x2a62494c19f1619))) (q (q (w 0x2ebc48b880b0c1e 0x155c4b549178b62 0x1ac45ec4a998ab2 0x315a586c635160b) (w 0x26e43b18c3989d2 0xb5c2368afa98ab 0x318610087610f7a 0xb7262ac34d18a9)) (q (w 0x1fa230fc6150c3e 0x155410f4c6989e6 0x31b60a4819698d7 0x193a0bbc17706f9) (w 0x266c3774c6f93f6 0x1ac431a832e8ddf 0x31c60338138865f 0x31ce1da85b115f5)))) (q (q (q (w 0xf4c5db830306e1 0x9d613a8a808607 0x1e543b487c10e6d 0x1f743b247378f32) (w 0x1e6646c8aa08f2b 0x14623b6c6c50ed9 0xe62540c4b709e6 0x3e46004c758786)) (q (w 0x31e6363864e98ef 0x233433d802d1779 0xe94534864f0a56 0x12ec2648b8298f7) (w 0x39c2298a1e98fb 0x3206016846698ff 0x29a2641c3b11556 0x64a642c5230ac6))) (q (q (w 0xeac2984c87856e 0x13243f44c898b4a 0x9b40574c8b8976 0x148c0f98aaa84db) (w 0xc54192874a991b 0xc960738ab2862b 0x2f5a559c77f16ed 0x188c16e4c8f8d8e)) (q (w 0x324e58388509923 0xe5a64ac2930449 0xeac1f98013002e 0x7a40ea4c978762) (w 0x326616780b3055a 0x2dda0a5c14b002d 0x188453d4c9b8992 0x326e25d8c9a993b)))))) (q (q (q (q (q (w 0x38264fc3050675 0x38647286df0e1e 0x1c3e14a82991025 0x1144409cc971735) (w 0x3bc3dc4b9b8fd6 0x16c1114ca181ca 0x329604f80b69947 0x2c92050c0a10169)) (q (w 0x11bc07e4107820e 0x196c5a282d50d26 0x270c4d286eb06ae 0x20da07ec2ad020e) (w 0x11be1f9839b072e 0x196e009800d002e 0x130428e886d0872 0x37c37549a58d96))) (q (q (w 0x244a18ac31501ba 0x15bc5c24b2585f2 0xbe417988c8994f 0x12ec228845e9953) (w 0x32b622886249957 0x94e2d182530be5 0x193a2d1c52708cd 0x197c64b4caf8af6)) (q (w 0x224209ec9ab027a 0x1192658c1e5109a 0x2f9a11ec531047a 0x130409e446589e2) (w 0x265e0e789969967 0x305c4eb812b193d 0x27f626089fd08a2 0x2861f8805f0141)))) (q (q (q (w 0xb2a64fc60f06dd 0x26ac50b88a10c36 0x20da165c56f0b36 0xa4c1bc48a18c3a) (w 0x32d630a8c78942f 0xde2619c4c11865 0x2c546554cb7852a 0x149c4504b158cbe)) (q (w 0x149e2608bc50d06 0x32d2450c3f30735 0x149e26086830a4e 0x2a644a085551279) (w 0x22cc2a988b89533 0x241a5e2ca99117e 0x32d648689010aa6 0x2ea264ac05b1929))) (q (q (w 0x1054230813908a6 0x44408583969973 0x133420a8cb908ce 0x80448d4cb981da) (w 0xc7c14683829237 0x32f629f845e9977 0x119a65fc56307d1 0x10dc5934cc181da)) (q (w 0x32e60da8cb8886f 0xfa2661c5b10cb1 0x33161d280730af2 0x1e7a07fc0ff1215) (w 0x15e4534490b813e 0xe9463a83e4998f 0x77c64680730b86 0x32744fa4c75990a))))) (q (q (q (q (w 0x32ac1f283cb0026 0xe6a4fac3a500e6 0x1e6c11e4c8d801a 0x1e6e077853e847b) (w 0x2df2091c12305b9 0x3fc5c44b7d8636 0xd145a787490dd6 0x327621a800c81ff)) (q (w 0x21642d389fd1025 0x3bc009846e9027 0x169440989fd01ca 0x32ca237c8590b4e) (w 0x2f343dc45a78d96 0x84409148139942 0x1b14366890e8247 0x27f624489428d9b))) (q (q (w 0x6bc5444ca192c2 0xd344554cb38636 0x113c52b4cc9918a 0x3336227847c9997) (w 0x2b1a667c56f16b9 0x15842a44ac7824e 0x334e64b86fc99a3 0x113c66acc9708bd)) (q (w 0x10d42e580c299af 0x1f5401d40c38462 0x33664888a9f10d2 0x2a7c4aa8cb710d1) (w 0x23e446189111092 0xd2c14a88aa996f 0x336e0d4837d0706 0x17fc15984a10cdd)))) (q (q (q (w 0x148c2a581f905a6 0x13ac27288d50b5e 0x18b4550869117f2 0x238446d865317aa) (w 0xace1a586bb0da2 0x128421184df0a21 0x195416981fb0e9a 0x2cac44c860b0c02)) (q (w 0xd2c0d188870cee 0x1dcc4cf87711336 0xc8c4c787790f62 0x1a8407b44df8962) (w 0x23441008b6511aa 0x2a143f782d301f2 0x236c26f85ff0bf2 0x234c4ce88e10d72))) (q (q (w 0x266c4e1899f0566 0xd2c4c787710ee6 0x278a159c32311ae 0xe9434888cf0912) (w 0x235407b8bb90b5e 0x19cc07c82010b22 0x270c4cf8a8505a6 0xdf43b887731336)) (q (w 0x13962fd85f90bfe 0xe94542c489119d 0x337610088d51772 0x79c4678559043d) (w 0x148c5dc852d074a 0x88c00f821e99bf 0x1bac66f88d50aaa 0x16545a78cdd1442)))))))))) (q (q (q (q (w 0x1cf408386730b22 0x1dcc3ba899b133e 0x234414a83830ee2 0x238435c8be911b6) (w 0x17e42fd84e5069a 0x235c32688e50bfe 0xbec45482f91192 0x1396179885314c2)) (q (w 0x11fc46783bf11a9 0x23442ac8555022a 0x144426984d70826 0x23943a684a10846) (w 0xd244d143bf91ae 0x182c3008655077e 0x1ec433886771656 0x1de44cd899f0fba))) (q (q (w 0xe0c3b887730eee 0x1ae446d82951132 0x12c42728b5b11c2 0xacc4298323035e) (w 0x232417d88a914c2 0x2394324864d05f2 0x3e413d43bf85e6 0x7e402982d10426)) (q (w 0x16bc29185490a96 0x270c5ea869109a6 0xdec46a87711336 0xd3431682950b1e) (w 0x6f447088db0ca6 0xefc46986bb0da2 0x298419182b310a6 0x20c446488df1152)))) (q (w 0xbec17c864911ca 0x9ee17982e90c9a 0x106a159c1fb0571 0x13b411185cf0ba6) (w 0x1e9c01b80390082 0x1d2411784a10dca 0x83 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,14631403653),(9,14631403655),(11,14631403667),(12,702641815212294172),(19,66800826099900788803485832),(23,14765670533),(29,4685909879624235917343),(30,886400735277397600362601693191),(32,765221071460677197224532725414307623514131813990423510058165017730785255199227908),(33,67103094448298091678449812),(34,122060220211335),(39,74357498236005667501695111),(46,1724914395572043808),(64,7121280977100065587333),(65,62871706577752443080212613),(69,614084757342382403376502775956),(77,136904633532470),(80,4442283510990026350577335271522436),(82,609136323133382041685091147919),(89,1491011),(97,628946386297930151885490462885),(100,129660504112334830194294803),(106,11806353092076257116189),(107,116010960257179),(108,100615985537171),(112,126112335646474244),(116,815243901531111464),(123,136905171460193),(126,2531914614652310703109717544622806953771328973428498776068),(127,231980319633815932900298316118758548457986450704711684),(129,3568538478916091037698768639644746277009375238),(131,93696104843578564000686087),(134,824257697989820468),(139,1153060608666992797),(142,14093884494345342033979),(145,74357461157846294518292615),(149,16980263069),(158,1153060609002799273),(161,1148557009912447198),(162,1270082716897075218),(163,8191345248616664244371),(165,9224371956932022608019),(168,16980304029),(169,1157531217173840008),(171,1720453),(178,11806335077677747380245),(182,837758051981418645),(183,77380661420849021933371614),(184,1139548160853287132),(187,2576153250165031468994611160285204),(189,2576145827361938038853907807453232),(194,111225344864159682557190192),(197,74357424408490929508909190),(198,14765711517),(199,292173496603584993957834391574),(204,9408956502255955615903),(208,389300641935207681905832873525591345864708),(219,11437661434118532382758),(224,11437373174605322559519),(232,9445746396615688069265),(233,136905774579814),(234,3456759799952514301659015063176339587286056964),(235,633902075796053850299794063534),(236,9445872500153832145056),(237,1153054010859307153),(238,14094508189),(241,100067639189659),(246,123159933714528),(247,1315079681447600132),(251,810742502202318980),(260,108203214782563847118413862),(261,252559716987521837668862312452),(262,262474118076966323544475885574),(263,75264192600716641195188359),(265,819750800968704134),(266,1035923583082487942),(279,1769972931565568044),(283,1315111018065862660),(286,584376010969020972419532619944),(288,314474553079777614694311190581),(289,1148522919883980959),(291,6198808639032118452264),(294,10921269719486788083750),(295,128452353101016640017170444),(297,77380587593335930254500013),(304,8744747577974843482260),(307,314473646569911867457222909990),(310,370272078277624695139476920105880151719942),(312,128452426897000134244352014),(314,5152281742740121750094793346826382),(315,4868293345967529398097962876371080),(317,1157563659410702388),(320,549711874340248885204465402004),(333,4686022490505305563183),(334,869296994543485073),(337,1153045214430625985),(345,2150098843603716459575852614696964),(346,15827698258648691277843),(347,981885336094474395),(349,837769598330101906),(351,1387141674136010772),(355,136905774579798),(356,102266796662933),(357,9445872513350387859624),(358,1135039063399170237),(360,1396149973036613654),(364,11437512780696078565398),(365,128150822743997068924469279),(375,426024),(376,14094508169),(379,140204444541153),(383,15348127970173423058976),(384,130870721258093759498174490),(385,2854842515468004553090506548517137812328530076),(387,981889732597473426),(388,80273342496875),(389,77380661420850671200813278),(394,262463237855265752723526688774),(395,11363757363134139375652),(402,8117414157133750182035),(407,5172640921854877850698436452982946),(408,86441664369572614550798343),(409,1148557006153965730),(411,14130777986341454708796),(414,9298023808193998979227),(415,1135012671898681500),(416,287228385538451353318900097044),(428,14093884494344268242975),(432,1148524020670759074),(433,1720444882952806462),(435,1148522920622260386),(437,9445881521099733713007),(439,108202919607636519910301769),(441,9371810785588483047597),(444,26296534901074886576562205),(447,1144037465621504158),(453,93091900318791571029073940),(454,1108007568822427798),(455,111225344864159681416273961),(456,8191075032088930598975),(457,14899929271),(458,26643054691),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(479,9482747918919911505949),(483,75264709141079201391853694),(484,126457260597382),(485,126458200121478),(488,911158025127196106314228301833),(489,864795044384989340),(497,71637415024765417651994760),(499,1044949476249747601),(501,292173496529775496914805170198),(502,923326993851793540),(504,986377388634980484),(505,14631403683),(507,172884213875445638383925584918761343156265),(522,14765596805),(530,117661167575177),(531,11437445230550093045801),(532,14093884498193834369086),(539,9371927889075674161278),(546,594278926082371302174263197832),(550,2576145825245690521095919175458845),(556,314474553079777614144353992736),(562,77380661420846272550281435),(567,140204712927424),(568,130869725246509817381969958),(570,14093884498192089227295),(575,122060220711062),(578,1148536115969646727),(581,1121522765952377032),(584,8560307171481238175876),(585,130568489947322884614144026),(589,75264155684704446714396840),(592,309519165997544756919495245870),(593,115457101809195093984813111),(615,1153060609606656157),(622,14093884496543895789647),(623,170160459558582870831698056079278428381213),(641,1008928926910300318),(656,27112816739),(659,1153060609539711164),(660,128107198849172),(667,851279296895164548),(671,8560239617486827618436),(672,1076488417469587590),(673,14430011540),(674,14093884496544566927454),(675,2150128559605231334346751075393563),(685,2353017023687608002572683399430152),(686,77681601346915056227614860),(702,9187518998432269648040),(705,279808000370424893023302664236),(706,569488085552399661013181997104),(707,1711506404651393084),(708,14020088509751603462195),(709,314473646385412903172473061424),(710,38386973832963681350451231),(711,314474553079777614144354091056),(715,1639371844329504812),(716,1639378441399271468),(721,130307766059156),(723,139104395993257),(726,1135039063399170220),(733,33853944816841031409844268),(735,8707908162161353261224),(737,1646739),(738,9408965504507206557855),(739,131957436235950),(740,139654084812974),(741,139654017630382),(758,9445818464106941522125),(760,60150036978055297937506438),(762,77380661380308928101482672),(769,9187550532977523703905),(777,1139543211977179324),(783,1130507972356915350),(797,9298167939327006572677),(805,126457260597391),(812,1720444884026613847),(813,139103322194124),(816,1013429776953188487),(818,1148555905367113890),(819,11806208974137992675345),(828,38388006895667805359087654),(830,14094540948),(837,132506990731460),(838,314470925933343354736255344681),(839,63473212966837899587181743815665393708),(842,1720444884026638398),(843,38387453479834795660148768),(845,3121473),(846,9482775003198496850098),(851,11806425149670295044137),(853,1153061708313116862),(854,108313439240333),(855,42374213577184149730500987348122329238),(862,7932955736241568268438),(864,77078097884006443927306402),(870,141304224686144),(873,13245334269153927553118),(879,1751936540138848260),(880,3481897),(881,25994340227052891329839108),(882,1787965337157812228),(883,11806208975237504303121),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(887,124826276879681621751947302),(888,14462751817976295047214),(889,126035128903311657187844116),(890,12655038443398636167190),(891,3514653),(892,11843318661460032880688),(893,1396163717401862163),(894,139103322169540),(896,3318029),(898,139103322169477),(899,3318031),(900,3481873),(901,3514641),(902,124826092160020613624643610),(903,756683909819277361),(906,139647976980532),(907,140204713124072),(908,15089914069593136472110),(909,3318043),(910,3416349),(911,262470492037476332793191841836),(912,3547421),(913,3383583),(914,3514655),(915,3547423),(916,3318049),(918,314471831225602389870454898708),(919,1319612968828518444),(921,13466582570659865747462),(922,98967322140813),(923,849262534098836176721727119398),(926,3449129),(927,11437373174605322436639),(929,3547433),(930,126035017979635242799349786),(931,1108003719927357575),(932,1783483730447679532),(933,1819512527466643500),(934,1842030525603495980),(935,114362699792520),(936,14942340130748496445506),(938,126457260597415),(939,9371954918370623864980),(942,3547445),(943,2576175540341064600133235500367910),(945,3137847),(948,3547447),(949,138554573168781),(950,139104932995303),(951,945894393560867997995703713830),(957,3547457),(958,11474383756343523115049),(959,140754468610253),(960,3449161),(962,117661167575191),(963,756685010740740136),(964,14610298737421724516418),(965,900800198816596040),(966,864771401797632064),(967,1134987379439861884),(968,14093884498193834369118),(969,3449175),(970,3023159),(971,11437553318590417379366),(972,63477898215840277688793395428265017382),(973,8560239617486827618453),(974,9298167939327006965956),(975,1143994578694602878),(976,1441255788969967664),(977,11806479219254303899693),(978,1080944183911415920),(980,119861130395734),(984,3514721),(985,819735405523927094),(987,1035908187637710950),(988,1008886589873487968),(989,140204444623079),(991,3449191),(992,3481959),(994,14905541226988472623148),(995,810728206269186100),(997,37480722203628425615786028),(999,114855184725738376880095292),(1000,63477898215840277688793395428265082942),(1001,7748766872050815147554488925601854),(1002,1134992872366907445),(1005,13614165527149926465544),(1006,3481969),(1007,419247152002633912475140212974032112369668),(1009,9408852909568585900192),(1010,419247152002633912475140212974033521770502),(1011,132506252288136),(1012,16644784332),(1013,139103322128532),(1014,136351724003460),(1015,11437373174605322534943),(1017,136904701427878),(1018,38388006990255492161773599),(1019,37783433305389451108974621),(1021,15790975927630359339028),(1023,1040455223679312073),(1024,1148541615004549255),(1030,88512699531280),(1031,1008892638194090080),(1032,886400735277397600363541504038),(1033,1008927271803715680),(1037,140204713058524),(1045,9187491976835109216406),(1046,1108007568822427783),(1051,139103322128580),(1052,92368977051688),(1062,1148554810352263394),(1068,140204713017569),(1069,711649014467035166),(1078,140754468872411),(1080,14093884489946423025695),(1082,9187514494832574906515),(1084,1148557009912176828),(1085,9187564039926100779041),(1086,8855473082259450224692),(1088,1144014365272825887),(1089,14020097521897922011165),(1090,810733703222796349),(1091,37783433390982034291671069),(1093,140754200436951),(1095,77380661434356521609445591),(1097,4685968444011913281567),(1099,287228385649131817761157406740),(1100,37783212016539602115731488),(1102,14093884498193632993367),(1104,8043730787818724704388),(1106,314474553264218049226603929629),(1112,2150190453584585897409895756611588),(1118,14765236357),(1126,76473118397796776538341508),(1132,108203399286036679835312166),(1138,67),(1139,11806425149670160670752),(1145,3456759802610970310560007358970267057571020804),(1150,631424986754742959874925396127),(1151,76473745582598280105418804),(1157,76772656267749662018011262),(1163,2576158207669025284389225705693222),(1165,1022576860013929463193736241193),(1167,119860459249829),(1168,8523395679379461947524),(1169,1148554259388358860),(1170,34714098371530974360876913147404806476809793323014),(1171,59545574077252983581696132),(1172,1153045214429700129),(1173,1148557007630377119),(1175,136349240836228),(1177,108313439338637),(1179,1126036811544150194),(1191,32038674249289998237212676),(1198,71946858883413538964472055771764768809),(1203,93091568025196665124528169),(1204,421969742839352174943318742096617521856516),(1210,11806353092076256960529),(1212,89464680084053315413131272),(1213,14765670421),(1214,8191250673024489439367),(1216,111225344855152482161532945),(1223,11806208974138932191261),(1224,14093884498194169839678),(1225,7261870196599025378302320429162534),(1226,6383316631413488566420),(1227,1148541614803255489),(1228,140754200363223),(1229,3383607),(1230,14093884498192760234015),(1231,3416445),(1232,14056855885013754445856),(1234,139104395993248),(1235,131401304367238),(1236,11363487112520941248532),(1237,1153060609606951132),(1238,136354877857879),(1239,4462669916623847844076646281920645),(1240,13023973324872827199510),(1241,314474553190408538990710325280),(1242,1153060608667254932),(1243,11437512784544503603222),(1244,11437373172956055117855),(1245,1153061709319864540),(1246,1148539965200285846),(1247,140202162667679),(1248,2576175539735826751410799137669158),(1249,3383679),(1250,314474553190408551085539557407),(1251,83021986971678),(1252,2535603292889062655211326757535792),(1253,2576175539736601708340871393149008),(1254,524328),(1255,1148557009912430812),(1256,8707854093673433104436),(1257,1157564209166024768),(1258,1157562001754161216),(1259,14765670581),(1260,2531625),(1261,1148557009912299708),(1262,141295700901952),(1263,2271904730338006202848682145497134),(1264,89464532510089730620424200),(1265,6641503475754548494366),(1266,19647332212727234408218646),(1267,14698111124),(1268,11363757332347545362452),(1269,1062973770363863209),(1270,14093884491595489198127),(1271,15827743316089871400992),(1272,14130642861308592652320),(1273,1144032512986611838),(1274,9335097462868783210665),(1275,1153061709319864508),(1276,14093884496543291547703),(1277,9335174033410109112488),(1278,136352864411735),(1279,2629943),(1280,10469310492),(1281,9999646748),(1282,14093884494344268242999),(1283,112713432014996),(1284,1639378441399410732),(1285,127008023060630),(1286,11363464595622852853780),(1287,92368976379944),(1288,1153045214363123867),(1289,88517128732700),(1290,16644218932),(1291,215421213909605466986906886161),(1292,14765711508),(1293,139654620700759),(1294,716158662482231432),(1295,139102315061396),(1296,1396163716931960851),(1297,2576128490155799620174094440783916),(1298,3416373),(1299,1384502),(1300,38388006850631808615448607),(1301,8707881124070914588813),(1302,88521222914078),(1303,1153060607929073823),(1304,1013396237888684168),(1305,1013428126947205270),(1306,3383655),(1307,32702415028987521927355516847590045967915260461060),(1308,810742502202318983),(1309,9445872500154973159629),(1310,1153061707440586911),(1311,15033172008),(1312,11843278096073809510408),(1313,11437553318590417354790),(1314,5071218969409758505846759375388806),(1315,309520675531348156986790510623),(1316,14094508180),(1317,9150584977888808198276),(1318,126456051982423),(1319,1144031963700273247),(1320,117661167575174),(1321,66497856833789775383339156),(1322,14429167637),(1323,14094073989),(1324,114852565098911131708653601),(1325,2576175539736011218851536233185318),(1326,1044959372391325892),(1327,8855482114753982767304),(1328,16710549556),(1329,16980263117),(1330,8560329692229227577479),(1331,38385793119740276106379296),(1332,127558517072036),(1333,129757943185445),(1334,9445881522749001547998),(1335,38387896201690914952200230),(1336,136353804632183),(1337,9298240004618700030148),(1338,9298240004618700030085),(1339,11363716799950899028004),(1340,711647912471830561),(1341,1139538264241840329),(1342,11437512784544503603238),(1343,14020097521899197399100),(1344,9445872500154771439775),(1345,38388006895662307465281567),(1346,900818888030871604),(1347,11363433064927097757716),(1348,287221736446443471758726299680),(1349,287221736446443471758726266900),(1350,9445818464106941382829),(1351,37783433354935644281241632),(1352,14020088513050138124341),(1353,38388006967726499579748405),(1354,38385793119740276307705888),(1355,277331515939624790701357154348),(1356,1080990367828746281),(1357,13577312602188096593959),(1358,114852565098911131373150253),(1359,1157562001888608368),(1360,14093884496544566927422),(1361,8707908162161353302184),(1362,9445881522749001547966),(1363,14093623317),(1364,11437553330685045162015),(1365,127558516768901),(1366,314474552304843223513463832608),(1367,77380587633858430155210914),(1368,292173496603584993958035767328),(1369,9445872496305809817652),(1370,9372081014208897974367),(1371,14765162629),(1372,38385793119740276307787798),(1373,14765670601),(1374,9371909852130196578344),(1375,1126035161940942995),(1376,9297807599670038765609),(1377,138555176222760),(1378,93696104744499372399837215),(1379,1108007568553730207),(1380,1108009767241474203),(1381,38388006895662307666608159),(1382,14020088513050473570349),(1383,7084252354570109820981),(1384,15237582629113283747895),(1385,140202431144134),(1386,139654687866932),(1387,1044959372122824868),(1388,108203214755541698256355366),(1389,103367511454560235886788630),(1390,886403456061535570322036416582),(1391,9445872500153832251552),(1392,1144051210187161672),(1393,1153045213624926303),(1394,9445746393866908729503),(1395,9445746397715937624221),(1396,1117015317564457119),(1397,132506990731428),(1398,9076843046387410083975),(1399,7010483411371250794591),(1400,14094467253),(1401,9445881518900173889726),(1402,14430011573),(1403,2576128491667288936085707345477676),(1404,1067447680156934276),(1405,108202919607636518030991401),(1406,1017921279804940452),(1407,8560329696077853819015),(1408,716158662347915399),(1409,2576145825245948775514051426197536),(1410,1148557009912512713),(1411,1080943079768596521),(1412,9298239956233342033961),(1413,6494006103054195196039),(1414,140204713124041),(1415,1139516821281816738),(1416,115458654150789),(1417,8855301925678172479529),(1418,1153060608465928411),(1419,14093884498194169970750),(1420,6198813155830516449320),(1421,1153060609002799252),(1422,15385147558008279416877),(1423,9297978755151536250903),(1424,4564012633351515192303627992744078),(1425,119860459208768),(1426,139654687866944),(1427,139652608131198),(1428,14765711561),(1429,14020088509750529499195),(1430,9408965508355497582782),(1431,1117010915759415428),(1432,589388334651804284785403324724320158236678),(1433,111225344855152482161532969),(1434,108203214755541699262603271),(1435,9298163434072474353694),(1436,11437841578103627202598),(1437,389327891109150983242244042177918649106438),(1438,108312969494662),(1439,140754200477937),(1440,74356870862035935812698271),(1441,118207567093831),(1442,14093884494345342009403),(1443,9298167939327006572692),(1444,257511175503540295367743766536),(1445,1013429776952729733),(1446,8302030240849214021684),(1447,14905446628856175190060),(1448,9150553446643297149060),(1449,15237582613718174720022),(1450,15237582629114894598206),(1451,125732122626613408143171625),(1452,1117025213370474697),(1453,314474553190408538990576066592),(1454,1139547611097530583),(1455,2941239),(1456,14093884496544365264951),(1457,8228216240753963761694),(1458,136904097587350),(1459,8228216242957416915008),(1460,1148557009912430780),(1461,119860459126838),(1462,108202698242201285109932073),(1463,138553096503420),(1464,126458468597862),(1465,609136625549358428175966994566),(1466,72544109475044782452637832),(1467,119860459110452),(1468,115461875736723),(1469,14765711541),(1470,11806208975238309601309),(1471,14093884498194169970782),(1472,1153061709319905485),(1473,119860459012136),(1474,140204444623080),(1475,11437445232199360462895),(1476,93696104915636158038458375),(1477,136354073288901),(1478,1148553160010948758),(1479,9408961004756541432034),(1480,14020088505352482988085),(1481,981886983952621719),(1482,15938558905564990767164),(1483,8892344050210917433480),(1484,14765596853),(1485,16980385940),(1486,5192928283521803745930055792517254),(1487,126457260597385),(1488,1108009217821393055),(1489,127558516547717),(1490,1108007568553951415),(1491,262463237744553761983627837444),(1492,7785431311700773118084),(1493,74357424376962982666748038),(1494,1139547611097391305),(1495,14093884491596093440062),(1496,135805256892580),(1497,119860459274312),(1498,111527760786504077349011494),(1499,633902378470275652120437309614),(1500,136905037242564),(1501,135254360244374),(1502,14765596820),(1503,136900472389672),(1504,14765711556),(1505,1148557009912316094),(1506,1080990367829262441),(1507,9445818456959444656288),(1508,108203030288100962167349295),(1509,14429691997),(1510,14765162643),(1511,940927521757207821935511511076),(1512,1116972981668618372),(1513,110514207752361),(1514,14093884498192558989367),(1515,17181909223),(1516,140754200477897),(1517,11474446838078146199614),(1518,136904700715105),(1519,127558852313197),(1520,1153045214564941983),(1521,11437841578103627227174),(1522,120959769223301),(1523,9445881521099398504670),(1524,17114521759),(1525,14430052500),(1526,13490094227),(1527,124825944802264998271008806),(1528,9408848406517640323168),(1529,1040449725517054102),(1530,111225344855152483704897583),(1531,140204444549345),(1532,115457101795695841719599151),(1533,9445881514501254660255),(1534,1139548160517439645),(1535,8302039248048468779060),(1536,11437553318590417379350),(1537,1121531563320606945),(1538,628947897750361596845895303334),(1539,8744680027829260558468),(1540,136350113390724),(1541,140204444623049),(1542,2474746160557239841457292339200020),(1543,1117016417277452433),(1544,9445818456959310102673),(1545,140754200355017),(1546,123708817047700),(1547,9408852908469007302810),(1548,87421308928054),(1549,1108007568553951367),(1550,11806353092075787255839),(1551,136904097587335),(1552,111225344864159680946511889),(1553,1135039063399112876),(1554,1121528813937500375),(1555,1139543212446990500),(1556,586853704657659565798866616452),(1557,1153058409711034565),(1558,76171182117836390177013924),(1559,9298240004618699767972),(1560,9445881507354093281437),(1561,1153060609539711124),(1562,3023169),(1563,9076843046387410321519),(1564,115457101755155196991250463),(1565,1139534415615393844),(1566,1661864000788758560),(1567,115457101795695838296924199),(1568,132504910110884),(1569,1148554259522642124),(1570,70126184003803232857030790),(1571,1144001726661034110),(1572,9445818456959310471328),(1573,66499000473372251483439244),(1574,139104865853658),(1575,279807093712908628154984661040),(1576,139104865755357),(1577,2150098845719631841347876782391300),(1578,314470925933311831188131192863),(1579,115457101755155197461012511),(1580,9372067517708566380641),(1581,633902378470293669816944828578),(1582,4990047236500344315685012201865350),(1583,419247152002633912475140212972383449022470),(1584,8437774582217663672195160685821993),(1585,231997675199934759797019894270635839692972843073683462),(1586,1153045214430625949),(1587,7084410015749225414812),(1588,1117016417612955807),(1589,89464680079540369936924708),(1590,67103463518288104782012566),(1591,77380587629366378151444648),(1592,720658413684662405),(1593,7261417109033268289162141384499241),(1594,127558852616361),(1595,11437661439067005837365),(1596,1139547611433074913),(1597,626472924587516473402035962024),(1598,139103053348904),(1599,16979828883),(1600,120959433744517),(1601,127558517227653),(1602,15503794340),(1603,4422035766125953499335997233741966),(1604,139103389196452),(1605,16980574429),(1606,8043730787819798544518),(1607,139104932913377),(1608,9076748448252361490582),(1609,72541747994534427215929374),(1610,89464347903048400192700433),(1611,1786053),(1612,421967749017621098016838501415330152333316),(1613,139103053447220),(1614,1085487370991116421),(1615,108202919607636519171989555),(1616,136354475868247),(1617,89464347903039054343880721),(1618,62870046294216368882516103),(1619,17114800369),(1620,16710631476),(1621,16980336836),(1622,1126035161941237938),(1623,1153058410315260105),(1624,1148554810351706214),(1625,287231407963689860433635999773),(1626,8855473093258928529472),(1627,2865988804013603659543186290437479605486977077),(1628,1139521217516265629),(1629,11806208965891655467037),(1630,8560280149883473952900),(1631,1040445876622360712),(1632,14765555869),(1633,14093884491596093415511),(1634,13960290473),(1635,124258304204964),(1636,9371765736939972976680),(1637,14429618309),(1638,135254830145734),(1639,139104932995287),(1640,9187586565073077551302),(1641,139103322194135),(1642,14765736146),(1643,14765736151),(1644,42706561148362716471316272630305923125),(1645,792336637466050810417867358239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe411185cf04e1 0x18cc02086e3006e 0xacc169879705a2 0x19c4255815f0e1a) (w 0x266c3bb88e51522 0x1dd439e899f0ee2 0x37416081eb03d2 0x289415686270586)) (q (w 0x10614a837b0ee6 0x180432b82b314f9 0x239406e80410573 0x7a416187711336) (w 0xab431382c103d6 0xa541bd8773144a 0x104e2c88a908083 0x148c425852d0ca6))) (q (q (w 0x10441f88410d76 0x189c160858703ce 0x267c51282ad0c9a 0x1dc44cd84270ee6) (w 0x106e3ea829506f6 0x1a54141828515dd 0x7e42a585af0b92 0x2634600879701f2)) (q (w 0x25bc29186bb037a 0x192420d896310d2 0x109c4e185cd0c9a 0xa541bd87711336) (w 0x1a5a20dc27b0faa 0x2d942a584d30b5e 0x30043cb80f903f2 0x148c0d186bb131a)))) (q (q (q (w 0x21244b1896f12aa 0x266c4dc864d0c92 0x108e3ea837b0ee2 0x40407d84eb1249) (w 0xab43298c0117aa 0xacc138874889af 0x7a4492870d082e 0x189c16081eb0dca)) (q (w 0x4040c18181055a 0x7a40f580fb0572 0x266c15686270582 0x1e2425580e08303) (w 0x1d2a070c8e50dca 0x26604c817d0e1a 0x5f641f86bb1095 0x38404c815f030d))) (q (q (w 0x2a4433885930302 0x40407d86eb0572 0x266c391877711ca 0x7a4161899f0ee2) (w 0xab431382c103d6 0xa541bd8773144a 0x4fc3a240998346 0x37416882b90566)) (q (w 0x7ac26b817d0132 0xb04161858703d2 0x109c20d84230c4e 0x266c4e18a25133e) (w 0xa541bd87710ee6 0x9ec15687d511ca 0x20fc36888448133 0x1b7c08082d08303))))) (q (q (q (q (w 0x165c38687c90566 0x2a4433883f902be 0x266c06e80df0572 0x2a240f48b7d0ee2) (w 0x161c15686270346 0x68c15686271516 0x60e5be8773133e 0x9c64b186d11309)) (q (w 0x299c38681e90565 0x5940b087711512 0x37c06e82ad02be 0x1d741808c6282cb) (w 0x1ff40ad81ff0ed2 0x59453f8b5b1382 0x194c31382ad01ba 0x574386871e82b7))) (q (q (w 0x2a44247841707f2 0x1ff45ea869114fe 0x1d74144828d1386 0x2a2c161872d0ea6) (w 0x56e329862d02b6 0x1aec3688973130e 0x25920b2c627055a 0x256c4af86b902b6)) (q (w 0x604138862702ca 0xab43ea88e50132 0x1744548409984f6 0x1d744e187fd0d22) (w 0xab4161872d0ea6 0x56e31686530c4e 0x1644544852314d5 0x189c53f8a9102c2)))) (q (q (q (w 0xfc10541658ca6 0x270c600879717f2 0x5943fe87f10ed2 0x22e40ad80dd01be) (w 0x22fc32982410c5a 0x22dc35d86d1118a 0x239404c88c3105e 0xab43ea864d05f6)) (q (w 0x2fdc45b409984f6 0x326416041659992 0x60615687690eba 0x165465d81610ced) (w 0x1bac5128b4f0ee6 0xab464c81070582 0x37c0c087fd0c66 0xd241a2862701ba))) (q (q (w 0x156421083d684e3 0x24ec02b83b70e3e 0xe9437586550b26 0x2d3c3388677073e) (w 0x79c0f481610f9e 0x28943b882c10706 0x1ff413887611336 0x2fa44a481810f06)) (q (w 0x239406d80dd01be 0x256c1a28349055a 0xa54313834b10c2 0x14bc20381ec8513) (w 0x26fc1c686210a5a 0x7544a48501022a 0xab447281e703d2 0x19c04141d592b6)))))) (q (q (q (q (q (w 0x8d41548a5f03da 0x134357849b0f72 0x188422b80d70146 0x11fc0cb819b0c3a) (w 0x140408a89bf071a 0x58c33b408397ee 0x1bac5a78595049e 0xd141a488e503aa)) (q (w 0x1d641a5886112b6 0x1d743fe87531336 0xb0c51287730706 0xa5431382ad0512) (w 0x165403d824e8147 0x13fc64b8cbc80f7 0x204c088809f0336 0xe945dc40d7894e))) (q (q (w 0x8042ac89591276 0x5a400e821d044a 0x19c433b81450b22 0x1ec5a7871b01ae) (w 0xd0c051801b03d6 0x1b841a5886112b6 0x1ff43ad86f70eb2 0x6ac40f819f0eba)) (q (w 0xb0c51287730706 0xa5431382ad0512 0x4440cb407b97ee 0x14b43508b3d0147) (w 0x16442918bb9171e 0x574100867712b2 0x2fc15a8a210276 0x2524319810700f6)))) (q (q (q (w 0x67c0d5881f0106 0x266c3b987fd0706 0x1d4c3ad8a250eba 0x189c14a82890586) (w 0x2fdc4b1886112be 0xbcc17c86490d72 0xd0c13d82ad0faa 0x5941a6817d0696)) (q (w 0xbec32682e90132 0x1e7c27980a280f7 0x5a409d83b1192e 0x37403e87fb0dee) (w 0x20e0de80bf0006 0xe941128559128d 0x5a403e81eb003a 0x1fec3ac86f70dc2))) (q (q (w 0x118200ec6270586 0x325c228807d896a 0x20c0a2801d01b6 0x2fbc3a9401d90d6) (w 0xb0410085550b06 0x14cc5dc81e712e2 0x12d428b4083855a 0x325c22380a389e6)) (q (w 0x7405583a50756 0x180430386550106 0x189c15688e50ce2 0x164414a886b037a) (w 0x764c385930b2a 0x4bc072890b0335 0x114428b8461088e 0xeac1d88c9709e6))))) (q (q (q (q (w 0x117a041c1bd074a 0x129c041852b0c42 0x18845d040ab8b22 0x79c138852d12ae) (w 0x1da43ae82c10586 0x1c6c055801d0ffa 0x16442ca8b4f0e02 0xd141a182ad11ca)) (q (w 0x189c1a5886b12fe 0x2d9200ec34d130e 0x9c44ab811509ee 0x23943b4875d0586) (w 0xd34435897f055a 0x117a055c6270696 0x20c05fc4670f36 0x2ac3fe8677094e))) (q (q (w 0x1b443138987003a 0x1ec4b2898d10d6 0xd341a5817d02ca 0xbec32480990686) (w 0x1f5417982e90c9a 0x334493401d84f6 0x65c0cd8461088e 0x325c27984510a2e)) (q (w 0x1ee1d883ab074a 0x16442df823106e5 0x23bc4cf85231522 0xd0c1bd858f0ee6) (w 0x22ac14a88fb0ca6 0x6f403d80be8107 0x1ec1d88c1880f7 0x12fc5b5407b817e)))) (q (q (q (w 0x1ee43b807b096a 0x3bc072820f0f65 0x23bc2538a190a46 0x28a42c789b311d6) (w 0x1ec42a81a31102 0x23ec47a82950106 0x23b431386bb0da2 0x74455883311f2)) (q (w 0xba432682fb05f2 0x7613d87d505e6 0x23bc54c8583146d 0x14b42998523074a) (w 0xb0c0f381eb01ba 0x180430386550582 0x2cac2c885930c16 0x28944cf86770ce2))) (q (q (w 0x22643b88773146a 0x23ec35c88f519b6 0x6bc25886270076 0x23c441988f910aa) (w 0x217a03dc7d51156 0x189c26f82b904e2 0x1fbc45a408381ba 0x1254245808310a2)) (q (w 0x148c1d28461168e 0x164429685330c42 0x19c40f3802101b6 0xb0416185870cee) (w 0x1dcc4cd8a25133e 0x6bc1c188990ee2 0x189c15685090faa 0x19dc5ef88408107))))))) (q (q (q (q (q (q (w 0x79c4cd899f084e 0x336c54487710ee6 0x20a4500834b0352 0xba417d88e50106) (w 0x20e31382ad0faa 0x266c50c87ef1079 0x336c545877101b6 0x12c4414834b0352)) (q (w 0x26631382ad094e 0x2a2c32b8021129d 0x6bc1a588871966 0xa2c45d882f10a2) (w 0x26404182950522 0xab43ea82e905f6 0xd2c0c140838c4e 0x22fc43288450133))) (q (q (w 0x1f5417d88e50106 0x2ae2ac81848107 0x3dc2be85af128a 0x266c3ee842712de) (w 0xd2c4c787710eee 0x2a7c4348cb7052a 0x1f5404188c31092 0x1934174827b00f6)) (q (w 0x1b6c34488e505f6 0x20e17c801d0a12 0x2d6c43580991189 0x26631381af0962) (w 0x264414803b1095 0x20c2e686b919b2 0xbec17c88e500f6 0x9ec3ea82e90c9a)))) (q (q (q (w 0x1f9c4a2407b803a 0x14c109408392c6 0x29ca04cc54b0a92 0x1ad444740cd8c2e) (w 0xfbc436844681af 0x51622884b71576 0x5120aecc350bb1 0x12dc28a8519037e)) (q (w 0x1294182816c828b 0x12dc32f84510fd6 0x12dc28c865f0d06 0x30d45994145828a) (w 0x596277814482c7 0x5b6296825b0b7d 0x1bf20bec0130791 0x5c1f98183872e))) (q (q (w 0x75621d8b4b0026 0x7544d2877f088d 0x1304151851909de 0x196a0eac1cf0d9e) (w 0x73c0ea816515be 0x17fc2c441d58d9e 0x19cc2fd86768427 0x18dc2918cd0843b)) (q (w 0x9c665488dc849f 0xa2640a8071119d 0xa3664b84bf08bd 0xc1a151c32712cd) (w 0xad628c8a110986 0xae61cc839b08f9 0x16bc2e086910f3d 0xc163688bd68603))))) (q (q (q (q (w 0xc1e3a687cd0b31 0xea193cb550ee1 0x158429743738636 0xee18e803a876f) (w 0xfce32b86550941 0x2aa20dc31d06f5 0x163a210c555176a 0x104c2994423852a)) (q (w 0xafc16181e70c16 0x13ec5bb4413863a 0x12462b7849089af 0x29bc533887b1119) (w 0x1ecc1a682ad0cf2 0x228c18e865305d2 0x15ec1798b5d0f8e 0x2c00a85b10f4a))) (q (q (w 0xe8c2d644df8022 0x8cc38b852f0a5a 0x302c2ba81e503be 0x1edc10084de89cb) (w 0xba43c3849b0f66 0x44005801505f6 0x1e3427288a703ca 0x137e008800b002a)) (q (w 0x18b41a68bdb084d 0x126c3e387b30f6e 0xbec17982e90f0e 0x543c681e50ca6) (w 0x13ae26f80110016 0x226c550855511b1 0x1f04405857516ba 0x80421387650ed2)))) (q (q (q (w 0x126c316834d0f6e 0xbcc17487c70f66 0x2c17d878703ca 0x13ac45180150022) (w 0x2c00a878d114e 0x137e27284df0022 0x8cc3348561185d 0x1c5a275c1e503be)) (q (w 0x32c427588a30ac2 0x150423f44ed9122 0x140408a81430a2b 0x15bc5db45418e2e) (w 0x1c5c358854106e2 0x137c31c823f0472 0x13b429a801105d2 0x15bc353889a8a83))) (q (q (w 0xd2c562899b0ee2 0x14543524589863a 0x271c4df85010c3a 0x11a43268589109e) (w 0x1f1c17d87870c72 0x2c17487b305e6 0x308a28ac0150022 0x1454297852d170a)) (q (w 0x80431885411146 0xba43c387b309da 0x7940ef823305f6 0x4400580150f1a) (w 0x30943d2423389be 0xbcc3e3887f0482 0x13b600a800b0022 0xfc06080210415)))))) (q (q (q (q (q (w 0xb0c10c82650417 0x1d741bd8c0114ee 0xc04405877b0ed2 0x18b41a682ad0cf2) (w 0x21fc008800b002a 0x224418e86270ca6 0xc0617487b28433 0x1456008800b002a)) (q (w 0x172418282191119 0x7940f088910a96 0x86645386390472 0x8042a0c2fb10dd) (w 0x864276888d0cf2 0x1e3417987c70a2a 0x229c008800b002a 0x15bc3d242198466))) (q (q (w 0x4400580150482 0x159c27544ed90fe 0x21ca276c4ed1122 0x1e3410c84ed05e6) (w 0x229c008800b002a 0x316210cc5150466 0x1e541c744ed8472 0x13b43db85b1084e)) (q (w 0x4400580150856 0x226c2ac88a7069a 0x88c1e8853c89db 0x1d9437087c10fba) (w 0x1edc2d88201084e 0x13b444686c717ae 0x18b444d8559052a 0xbcc3e388a7069a)))) (q (q (q (w 0x2c17d87870a2a 0x228c66780150022 0x137c3c582330432 0x4400580150f1a) (w 0x177c6098a508433 0x4431b87f30a96 0x77c2b7852d03c2 0x296c446423383ca)) (q (w 0x1b4445382ad0402 0x193c5c287b30f0e 0x2c00a82e905f6 0x228c18e86270022) (w 0x77c2b7852d0b36 0x122444643d183ca 0x109c103810289bf 0x1da43ae87970df6))) (q (q (w 0xab433787fd0ef6 0x229c28a834d0ca6 0x8cc3db83d10c6a 0x166c4518627063a) (w 0x77c2b7852d0b22 0x22243c6887f03ca 0x227c17987c70432 0x40e00a800b0022)) (q (w 0x1e62119c2fb113d 0x1d943b487c11016 0x1e1c10084270aaa 0x16c428a834d0466) (w 0x4417987c70f1a 0x40c44d80150016 0x227c10c88890c5e 0xdc42448bf08467))))) (q (q (q (q (w 0x50c5db8c8908de 0x16bc20d88a30d62 0x13943c583b50a7a 0x1d944cd87c10ee2) (w 0x8e40f281df084e 0x22243178535047e 0x8cc3cf86350432 0x227c17987c7059e)) (q (w 0x1e3414a85550402 0x226c008800b002a 0x1ac45db41438206 0x12240d941df8c6a) (w 0x2d3c39486eb01ba 0xb0c0f5805b00ae 0x1d4c10f82230546 0xab444a887f0e72))) (q (q (w 0xc74313834b0402 0x1aac27c84de8367 0x18bc51a853d0b5e 0x6cc1c1423f876a) (w 0x137a0d9c31d0ee2 0x1e2c0d9823f0d76 0x213c0ef88a309ca 0xa540a183430696)) (q (w 0x226c11c82010aaa 0x86444485350206 0xbcc3e382330f3e 0x2c00a878d113e) (w 0xc0444f85410022 0x540058011113e 0x158438b8c048287 0x224431b84eb1146)))) (q (q (q (w 0x78444f81030286 0x2eaa081c23903ca 0x50e22786470236 0x5408182f9125d) (w 0x146a005c00b0022 0x612008c6c309ea 0xd5c5a24015987a 0x6ce4db87c6830b)) (q (w 0x119a0f0c5b11125 0xd7c34641e58986 0x152c5fb85c88433 0x1462119c6370ac2) (w 0x12d428c423987fe 0x11f2180c4ef047f 0x45451943718c72 0x60e005818287a3))) (q (q (w 0xe6c1cc8371125d 0x18e449743718016 0x300457a87c688fb 0x1ecc5ea880b0ed2) (w 0x11f424180f90236 0xdc426984f50f3e 0xe641cb81830f1e 0x120a0c1c00b0736)) (q (w 0x11f4005839b0732 0x7b40d489c706e3 0x2c1f683f10306 0xd343cf418388d2) (w 0x137e323863f0f66 0xe5c241812f08c5 0x18fc005839b0732 0xab418e818e89cb)))))))) (q (q (q (q (q (q (q (w 0x13b62ba8a7289d7 0x1e1a28ac4d30571 0x1dc41c0829505f6 0x46c3d987e916a6) (w 0xe6c1cc848301f2 0xfb4272879f0306 0x11f4269800b07e2 0xae431c87e88307)) (q (w 0x2c1f883ed0306 0xd4c4e384828307 0x13943cf818309be 0x11a4005839b0732) (w 0x271c1af87b28307 0xdc61b884690236 0x15342a4827f0b91 0x11f62aa891a84ff))) (q (q (w 0x1da43e0880b0edd 0xb9459144df8eca 0x2c1f683f10306 0x1944522854e85cb) (w 0x1a5434987b70b5e 0xe6c1cc839d175e 0xbb40d9453d8016 0x3e429e880b0ed2)) (q (w 0x2c8c1cd83990906 0x18b431c83710306 0xfc41f682e50f66 0x16b429841838016) (w 0x18e428a81828367 0xb9649781838016 0xbb617284e50f3d 0x117a1b8c56d16e5)))) (q (q (q (w 0x19a427644e58986 0xe5c1f6839d0b9a 0x15d446644ed8016 0xe5c1ce84ed0f1e) (w 0x24bc0058217057a 0x2c1f683f11766 0xe641cb8bd289db 0xfb427687871766)) (q (w 0x1f1a276c00b07e2 0xe5c1cd84ed15e2 0x18dc1b844ed8016 0xe6c1cb8af086e3) (w 0x15dc53945158016 0x6ce0fb81b28a7b 0x984298825914a5 0x15261288afc8a83))) (q (q (w 0x12240f688370a79 0xe6c1cb839d0b9a 0xfc41f682ed0f52 0xe4229ec4ed0016) (w 0xde442d804109f2 0x4d43c687b3052a 0xc2417c82e9025e 0x118c28482ed0f52)) (q (w 0xca40d9823502aa 0x1f1c3c3878f0032 0xfb428a853d106e 0x13941f885cd073a) (w 0x10600583970736 0x1d7451a8c9f0585 0x16c433887fd0fe2 0x1edc020879f0ca6))))) (q (q (q (q (w 0xca43138a730ac2 0x6425380db0f1e 0x139422f8463106e 0xe6c1cb839d0b9a) (w 0xfc41f682ed0f52 0x156428a87c70016 0x66276853d0f0e 0x7b417684890f51)) (q (w 0x2c1f883ed0032 0x16c41b7401989da 0x6600c892e8083 0x28a20aac1cf0fc5) (w 0x198c65641b3834e 0xc262ac898285db 0x29ca0a2c6b50289 0x7421b7c3df14ba))) (q (q (w 0x118a0e8c6d70886 0x55c1ce439181de 0x185c2408c1b021e 0x6c433343ed8c42) (w 0x28944cf8bce8363 0xa4c0d3838287e3 0x13b6261851889cb 0x2d9228ac6070ce1)) (q (w 0x30ac4da453d822a 0x251a2a6c46108ce 0x9740eb454f8aae 0x239a0ebc23104a2) (w 0x162637083230eee 0x156a2cbcad51315 0xa542ac8627063a 0x1b1c4898987131a)))) (q (q (q (w 0x2aea2adc6d50da2 0xb42ba83a50a7e 0x80416c45cf977a 0x17460188c8085b3) (w 0x75a2e9c3a50a7d 0x122457041d78ade 0x174e2e98a488bb3 0x255a2ffc94715c2)) (q (w 0xed4084465b8912 0x3042fe853b166a 0x14ee31882bf14ee 0xc6c4c681171095) (w 0x14a43274667863a 0x263434086150c3a 0xafc53b80db0c4e 0x97412c866703ce))) (q (q (w 0xbe448982bd03ee 0x185614a8c6a8a53 0x1d6437081d7130e 0x2f5c4b882010a52) (w 0xbe448988c503ce 0x17fa0ebc2bd03ee 0xaf415f853b01b6 0x5e2294c8c50402)) (q (w 0x212c26680ed036a 0x21ac37685290636 0x29f416b8ac5169e 0x1ce4512899b146a) (w 0xa542aa821f0e76 0x244c4bf89870db6 0x23141008631055a 0x2d4072890a8a53)))))) (q (q (q (q (q (w 0x88229dc1b90272 0x14ec02a80710a9e 0x6c407c886b104e 0x1b843b982d7158a) (w 0x1d4c3ac8a251336 0x2a7c313831d14ee 0x18c410085290b9a 0xab42848913118a)) (q (w 0x14a627e838c8443 0x2bb45b98c97084a 0x1fda2a7c3a50a46 0x212c3128a9f0ca2) (w 0x3b4164845d0b9a 0x23ec15681390b92 0x2a7a164c64905d2 0x1f7453b80ab0c4e))) (q (q (w 0x6c43b98777144a 0xb240da884b0636 0x153c29d88270526 0xba447d8913118a) (w 0x16bc291864d0c92 0xb261d2894701ee 0x153e313831d1511 0x2a7c14a85590029)) (q (w 0xab40d488810a9e 0x311c16445ff91f6 0xe944a385ff10d6 0x25c407b8bb90b5e) (w 0x96412d81d70442 0x8d4122825104ba 0xaf40f381f70462 0x23ec17c8913118a)))) (q (q (q (w 0xffc224422185d2 0x251c1f48c9d086e 0x1144284864d0912 0x3bc231844f12ae) (w 0xb242ec864e8593 0x118c22789570c32 0x8c01885d101de 0x17440eb40238442)) (q (w 0x8c4b286c70982 0x16c29d88268443 0x94412d855b00aa 0x251c0fb81d7188e) (w 0xaf40f385cf0ba2 0xab40118965118a 0x12fc25a8b2683af 0x266c3f7886b03ae))) (q (q (w 0x189c18e8a770ea6 0x79c1568221131a 0x8c4b282f91226 0x94617488fa83af) (w 0x261c164c2950835 0x1dcc2138971060a 0x1d4c51288811336 0x113c5d08a7710d6)) (q (w 0x255c1638627063a 0xb3c11081d7131a 0x244c011896504a2 0x262c0f388c505f2) (w 0x8c17d898a8047 0x47c092879e8047 0xc4016846283af 0x8c2cb4221889e))))) (q (q (q (q (w 0x12d425f817c8047 0x125464b42518a32 0x2dca29dc921086f 0x12fc624404f809e) (w 0x32c06881728ab7 0x165e2298b7882e7 0xcae19585950439 0x5e20a3c1b5028d)) (q (w 0x4e20bac175067a 0x15602a821b036e 0x6de19181ab0705 0xeda10dc4ef0719) (w 0x75c415433d8a46 0x173e27e8c96876f 0x17461d881d716ca 0x1ec428881af1649))) (q (q (w 0x10ac38a83290ff6 0x212c2b78ae1130e 0x102c265898d0a66 0x134c27e8b270992) (w 0xedc0eb896516ca 0x129c2a180db0046 0x75e22785d108be 0xfa21c8c3a70721)) (q (w 0x262c32781370bd2 0x185c31084630a66 0x8c2b88a69074a 0xede076884a874f) (w 0x26322e8c4bd08c1 0xc7418d884b0256 0x125407684608bb3 0x2d744cc850500f6)))) (q (q (q (w 0x2d94227856f03ae 0x113c592815713e6 0x251c24489571316 0x31ba0abc509074e) (w 0x7920ebc56f0d8a 0x74c1e341e581da 0x32fc1e541d38a46 0x1a421d3c00700da)) (q (w 0x270c0708bd5082e 0x1dc401080dd007e 0x153c545818f0966 0xab45338b5b06fa) (w 0x189c1a6862d0ca6 0x26540fb403f8646 0x1f0456c8472878f 0x8042ab82db0e6e))) (q (q (w 0x414274862b1186 0x69c37342db876a 0x17d635f85f48bff 0x244499840f0a65) (w 0x12541ff8b768c93 0x12c450184608ccf 0xba44634673894e 0x305233bc65313f2)) (q (w 0xd342c746818756 0x1b8e25a8b768dbf 0x238427c8519097e 0x23540de82950dbe) (w 0x1b8c28c46e597ae 0x236c373c55b17fe 0x19a4442827b0dca 0x2aca372c2ef037a))))))) (q (q (q (q (q (q (w 0x6f436388ff1502 0x1b440de86e68ddb 0x221419b8bd48dcf 0x1a045ff8518866f) (w 0x6f437280ed0986 0x1bb446f8a611952 0xc4c39781ee8dcb 0x87400f824b170e)) (q (w 0x267c111821f0426 0x1f843ec87690e86 0x155410082951666 0x2f243078b868427) (w 0x7c0f7872b0dd2 0x1d0c51a8223043e 0xa543f087d70ed2 0x2dda125c5550402))) (q (q (w 0xe416847018876 0x2b40d38377013a 0x1d044cd870b0162 0x7bc03f821f0e72) (w 0x183c40881088073 0x18c416982d10bfe 0xddc136407f8402 0x1c2c3bb807f0696)) (q (w 0x1d04370899b146a 0x88c00180010e72 0x1c0440a805b0072 0x1bfc3958bd9119e) (w 0x1ba431a87030e22 0x16d4470848d045e 0xe3c2d885830b66 0x235c46583130496)))) (q (q (q (w 0x10742aa8201052a 0x214c2d78bfa8003 0xdec272838f0686 0x1b843a187770fc2) (w 0xe14a805b0446 0x205438084f115cd 0x18d45ec88cf0006 0x165400086df11c2)) (q (w 0x235c20e82130b26 0x1554100829502b2 0x2d32000cbd711aa 0x231c0008c65098e) (w 0x2aa2000c1c505d2 0x238446884750ec6 0x15bc4298bf7184a 0xbec45482010dce))) (q (q (w 0x2f5c46a82e9118e 0x19ac5fa86e88007 0x22140f780010e56 0xdec3d1801f0626) (w 0x1f743b88223043e 0x235c3b2899b0dc2 0x235417488c70402 0x22a414a855117ae)) (q (w 0xe62b788db05f6 0x13d4240861d02dd 0x1cfc16888d101f2 0x22a4100834b0072) (w 0x235417488c705f6 0xe631a856f17ae 0xe601c86e510a5 0x134c28c84a70001))))) (q (q (q (q (w 0x1b7c48b819f110a 0xe4470834d08b2 0x22a41008631052a 0x235417488c705f6) (w 0x15bc46d855117ae 0x1134470400184e2 0x11bc429830d1406 0x234437685271866)) (q (w 0xdd446f8bd711aa 0x22a40008271052a 0xe62b788db05f6 0xc34328834d0b15) (w 0x1694343867f13a2 0x59446f8c3b16ee 0x237c13882950072 0x22a42b788db0002))) (q (q (w 0x235417488c705f6 0x11c4405400197ae 0xa54214891707ee 0x232c00188db0aaa) (w 0x22a4100863111ae 0x23445eb88d505f6 0x23841a6864f0c72 0x232417488c717ee)) (q (w 0x245a001c00105f2 0x1bb42aa885309d2 0xc46f81d711b6 0x238446488d1069a) (w 0x193c5fb82f90c72 0x22a431882010002 0xba417d88d5118e 0x824521400197ae)))) (q (q (q (w 0x16c431482010aaa 0x20143b487bf05de 0x236c1a684291016 0x232435d88e10da2) (w 0x436388df0daa 0x1e840bc400394c2 0x1d440580850ef6 0x38c269813917aa)) (q (w 0xe61a682e51242 0x2241d7854102e9 0x131c01c80eb00ff 0x237c439821b16ee) (w 0x232445482950a46 0x131c4d74039838a 0xb340bc409d87de 0x12e459e802b0a5a))) (q (q (w 0x60c04e8b7714e6 0xe408a810f025e 0x236c36a820f0936 0x18dc35d88e10da2) (w 0x1584174852305f6 0x235413d81c514c2 0xe600086c70006 0x14453983a914a1)) (q (w 0x1fa04ec523009e 0x1fe291809d098e 0x101c3b582cd02e5 0x3441e3833d0a5a) (w 0x4bc028807f0f8e 0x18dc36a86d1009e 0x1584174852305f6 0xc46a827b038a)))))) (q (q (q (q (q (w 0x1fe01c80010d8e 0x2bb45b983db14a1 0x2b40768138815b 0xbec31b86d114e6) (w 0x7142b082e90a46 0x1b1c00188d504f6 0x2b603f80390002 0x16fc02982310465)) (q (w 0x15841d1840714a2 0x30a45dc40d18a46 0x1b44056827f01a2 0xbec31b80010d76) (w 0xc46a85230ac2 0x2e8c09c40398072 0x71403f803901d6 0x23542b0852304f6))) (q (q (w 0x600086c70006 0x2a2001c0eb0271 0x7346084039850a 0x2b614981b280ff) (w 0x34608c810f0f8d 0x114c02780510f8d 0x12f413d40e38c42 0x29243c241598976)) (q (w 0x158429180e3009e 0xbec31b810d01a2 0xfa2086ca5701c7 0x29441d6841507fe) (w 0x113c228804f16ee 0xba4099810d0c42 0x38c00382fb0c6e 0x15d454240e38ac2)))) (q (q (q (w 0x237c000871711a6 0x2ddc264845e821b 0x237c5e184fb192e 0x16440b14173889e) (w 0x10ac0d489f70702 0x54446988530606 0xa5400082e917d2 0x5cc1a183331192)) (q (w 0x15d446d88a9119e 0x21cc2b785610aee 0x1ac44cc85510c6a 0x434468416391be) (w 0x454429410d82c6 0x214c29e88d082c7 0x245c44984d309b2 0x236c43e82950aaa))) (q (q (w 0x4469834d0c5a 0x237c0eb88d50402 0x2324454810d11c2 0x2f7434b417394c2) (w 0x214c65c8831035e 0xd3443984d90b1a 0x238400088d314c2 0x236c14a88cf021a)) (q (w 0x38a0c1c8df0eda 0x60c4688a0b025e 0x22a446788c902e6 0x80448b40e385f2) (w 0x5ce2aa8629069a 0x1224071c2fb01c5 0x5ee14a817a8307 0x134c270816316c9))))) (q (q (q (q (w 0x49408f82b882c7 0x3bc66541a79242 0x23440f7c0d10367 0x21f40bd42098306) (w 0x214c1a981d711b6 0x238446f82f91192 0x22a446a8557021a 0xf142e780e305f6)) (q (w 0x117c01780e50f8e 0x2d942418c9b1432 0x238422781630412 0x234431c88df021a) (w 0x1efc4c940e38306 0x4469410d8ed2 0x2f5c46a40e381c6 0x5ee2b78bf682c7))) (q (q (w 0xf420c1c647158d 0x180a0ebcafb0766 0x2012104c63515e6 0x18b4348880b021a) (w 0x83e17c88dc821b 0x84e2ac828f0bb9 0x1892125c4a70ce9 0x32c0678481093a)) (q (w 0x14ec0698624819f 0x33c2308463092e 0x34e2918643089e 0x325c136c59d0d15) (w 0x9ee00480d284e3 0x1f1c1e280d10905 0x135c4de427f8c86 0x2b4c41683c8850b)))) (q (q (q (w 0xb363238ba48573 0xb4646983ff0dc5 0xc2a172c09f0329 0x18d45eb864f0ade) (w 0x199c46e84970627 0xdde1a68b608667 0x2a7411784a10de1 0x10641378b2b0cda)) (q (w 0x264434a85f90c52 0x1c9c4cf89c30312 0x14443da87ad0f56 0x62632984e106a6) (w 0x270c07184d90ced 0x624429422f8f56 0x18e41c680f9022a 0x123407188d71196))) (q (q (w 0x136411785108313 0xe320c4c18911a2 0x20c2117c639022a 0x23840c481af097a) (w 0x199c253841d0666 0x83c46488dd05a2 0x9be31c8ccc8313 0x6261ff818916ed)) (q (w 0x2dda168c59f0d15 0x62446e83ff02b2 0x626277848a82b3 0x16c451a89c30fa1) (w 0xf1e0ac8b288667 0x316a226cb351711 0xf8222cc6b70c7e 0x13d406b446f80ca))))))))) (q (q (q (q (q (q (q (q (w 0x11c60368ba881af 0x3292245c4d51445 0x97c048449780be 0x97e31f86c08123) (w 0x1d3a24dc3c517e5 0x233c1e08065078e 0x12e60778b10878f 0x34409680250a85)) (q (w 0x286421b8542804b 0x120c02487c701ca 0x237431c8b650972 0x28c2012c025089e) (w 0x280c50e40d181da 0x329c470412d9062 0xbec454443791ba 0x50409f8583071e))) (q (q (w 0x267c3ee81670656 0x1ed43d687af0e42 0x236c2a9842b0a22 0xc8c46a83c7086e) (w 0x280c072827f0732 0xfd433e80db01de 0x23844f182850352 0x120c23488731196)) (q (w 0x7bc5b284d30c72 0x4469844f0ce6 0x83c46488dd01c6 0xbbc0b98162827f) (w 0x236c36d82e9118e 0x7bc5b284d30cd2 0x1a2410788c90002 0x50646e80e3027e)))) (q (q (q (w 0x4b6501812d0ead 0x50409683bf167d 0x4469813f0d12 0x2374071863916ca) (w 0x96227802503de 0x307c5b280cb0731 0x1b5c2ad40cb84de 0x4fe25e8c4a825b)) (q (w 0x2e020a0c66302dd 0xa0c53641638d66 0x7be32e86a9155e 0x113c01780cb1431) (w 0x9fe0e385168197 0x25d2141c6b303dd 0xfe43a84285869a 0x19bc33884e70f8a))) (q (q (w 0x1ff432c8b7f0d22 0x18ac3a9875d1386 0x28ac208432b8ca6 0x20e0418984878f) (w 0x1e9221bc37912a9 0x132434240198032 0x48e32281228973 0x131e45a897912a1)) (q (w 0x4a26ac4e90d2d 0x2c1c58942ed85da 0x136664b852a89af 0xc2646083091285) (w 0x103c2048403078d 0x301c19e4403881a 0x15842918c9709b2 0xe8c1f18bb8881b))))) (q (q (q (q (w 0x158431b8aed0786 0x12fc5c143e38a46 0xa4c0db440f896a 0xb461d282d089cb) (w 0xf7c29dc3a703ed 0xb4664283a505a2 0xe5c00c856907c9 0x10d41f4453d8732)) (q (w 0x74e2b081d2886b 0x19ba2a0c63f1719 0x926190837b0492 0xc8625a84bf0fd1) (w 0x150e156835f14dd 0x74a2b4c4f917e1 0x13dc0c141d38a6a 0x51627881448307))) (q (q (w 0x202117c4fd045d 0x1b1c6194081846a 0x149e36385268b07 0x422c5c57918e9) (w 0x18b45024011839e 0x61631681848b1b 0x9022fcc6471681 0x18cc08342419526)) (q (w 0x17fe25d8b14820f 0xa8a183c581060d 0x190c0d342a38c4e 0x1062a98040834f) (w 0x27d2315c6310e6d 0x148c119458b8b16 0xfc631383f08467 0x1132199c6290665)))) (q (q (q (w 0x18bc630444d8c62 0xc0e181833e8cb3 0x3f207fc62f01fd 0x9640bc40fd8c5a) (w 0x5d219fc73502ea 0x9b2333c76b04c2 0x198c232426d8746 0x9cc2a544658d7e)) (q (w 0x9ce31e861b0cca 0x19c22a5c00d0031 0xca32ac655091e 0xff40ba817904b2) (w 0x13d460d417587fe 0x39c5e642598c7e 0x19962b78c2481cf 0x8e627b823915c9))) (q (q (w 0x31b226ac35309a9 0x2dba335c4ff036a 0x198c5b7466d87fe 0x28f428c83ff0626) (w 0x38a189c1bd09f2 0x13cc11f467585e6 0x5cc5dc896e847f 0x100421c83fd130a)) (q (w 0x134c27c8b6f131a 0x6f411f866d0a32 0x244456182e911f2 0x12d45b7417385f2) (w 0x113c21b466d87fe 0x2c240f2845f1092 0x10de21c843b07fa 0x18cc42487d507d5)))))) (q (q (q (q (q (w 0x11844aa80ed163e 0x14645b7845109de 0x237c15682f91222 0x21a417488f905e6) (w 0x209450b89548cef 0x734289884916ca 0x10dc33b81c50262 0xba447c88690cda)) (q (w 0x237c17c89111586 0x15ec612443785e6 0x4c421b851a8a27 0x13d435d8b6517d2) (w 0x14641ff851a8cdb 0x1a2e19987708cef 0xde234bc2ad1515 0x1ace42481cd1582))) (q (q (w 0x10dc25f8c650a3a 0x13c44348b6f0cea 0x1ade56186bb09f2 0x16bc23983b3049d) (w 0x1da4405869506c6 0xbcc46f81c10dea 0xb6c4b7834d0c66 0x2b0c10b8869163e)) (q (w 0x26341a684d3059e 0x5cc28e424f8d6e 0x12fc1d581e5003a 0x93c0de84f316de) (w 0x102c5dc424f8a12 0x1ade25f8b6e86c7 0x21a40de823f0a32 0x745eb896f05b6)))) (q (q (q (w 0x93c56182170a12 0x199c29642db869a 0x146431086d10c9a 0x3b42618461067e) (w 0x85c17982db038a 0x93e12783751586 0x146c28e84f10d6d 0x1aca16dc313086e)) (q (w 0x21a448882db038a 0xba418988f905f2 0x19b44aa86751586 0x23e4127891085b7) (w 0x1ada127c2e905f2 0x5cc28e851b09e6 0xbc40414173837a 0x26146578619128a))) (q (q (w 0x202c609896f18ae 0x93c4dc89450ed2 0x24442848955156a 0xb6c4c6835f05f2) (w 0xba447c817310d2 0x1472041c2f311be 0x1ada127ca19026a 0x5cc21b824f096a)) (q (w 0x1b400140838106 0x5ce310852c8007 0x130c2308667067e 0x7432681c501da) (w 0x275436886d505e6 0x2b0c10b85090106 0x93e4ea8bd68107 0xb6e22884b51575))))) (q (q (q (q (w 0x82207fcb8701fd 0x1aa2104c6b90b82 0x2512178c66309fe 0x43c3c743138912) (w 0x12d44eb44378232 0xd0c06a44f388a2 0x1ace17989888cdb 0x14e235bc299036d)) (q (w 0x119a360c5b503fa 0x19345ce43ad875a 0xf0403885f08dc7 0x202c3bd82848be3) (w 0x1b9e20480b68dcb 0xfa40ac82fb017d 0x2dca0acc575074a 0x14ea212c42515da))) (q (q (w 0x29cc1b7825d0802 0x128a1b7c33d1772 0x2fb43e3453b8dca 0x280c0ac806500da) (w 0x44698489119e 0x352372c02511a2 0x14ec47040d5869a 0x56432782890c6a)) (q (w 0x232424488cf0aea 0xbbc01288d1041e 0x234c37283bf14c2 0x1362000c0e30002) (w 0x446e40258b52 0x38e0758c708003 0x14ac29881f30afd 0x5662ca821281d7)))) (q (q (q (w 0x9fa107c26315f1 0xe1c0cd42138986 0xbac0004263813e 0xa2627887a884ff) (w 0x1aa2175c3a51289 0x28ea1dfc63d0cc6 0x1bc17e453b8d96 0x2fe454b46a98272)) (q (w 0x264434884170e3e 0x1ba61388b228dcb 0x151216fc2df0001 0x39400c46ed95ba) (w 0x1bc622787eb0e0a 0x126a1d6c4bf0759 0xb424846ff8232 0x15ec1d28a4914d2))) (q (q (w 0x178e2f18aa28e03 0x13b2381c5c103a5 0x13ec1c641c98392 0x12d40aa44ed8c7e) (w 0x1c3617c89828e17 0xf82388c4ed168d 0x62023c053008e 0xcf2029c1290242)) (q (w 0x7dc2b08523185a 0x4a60128b6a8243 0xe9415d800f18b9 0xfbc2288a730d3a) (w 0x4a629182350252 0x4842d6840b1905 0x18dc36d81290b7e 0x148c30182fb17ae))))))) (q (q (q (q (q (q (w 0x4a647682f90ac2 0x20cc406813f09b1 0x1dec06d84b10362 0x200c19582bf07e2) (w 0x9140f388551016 0x16fc296803b113a 0x1ae42ef88fb02da 0xbe4471831d0252)) (q (w 0x148c47686030b5e 0x2f5c47880b30ac2 0x189c47582fb1156 0x14b2094c8f90002) (w 0x130c0768667067e 0x238c195c01d038a 0x4a428486d10daa 0xbec5eb85610a46))) (q (q (w 0x4a415e8a608253 0xf14027849a8253 0x325c2cb840c878b 0x21dc3d980d316d6) (w 0x158417d844f078a 0x2aaa2cbc6370a46 0x158429185970442 0x106c34d8a908443)) (q (w 0x4a611081288b2f 0xe9453d8cab16d5 0x1a7609485610a46 0x23ac34e848911d1) (w 0x4a436388ed0442 0x8c42df412997ae 0x1440cd42218b92 0xa540ae83828d3b)))) (q (q (q (w 0xec41b1415d8856 0x15842918c8314ea 0x16fe2d685be86c7 0x31b2094c2e90251) (w 0x1b1c0b246d589fe 0xebe1d7800c8e37 0x258a38fc60b1521 0x13c41df47218106)) (q (w 0x1c7e38f82c28e53 0x2592395c59116d1 0xbcc000472d8cca 0x1884576839a8e5f) (w 0x1cde0118c848e6b 0x261a38ac2bd0e29 0x16bc2c885df02ba 0x15840e98bd70a5a))) (q (q (w 0x3b442581af0a46 0x8c38a80010bb2 0x244c4b28737128e 0x1c5617d88c482bb) (w 0x196a0aec45d02ba 0x251c4b2815d1432 0x17c1cd415d8e6e 0x325a22ec13901c6)) (q (w 0x31e4195465b89de 0x85c291856117ae 0xc1428489130c6e 0xbe438a82f302ba) (w 0x16b411885c882bb 0x15840e9852d0cf6 0x57420280230a46 0x55c4b2415d97ae))))) (q (q (q (q (w 0x8c19e815d060a 0xcae18e89e882bb 0x56a0d3c501034d 0x46400c4405869a) (w 0x277c1168a968e2b 0x1cde4e98bd6845b 0x48411885c90131 0x18dc291856106c6)) (q (w 0x1b4415e8129059e 0x241439b8bd71952 0x1cde094815d069a 0x109462e80ed1601) (w 0x1c07189a6884b 0x38e08a81a70336 0xe9a0d3c0030ba5 0xea404e808902ea))) (q (q (w 0x69c099810b0a7a 0x15842128371101e 0x18dc09482cf0a46 0x44433581ec8113) (w 0x38c212808907c6 0x74c00e86a1145a 0x18dc15e85230ac2 0x4a44828689059e)) (q (w 0x22635c86b110c2 0x24141a58bd70e5e 0x4a41a1873705ee 0x27617c810305f6) (w 0x24ec2c885590bad 0x25240f3857d0a5a 0x28943ee81c10582 0x1dc43b987771336)))) (q (q (q (w 0x22420d831d0c4e 0x1c5c2d786a30e42 0x148c2b08bd703a6 0xa541798001055a) (w 0x241416787bb12be 0x40c3448129116e 0x22617d82f9013a 0x1734071c6db17ad)) (q (w 0x44604482f90cd2 0x8b2099c2ad12b9 0x1a4424783f9082e 0x29fc337817597aa) (w 0x189c09987fd1016 0x2cc29a82f30002 0x22dc4ad809d059e 0x194c094862d05f6))) (q (q (w 0x2240ae82f9120a 0xc7439741118222 0x44617c89050222 0x4ac00d87350271) (w 0x218407684cd064a 0x70441f82b301f2 0xc3c18c8c010f2e 0x1bec17980010636)) (q (w 0x256c16780b30c6e 0x20fa0d3c30d0252 0x418d81d382a2 0x69c0e08a12845b) (w 0xbcc000831b0252 0x1174028804e834f 0x984015808f0736 0x1dc41c0819f02f2)))))) (q (q (q (q (q (w 0x2ff420381a71336 0x4ac233861d0c42 0x20fc07684cd01ce 0x158417980010636) (w 0x4a445b82cf0c6e 0xbcc116404f861a 0xa540ae804f1292 0x22dc482876d12be)) (q (w 0x23e600872e809f 0x16945dc412b81f2 0xe3449083af03da 0x4a448286370256) (w 0x7e461b86948257 0x2ae43cb846b034f 0x4a431b82f30002 0x8b62b0852302ba))) (q (q (w 0x426981a70f2d 0x8b44a482f30256 0x57431b85230ac2 0xdec3b889c31336) (w 0x13c3b6895f052a 0x1c8409488b7120a 0x40c17d80890222 0x2a42027c09d05f2)) (q (w 0x202c53f858702ea 0x18b432981330ffa 0x189c18e82cf0166 0x44617b815c8113) (w 0x1c8409485350112 0x4ae04e804f191e 0x13c0958305117d 0x1c54490412b85f6)))) (q (q (q (w 0x4ae095872e82eb 0x1e5c2db81ff1249 0x266c5128bd506ee 0x1ff440580c10b02) (w 0x2ae42cb87710ee6 0x2cc14a82c90266 0xab4329862d059e 0x69e18e815b0c4e)) (q (w 0x14b400e81c5067d 0x129c291856117ae 0x194c54886710b22 0xbcc0008627063a) (w 0x2fe410541ff8e42 0x270c60087970582 0x1ff43f887690eba 0x56c06d81a703fe))) (q (q (w 0x4156831d0c4e 0x14d4316865305e6 0x4ac09482cf0166 0x2740278c8f0e42) (w 0xaca095c2fb05f2 0x195c53e82d50182 0xab416780b30c02 0x13c09581108183)) (q (w 0x4a431681108257 0x7e42d78266834f 0x48411882330132 0xc145fb815d06c6) (w 0xb3c31b85230ac2 0xaf4334809d0252 0x26602782fb034e 0x13c04c86530221))))) (q (q (q (q (w 0x4ac127812b1952 0x12ec2648b22809f 0x39437f83968133 0x113c50c8bc1005e) (w 0x4462448900813b 0xbec31b890318f6 0x4ae02785610a46 0xbcc09580990139)) (q (w 0x38a04cc1031222 0x26433485090d12 0xbcc1b740e3809e 0xe94095c5230ada) (w 0x26433482fb034f 0x82e11a82ba83ff 0x240c02781ff0221 0xbcc2d48a3883ff))) (q (q (w 0x2ee419e8a7318ba 0xb3c31b85230ac2 0x43c490422d8252 0x1a841b1817582ea) (w 0x40c07b8bd70467 0x57402780990cd2 0x1ba204cc1ff01c6 0x13a071c09907de)) (q (w 0xb420ffc9030222 0xbcc02786030bca 0x18dc32782fb03fe 0x7fe29180990ace) (w 0x3e424084950139 0xd7c405876905aa 0x8bc22a8857133a 0x574156862d1646)))) (q (q (q (w 0x1db43dd80011222 0x26407181ff05e6 0x13c09486370206 0x33c1cb409985f2) (w 0x286464183c5192e 0xb3c31b844f1782 0x158429182fb0252 0x38e22885d0819f)) (q (w 0x125a0ffc6270e5d 0x179c05e424f8372 0x3dc62e8c1300e2 0x4a416786370a46) (w 0x6e42b3804f05f6 0x95c5514261849e 0xbcc05e827704af 0x148c2b08c5d00e2))) (q (q (w 0xbec09482cf0c6e 0x6e4130809906ea 0xd340444261849e 0x5b42ef876a84cf) (w 0x15842918c1305e6 0xaa417985e282db 0x27c05d827904aa 0x3dc0b68c5d15da)) (q (w 0xb3c31b85230ac2 0xdd402782fb0252 0x19a413081b90132 0x82e10582ec84ab) (w 0x193c2ef86db0242 0xb3c31b852d05e6 0xdd428482fb0252 0x3dc2b085230132)))))))) (q (q (q (q (q (w 0x128a130c00f009e 0xb040ae87531386 0x417682ad063a 0x18dc11a81f50576) (w 0x148c04c8129059e 0x7d60f3800f009e 0x7d411ac2f303ed 0x7d633482fb04c2)) (q (w 0x148c01282fb0469 0xcf2012c3ef0ac2 0x31740fa802515ae 0xbec09482cf0c6e) (w 0x2bfa012c5610a46 0x1a8c0ce423595da 0x247c0ae814d09fe 0x2ee44e183a30946))) (q (q (w 0x42c160825d0ea6 0x32141cc81e703ee 0xc7411a8b73134e 0x304c1798001055a) (w 0x4a41678637004a 0x2641ba810305f6 0x13c07b85610a46 0x31741d483a68217)) (q (w 0x1584085800716e6 0x4a416786370a46 0x18dc62e410b85f6 0x42a0a6c129059e) (w 0x314a085c1ff04aa 0x2cc3b48133020e 0x2ce1568633059e 0x2ee429680310049)))) (q (q (q (w 0x148c2f285e11826 0x9602780f70ac2 0x158401281a714bd 0x142417d810b0a46) (w 0x960ff8669009e 0x1fcc5ba81c31615 0x148c31b8aed0786 0x704649410b8ac2)) (q (w 0x8d63bd87690706 0x1dcc43288e710a1 0x79c54483f10696 0x1ff45c885910a5a) (w 0x2e42538a79046a 0xe41ec83db0296 0x95c08583710032 0x4ac1d183a90b7e))) (q (q (w 0x1a8434c82ad063a 0xbcc36d807b0002 0x4a41678c1302da 0x19a41ba850905f6) (w 0x3dc2b085230132 0xbec2064039809e 0x1c0fa82f307de 0xb3c31b803918ba)) (q (w 0x158429182fb0252 0xec04488508073 0x5741a682f30002 0x148c01c85cd109a) (w 0x13c17d81290a6a 0x7fc01286690132 0x98452f86e6804b 0x20740f3809f067a))))) (q (q (q (q (w 0x239c0d88a77033e 0x2bb43f0877b0eba 0x24e462e80ab000e 0x19a428482cf0c6e) (w 0x16bc2b085230252 0x189c18e804f01ee 0x254414a82f30002 0xbec01288b50132)) (q (w 0x217c17d8669034e 0x99c0ae4039804a 0x4a429a85cd109a 0x16442cb410b8cd2) (w 0x7a44cd852d0182 0x2a2c3b881e703d6 0xd2c0d482c90a9e 0x42c4a88039052a))) (q (q (w 0x4156831d0c4e 0x2534291856105e6 0xbec0948025116a 0x572012c099009e) (w 0x4a41a1834d0412 0xe62b38099009e 0x99a060c0ed105d 0x8cc36d410b8cd2)) (q (w 0x40c28480f717ae 0x13c04c866906ea 0x177c26c412b804a 0x148c07b8bd7045e) (w 0x401d808910a2 0x4a417d853505e6 0x9404c804f0cd2 0x4ac01c85670b9a)))) (q (w 0x94381815c804b 0x1c5c11940258256 0x1eec2b080f717ae 0x2641ba8103009e) (w 0x73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,905311496569012357),(2,1805979735667294212),(5,163),(6,14631403653),(8,1148541614467711169),(9,14631403655),(10,2292184663456931848695686485114912),(11,14631403667),(12,131951194325124),(14,9482761497892474323009),(17,17047003262),(18,16711999613),(19,66800826099900788803485832),(23,14765670533),(28,140204444541143),(29,4686035998006323879967),(30,886400735277397600362601693191),(31,314474552821352054828417941533),(32,108203546837467422681391177),(33,67103094448298091678449812),(34,122060220211335),(35,936859236566360199),(39,16711999584),(41,1080982120351064196),(42,6287943162679198158179760584564745),(46,1724914395572043808),(61,9482761497892609032257),(62,123709756686484),(63,1153054010859290769),(64,869289845570257029),(65,138555177050236),(69,614084757342382403376502775956),(71,11438102791830488145942),(72,918838238302544004),(76,16711999552),(77,136904633532470),(78,127008358719650),(80,4442283510990026350577335271522436),(81,1013430326641557663),(82,609136323133382041685091147919),(85,111225344864155832655675433),(86,38388006850631808145678353),(89,4828269244114166900325524046922763820886802436),(95,1044956072983822504),(96,92368976281628),(97,628946386297930151885490462885),(100,129660504112334830194294803),(101,1121518367771648162),(102,9298271534214540787908),(103,1121523315573973154),(104,123705595445384),(105,8523382168580579811460),(106,96718751479049958212427805),(107,9408979020254428274903),(108,100615985537171),(112,2535563671855190644012429787316228),(113,14698127508),(115,14765236371),(116,815243901531111464),(117,614090803742624649063888879749),(123,136905171460193),(126,309071608233921923618160052616493259210473781279735812),(127,3456759802611396243640586916833859183545827332),(129,1573027),(131,11437373169107428777991),(133,314474553042879622396837797929),(134,314473646274736963220564008998),(136,900825485100638272),(139,1153060608666992797),(142,14093884494345342033979),(144,623997044287580255077382029444),(145,8523251546600273862791),(148,16711999542),(150,1085491219013312672),(153,8782575547291691768124030245576745),(158,1153060609002799273),(159,8080394567646874599564),(160,77380661402831324217852123),(161,1035946125218472070),(162,140204712927451),(163,999920074226901139),(166,616564265785070718622662721670),(168,16980304029),(169,1157531217173840008),(170,1148541614937571521),(171,139654150996065),(172,111225787599515054718165033),(173,2576175538828136249009048058765332),(177,140204713058509),(178,1153060607929049303),(183,77380661420849021933371614),(184,1139548160853287132),(185,129757943062692),(186,8855477608954727776388),(187,2576153250165031468994611160285204),(189,140204444623073),(190,1035947774754488519),(192,4828269244114166887945519191159154856819834884),(193,123709488029855),(194,1720444884026351671),(196,9187514500331408646344),(197,74357424408490929508909190),(198,14765711517),(199,292173496603584993957834391574),(204,9408956502255955615903),(208,389300641935207681905832873525591345864708),(211,76171514195261263888064680),(216,11806353092076122742801),(217,1761413),(219,11806479192864883712017),(224,11437373174605322559519),(228,1153045214564720797),(232,1085491220019945617),(233,1139533865456238620),(234,139103322169537),(235,7261659776110605797251718872227881),(236,9445872500153832145056),(237,1153054010859307153),(238,14094508189),(239,77078356174462170967818414),(240,38387564200849226951163935),(241,100067639189659),(242,15101100189),(246,123159933714528),(247,77380661434359819607441570),(251,810742502202318980),(261,5172623583742340264764521153970311),(262,262474118076966323544475885574),(263,130302598029444),(265,1013431975908974737),(266,1035923583082487942),(268,314470925933343350887830331423),(269,1108009218089869462),(270,1711436585126035516),(272,628946084324756701702979485864),(278,623997044287580273770958979240),(279,136903896260767),(283,1315111018065862660),(284,9445746393866707402911),(286,584376010969020972419532619944),(287,1153045214363123871),(288,38388006967746290789048373),(289,1148522919883980959),(291,6198808639032118452264),(292,940931148534693700615275003949),(293,114856106887287382635020348),(294,10921269719486788083750),(295,936836143399403655),(296,77379738971042148947386528),(297,77380587593335930254500013),(300,1148541614467727495),(303,77077913330993465621053602),(305,636368282696837949030854172807),(310,132506654974153),(311,136904097587398),(312,132506655080653),(313,631425288912419899384035377314),(314,5152281742740121750094793346826382),(315,4868293345967529398097962876371080),(317,1040451924875559059),(319,1581108),(320,549711874340248885204465402004),(321,77078356160951921304895650),(322,96718751479049957876768785),(324,9408852910117939150934),(326,123709689577677),(333,4686022490505305563183),(334,869296994543485073),(337,11363757328498919055401),(346,77379554490073567854813330),(347,981885336094474395),(348,77078097834466849771413704),(349,837769598330101906),(351,1387141674136010772),(355,136905774579798),(356,96718677764131257546350633),(357,9445872513350387859624),(358,122060220809399),(364,93696104915636158239940630),(365,15101288649),(367,1499188),(370,67101286662872519467475079),(373,138551686561864),(375,426024),(376,9445881518898898518175),(383,15348127970173423058976),(384,1153045214363574432),(385,348491517859473674017431342529031705968796),(387,4575283464424686731308),(388,1117024662406365289),(389,77380661420850671200813278),(393,1135017065582436439),(394,262463237855265752723526688774),(395,11363757363134139375652),(400,16644841693),(402,8117414157133750182035),(403,11843381719552337100862),(405,11363757335096324431892),(407,5172640921854877850698436452982946),(408,86441664369572614550798343),(409,124826276857169123924820030),(411,3651220004337564696208417439096887),(416,287228385538451353318900097044),(428,14093884494344268242975),(432,1148524020670759074),(433,1135044011403042949),(435,1148522920622260386),(437,9445881521099733713007),(441,4685909879623765975069),(443,14093884496544365289527),(444,26296534901074886576562205),(447,1144037465621504158),(453,93091900318791571029073940),(455,111225344864159681416273961),(456,14094508165),(457,14899929271),(458,26643054691),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(467,7896143322784456016005),(470,123708816654469),(475,139647976980508),(479,9445881510652762874046),(482,4990047236500344320194109387374727),(483,584376010969011970168549965992),(484,126457260597382),(485,126458200121478),(488,123709488152735),(489,864795044384989340),(499,1044949476249747601),(501,292173496529775496914805170198),(502,15235530967),(504,15385147558008749203492),(505,37783470270965980770877486),(507,172884213875445638383925584918761343156265),(513,1017926227808551053),(514,314474553079606474609265123348),(518,75264155648670150727893124),(519,123709890560040),(521,7708078290576763779688409084633108),(522,14765596805),(525,11806479192865823432752),(528,19608405122490663825724948916166008870),(529,314474553079777614144354091049),(531,11437445230550093045801),(532,14093884498193834369086),(538,8892375591354986168456),(539,1135025313731870844),(546,594278926082371302174263197832),(550,886458763716739102561779728391),(556,77078356178955873983930530),(558,522459663977790119690865098897),(562,1148550411634614491),(567,936859236700815495),(568,950370033166598281),(570,14093884498192089227295),(574,124826276857168573564903465),(575,122060220711062),(578,1148536115969646727),(581,21103644608692609047026881622398394412),(584,75264524619575474135564420),(585,130568489947322884614144026),(589,1040449725516660871),(592,309519165997544756919495245870),(604,1139548160517578940),(611,6004187518583481351833409825325064),(615,1153060609606656157),(618,38387453448309597328900127),(619,1080969473349263401),(620,129757943185626),(622,14093884496543895789647),(623,93998668456996079970009126),(626,11806479192864413949969),(629,309520675531379683284700364822),(630,140202431144086),(633,15101288629),(641,1008928926910300318),(649,1121528813467656393),(650,14020088509750999482428),(656,27112816739),(659,139104932864188),(660,1108005919286091926),(667,851279296895164548),(669,9335137992517187403981),(671,8560239617486827618436),(672,140202833797270),(673,38387896201687066527186975),(674,14093884496544566927454),(675,2150128559605231334346751075393563),(676,124257968726189),(677,1080983771027751046),(678,1153060609539670164),(685,1153054010859167904),(686,77681601346915056227614860),(692,1148540514217484384),(705,139104932864148),(706,569488085552399661013181997104),(708,89767354301347138382331933),(709,1139538263436501161),(710,1720444882952609847),(711,314474553079777614144354091056),(716,1639378441399271468),(721,130307766059156),(723,139104395993257),(726,1135039063399170220),(733,33853944816841031409844268),(737,1646739),(738,9408965504507206557855),(739,131957436235950),(740,139654084812974),(741,139654017630382),(743,122609976516767),(745,8560194572693655421060),(748,9371891814639795150901),(758,9445818464106941522125),(760,64987179291709346206105745),(762,77077913376038260135559344),(764,7932955736241568268447),(767,140754468806875),(777,1139543211977179324),(778,89464680079549715785760804),(783,1130507972356915350),(789,103669226418631032005124134),(797,9298167939327006572677),(804,8560063959507563290756),(805,126457260597391),(810,14020088509750731038780),(812,1029999361982862476944028876841),(813,123710025162949),(816,1013429776953188487),(818,136905372737751),(819,5111761502976050173715964948095124),(822,11806776448033617313821),(825,945824647734861876),(826,16711122996),(827,1153045214564819104),(828,38388006895667805359087654),(830,14094540948),(832,15101173908),(837,97020983006032652906577982),(838,314470925933343354736255344681),(839,63473212966837899587181743815665393708),(842,1720444884026638398),(843,287221736446443472858439221268),(845,3121473),(846,67102725648525156399825031),(851,11806425149670295044137),(852,614076294640315697284552753297),(853,1153061708313116862),(854,108313439240333),(855,42374213577184149730500987348122329238),(857,16912916604),(859,11806479219254303629329),(862,7932955736241568268438),(864,886400735609443500039457857577),(870,141304224686144),(873,13245334269153927553118),(874,77077101530108795473338518),(879,314474553079777614144219832368),(880,3481897),(881,5172633494215527766799702256312454),(882,34894767858756870447681650797276955995298635137068),(885,1823994134176776196),(886,7748766872050815147554488925798470),(887,124826276879681621751947302),(888,1139542662221324422),(889,126035128903311657187844116),(890,12655038443398636167190),(891,3514653),(892,11843318661460032880688),(893,1396163717401862163),(894,139103322169540),(895,127008023134343),(896,75264524619583172126343336),(897,1148554810352263294),(898,139103322169477),(899,3318031),(900,3481873),(901,1148541614937563329),(902,16107708528),(903,756683909819277361),(904,631425590627289396237514752148),(907,140204713124072),(908,15089914069593136472110),(909,1139547610023682263),(910,3416349),(911,7708078258235046549356053585633300),(912,138555176222816),(913,3383583),(914,3514655),(915,3547423),(916,9445881510652964200638),(917,1148557009912037485),(918,9372067518257248059488),(919,2039860),(921,13466582570659865747462),(926,3449129),(929,3547433),(931,1108003719927357575),(932,1783483730447679532),(933,1819512527466643500),(936,14942340130748496445506),(938,126457260597415),(942,3547445),(943,2576175540341064600133235500367910),(945,3137847),(948,3547447),(949,138554573168781),(950,139104932995303),(957,3547457),(958,11474383756343523115049),(959,140754468610253),(960,3449161),(963,756685010740740136),(968,14093884498193834369118),(969,3449175),(971,11437553318590417379366),(974,9298167939327006965956),(980,119861130395734),(984,3514721),(991,3449191),(992,3481959),(997,37480722203628425615786028),(999,114855184725738376880095292),(1001,7748766872050815147554488925601854),(1002,1134992872366907445),(1005,13614165527149926465544),(1006,3481969),(1007,419247152002633912475140212974032112369668),(1010,419247152002633912475140212974033521770502),(1012,16644784332),(1013,139103322128532),(1014,136351724003460),(1018,38388006990255492161773599),(1019,37783433305389451108974621),(1021,15790975927630359339028),(1023,1040455223679312073),(1024,1148541615004549255),(1037,140204713058524),(1052,92368977051688),(1068,140204713017569),(1078,140754468872411),(1080,14093884489946423025695),(1082,9187514494832574906515),(1084,1148557009912176828),(1089,14020097521897922011165),(1091,37783433390982034291671069),(1093,140754200436951),(1099,287228385649131817761157406740),(1100,37783212016539602115731488),(1104,8043730787818724704388),(1106,314474553264218049226603929629),(1112,2150190453584585897409895756611588),(1118,14765236357),(1132,108203399286036679835312166),(1138,67),(1139,11806425149670160670752),(1145,3456759802610970310560007358970267057571020804),(1150,631424986754742959874925396127),(1169,1148554259388358860),(1172,1153045214429700129),(1173,1148557007630377119),(1175,136349240836228),(1179,1126036811544150194),(1204,421969742839352174943318742096617521856516),(1213,14765670421),(1214,8191250673024489439367),(1216,111225344855152482161532945),(1223,11806208974138932191261),(1227,1148541614803255489),(1228,140754200363223),(1229,3383607),(1230,14093884498192760234015),(1231,3416445),(1232,14056855885013754445856),(1234,139104395993248),(1236,11363487112520941248532),(1237,1153060609606951132),(1238,136354877857879),(1240,13023973324872827199510),(1241,314474553190408538990710325280),(1244,11437373172956055117855),(1245,1153061709319864540),(1246,1148539965200285846),(1247,140202162667679),(1248,2576175539735826751410799137669158),(1249,3383679),(1250,314474553190408551085539557407),(1252,2535603292889062655211326757535792),(1253,2576175539736601708340871393149008),(1254,524328),(1255,1148557009912430812),(1258,1157562001754161216),(1260,2531625),(1261,1148557009912299708),(1262,141295700901952),(1264,89464532510089730620424200),(1266,19647332212727234408218646),(1267,14698111124),(1268,11363757332347545362452),(1269,1062973770363863209),(1270,14093884491595489198127),(1271,15827743316089871400992),(1272,14130642861308592652320),(1277,9335174033410109112488),(1278,136352864411735),(1279,2629943),(1280,10469310492),(1283,112713432014996),(1284,1639378441399410732),(1286,11363464595622852853780),(1287,92368976379944),(1290,16644218932),(1291,215421213909605466986906886161),(1292,14765711508),(1293,139654620700759),(1295,139102315061396),(1296,1396163716931960851),(1298,3416373),(1299,1384502),(1302,88521222914078),(1303,1153060607929073823),(1306,3383655),(1310,1153061707440586911),(1311,15033172008),(1312,11843278096073809510408),(1313,11437553318590417354790),(1315,309520675531348156986790510623),(1316,14094508180),(1317,9150584977888808198276),(1318,126456051982423),(1319,1144031963700273247),(1322,14429167637),(1324,114852565098911131708653601),(1329,16980263117),(1330,8560329692229227577479),(1331,38385793119740276106379296),(1335,38387896201690914952200230),(1336,136353804632183),(1337,9298240004618700030148),(1339,11363716799950899028004),(1341,1139538264241840329),(1342,11437512784544503603238),(1343,14020097521899197399100),(1344,9445872500154771439775),(1345,38388006895662307465281567),(1347,11363433064927097757716),(1349,287221736446443471758726266900),(1350,9445818464106941382829),(1351,37783433354935644281241632),(1352,14020088513050138124341),(1354,38385793119740276307705888),(1355,277331515939624790701357154348),(1356,1080990367828746281),(1357,13577312602188096593959),(1360,14093884496544566927422),(1362,9445881522749001547966),(1363,14093623317),(1365,127558516768901),(1366,314474552304843223513463832608),(1368,292173496603584993958035767328),(1371,14765162629),(1373,14765670601),(1374,9371909852130196578344),(1375,1126035161940942995),(1378,93696104744499372399837215),(1380,1108009767241474203),(1381,38388006895662307666608159),(1382,14020088513050473570349),(1383,7084252354570109820981),(1384,15237582629113283747895),(1389,103367511454560235886788630),(1393,1153045213624926303),(1396,1117015317564457119),(1397,132506990731428),(1400,14094467253),(1402,14430011573),(1403,2576128491667288936085707345477676),(1405,108202919607636518030991401),(1409,2576145825245948775514051426197536),(1410,1148557009912512713),(1411,1080943079768596521),(1414,140204713124041),(1415,1139516821281816738),(1419,14093884498194169970750),(1420,6198813155830516449320),(1421,1153060609002799252),(1422,15385147558008279416877),(1424,4564012633351515192303627992744078),(1426,139654687866944),(1428,14765711561),(1430,9408965508355497582782),(1431,1117010915759415428),(1432,589388334651804284785403324724320158236678),(1433,111225344855152482161532969),(1434,108203214755541699262603271),(1435,9298163434072474353694),(1436,11437841578103627202598),(1437,389327891109150983242244042177918649106438),(1438,108312969494662),(1439,140754200477937),(1441,118207567093831),(1443,9298167939327006572692),(1444,257511175503540295367743766536),(1447,14905446628856175190060),(1448,9150553446643297149060),(1451,125732122626613408143171625),(1452,1117025213370474697),(1453,314474553190408538990576066592),(1454,1139547611097530583),(1455,2941239),(1457,8228216240753963761694),(1458,136904097587350),(1459,8228216242957416915008),(1462,108202698242201285109932073),(1463,138553096503420),(1464,126458468597862),(1469,14765711541),(1470,11806208975238309601309),(1473,119860459012136),(1474,140204444623080),(1475,11437445232199360462895),(1477,136354073288901),(1480,14020088505352482988085),(1481,981886983952621719),(1482,15938558905564990767164),(1483,8892344050210917433480),(1484,14765596853),(1485,16980385940),(1487,126457260597385),(1488,1108009217821393055),(1491,262463237744553761983627837444),(1493,74357424376962982666748038),(1494,1139547611097391305),(1495,14093884491596093440062),(1496,135805256892580),(1499,633902378470275652120437309614),(1500,136905037242564),(1501,135254360244374),(1502,14765596820),(1503,136900472389672),(1504,14765711556),(1505,1148557009912316094),(1506,1080990367829262441),(1507,9445818456959444656288),(1508,108203030288100962167349295),(1509,14429691997),(1510,14765162643),(1512,1116972981668618372),(1514,14093884498192558989367),(1515,17181909223),(1516,140754200477897),(1520,1153045214564941983),(1521,11437841578103627227174),(1522,120959769223301),(1523,9445881521099398504670),(1524,17114521759),(1525,14430052500),(1531,140204444549345),(1533,9445881514501254660255),(1537,1121531563320606945),(1540,136350113390724),(1541,140204444623049),(1542,2474746160557239841457292339200020),(1543,1117016417277452433),(1547,9408852908469007302810),(1549,1108007568553951367),(1550,11806353092075787255839),(1551,136904097587335),(1552,111225344864159680946511889),(1555,1139543212446990500),(1560,9445881507354093281437),(1564,115457101755155196991250463),(1567,115457101795695838296924199),(1568,132504910110884),(1569,1148554259522642124),(1570,70126184003803232857030790),(1572,9445818456959310471328),(1574,139104865853658),(1575,279807093712908628154984661040),(1576,139104865755357),(1578,314470925933311831188131192863),(1579,115457101755155197461012511),(1582,4990047236500344315685012201865350),(1583,419247152002633912475140212972383449022470),(1587,7084410015749225414812),(1588,1117016417612955807),(1593,7261417109033268289162141384499241),(1595,11437661439067005837365),(1596,1139547611433074913),(1597,626472924587516473402035962024),(1598,139103053348904),(1599,16979828883),(1603,4422035766125953499335997233741966),(1605,16980574429),(1606,8043730787819798544518),(1608,9076748448252361490582),(1610,89464347903048400192700433),(1611,1786053),(1612,421967749017621098016838501415330152333316),(1616,136354475868247),(1617,89464347903039054343880721),(1619,17114800369),(1626,8855473093258928529472),(1628,1139521217516265629),(1629,11806208965891655467037),(1632,14765555869),(1633,14093884491596093415511),(1634,13960290473),(1635,124258304204964),(1636,9371765736939972976680),(1639,139104932995287),(1641,139103322194135),(1642,14765736146),(1643,14765736151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4841d5800f0415 0x69c1b1822d029a 0xb3c31b82f30e2e 0x158429182fb0252) (w 0xe601c86890e06 0x113c33d840b0f39 0x14240678c9709b2 0x2641ba8103009e)) (q (w 0x2265eb85610a46 0x1032067c76d0441 0x3174003801305e6 0x4a416786370112) (w 0x2262b0852305f6 0x158429182f3019d 0x48663d8b6e819f 0x48453d826d0db5))) (q (q (w 0xbec31b852317ae 0x2641ba804f0a12 0x224179856d004a 0x1c0453940898072) (w 0xfbc1d2845118f6 0x22417d863705e6 0x24da090c5610a46 0x1724228823b0576)) (q (w 0x4a4167876d0cbe 0x4ac18989548257 0x3dc01c802505e6 0x48462e800f009e) (w 0xbec04485230ac2 0x3e31b8129059e 0x40c067867b0139 0x3dc01c809906ea)))) (q (q (q (w 0x3c5eb82fb009e 0xc40698b3c804b 0x1b6c2ef852d1772 0x11545eb83c5004a) (w 0x148c2b080f7001e 0xb3c31b80390112 0x13c28482fb0252 0x3e04c83750206)) (q (w 0x26c2012c6b103dd 0x1984646403981f2 0x34450404f8866 0x22b412388c28113) (w 0x240c191883c8133 0x5c009854a813b 0xb543b18376819f 0xd3431686110c12))) (q (q (w 0x226009808881a7 0x33a07bc5b70941 0x1ac443c8683092a 0x9ac00a41038cba) (w 0x1694144412184ca 0x1b1c44489cf03de 0x12ec26480ce8253 0x52e21980ce8257)) (q (w 0x13aa0a6c31d0809 0x194c547415d8696 0x39e26180e682db 0x2a2a0d3c34d09d5) (w 0x18520fac2ad069a 0x1c2e941ff8402 0x118c23882f3188a 0x170c1d28575001e))))) (q (q (q (q (w 0x22dc336819c8413 0x103c3b984950932 0x1344288a250026 0x225c16183ff00a2) (w 0x2fc41783e907ca 0x19418e8627055a 0x20e450780f101da 0xe94455820901b6)) (q (w 0x11a4437857505d2 0x82e2668be4833b 0x502110c3751399 0x1da4047422d8c7e) (w 0x22ac42888711016 0x22dc2d8811b022a 0x1b1c45688c5117e 0x230c36486b10d8a))) (q (q (w 0x23e07c800f1172 0x8ce1b98a1f105d 0x19743718bad02dd 0x2e0a0b7c639001e) (w 0x4c423d81650cee 0x22da11ac669011e 0x4bc42882350466 0x11dc4e681150cea)) (q (w 0x18e4327816f118a 0x11ec0288669011e 0x1f0c31487d2811f 0x13ec5c1412f9016) (w 0x8ce017878682df 0x9ba11ac40f19a9 0xf2a123c00f04a2 0x13c40a0425192fa)))) (q (q (q (w 0x40a12ac00f0c6a 0x335a12bc2c3061a 0xf0423742618256 0x2d1c22f883907fe) (w 0x118a132c3a1089e 0x1b0c28d42678c3a 0x3ce0798b1884d7 0x21bc141816302dd)) (q (w 0x38c5c1416f8c7e 0x79407683ab04db 0x9be45b81a3105e 0x118213cc3a5017d) (w 0xfa144c44f081e 0x88445642a98346 0x20bc46282a90567 0x283c41c80ed04b2))) (q (q (w 0x214422788bb0512 0x189c18e81f48513 0x30215dc0db141e 0xace15982bb0346) (w 0x225c45a81190a81 0x283c41c8627063a 0x88445688c501b6 0x3d400042b38566)) (q (w 0x22b43348099063a 0x283c51289e881eb 0x6a407a837d0ee6 0x22b41a582b3116e) (w 0x22ca159c0db0442 0x3c45c419d833a 0x231445f86d90b62 0xb4621c853a8577)))))) (q (q (q (q (q (w 0x2f0216ac6b91115 0x1ff453f84a70756 0x8844568627063a 0x1af4620875485db) (w 0xafc16181e70556 0x5dc1a182ed0eba 0x49c5dd8b6509a6 0x18e400781f51156)) (q (w 0xec4288627063a 0x22b446182d5118a 0x113c33e80db0442 0x49c0d780c0824f) (w 0x884456844f0cfa 0x10ac4f740c18e5e 0x12c40d788b30ff6 0x307c417826509a6))) (q (q (w 0x22b4507883901da 0x30445f83ef0a12 0x113c33e80f501b6 0x1bca060c8c30442) (w 0xeac23341278c4e 0x12240ce42658996 0x22d411088ad033b 0x30606088c30557)) (q (w 0x884456819d1185 0x231401d8850833b 0x306c5c184fb09fa 0xb56507844f1072) (w 0xb52176c22f1705 0x3040ce88b50c72 0x6764618221115a 0x22b40d482ed10a1)))) (q (q (q (w 0x13ec15c42d58442 0x3c5f58b830573 0xbb60ce86390182 0x3e445581a705dd) (w 0x8844568b65059a 0x3c45c8629089e 0x69c24a8b82834f 0x286406082d51186)) (q (w 0x30617688c5033a 0x2a2a0cec8c30556 0xc6c44381af0c16 0x3bc1d641a78c4e) (w 0xb5617080008557 0xcea078c0f10001 0xaf417e42e1857a 0x7de15e81f685db))) (q (q (w 0x20f1c2bd03c5 0x2bd400042f395e2 0x3a6074800085ef 0x14fa17ecb990001) (w 0x2dec0004305857a 0xc4e15e83d2861f 0x27ea18cc32f0001 0xaf4181432f857a)) (q (w 0xcee15e8c668607 0x2fa11ec2bd0479 0xaf424840bf857a 0xcde15e8336867b) (w 0x100a19fc2bd0a6d 0xaf41e34363857a 0xdc615e866686df 0x21bbc4f30001))))) (q (q (q (q (w 0xaf435440018d66 0x9e615e8278871b 0x1d2a0aec10502b9 0x1c4c084835506b6) (w 0x24e2002c0050dd6 0x764067410997b2 0x239c46041d98d9e 0x239c0938772857b)) (q (w 0x52c3ff822c86b7 0x52e27a851b178e 0x8b61f7832119ad 0x25844528c9705ed) (w 0x2362116c3ef045a 0xffc3f443a18c02 0x268444143ad892a 0x80455643af8962))) (q (q (w 0x3bc19f85308787 0xcfe22f84670c42 0xf1642c81451899 0xc262a882790611) (w 0x1c7a1e3c0ef156d 0xf4e3138a25133e 0x33a1ecc70d1219 0xf6e59484bf096a)) (q (w 0x2ca41ed85130641 0xcbc2b78c7887b7 0x1bf410d8c9687c7 0xb5c0bf8a7c8437) (w 0x7a44f0417f855a 0x441ff81548807 0x4545c9440589ea 0x63a203cac9090e)))) (q (q (q (w 0x822206c2ad0636 0x6bc41e80ed05f6 0xbec45a44259112 0x3c4a58a670402) (w 0x36c1ad4433884a 0x22d405f8209094e 0x1c5c17d895112aa 0x109421989571816)) (q (w 0xe942ba82ad1112 0xb412e81f68413 0x18645d8852b08c6 0xba4475402d8c2e) (w 0x10ce1008678884b 0x25544a48455884a 0x2e1436286d112ae 0x240c327800f1296))) (q (q (w 0x22d2237c8b505f2 0x254a22ac95308aa 0x115622a894b001e 0x1f3a23bc2f91205) (w 0x19dc3d4447b83ce 0x123e17c8952890f 0x1d9408687c10741 0xd343cb85b10923)) (q (w 0xb1c2608128892f 0x25442aa849712ae 0x252c45a820107c6 0x325c0f24129801e) (w 0x2b121f1c17b04aa 0x121a251c98f13fe 0x128c42f81bd09f2 0x5ec12a83e3107a))))))) (q (q (q (q (q (q (w 0x252c100863112ae 0x4a44aa831d001e 0x22d439782e911d6 0x129c494417b9206) (w 0x194c4e08a6714de 0xc74313817b069a 0x1cbc156812912aa 0x252c17488eb0402)) (q (w 0x4a648188b5001e 0x436100834d0219 0x194c2aa85b1084a 0x1b444aa895712a2) (w 0x240c09486c70d76 0x3c4a588b5091e 0x4a64a982fb12a6 0xeba0bdc2fb12a5))) (q (q (w 0x1bbc3b843e3834a 0x25242478903050a 0x22d410086290252 0x254c007894b02f6) (w 0x20f41b9872e890f 0x20740e581c31206 0x13844a9835f090e 0x254c21281291292)) (q (w 0x13661748952890f 0x109c0ff82371665 0x266c39e87dd0e62 0x1dc43ba87770dd6) (w 0xe0402c805701f6 0x8041a58b4913ca 0x109421582950aaa 0x254c007894b1232)))) (q (q (q (w 0x22d448181291292 0x123c084895102f6 0x255c35882c7033e 0x15e4a98955090e) (w 0x1664a98c0b1271 0x255c02b8ca712a5 0xc745584057890e 0x8041a5872f046f)) (q (w 0x22d4007894b0c62 0x240c212895302f6 0x15c0cf8953091e 0x24e42ab8b3480af) (w 0xb5c10488f30c0e 0xfc40f58671163a 0x1cbc31382ad024e 0x1dcc4cd8a35133e))) (q (q (w 0x18c410081b70ee2 0x27425884d911d6 0x3c4a58919129a 0x20f4094894912a6) (w 0x6e440e8293036a 0x6ec481817b116a 0x24e204ec05710be 0x1c5c5ec85511946)) (q (w 0x255c163873d0d62 0xa4c0d88a670eea 0x252c100831b055a 0xba439788eb001e) (w 0x67c094894912a6 0x6e440e81b5107a 0x6ec481817b116a 0x2744aa805710be))))) (q (q (q (q (w 0x2762d8838e80af 0x95a084c10912a5 0x7c2fe86af11e6 0xd0c42f80f903d2) (w 0xb5c10f84c70a72 0x1d7451a8a7d158a 0x1f843eb87690e86 0x42421080ab0772)) (q (w 0x4a44a48919129a 0x252c100863100ae 0x136447582ad001e 0x255c358865d058e) (w 0x22d44a8829512a6 0x1cac2ee41b782f6 0x424353842b061a 0x1d944cd87dd0ee2))) (q (q (w 0x16bc5528343084e 0x252c4a88295036e 0x22d40948949001e 0xb1c26c88eb02f6) (w 0x4264a989570d62 0x255c084856f0e2d 0xcbc237410992a6 0x42424b89510ade)) (q (w 0x252c26c88eb0402 0x5ec45a8953001e 0x19441b583a08213 0x1ff453e86710686) (w 0x1d4c3ae899b146a 0x6de318831d0c4e 0x1154163856f08dd 0x4a44a4810912aa)))) (q (q (q (w 0x7fa104c95302f6 0x1d8439d84c700aa 0x22d4100863100ae 0x254c007894b02f6) (w 0x16cc1f9421f92a2 0x143c5c88671071e 0xb2447383490a1a 0x266c4cf87dd0ee2)) (q (w 0xc7431387610eca 0x239c3038a5884af 0x1b8451a8777089a 0x15447984c70e72) (w 0x29dc15180db0042 0x2534512899f13d2 0x18c418e862700ae 0x254412b82ad0402))) (q (q (w 0x22d408489550412 0x252c094894902f6 0x8648c8953001e 0x3143a883f30925) (w 0x1d742d98593018e 0xe3c2ee8005169e 0x7c01b81e913d2 0x36c286850b0a1e)) (q (w 0x87c47384c703fe 0x843b9873b0fb2 0x95c53e8b8705ae 0xab41048951052a) (w 0x24644a686310402 0x22d44a9800f1296 0xc74094894902f6 0x254c212810912aa)))))) (q (q (q (q (q (w 0xcbc22a8954800b 0x254402c846f12ae 0x142a885550aae 0x25244a9800f1296) (w 0x1cbc0bd88b50252 0x1244213400592a6 0x1423b401f8402 0x54c176400592a6)) (q (w 0x262414b83f68043 0x254c4b688f71046 0x80454a403792ee 0x211c2c481fe80af) (w 0x23dc4608983121e 0x67c13f81e712da 0x102c09c80010a62 0xbf407884cb0992))) (q (q (w 0x15d4662862105be 0x14422880890ae2 0xfa42b1844f0796 0x2c23883a507c2) (w 0xdc01140598b86 0x6ec1c285030d56 0x239401082ed0442 0x8622d8139089e)) (q (w 0xf6401082e3121d 0x1dcc1f889888043 0xbb416e834306fa 0x2e401083750faa) (w 0x7dc11885490b8e 0x4e4298819f03ce 0x132c26484bf0816 0x188c30c84a708b6)))) (q (q (q (w 0xe9c1d985710aea 0xf2c0268051008e 0xf841f48563089e 0xd8c0058471074a) (w 0x170c228808900b2 0x163a010ccc50c42 0x260c4c4898b160e 0xd9c13b896d1182)) (q (w 0x14416e81350686 0xbb41ba87d50796 0xb8c01b40b986ea 0x265c05b898b006f) (w 0x23da062c8e5039e 0x1d74063c2e313d2 0x2584258821d0ffa 0x211c4c48329018a))) (q (q (w 0x2e41ec88c1121e 0x36c2c885a90b4a 0x845de836f1982 0x11c026805906c6) (w 0x158c1d980890796 0xfa41f085750ae2 0x188c30c83a5198a 0x11c422784510c42)) (q (w 0x1f92010c5c30016 0x17542ee85b5051e 0x1ff43fc875d0fba 0x189c4bb88e5043a) (w 0x1ef43038b6c808f 0x23dc15681270fee 0xd6a02cc4b10652 0xb8c48780b9835e))))) (q (q (q (q (w 0x164429881e700b2 0x260c19484b1008e 0x26244b0884712da 0x15d42b880351182) (w 0x36c07783050736 0x13c20e8621074a 0x170c228800b0042 0x3161ff84d080b3)) (q (w 0x136c084c9ef0ff5 0xca46048867034a 0x2f241f941298962 0x49c3fb87bd0c0e) (w 0x12c419488f7055a 0x12c419480b882a7 0x79c17181528173 0x243c2c883bb0a62))) (q (q (w 0x158c4b6804700b2 0x260c19484b10172 0x23044c48961108e 0xe9413c85750ae2) (w 0x1420e862111ca 0xd45de80db089e 0x13c06284150736 0x2c2e184510042)) (q (w 0x2d6420085ac808f 0x331c17d89eb03e2 0x842288621074a 0x3b45038088809f) (w 0x13c2e18451008e 0xc141ff800c808f 0x13c023855104f2 0x11e0108451074a)))) (q (q (q (w 0x1f7a027c3ff0111 0x7a40f5860f0d82 0x49a02cc2bf0586 0x2220a9c3290962) (w 0x18841d289eb0802 0x5ee01085c308a2 0x18841828a7b0019 0x100419f84b88413)) (q (w 0x114430e80890256 0xe9402382090ae2 0x5ec2e184510042 0x11c02782fc808f) (w 0x862e184510042 0x2aec16d84bf019d 0x13401340478042 0x158c532402787c2))) (q (q (w 0x4ac24a80c4809f 0x4641e0847f07c2 0x9044c5417b80ca 0x260c4b689890282) (w 0xbec48786dd144e 0x314066849505ea 0x15e42c58cc507fe 0x5ec032804f05e6)) (q (w 0xe442e18019008e 0xe9401081dd1576 0x262c52783e2818b 0x2584423898910ce) (w 0xbfa104cbd90282 0x219c0a981a509b6 0x8764b088471312 0x24142aa815316ad)))))))) (q (q (q (q (q (q (q (w 0x238c41a8911120e 0xba403d83d9115a 0x654104821d05f2 0x147c00280db026a) (w 0x29cc06684950932 0x144026812b019e 0x292417983b307ba 0x5ec032804f094e)) (q (w 0xe442e18019008e 0x107406283a503ba 0x1460108abb07fe 0x243c0e582e50439) (w 0x262424c80b90252 0x4ac22480cf075a 0x25841ff841d094e 0x15d446088471306))) (q (q (w 0x36c179805107ca 0x5ec00280651492 0xe442e18019008e 0xe9401081dd1576) (w 0x11ac2884051818a 0x1eb421881ad05ae 0xab410088230ec2 0x6ec47b802702a6)) (q (w 0x19425380db05c6 0x208c0e58026819b 0x243c066821d0862 0x230409589890172) (w 0x260c4b68847135a 0x1441f4857512c2 0x13c0bd8005018a 0x170c00c8065008e)))) (q (q (q (w 0xe440ee83a505e6 0x2aec2538a4901b6 0x1941cc40278042 0xcf2028c3e907be) (w 0x24bc1ce83e500e6 0xbcc2e1800b0732 0x15c40108391074a 0x8045654073804e)) (q (w 0x215c4888907120a 0x8c03d88ad11c6 0x17a409a853304a2 0xba417d802d0c9e) (w 0x77417982f91816 0x1254027843f1492 0xffc00984bb0932 0x2c2e1839100a2))) (q (q (w 0xf941e080211576 0xe94013857100ca 0x4d4128821c805b 0xf04016800501b6) (w 0xf9424a84990976 0x1cc0328013009e 0x129c52481dd05e6 0x10fc55d83ff083a)) (q (w 0x841c8857100a2 0x9c00583a50b86 0x114c22880888043 0xb618e835a804f) (w 0xc62027cc4304d5 0xd0c1b4837d0636 0x22b40d7886f1786 0xbba028c8c10442))))) (q (q (q (q (w 0x144664837d0636 0x14611088ad035e 0x2f0c1a18b7d05a9 0x23141b982d480cb) (w 0x230411088ad00ca 0xeec1de8b3a80cb 0x34c40584730e4e 0x18bc2d88c390dea)) (q (w 0x2312039c34b020a 0x1d2c3838073161a 0xc7c14c828b1166 0x263c60e84890622) (w 0x214426d80651156 0x6bc00788b91176 0x1964608221115a 0x1182039c1bf0a2d))) (q (q (w 0x31f40b74089804e 0x47c63e82328173 0x18e42278483024a 0x31f466a40c59182) (w 0x1202066c44f09fa 0x113c06280cd011e 0x2302047c8c10c72 0xdcc41740c5999e)) (q (w 0x88445680f301d2 0x34e4f88c56819b 0x31425388bf0856 0x6a427080cd1432) (w 0x884456800f1172 0x22cc04788511182 0x113c41c87ea818b 0x2e415c826081d3)))) (q (q (q (w 0x22dc06280b9918a 0x230431c800f01d2 0x230431c8b04818b 0x23140668a4881d3) (w 0x3141ed88b701d2 0x3160478851089e 0x3c2066cc7d1651 0x282450c87cd0e32)) (q (w 0xa4428885d5094e 0x54215837d0516 0x22cc33488bb0352 0x16c40668bc506a6) (w 0x201c3ee880b0ef6 0x22fc62b88090f62 0x306c269800f1172 0x22b42278639018a))) (q (q (w 0x23c42888c10442 0x22dc38d8234802b 0x333c460844f002a 0x3c06680b91182) (w 0x22aa00ac8c10c72 0x120408a83930512 0x22dc4618639089e 0x23e46080150182)) (q (w 0x113c04784ef0469 0x230400a80c1116e 0x22ac12082ee802b 0x22b400788b905d2) (w 0x2302047c8c10442 0x1b445f040b985d2 0x23c45f840f1182 0x231435d8be0811f)))))) (q (q (q (q (q (w 0x23e20788c1011e 0x23c04186c7145d 0x414206408f9182 0x20bc5df80c18696) (w 0x22b40cf82ef038a 0x5445a862f0442 0x2144460800f1172 0x10ec13640c5811e)) (q (w 0xdf438780f50132 0x202c3bd835309aa 0x230c00a88b508ea 0x22fc1378221115a) (w 0x1aec36882bb118a 0x31428b85190d8e 0x23042848221115a 0x17204cc08f10a2))) (q (q (w 0x22aa02ec47506a6 0x22b439782e902ba 0x5445a862f0442 0x68c460800f1172) (w 0x88445684c3105e 0x214404c84c11186 0x31f40f7408f811e 0x674358886f0c6a)) (q (w 0x266460808f116e 0x192062c6c5167d 0x2ebc405877b00a2 0x67445a800f1172) (w 0x22dc00a8abd118a 0x26405c8cc9011e 0x1464608221115a 0x22fc062832f0e5d)))) (q (q (q (w 0x22dc0ce805100cb 0xb2a028c8c1011e 0x31626680998d8a 0x31544598cb910a1) (w 0x153435888c50912 0x22e443780ed05de 0x22ac26688ad001e 0x14441780c5117e)) (q (w 0x22d404788b7033a 0x3164608221002a 0x117a012c6350049 0x15d41d282d5060a) (w 0x31424488b30416 0x674028882f099a 0x22d4460808f116e 0x122445b4051802a))) (q (q (w 0xab42fe82c2811f 0x1cbc06d830d0082 0x20142c185270f7e 0x4bc5d788b70eba) (w 0x22b44628cc90912 0x2f1402884d30442 0x8445983b50b9a 0x3c45c8015116a)) (q (w 0x31605c88ab1182 0x149c27c80ed0605 0x1ac431a800f0b06 0x884062872f011e) (w 0x22cc2e680511182 0x2e400a88b50042 0x2cc2032c8c100ca 0x202c10387690df6))))) (q (q (q (q (w 0xc741568bd514de 0x1cbc4558cc90c4e 0x22bc462865305d2 0x884456800f1172) (w 0x134c00a88b51182 0x5603288c300a2 0x325c23382b3177d 0x13e42788851081e)) (q (w 0x22dc4618051002a 0x564608065033a 0x472028c35113d9 0x19654b85bb082e) (w 0x2dc2047c00f0311 0x8f205cc7e9001e 0x186c30e865f192e 0x13042cd861302e2))) (q (q (w 0x314367813c818b 0x13bc3f440c58982 0x1a0c32f81d8819b 0x130406281cf0d9e) (w 0x1fac07280a081d3 0x2440678027053a 0x14741e3877f088e 0x3a41968335161e)) (q (w 0x31400581cf0982 0x28613f80210d9e 0x2692062c5a5019d 0x1b2c58d40e9837a) (w 0x4d41e68ca10982 0x3ce1e68ca1134a 0xc1a07ac2e711ed 0x14405889a907f6)))) (q (q (q (w 0x28943848c4f06b2 0x13a4217805b1386 0x1dc43b9877706a6 0x73415e88671046) (w 0x5414a819f037a 0x16c43998598823b 0x30842ee8a9b00f2 0x1f744d482230162)) (q (w 0x1ddc512873d0e12 0x16c15e87730eea 0xa5418d81ab085e 0x138c3494079802a) (w 0xc1c3e585fb068e 0x176c2dc85b718be 0x270c14a831b0bba 0x26a43bb87dd0ee2))) (q (q (w 0x1a4a08fc773144a 0x317c10685fb068e 0x88c26980510dda 0x10741e783d50a2e) (w 0x270c51a82950636 0x26a43ba873d0ee2 0x5aa028c773144a 0x177408f83f907f6)) (q (w 0x1ddc38e87dd00a2 0x25dc49682bd0ee6 0xc6c08e8015052a 0x652092c3cd1942) (w 0xfec63481690276 0x177408f83f507f2 0x1ddc028871d0fba 0x32844bb892d0ee6))))))) (q (q (q (q (q (q (w 0x14614a831b079a 0x127c2bf8c97017d 0x2c840c9819b0246 0x27c028837b0686) (w 0x208c09281a310ce 0x262c50d811d00f2 0x541848295078a 0x24bc18d803501ea)) (q (w 0x3b407287ed108e 0x260c33480db01de 0x243c26082df01e6 0xf3465088f705c6) (w 0xd61e68ca11736 0x1fac34084510fd1 0x1a12028c3cd1942 0x303c048820f0cbe))) (q (q (w 0x1e605d80b50876 0x24631981a30181 0x2d63b885fb15a1 0x63c1be81f508d6) (w 0x2fe156834d0c66 0x1924634843b049d 0x8a4113829f04ea 0x17c04f82ed00f2)) (q (w 0x302405f81ab1046 0xc6c0488867037a 0x3b40728847125e 0x262c02880db142a) (w 0x28448783c7078a 0x32842608035059e 0xc4c3414035879a 0x29f2028c65d176e)))) (q (q (q (w 0x18b44cd89c3187e 0xd44a940bf86ba 0x3d61f7844681e7 0x2a8208ec0650d1d) (w 0x16c451a89c30742 0x4965538670823f 0x7ac02c88b10079 0x181430782af0562)) (q (w 0xf62ab82c3057e 0x211c25383290ce1 0x114c07280e708c2 0x308441140598c4e) (w 0x4a60e781cd121e 0x164097c2df11ed 0x17c00a892f15f6 0x3c202cc06700de))) (q (q (w 0x4e442380db0716 0xdc4e6405f81a2 0x1644118c21121e 0x11cc07c812900be) (w 0x10430785fd0c1a 0x267c3c987bf0fba 0x200c40288070eba 0x262432987911016)) (q (w 0x24b41da8553006a 0x262c4b685b11436 0x130404c403792a6 0x169c00a4041842e) (w 0x133c17040418082 0x8c411d8103019e 0x3c0ef8bc305e2 0x16635886350cba))))) (q (q (q (q (w 0x50202fc42f1301 0x26631f825f077e 0x250a081cb5f16d9 0x46449741298042) (w 0x47c3eb413b821e 0x16c41a68201071e 0x14240108ca0827b 0x5be010894682d3)) (q (w 0x59a031c0630029 0xeba0b8c6f702fe 0x2a4040417b89c2 0x43c43a40818462) (w 0x36c01e40a9801e 0x267c09289e8821f 0x23a2092c627144a 0x1224002417f8042))) (q (q (w 0x2e614680b88313 0x5c20c7c5770029 0x5c63a9875b1336 0x4a0c9c6cd10d9) (w 0x272a0cac4c90976 0x25b20cec593095a 0x13ec06741ad8aa6 0x72e0058396837f)) (q (w 0x26a0ecc6bb04a9 0x189c18b409b801e 0x77e31f82b883bb 0x11620f7c00f0615) (w 0xf6c12342098cba 0x5d600581748417 0x202106c5810b75 0x189c19b4007800e)))) (q (q (q (w 0x3de2dc80f68103 0x26210ec31d07a5 0xc740ad409986c2 0x70e0e1845c82b7) (w 0x57210fc6290dd9 0x9a4090415d8c66 0x31e17c80c68243 0x104a113c1eb1931)) (q (w 0xbec00a42298c4e 0x8ce14f80148463 0x5211ac2a10029 0x159400a423b8ae6) (w 0x91e2b58014847b 0x52128c2a50029 0x1ac00a406f80de 0x1a6034801480d7))) (q (q (w 0x52030c0610029 0x7c400a425585ce 0x7ce0f9801483e3 0x85200ac22b0029) (w 0x85c0fb4215842e 0x8ae10b82a683ef 0x1d212bc2170afd 0x85c1764075842e)) (q (w 0x97e2c086e4842f 0x14ac297825d03ed 0x9a6010890084bb 0x1cba135c231125d) (w 0x24bc1ce81cb04ba 0x64497856f04d6 0x3c17c89068397 0x1874325840684bb)))))) (q (q (q (q (q (w 0x1abc0cd81970c36 0x45431f85010daa 0x27fc60e41b5836a 0x9ae1a58295084e) (w 0x104412d802903ed 0x10e42ce80298a62 0x134c1d9821e84b7 0x67c0ae8a2c84db)) (q (w 0x9be1a5869682bb 0x1c8432e86b1099d 0x109c4cd87710592 0x1cbc13ac00f12b2) (w 0x8c417488ed0696 0x77c17c890503da 0x9de4df8861001e 0x9de13b8ca712bd))) (q (q (w 0x2b1413cc9ff0591 0x1dc416442898696 0xb5c430899b0696 0xa2e15680f9022a) (w 0x6d41a18279084d 0x804397828910c2 0x329c4af82f9120a 0x256417488ed0c62)) (q (w 0x25843588963001e 0x7be28081ee836b 0x21841a5827503d9 0x8c40da872f03de) (w 0x329c4af82e911da 0x3c0ef82770c3a 0x6d64b082f9120a 0x121400184570395)))) (q (q (q (w 0xa244308a2d137e 0x258c31882010516 0x329c35888ed12be 0x18d45ec872f05d2) (w 0xbe4482800f12b2 0x25840da823112c2 0xb5c2368b6c8007 0x804317899b146a)) (q (w 0xb044ec81fe836b 0x13342d189ce83db 0x9d607687210e2e 0x16bc3e7899f0cb1) (w 0x15a453b86a503ce 0x99c25384cb036e 0xab418e862708ce 0xd1411341b78402))) (q (q (w 0x218464b81b684cf 0xba447682010512 0x38c31786350e5e 0x252413a855101da) (w 0x257c00789590006 0x63c17c8905194e 0xe7c23d41b792c2 0x1e0439e83d7192a)) (q (w 0x19340db427780b6 0xdc40b941b792c2 0x154111417388c2 0x1ef439c876907e2) (w 0x18bc5b681b50f86 0x88a02ac201055a 0x16443a189c907aa 0x147c338852d0ffa))))) (q (q (q (q (w 0x5cc25380550c0e 0x189c33480ed076a 0x7b202ac2010aae 0x57414a805503ce) (w 0x8c4476895f055a 0xba45c28627063a 0x24ec13a81b70e5e 0x252417c89050042)) (q (w 0x258400789590006 0x193c00e89048007 0x252202ac2f90e2e 0x57631a863f1942) (w 0xf340ae805512c1 0x18d402a415d8006 0x5ce010893a80ab 0x13b464b415d82ba))) (q (q (w 0x6de06e80e0836b 0x25840f6c2e911d9 0x2d1c326814084eb 0x19a40138635001e) (w 0x2e1c13381fe804f 0x266c37082d31442 0xab431887530eb2 0x15a401341418402)) (q (w 0x2cc3fe87cf0756 0x36c06f80dd03ce 0x5044f48a770546 0xa244308be91292) (w 0xc6c4ad856f12be 0x18c417c8905107e 0x256413a8201055a 0x5743138961001e)))) (q (q (q (w 0x1df421340278006 0xde443080590686 0xc6c4af82951292 0x984482800f12b2) (w 0x1c843588ca70bfe 0x258417c8275004e 0x9e001883f02ba 0x9c0aec72f12c1)) (q (w 0x1ff428a8b6c804f 0x7fe3a9875d146a 0x16bc3078b391659 0x266c51a8afb16da) (w 0x152133c2010c62 0x9c0018961031e 0x9e1d882f68007 0x8f429181f31555))) (q (q (w 0x8f6325819a80ab 0x40c213427588fe 0x30e06181f68207 0x9e648282f912c1) (w 0xa2e1d185710869 0x270c5d78b430665 0xa3e0928760851b 0x3c4ac85570461)) (q (w 0x17ba0b9c96102e6 0x166c3708c27049a 0x16bc3b2851f0ade 0x1cbc00f84270206) (w 0xd3449d8949076a 0x80413c800312ca 0x256436282e911da 0x88a126cccf001e))))))))) (q (q (q (q (q (q (q (q (w 0x4f408f83d50e72 0x7b414a834d0402 0x8449d824d12be 0x2594007895904f2) (w 0x25844b181730006 0xba44b0411f947e 0x9241fc8064827b 0x202c32a87711522)) (q (w 0x29bc4e0899b0ffa 0x189c15684270266 0x16f42d8815d063a 0x23b41a68201021a) (w 0x47c3298a3f027a 0x9e44ad891d02e6 0x258400789590c52 0x2eaa001c00312ca))) (q (q (w 0x1245dd4065889e 0x18e4007844f1756 0x47e1ba82168093 0x2c5a09ec5530ebd) (w 0x125a0aec3510b7a 0x26ea0b9c5550402 0x82409584fb018a 0x4c00b81ca818b)) (q (w 0x131425b800d801a 0x8ac2f940179036 0x7da104c5cb04a6 0x8d42fb40318062) (w 0x62a115c23b0b3e 0x62e31f84f504b2 0x1884046825b0455 0x167422f841101e2)))) (q (q (q (w 0xaac03f8c970d02 0x2362ad81c50872 0x9ca115c55f0bd9 0x8d62e085f5151a) (w 0x1ca404c8365000d 0x10140ba80cf088e 0x1e27a800b0022 0x32008c729019d)) (q (w 0x3204cc40503be 0x12d400640cf8ab6 0x9260e7855b0a32 0x33a126c23f0019) (w 0x1ac0e540cf8602 0x1684006406380c6 0x8a606d822880d7 0x2f9c11a84390019))) (q (q (w 0x8d623286bf09ea 0x11fc30e83b304cd 0x852129c63f0902 0x52c003421584fa) (w 0x1aba003c6c3039e 0x239c353819f0686 0x187c02582148297 0x12e089819b11fa)) (q (w 0xa8a10ac2c905bd 0x8ac0064259855a 0x4ce18e81328457 0x170435f84650455) (w 0x18403480188457 0x18625d800c8033 0x1a6325869d0791 0x8d212dc05502e9))))) (q (q (q (q (w 0x5d2123c00b048e 0x3bc0e542678366 0x113c078867c84e7 0xc6c0e9896284f3) (w 0xc7456741d3863a 0x276215809c84fb 0x18fc14181631245 0x9c43f441638016)) (q (w 0xa461d58ae88507 0x283411d81e7184d 0x23dc06a8773144a 0xa4460d8a4b0c2e) (w 0x113c18d80e50396 0x117c06d837310ce 0x262c227802f08c2 0x6d214ec84702c6))) (q (q (w 0x113c22f802f0276 0x1a2a14fc98b036b 0x23dc1d980d5069a 0xa4418d839308fe) (w 0x3940e586ff12da 0xdcc4338b2f089e 0xa7c017846108be 0x113c423829d1306)) (q (w 0x4a60d681288523 0x113c07286ff0395 0xbc2308129053f 0x113c148829d1306) (w 0x1aa148c151094e 0x2c4e7802509f6 0x1442d5833a80d7 0x944ed86b1037e)))) (q (q (q (w 0x2c31c800f139e 0x2d40fa402580d6 0xa42028c31b01aa 0x634423406b8462) (w 0x26240fac4b1016b 0x1ae118806b094e 0x6fa148c0ed1081 0x3b4414429d994e)) (q (w 0xa741db803b0b9e 0x32c5e08a190756 0x129c25880b50016 0xe3c2d987ca816b) (w 0x28943ee8a870bba 0x10ac47387730eee 0x155c0d7831b052a 0xa961008a668543))) (q (q (w 0x173c166805711ed 0x58c4c5837310ce 0x113c49682a11306 0xc6c0108943035e) (w 0x25b44c48151108e 0x36c14f84af0952 0x1184017884708be 0x1ac253844f02a2)) (q (w 0x218a02bc0b51312 0x944b883730b9e 0x2f0450c829102a2 0x2c00783750196) (w 0x2d44b784a70523 0x14aa153c057001e 0x26ac30d8c270062 0x2192018c56f0b36)))))) (q (q (q (q (q (w 0xa8417542af8b9e 0x21245e084af0952 0x2f2c2538931130a 0xa841d289468563) (w 0x261c25784a91782 0xace253884b126a 0x20a424684af0541 0x7842e78c9710ba)) (q (w 0x23945e080cb052a 0x18e408c8bbb0782 0xbc50c80e50396 0x78600584a7089e) (w 0x7844228373055d 0x9415980cb1782 0xac400584a706ea 0x2d40358a551796))) (q (q (w 0x2662035c2a700ae 0x15bc2e7807b80f6 0x2c66780cb1782 0x1ac02b84a71796) (w 0xc6362803080af 0xd344cd8c770519 0x2d60b981ec80d7 0x21520f0c43b0019)) (q (w 0xa5421186df06a6 0x18c4100828883db 0x15bc5ae807a8513 0x68c1a98b0312be) (w 0x173c14e886112ca 0x20fc00789590756 0x2f0411884d303a6 0x20ca03dc00b0196)))) (q (q (q (w 0x335a0e9c84502e6 0x196c5e0428d8e36 0x2c153c0cb0543 0x2c153807a855f) (w 0x1ee02b84a71796 0x1c1432380530435 0x2f4042800c80a7 0x6600c81c7181e)) (q (w 0x1b2c16881650019 0x13bc365808c810b 0x334a042c085019a 0x1e4411408d89de) (w 0xdec610819f050e 0x16c43b887d706fa 0x4a41a6806b0c96 0x1bfc47b847f12da))) (q (q (w 0x1c144a18119008a 0x113c1ed86f10726 0x21404689830636 0x2f2c2538045908e) (w 0x1e602b807b12c2 0xcc434a841901c1 0x1dc439189c3030e 0x2df406e80df02be)) (q (w 0x219c0d1835302ee 0x15c4b084d309ee 0x12cc313831b12ee 0x2f2c42380791312) (w 0x110c411408d80f6 0xfc0cf81ab0a2e 0x129c046839311ee 0x262402b896112ee))))) (q (q (q (q (w 0x1ec5e5884700f2 0x8b431480b8811b 0x13dc066886706a6 0x2e622784d309de) (w 0x146447b819f007d 0x23436c80b90726 0x129c34480791312 0x2f2c423897706ea)) (q (w 0x1e602b807b12c2 0x262c2a083c70275 0x15c03d896100f2 0xd0c00f4057894e) (w 0x88448740798b62 0x1a2046c05700f7 0x173c5a8898b00f2 0x4a44b6892b0376))) (q (q (w 0x8417188f71306 0x138410c40698756 0x262c4ee80c480f3 0x23dc034886700f2) (w 0x117c14f896d05c6 0x129c2278461005e 0x260c4c48057121e 0xbe4b0808d0016)) (q (w 0x26ac30e865f19a9 0x262401786cd094e 0x129c4b081f500ae 0x260c07b8afa805f) (w 0x1b5c1d983570cde 0x1ff428c847f084e 0x1d74150899b146a 0x23dc32989e90ea6)))) (q (q (q (w 0x25b4171898b0aae 0x3bc14f813b0132 0x73c47284a701b6 0x12ac194808d0c4e) (w 0x7544c483db1286 0xbe0178057121e 0x1182034c6d7019d 0xbe253844f005e)) (q (w 0xbe0178bcb108d 0x1e4486408d8462 0x173c64b88570326 0x9448982e911c6) (w 0x12c448880cb1782 0x241412e84a7106a 0x23401782f900ae 0x96253818d0016))) (q (q (w 0xbc01284a7055d 0xbe2e78866804b 0x15e26584bd0019 0x2d6a046cc8b02c5) (w 0xa0205ec31d0c4e 0x2c13d40cb8016 0x3860058242819f 0x70a07bc00b0be1)) (q (w 0x2c06241298016 0x2e0058234818b 0x16c410087db0155 0x4ac66a415f8ab2) (w 0x117a0b1c44f0a52 0x113c23f812b0b9e 0x11e411e4165822a 0x16c400f834302ca))))))) (q (q (q (q (q (q (w 0x6ec0b1864312da 0x250c4c18559022a 0x5de06781ca82cb 0x12040958505078e) (w 0x61e321844f0936 0x61c0d280390a21 0x13841af807912da 0x10ac012816510ce)) (q (w 0x260c4b086891286 0x59617188f68073 0x277406240398072 0x19a44e680391316) (w 0x4ea01cc90f108e 0x113c03281df0c76 0xa7c38840c58c7e 0x31402a81878276))) (q (q (w 0x122c47b41c3889e 0x6742a2842909ba 0x24b44bb896d05c6 0x67632989430856) (w 0x31c0e3c0db168d 0x4540ce86430a52 0x1ff43ae83290c4e 0x211c44187f11386)) (q (w 0x67622789611312 0x6720bdc1a502f5 0x1fe43ee81590ab2 0x26240bd88671106) (w 0x211c4b089430856 0x36c269810882f7 0x77c0628b471836 0x18fc4c48329004a)))) (q (q (q (w 0x2fa443381a5089e 0x61a062c84712c2 0x10ac22780c50366 0x5ec4c5894312c2) (w 0x243c4c18039139a 0x1dc406a40398042 0xc6c12a88f700d6 0x6d2035c1ad12da)) (q (w 0x1ac4c580c58256 0x4264c189611286 0x3ec06f8657174d 0x9bc44382070242) (w 0x6bc1a584a307d6 0x18c415686270636 0x4845f488668243 0x24b44bb80251132))) (q (q (w 0x6b44b68847035e 0x23da090c9890c4e 0x424090817b84aa 0xe4423806b1316) (w 0x1ae4b089831286 0xe4c433826b11ed 0x14444c584d317d2 0x1de43ee87b1013a)) (q (w 0x1ac14a83830eee 0x6bc012896d035a 0x10ac01c88470636 0x1ae4b089831286) (w 0x219c4c4811502c5 0x6bc4bb8373007e 0x1bfc0e141098c86 0x4244c580c5089e))))) (q (q (q (q (w 0x1ac4b08039108e 0x134c13340c582f6 0xe0c3bc87b10a22 0x10ac03580c5052a) (w 0x6bc4c180251286 0x258401c88470636 0x28d40eb40398042 0x19c41af87f110ce)) (q (w 0x16c432988f7003e 0x25b404c898b05c6 0x7544c48627004a 0x5d2035c9430ab2) (w 0x36c0d98681019a 0x1d740b2832913d2 0x262c32986710ffa 0xca44e6806b000e))) (q (q (w 0x243c0ea89890c4e 0x112003c983004a 0x260c12089890982 0xfac433406b8072) (w 0xc6c2a08be901f2 0x25b43188007055a 0xe4003806b1316 0x1ae0bd896d108e)) (q (w 0x219c4c481a30179 0x113c37f8ba10de2 0x26647b8643004a 0x2644c584f504b5) (w 0xe40358255000e 0xe4003811f108e 0x14c4c4406b908e 0xe400383930172)))) (q (q (q (w 0xe2003c06b108e 0x14e035811b0a82 0xf6c02980071315 0xf3c28840078072) (w 0x8042a186070206 0x1d9c3d884e10aae 0x1fa201cc35f084e 0x113c003819314c6)) (q (w 0x4e45cf8b5080a7 0x27a406d81b30cfa 0x267443381150376 0x1ff43f8875d1386) (w 0x14c4c483291106 0x25844878847089e 0x5c4063405391ee 0x18c40128b4701b6))) (q (q (w 0xca40ef844f12da 0x694003808d1312 0x211c4b08be910ce 0x25b4487807b0402) (w 0x14e029898b11ee 0x1bfc14181b302ed 0x1ee003806b889e 0x14e48782e300a6)) (q (w 0x243c02981cf00d1 0xfb46134053800e 0x14415f84d303ce 0x3543b98a25035e) (w 0x37c4b440698636 0x1a204cc2ad01ba 0x81c4cd80990476 0xd3406a8a670ee2)))))) (q (q (q (q (q (w 0x11a4046898b06e6 0xab418d8007125a 0x1a642381af0c62 0x37c32b8b1d174d) (w 0x40407d82050ee6 0x128c4c7826f110e 0x2fa4433834b07d6 0x94313803f1316)) (q (w 0xab418d892d12ee 0x262a05cc1af0c62 0x26240468069054a 0xab418d80070172) (w 0x1a60298847035e 0x5c26080451315 0x2641954017800e 0x1ff410387690eba))) (q (q (w 0xfc53f89c10346 0x18c4156831b069a 0x62c4c540458c4e 0x113c00b8989008a) (w 0x24b44bb802508d2 0x1a44b08053108e 0xdcc017404592da 0x2340ca898b08be)) (q (w 0x113c4238053000e 0x17e40dc8c86805f 0x10b429483431046 0x18a41d78867114a) (w 0x211c0d7894306e6 0x2eec026874700a6 0x113c017898909a6 0x50c1c986470236)))) (q (q (q (w 0x1364b6804511ee 0x144465d841f0a8d 0x1ec43b9834f02ce 0x1fec0a981a70dee) (w 0x9540e381af0636 0x77c491886707ea 0x2624026898b17d2 0x50c1c984d3005e)) (q (w 0x24b44bb8025089e 0x23dc0298943108e 0x5ea017c961008a 0x1ec017404d808a) (w 0x26241548866805f 0x25dc22780171742 0x23dc3218053108e 0x134123898b04aa))) (q (q (w 0x26ca026c007005e 0x26240d183530c4e 0x150400b88671316 0x211c18d80250306) (w 0x23dc08d8053005e 0x212022c045002f 0x1a6017800718a2 0x1c2e6810b002d)) (q (w 0x11429a8053009a 0x2a00bc0691312 0x11400b898b0abe 0x1e0108007005e) (w 0xa2c620806d0185 0xa5c0af400b8ae2 0x1384069401780b6 0x132c3f4402f8352))))) (q (q (q (q (w 0x1e003818d097a 0x1163188201148d 0xd4c53f869b0591 0x77c130404d863a) (w 0x1a60c78bf680a7 0xa84036c4bf0019 0x25c4026886280f7 0x1a042c627120e)) (q (w 0x192c222408d8462 0x2ac14380491776 0x9d4269847d0fae 0xd0c40c81150372) (w 0x1e400f801710ae 0x2a6431c82e911c6 0xbe400789070b62 0xa4200bc2f91226))) (q (q (w 0x4943b940798256 0x25bc164831d0ca6 0x3c4b8834d00f2 0x7fc4f44079889e) (w 0x19f431380db0133 0x58c00983b3166e 0x8bc5d58bbb16ca 0x9ac2ec886b022a)) (q (w 0x2a6431c807902e6 0x2d9203cc44f001e 0x28d44e18bbb04da 0x27442a87d7022a) (w 0x3c47d88ef005e 0x1e4174842b0c72 0x5e00b800f1532 0x256448280b512c9)))) (q (q (q (w 0x5e00782f9002e 0x45427b81bd04e9 0x7c1a1835f10ae 0xba4471401f920e) (w 0x241c2d8801f005f 0xa3200fc2f9001e 0x8e40be40798982 0x7c489409d87a2)) (q (w 0x7e0078a9905f2 0x1e45d080850105 0xbe431c800f089e 0xc740998b94810b) (w 0x21aa055c34d0c5a 0x1e45d080830512 0x2d60b98639089e 0x21204ec1bd0139))) (q (q (w 0x1c046801f016a 0xba442a4085804a 0x2e840418627009a 0x13631c844f00f2) (w 0x13447d807b0725 0x5c00f808f010a 0x5e0128007011a 0x211200fc31b01a9)) (q (w 0x266c3b8801f02a2 0x10cc10089851486 0x2434007896b055a 0xba447a404d85f2) (w 0x261c4af804d00f7 0x21631380aa809b 0xbe448680790106 0x1c4c3808d004a)))))))) (q (q (q (q (q (w 0x1c00b804d00f6 0x3c0294017811a 0x3b413e8098809b 0x2eec33e83b301b6) (w 0x72c60f8119037e 0xbe431c844f0366 0x13448880538c4e 0x3c4838a990152)) (q (w 0x1e617c802f05f2 0x72c33e829d183d 0x9bc041c1b301b6 0x218c313831d0352) (w 0x113c007895912de 0xa244b1408f97d2 0x14c434409990c2 0x23c04c8be904d6))) (q (q (w 0x2a64054804d17d2 0xd6a029c079001e 0x23e40d4831d0106 0x2fa4174885511da) (w 0x14c02680a9089e 0x4c4105405380f2 0x1e635d84f50a82 0x6a4022405380a6)) (q (w 0x1145f48864808b 0x257c026898512d6 0x23d417c890d001e 0x5c03c805305d2) (w 0x5e0468007004a 0x5cc026c2e911d1 0x2404007893d128e 0x2512029c94105f2)))) (q (q (q (w 0x7bc0a586b1063a 0x26fc129861d0ee2 0x9ac42e8b63022a 0x3c49e8a990c72) (w 0x1a2417c89011282 0x251203cc2e911d2 0x27442e80d70512 0x23a403c893b0d76)) (q (w 0x240402981df05d2 0x23400b893d1282 0x84003800f05f2 0x14e3328904802f) (w 0x189c13e81ff0585 0x241c1568ccf1222 0x36c076802f001e 0x2eec5b383b30cfa))) (q (q (w 0x155c31c844f16ca 0x3c48389010462 0x244203cc11505f2 0xab41008a83199e) (w 0xbc041c00f120e 0x244c118807910ae 0x2dc104407985f2 0x117c34384090626)) (q (w 0x6542d0877f026a 0x3b417c800f0d8a 0x6bc028408d8cfa 0x1464c688f91092) (w 0x5ac21e8077049d 0x1de4198817035e 0x25c44a3855703fd 0x6c403b80810656))))) (q (q (q (q (w 0x49c3fd87730dee 0xba43ea80510c4e 0x19f406d80ed011a 0x134c1d9864b0026) (w 0x2d945dd80650092 0x1e431c800f089e 0x4e11781150462 0x126081860714dd)) (q (w 0x23bc028c10b12dd 0x25140d4803880cb 0x23e201cc43310d2 0x19401c88550076) (w 0x23ec022886a8073 0xba401c8971131a 0x1e42e6800f199e 0x14a009c0130462))) (q (q (w 0x1994476403985f2 0x189c05582e900a7 0x4c01c8ccf0e42 0x329c009872d0462) (w 0x8bc005800c8027 0x8c404188570017 0x4c17c8913001e 0x19617482f911c6)) (q (w 0xfa407b83a9086d 0x2124038844107ce 0x1dc4142801f104a 0x263410087971336) (w 0x2c435407192de 0x189c0558971008a 0x15ec5d6800f00e2 0x11611880650026)))) (q (w 0x23e401d800b10a9 0xba4032804511f6 0x4c5d6800f0462 0x1c84042872c8017) (w 0x4c0058039175a 0x2c17480530462 0x940038017194e 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16912449588),(1,1835104),(2,1753174),(3,1761333),(6,1786060),(7,2040039),(8,77380661375804778315612350),(10,8560081975006121230376),(12,5030631860934592174129754219356200),(14,9482761497892474323009),(15,96718751479049957876867101),(16,201),(17,17047003262),(19,14429495348),(20,584376010969011970168548925481),(22,309519165370242854677112946708),(23,136902083084342),(24,76473745654662470675374121),(26,139104864624713),(27,628948501844304988135467237449),(30,32704533607949322257717609316852706240407930216468),(31,314474552821352054828417941533),(32,139104932995297),(33,67103094448298091678449812),(35,16107970761),(36,172880724449102886407739242473640274763814),(37,5172608729671458778632950497140777),(38,136902620020790),(39,77078171598917448884560032),(40,5111736710925819524601047968817193),(42,15503237160),(43,1810589),(44,631425893781194083677647396917),(46,38388006850631809420754975),(47,111225344855152481691770897),(48,16980353228),(49,9799016488),(52,140204444491816),(53,136355616973015),(54,15101305050),(55,9731907624),(57,8302034753246813479057),(58,7379346223155702169641),(61,136905304703030),(62,123709756686484),(63,1153054010859290769),(64,386275680263920817619081814069),(66,38388006873149807222235177),(68,14765621396),(69,614084757342382403376502775956),(72,3210026233041367851037),(77,16710942774),(80,16980385985),(81,1013430326641557663),(82,609136323133382041685091147919),(86,38388006850631808145678353),(89,4828269244114166900325524046922763820886802436),(95,15237582629110666403887),(96,292180145806250819761696137245),(99,11364063612856670003220),(100,129660504112334830194294803),(101,67103500272163014149587092),(102,1117016417613045964),(103,127008291610771),(104,123705595445384),(108,100615985537171),(112,140200551743647),(113,14698127508),(115,15100780691),(116,139104395993247),(117,614090803742624649063888879749),(120,1220660),(121,139104865665097),(122,1080984321119551632),(126,309071608233921923618160052616493259210473781279735812),(127,3456759802611396243640586916833859183545827332),(129,257522661627091298389806456873),(131,11437373169107428777991),(134,314473646274736963220765335593),(135,32704533652867093293764209770469827150526495948841),(136,900825485100638272),(139,1153060608666992797),(142,285857938265479719394820416768816452900559477734228012),(145,8523251546600273862791),(148,7785233146720233341073),(150,1085491219013312672),(151,16643440692),(157,136353871487108),(158,2576175540341064595613143198580774),(159,8080394567646874599564),(160,6267544374017579297857590547357737),(162,140204712927451),(163,999920074226901139),(166,38388006967725399397015572),(170,1148541614937571521),(171,139654150996065),(172,111225787599515054718165033),(173,314474553079606475708776751124),(174,115457101809206639930646575),(180,16643792983),(182,38388006945207401125904416),(183,17046683720),(185,38387564200831634094071849),(186,1080990919061856388),(190,1035947774754488519),(191,12214403126),(192,4828269244114166887945519191159154856819834884),(194,1720444884026351671),(196,14362091593),(204,9408956502255955615903),(208,389300641935207681905832873525591345864708),(219,20771337599837721755893946054090997764),(224,11437373174605322559519),(228,1153045214564720797),(229,9798992004),(232,1085491220019945617),(233,4868228962203493682039162933682204),(236,1148554810285105371),(237,1153054010859307153),(238,1387177408666705956),(240,123709689569425),(241,100067571884085),(242,15101100189),(246,3691789775305025165071558646399017),(248,11611185192),(249,11074052136),(251,774709854475821097),(262,4132561606655657492524),(263,130302598029444),(265,1013431975908974737),(266,96720817640513391863250985),(267,1116998272918396969),(270,15385147566805177770004),(271,945894393560867997995703713862),(275,51509734987502575441508606129801043986),(276,940927525705171373019988762677),(277,140203907670241),(280,2039848),(281,97318390079528),(283,309520675531379683284700413984),(287,1153045214363123871),(288,38388006967746290789048373),(292,1153054010859307201),(293,114856106887287382635020348),(294,1153045213356490911),(295,936836143399403655),(296,132503030603816),(298,1499176),(299,9150666052579047833641),(300,11363757329598632009769),(302,16710942784),(303,4259615217133407037070513422980605916079407148),(305,636368282696837949030854172807),(306,13758603412),(308,12885491776),(312,132506655080653),(313,10000416902),(315,38459999175325036611278088361125950218423849263121),(316,14430085172),(319,1581108),(327,94001730670565404002672693),(333,4686022490505305563183),(337,11363757328498919055401),(341,15101173893),(346,77379554490073567854813330),(347,981885336094474395),(364,93696104915636158239940630),(375,426024),(379,14430011444),(391,14765711412),(394,262463237855265752723526688774),(400,16644841693),(402,8117414157133750182035),(403,11843381719552337100862),(405,11363757335096324431892),(416,287228385538451353318900097044),(443,15101288500),(444,26296534901074886576562205),(447,1144037465621504158),(454,614076294640225619794312962101),(458,26643054691),(481,2576175535806817837663254319800352),(483,1802373),(505,37783470270965980770877486),(513,89464532510094128935411720),(525,11806479192865823432752),(529,314474553079777614144354091049),(531,11437445230550093045801),(537,314474552710815711071929016361),(570,14093884498192089227295),(574,124826276857168573564903465),(575,122060220711062),(592,309519165997544756919495245870),(619,1080969473349263401),(623,93998668456996079970009126),(626,11806479192864413949969),(656,27112816739),(685,1153054010859167904),(686,77681601346915056227614860),(705,139104932864148),(706,569488085552399661013181997104),(710,1720444882952609847),(738,9408965504507206557855),(789,103669226418631032005124134),(825,945824647734861876),(827,1153045214564819104),(832,15101173908),(838,314470925933343354736255344681),(854,108313439240333),(859,11806479219254303629329),(873,13245334269153927553118),(880,3481897),(892,11843318661460032880688),(895,127008023134343),(900,3481873),(901,1148541614937563329),(912,138555176222816),(914,3514655),(919,2039860),(926,3449129),(932,1783483730447679532),(936,14942340130748496445506),(942,3547445),(948,3547447),(949,138554573168781),(959,140754468610253),(968,14093884498193834369118),(1006,3481969),(1007,419247152002633912475140212974032112369668),(1012,16644784332),(1018,38388006990255492161773599),(1024,1148541615004549255),(1037,140204713058524),(1068,140204713017569),(1099,287228385649131817761157406740),(1100,37783212016539602115731488),(1118,14765236357),(1138,67),(1139,11806425149670160670752),(1169,1148554259388358860),(1172,1153045214429700129),(1213,14765670421),(1227,1148541614803255489),(1229,3383607),(1231,3416445),(1234,139104395993248),(1244,11437373172956055117855),(1246,1148539965200285846),(1248,2576175539735826751410799137669158),(1249,3383679),(1250,314474553190408551085539557407),(1254,524328),(1258,1157562001754161216),(1267,14698111124),(1268,11363757332347545362452),(1278,136352864411735),(1280,10469310492),(1291,215421213909605466986906886161),(1293,139654620700759),(1296,1396163716931960851),(1298,3416373),(1306,3383655),(1310,1153061707440586911),(1312,11843278096073809510408),(1313,11437553318590417354790),(1318,126456051982423),(1336,136353804632183),(1339,11363716799950899028004),(1342,11437512784544503603238),(1343,14020097521899197399100),(1344,9445872500154771439775),(1351,37783433354935644281241632),(1352,14020088513050138124341),(1356,1080990367828746281),(1375,1126035161940942995),(1380,1108009767241474203),(1382,14020088513050473570349),(1389,103367511454560235886788630),(1393,1153045213624926303),(1396,1117015317564457119),(1397,132506990731428),(1403,2576128491667288936085707345477676),(1405,108202919607636518030991401),(1426,139654687866944),(1433,111225344855152482161532969),(1439,140754200477937),(1462,108202698242201285109932073),(1477,136354073288901),(1483,8892344050210917433480),(1510,14765162643),(1512,1116972981668618372),(1514,14093884498192558989367),(1521,11437841578103627227174),(1533,9445881514501254660255),(1537,1121531563320606945),(1540,136350113390724),(1542,2474746160557239841457292339200020),(1543,1117016417277452433),(1547,9408852908469007302810),(1560,9445881507354093281437),(1569,1148554259522642124),(1572,9445818456959310471328),(1583,419247152002633912475140212972383449022470),(1588,1117016417612955807),(1593,7261417109033268289162141384499241),(1599,16979828883),(1605,16980574429),(1608,9076748448252361490582),(1610,89464347903048400192700433),(1611,1786053),(1616,136354475868247),(1619,17114800369),(1626,8855473093258928529472),(1633,14093884491596093415511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fa2005cc6900e5 0x6441140138d02 0x5e4c182870532 0x254a00cc6f90705) (w 0x292012c00713fa 0xe631e85c50c36 0x122012c0210049 0xab41da85570402)) (q (w 0x88c0fd82268077 0x156402d8297044a 0x194c1938214808b 0x14e07282728093) (w 0x19c5e84065813e 0x1c6645881a80cf 0x6e409c80650175 0x303c22340738226))) (q (q (w 0x1de260851d0efe 0x208c04081e115c5 0xfc0ad81ab02c2 0x25dc11f80771312) (w 0x24443381bd1306 0xd340038953108e 0x1b6203cc02512c2 0x250c03c8081806a)) (q (w 0x262c003837512a6 0x94023896080f3 0x23dc4e68079008f 0x8fc33b87e880f3) (w 0x24443384f9037a 0x944b0800712a6 0x7e429280148107 0x29f4312823303e2)))) (q (q (q (w 0x78c1a1869f01c2 0x1144252819b08be 0x208c0f0809f0cc6 0x28944cd87730d6e) (w 0x36c029832b0ea6 0x27340038a710272 0x145c35a898911ee 0xf1c60481bd09f2)) (q (w 0x2f3200ac02512c2 0x5600a8063026e 0x118c3b5862101d5 0x1541d881f30066) (w 0x52019c1391812 0x24443389830642 0x2734423808312a6 0x258403c88f7000e))) (q (q (w 0x2e2c28e4015804a 0x30240684055847e 0x1b6463f88bd00c6 0x7144e6837500aa) (w 0x258400a81e50986 0x2f544c44079804a 0x13a43b480351016 0x262c03c88670382)) (q (w 0x1c4e688f712a6 0x51c031803280f3 0x71461884f90d6a 0x3b401289610986) (w 0x14741fe8c428067 0x38c00b40838a32 0x1ad44c4841b01ce 0xd2c4cd87710106))))) (q (q (q (q (w 0x1e401988670382 0x254c26181e501da 0x71400389cd11ee 0x250c0128961002a) (w 0x1941c64015808e 0x6f4128806f172e 0x156c11f87e8802f 0x145a019c1bd0d7e)) (q (w 0x2e5c00b81910642 0x208c221825100de 0xcc4c5803f0356 0x25dc0de80e91312) (w 0x544e6837511ee 0x219a00bc02512c2 0x1c4a980170122 0x1fa200bc8f7139a))) (q (q (w 0x714155802b027e 0x18a023c0ed03ca 0x11c60480d101ce 0x20a023c02512c2) (w 0x202c23a898b0d7e 0x11c43381c10ed2 0x130c0f289a51312 0x254c00b8847038a)) (q (w 0x23dc0128961000e 0x32a00ac015139a 0x1c07940178292 0x52031c943008f) (w 0x1564639401584aa 0x28c13180f480cb 0xeac02a8c9718d2 0x139c2c6406f8642)))) (q (q (q (w 0x14841ca87510e92 0x1bc22f844b181a 0x19c42c984ab00ca 0x2fc3fe866f159a) (w 0x1d741908a351386 0x36c02980c70ea6 0x73c1568977125a 0x1fd443386530c4e)) (q (w 0x5419488f714e2 0x250c4c180a11312 0x944b0800712a6 0x65c4f387e880f3) (w 0x1d400482b4811b 0x8fc28d81e10086 0x73c09c808d070e 0x119a004c68118d2))) (q (q (w 0x1e4004832100de 0x26243fa8867039e 0x5401289610142 0x1c4a988f714e2) (w 0xc9409486ac8013 0xe24230808b02f2 0x130c0f280ed00aa 0x219c0048847039e)) (q (w 0x258405089890fea 0x254c47b8a71004a 0x544c58217000e 0x10e21d89968013) (w 0x25b441180110642 0x1b8406482d9008a 0x1d4c3ac875b1336 0xd04063834306aa)))))) (q (q (q (q (q (w 0x260c1568a7112ee 0x219c08286270d86 0x1c4a988f70332 0x85c05089890652) (w 0x460128961002a 0x10a037c32102a9 0x1f40f04043897e 0x19c2298043009e)) (q (w 0x111c0274075839e 0x4e403a80798d02 0x73c4a1801101b6 0x25840048015042e) (w 0x20c0f24011804a 0x1f642380758986 0x85c0e786c30022 0x944b08009002a))) (q (q (w 0x27a406e80fc8013 0x1fc43b4875d14ee 0xf1c25386710ffa 0x254c4bb892d0652) (w 0x194c3138015000e 0xac2ae40118036 0x211c26181e50392 0xaac0778c690022)) (q (w 0x25840508989039e 0x1fd44338c09004a 0x23dc0038a7112a6 0x944b080a11312) (w 0x310c02188228023 0x1b84064806f008a 0x1d643ad83551336 0x25dc4f483410ea6)))) (q (q (q (w 0xab400a800712a6 0x2844c483290c4e 0x1e200dc02512c2 0x219c00d80db039e) (w 0x260c01289610332 0x1c2c0f0401b9286 0x73c021804f1886 0xac00d807c8057)) (q (w 0x944b086c3039e 0x260c47b80111316 0x2600a82170012 0x684411832103a1) (w 0x37c512872504b2 0x26e41a087610ece 0x31a4433810506be 0x924313832909a6))) (q (q (w 0x28436b812d1312 0x254c4bb892d039e 0x944b08015000e 0x285c4114011908e) (w 0x254c0de81cd10ce 0x540128961000e 0x5400882168037 0x4b4044401191ee)) (q (w 0x71426180ed042e 0x944b080150022 0x310c12440118012 0xae35f81cf025a) (w 0xa4c62181db1045 0x254c00d83790ab6 0x219c35f8015000e 0x2584015890f0066))))) (q (q (q (q (w 0x71403a401b804a 0x262c35f801b108e 0x23dc01289610022 0x5c3f440098012) (w 0xb8c004401198d2 0x6e0238988802f 0x67c0de886700ba 0x944b0800712a6)) (q (w 0xd0c64840339316 0x14c22f86450422 0x134c23380370092 0x262436c851900aa) (w 0x2584004801500c6 0xcc4a98a1b004a 0x5c48780070636 0xc844a189831316))) (q (q (w 0x6a019c02512c2 0x541a984e90092 0x286c4c580091286 0xca00dc00712a6) (w 0x243c00d88670226 0xce4c18009002e 0x250c4a9808100a9 0xb8c0f284c3038a)) (q (w 0x1c01289610012 0x10e01a8988806f 0x243c00d803710cd 0x24019884705c6) (w 0x3d415b401b9306 0x303a019c09f0246 0xcc02980a713ce 0x6f40cb819b0a2e)))) (q (q (q (w 0x66c01c83210226 0x44c27c836d0096 0x6c00a8007037a 0xce004802512c2) (w 0xfcc62f81b70ce1 0xfec42c89890c4e 0x25404b81eb0b22 0x325402f80b10126)) (q (w 0x24b402d842f015e 0x289414a855912ee 0x1dd439e8773133e 0x239c3bb87dd0e12) (w 0x5401289610346 0x51403b40378636 0x13c40f040398d6a 0xf2022c5190a3a))) (q (q (w 0x7840ac845112f6 0x8a201ec627083a 0x145c62186810756 0x24b44b68257007a) (w 0x28943b88a3512ee 0x1ddc3ee8773133e 0x262418d81a311ce 0xdc41181cd0072)) (q (w 0x250c423803310ce 0x6c171890f1306 0x54004802512c2 0x2b2455f814e807b) (w 0x19042288663182e 0xa42c8821c808f 0x310c34083ab01b6 0x148c0238c0f0a2e))))))) (q (q (q (q (q (q (w 0x68c4738773007a 0x73401c89890636 0xcc43380371046 0x243c4c18943108e) (w 0x944b0801b05c6 0x258419080150012 0x38c009401b804a 0x944b0801b01da)) (q (w 0x6e0fb85328027 0x219c41180ad0085 0x73c0de81cd121e 0x258400a800712a6) (w 0x12cc08e4029804a 0x57453f84030956 0x1dd44e1899f0e7a 0x13940b687710ee6))) (q (q (w 0x5c48782930356 0x262431383290ca6 0x25844bb892d134a 0x286c00985cd004a) (w 0xa42ab800712a6 0x16c423898b12da 0xce4118943002a 0x21c20485eb0035)) (q (w 0x19c1278073041e 0x5400480e500a6 0x110c00582ab00fe 0x1a0401289610026) (w 0x4c01984430016 0x17200dc02512c2 0xc8400d40338346 0x2624194803310ce)))) (q (q (q (w 0xa40038953134a 0x243c4a188471316 0x2584004801305c6 0xd4412f401b804a) (w 0x7dc0ee8245041a 0x12cc1e38aeb03ce 0x267c53f84a70956 0x1dcc2c889c3144a)) (q (w 0x6ac272816d0ee2 0x208c00b890f0526 0x4c2e68015125a 0x194c19486271436) (w 0x254c4a180351312 0x2a00bc98b000e 0xcc43380a304e2 0xb8c48784430652))) (q (q (w 0x26244c580090026 0x1c4a98943006a 0x211c00d8017039a 0x2584190802512c2) (w 0xac009400b804a 0x22200bc02512c2 0x7f43ef80db0d02 0x189c0f481eb0406)) (q (w 0x1cf44c48c950446 0x1dcc3ba8071144a 0x25844bb892d0706 0x155c18d8013004a) (w 0x54149894300b6 0x2c00b890f0356 0x25844b68321108e 0x310c0ed4017804a))))) (q (q (q (q (w 0x208c0e686bf0ab6 0x2c0128961002e 0x8ac4b040178026 0x5c009800b004a) (w 0x44c1d580108017 0x3b44c480ad10ce 0x254c4d284c303ca 0x243c00a81c5000e)) (q (w 0x2584009800b05c6 0x464c58009004a 0x44c06c806701a1 0x540718506802b) (w 0x2c004821301da 0x944b08443000e 0x2600888230026 0x310a008c6bf0a31))) (q (q (w 0x4c35f80111892 0x258400581c50012 0x258400584c3004a 0xb12004c021004a) (w 0x622005c2c1062a 0x5cc1184011800e 0x25044a3804d0012 0xbe40888011127a)) (q (w 0x240078007000a 0x266c5f140138006 0x2174100877100b2 0x6bc060823111ce) (w 0x250441d89010636 0x293400888e9127a 0x4c00782f905d2 0xc0048007000a)))) (q (q (q (w 0x37c4cd80fe8027 0xb411b877101ba 0x2264118820111ce 0xab417c8901035e) (w 0x24f4317893f122a 0x1c49c8009001e 0x20ec25883290c4e 0x444a08013128a)) (q (w 0x5611880088027 0x2400880130099 0xbe448440118006 0x4601080108027) (w 0x2c57d85fb0da5 0x41c510822708da 0x1d4c1ae835705ae 0x80423e868d09be))) (q (q (w 0x2e2aa85b1055a 0x5e28e84bf0499 0x243200dc2e90011 0x1dfc4008b250016) (w 0x14c28c851d09a6 0x273417c88e3026a 0x1431784c10b06 0x1424003872113aa)) (q (w 0x24009825d11ca 0x9617c80088017 0x61433784e70941 0x270c3fe87911986) (w 0xa6c16187530eba 0x194c2d882ad0c4e 0x37c1ab81808053 0x4f414d87c301ba)))))) (q (q (q (q (q (w 0x18bc32980650052 0x8041da83290c4e 0x16bc5fd88568053 0xb6457d8343020a) (w 0x18bc4cd8a35084e 0xb6340800c8057 0x1d4c4f4803381b6 0x2c9435d81d90056)) (q (w 0x4c47289cd0052 0xed40078cb50652 0x97400380051202 0x9447180110012) (w 0x2432005c0110016 0x6c005401385f2 0x111a005c0090026 0x2a0428e877f03c2))) (q (q (w 0x160c43181350027 0x3c04d80910982 0x243638007000a 0x215423e886a8053) (w 0x6459981a30fae 0x3424e867f0b22 0x1dfc269824d1002 0x14c28e8519083a)) (q (w 0xc6c2608583026a 0xa400cc2950d8e 0x3c39082311532 0xfa014c5090012) (w 0xae042814d02c2 0x76427c86770019 0x6f401589710d76 0x3c477809110c6)))) (q (q (q (w 0x270c57b821e8057 0x1dc42ca8593146a 0x194c14a88e7151e 0xde2118351068e) (w 0x6f411f81e1002d 0x6ac40b801d002f 0x142412081ed006e 0xde33488e50636)) (q (w 0x5842508345046d 0x16d43388a910956 0x2db457d86070b66 0x37c05987c30ffa) (w 0x50415182c301ba 0x189c18d82ad0402 0x5c33b84468073 0x1aec0de84f9147a))) (q (q (w 0x9dc0ac810e807b 0x28d43ba8627085e 0x1dcc4cf8a250ee2 0x11201fc7770fba) (w 0x10e35d81cd00da 0x10c40b803f09c9 0xdc01c88fb03b2 0x239418d802b076a)) (q (w 0x3c52682950b0a 0x3c01482311532 0x1400580110012 0x2a6400c4029800e) (w 0x24f428487210462 0x217200cc009001e 0x9040488947007a 0xa449e88e90032))))) (q (q (q (q (w 0x2c0088009001e 0x6600d8007000a 0x24409a801310c9 0xba447a84c10b06) (w 0x2428487210d8e 0x16c52084e48027 0x219400b882109ae 0x8c410083750122)) (q (w 0x7454c800f12d6 0x250400785090462 0x6400986690012 0x440058007000a) (w 0x2e004801900f6 0x2a009c2f904d1 0x1dfc400400b8042 0x74c28e85191096))) (q (q (w 0x2104174813500a6 0x28042c186c7001e 0x2428487210982 0x2c0088025106a) (w 0x904034884a802f 0xba4419800f1082 0x5c0048025106a 0x6600588450022)) (q (w 0x212c19581d90065 0x20f441981d30282 0x210c0078841000e 0x5c0128019106a) (w 0x24008800b108a 0x32005c00905d2 0x2c07680e304ca 0x3600980088017)))) (q (q (q (w 0x932008c2f910ad 0x1b4459f40138ab6 0x45c19c8030802f 0x166c00486c5099a) (w 0x24ea00cc83b0016 0x6e010856f1806 0x24f200bc01712c9 0x76004800f0042)) (q (w 0x24007805112e1 0x5ba012c00b0b9a 0x19a400680250866 0xae174817e8053) (w 0x2400580410e41 0x24a411b40318006 0xd344e0803b094e 0x80418e82ad0c4e))) (q (q (w 0x1b440de80128067 0x290c30c828e8027 0x2c0b7801b0ca6 0x80418e82ad0012) (w 0x6e00a8669004a 0xd7c081862b15b5 0x414100862f09d2 0x14244800c806f)) (q (w 0x155c01b400d800e 0x4c0088269076a 0xbe412e8005005e 0xc0058009164a) (w 0x329c00a8007001a 0x2512006c00b0012 0x1dc400f80210032 0x5400e84271336)))))))) (q (q (q (q (w 0xd3400380050912 0xac0058157001a 0x2400380050912 0x44014802a8023) (w 0x1c00280090912 0x660188011802a 0x267c303824b08c1 0x16443b0810301b6)) (q (w 0x14b40e0834b112e 0x21ac30b86190ade 0x155c01980170046 0x293400a8025076a) (w 0x3c00286d105d2 0x3418e86270cd2 0x4400180190026 0x3e004800b000e))) (q (q (w 0x2b4253807f102d 0x3c47d8855138a 0x64313831d0026 0xba40068015000a) (w 0x1c00880030da2 0x6a003c0090016 0x3400c80070022 0x329c00480070056)) (q (w 0x182003c0090016 0x33c64b40098992 0x3600382ee8017 0xc3a007c0070e5d) (w 0x2600380010012 0x1c39781690009 0x160c01a89428023 0x8407880110006)))) (q (q (q (w 0x40048007000a 0x6bc1e14001800e 0x15c42340098646 0xc3c035896d0012) (w 0x1c000844f0ce6 0x462d8810c8013 0x25b40ba8ae906fd 0x250c4c185590022)) (q (w 0xc3c13c80270012 0x142401086530d12 0x3400280070002 0x2c0e54001921e) (w 0x9c17b844f0dfe 0x5f423f4009800e 0x2584066813b06ee 0x8413c80270012))) (q (q (w 0xddc0164009800e 0x3c400489490017 0x2a000c0070002 0x1c0b4800301e2) (w 0x6003827f0002 0x9c491813b1379 0x1c002844f04f2 0x1a041bb87e88007)) (q (w 0x262c00180211942 0x4bc003800101e2 0xf000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h60 h64 h76 h92 h103 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z285,Z3992,Z285,Z285⟩,(R u85 Z1169 85),(R Z2219 u108 108),(R Z3206 u122 122)⟩,⟨⟨Z529,Z4067,Z529,Z529⟩,Z1470,Z2427,Z3378⟩,⟨⟨Z737,Z4161,Z737,Z737⟩,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3914,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1013 u28 28),Z2017,(R u121 Z2942 121)⟩,⟨⟨Z332,Z4013,Z332,Z332⟩,Z1221,(R u101 Z2320 101),Z3245⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1515,(R Z2511 u50 50),Z3458⟩,⟨Z779,(R u106 Z1749 106),Z2793,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3954,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),Z2056,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z408 1),(R Z4031 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1310 u28 28),(R u106 Z2367 106),Z3299⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,Z1552,Z2626,Z3514⟩,⟨Z813,Z1800,Z2837,Z3789⟩⟩,⟨⟨⟨Z173,Z3972,Z173,Z173⟩,(R u85 Z1111 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4049,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u92 Z1424 92),Z2392,Z3318⟩,⟨⟨Z684,(R Z4138 u60 60),Z684,Z684⟩,Z1583,(R u114 Z2675 114),Z3574⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1866 u108 108),Z2888,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,Z1187,(R u44 Z2228 44),Z3211⟩,⟨⟨(R Z534 u12 12),Z4073,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1490 85),Z2435,Z3395⟩,⟨⟨Z749,(R Z4165 u60 60),Z749,Z749⟩,(R u92 Z1645 92),(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1033 92),Z2026,(R u57 Z3010 57)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4017,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1230,Z2333,Z3260⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,Z1519,(R u114 Z2583 114),Z3473⟩,⟨Z787,(R u114 Z1754 114),(R u114 Z2798 114),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R Z2061 u103 103),(R u92 Z3085 92)⟩,⟨⟨Z429,Z4035,Z429,Z429⟩,(R u92 Z1317 92),(R u106 Z2372 106),Z3303⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,Z1558,Z2641,Z3521⟩,⟨Z819,(R Z1814 u103 103),(R Z2856 u103 103),Z3810⟩⟩,⟨⟨⟨Z179,Z3979,Z179,Z179⟩,(R u21 Z1140 21),Z2170,Z3158⟩,⟨⟨(R u106 Z495 106),Z4053,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 (R u76 Z1430 76) 92),Z2401,Z3323⟩,⟨⟨Z696,Z4149,Z696,Z696⟩,Z1595,Z2679,Z3579⟩,⟨Z894,(R Z1870 u108 108),Z2899,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z1957,(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z4004,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1197,(R u37 Z2296 37),(R Z3233 u64 64)⟩,⟨⟨(R u76 Z543 76),Z4077,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1503,(R Z2459 u64 64),Z3424⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z2753,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),Z2031,(R u57 Z3014 57)⟩,⟨⟨Z379,Z4021,Z379,Z379⟩,(R u57 Z1245 57),Z2345,Z3291⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4099,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1536,(R (R u114 Z2592 114) u122 122),Z3495⟩,⟨Z797,(R u114 (R u106 Z1758 106) 114),Z2811,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u28 28),Z2379,Z3307⟩,⟨⟨(R Z666 u69 69),Z4129,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1562,Z2647,Z3540⟩,⟨Z823,Z1825,Z2863,Z3820⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3983,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1154,Z2188,(R Z3181 u64 64)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4059,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u92 Z1435 92),Z2411,Z3328⟩,⟨⟨Z715,Z4153,Z715,Z715⟩,Z1600,(R u114 Z2685 114),Z3614⟩,⟨(R u114 Z922 114),(R u101 Z1898 101),Z2908,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u37 Z1974 37),(R u121 Z2937 121)⟩,⟨⟨Z320,Z4009,Z320,Z320⟩,Z1202,(R u101 Z2311 101),Z3239⟩,⟨⟨(R u76 Z547 76),Z4083,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1511,(R Z2484 u108 108),Z3445⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),(R Z2778 u50 50),Z3724⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3948,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1065 85),Z2051,(R u121 Z3028 121)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,(R u121 Z1277 121),Z2359,Z3295⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4104,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1546,Z2616,Z3508⟩,⟨(R u76 Z808 76),Z1775,Z2815,Z3773⟩⟩,⟨⟨⟨Z157,Z3967,Z157,Z157⟩,(R u85 Z1107 85),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R Z1366 u28 28),Z2388,Z3312⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,Z1569,Z2666,Z3568⟩,⟨(R u21 (R u1 Z842 1) 21),Z1845,(R Z2883 u64 64),Z3827⟩⟩,⟨⟨⟨Z262,Z3987,Z262,Z262⟩,(R u85 Z1159 85),Z2213,Z3187⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R u92 (R u76 Z1439 76) 92),Z2418,Z3339⟩,⟨⟨Z723,(R Z4157 u60 60),Z723,Z723⟩,(R Z1627 u28 28),(R u114 Z2689 114),Z3618⟩,⟨Z936,(R u37 Z1913 37),(R u57 Z2914 57),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u101 Z1935 101),(R u57 Z2921 57)⟩,⟨⟨Z286,Z3993,Z286,Z286⟩,(R u85 Z1170 85),(R Z2220 u108 108),(R Z3207 u122 122)⟩,⟨⟨Z530,Z4069,Z530,Z530⟩,(R u85 Z1475 85),(R Z2430 u103 103),Z3384⟩,⟨⟨Z742,(R Z4162 u60 60),Z742,Z742⟩,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3915 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),Z2019,(R u121 Z2944 121)⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,Z1222,(R u101 Z2322 101),Z3246⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1516,(R u121 (R u114 Z2516 114) 121),Z3460⟩,⟨Z780,(R u114 Z1750 114),Z2794,Z3732⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2057,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z411 1),Z4032,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1311 u28 28),(R u106 Z2368 106),Z3300⟩,⟨⟨(R Z643 u5 5),(R Z4111 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1553,Z2630,Z3515⟩,⟨(R u76 Z814 76),Z1801,Z2841,Z3792⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3974,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1112 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z486 76),Z4050,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1426 76) 92),Z2394,Z3319⟩,⟨⟨Z686,Z4139,Z686,Z686⟩,Z1588,(R u114 Z2676 114),Z3575⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,Z2889,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z293,Z3999,Z293,Z293⟩,Z1191,(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),Z3225⟩,⟨⟨(R u76 Z539 76),Z4074,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1493 85),(R u44 Z2442 44),Z3397⟩,⟨⟨Z754,(R Z4166 u60 60),Z754,Z754⟩,(R u92 Z1651 92),(R u101 (R u85 Z2742 85) 101),Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,Z2028,(R u57 Z3011 57)⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,Z1235,Z2339,Z3261⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,Z1520,(R (R u114 Z2588 114) u122 122),Z3488⟩,⟨Z791,(R u114 (R u106 Z1755 106) 114),Z2799,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z2064,(R u92 Z3087 92)⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1325 92),(R u106 Z2373 106),Z3304⟩,⟨⟨Z651,Z4126,Z651,Z651⟩,Z1559,Z2642,Z3524⟩,⟨(R u76 Z820 76),(R Z1817 u103 103),(R Z2858 u103 103),Z3816⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3980,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1142 21),(R u44 Z2177 44),Z3178⟩,⟨⟨(R u76 Z496 76),Z4055,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1432 76) 92),Z2402,Z3325⟩,⟨⟨Z697,Z4150,Z697,Z697⟩,Z1597,Z2680,Z3589⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z2903,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u37 Z1960 37),(R u57 Z2929 57)⟩,⟨⟨Z305,Z4006,Z305,Z305⟩,Z1199,Z2299,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z544 76),Z4078,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1504,Z2470,Z3427⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2767,Z3719⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,(R u85 Z1061 85),Z2048,(R u57 Z3015 57)⟩,⟨⟨Z386,Z4022,Z386,Z386⟩,(R u57 Z1248 57),Z2349,Z3292⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4100,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1541,(R (R u114 Z2593 114) u122 122),Z3498⟩,⟨(R Z799 u12 12),Z1765,Z2812,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1363 u28 28),Z2382,Z3308⟩,⟨⟨(R Z668 u69 69),(R Z4130 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1563,Z2653,Z3563⟩,⟨Z827,(R u44 Z1835 44),Z2871,Z3821⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3984,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1156 85),Z2196,(R Z3182 u64 64)⟩,⟨⟨(R u106 Z503 106),Z4060,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 (R u76 Z1436 76) 92),Z2412,Z3331⟩,⟨⟨Z718,Z4154,Z718,Z718⟩,Z1601,(R u114 Z2686 114),Z3615⟩,⟨(R u114 Z925 114),(R (R u101 (R Z1904 u69 69) 101) u103 103),Z2909,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z992,Z1983,(R u121 Z2939 121)⟩,⟨⟨(R Z323 u5 5),Z4010,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1215,(R u101 Z2313 101),Z3240⟩,⟨⟨(R u76 Z548 76),Z4084,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1512,(R Z2486 u108 108),Z3447⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),(R u114 Z2790 114),Z3725⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1066 85),Z2052,(R u121 Z3029 121)⟩,⟨⟨Z404,Z4028,Z404,Z404⟩,Z1282,(R u106 Z2361 106),Z3296⟩,⟨⟨Z618,Z4105,Z618,Z618⟩,Z1547,Z2618,Z3509⟩,⟨(R u76 Z809 76),Z1782,Z2823,Z3784⟩⟩,⟨⟨⟨Z160,Z3968,Z160,Z160⟩,(R u85 Z1108 85),(R u106 Z2150 106),(R u57 Z3118 57)⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,Z1367,Z2389,Z3314⟩,⟨⟨Z672,Z4135,Z672,Z672⟩,Z1570,(R (R Z2668 u50 50) u60 60),Z3569⟩,⟨(R u21 (R u1 Z847 1) 21),Z1848,(R Z2884 u64 64),Z3828⟩⟩,⟨⟨⟨Z264,Z3988,Z264,Z264⟩,(R u85 Z1166 85),Z2214,Z3198⟩,⟨⟨Z524,Z4064,Z524,Z524⟩,(R u92 (R u76 Z1440 76) 92),Z2420,Z3341⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,(R (R Z1628 u28 28) u64 64),Z2690,Z3619⟩,⟨Z941,(R u37 Z1915 37),(R u57 Z2915 57),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨⟨Z288,Z3994,Z288,Z288⟩,(R u85 Z1171 85),(R Z2221 u108 108),(R Z3209 u122 122)⟩,⟨⟨Z531,Z4070,Z531,Z531⟩,(R u85 Z1481 85),(R Z2432 u103 103),Z3385⟩,⟨⟨Z747,Z4163,Z747,Z747⟩,(R u92 Z1638 92),(R u37 (R u21 Z2719 21) 37),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z343,Z4015,Z343,Z343⟩,Z1227,Z2325,Z3258⟩,⟨⟨Z556,Z4092,Z556,Z556⟩,Z1517,(R u114 Z2570 114),Z3465⟩,⟨Z781,(R u114 (R u106 Z1752 106) 114),(R u114 Z2796 114),Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R Z2058 u103 103),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z417 1),Z4033,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1312 u28 28),Z2369,Z3301⟩,⟨⟨(R Z644 u5 5),Z4112,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1554,Z2636,Z3517⟩,⟨(R u76 Z816 76),Z1811,Z2850,Z3793⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3977,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1130 21),(R (R u106 Z2168 106) u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4051,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u92 Z1427 92),Z2398,Z3321⟩,⟨⟨Z690,Z4140,Z690,Z690⟩,Z1589,(R u114 Z2677 114),Z3577⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),Z2893,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨(R Z294 u69 69),Z4000,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1193,Z2276,Z3228⟩,⟨⟨(R u76 Z541 76),Z4075,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1500,(R u44 Z2448 44),Z3408⟩,⟨⟨Z762,Z4167,Z762,Z762⟩,Z1659,(R u101 (R u85 Z2745 85) 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),Z2029,(R u57 Z3012 57)⟩,⟨⟨Z376,Z4019,Z376,Z376⟩,(R u57 Z1239 57),Z2343,Z3262⟩,⟨⟨(R u76 Z593 76),(R Z4097 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1530,(R (R u114 Z2589 114) u122 122),Z3489⟩,⟨Z792,(R u106 Z1756 106),Z2803,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u57 Z2080 57),(R u92 Z3096 92)⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1326 92),(R u106 Z2374 106),Z3305⟩,⟨⟨Z657,Z4127,Z657,Z657⟩,Z1560,Z2644,Z3525⟩,⟨(R u76 Z821 76),Z1818,Z2859,Z3817⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3981,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1143 21),(R u44 Z2179 44),(R Z3179 u64 64)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4056,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u92 Z1433 92),Z2405,Z3326⟩,⟨⟨Z698,(R Z4151 u60 60),Z698,Z698⟩,Z1598,Z2681,Z3591⟩,⟨(R Z906 u50 50),(R u101 Z1890 101),Z2906,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,Z1200,(R u101 Z2304 101),(R Z3235 u64 64)⟩,⟨⟨(R u76 Z545 76),Z4079,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1506,(R Z2482 u108 108),Z3428⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),Z2768,Z3721⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R u85 Z1062 85),Z2049,(R u121 Z3026 121)⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R u57 Z1251 57),(R u106 Z2356 106),Z3293⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4101,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1542,Z2594,Z3501⟩,⟨(R u76 Z804 76),Z1773,Z2813,Z3764⟩⟩,⟨⟨⟨Z141,Z3965,Z141,Z141⟩,(R u85 Z1105 85),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1364 u28 28),Z2385,Z3309⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1565,Z2654,Z3564⟩,⟨Z830,(R u44 Z1836 44),(R Z2880 u64 64),Z3823⟩⟩,⟨⟨⟨Z190,Z3985,Z190,Z190⟩,(R u85 Z1157 85),Z2207,Z3183⟩,⟨⟨(R u106 Z504 106),Z4061,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 (R u76 Z1437 76) 92),Z2414,Z3333⟩,⟨⟨Z719,Z4155,Z719,Z719⟩,Z1606,(R u114 Z2687 114),Z3616⟩,⟨(R u114 Z927 114),Z1905,Z2910,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1010 u28 28),Z2011,(R u121 Z2940 121)⟩,⟨⟨(R Z326 u5 5),(R Z4011 u60 60),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,(R u101 Z2316 101),Z3242⟩,⟨⟨Z550,Z4085,Z550,Z550⟩,Z1513,(R Z2487 u108 108),Z3452⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),(R u114 Z2791 114),Z3726⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1068 85),Z2053,(R u121 Z3036 121)⟩,⟨⟨Z405,Z4029,Z405,Z405⟩,Z1288,(R u106 Z2362 106),Z3297⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,Z1548,Z2619,Z3510⟩,⟨(R u76 Z810 76),Z1785,Z2824,Z3786⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3969,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1109 85),(R u106 Z2152 106),(R u121 Z3132 121)⟩,⟨⟨Z465,(R Z4047 u60 60),Z465,Z465⟩,Z1393,Z2390,Z3316⟩,⟨⟨Z675,Z4136,Z675,Z675⟩,Z1571,(R (R Z2673 u50 50) u60 60),Z3570⟩,⟨(R u21 (R u1 Z849 1) 21),Z1850,(R Z2885 u64 64),Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3990,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),(R Z2217 u108 108),Z3200⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R u92 Z1442 92),Z2421,Z3351⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,(R (R Z1629 u28 28) u64 64),Z2693,Z3620⟩,⟨Z943,(R u101 Z1932 101),(R u57 Z2916 57),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z289,Z3997,Z289,Z289⟩,Z1182,Z2222,(R Z3210 u122 122)⟩,⟨⟨Z532,Z4072,Z532,Z532⟩,(R u85 Z1487 85),(R Z2434 u103 103),Z3388⟩,⟨⟨Z748,Z4164,Z748,Z748⟩,(R u92 Z1639 92),(R u37 (R u21 Z2720 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3917,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1026 92),Z2025,(R u57 Z2953 57)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4016,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1229,Z2329,Z3259⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,Z1518,(R u114 Z2579 114),Z3467⟩,⟨Z785,(R u106 Z1753 106),(R u114 Z2797 114),Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3958 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R Z2060 u103 103),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1314 u28 28),Z2370,Z3302⟩,⟨⟨Z645,Z4113,Z645,Z645⟩,Z1557,Z2639,Z3519⟩,⟨Z818,(R Z1813 u103 103),(R Z2855 u103 103),Z3797⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z3978 u60 60),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1133 21),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3155⟩,⟨⟨(R u106 Z492 106),Z4052,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 (R u76 Z1428 76) 92),Z2399,Z3322⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,Z1592,Z2678,Z3578⟩,⟨Z883,(R Z1869 u108 108),Z2894,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨(R Z296 u69 69),Z4003,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1195,(R u37 Z2278 37),(R Z3232 u64 64)⟩,⟨⟨(R u76 Z542 76),(R Z4076 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1501,(R u44 Z2453 44),Z3412⟩,⟨Z763,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2030,(R u57 Z3013 57)⟩,⟨⟨Z378,Z4020,Z378,Z378⟩,(R u57 Z1242 57),Z2344,Z3263⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4098 u60 60),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1533,(R (R u114 Z2591 114) u122 122),Z3491⟩,⟨Z793,(R u114 Z1757 114),Z2806,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1102,(R u121 (R u106 Z2093 106) 121),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u65 Z440 65),Z4038,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2375,Z3306⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1561,Z2646,Z3531⟩,⟨(R u76 Z822 76),(R u44 Z1823 44),Z2860,Z3818⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3982,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1145 21),Z2183,(R Z3180 u64 64)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4058,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u92 (R u76 Z1434 76) 92),Z2409,Z3327⟩,⟨⟨Z703,Z4152,Z703,Z703⟩,Z1599,(R u114 Z2684 114),Z3596⟩,⟨(R Z908 u50 50),(R u101 Z1891 101),Z2907,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z309,Z4008,Z309,Z309⟩,Z1201,(R u101 Z2310 101),(R Z3236 u64 64)⟩,⟨⟨(R u76 Z546 76),Z4080,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1507,(R Z2483 u108 108),Z3441⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R Z2776 u50 50),Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3947,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),Z2050,(R u121 Z3027 121)⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R u121 Z1274 121),Z2358,Z3294⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4102,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1544,Z2615,Z3505⟩,⟨Z807,Z1774,Z2814,Z3769⟩⟩,⟨⟨⟨Z151,Z3966,Z151,Z151⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1365 u28 28),Z2387,Z3310⟩,⟨⟨(R Z670 u69 69),Z4132,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1566,Z2657,Z3566⟩,⟨(R u21 (R u1 Z836 1) 21),Z1841,(R Z2881 u64 64),Z3826⟩⟩,⟨⟨⟨Z247,Z3986,Z247,Z247⟩,(R u85 Z1158 85),Z2211,(R Z3184 u64 64)⟩,⟨⟨(R u106 Z505 106),(R Z4062 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1438 92),Z2415,Z3337⟩,⟨⟨Z720,(R Z4156 u60 60),Z720,Z720⟩,Z1609,(R u114 Z2688 114),Z3617⟩,⟨Z930,(R u37 Z1908 37),Z2911,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1011 u28 28),Z2016,(R u121 Z2941 121)⟩,⟨⟨Z331,(R Z4012 u60 60),Z331,Z331⟩,Z1220,(R u101 Z2317 101),Z3244⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,Z1514,Z2488,Z3456⟩,⟨Z777,Z1712,(R u114 Z2792 114),Z3727⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),Z2054,(R u121 Z3037 121)⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,(R Z1309 u28 28),(R u106 Z2366 106),Z3298⟩,⟨⟨Z621,Z4108,Z621,Z621⟩,Z1549,Z2620,Z3512⟩,⟨Z812,Z1799,Z2829,Z3787⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3971,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1110 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,(R u92 (R u76 Z1423 76) 92),Z2391,Z3317⟩,⟨⟨Z678,Z4137,Z678,Z678⟩,Z1572,(R u114 Z2674 114),Z3572⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u108 108),Z2887,Z3830⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3991,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),(R Z2218 u108 108),(R Z3205 u122 122)⟩,⟨⟨Z528,Z4066,Z528,Z528⟩,(R u21 Z1467 21),Z2424,Z3372⟩,⟨⟨Z736,Z4160,Z736,Z736⟩,(R Z1630 u64 64),Z2698,Z3652⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z2918 57),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
