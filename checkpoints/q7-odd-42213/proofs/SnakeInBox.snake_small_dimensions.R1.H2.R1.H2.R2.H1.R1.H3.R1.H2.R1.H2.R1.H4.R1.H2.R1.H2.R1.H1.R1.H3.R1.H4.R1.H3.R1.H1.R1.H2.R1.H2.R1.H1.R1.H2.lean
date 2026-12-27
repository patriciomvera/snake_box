import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 116560447045686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1695939) (lf 108203214755541699262988326)) (node (node (lf 756683911430455428) (lf 3309923) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 6107603027) (lf 132507057627309)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (lf 3691421721) (lf 6376087635) (lf 2072757)) (node (node (lf 52229017165847) (lf 131951999451166) (lf 52229017165847) (lf 52229017165847)) (lf 140200551833759) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027432133) (lf 66528037642343)) (node (node (lf 113810124972175) (lf 3309933) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 84022336846697872777953286) (lf 92369177608216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1531963) (lf 53332555767837) (lf 1693419988264484952)) (node (node (lf 2214846493) (lf 15033172003) (lf 2214846493) (lf 2214846493)) (lf 680003) (lf 9371954918371161129118) (lf 3457287))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915941000) (lf 117661971955796) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14027448519) (lf 136905372803303)) (node (node (lf 7674638256168252850312) (lf 3391859) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 48934106603545) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 86871887822876) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 123709890928845) (lf 1711436585126035516)) (node (node (lf 87046200935750735069642768) (lf 17046986878) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1026937276495052932) (lf 141302345490593) (lf 3277083))) (node (node (node (lf 1140924423) (lf 3391835) (lf 1140924423) (lf 1140924423)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 7584096337) (lf 1941613)) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 123709622509781) (lf 974947)) (node (node (lf 981886983818403986) (lf 136349911810076) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341791) (lf 53332690001999) (lf 141304359002361)) (node (node (lf 1351843) (lf 100067638165556) (lf 1351843) (lf 1351843)) (lf 5436399685) (lf 59930162520101) (lf 3227943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137479) (lf 126456051843126) (lf 56628540137479) (lf 56628540137479)) (lf 1925339) (lf 128108608413863)) (node (node (lf 86321394720901) (lf 3424613) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 1744981) (lf 1957999)) (node (node (lf 117108525670533) (lf 117657408552976) (lf 117108525670533) (lf 117108525670533)) (lf 991287) (lf 14967087323) (lf 1135043460841767092)) (node (node (lf 86441664369572614550798350) (lf 11274616867) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1144019321196232862) (lf 123710025162911) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 15436636262) (lf 3288670245) (lf 3288670245)) (lf 15906480269) (lf 66528037642341)) (node (node (lf 927837191354310790) (lf 3260783) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288702993) (lf 139654620758136) (lf 3288702993) (lf 3288702993)) (lf 103367511405016791359471638) (lf 140203773452495)) (node (node (lf 13745439023113) (lf 13087473688) (lf 13745439023113) (lf 13745439023113)) (lf 12819341499) (lf 68725718556749) (lf 140754200363224)) (node (node (lf 2214846481) (lf 15435874339) (lf 2214846481) (lf 2214846481)) (lf 1613893) (lf 12986944728738600517712) (lf 3522833))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 1417379) (lf 14227955796) (lf 1417379) (lf 1417379)) (lf 14966972615) (lf 132506789388457)) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328744) (lf 8120901719) (lf 132507192074449)) (node (node (lf 32437673615379) (lf 98966515908636) (lf 32437673615379) (lf 32437673615379)) (lf 68723570745373) (lf 139103322218653) (lf 14093884496544902529118)) (node (node (lf 88521357598865) (lf 13087604776) (lf 88521357598865) (lf 88521357598865)) (lf 6912925767) (lf 123709890896033) (lf 3522845))) (node (node (node (lf 1677795333) (lf 3277149) (lf 1677795333) (lf 1677795333)) (node (lf 7315234829) (lf 126458870415456) (lf 7315234829) (lf 7315234829)) (lf 132506252353743) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 123709622509721) (lf 1007699)) (node (node (lf 51129237069845) (lf 92369580261406) (lf 51129237069845) (lf 51129237069845)) (lf 8523341879) (lf 53332689936415) (lf 141304358969569)) (node (node (lf 55528088969221) (lf 117659824472116) (lf 55528088969221) (lf 55528088969221)) (lf 7047094341) (lf 13134568226422340206660) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 112711552966797) (lf 3359079) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 16107044971) (lf 11879702695) (lf 11879702695)) (lf 51132995510293) (lf 69826572574799)) (node (node (lf 47830836387863) (lf 15771762704) (lf 47830836387863) (lf 47830836387863)) (lf 991285) (lf 1810525) (lf 8121147447)) (node (node (lf 105014032031887) (lf 12214255651) (lf 105014032031887) (lf 105014032031887)) (lf 516145) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 16107044931) (lf 92919941079177) (lf 92919941079177)) (lf 6376005711) (lf 7047258153)) (node (node (lf 114908697059465) (lf 3375473) (lf 114908697059465) (lf 114908697059465)) (lf 7583703081) (lf 122060287959238) (lf 9372022478413690945710)) (node (node (lf 119307280490633) (lf 125354526933016) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 105181121531399715726917660) (lf 8523833435)) (node (node (lf 53328528777241) (lf 1925283) (lf 53328528777241) (lf 53328528777241)) (lf 5704818693) (lf 12986944728738332016672) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 1925295) (lf 138552693194836) (lf 1925295) (lf 1925295)) (lf 8781650092566125265038) (lf 1117020816129425576)) (node (node (lf 10335977619) (lf 3473785) (lf 10335977619) (lf 10335977619)) (lf 1482805) (lf 53332287332377) (lf 141303419117745)) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (lf 103915996946589) (lf 9298167940976811344076) (lf 14093884494345342271550)) (node (node (lf 123705863938193) (lf 125355600674856) (lf 123705863938193) (lf 123705863938193)) (lf 56630687883271) (lf 8302034753247350751392) (lf 3522847))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 123709085556881) (lf 110016382146554406048989228)) (node (node (lf 86321931657363) (lf 3473791) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 136904298930329) (lf 679987)) (node (node (lf 103914654638235) (lf 13087522846) (lf 103914654638235) (lf 103914654638235)) (lf 69823216672815) (lf 69825364451359) (lf 141304224686305)) (node (node (lf 88255274378863047984037892) (lf 12080472116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12101532535097922191368) (lf 13134568226422339960868) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 14228676692) (lf 127005875364007) (lf 127005875364007)) (lf 7315497029) (lf 62129454243941)) (node (node (lf 43432789811215) (lf 3506535) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040452263) (lf 16912449643) (lf 16040452263) (lf 16040452263)) (lf 12544200348022960848916) (lf 61029808201775)) (node (node (lf 47832446984211) (lf 85772107743256) (lf 47832446984211) (lf 47832446984211)) (lf 991273) (lf 51133398294557) (lf 7986798679)) (node (node (lf 999903581619609754) (lf 14227767331) (lf 999903581619609754) (lf 999903581619609754)) (lf 1441185969645944864) (lf 122609976598687) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 792726454291169416) (lf 16912449603) (lf 792726454291169416) (lf 792726454291169416)) (lf 5302181903) (lf 108807751488355205487820840)) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1777753) (lf 62129856913457)) (node (node (lf 118757994471572) (lf 131951596797976) (lf 118757994471572) (lf 118757994471572)) (lf 68723570860061) (lf 123709890977949) (lf 1711436586065690716)) (node (node (lf 2214797329) (lf 16644333688) (lf 2214797329) (lf 2214797329)) (lf 97926681115943859833552900) (lf 123710025179345) (lf 3293463))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 62128917192783) (lf 876643)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 8120967257) (lf 9445818464107209818288)) (node (node (lf 120409073885339) (lf 126454307012636) (lf 120409073885339) (lf 120409073885339)) (lf 851282596235411612) (lf 1826911) (lf 140754603065534)) (node (node (lf 303139) (lf 131952670539816) (lf 303139) (lf 303139)) (lf 127008023044231) (lf 9445746396616225063072) (lf 3227941))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992653) (lf 15301697636) (lf 12684992653) (lf 12684992653)) (lf 1008921229322190992) (lf 132507057823949)) (node (node (lf 117108525670547) (lf 85771570872336) (lf 117108525670547) (lf 117108525670547)) (lf 1556663) (lf 1117015867454554264) (lf 2040021)) (node (node (lf 8117414157133615939724) (lf 125354929586206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551866551) (lf 69825364353055) (lf 1157564759124345056)) (node (node (lf 99517145063557) (lf 138550545711156) (lf 99517145063557) (lf 99517145063557)) (lf 12175328519692063703106) (lf 61029942616103) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794255) (lf 108203214782563847118569510)) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 5704933395) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 100065222246416) (lf 117108257235077) (lf 117108257235077)) (lf 8120623157) (lf 8255168603) (lf 1876181)) (node (node (lf 52228882915351) (lf 136350046027806) (lf 52228882915351) (lf 52228882915351)) (lf 140200551768223) (lf 123710025195679) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 15301640259) (lf 1384489) (lf 1384489)) (lf 14832771277) (lf 7584161895)) (node (node (lf 96217938911367) (lf 3342701) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719377) (lf 138554572243056) (lf 3288719377) (lf 3288719377)) (lf 103367511432038939215151174) (lf 132507192058031)) (node (node (lf 84023517546404981246148614) (lf 98966247473176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4228358203) (lf 68725987057741) (lf 17249018089)) (node (node (lf 53328528793629) (lf 15033720928) (lf 53328528793629) (lf 53328528793629)) (lf 811075) (lf 1843297) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 876603) (lf 123159530176596) (lf 876603) (lf 876603)) (lf 14966989007) (lf 132506789404841)) (node (node (lf 7674638256168252833928) (lf 3506547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 6510288983) (lf 13577312605488242360368)) (node (node (lf 17044376608787) (lf 10469269532) (lf 17044376608787) (lf 17044376608787)) (lf 8389107741) (lf 123709890928797) (lf 1153060608667254972)) (node (node (lf 88521357631641) (lf 98967321215016) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 123709890961617) (lf 3293467))) (node (node (node (lf 1677795335) (lf 3440987) (lf 1677795335) (lf 1677795335)) (node (lf 3020201997) (lf 138552827412566) (lf 3020201997) (lf 3020201997)) (lf 6510223377) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 136903762043093) (lf 974931)) (node (node (lf 981886983952621714) (lf 138548935098396) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341883) (lf 69825498701911) (lf 141304359002353)) (node (node (lf 1368227) (lf 12080144436) (lf 1368227) (lf 1368227)) (lf 5973270597) (lf 55531981545509) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 12214689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1053962173398220994) (lf 131407143297191)) (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 136354877866086) (lf 7449468967) (lf 7449468967)) (lf 51133264076883) (lf 69826572574823)) (node (node (lf 7822230220957683957892) (lf 123154966773776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120623129) (lf 14832853147) (lf 8523817079)) (node (node (lf 86441664369572614550765582) (lf 11275624488) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 516157) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 3288670217) (lf 1925187) (lf 3288670217) (lf 3288670217)) (lf 8707854109071898083468) (lf 7584161893)) (node (node (lf 44533509398541) (lf 3285391) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583703085) (lf 139654889193596) (lf 7583703085) (lf 7583703085)) (lf 103367511432038939215052822) (lf 140203773452463)) (node (node (lf 1677910037) (lf 116558433779736) (lf 1677910037) (lf 1677910037)) (lf 12685107355) (lf 51132995575837) (lf 8523849851)) (node (node (lf 53328528793617) (lf 15436374118) (lf 53328528793617) (lf 53328528793617)) (lf 5704884293) (lf 106389051217826615441096736) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 1532077) (lf 15772319828) (lf 1532077) (lf 1532077)) (lf 16040714439) (lf 136904835899561)) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 5973401625) (lf 141303419363537)) (node (node (lf 10404224882845128286226) (lf 100066027552796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399665309) (lf 139103053717709) (lf 14093884496544902529086)) (node (node (lf 123705863954585) (lf 116559507521576) (lf 123705863954585) (lf 123705863954585)) (lf 5839052807) (lf 123709622460577) (lf 3359007))) (node (node (node (lf 1677860873) (lf 3342685) (lf 1677860873) (lf 1677860873)) (node (lf 11879686309) (lf 15033262176) (lf 11879686309) (lf 11879686309)) (lf 123709085573265) (lf 68727060930605)) (node (node (lf 46732801122309) (lf 3383707) (lf 46732801122309) (lf 46732801122309)) (lf 3691405335) (lf 136903762043033) (lf 1007667)) (node (node (lf 85837127663781805736280084) (lf 98966650126366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228243487) (lf 69825498701855) (lf 141304358904033)) (node (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (lf 7047094281) (lf 13134568226422340206628) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 138550679928886) (lf 100616656707719) (lf 100616656707719)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 12819243183) (lf 16108052592) (lf 12819243183) (lf 12819243183)) (lf 12544200349672429731908) (lf 69826572574767)) (node (node (lf 47830433718279) (lf 131951059927056) (lf 47830433718279) (lf 47830433718279)) (lf 3557105689) (lf 53332555817045) (lf 8523800679)) (node (node (lf 122608365592731) (lf 12215148598) (lf 122608365592731) (lf 122608365592731)) (lf 516129) (lf 122610245099679) (lf 3416479))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 16107724912) (lf 97318121824393) (lf 97318121824393)) (lf 7449747535) (lf 8121098345)) (node (node (lf 114909770817679) (lf 3408241) (lf 114909770817679) (lf 114909770817679)) (lf 62125695639569) (lf 14899937495) (lf 1974385)) (node (node (lf 119307817394313) (lf 126454038577176) (lf 119307817394313) (lf 119307817394313)) (lf 4094124085) (lf 105181121517887267174711324) (lf 8523833403)) (node (node (lf 2214830097) (lf 16107044899) (lf 2214830097) (lf 2214830097)) (lf 6778560517) (lf 12986944727638820388896) (lf 3211543))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 1925307) (lf 139652204838996) (lf 1925307) (lf 1925307)) (lf 1712209) (lf 1925227)) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 8120901717) (lf 9445818464107210014928)) (node (node (lf 120407194837147) (lf 117658213859356) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 9298167940976811344028) (lf 141304358756543)) (node (node (lf 123705863905425) (lf 126455112319016) (lf 123705863905425) (lf 123705863905425)) (lf 98531217821735768159698950) (lf 9445746397716005191840) (lf 3326241))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 132505178579089) (lf 110016824881924623630434348)) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730988573316399126) (lf 1117015867454570708) (lf 13651140118577370775602)) (node (node (lf 6936696433977169445004) (lf 116558836432926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216672799) (lf 69825364418639) (lf 141303956250849)) (node (node (lf 99517413531813) (lf 15772057652) (lf 99517413531813) (lf 99517413531813)) (lf 12101532535098593296392) (lf 1062977070777794724) (lf 3326251)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298439) (lf 14362001475) (lf 127005875298439) (lf 127005875298439)) (lf 7315628109) (lf 66527500755045)) (node (node (lf 43433863667727) (lf 3260777) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 16913358972) (lf 12819226767) (lf 12819226767)) (lf 12544200349672429617172) (lf 110620845065368920025317422)) (node (node (lf 47830836371463) (lf 86871619387416) (lf 47830836371463) (lf 47830836371463)) (lf 991257) (lf 68725718605853) (lf 7986798647)) (node (node (lf 999903581619609742) (lf 14228414548) (lf 999903581619609742) (lf 999903581619609742)) (lf 1597507) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915957412) (lf 16913031292) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7449862223) (lf 132506789404901)) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 53332287348821) (lf 62129856716849)) (node (node (lf 118757524668552) (lf 136349643374616) (lf 118757524668552) (lf 118757524668552)) (lf 4094074925) (lf 139103053766869) (lf 1711436586065690684)) (node (node (lf 53328528744465) (lf 16912449571) (lf 53328528744465) (lf 53328528744465)) (lf 117111747289221) (lf 141302345490649) (lf 3326231))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 4094042157) (lf 14362173526) (lf 4094042157) (lf 4094042157)) (lf 6510223437) (lf 1007723)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 4094074917) (lf 6510288921) (lf 9445818464106941382832)) (node (node (lf 120407194820755) (lf 10469859356) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429913260) (lf 53332690034775) (lf 140754602934462)) (node (node (lf 319523) (lf 136350717116456) (lf 319523) (lf 319523)) (lf 1035945575865442498) (lf 6913040483) (lf 3309861))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906349229) (lf 15772450916) (lf 15906349229) (lf 15906349229)) (lf 1080987069898670224) (lf 132507057823917)) (node (node (lf 86321931657349) (lf 86871082516496) (lf 86321931657349) (lf 86321931657349)) (lf 1499302) (lf 1794139) (lf 2039989)) (node (node (lf 8117414155484147122316) (lf 126454441230366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551866527) (lf 105784551419033653416149022) (lf 1157564758855909600)) (node (node (lf 125906229469349) (lf 139650057355316) (lf 125906229469349) (lf 125906229469349)) (lf 1695949) (lf 61029808365639) (lf 3195187))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (lf 1925327) (lf 131407277777095)) (node (node (lf 42333143965709) (lf 3375461) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259887) (lf 15435915366) (lf 4228259887) (lf 4228259887)) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 117110136316053) (lf 13087408144) (lf 117110136316053) (lf 117110136316053)) (lf 450601) (lf 6376087579) (lf 1876149)) (node (node (lf 86440483642843358226989070) (lf 138549069316126) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 860289795624386718) (lf 123710025162959) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 15302418532) (lf 2751782949) (lf 2751782949)) (lf 15906513101) (lf 8121032807)) (node (node (lf 113810124955783) (lf 3211631) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583703087) (lf 139654083887216) (lf 7583703087) (lf 7583703087)) (lf 103366625961301253300994070) (lf 140203907735759)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (lf 4228341811) (lf 53332555702301) (lf 17249018073)) (node (node (lf 2214846489) (lf 15301640227) (lf 2214846489) (lf 2214846489)) (lf 1614019) (lf 53332690051161) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 10994736881380318609442) (lf 125358553464916) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 16040730831) (lf 136904835915945)) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 66526963769431) (lf 13577312604388730732592)) (node (node (lf 32437673631771) (lf 10940022812) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 139103322218701) (lf 2089087)) (node (node (lf 88521357631633) (lf 100066832859176) (lf 88521357631633) (lf 88521357631633)) (lf 5839118407) (lf 141302345474265) (lf 3326235))) (node (node (node (lf 2751537159) (lf 3490139) (lf 2751537159) (lf 2751537159)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 7583965201) (lf 62129722662989)) (node (node (lf 29139004465157) (lf 3506557) (lf 29139004465157) (lf 29139004465157)) (lf 12685058197) (lf 119311441764505) (lf 974899)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 53332690001951) (lf 141304359002337)) (node (node (lf 1351717) (lf 13087703092) (lf 1351717) (lf 1351717)) (lf 7047012421) (lf 59930430971973) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 15772074038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1679437) (lf 130857454854342)) (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 51133264076869) (lf 62129856897103)) (node (node (lf 47830433718291) (lf 125353990062096) (lf 47830433718291) (lf 47830433718291)) (lf 434217) (lf 14967070875) (lf 8121147495)) (node (node (lf 122606352326811) (lf 12080021539) (lf 122606352326811) (lf 122606352326811)) (lf 4228358193) (lf 123710025097375) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 89464347790445215167578120) (lf 1597547) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1695823) (lf 8121032805)) (node (node (lf 82209907429036952849072140) (lf 3309935) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695672337) (lf 122610110881991) (lf 8855513644349823500462)) (node (node (lf 1677893641) (lf 117657945423896) (lf 1677893641) (lf 1677893641)) (lf 12819325083) (lf 68725718556701) (lf 8389615707)) (node (node (lf 6509830175) (lf 1925155) (lf 6509830175) (lf 6509830175)) (lf 6778626117) (lf 12986944728738600517664) (lf 3227925))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 1925293) (lf 131955623329876) (lf 1925293) (lf 1925293)) (lf 13893165199) (lf 136905372803241)) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 6510288981) (lf 141303419314385)) (node (node (lf 10404369013426366930962) (lf 10469531676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021045) (lf 121510330736797) (lf 14093884496544902398014)) (node (node (lf 88521223381137) (lf 117659019165736) (lf 88521223381137) (lf 88521223381137)) (lf 6912794631) (lf 141302345441441) (lf 3408159))) (node (node (node (lf 2751602697) (lf 3211615) (lf 2751602697) (lf 2751602697)) (node (lf 12685025453) (lf 15772418144) (lf 12685025453) (lf 12685025453)) (lf 132505178595473) (lf 68726792429645)) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691307031) (lf 123709622493337) (lf 811091)) (node (node (lf 85837127663781805736230924) (lf 100066161770526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8523341871) (lf 69825364451415) (lf 141304224751857)) (node (node (lf 55528894275589) (lf 125356405981236) (lf 55528894275589) (lf 55528894275589)) (lf 12101532535098593296452) (lf 13134550210374361710628) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (lf 5436448781) (lf 130857387475110)) (node (node (lf 17043571204103) (lf 3424615) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226791) (lf 16643981419) (lf 12819226791) (lf 12819226791)) (lf 12544200349672429731860) (lf 69826438291535)) (node (node (lf 47832447000599) (lf 136349106503696) (lf 47832447000599) (lf 47832447000599)) (lf 8120606761) (lf 68725987057755) (lf 8523800663)) (node (node (lf 122608365592719) (lf 1597475) (lf 122608365592719) (lf 122608365592719)) (lf 499761) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 16643981379) (lf 128104984289447) (lf 128104984289447)) (lf 6375989319) (lf 7584161833)) (node (node (lf 97316510998665) (lf 3441009) (lf 97316510998665) (lf 97316510998665)) (lf 7583703057) (lf 14497276102) (lf 62129856946257)) (node (node (lf 87971199090824) (lf 10201423896) (lf 87971199090824) (lf 87971199090824)) (lf 8389107771) (lf 123709890978005) (lf 2072701)) (node (node (lf 53328528777233) (lf 16107462768) (lf 53328528777233) (lf 53328528777233)) (lf 55531042086981) (lf 141302345490653) (lf 3227927))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430754) (lf 123159664394326) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 6510223439) (lf 893035)) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (lf 3557187605) (lf 5973385241) (lf 9445818464107210014896)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 9298167940976811278492) (lf 140203773386943)) (node (node (lf 1008894837821505680) (lf 11275165736) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127008023109831) (lf 9445746397716005126304) (lf 3178789))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611185293) (lf 139653010145376) (lf 11611185293) (lf 11611185293)) (lf 132506252353681) (lf 110016824868412175078228012)) (node (node (lf 117108257235091) (lf 3539327) (lf 117108257235091) (lf 117108257235091)) (lf 12752183462) (lf 1008925627905638552) (lf 2072825)) (node (node (lf 8117288054694580748428) (lf 117658348077086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216607263) (lf 52232641437727) (lf 1157564759124410608)) (node (node (lf 95119098552453) (lf 131953475846196) (lf 95119098552453) (lf 95119098552453)) (lf 12101532535098593280008) (lf 1892455) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 14362894422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7315496973) (lf 7047274597)) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583343) (lf 17046683755) (lf 16040583343) (lf 16040583343)) (lf 990910679573102740) (lf 110621361578709332567638062)) (node (node (lf 47832447049751) (lf 10200834072) (lf 47832447049751) (lf 47832447049751)) (lf 8120508441) (lf 53332555767885) (lf 7986667575)) (node (node (lf 999903581552459918) (lf 14362001443) (lf 999903581552459918) (lf 999903581552459918)) (lf 565315) (lf 140202699514015) (lf 3358983))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 17046683715) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7449731087) (lf 136904835916005)) (node (node (lf 7674638247921714299016) (lf 3539313) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 5973401685) (lf 62129722499121)) (node (node (lf 118757994471560) (lf 138548666662936) (lf 118757994471560) (lf 118757994471560)) (lf 4094074909) (lf 121510733455517) (lf 1711436586065559612)) (node (node (lf 6509830169) (lf 16912769148) (lf 6509830169) (lf 6509830169)) (lf 954875284410613892) (lf 123710025179297) (lf 3408153))) (node (node (node (lf 891803995215036551) (lf 3490135) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3288702989) (lf 15772336214) (lf 3288702989) (lf 3288702989)) (lf 7583965261) (lf 1941739)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 4094074901) (lf 66526963769369) (lf 9445818463007429755056)) (node (node (lf 837756402579759250) (lf 15771861020) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022429847708) (lf 69825498701915) (lf 1153061708313116862)) (node (node (lf 417827) (lf 138549740404776) (lf 417827) (lf 417827)) (lf 963883583311200390) (lf 106993846205060452603936802) (lf 3326245))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218125) (lf 131956697071716) (lf 15906218125) (lf 15906218125)) (lf 1080987069898653840) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 10939924496) (lf 99516339658901) (lf 99516339658901)) (lf 12752183462) (lf 6376104027) (lf 2072805)) (node (node (lf 8117414157133615890572) (lf 10604077086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015642808479) (lf 105785658228184424664121374) (lf 1157563659344281824)) (node (node (lf 125905424130181) (lf 12214362166) (lf 125905424130181) (lf 125905424130181)) (lf 1679555) (lf 108203214782563847118798918) (lf 3227955))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (lf 1794243) (lf 131407277777063)) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449485359) (lf 15772467302) (lf 7449485359) (lf 7449485359)) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 99516339626117) (lf 116557896908816) (lf 99516339626117) (lf 99516339626117)) (lf 450585) (lf 104576584825608357357961242) (lf 1745077)) (node (node (lf 86441664369572614550798358) (lf 139648580960286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1144019321196298414) (lf 140202833862871) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 15435874371) (lf 22542605918217) (lf 22542605918217)) (lf 15906480325) (lf 7047274537)) (node (node (lf 927837190414786694) (lf 3244399) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695688721) (lf 138555109113976) (lf 62125695688721) (lf 62125695688721)) (lf 103367511432038939215151126) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 10201096216) (lf 18143619768341) (lf 18143619768341)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 16712016089)) (node (node (lf 53328528793625) (lf 15302156388) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 53332690051153) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 1433773) (lf 126458065109076) (lf 1433773) (lf 1433773)) (lf 14027448463) (lf 136905372803301)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 53332287348761) (lf 132507192107217)) (node (node (lf 50029859676187) (lf 92369446043676) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 123709890863261) (lf 69827243663455)) (node (node (lf 123705863954589) (lf 11274838056) (lf 123705863954589) (lf 123705863954589)) (lf 6912860231) (lf 141302345474257) (lf 3440925))) (node (node (node (lf 1140924421) (lf 3178845) (lf 1140924421) (lf 1140924421)) (node (lf 7315365933) (lf 125359358771296) (lf 7315365933) (lf 7315365933)) (lf 62128917192721) (lf 62129722662957)) (node (node (lf 46731190509573) (lf 3539325) (lf 46731190509573) (lf 46731190509573)) (lf 103366241058964) (lf 136904298930391) (lf 1007715)) (node (node (lf 33537051025429) (lf 10940039198) (lf 33537051025429) (lf 33537051025429)) (lf 4228309023) (lf 69825498701903) (lf 141304358969585)) (node (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (lf 7047094343) (lf 59930162274341) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 139653412798566) (lf 7449468943) (lf 7449468943)) (lf 51133264076821) (lf 62129856897071)) (node (node (lf 17044108140551) (lf 126453501706256) (lf 17044108140551) (lf 17044108140551)) (lf 434201) (lf 122060556427418) (lf 8121147479)) (node (node (lf 122608365609119) (lf 12080930868) (lf 122608365609119) (lf 122608365609119)) (lf 4228358177) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 1925315) (lf 97318121824421) (lf 97318121824421)) (lf 5436465223) (lf 66527500738601)) (node (node (lf 114908697059469) (lf 3342703) (lf 114908697059469) (lf 114908697059469)) (lf 3288670225) (lf 122060287959238) (lf 9372026984762365821102)) (node (node (lf 84628054144109948558278664) (lf 123155503644696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104466222637210) (lf 68725718491165) (lf 8389615675)) (node (node (lf 2214830105) (lf 1335403) (lf 2214830105) (lf 2214830105)) (lf 6778691653) (lf 12986944728738600452128) (lf 3293461))) (node (node (node (lf 79187223900077411688054791) (lf 3473749) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1532079) (lf 136353669906516) (lf 1532079) (lf 1532079)) (lf 16040714383) (lf 1117024664621465828)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 66526963769429) (lf 141303419314353)) (node (node (lf 87421711769747) (lf 13087506460) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 139103053652125) (lf 14093884496544365527102)) (node (node (lf 123705863938201) (lf 123156577386536) (lf 123705863938201) (lf 123705863938201)) (lf 56630687948871) (lf 9445746397716005191888) (lf 3440927))) (node (node (node (lf 2751668233) (lf 3318163) (lf 2751668233) (lf 2751668233)) (node (lf 11879686285) (lf 131956428636256) (lf 11879686285) (lf 11879686285)) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307680279) (lf 136903762026649) (lf 811059)) (node (node (lf 88521223397525) (lf 10603749406) (lf 88521223397525) (lf 88521223397525)) (lf 8523341855) (lf 52232909938719) (lf 141304224751841)) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12101460473105837752328) (lf 13134568224772871192612) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 127004935774343) (lf 14227767363) (lf 127004935774343) (lf 127004935774343)) (lf 6241755205) (lf 1908841)) (node (node (lf 25840603766799) (lf 3457383) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 16644923512) (lf 11745419407) (lf 11745419407)) (lf 12544182333624451366932) (lf 69826438291503)) (node (node (lf 47830836371475) (lf 138548129792016) (lf 47830836371475) (lf 47830836371475)) (lf 335897) (lf 68725718605909) (lf 8523800631)) (node (node (lf 999887088878043278) (lf 1335363) (lf 999887088878043278) (lf 999887088878043278)) (lf 499745) (lf 140202699579599) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 16644595832) (lf 128104447402121) (lf 128104447402121)) (lf 7449731143) (lf 8121032745)) (node (node (lf 114909770817673) (lf 3457393) (lf 114909770817673) (lf 114909770817673)) (lf 91882494582086001678942224) (lf 14899929286) (lf 62129856946225)) (node (node (lf 972865490711117960) (lf 15771828248) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570860085) (lf 139103322218715) (lf 68727732019293)) (node (node (lf 6509830173) (lf 16643981347) (lf 6509830173) (lf 6509830173)) (lf 55531042021381) (lf 123710025212065) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 7583965263) (lf 909419)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834773) (lf 66526426865689) (lf 8892402629997261095088)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (lf 139100905906333) (lf 9298167940976408625308) (lf 140754603065566)) (node (node (lf 1335331) (lf 15771959336) (lf 1335331) (lf 1335331)) (lf 118211393151111) (lf 9445746397715736690848) (lf 3195173))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 1080987069898670284) (lf 139104396091621)) (node (node (lf 99516339626131) (lf 83572547584016) (lf 99516339626131) (lf 99516339626131)) (lf 12752183462) (lf 1117012018962530456) (lf 2040037)) (node (node (lf 8117414157133615939732) (lf 123155906297886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 69825364418591) (lf 1157564759124410592)) (node (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 745549) (lf 61029942616135) (lf 3244337)))) (node (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 15033172035) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 100344827939109294114897932) (lf 57731273498665)) (node (node (lf 96217938927759) (lf 3195245) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452239) (lf 17047576702) (lf 16040452239) (lf 16040452239)) (lf 1761367) (lf 140203907735783)) (node (node (lf 47832446984199) (lf 10939990040) (lf 47832446984199) (lf 47832446984199)) (lf 11511308763640348606488) (lf 68725987057749) (lf 2039929)) (node (node (lf 1318945) (lf 14362632278) (lf 1318945) (lf 1318945)) (lf 581699) (lf 8265145767599913156766) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3260747) (lf 1543577607) (lf 1543577607)) (node (lf 1044931881915957384) (lf 17047249022) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 100949364644900102929432590) (lf 128108608659625)) (node (node (lf 7674638256168252850316) (lf 3359091) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 66526426882133) (lf 13577312605488510992464)) (node (node (lf 972865490711117960) (lf 139648178307096) (lf 972865490711117960) (lf 972865490711117960)) (lf 8389107765) (lf 139103053766813) (lf 14020088513050138345532)) (node (node (lf 6509830161) (lf 17046683683) (lf 6509830161) (lf 6509830161)) (lf 1026932878448541828) (lf 123710025113761) (lf 3244315))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 62128917192781) (lf 1958123)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 3557072917) (lf 8120901657) (lf 1007735)) (node (node (lf 981886983952629915) (lf 131951865233436) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 53332690034719) (lf 140203706269886)) (node (node (lf 811043) (lf 139649252048936) (lf 811043) (lf 811043)) (lf 1035941177349128326) (lf 1876069) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3228003) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 136354743648356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5839167571) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 92368640737296) (lf 117108525703317) (lf 117108525703317)) (lf 450613) (lf 8255152219) (lf 2072789)) (node (node (lf 1302559) (lf 15771877406) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 123710025195735) (lf 3162371)) (node (node (lf 99517413499013) (lf 13087719478) (lf 99517413499013) (lf 99517413499013)) (lf 1794253) (lf 108203214782563847118798886) (lf 3277107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ab618c83091389 0x2abe1e484c30945 0x2ac61e785610945 0x2ace52084c51485) (w 0x2acc26784bf14a9 0x46408f80089567 0x1cc03c801a956b 0x7fc1a882e6956f)) (q (w 0x7e41734ab9820e 0x1cac3a64abb820e 0xdce38b8373157b 0x5ca55fc47f094d) (w 0x124a139c27304ea 0x213c560c7390dd2 0x222c3ca879711c2 0xebc31585f11112))) (q (q (w 0x1ba43a647978cc6 0x237c4434ac38dc6 0x1292563c8b3158b 0x12ba252c4ab0dc6) (w 0x23ac42a44ab8b2e 0x2372565c82d1593 0x2b3e4398acd91be 0x2b4e2d68ad18e72)) (q (w 0xbf256ac66d0a46 0xdfc3ac8ad78532 0x1d0c1a7835704aa 0x2b6e345874a95b3) (w 0x33e0b780cf02b9 0x57623f84bd0929 0x5be07981010035 0x236c56ec8eb11d1)))) (q (q (q (w 0x15dc39e874d15bf 0x22ca570c72b0e2a 0x1afc39c8ae3959a 0x2b9e37a89f895cb) (w 0x1c045534ae993ee 0x72c09e4aeb8df6 0x2bbe2ed85fc95db 0x2bc647488eb1191)) (q (w 0x2bce42a88eb1091 0x20ea57ac8df1031 0x13b44e74af791b2 0x23ac4384af99396) (w 0x16c457ec8e915f7 0x2c06579849695ff 0x22fe3cf88bf0de5 0x1ca2581c4c50b61))) (q (q (w 0x166c2594b058ed2 0x27a44b589fb160f 0x225c45c885a9613 0x2c361c082f49617) (w 0x1bb42f64b0f842a 0x2c4e1c082f89623 0x21cc58ac8df1095 0x2bee57d8854962f)) (q (w 0x2bec2514b198b56 0x2c7610a86109637 0x207c58fc87b10f1 0x16ba590c3990b62) (w 0x2132591c8f3163e 0x12643e38b25919e 0x16242594b2782da 0x128c37487489653))))) (q (q (q (q (w 0x7ec53d82549657 0x1d32596c1e103e6 0x23ac40b4b2f86d2 0x2cce30d8a669663) (w 0x48259ac8eb11b5 0x4144a84b378f66 0x70c0cb4b399292 0x2cf647588b09677)) (q (w 0x1bec5734b3f9122 0x27dc0828a4e9683 0x2d1637385ec9687 0x293a3c6c78d0f71) (w 0x2d1e37a87b98dfe 0x2d2638086ff13cd 0x21025a5c8710b61 0x9141fc87f110de))) (q (q (w 0x2d3e10982fa969b 0x10e621c843d1655 0x1fca595c1f305cd 0xbd23f9c2450f22) (w 0x21cc2d94b518426 0x2d56078813496a7 0x2aa202ec21300b9 0x231c3da4b578e2a)) (q (w 0x3f407f89e68f6b 0x1e443dd4b399672 0x2d6613582548f77 0x6a401c8df1005) (w 0x1d0a5adc9b9146e 0x2d7e2a78b5d8cfa 0x2d86428887b1011 0x2d8e44588b9109d)))) (q (q (q (w 0x16ca5b2c5ed092e 0x8543094b67962e 0x2dae10782f496d3 0x23a25b6c37904a9) (w 0x2d9c24d4b319662 0x2dc643d885096df 0x2dce0e781c312ed 0x232a5bac8cf1199)) (q (w 0x23ac4484b77962a 0x1d325bdc88516f3 0x15142e74b7d8e62 0x1fc63f8824496ff) (w 0x1d2c59ecb3d11d1 0x2e0e22586b09703 0x1c825c2c21505f5 0xb041204b8796ee))) (q (q (w 0x259c4b8801a9713 0x78c17d899292cf 0x2e2e46788e092e3 0x29925c6c5270e79) (w 0x1cac3318a5f0ece 0x1b125c7c73d0e82 0x29425c8c6631166 0x13344f34b93899a)) (q (w 0x2e5e36f873c972b 0x1cac38b8adf165d 0x2e6e2668a009733 0x2e525cec4cd1255) (w 0x2e7e37d86f9061a 0x2e8607d80f10035 0x23725d1c4cd1395 0xbfc5cd4af595ea)))))) (q (q (q (q (q (w 0x1bec5ca8ba3042a 0x4ea5cfcb9f0df2 0xbfc5004ba381a6 0x2e9e07d813e974b) (w 0x8545d4c30d1395 0x2eb60d6891a9757 0x1a6c1fc8af71149 0x2ec64678858975f)) (q (w 0x2ed62518bb391de 0x21d45dbc8cf1061 0x16c45ddc3f31773 0x1e5441883f2977b) (w 0x2f064638784977f 0x9525e1c0090fda 0x20f21a6c34d06a6 0xd4e1fc80091782))) (q (q (w 0x1cf2568cad10b51 0x1cf25e0c79311ba 0x2f1e2d98bc5959e 0x17aa5e4c8c71079) (w 0x158c2514bcb8dce 0x20ba5e7c715179b 0x143a5e8c84b11be 0x24925e9c1530a7e)) (q (w 0xd5c12a4bd585fe 0x79c2f64bd7869e 0x2f6e57e874c97b3 0x2f761b7856b0b62) (w 0x66c0cb832d070d 0x1e3e3c8878e870f 0xfe43d388d71071 0x2f7e37685e88f23)))) (q (q (q (w 0x1e4c42588870926 0x2f8656488da910f 0x2af25f1c87b10b9 0x23bc2d6873d071e) (w 0x1e7c3ca887111b6 0x1c54251885510b2 0xe3e28f872b08fe 0x1ce23cfc1e70f2d)) (q (w 0x3a424a4be58e56 0x2b3c2d94be78a42 0x249410a892097d3 0x1bec49182ff061a) (w 0x1d5c256872897d7 0x2fb658d85ac895b 0x16b25f7c30713c1 0xc045014bf1962e))) (q (q (w 0x2fd638e84a297e7 0x2fde5038663141d 0x16ca5fac47f17e9 0x2f142d64bf988c2) (w 0x1b6c13886d2978b 0x2ff657d85ac97f7 0x2fee3698bfb0d0d 0xcfc5ffc66b0e75)) (q (w 0x300e43d88349803 0x1bec602c30f17dd 0x30261d78492980f 0x2382605c0df1291) (w 0x1ba424a4c0d964a 0x23844288c0f8e7a 0x201440487950f32 0x1e1c3c28008900b))))) (q (q (q (q (w 0x1e5442684948f0f 0x304637b8a568f2b 0x2bcc5e64c1383ce 0x2f3623f8715092a) (w 0x274260ac4530da5 0x10943434c178dee 0x27ea343c6d50db6 0x5440cc4c198df6)) (q (w 0xe3e2b1838e9837 0x22ba60ec3af13d9 0xebc5034c1f8fe6 0x308e20c87389843) (w 0x2402612c0d30935 0xc5c4e14c2788c6 0x20363cd880c9853 0xc1c4e1821513c1))) (q (q (w 0x2fac37d830f062e 0x30ae1af874a97d7 0x30b6230863507e5 0x9123cdc79b1015) (w 0x2ee42d9480b9786 0x30be18789c29787 0x12523f6c7ed0489 0x1b9c2f44c31981a)) (q (w 0x30d641e83f89867 0xd2e1a8834b04a9 0x1cf257acaf50e81 0x23742498c378dd2) (w 0x22da3c9c7931096 0x30e643b88b79172 0xfb261dc5b30d8a 0x18ac61ec5b31772)))) (q (q (q (w 0xb9a61fc461075e 0x1bb42f68c4183ca 0xebc31583ec9887 0x1d843b38aa2988b) (w 0x2aac3b68aa48ec3 0x54c2874c478ec2 0x14845b74c498b2a 0x3136562882e9897)) (q (w 0x302a419c8b91065 0x1bac3a64c0b81c6 0x1ef658a87bc989f 0x22628c51d0925) (w 0x16b23bfc7810efe 0xd7c17c47818a42 0x1ef63de849498a7 0x2e3e46e8b8f1821))) (q (q (w 0x2f3a617c6fb185d 0x2f3a5fec56317fa 0x14844a54c5588fe 0x1a6c1b18c1e98af) (w 0x31663a4874d051a 0xe9c36d844107b9 0x1e663cc88e498b7 0x1d7a62ec33f0e75)) (q (w 0x15642594c5f8702 0x318e04580be98c3 0x1294632cafb0b61 0x31a616180be98cf) (w 0x277a017c02f0035 0x342635c9cd0ac6 0x3e607c8c6d829e 0x954637c37b0ebd))))))) (q (q (q (q (q (q (w 0x304046847698e3 0x20b2639c1cd0172 0x11846324c7591d6 0x158c5008a0f18aa) (w 0x31e618689dc98ef 0x273263dc30d13bd 0xc344a34c7d861a 0x31e637a8c7898ff)) (q (w 0x320643d888d0be1 0xe22641c0790175 0x31e2642c14f02aa 0x2d02643cb41042a) (w 0xbfc4e24c7998f2 0x322e03f80c09913 0x67c0d6838712d9 0xf0c17f8a0318ee))) (q (q (w 0xe9c1ee844d0892 0x1b6a1c3c74500b6 0xbfc50a4c778eda 0x323e17f8a12991b) (w 0x11fc2908b6717cd 0x284c17f8b409923 0x1ca2643c6f5190e 0x70c09c4c9389d6)) (q (w 0x2f1264bcba1192b 0x15ac64cc33f035a 0x126a64dc72b0a3e 0x325c426894b01d2) (w 0x1cf447088cf1842 0x1cac64d896d067e 0xbfc5008a150a3e 0x2e7c02d83a703c6)))) (q (q (q (w 0x1be437b8c8717d6 0x34c24a4c9b8e4a 0x15640c78ac30272 0x12cc63e4c9d86be) (w 0x233c476884d193a 0x1cf446e88e111be 0x31ec19f851f071e 0x1c9437c83c31752)) (q (w 0x32743958c7a993b 0xdbc3a64c9d85f2 0x344017817a993f 0x4ec1c4832d0652) (w 0x147c29389511742 0x68c5e2402f8a22 0xbc64c417b868e 0x1c9437c83a705f2))) (q (q (w 0xbe63d856b0e56 0x25a2650c6630e71 0x86464e802f061a 0x16c0f18c9b042a) (w 0xbe6438beb173e 0x1bcc34d81df183d 0xcdc16b8433051a 0x2af432a82670d6a)) (q (w 0x1ce439e85a90e92 0x236c43888ef1186 0x217447588cf10f6 0x31545e6885510b2) (w 0x147c395871508fe 0x307e0db8bc490bb 0x16a242ec56310b9 0x85463d4c9b95f6))))) (q (q (q (q (w 0x327602f813498f7 0x20c40ae8c2d01a6 0x21d446f88cf1096 0x30b623085a910e6) (w 0x2c6a651cbb10945 0x6b464c85ad0dbe 0x31ec6464b1b8aca 0xf0c23f8b1a98f7)) (q (w 0x2c6e643851f173e 0x2e3c46f887317f1 0x2c6c52f833f035a 0x147c0178767173e) (w 0x2bdc4364b1b990e 0x2246414af787f2 0x11846228c109907 0xcfc5c788df105e))) (q (q (w 0x2e3e28f83c314be 0x5d4136832b06b5 0x4fa608c0bf02fa 0x1d7a05ac0b50e4a) (w 0x78c127821d06f2 0x25e43cf89689933 0x32641ad8177029e 0x1bdc05a80c100fe)) (q (w 0x320c00d8c110116 0xb4439a81e31742 0xd6e03f8c7e816b 0x2ec148826f18e1) (w 0x9be4a0835b0182 0x67c28f81e3016a 0x1f400d435b836e 0x240a608c135029e)))) (q (q (q (w 0x23ec0cd838105fe 0x1104226855106b6 0x10141fd84030892 0x168c02d83a707ba) (w 0x6fc0cf84890e6a 0x29e14b80a686b7 0x320c00d814f032d 0x31c62248441089a)) (q (w 0xbc58d860b06b5 0xd6e6438b9f17d6 0xf74638c3a718e1 0x257c4c0891318ff) (w 0x67c0db81bf06b6 0x2fac02d83a703c6 0xd6e58d802f0ece 0x26044a084611921))) (q (q (w 0x2762641c1c9039a 0x20c05d846100fe 0x233c3e3816d061a 0x2f9c0748c91109a) (w 0x20e19f847f0a3e 0x31c64af8c711301 0x112402d83a70169 0x31c4137844d0882)) (q (w 0x11342a88c830106 0xfec20184490882 0xe9c0f183dd080a 0x1cd42d1860b00b6) (w 0x2c6c5c7851f0912 0x2e7c5f5802f0ece 0xe62041c35b190e 0xd7c48680b5856a)))))) (q (q (q (q (q (w 0x21ec40f875f0dee 0x118461f85b310f2 0x2e7c30583c30a3e 0x29f2137cc87067e) (w 0x212c24983af0dee 0x118c2d9887311be 0xf74224826f1226 0x147c5cf805b074e)) (q (w 0xbfc507426f990e 0xd6c041826e9637 0xbc3b38b8f08fe 0x3042041cb9f190e) (w 0x11341ee426f9742 0x28021adc05b074e 0x20c17f86f91756 0xbfc17c8a008107))) (q (q (w 0x2e3e27584b30ea6 0x12ca5d5c1ad187d 0x11844c04c1189d6 0x31c62d485ad035a) (w 0x124c37b82f91841 0x2394425873d0dd2 0x21e4439887b11be 0x166c3a982ff18e2)) (q (w 0x1d9c28f8c110ab2 0x20c37c8b8f067e 0x321c5f58b9f005e 0x27b45d5896a805f) (w 0x27d427586f7160e 0x20e28f86fb0ece 0x15644a48343183d 0x124a5c7c4b3192e)))) (q (q (q (w 0x237c479884b1586 0x16b443c887310f6 0x25ac2b5836f035a 0x78c37b8c1d171e) (w 0x1cac28f805b074e 0x20c27586fb13f6 0x1be44f340838786 0x2e7c37d8083171f)) (q (w 0x20e0178c8717d6 0x270c5d5c30513c1 0x307e01782110432 0x25ac4a48c7f1201) (w 0x67c0d681b7037e 0x31c602d83a703c6 0x27b463fc8e51941 0x1b7c43c86f710f6))) (q (q (w 0x11fc28f8bed0b5a 0xe3c3af89fa9907 0x279c6388c830ab2 0x325e4f483c30df2) (w 0x252459d81c304dd 0x21ec40f83990686 0xad423385b310f2 0x90413a80b884df)) (q (w 0x24040e482bf00fe 0x95410e835b04de 0x325c637835f0702 0x320c2ac856512d6) (w 0x1d9c4fa8c1f18e2 0xf0c0f1838f13f6 0x2e7c305805b074e 0x279c643851f13e6))))) (q (q (q (q (w 0x27a43048beb0df2 0x295a017c02f0106 0x322a041ca5f0f2e 0x1bec017426f858a) (w 0xe3c1c389e8805f 0x32344fd435b8786 0xe1c529435b86b6 0x1d5c5fd835b13ce)) (q (w 0x10141fd84490882 0x1ca437b84eb07ba 0x16c1d386fb0df2 0x2fac5cf860b0c12) (w 0xd6e0178c870e6a 0x27d44e1819f1859 0x11fc2b1885d17fa 0x304c4e643878a3e))) (q (q (w 0x17d41c389e90106 0x20e28f84eb0786 0x2a0c552879f13bd 0x20e28f808313f6) (w 0xe1e3a48b3d0d81 0x21642f586ed179d 0x23bc47588cf110a 0x314c3a6479f91d2)) (q (w 0x18c40f3872b0f3e 0x272c2b187150cc6 0x29045228a53149a 0x1d5c5fd808313ce) (w 0x10141fd84490882 0x1bdc37d84eb07ba 0xf0c10a86f90e52 0x182c304805b074e)))) (q (q (q (w 0x321c39a8beb173e 0x1cac59741e7805e 0x129242ec7150ac6 0x233c0f48859156a) (w 0x1e1442e88ef0f3e 0x28041fc883d118e 0x158c5248a171332 0x198c56885230a2a)) (q (w 0x118431a85630e56 0x1bdc5224785949a 0xf7421687850f3f 0x316c24f83a70786) (w 0x1e1637c805b093e 0x1be43c28c931481 0x1e1637c89cb14a6 0x1b6c37b86fb0105))) (q (q (w 0xe9c27583dd0882 0xa543ac87850e52 0xd6c148821100b6 0x2e7c5f5802f03ce) (w 0xbe64386090c16 0x29d4041c4f10e51 0x1d5c22483dc83cf 0x79c1adc3a7095a)) (q (w 0x13044f441e780b6 0xd6a256c92313ce 0xd6e305860900b6 0x24fc50a83011831) (w 0x182c01781e706b6 0xc4c60c43018c12 0x24fc180821513be 0x182c30481e706b6)))))))) (q (q (q (q (q (q (q (w 0xea424e41e7805e 0xc0637385110bd2 0xc4e37d8c7b13f5 0x1d041adcc0d0925) (w 0x1bec4f5460b875e 0x20f650282ff0f0b 0xc4c3b4802f042a 0xc343c2485983ce)) (q (w 0x1da40178859139e 0x17a20f3c1e70626 0x23ac44243138dc2 0x21e62bb8c9e90b3) (w 0x57455acc0d0e79 0x2b461a380e90a5a 0x2e7e36d84250da9 0x1b025f5c2970151))) (q (q (w 0x8943004b819702 0x21ec44688990bda 0x27b41f885db106a 0x17f2112c627183a) (w 0x14b40ae4bfd8dda 0x306634587489827 0x2d3260fc52d0929 0x23a2616c145028e)) (q (w 0x233c4774c5b90b2 0x91c125838898e3 0x320e045817c98f7 0x2782643cbd107e9) (w 0x2222645c6fb05f6 0x325e39d8c939716 0x16142574c998be2 0x32962bf84ae993f)))) (q (q (q (w 0x329e1d78b11092d 0x32a636c86070db9 0x32ae55f8af30929 0x1d6a656c87b1131) (w 0x11944804caf8b1e 0x4be3de812e9963 0x17fc39d8b351121 0x209a3dec5db0cc6)) (q (w 0x30c439e482791b2 0x12a2618c52d166b 0x32d63018cb39616 0x224a41accad1069) (w 0x41c5ad4cad91be 0x126c296896101ee 0x16c17d4cb781a6 0x1abe22586ae9973))) (q (q (w 0x5f265dcc4d07e1 0x14b4173896104ea 0x213c39c8cb70a22 0x222c46788b911c2) (w 0x2d3265bc5f11112 0x180265ec6950d2e 0x2b2c1f84cbf8dda 0x22d646788b49983)) (q (w 0x4f2661c295043d 0x32e46614cc580a6 0x330e25a82fb05f2 0x4f409d81cf0215) (w 0x87c008800b00a6 0x331e17d82f9052a 0x1ef6395868b0f79 0x12f40ae8af30951))))) (q (q (q (q (w 0x332623f87190792 0x1b02665c57706e5 0x1b9c2fe4ccd958e 0x3346606873e999f) (w 0xed43368cd38932 0x2226467888899ab 0x5aa66bcb630bd1 0x31c444a4cd9828e)) (q (w 0x225e45c889698e3 0x1804656ccad1095 0x337625e849699b7 0x330a66fc47f183a) (w 0x198c39d4cc392e2 0x338e25e89e899c3 0x32661d786631931 0x32063318c8110a1))) (q (q (w 0x33962f88c930e7d 0x182625a860905f5 0x8b4673c20505f5 0x8b647488eb0fce) (w 0xbec02980310101 0x222a3f3c13d0272 0xc409c488b9172 0x190439448e9827a)) (q (w 0x3f41734ce98ee6 0x4e40798ab699d7 0x20c255bc1d3027a 0xfd43628831916a) (w 0xbda676c06d08ca 0x2e2c4664cef8432 0x33c6390873d1717 0x2b244644cf38e56)))) (q (q (q (w 0xf2439084a519eb 0x2bc43904cf78992 0x1c8467a84a699f3 0xcba67dc4bf08fe) (w 0x2ecc55f432f82a2 0x1c2c67c8abc99fb 0x33fe27084b299f3 0xc6018803305cd)) (q (w 0x1252620c0d31881 0x4f25bbc72116ee 0x1a2c5234d0189d2 0x11fc52c4d03949a) (w 0xf2452f4d05948e 0x215642c88549a0f 0xf241d784a90bda 0xa4c5ac48598bb6))) (q (q (w 0x15dc67e8cca96b3 0x2582665c71d023a 0x33f606980fd183e 0x33ea684c0550c21) (w 0x2b8c3624cfb8e1e 0x1e3c0044d0b8e72 0x343625e8cca8f1f 0x12c2687c72b1a15)) (q (w 0x1b41fa4d118b0e 0x345610d82fa9a27 0x66a68bc3c90c05 0x2740604d19813e) (w 0x347638a88789a37 0xa5468fc3290711 0x1d14690c2fb05f2 0x1a9c34f821e9a47)))))) (q (q (q (q (q (w 0x5aa692c75905ee 0x215c3e384a30306 0x212c42688df119e 0x33240ae83c91a4f) (w 0x298438c847f097a 0x86c2968d111516 0x34c0b78b431972 0x28dc168813b05f6)) (q (w 0xd0c6918aa91306 0x67c0e581cf12c2 0x1d5a694c3051422 0x1a7c13d86d90b7e) (w 0xdfc029821f06ba 0x34a417c82fb0652 0x28441118d231552 0x73c0e58735060a))) (q (q (w 0x2b861b78ae09a53 0x8025b6c37f16d9 0xb9c09d87050066 0x34b6296873c9a57) (w 0xbe463d8d2b1686 0xe6440c88df11ba 0xb443a2872b06de 0x202697c3431306)) (q (w 0xb9c09d81ff00a6 0x5741e48cda83ff 0x1c1453f8cdb8bb6 0x34445308a8b0e32) (w 0x2d0c65c821b0a5a 0x9540ff80d302de 0xbec1bf8379040a 0x34a46978aa905f2)))) (q (q (q (w 0x28dc54b82d10446 0x72c0cf83051422 0x34a60e981cf12c2 0x1a7c698c6271515) (w 0xca41ae827b0daa 0x1cd46918aa905f2 0x348e30b81cf0396 0x7fc0b7821b1a61)) (q (w 0xbec1bf837904aa 0x348c6978aa905f2 0x28dc54b82231a52 0x72c0cf83051422) (w 0x7fe0e7896103a6 0x9b4163824f06b9 0x187c38c8cda849f 0x14b46888a8b14c2))) (q (q (w 0x2d0c53f8cb90436 0xb9c38280d302de 0xbec1bc8b59040a 0x93c6978aa905f2) (w 0x2a5c168822303fe 0x1cd41828a11146e 0x25840e981cb033e 0x14b43a041ff839e)) (q (w 0x93e53f8a4f0cc6 0x237c382870711ba 0x23761af83991032 0x1c1c1274cdb8686) (w 0x237417c424f8e0a 0x25841a181ff1542 0xc14508819f039e 0x7fc55b87e683ff))))) (q (q (q (q (w 0xc145088a370446 0xbe414a82fa83ff 0xe6459887508fcf 0x20c41f948dd8d16) (w 0x2cc6232868b0d86 0x24520ffc1ff15d5 0x28dc0ff82af156e 0x34462ed85fe83ff)) (q (w 0x11fc25f8b87183d 0x33240c184a29a47 0x22d446641838792 0x23362c384b2916b) (w 0x7fa694c8cb0e41 0xbd20ffc6fb0632 0x34ce1028d3186be 0x72c6908c7b1a55))) (q (q (w 0x4f2690c2f90272 0x5bc25980530b82 0x348e3878d229a57 0xbe269ac7451a41) (w 0x1dac5538aa119b6 0x258469a8aa90eca 0x336e09c819f039e 0xbec697805315d9)) (q (w 0x6cc0b78aeb05ca 0xabc66d80fd12c2 0x28dc55b89150446 0x237c425815c85cb) (w 0x14b41af83991032 0x1d9455382f90686 0x25840d982e51552 0x336c06980fd1686)))) (q (q (q (w 0x88c55b8915055e 0xbea172ca3705a2 0x23346904ab79a56 0x28dc1728a61156e) (w 0x7fe0ff82230632 0xb9615882af1225 0x7fa116c06d0459 0xc1450841ff8df6)) (q (w 0x7fc37d8ab78632 0x2086411882083ff 0x336e47a8b438732 0xdf417a82970335) (w 0x348623286c4852f 0x1d5a695cb6d05f1 0x16e634f8ca90b72 0xf24654c5db0c01))) (q (q (w 0x172e2e581349a5f 0x15dc43c8bb3094d 0x93a5d9c7150e56 0xd2c4b0852d06b6) (w 0x124a127ca970662 0xd2c4b0852d156a 0x8b21adca970662 0x260c48a8879055e)) (q (w 0x8b638a81cb03a6 0x198c05f84751541 0x9ac13a80d10322 0x2045ad8c7b196e) (w 0x4d401980530402 0xd6c17381e5045a 0xbe411187450e56 0x18c41d787e705f6))))))) (q (q (q (q (q (q (w 0x20623f870514fe 0x16e20c8c7191a5d 0x93c550422d8ed6 0x224c0c88a8b045a) (w 0x14b4249884b11be 0xd2c136827b12c2 0x81423f8a970972 0x93e3828a7f075e)) (q (w 0x87c36e80530b95 0x13c43b5822d0ca2 0x25840e9817c845b 0x33b4288852d122a) (w 0x2a8415886630f2e 0x9ac13a8277045a 0x2db412782e703ca 0xebc31880811552))) (q (q (w 0xbe417d87e714fe 0x2a5c25c82230e0a 0x293c57584e914c2 0x1cf2040c4ed09e2) (w 0x1c640c1422d8e56 0x86c0d08a8b02d6 0x2aa458982fb1306 0x215c47087c7045a)) (q (w 0xd0c29688df119e 0x33f44b0884b109a 0x20406980fd02de 0x293c530847f15d6) (w 0x13a455b8319146e 0x7fc25c84f109da 0x5be1e483f08103 0x60e4488c7507e1)))) (q (q (q (w 0x125a0ffc191075e 0x233c44a424f9902 0xc5c37d893a86b7 0x25c2040c0810632) (w 0x1bec4dc45b985d2 0x20604083190b97 0x4f447480530035 0x212e0748c1e8f8f)) (q (w 0x2a2a426c47f1955 0x128a448c4a30792 0x15dc65148958792 0xc344fb48cf91de) (w 0x1ab251bc3190102 0x34942c582990c0e 0xa6617b875b0eb2 0x181e3318af50731))) (q (q (w 0x12f438c83c90449 0x89467489ee844b 0xd7c30389f500da 0x14b457089fb0532) (w 0x27b44f38343055e 0x25ac4a489011682 0x1ca4040822313e6 0x86c18686f90dee)) (q (w 0x88c37c82fb198e 0x67c51b84f10102 0x8960e981cf0396 0xdbc3958cdb10f1) (w 0xb941a182998e2a 0x25ac4a489f913f6 0x1da43b78773061a 0x72c0e781d3044a))))) (q (q (q (q (w 0x89651b8081033e 0xabe42887990e81 0x198c66f83430a5a 0x33a45d089f51292) (w 0xbec66380d300a6 0x27b44f38139027a 0x20411189e513f2 0x1be437b86f5044a)) (q (w 0x8961868a3709e2 0x1f42172c72b1931 0x182466147999046 0x1f4627882e90e52) (w 0x181a428c4f10965 0x27b40d083430a5a 0x3d437b894913ce 0xdbc17d87c701e2))) (q (q (w 0x16242e0896b0272 0x27e44fa88510562 0x1da43b7877313f6 0x88c4f289e90fa2) (w 0x89451b84f10102 0x8960408bab061a 0x892303c72b0e95 0xf0c25a4225861a)) (q (w 0x1f1e18b89228edf 0x8961868081044a 0x204112830d131d 0x8963878b568103) (w 0x252a3e8c72b10f1 0x2562428ca130686 0x20a243cca8d0686 0x284a414c3f91792)))) (q (q (q (w 0x2a0251bc985023a 0x15dc55e4ab5875e 0xe413a820095eb 0x2d5e02b8bea8073) (w 0xe202bc057014d 0x197c358403983c2 0x1ab632f86ac814f 0xf7a1edc3a707b5)) (q (w 0xe9c1ee43df874e 0xef61d283bc87bb 0xf021dfc3a5077d 0x78c10e43a5874a) (w 0x8860f18220843b 0x1a1210fc1e3043d 0x78410043c18cba 0x80e0f082028403))) (q (q (w 0x2d62342c65f1705 0x197c35741e183c2 0x19d632a86748d5f 0x19c2339c6550ce5) (w 0x76c10546718caa 0x8360ed820c8417 0xee2167c1dd059d 0xe7c1e943b9873a)) (q (w 0x7be0ec81ee87a7 0x1a6a34ec6570d39 0x19642ee469b8cae 0x7c60ec81f08bbb) (w 0x642358c4bb18a9 0x1c6455741918c3a 0x2d663898ada955f 0x1d32558c7191561)))))) (q (q (q (q (q (w 0x1c5c5974b838e16 0x1f4638a87d0965f 0x2bd25d0c70b19e5 0x12ec5e64af58e2a) (w 0x2f2625d8c909757 0xb923dec6190f79 0x14a466a42e58c56 0x10e62b98438979b)) (q (w 0xe3a5f5c4cd187d 0x149c0bd438f8976 0x30fe38c8cb482f7 0x33b262ac71919ed) (w 0x18ac64c42b38566 0x237638988dc98eb 0x2cc2640c6571979 0xba46614b318c46))) (q (q (w 0x216638c88589923 0x223c5c78b0011 0x1e2400447838f06 0x1e263ce804e8013) (w 0x912027c7a1009d 0x1fac122479d8fd2 0x9163f782448f43 0xb3a3f4c7fd059d)) (q (w 0x1fec16747eb8ffe 0xc9e4098326859f 0xfe23f7c83907f1 0x20fc1fc47fb9076) (w 0x1ffe42083f88ffb 0x107a1fcc84307f1 0x211c21f441f908a 0x204e4308506887f)))) (q (q (q (w 0x141a41cc8650a0d 0x21fc2ee450790c6 0x20fe44185dc9077 0x1bca2eec8810bb9) (w 0x231437948419182 0x1bce46186f29087 0x1e223e5c8eb0f95 0x23ac21f478991d6)) (q (w 0xc9e46f8326887f 0x204a20fc8df083d 0x237c420481391be 0x13e45c804e9083) (w 0x1f2241cc87b1071 0x208c3d447c99046 0x1e7646b879c8f53 0x1f5a3f7c8d70fdd))) (q (q (w 0x236444f47d791b2 0x1e0e46c87829047 0xb3a3d0c8d90f41 0x23643fd42cf91b2) (w 0x1eb646387ac8ff7 0x1f823ecc8c70fb1 0x231c40747e1918e 0x20ae463882a901f)) (q (w 0x20ea3f4c8c70fd1 0x22ac454483b918e 0x211e455889a908b 0x912004c8ab0011) (w 0x22ac3fe42459156 0x1ebe43787ae8ffb 0x1e2a3e1c86f0f85 0x21bc3ff478b90de))))) (q (q (q (q (w 0x1f7640a87dc8fff 0x1f923e2c8150f89 0x20543d847e5902a 0x1f4e40a87d28f63) (w 0x6a40aca2f0035 0x265400d44018802 0x218e516801a90c3 0x6a1cdc39b0035)) (q (w 0xff400d43a7874e 0x101e203801a87fb 0x6a432c9c90035 0x286400d486f944a) (w 0x21fe51d801a90f7 0x6a440ca3f0035 0x287400d48839466 0x227e4ff801a9137))) (q (q (w 0x6a454ca290035 0x288400d48ab9252 0x23064f2801a9173 0x6a461c9050035) (w 0x64205401b929e 0x3e007840a8033 0x205200ac0150815 0x75c430440b9362)) (q (w 0x21864d78862902b 0x20fa1cdc9970735 0x77c2ee483f83be 0x20ee0ef883a8bbb) (w 0x21ba431c98b10c9 0x266c43d4865934e 0x21ee4de887e90df 0x220a43fc9c11101)))) (q (q (q (w 0x267c44d4881936a 0x226e4c9889e9107 0x22aa44fc9ab1151 0x268c45c48a9923e) (w 0x22e64c788c09157 0x6a460c8fd1185 0x1c4c3de401b928a 0x10e638a84388f7b)) (q (w 0x3152461c1ad17b9 0x18d415948c58c4a 0x216630e88588567 0x231e19e833f12c5) (w 0x3c00a801916b5 0x349c66448d7952e 0x11fc07483471096 0x5246cc52d0792))) (q (q (w 0x348246fc5810b16 0x2782475c2b50cc6 0x27ba47ec3090622 0x1a7c36a49058792) (w 0xa741c249298c86 0x1ffa1c2c7570eb6 0x27ba4a7c5750ade 0x2a0a4cac9f50d16)) (q (w 0xd9c50a4997875e 0x18a450749af86de 0x18b44bc49b1940e 0x27063168a06936b) (w 0x2afa4e4c62d1489 0x25224f2c70f097e 0x173a4ffc33f0686 0x18b44f64a1988d2))))))))) (q (q (q (q (q (q (q (q (w 0x28863168a80943b 0x8f417b837903c1 0x289610a8643047e 0x236625e871911b1) (w 0x2b343a0830119c1 0x23ac33188b3158a 0x1c8445a86c48603 0x183a45ac63308ca)) (q (w 0x28b634f8a29842a 0x136c5fc4a2f8c92 0xb9c01c817c9467 0x120c24083528073) (w 0x28fe06f849a9477 0xfd25eec46107e9 0x34c6214bc39786 0x2c54562849b0926))) (q (q (w 0x310e2ac84b697f3 0xfe25bec55d16f9 0x16b222fc45908be 0x15643ab4c558abe) (w 0x1b02651c6891933 0x2f4a655c6550cae 0x3dc6364bd38b26 0x1ffc4508674996b)) (q (w 0x32f657e85ac996f 0x330e289855d16fa 0x16b266ac5130925 0x1d6a66dc5130aba) (w 0x144c62a4ced8b36 0x2b74561849498ab 0x16b44398871162a 0x33de2c888d699e7)))) (q (q (q (w 0xfd267ec2070c01 0x164c46b48319062 0x2240614d218b32 0x1bc1d783f49a4b) (w 0x176c34585fc9a4f 0x27404580b89a5f 0x34de22780a89a6b 0x7640ef85eb1349)) (q (w 0x28e433185e89a73 0x34ee1ce83a31446 0x338269ec51f0b65 0x196c39c4d3f8e56) (w 0x350e397873c9a83 0xa1c3a543398672 0xe742494285850a 0x22743394d458742))) (q (q (w 0x97c2098d478fde 0x19546a34d498caa 0x1d5a6a5c25f1a8f 0xe043ad4d4d8ec6) (w 0x35463b1875a9a9f 0xc9619287e90fd9 0x1d023f4c6551a81 0x221a12dc66f04b6)) (q (w 0x350a6a0c66d076a 0x12c3004d53866a 0xa1c1418d109aab 0x356644588d09aaf) (w 0x35526adc43b0bf9 0xe046764d558092 0x35762ed85e899db 0x357e20b841b0be1))))) (q (q (q (q (w 0x1d226b0c41b1a95 0x2e0a6b1c65b0cae 0x17a26b2c3630e66 0x1c1c5284d678836) (w 0x35ae2ed8d549ad3 0x166c4b64d6d8e1a 0x32a63868ca89adf 0x22fa6b8c06f07e5)) (q (w 0x1cea6b9c7370bc2 0x35bc50a4d759866 0x1d7c34f877c9adf 0x1c046b44d778eb6) (w 0x35e660188d29ad3 0x35ee2078413110d 0x35f632a86590bd1 0x1d5a6bfc7330e95))) (q (q (w 0x225c4684d818d4a 0x30ae3448c2a9b07 0x11b435083d508a1 0xbf2228c5990142) (w 0x228433842fd840a 0x198436e46a18ffe 0x202e1a0880a9b0b 0x6400780151105)) (q (w 0x2ee41fa4d8794ba 0x2b341164bb98b62 0x362e5b6875a9b13 0x124a5ddcbbb0b65) (w 0x1b7c3a74d8d8902 0x1d4656e874f8ea2 0x363e2a7853f11ad 0x17a26c8cc710e9d)))) (q (q (q (w 0xdc43f84d939926 0x365e1e184b09b2b 0x1d5a65eccbd1579 0x366e3b38d998d3e) (w 0x1ffa6cec72b1789 0x30d26cfc5670aba 0x33ca6d0c5670aba 0x33526d1c52101be)) (q (w 0x1c5c3a54cd58902 0x1d463a888709b4b 0x33ca6d3c44108ed 0x149c2d64da98a3e) (w 0x197c3ab8a9e9b57 0x36be1e184b69b5b 0x1e4a6d8c51f1425 0x221a6d9cbf90662))) (q (q (w 0x17a26dac51f0cc6 0x1c6c67e4db7958a 0x36e658b849a99fb 0x16b46ddcb170929) (w 0x1d5c14e86ac9b7b 0x2bf43a44dbf8eb6 0x1cac3a44dc18b5a 0x9541bd87589b87)) (q (w 0x2fea6e2c2c3057a 0x27c05f4bfb8d4a 0xe0c3ac42bd857a 0xdf46774dc78d4e) (w 0x372604e80b899df 0x1b6a6e5c35b1035 0x147c3cb4dc59b8a 0x37363ee81ee8f2f)))))) (q (q (q (q (q (w 0x17a26e7c3c71ab5 0x285a6e8c3ad0cda 0xaec12a4dd39a8a 0x1a7c36b8c6f0582) (w 0x19b41da8ac09bab 0x17f26ebcacd162a 0x37526ecc433085e 0x229434e4dd58c86)) (q (w 0xe7c1ce83ec9bb7 0x377e2b485b09bbb 0x12ba6f0c205047d 0x9940f74de38b22) (w 0x28b63218a2c9bcb 0x33c637186e919e1 0x21d436f8b750e41 0x183a6f3c5ad178a))) (q (q (w 0x79e3a2860d03ce 0x37a6302844b07bd 0x154e2ab83ff0aa5 0x24822abcb1f11a5) (w 0x1edc0904deb8636 0x1e0626787809bdb 0x1cac5724def836e 0x1bd44ee4df18d16)) (q (w 0x1a2c39583869be7 0x1bec4e143878e26 0x198c3958b809beb 0x12fc23f8b769703) (w 0x37e631287209bef 0x1bd46fdc31113b5 0x1d3a6fec7011386 0x23ac4ec4dff91e6)))) (q (q (q (w 0x274c4278641116e 0x185c29688d902ba 0x18246484e0181d2 0x271470089cd1c07) (w 0x1bdc4e189d105fe 0x277427887290df6 0x72c4b4819f1bfa 0x74c47f81cf128e)) (q (w 0x1c844728b969c03 0x124c5cbc8cb16e2 0x134c67883af1b66 0x2e5e58a8b969c0b) (w 0x3814703c70513a1 0x18b47034e098a5a 0x270c705ce091c0f 0xd0c70089db0622))) (q (q (w 0x37f44ee81cf128e 0xc4438389c29c03 0x276a706ce011396 0x38044e58e0d0df2) (w 0x2b346708c169c03 0xdbc15a83991032 0x1dcc4ef89d90e56 0x1c1c4e54e0d8ed2)) (q (w 0x27443168e091c1f 0x276c18889c30e0a 0x23fc1a18e011c1a 0x73c0e98969128e) (w 0x37f44ee819f0396 0x383670789c29c03 0x38464a380fd0271 0xd0c7084e099c12))))) (q (q (q (q (w 0x18b44e18e0d1c12 0x1f9c1a54e0993a2 0x14b406989470072 0x2c546d984970a22) (w 0x1c3c23f87211196 0x13a457c89cd075e 0x27443168e090972 0x270c2d1898b13ae)) (q (w 0xc4455689c30e0a 0x2be67008dfd13ba 0x2c944448bdf0931 0x251c296874111c2) (w 0x2764078862b0cc6 0x14c1d78ce910c6 0xbec4e889cb198e 0x4f406986f70df2))) (q (q (w 0xb44278898b0272 0x23aa663cdf5067e 0x35d2418c4651062 0x23a46634e098cc6) (w 0x13c46fa82ff138a 0x37f44ee8af913b6 0x1bb46694af99c02 0x1ba439f4cc78dce)) (q (w 0x222c5b888e30932 0x1262669c5e9111a 0x17a4374888d16e2 0x1c8239fccc70e7e) (w 0xc4c3904e0189a6 0x1d5a189cb751112 0xf245984de99bd2 0x383602a83de9663)))) (q (q (q (w 0x384625984b50b0a 0x3422709c4e91651 0x1e6c1714d0980a6 0x14c17d4e1583ca) (w 0x4ea70cc13d1c2f 0x382270dc2fb00a6 0x364c3a04e09867e 0x129a70ec33f0cc6)) (q (w 0x2fb270fc5ad15f6 0x12cc4e64e218792 0x16c2711c5590aca 0x23b2712c7210aae) (w 0x2af4713c72b1782 0x37ea714c527068e 0x1ba45e24dfb8df2 0x21cc58a884b068e))) (q (q (w 0x1c82715c51f0b5a 0x11847124e2d8c66 0x2c4c4b44e258c66 0x31ac718c5651c5f) (w 0xebc60b4e33939a 0x16b428f8df29c6b 0xcfc6074e37899a 0x2c542668df30a3e)) (q (w 0x6b471b8873159a 0x147c71a87929be7 0x37cc16e86f513ba 0x272c2668e3710e6) (w 0x6b418889db1bf6 0xbea6f9caf9139e 0x38d625a8c91005e 0x2be44e78e231be5))))))) (q (q (q (q (q (q (w 0xd7c67989de9be7 0xbe45898521036e 0x34c43180f1128e 0x23a409e813900a6) (w 0x38ce4e684bb1c66 0x2f2271bc7670e51 0x7244a388ff08c6 0xbec719819f0386)) (q (w 0x37cc4b48e35139a 0x2be44e7831113b6 0x1b126f9cdfb1396 0x37cc6444dfb88ce) (w 0x37ce2b28e1e9913 0x2d343c583b71b19 0x11404b80990fe2 0x375c0c481871aa6))) (q (q (w 0x5043cc8b15159a 0x34412b887d10e6 0x218c10085ad018a 0x23fc01882e71c46) (w 0xd7c029834b12d2 0x4ec0cf81c3039a 0x4e417c82fb0fce 0x276c28f8aad099e)) (q (w 0x275c38086fb13ba 0x262c4ea89c71312 0x270c07e8af9139e 0x30ea018c9d11912) (w 0x272a100c2b508ce 0x32244e187050062 0x30ee22483de8063 0x4f2719c4b50966)))) (q (q (q (w 0x38e60398e358392 0x38ee34683c70bf9 0x15ac71ec68b0e9d 0x30e42d94e3f86de) (w 0xebc5b74c398d86 0x390e6448df49c83 0x1c044ee83431bcd 0x148426781b71c46)) (q (w 0x388e4e7894712d2 0x2c4c2ac84b318d5 0x1c0455e89dc9c8b 0x39143c0887115ba) (w 0x277c38582f906be 0x18b44e84e459626 0x39147038e229c8f 0x270c72189db155a))) (q (q (w 0x273c0db89cb1912 0xc6018894715f2 0x274a4f2c11d13c9 0x1c1c0184e078c4a) (w 0x1832018cc891386 0x1c044ee4c898d3e 0x2fa65f487409c47 0x159439085570b51)) (q (w 0x32fc5574e438e1e 0x391638089c2997f 0x17b25e4c1b71791 0x183a724c49705be) (w 0x37fa725c60d005e 0x37fe557868b17c6 0x392658a8ac51c91 0x39360d685650b61))))) (q (q (q (q (w 0x3022727ce4910ad 0x2744728caaf15e6 0x394e320864713a6 0x251a72ac8c90e41) (w 0x275c198834b1c16 0x222c2f64e0b9316 0xb9c60481e5109e 0x1c8407e86e10dc6)) (q (w 0x36cc1a188cb128e 0x274431683af1c0a 0x383c28f8e0b0e0a 0x382e4e189dd0fce) (w 0x2ab2707cac9094d 0x12e44ed83111c16 0x2be44e78dfd0062 0x2fb2705c6fb155b))) (q (q (w 0x6b47174e57835a 0x274c1e4838f13be 0x38bc7188bec9c5f 0x382c4e182ff138a) (w 0x1c641e4838f13be 0x147c23f84b913a6 0x13ac4e684ef1396 0x37f44ee8aad0062)) (q (w 0x4d2705caf9139e 0x2712717c0fb00f2 0x15944b482ff1626 0xc427589cd18d6) (w 0x31ae57c89cf155a 0x305e58a8c09182d 0x87404f82910171 0x2ab46358df4843b)))) (q (q (q (w 0x37d638a8abc98d7 0x277c34f87671b89 0x27644b48e531bea 0x11840d6839311fe) (w 0x16a42d6845308c6 0x31ac60b887311da 0x272c23f851f1c16 0x2ab427584ef139a)) (q (w 0xc425c8dfd13ba 0x262c4eb8af9139e 0xa7614e8ad68063 0x64247fc719157d) (w 0x1ba47074969840a 0x1c542d888c310e2 0xc6c61789da939b 0x1b62018c0311242))) (q (q (w 0x28fa556c66108a6 0xf242524a3f875e 0x1a2415086c095af 0x2f6e5ed85ac95f3) (w 0x351a60bc63d1c95 0x10e421f4c2f84ca 0x2b745648691078a 0x13d637c84f48873)) (q (w 0x3062635cb0b0bf9 0x2cf435f4c198e26 0x37163458c19167b 0x18746fec3af16c9) (w 0x4b45b74e0b8bb6 0x1ac598412d9786 0x38c666b84969c1f 0x125a51fc4d5147d)))))) (q (q (q (q (q (w 0xebc24d4bdf97be 0x18642f54e53899a 0x2b3c3a04e598bb6 0x396e29186691466) (w 0x140627e85010929 0x1c8272ec1150951 0x1f45d34d599ab2 0x397e37a8a38974f)) (q (w 0x27f417f86fb13c5 0x398e32283de9cc3 0x16b2732c51f1a89 0x12ec2b18521036e) (w 0x1d7414f819a9ccf 0x39a63d380868ebb 0x27f473083091469 0x39860fd82e693fb))) (q (q (w 0xfc2583c4e5160d 0xd0c1164d799af2 0x39b62318bc29cd7 0x286c4248ac90d61) (w 0xe7c25c84eb0926 0x2f62737c39d0742 0x175a5ecc3a3073a 0x112425a4e7188d6)) (q (w 0x138c2594e738966 0x316e62d85e89ceb 0x4d273bc4e71651 0x39ee0e48e7980fe) (w 0x16b273ac5971ce9 0x1bdc5114e7d835a 0x3a060cf813c9cff 0x1d6a741c6890bf9)))) (q (q (q (w 0x1cac5974e85865a 0x3a265f188f31d0f 0xfc2745c33f19c1 0x2b1c35f4e8d9806) (w 0x147c1574ac78bd2 0x285c19f84bb1cca 0x198c37d86f913c6 0x39fe37a8a391cfe)) (q (w 0x213c315888b1a75 0x288c34f8e651462 0x1bd437b81e71472 0x12ec37c8a169d1f) (w 0x300c46987209d23 0x3a5607980d09d27 0x4fa74bc2930db1 0x35e43904e9983a6))) (q (q (w 0x143a74dc39d073e 0xd045ff4e9d8b02 0x3a7e39588be97ff 0x3a8615a84650d85) (w 0x1ca2751c64d1461 0x1d02752c7730c9a 0x3aa64728ea7867e 0x188c6ee88350bf9)) (q (w 0x20d61d1839f0d16 0x30a57fcaff0e9d 0x371a6eec473011a 0x85c11e4dc78ec6) (w 0x2e1e5c384929d57 0x3ab6188870513c5 0x27f417d82151c21 0x1bdc7568a349d5f))))) (q (q (q (q (w 0x28f4589896e9d5b 0x3ac64fe85630aca 0x4e2759c2150479 0x114c2ea4eb5839e) (w 0x25ba75bc5110ab2 0x1594344875f0702 0x128c2fe8a3d0ab2 0x3ae65648b79179e)) (q (w 0x3aee51e838f1471 0x23245648eb10945 0x1c3c26286290e42 0xe841cf8e7f146a) (w 0x271a73fcead1446 0x2324390862f170a 0x289c75884a31592 0x1c3c4fe83a1073e))) (q (q (w 0x2c344b74eb1898a 0x32a451e8565040a 0x2b245bc8bcf0946 0x1c3c4fe83a1073e) (w 0x186c72a861b098a 0x25be38784c51d62 0x1be450b8e651cbd 0xb644204e559092)) (q (w 0xe7c75c8e549cbf 0x1c644fe83a30742 0x39963b38eba9cab 0x3956748861d1ca9) (w 0xe7c37a8e650e51 0x289c32086f9142e 0x39bc7478a3c9ccb 0x399437a8a390a3e)))) (q (q (q (w 0x289c32086f9142e 0x25bc51a8e911caa 0x3ab45118e7f1462 0x32a46c1872092df) (w 0x271c10a8a270e1a 0x18b44fe839f0632 0x13644fe82fb040a 0xf7a72acead1446)) (q (w 0x12d42248cb9005e 0x28d44fe84eb0966 0xbec4b78a1b1caa 0x3abc4e3496f93fa) (w 0x1ca42e0813d061a 0x25bc50f84f10966 0x380a72ac6fb13c6 0x32e472a8e039cc6))) (q (q (w 0x13c425984b50b0a 0x39564fe896f143e 0x33761ce83a119b9 0x2f6469d8ea3138d) (w 0x25325ecc6171446 0x34c0748139039e 0x22345b884f119ba 0x25bc50f86f517b2)) (q (w 0x278c72a8a1b1d5a 0x2f6637c8a170df6 0x2384444862b1a75 0x28f419f872b19c2) (w 0x1ca43b987691462 0x28e437d89e317b2 0x3ab451184f10dea 0x288a518c96f143e)))))))) (q (q (q (q (q (q (q (w 0x28c451a8ead0c5a 0x28c41888a3497b3 0x125c29680ec99bb 0x1ebc50b8dd31472) (w 0x7bc3ed87070e02 0x2b142f485ed04ca 0x1c00183a1162a 0x288c09283a3073a)) (q (w 0xe66e89e31d5a 0x28d43868b85144d 0x34a2003c9fd1462 0x1c5188a350006) (w 0x134c51a4003938e 0x1c1c50b40079462 0x1e66e89e3000e 0x25bc50f80810005))) (q (q (w 0x12d2001c00717b2 0x73c09a400780aa 0x25be2c387568f5f 0x29420abc15701a1) (w 0x29da4e3ca63097a 0x2fea518ca570e32 0x2f663b583fb08d2 0x54007801910dd)) (q (w 0xdec1974bfb9496 0x3cc080886e865f 0x3c407d886e99bb 0x84415d823e9a53) (w 0x2f9c0d18bf09a77 0x89c1f84bf18a42 0xfe2113c1910792 0x184a6e9c41b09fa)))) (q (q (q (w 0x1cac56946138d3e 0xa2c1054e558a3e 0x17a2731c5fd0c02 0x37026acc6631ab2) (w 0x38ea6e0c51f0e56 0x6b447d4e3b8c46 0xc3c5ea4e65837e 0x2eb60de8bac9cdf)) (q (w 0x39fe06d80eb0f1d 0x22a2747c51f0f25 0x24dc00780150032 0x58619681609d23) (w 0x3a8e31286331511 0x952756cb6d0eb1 0x13142d64eaf8652 0x5860b081969d63))) (q (q (w 0x2e3639583471719 0x3ae623181ab0b61 0x12c275dc4f30271 0x18fc58e4ebd89d2) (w 0xa7c22786ac9d7f 0x3b060e48134853f 0x3b0e32280771c65 0x2162762c8a50d35)) (q (w 0xd0c5e2485988fe 0x85417b4ec78a4e 0x3b2e3de89a89d93 0x26fa659ccb30c01) (w 0xf243004ecd9d3e 0x3b3e0ef81db0e32 0x2472768c7071331 0xc644c44ed38636))))) (q (q (q (q (w 0x3b5e2c38ebc9dab 0x26a276ccb850c9d 0x3b6439086430e1a 0xebc2f68ac51196) (w 0x77c0ec8705134a 0x1bec4db84d30c2e 0xebc2f64ed19da2 0x3b6e0ef81d91db3)) (q (w 0x1bec4db8ed11da9 0x9041368eae9da3 0x75c0fc807d05ce 0x14b47024edd935a) (w 0xcc41a589bb1286 0x1c1c17389990e02 0x186c3f389ad03ae 0x269417d82151352))) (q (q (w 0x250e37d89b70e0a 0x7cc12a832d01a1 0x75c76e88151286 0xbe43f38ed1135a) (w 0x20520ebc2fb0426 0x84c0eb80f30202 0x1bec4db8ed305f6 0x75e37d89b71daa)) (q (w 0x26dc0eb83091321 0x205620c83ec83af 0x310a4a1cd910bfd 0x156460c49ad8786) (w 0x1cac2b187489887 0x3816338873a9b23 0x38020ebc6fb03ad 0xebc3168db31196)))) (q (q (q (w 0x3b4e23185b29da3 0x3b56307844b07b9 0x26ca76ec0770269 0x19344d28d390cc6) (w 0x263269cc6170c96 0x247476fc1d7061e 0x75c188898c9dc3 0x75c186898c9dc7)) (q (w 0x3b9e77189b69dcb 0x26da774c30d1311 0x3bae4cc8ee30df2 0x26fc776c69f03cd) (w 0x22fc0c8872b1352 0x2694604884916f2 0x77c0ee81db0dee 0x3bac25d851f08fe))) (q (q (w 0x6445bd8eda9ddf 0x191c32089a51352 0x3b3a323c61703b6 0x191444289a916f2) (w 0x1ca477486171a72 0x26da69cc1d7131a 0x3bba767cee30dee 0x26943cb89b30c8e)) (q (w 0x12e427889a11d9e 0x26dc77581d91a72 0x1d9c76646479dc6 0x1e5c60489b31092) (w 0x77c0ec81dd0a3e 0x26fc17289b283bf 0x77c4d087690ee6 0x3bac23f81d9097a)))))) (q (q (q (q (q (w 0x263419f8ee3136e 0x3afa0efc64703ae 0x1bdc4d242e58786 0x3b8477189b703be) (w 0x10a413e83c083bf 0x10a676d89a48783 0x3b9a323cb631811 0x77e0ef89bb0dea)) (q (w 0x14ca4d0c4430bb1 0x190477645338822 0x26ec19f8c749a73 0x1bdc37a8999134a) (w 0x75c4c681d90df2 0x26dc69c89b30dbe 0x26a438a89bf0e1e 0x24720efc1df0e32))) (q (q (w 0x2634187872909d6 0x26a60ef899d03ae 0x26a43268ee51311 0x112410a83de936f) (w 0x2d3c25984b505f6 0x3b944c889891d9b 0x26344db872505fe 0x26de0ef899d03ae)) (q (w 0x266430b864b0851 0x3b2c4df44298df2 0x26ec3a98215067e 0x1bd417c84b305f6) (w 0x13ac4ccc6f7134a 0xc3c4d48991123a 0x3b944c4842905fe 0x26740eb898d03b6)))) (q (q (q (w 0x222c4db89b303be 0x3b0c09d4429900e 0x3b94171898901a6 0x13ac37a89bb067e) (w 0x7640ee8edf123a 0x75c4c681df133a 0x26644c441d98852 0x76c17f830d1322)) (q (w 0x26dc4d981d7131a 0x267476f891d09d6 0x3b9c0ec89a903be 0x76602f8ba283af) (w 0x30620edc67f0e85 0xc49341dd98e2 0x77e1d185dc8007 0x20fa214c3a31075))) (q (q (w 0x41466e43a38746 0x201e30d8ca88bbb 0x34ea41dc61b1ad9 0x19546e9483f8c86) (w 0x249e30c8d2e923b 0x3522475c62b11d5 0x14a46eb49898d7a 0x26460088e32931b)) (q (w 0x2f624ccc71d1cb9 0x1c4c41a499d880a 0x1e5e2668796906b 0x349a42cc4bd10b1) (w 0x195465b49a58c62 0x26ce3878df69353 0x38924dbc6291ab1 0x18ac41849bb89b2))))) (q (q (q (q (w 0x10e62b984389063 0x27324dfc1b11b45 0x134c76849cd8ac6 0x11f41fd847a97b3) (w 0x11f618c803088f7 0x3642493c713124d 0x13544d24ca98e2a 0x32de2948d40934b)) (q (w 0x37fa66ec4111af5 0x115c21c4d278ac6 0x26fe26889be8873 0xfe24a1c7131285) (w 0x381a697c5130a3a 0x397c24b4d3b8c6e 0x17f465184a29a83 0x328e44988570792))) (q (q (w 0xf063a183c102f9 0xc8c3f68c810851 0x37d43a48267051a 0x204c47987e90e72) (w 0x215c5f18acd1082 0xb3408c80c9157e 0x11fc38b82e913fa 0xc8c3f642cd83ae)) (q (w 0x37d43a48267051a 0x2b3447987e90e72 0x47c254885717c6 0x1eac3d6877f0796) (w 0x75c38b82e913fa 0x99c1918d948853 0x23cc3f487391bea 0x75c42b8be3159a)))) (q (q (q (w 0x1ce413387ec8f5b 0x22fc47688db1ac6 0xbbc19183711082 0x20e2409c1d70e2e) (w 0xb5c1fc80ed02ce 0x23cc56688410fd2 0xe8c409874d11da 0x1eb425183c50792)) (q (w 0x4543c3878b0f1e 0x1c5c17489fd023e 0x52a16bc1d70852 0x1a443ff850702ce) (w 0xdc43ce889d0ce2 0x37d43a482670646 0x23cc3e187e90e72 0x2f8c5d887ad159a))) (q (q (w 0xb3416b8abf10ae 0x11fc38b82e913fa 0xec41d784bd1996 0x22fa0a5c1d70756) (w 0x464177878f0746 0x129c6fa83cb0792 0x27f45648add0946 0x59e0eb871705d2)) (q (w 0x212439e814b0929 0xebc1d8816711b6 0x1a6a0a5c47f097a 0x1fcc45783a30cc6) (w 0xc8c1b882670de6 0x1cf41e283c905de 0x37d43a48d630e72 0x2b7447284a3094e))))))) (q (q (q (q (q (q (w 0x124c4248b711592 0x11fc25e87170296 0x321c249414b83ae 0x11fc25e83af02cf) (w 0xb5e3b28756859b 0x17b2177ccad0321 0x2de4419888b044e 0x11fc6048849109e)) (q (w 0x34ba191c5db097a 0x75c60484971cfe 0x11843318be886e3 0x1c3c38c8a8a8853) (w 0x1eb61e485fc8a0f 0x12430148138bb6 0x77c1e5868b0952 0x10e41fc87ff0f1e))) (q (q (w 0x2de456486ed0dc2 0x134c5bb443983ae 0x82a41cc6ed0dc2 0x2c4c4c24b778082) (w 0x35265098aab190f 0x356603b82130479 0x35b639085570b65 0x42e008800b0215)) (q (w 0x128c08683cf06a5 0x15f21a9c1d711fe 0x2a7447fc7fb10da 0xf242544d7b947a) (w 0x19942f44d918e32 0x14a461184929b2b 0x202a611cacd162a 0x1254249873d0056)))) (q (q (q (w 0x202e0eb8acd162a 0x75c3bf87ab01d9 0x374e07981389b47 0x375e2b5856514c9) (w 0x375c4ba8563130d 0x375e2b289ba930f 0x37de38787111405 0x29826ffc6ab0ebd)) (q (w 0x37de6fb8a110e3a 0x201a5e5cbcb19c1 0x6d44a04d839b06 0x6ac47c41b591f6) (w 0x19ca0dac1b50346 0x1bb42f685e904ca 0x3c00c88c09c0f 0x174a712c911002a))) (q (q (w 0x47c6d149a19342 0x12da72ec1150232 0xa2c3614ec38b0e 0x97c4d44ecb8506) (w 0x1cf24d4c6bf0d86 0x9e47574ecf8682 0x2cec0ba81770536 0x15425841758332)) (q (w 0x10643338b4c84f3 0xa6e0eb85ed0bd6 0x12c6398856d0e91 0x75c2b685731699) (w 0x3b463b28d4e9d5f 0x3b6e2d884110b59 0x30b262cc1d718b1 0x75c6404c2d83ae))))) (q (q (q (q (w 0x1dfe0eb877e9903 0x1e0a004c1d70011 0x75c51d478383ae 0x1e3e0eb878e9477) (w 0x1e2a3c3c1d70f0d 0x75c3f8478b83ae 0x1fce0eb87f28fe3 0x1e723f6c1d70fd9)) (q (w 0x75c3d0479d83ae 0x9160eb82448f43 0xc925a6c1d71699 0x75c73f432583ae) (w 0x1b963728c4e83af 0x2982627c64d18ed 0x24b263bc93b09ca 0x31de63b84e309de))) (q (q (w 0x39fe37f86f9154d 0x3b7e24b86f71569 0x3782770c6f514a2 0xfa453f86010c92) (w 0x125c03f83af07c2 0x293c49d8aa1122a 0xaa434d8e7f1dc2 0x10cc3fd8b4d114a)) (q (w 0x195c2d88edb0d76 0xa1c15080030dce 0x1fcc69785ae9bc3 0x195c15586bb0d22) (w 0x84c11f46bb850e 0x13343dc4e7f80ee 0x2af4771caa71dc3 0x29da772c56b06de)))) (q (q (q (w 0x2a32773c6450c96 0x2e4a774c6f51c96 0x2932775c6f50df2 0x3bac7724eed8dfe) (w 0x2c7c40c83991bc2 0x20244018b7916e2 0x1d3c56181ad1002 0x1d343998b7d157a)) (q (w 0x291a400c36f0ad6 0xeb42f448038dfe 0x1a4435b8ee7169a 0x1b9c5be86571c7e) (w 0x1d3c143874d0e66 0x1ade30b856b06de 0x15ac404cabd1dd5 0x1fc4874de186de))) (q (q (w 0x1fc4814eef9266 0x3bbc10a8e6f1de3 0xc3c17f82b51c7e 0x24aa777c30d0062) (w 0x3ba2779ca4109d6 0x15ac55e874f0d12 0x3bde5578a409deb 0x3bda77ccd2f19e5)) (q (w 0x293277bc4ef09d6 0x1ca437c8a510eda 0x2abc63b892a9df7 0x2b2477c8efb1dee) (w 0x1a546408edb10e2 0x90411d8eef1dea 0x2df455e8ac3035a 0xc418780030622)))))) (q (q (q (q (q (w 0xa1c3f982a1061a 0x1d34399874f0cae 0x24ca777c36f0ad6 0x31dc27789391a4e) (w 0x1a4434a8a889a4f 0x297c3b783ec9deb 0x29f42318aaf075a 0x2edc35b82b71512)) (q (w 0x21d46938ac51592 0x3b6c681887310e2 0x192c77a8b4d1df2 0x3bbc30b864d0c8a) (w 0x1e843f987f51bc2 0x195c561828704b2 0xc3998b7d0e9e 0xc440082e303ca))) (q (q (w 0x6b4188830f061a 0xdbc2b5874d0dca 0x1dbe46e8ee88d6f 0x1be4693c6f514a1) (w 0xdbc2b58abd1bc3 0x1bd425c8ede9ddf 0x3b7e1cc8819162a 0x126277ac6f51545)) (q (w 0x1fcc5a68d2f076a 0x1db437b8a8103d6 0x3ba434a86971dea 0x1a245618edf0e52) (w 0x2df455e874f0cae 0x1d3418780030e66 0x1dbc1cc8819162a 0x1dbe55e874f0d12)))) (q (q (q (w 0x2a2453e81eb1901 0x2c7c5908edb08c2 0x192c2668399103e 0x3bbc3b7864d0c8a) (w 0x1ccc5be874f0d6e 0xc440082e30006 0x6b4188830f061a 0xdbc2b5874d0dca)) (q (w 0x1b1420d8b4c8d6f 0x29fc23081eb0b5e 0x1a4c3488a8b0c7e 0x22dc30b865711ba) (w 0xe6440f8b1f103a 0x17a420d85ae8edf 0x7ac5a683ad08b6 0x2a2c53f86950d2e))) (q (q (w 0x1dbc55086430c92 0x206440f8ac5163e 0x1dbe30b86570732 0x20762b58ee51d71) (w 0x17a420d84990f71 0x20744398b15158a 0x2a2c53f8c81075a 0x2a8415b86430c92)) (q (w 0xc3738b7d1586 0x1fd430b8abd154e 0x1d3c14386570f42 0xdbc2b5874d0e66) (w 0x1fc10a82388933 0xad471f89151516 0x1dbc15082590932 0x1ccc3738b7d0e9e))))) (q (q (q (q (w 0x200417181e50006 0xc3c49d830d0062 0xbfc18886b71422 0x6b42b586e50e9a) (w 0x4c4719449986de 0xbe41c4832d01a2 0x21c45648aaf14c2 0x2d6c48a8a8b103a)) (q (w 0x1f403f820f042a 0x1d1415082410476 0x15ac1b78ac302fe 0x1dbe508893b1ab2) (w 0x2d6a40ecee11d71 0x2072719c0f101f6 0xb141204edf8ad6 0x3b7c550891500fe))) (q (q (w 0x2c7c5c28a8b0d16 0x12643b78399103e 0x1adc49d8aa71422 0xc440082e303ca) (w 0xc4417f830f061a 0x2af43a786e5035a 0x245224cc36f0ad6 0x126235bc07f103a)) (q (w 0x1143c746e585be 0x5a406b81870312 0x1140c440d781ca 0x1dbe0a680e5830e) (w 0x14cc06d880183ae 0x1fbc3e2886701ae 0x16c476d843307f2 0x205c3e586570b5a)))) (q (q (q (w 0x4ea40ec81f163e 0x2c7c35b881d0972 0x207e55380d3103e 0x1fc10a863f047d) (w 0xa6c48a8a8b14fe 0xad435c8e3f0d22 0x1ccc3738b7d0cae 0x1d3c14382a10e9a)) (q (w 0x62214dc56b06de 0x1f0c3c5814d012a 0x21f43f887990d73 0x73448a8eb90552) (w 0x3b7e4b081ad026a 0x1e6415486b90fe1 0x1adc03f887d122a 0x3a406d80eb1dbe))) (q (w 0x48a35cc0d3035a 0x10f4022869b155e 0x22bc3c681870312 0x3443f987f10282) (w 0x24543cc80c50552 0x1dc03f887d16b6 0x195c0d686b700fa 0x22c2871276)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(3,118761685328007),(4,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,1121523314164293729),(24,1376296),(28,564567155771003225575670390932),(34,1152641810638746338256244689442664665215369724500794903332679898619928),(39,128450951049373550557331463),(43,113260906021007),(46,7305734904839054360711),(64,1843241),(65,1153058409375604889),(83,1144045712428351662),(90,11806425148020893155345),(103,837758051981418645),(107,556749474090281416508664928057846558597141),(114,86441664369572614550798343),(124,117108659953811),(133,954862087519248519),(150,2109610786955935948807241818439705),(151,1866199586675566982899421140910088),(165,314474553411778489919564587063),(171,120407060545683),(174,1531274456680013844),(176,549711270947254738864305225870),(179,257519336712220041676589662216),(183,99135754595086069882454024),(186,38884422116383384638206448489983058068),(189,309521885637935051961304080413),(193,13245230667667914391560),(200,1612345298226176038),(218,711654512695975969),(235,15089819494550180372486),(236,118757523628041),(237,9445872508950931800237),(238,13245334269153927553118),(239,222108194734179),(240,1053947328648847525),(243,1148554810150944999),(247,10773132750418941878276),(248,10773348923201055662084),(255,2109625644956490476513404419096584),(256,279807093712985204193801535505),(257,1026919682631049348),(261,10846928735012546469894),(262,10847144907794660253702),(270,3691814546196360548097185681571974),(271,1035923583082487942),(272,1035927981531652230),(274,139654620700759),(275,59489605699247644798197262016091332645),(278,1711437685778513980),(290,1806001728584532012),(295,20771479603946579948194065947702886420),(301,14020088501504192159789),(311,72845455238512379174199438),(313,6383316631413488566420),(316,999917878961578119),(322,14093884496544902029359),(331,999899734335553695),(332,38388006850629059836379167),(333,2341919599924833880779225963839015478214560953427684524063),(334,16040517807),(335,131957436235919),(343,1535796199658586172),(345,4169450597801190039569),(350,72845455265533977341075596),(358,31435797966662248050589704),(359,14499402080404399087634),(363,1148557009174143198),(370,1040457420286271559),(375,1535784104560877606),(382,12752183335),(384,4381527881580363904293359432728593),(393,127243907112951499488690244),(401,257522661737870855769774653481),(402,262462330902642123870004674578),(403,126035017979635242799349786),(407,1148521271623147677),(412,1711436584052023325),(421,8633927506343123763357),(422,9335106447525834768546),(425,2096542207671053905721006649448592403062715895584928088068),(429,3449191),(440,3791270980257251470388837298136545044487118854),(441,14093884498192558907423),(450,9445881505702544326814),(451,314474553079800153585719427120),(455,4686035998007800537158),(461,80273342496835),(465,224307217989731),(466,125358554259588),(467,896305396087570564),(476,11953940565911115702276),(478,116561924366468),(479,125358017388676),(480,5192923328738667914020240177209492),(489,12027736550504854511622),(493,126458200178887),(494,117661570228358),(495,126457663250566),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(515,986377388634980484),(517,129202415255684),(527,126034501605920164077404172),(532,309519165702428384635591819296),(540,309054892152826122236138738444093952196338907145715716),(543,124825649582289029129879566),(552,8892371093253319286929),(559,123314603042287727034376258),(573,131956429430928),(574,1376377),(588,945824577762671778047442804756),(594,12617996333166656798742),(597,1148536666665377990),(598,7896161325634938413108),(600,14093884494345342246999),(634,1121519467081941144),(640,12544213862120780636180),(643,136354877857879),(665,105181121517887267174752284),(681,1135030266232471708),(683,3088737),(732,1499299),(741,12148039800),(750,815235655193903188),(771,14093884498194169970750),(772,1049465721267609783),(773,309517654545131346151762182204),(777,9408924972660920205478),(803,13171430182774425428050),(824,13429734148748914294828),(825,13429788193594314162220),(826,13429788191944442740780),(834,1144045712428294318),(835,5192920853161189796119410466226348),(845,13503521126143398363182),(846,13503584177088541343790),(848,2271899778577775274351287710793772),(854,1080995317645164718),(855,1144046262788087982),(856,12618144956902162473030),(859,58491163878235364527132849420788023327),(860,6985403130828983677739863282284238970121998023132550392693828931671023637),(861,479138676411301579317193403910949578350624),(882,945824577762671778047442853919),(889,15790962431127678763058),(927,63140865368410444705342629295335899156),(935,1720444884026638398),(936,1589840494832894014),(942,77380661294717441678770335),(944,1157565308677881968),(951,389329884951174371177438968872876080513031),(959,1751936540138848260),(960,106389936675054051691593757),(961,1769950938648330244),(962,136904230830132),(963,1787965337157812228),(964,124824173590529663033212935),(965,1823994134176776196),(966,3318039),(967,1842008532686258180),(968,9924825742699498405954),(969,126035128795223068785541180),(970,15532572889613377093652),(971,4612194980717128228900),(972,3547423),(973,3547445),(974,1751958533056086060),(975,136903425556564),(976,1769972931565568044),(980,3547409),(982,108203214782563847118798935),(983,1013396238090010760),(984,3350805),(986,3252503),(988,139104864895060),(989,3350807),(990,38388006967746293205008422),(993,3318043),(994,3350811),(995,98966247473193),(996,3547421),(997,3383583),(1000,1720444885033213983),(1001,3350817),(1003,3219749),(1004,3252517),(1006,3350821),(1008,3252519),(1010,3350823),(1011,1499311),(1012,208915598762076),(1013,14757656497436332810258),(1014,1783483730447679532),(1015,14352044320389790793794),(1016,1819512527466643500),(1017,1842030525603495980),(1021,14499618272979467206722),(1022,14794766178158820032578),(1023,14942340130748496445506),(1024,2507376741224366426547645488808545005764674332059840454674),(1025,139103656788052),(1026,93394131665628081068408852),(1027,13208413748962578186278),(1028,945861450332306013499935105086),(1029,38091780385586974664191588916070086632580491395078),(1030,3547447),(1031,3252537),(1033,108203214782563847118823511),(1034,99135939067030406135652422),(1038,240212044974121274607297581897582886385522780544426005),(1039,132064195530951277203150434095585178825670150400098123703245856789),(1040,3547457),(1041,3219821),(1043,3219781),(1044,11990861078954968186946),(1045,3252551),(1048,37783101282029765507817480),(1049,3481929),(1050,4685981958110874042435),(1052,4464580494630958309396),(1053,13208413748962577801223),(1054,136904231534688),(1055,1085494515534733448),(1056,15385134061506068627506),(1057,15938536383717355175986),(1058,3285359),(1059,3285353),(1061,102763306749625409194074141),(1062,292182262422707962826025254932),(1064,1135007172124975158),(1066,2924887),(1068,3800484190580992409622),(1070,14093884498192760496183),(1072,80273342496875),(1073,756685010740740136),(1074,1026900988382969956),(1079,954843394345042004),(1084,1135033560404377661),(1085,1134987379439861884),(1087,1143994578694602878),(1088,1080944183911415920),(1089,963850593599782998),(1091,1032474637598514425730978979908),(1092,3449189),(1093,3481957),(1096,6937198172226019211501616725942354),(1098,103367511472574634463518802),(1099,3481959),(1101,819735405523927094),(1103,1035908187637710950),(1108,684627416702812184),(1109,1008886589873487968),(1114,36574359983910065415782417),(1115,3481969),(1116,810728206269186100),(1119,15237560108916392214578),(1120,657604719426961424),(1121,38387896309796549677416479),(1122,544992186069606422),(1123,138548934582325),(1126,140202833805527),(1127,948300457841202021045948170271),(1131,1117012568181407864),(1132,309516142871316449359024087069),(1134,314470925933343354736590848032),(1135,9408893443614701092999),(1140,118757994471557),(1141,1657393389933207569),(1150,12215287929),(1151,2555846082366163931527589801771038),(1154,1035926876180766772),(1166,15053034108739421585474),(1171,13208440776058035019846),(1172,77380661380311127124476073),(1185,314470019275912684102266372134),(1191,122407650373614628820762655),(1203,711649014467035166),(1204,1612380482732597335),(1207,1153061708313141463),(1208,1335350),(1219,1144031963700273247),(1220,37480722203630075017445425),(1222,15385147562958430838861),(1224,126458334470291),(1226,8855473082259450224692),(1227,1144039658134085701),(1228,103366404595866019574505497),(1230,77078319244940828349309135),(1232,9445746396616225054880),(1234,12101519022650443505689),(1236,500916249433740747871160036878566971506754),(1238,14429184071),(1239,139650191056927),(1240,8855464076159304409142),(1241,4464580490782332067860),(1242,1026907584580100126),(1243,309521584181328974942577557572),(1245,4464643552722658508832),(1247,38386973864499874327928857),(1248,1026920778719633462),(1251,1135024768069632089),(1252,1026937271394050132),(1254,314466089676631058704939343894),(1266,103367622112502831582208031),(1278,1491011),(1279,98966516506685),(1292,77380144799411771899838671),(1294,1026919679208005684),(1296,1135032458745421929),(1298,77077913385045456571408520),(1300,1071984270166646953),(1302,1148550411634270377),(1303,9408924972111030050985),(1304,1035953272983052388),(1305,12987016787981905428505),(1307,9297978755151536250903),(1309,262468981064678267941168398340),(1311,12544240884268098887705),(1366,9445818464103182475345),(1367,12618036870511575359570),(1368,103366958043227526810714191),(1369,1008923978503233625),(1370,1135032458745126981),(1371,16644489257),(1372,99517413433477),(1373,846776247090651269),(1374,14093884498194169839678),(1375,103367511432038939215175702),(1376,940937193163728710173769506884),(1377,1720444882952806462),(1378,3416421),(1379,279807698323500494243930701892),(1380,3383639),(1381,2810185),(1382,3416445),(1383,3121505),(1384,4612235505416387600413),(1385,309521886043776935682948923424),(1386,309521885785522518650746675232),(1387,12618036868861905264662),(1388,5192928284428129180262052457103517),(1389,115457101795695841719935038),(1390,3383679),(1391,3137917),(1392,4686035995259021262879),(1393,3121521),(1394,309521886228302930912586989648),(1395,136901278269492),(1396,98964368982068),(1397,12147720312),(1398,1013428674085724296),(1399,108203214782563847118823494),(1400,3137913),(1401,2810197),(1402,14093884498192089202719),(1403,12950091770787864870978),(1404,13577880095875534782568),(1405,2892119),(1406,3137889),(1407,314470019017617729175188652064),(1408,12654862798066708676628),(1409,106389936675054051826204704),(1410,1148554809748234456),(1411,1148536116774953113),(1412,7969804157050457325598),(1413,2941271),(1414,140200014823583),(1415,1148544910854791327),(1416,13134550210373355077668),(1417,17114259615),(1418,3416405),(1419,2892117),(1420,103668968123693699798007840),(1421,131953610063925),(1422,1044962120432017577),(1423,3514721),(1424,240188780625111996147993804832),(1425,14130642861308592652320),(1426,3449173),(1427,1866192158128120523177374324523020),(1428,123709555400863),(1429,846776247359185044),(1430,6863004042621361627236),(1431,1720444884831944759),(1432,314470925933316346881916411912),(1433,8412724170455587283040),(1434,309521885453440587979123294228),(1435,118476722705714804257079302),(1436,689132662241525788),(1437,8191070527389791625358),(1438,14130714927699797540944),(1439,3023207),(1440,16711122996),(1441,1950092727538810912),(1442,13134635780416750518308),(1443,16979525716),(1444,16979230772),(1445,15200554017583478210592),(1446,262470492037476332793191841836),(1447,12282306695),(1448,104465886945415),(1449,15348127969073642995744),(1450,720662262310920328),(1451,113260906135695),(1452,14093884496544566927422),(1453,1116972980930379896),(1454,9445872508950931939516),(1455,9445872508949925167261),(1456,2793781),(1457,2924885),(1458,2109620692289638961272484285153300),(1459,12581116358017210253344),(1460,8781695141206178586793),(1461,104465886994601),(1462,9408893424920318804130),(1463,240188176162224716727684694036),(1464,3514709),(1465,725165861937872926),(1466,3449209),(1467,10846928735012546469897),(1468,3383655),(1469,2941285),(1470,14093884494344469831742),(1471,77380587521269540660576461),(1472,2576175540341064627155385100779568),(1473,14093884496545103724606),(1474,15503646889),(1475,299617156656077804967763263556),(1476,8892375573760652378248),(1477,3121529),(1478,14020097521897922011165),(1479,136901277941812),(1480,125732897434903800833507376),(1481,1135023662652203097),(1482,954862083559333940),(1483,103065538353158300222816316),(1484,1715941285405900855),(1485,954863183070961718),(1486,954846690396545048),(1487,9445818464106941358256),(1488,38388007003775639376035900),(1489,118757524570133),(1490,116560447045685),(1491,7969754636151019479173),(1492,116559507521589),(1493,38386973855493776128655380),(1494,86871619936289),(1495,2271904730338006202848682145497134),(1496,3449175),(1497,38388006855147505152417814),(1498,115759001083088888255889478),(1499,3449161),(1500,257520848090868998546137546760),(1501,257520848017082022251433558024),(1502,257520848090868998546271764488),(1503,15532626932808569896968),(1504,1878069772278267964),(1505,257520848017082022251299340296),(1506,309521885637935054162676383776),(1507,309521885637926044763861516320),(1508,3579060210201847570461),(1509,7708197100478707265419444872511524),(1510,309521885785468468857410125844),(1511,103367843486943064869191750),(1512,2793801),(1513,1139531116677685405),(1514,100065759109144),(1515,9335106447525364908189),(1516,54708505568580830419976277),(1517,2576168112700238546999185020272672),(1518,99136086640987944151187464),(1519,7221379650771543236786418746949652),(1520,3121495),(1521,3514711),(1522,1711437685778645084),(1523,102762273731957281459183645),(1524,309517654397557393561750044704),(1525,34155881083315910609518624),(1526,2393564522011669832017055712854048),(1527,100067638149145),(1528,240188780625134525140777033757),(1529,963870381587210265),(1530,103366625961301253502320695),(1531,8855464076159572877366),(1532,8458230324885248585012813404741700),(1533,981901280825409620),(1534,108203214782563847118676038),(1535,1711436586065731629),(1536,14020088513050473570349),(1537,3514697),(1538,12215287833),(1539,16711598105),(1540,12544240884268300673106),(1541,810733700538114069),(1542,3121493),(1543,940937193163656650380506791956),(1544,136904097587353),(1545,12544348967910376710164),(1546,9445818464107210014801),(1547,1121527164602982497),(1548,14093884496544566927454),(1549,8191210155471317229725),(1550,1026919676791791668),(1551,102763306749625409193877524),(1552,1026920776303419446),(1553,126035128930331057606770765),(1554,12544457057050414456900),(1555,810727104274112564),(1556,98967321215001),(1557,14094388937636923261046),(1558,2150128559605231334346751075393563),(1559,307042983687519092713074475045),(1560,309521885305853122939820679188),(1561,13134635782615975370820),(1562,14610298737421724516418),(1563,1711436584052219964),(1564,2292184663456931934276724996833312),(1565,126458804101254),(1566,257520848017082022251433852960),(1567,2231322579062941979623303044972566),(1568,103366240018453),(1569,14094316844858177626215),(1570,99136086627472197265522758),(1571,1157562001888608368),(1572,1148538865956675741),(1573,240186967125702113058630115348),(1574,2924873),(1575,76473745654672368696950953),(1576,102762273731957281459380292),(1577,1499199),(1578,106389051204313617334009887),(1579,6715317457704702353462),(1580,63473212966842433723160157218182643756),(1581,14130692406402655993924),(1582,1711436586065690677),(1583,1148548761762848927),(1584,14497275999),(1585,62870636653085369849487502),(1586,12654903335411560087584),(1587,240188780625143531241661005846),(1588,72845455256526777146785932),(1589,103669742959008987713650758),(1590,87421711712403),(1591,1148548761762881695),(1592,3137895),(1593,4868332964280174423327107244474504),(1594,37783433377473435774976036),(1595,977398225181523992),(1596,16711483516),(1597,139650795937950),(1598,117659019165749),(1599,15790975944126590918748),(1600,314470321470415540720478142508),(1601,66497856833787026402869393),(1602,9371806272641328963731),(1603,1148556455726514206),(1604,1148550411701772486),(1605,136900338171956),(1606,139650191573045),(1607,138550679928885),(1608,1035946675980918952),(1609,3121509),(1610,972864941223780500),(1611,1607853794636169276),(1612,140754603065439),(1613,12654903335411828588624),(1614,87971199090697),(1615,1013428677844263110),(1616,14020088513050473963612),(1617,69125048709059247403235761365296275538),(1618,1013430327178879174),(1619,881516070503235678486193799188),(1620,14093884498193632993367),(1621,1657386792460812336),(1622,2941269),(1623,1153061707440439455),(1624,810727105347854388),(1625,19608222563471558921442954922405707798),(1626,99516473909395),(1627,126035128849273411341033549),(1628,13356163207),(1629,13171443691373076185096),(1630,2576175540340474259280834415018016),(1631,59489889687644719326856261173129035814),(1632,12654934857309208739848),(1633,314472436869243447634991497248),(1634,972869339471618183),(1635,309517654471344368206515503124),(1636,3800443658184345960468),(1637,38388006855147505353941023),(1638,13171484235866900856880),(1639,108203399286036679835312198),(1640,12581242475300793319484),(1641,20771378191898562058808354532296720404),(1642,12544222869320035377220),(1643,12581165904211053658180),(1644,703177750965524787600768081940),(1645,106390158035981287140532256),(1646,126034354072504369630814285),(1647,102767107193236858792738836),(1648,14020088513050473963580),(1649,963869282277171252),(1650,2535603290470878943056945564057636),(1651,1499175),(1652,1121528813870391512),(1653,846776246755106969),(1654,1153061706769293471),(1655,127005875363999),(1656,37783396443447944108728380),(1657,2576106208444534865831480120311828),(1658,3088727),(1659,77078171589914098054824056),(1660,38388007003775639510253630),(1661,4464580491881843695638),(1662,108202698242201285109932073),(1663,123709958054101),(1664,1013428124397019272),(1665,8855473099851636269140),(1666,1035945576267300947),(1667,1080981565830127687),(1668,127558852092039),(1669,309521886228293921513503588400),(1670,4686035992510107934751),(1671,314474553079800153584981114928),(1672,108203214782563847118823462),(1673,99135754527527676150095889),(1674,15503646855),(1675,108203214782563847118708774),(1676,8191210148874247463057),(1677,62870636594538024132477063),(1678,1720444884831887391),(1679,1144019321397559454),(1680,9150589481488032718968),(1681,37783396443445195127889940),(1682,62870636594536924620849285),(1683,136903425753172),(1684,7822126636516986896468),(1685,1148546560122257570),(1686,14020088513048594579485),(1687,123314344747336099095494722),(1688,12282282047),(1689,12281438247),(1690,435807185773826451725500874887),(1691,1076455979057537158),(1692,140204444623079),(1693,126455112474729),(1694,106390084249003342833516576),(1695,14020097521898996146236),(1696,567647482688692371098211988829132670017573),(1697,1711436584052031547),(1698,1531274456747122755),(1699,307042983687519092713074475052),(1700,1134976383651856414),(1701,307042983687519092713074475057),(1702,1148557009375576286),(1703,1153061707239055519),(1704,1148557009375445182),(1705,208915598639163),(1706,108203214755541699262603271),(1707,108203214755541699464142895),(1708,8560113501852780404871),(1709,886400735277397600364078424134),(1710,13134568226422474448964),(1711,13134550210374026240036),(1712,307042983687532610109160570929),(1713,1720444884563615838),(1714,1720444884764835899),(1715,107598235323386772811522116),(1716,12147720276),(1717,108203214755541699463929863),(1718,299617156656100325165124681760),(1719,8228216230858358964254),(1720,99135754527527676284313625),(1721,8376944686985294753913264056713253),(1722,940942028867007175288410374204),(1723,77078319276465475716628670),(1724,13909313454321458249736),(1725,628911624662493794067850821662),(1726,1603340298196131908),(1727,14093884494345342009403),(1728,1153061708514443471),(1729,13909390023763541147686),(1730,9445818460806795624557),(1731,981902380337037398),(1732,1878070871991222332),(1733,77380661348778229930229922),(1734,12544200351321898524740),(1735,9335169515514481582200),(1736,12618036865563303231510),(1737,14056905430107817787460),(1738,107598567378292548068548676),(1739,122060287959111),(1740,1153061708514517214),(1741,1148554810352263390),(1742,314474552489441286234153910304),(1743,122408425186410819356295234),(1744,119688342092277903713206338),(1745,163423802254450952530827460612),(1746,14093884496544365264951),(1747,1080987069898653895),(1748,2576175533993502998814141190504468),(1749,106390084249006641569333277),(1750,140753260757118),(1751,14899929159),(1752,9297978721614351212598),(1753,8458212976799737115084156371116100),(1754,8458074323888559693652228924153924),(1755,15385071003414905503812),(1756,13023815695588877959188),(1757,13023815695588878073876),(1758,240188780772721990180549165076),(1759,9445881515601102094542),(1760,2576175540340953888138649257287712),(1761,14093884498194169970782),(1762,314473646385435442613838397520),(1763,1148557009375060127),(1764,53198639737299335484866695),(1765,2941249),(1766,15089670863666976956420),(1767,108203214755541699263193167),(1768,13134644787616005505101),(1769,972877036053012627),(1770,42374031010737102727923642424743968927),(1771,36574359983904018034589727),(1772,108203214755541699263078479),(1773,14462814868921438027822),(1774,72845344589573134576918664),(1775,106389051190798420002734111),(1776,16711123028),(1777,1148538315999994054),(1778,10773389459995748507652),(1779,2535600813381616266739538607964192),(1780,9445881511752274337926),(1781,92369178271784),(1782,120894574344944062606491654),(1783,12987052816779059044381),(1784,314474553079800153585719410768),(1785,2393564521407059343750799686885398),(1786,14093884498192559169598),(1787,136353804632183),(1788,1693419988264476760),(1789,111225344855152483302244369),(1790,257522057164262568514707292180),(1791,1148544913472209071),(1792,1693419988264484949),(1793,616564567463073756074655277190),(1794,7708216907519667890909367838933036),(1795,7383678546518012172228435154403396),(1796,940942028867029693286547226677),(1797,31133566493743092534116372),(1798,126457663250569),(1799,314470925933316346881916477457),(1800,1035951623850614921),(1801,123709487833241),(1802,15975623494759893843988),(1803,12282044551),(1804,972878135564640391),(1805,972878135094837383),(1806,309519165813126866775161995317),(1807,2393564522011669832017055712542742),(1808,2393579378198909426282569822519328),(1809,99517077618728),(1810,981897982155816976),(1811,1724948484660625468),(1812,314474553264218049226603929629),(1813,309514329740854972839673200669),(1814,1693419988264558680),(1815,720662262310903941),(1816,2190757759251544668354817846444052),(1817,9150292209824074612856),(1818,972864940955279496),(1819,1148554810352271576),(1820,972864940955279495),(1821,13208400243661388660815),(1822,14093884491596093440062),(1823,14093884491596093464607),(1824,250093207781369743351488970772),(1825,299612925157454736733852270623),(1826,139099495628840),(1827,1026913082138239016),(1828,8458022326779910829354518493823029),(1829,1121527164670107745),(1830,12986944725439730024479),(1831,6957124016109687217982421898657845),(1832,2089338282383977228402261456756818),(1833,12544240887017348177940),(1834,314474552895283167754157989920),(1835,2393564522011669832017055712854047),(1836,13134590746619634556964),(1837,37783101264009319147634713),(1838,215421516141055859897210675204),(1839,1032478869355378394698168442901),(1840,1031427680908943508),(1841,59488916131983744046680402108340305926),(1842,86871083065377),(1843,12987079838376353505309),(1844,14315015698960621871108),(1845,1711437685778513949),(1846,257520848017082015651813531656),(1847,12215058485),(1848,77379554490087314904318097),(1849,14497276111),(1850,1148554808607285455),(1851,136904298913951),(1852,761196308224704657),(1853,761195758468890769),(1854,12986944728738600517663),(1855,8560113505701406646407),(1856,118757524570145),(1857,108207678930658481849253958),(1858,1153061707239088283),(1859,1720444885033271351),(1860,1544804499565822007),(1861,14020088513050473963573),(1862,15827774837987251617800),(1863,126035128817741066922393660),(1864,981897982155882520),(1865,1481750805778071640),(1866,99516138332307),(1867,77380144857966262831538351),(1868,8302007694811383079048),(1869,4464643547774251982856),(1870,1148541614803345562),(1871,124826276911220015699214386),(1872,1657386792662138897),(1873,131956831363177),(1874,1121528813467664553),(1875,1711436585126035509),(1876,1927609367239819317),(1877,8560329674634894049415),(1878,77380661366799225509478562),(1879,2576128491667288936085707345477676),(1880,106389936675054052161806368),(1881,8560329682331811217544),(1882,1013428673951506580),(1883,9445746363622755115089),(1884,12986944728738331615249),(1885,74961665921338909939409044),(1886,1013431976379072665),(1887,1040457421293019305),(1888,716156463324733576),(1889,140202833797318),(1890,14462751817976295047214),(1891,37783433305411993647448093),(1892,127006345191593),(1893,13577312602188096593959),(1894,118761685704873),(1895,1711436586065559597),(1896,9408979012007553851551),(1897,12986944727638819995665),(1898,8560329699376254730374),(1899,1148541614467629209),(1900,13134550210374361849892),(1901,12986944728738331992096),(1902,761196308224704647),(1903,6847048045886747376371262184337070227170694633119972823461983703431004164),(1904,1139547053220438105),(1905,1116960885362663513),(1906,945861148100860128586969587743),(1907,1121524411662123108),(1908,9187550532970342039649),(1909,136897519951961),(1910,139104327958612),(1912,6715376035289136283664),(1913,9187455946380500697112),(1914,136905304801392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c545864316d1 0x4ec63b8bcf155e 0x3b8435c8a4f008a 0xe64143829b1542) (w 0x24ec5538a11103e 0x2ec4444831105fe 0x195c3448ac3035a 0x1ccc5be8abd0e9e)) (q (w 0xc3c001849901a6 0xdbc2b5874d0dca 0x36c0758ede808b 0xfe443380d70a66) (w 0x16c476d84330fde 0x2a9c77286b70b5a 0xe6414383111276 0x11440d87cf10ea))) (q (q (w 0x195c0d6830f0006 0x1ccc5be8abd0e9e 0x34c1b7856b0e9a 0xc3401840458932) (w 0x82a022c04501af 0x355414dc78b0fc6 0x11c14d4533818e 0x14cc0c3818b0192)) (q (w 0x1f1440040478bf2 0x1bdc54040c987f2 0x53409181868537 0x1e1c3c187bf0f66) (w 0x202402241238006 0x29320c3c36f0ad6 0x17e632685338df2 0x16c476d84330191)))) (q (q (q (w 0x217c564879910e2 0x32606d80e90cae 0xf2c34d8787114d 0x1ade5578bcf086e) (w 0x16b42d884331a5d 0x75c09187cb10e2 0x36c07480030cae 0xebc31c412381d6)) (q (w 0x1f041f983ef108e 0x3940c5814d007e 0x21f443a8799176e 0x10f421986950b62) (w 0x21ca31cc56b086e 0x3b6c22d83ab083e 0x1ff4697825f04ba 0x9163e087c5048a))) (q (q (w 0x114c2f78c4f0535 0x16b42d884911ac2 0x1f343e58ac510e2 0x18e4122814d01ca) (w 0x1a2456186b70246 0xa1c150871f0cae 0x32407580db01d2 0x3262b5874f0006)) (q (w 0x3bd2072c6f51279 0x1ccc3738abd0192 0x15ac0d68b7d0e9a 0x1dbc3c540c986de) (w 0x21f43f887990f86 0x3ac06486bb0556 0x195c0d680e901b6 0xc3a6873316fa))))) (q (q (q (q (w 0x15ac1b7874f050e 0x1c7c63b8ef28193 0xe640648de08247 0xbfc18680d7103a) (w 0x1d3c0d6830f0006 0x1d343998b7d157a 0x11424c836f0ad6 0x11624c82df030e)) (q (w 0x3265458b851421 0x1be45008b85148d 0x1c2c38980d70192 0x24b20a6c0450e2e) (w 0x19147254187861e 0x1f44c8889e848b 0x2c8212ec4eb00ee 0x19345448463056a))) (q (q (w 0x7346d4890f1dd2 0x97409d813d01a6 0x29644ac893309d6 0x1c543a78689048a) (w 0xc3c5618bf10e26 0x6b42b58045029a 0x35a0a6c0d706de 0x183a12eca11170a)) (q (w 0x2a2a20fc2150c7e 0x1c4c0a6825d84ba 0x53602287170e16 0x291a24cc6f9148d) (w 0x97412286f9099a 0x1c4c3858717029a 0x15ac3a78689008a 0x8e2022c0d706de)))) (q (q (q (w 0x2e6a0a6c20500fe 0x1bd450942458df2 0x1be4500851f04bb 0x280231cc56b0b5a) (w 0xf8c2f646b78df2 0x18e21f1c5db124e 0xbfc4798b1f048a 0xf8a122c1ad008a)) (q (w 0x23bc1ad88ed158a 0xf8c37c8a4487c7 0x14cc0f284cd0c2e 0x53468843e3899a) (w 0x1a2c37c8a45120e 0x1c4c1f185f9056a 0x23bc1ad84cd0932 0x191432686170542))) (q (q (w 0x352c2f4414d8c96 0xf8e62a851f075e 0x29f454485db0bf2 0x16c476d845508c2) (w 0x2b142b5814d0b5a 0xe644798b1f11da 0x193430b830f0006 0x208406b864b0c8a)) (q (w 0x6b41b7804511ea 0x16c437c8b9c829b 0x19340a6893908c2 0xc3c4798b1f0ad6) (w 0x5360d6804501ae 0x147c24cc6f91255 0xb2c17140e581ca 0x16b41168eea8bf3)))))) (q (q (q (q (q (w 0x2c7c18780e50c73 0x1144768acd11e6 0x2d52072c56b035a 0x118c4b18917039a) (w 0x1bd4528887b0a42 0xa8411f82130df2 0x18742ed83e28d73 0x29445468a8108aa)) (q (w 0x1ae40fe84610dea 0x2b14120823f042a 0x2b3418786390006 0x16c476d86f911da) (w 0x3942b588f3163e 0xa8406b8245029a 0x11447a88210732 0x245a1f1c1ad06de))) (q (q (w 0x1fc37a86b988c6 0x23cc58f85b107c6 0x11406b80e50ad6 0x113c5ab43e3835a) (w 0x1fc0e6823f0182 0x118c52689070dae 0x1cec4a886610d7a 0xf8c395817b0a3e)) (q (w 0x35c31c85b108a6 0x23cc58f83990542 0x5fc2b588ed159a 0x20840a680e50df2) (w 0x6b41b7804511ea 0x130c7668a4081cb 0x3bac28f814d8972 0x91431c86f901ca)))) (q (q (q (w 0x2c7c4768acd0ad6 0x6b402280d711e6 0x17d402a8c3a81cb 0x32425a84b30276) (w 0x293c07f84c314c2 0x2e3411689610a3e 0x30ea0bdc4b91276 0x32425a84b30bea)) (q (w 0x39fc25c84c314c2 0x3261508a111276 0x91624b81d707f1 0x1ddc3958d850e75) (w 0x80a1f1c745154e 0xf84300444f8dfa 0x2b1430e85db0bda 0x18e6477835b11da))) (q (q (w 0x113a35dc0a70dad 0x18e453f81f703fa 0x854545871307c6 0x90411f81e5040a) (w 0x118448a8aa100fe 0x3242d884531d72 0x2b342b585a305a2 0xa844798b1f11da)) (q (w 0xbfc50880d70732 0xc3c18880e51276 0xdbc02288f51042 0x118455040c9835a) (w 0x17e43d043e38c92 0xadc2fe87f5008e 0x17b412f83b307c2 0x176c31c8d570bd6))))) (q (q (q (q (w 0x2a843218a8b0e26 0x1e642b5846108c6 0x23b456288f50f36 0x185c54a88ef06b6) (w 0xc9a023c3e314fe 0x1e84339872f0292 0x1fdc3c385e91046 0xadc1e683e10fea)) (q (w 0x176c1028d570c02 0x1fc54582390e26 0x116c55089150c86 0x9640f6846108c6) (w 0x29fc02381e505a6 0xd6c4768ac507c6 0x185c54a82a111de 0x16c40bd8ee2808f))) (q (q (w 0x39449d80c9008e 0xc3c18680d70006 0x2c7c1cc831105fe 0x23b44798821159a) (w 0x15ac1b7804511ea 0x9ac36b4045835a 0x18644a1404784ee 0x1e8a064c5db0d16)) (q (w 0x1fc09e40e58efe 0x82a0bdc1cd0293 0x2452105c7ed0fc2 0x5ee4b0893b02f6) (w 0x33ca1f1c4610d85 0x224a227c5630976 0x204c1d785f99c92 0x36f231cc7190bb6)))) (q (q (q (w 0x4f2372c55b0a26 0x1dbe5d38b5b00ee 0x22aa3d1c5db1bf9 0x29b400c800f002a) (w 0x1f063c783f88f7f 0x1f0e2a7853f1d21 0x1f1622a83c507d9 0x2f3a3e5c1b71b55)) (q (w 0xcc11d47cd898a 0x132425147cf847e 0x38c06e89508feb 0x9f413d817c81bb) (w 0x9f665d85e884f7 0x1fd213cc279026d 0x1fde3858573078a 0x1842400c783166d))) (q (q (w 0x368a404c21707b2 0x115451d481d818e 0xeac1d88d6d092a 0x15842ad8c34903f) (w 0x211e143869a9047 0x290242fcb6d0ebd 0x1f02487c4c909a6 0x147c73e4b378756)) (q (w 0x2da610a861496ab 0x183a5bec5f314f5 0x3f449b4c4f8c76 0x3f4691895c9977) (w 0x158c0a54d4b81a6 0x198c669414b8e56 0x2b6a669c3470a5a 0x1a2c5c04adb8e56))))))) (q (q (q (q (q (q (w 0x2af42b88c809ac3 0x365c3014d858e96 0x36ae3358b4c9b53 0x4d26f0c3c907d9) (w 0x4042054dfd81f6 0x2040184edf81e6 0x3b8e1d78a7a9dc3 0x2832772c0f50275)) (q (w 0xbfc4f94ee98612 0x2834777c6fb1dd7 0x1dcc23a86d29de7 0x197432f8e4b14da) (w 0x11fc3838a4a9deb 0xea41d78b7c9def 0xe044bf4b7d8cba 0x197c2ac85650ebe))) (q (q (w 0x3ec07883a69df3 0x2a5a77dc1cd026e 0xb1c77a8efd88fa 0xb1e128824d0592) (w 0x368c28c852b1869 0x190477e4ef58f0e 0x94412682c9058e 0xb2618889f2858f)) (q (w 0x257277fc65f1451 0x3bbc54b4cbb9976 0xc6c49b4eef8612 0x3bbc5c28a0c9e03) (w 0x197c5b442c7858e 0x3bbe7778a0c96d3 0x3c0e18482fb1419 0x29ea782c2f71419)))) (q (q (q (w 0xa40f74f078e0a 0x98413385ea9e13 0x3c2e3818a7a84c3 0x5da4b7c65f12dd) (w 0xc3c49b41938326 0x3c3e37d89f29e1b 0x1fca788c6f51535 0x3582789c3330676)) (q (w 0xbfc5064d618c32 0x2a5c17d8ef29e2b 0x1bec54b4ef39e06 0xd7c1b48f049e07) (w 0x3c5e1a08b4c9e0b 0x3c4265fc3c9197d 0xc344f94f118a3e 0x6dc65d4f198df6))) (q (q (w 0x133437c8a4a9977 0x3c760788e7a9e37 0x3c7e39685170e71 0x3c86188870513e5) (w 0x4de25a8e0d026d 0x414380835d05cd 0x4f40e7831113e6 0x13642698a6d1496)) (q (w 0x24dc25c8253049a 0x11f411782330636 0x8cc10f4f239de6 0x16c25a4f2580a6) (w 0x3c9c1ef84b49e4f 0x3ca61638ef3080a 0x3ca679484e51e01 0x3cae5648b79197d))))) (q (q (q (q (w 0x2a1c796c70d0e41 0x3c2a797cf23058e 0x3bcc1028b790322 0x3cba785c2c7150e) (w 0x3ca452e8f0b1192 0x3c2e1638a870c4a 0x17ca794c05b07bd 0x29ea798c235045e)) (q (w 0x12d452e4f339e42 0x10147948f330322 0x3bcc10282c7150e 0x3cd679788c916f2) (w 0x3cd479bc61b1e65 0x2a1a79ac2c7150e 0x3cee1638f399e6e 0x3c0427483c914b9))) (q (q (w 0xb1c5438f33100e 0x2de479a8ef3040a 0x29b479d8f2f1192 0x3cd63478b4c9e67) (w 0x292a79dc0fd1d75 0x8d41178f0b16fa 0x1c0454d8e8f1de6 0x84c76f82e70662)) (q (w 0x8bc50689f3126e 0x11f418483110636 0x29ec30d8f2f1196 0x3c2c5258f331e42) (w 0x3bcc1638a871e46 0x32ee0de8cba9e17 0x16b2781cf0b1e05 0x3baa790c51f0976)))) (q (q (q (w 0x1c9454b4eeb9e06 0xb1c792813d1e16 0x3c8e0cf8ef304a2 0x12cc3a9818f0711) (w 0x94c275813d05f2 0x3bcc12882c71e4a 0x3c2c54b8eeb141a 0xe646e581909e4b)) (q (w 0x2a1c15082f906be 0x3c9452e8f23040a 0xcfc37b8a7b058e 0x283477986f51536) (w 0x27cc7858a971dd6 0x326454f4dcb9e06 0x212456486b1155e 0x11fc1e48b7d0926))) (q (q (w 0x29b45258a5d1e22 0x12e427884ef09d6 0x2a1c32f8dcb0e52 0x8d47858a97058e) (w 0x27cc7868ef3045e 0xc8a117c0d71e06 0x8bc78742358c4e 0x1cea117cf0b152e)) (q (w 0x11fc30542c78e56 0x13ac5368a5d1e22 0xcfc331893709e2 0x27cc53d8a4b061e) (w 0x1bec37b86f91536 0x8bc36a8a930dea 0x1ca425c865d0cbe 0x176c1d78e1c8647)))))) (q (q (q (q (q (w 0x1bd454d89378c32 0x326637b8a7a96fb 0x147c37d89f316fa 0x1d9c37c8a931496) (w 0x2a1c37a8a9b0646 0x29725bec65f1c96 0x1d342ac85630966 0x2b7439282f906be)) (q (w 0x292c28f822d11b6 0xcfc17f8a0d0df2 0x1cac38986fb13e6 0x2a6c1918b7d153e) (w 0x197c7258a870dea 0x372e77f8f1496fb 0x1ef456d82051e09 0x2b746e58a870e26))) (q (q (w 0x2a7c3958ce111b6 0x1bec4f9833f0ed2 0x2df453687731526 0x35c19186f51536) (w 0xc8e64c86fb13e6 0x1eb25bec78b0fc5 0x2ec41ad8aaf0dda 0x1c4c2b18ca911de)) (q (w 0x372e2b185a89933 0x16a2775c4610986 0x15642308f1b1e22 0x223458f84051b7e) (w 0x1be452583af0bd2 0x185c3268a930cc6 0x2a1c2ed86f51536 0xc8c3258a7b0c8a)))) (q (q (q (w 0x11fc25e8ca29de7 0x29b44b78a5d0e32 0xebc2f48ac51de6 0x176c30b86f91496) (w 0x2a6c3318645150e 0x2a4c3258a7b0dea 0x2d624b7c3230c9a 0x23c467086c1071a)) (q (w 0x2de444b8acd1162 0x1cac34586631126 0x2b6c1d78c5a871b 0x81437c8f051496) (w 0x1c4c345838d1a22 0x2a6c331896f153e 0x193454986170dea 0x2a1c3258a7b0bb6))) (q (q (w 0xfb24b7c3230c8a 0x25ba626c5e9189a 0x3c6419189d70e46 0x1c8e11180d68647) (w 0x25be33386651699 0x1ce462dcc0d1811 0x1c4c5da8c189de7 0x1bb41ad87ac976b)) (q (w 0x1c4c60c8bb511de 0xf7a781c3c90d16 0xebc24b4f0580b2 0x3c3628f8bd89e17) (w 0x3c3e2f68de50bd1 0x3c462b386950e91 0xebc6c6c5171b19 0x1e763ce889c9e2b))))) (q (q (q (q (w 0x3c660f483b70bd9 0xfd278dc3631afd 0xac4362406f80de 0x3c9624387869e47) (w 0x3cbe67d81271365 0x3cce08681130f1d 0x3cf639783370e75 0x2da654383c316d1)) (q (w 0xf7a79fc72b1831 0xebc4db4f41970a 0xe042cf49b78bb6 0x101432f87591b5a) (w 0xc9a202ca9f0812 0x3be454f43278596 0x14742d944098ac6 0x36b620886c48b3f))) (q (q (w 0x1fc61b683630fe1 0x3be61918f01152d 0x3c1a667cccf16b1 0xc8c54b8205100e) (w 0x308e23f8c229e03 0x2a5c0828d4b1495 0x12726a5cef90646 0x3c0417d4035806a)) (q (w 0x2e145bc8a870792 0x13b45258e011192 0xc8c54b870b1df2 0x1dc76f4f01941a) (w 0x3d0e77c8139027a 0x3d0c0e5838905f1 0x94677c825304a2 0x3c0650687451e02)))) (q (q (q (w 0x3c0452e84e904a1 0xc8c54b8309141a 0x94677087451df2 0x3c0617a82050c05) (w 0xc8c54b82510591 0x1dac36c425194da 0x23ac1fa8a9308a6 0x24443828a7b075e)) (q (w 0x197432f805f00fe 0x1d5a7a2cef9045e 0x16f632f85cd0b7a 0x300c45b8f450269) (w 0x1c846a588d311a2 0x16f43808a4b1536 0x1c3c77c84b909da 0xb9a2dec323152e))) (q (q (w 0x1c0409d835d0462 0xbec0e782131dbe 0x3be4129824d1e86 0x3b841848a0d0b7a) (w 0x2a7c5368323152e 0xc8c54b82c904a2 0x94e27484b2849b 0x93452e85871df2)) (q (w 0x9365368251153e 0xc8c54b862d1e0d 0x18dc54b4251849a 0x2a5a1aec24d0646) (w 0x16f612683231e6e 0x2a1c77f83031419 0x185c1ae89d70b7a 0x27cc1918a97049a)))))))) (q (q (q (q (q (q (q (w 0x336c6a3424d84a2 0xc0e37385fe84a3 0x2a1a1aec68b1832 0xbd47648205197e) (w 0xc8c54b870f049a 0x2da22decb791592 0xd7c5618bcf155e 0xc8c54b84c50b7a)) (q (w 0x2b74564824d0ac6 0x1c0454d45bd9192 0x11f42de872093af 0xc8c54b84c50e1e) (w 0x2a5c774824d153e 0xc8c77e45bd8646 0x23245648aae93e7 0x1df45168721150e))) (q (q (w 0x13143878ef70e02 0x10142048323152e 0x168c2de8745093e 0x2a5c16489f3049a) (w 0x1f46fe44058646 0x10162028eee8813 0x17fa2dec11f0f0d 0x102a144c289051a)) (q (w 0x24440298079196a 0x32ec09a897f12ba 0x67c0d681b7037e 0x275a205c24d1df2) (w 0x2c7c2d689d78a3e 0x2a1c386872111a6 0x133c205847d170a 0x9343838a4b05f6)))) (q (q (q (w 0x2a5c1648323152e 0x166c6bb440b8646 0x2a5c2058ee894db 0x3b8c1fa440b8646) (w 0x1fc48884630e0a 0x2a5c2678ef900be 0x2a1a54dc24d0646 0x28343908b850e1a)) (q (w 0x13641918a970612 0x28361268323152e 0x2c42543c4610b51 0x275c2d94a9f875e) (w 0x67c0e6891108c6 0x300c58f8a9b026a 0x3be450680fd11a6 0xc8c54b84cf13e6))) (q (q (w 0xc8c54b82c9049a 0xf4371881e93af 0x34c76f84950936 0x133c77c8a2b0ca6) (w 0x207e1268323152e 0x1fbc6d9889d1c0d 0x29ec2af83af1812 0x1b5c73d864912fe)) (q (w 0x11842318a931222 0x114c218881f08b6 0x2c545628b1f0b66 0x197c50688cb11a6) (w 0x8bc515865d0ca6 0x133c4f9840b1df2 0x14840db8323152e 0xb2412689d712ba))))) (q (q (q (q (w 0x12ca117c323152e 0x8bc525824d89ca 0x15642028a5d1df2 0x3bfc79c422f8816) (w 0xc8c54b822f0c2e 0x3ac3c3422f93e6 0x2a5c1178ee88593 0x10c4361422f8646)) (q (w 0x12c40e43238876 0x102e2c78ed0880b 0x124a329c3431a59 0x22fa32ec3b51ace) (w 0x90e32d82430fd6 0x356a32fc7011501 0x90c61a8353079e 0x2b2423f80090f0e))) (q (q (w 0x21a4298400996f2 0x3c541fc42438ffa 0x1cea3f5c78f06a7 0x219c298481f8cde) (w 0x22743978e0490cf 0x21a628b87ef169a 0x219a44ec72f0e75 0x2a42433c7ef10d2)) (q (w 0xad436248698d7e 0xc7618e80309223 0x25764b58b1313f5 0x25fe32a865b18b9) (w 0x27e44f5840b13f5 0xfe2205c9e112d6 0x15b42b9872b1846 0x207a4f9c4bf13af)))) (q (q (q (w 0x2c4c4bb481f8682 0xbec0f18d2a941b 0xd4401c4a2b845e 0x29765068a049497) (w 0x27e453dc6fd13d9 0x2d3419a88669527 0xcd444e48678a2e 0xec41e287c0913b)) (q (w 0x2a6e380893c952f 0x1f02588cb131301 0x1f0607385190a56 0x1afa5b4c2fb1425) (w 0xfe25e7c42f086e 0x1cc41fc4cbb8756 0x1d3c3a68437197f 0x1cc421b82429a97))) (q (q (w 0xe8a6adcb830e9e 0x32221d1c78f0fd6 0x1ffc0ef463b8c76 0x22fa644c3c50792) (w 0x145c61a4d6783be 0xdac3f64dfd8a52 0x32ec249436186c2 0x32ee37e89f886d7)) (q (w 0x124c251802b0809 0x232c4648b151592 0x11fc387872119f6 0x2002202c003097e) (w 0xf2c54b4e05835a 0x46c0eb4e078756 0xeac70383f90952 0x15d42b780db08fe)))))) (q (q (q (q (q (w 0x3b460e589409d93 0x1b12642cc8501a1 0x106c6d64edf8832 0x36b619184fd0486) (w 0x117e22f8edf07f1 0x14c276fc11b0951 0x313a298cd5f09fa 0x1dc44fa4c4f8d3e)) (q (w 0x1a2c6b34d5f93d6 0x3b7c2be47478e8e 0x15f63fd886d0796 0x27e4436c7051501) (w 0x1f0606c87c09acf 0x27ec4f78c4f13e9 0x841fa4edf93da 0x95611782549dc7))) (q (q (w 0x1a1a56cc22f15b1 0x8bc5eb4687845e 0xd2e117834a97af 0x2db20f0c22f03c1) (w 0x8bc1a64b6d845e 0x34ae1178d2a869b 0x3a512c22f1449 0x8bc00a400f845e)) (q (w 0x661178018802b 0x375246fc22f11bd 0x8bc6c54dd5845e 0x3ab61178eac9b17) (w 0x217a0bac22f02e9 0x1044771422f845e 0xfe420785b290bf 0xc6d1878f036e)))) (q (q (q (w 0x88c23e4ee38056 0x1fa63f48a989dd3 0x3bbe00180c71001 0x10d46448e9f11fd) (w 0x3bbc6d184a90196 0x3b2065cac90006 0xfe43d88d91018e 0x29d2644c02b0006)) (q (w 0x3c45c4a5d94ba 0x3b3c6118b4c9d3f 0x3bde5668d53097e 0x3be6001811b1039) (w 0x255a77ec70514cd 0xa741174eff8e0a 0x3f417383510696 0x27ac53a8a0512aa))) (q (q (w 0x125a117c92f1346 0x2a6c4914f078f82 0x3c5600c887a9537 0x1e1a6f5cee91bd5) (w 0x12a407380d907a2 0x32dc5648495186a 0x11fc46588c9162a 0x302265bc4bf0e1e)) (q (w 0x10c41f64f37962a 0x2bcc6c84f39886a 0x6400a8e9e95e7 0x3d1638289789e87) (w 0x1c144d34f478aca 0x7dc33d85f2934f 0x373c47f4f498c92 0x902281c6e70a06))))) (q (q (q (q (w 0x9526e7c3bd00fa 0x1b1c1e04f4b8706 0x17543a186fd05ae 0x2940b0819a9e9b) (w 0x1b1c5c286ac814b 0x5862ea8743088a 0x1ab64f080e31249 0x1b1e38283091841)) (q (w 0x3d1a7a7cd551cc5 0x124c3638b131812 0x1c3c39088cb162a 0x3aea7a3c4bf08fe) (w 0x2c4c4b54f51833e 0x23f47aac3111ea7 0x24927a3cf470aca 0x124a7abc31b0612))) (q (q (w 0x1c844658b150d8e 0x1b1e25f847f0e1e 0x28527acc705140d 0x3b8a7adcf470612) (w 0x259406c8cb71076 0x3aec5c281c3151e 0x24fc4c387051506 0xb446a48f4713be)) (q (w 0x3ba438f849f0912 0x26cc06985650b46 0x234c58f88c916f2 0x2c546a2847f0926) (w 0x12fc38787211196 0xba42b0855b0636 0xc444fd49879eb6 0x261e4c38f47196f)))) (q (q (q (w 0x3d62771c31b1279 0xc245094f47875e 0x3c00a8f149eb3 0x1b1e36388fc9e2b) (w 0xc6c3828c091261 0x1c3c39088cb162a 0x34aa7adc4bf08fe 0x11fc6044f5d83e6)) (q (w 0x12fc39088cb162a 0x2ae45b64f5f8e1e 0x3b7410a886505ee 0x3bfc64481cf14ee) (w 0x15f43c380c501b2 0x2c4c4bc8575186a 0x3d7c4d38a8314ce 0x34c4c3847d0e0a))) (q (q (w 0xac6a288c91592 0x1c844658b150926 0x26cc25f847f0e1e 0x3d6c09286c705a2) (w 0x232c58a84930756 0x12fc23f870f0e42 0x2c4c5ec89789dff 0x3bfc2b78705132e)) (q (w 0x232c58a84930d8e 0x12fc23f870f0e42 0xc6c18889229dff 0x248a7afceff1eb7) (w 0x177c60e4f618636 0xb944f74f638622 0x3640638c890952 0x11fc61a857d0f0e))))))) (q (q (q (q (q (q (w 0x27b401584bf0e1e 0x15d42b782e58756 0x4946a289fb1ea6 0x2c542498eff1ec6) (w 0x232c4648ac908fe 0x26cc38784bf0e42 0x1b1c7af847d130e 0x2ad45c349878622)) (q (w 0x12fc387847f0bbe 0x21b64c3886d130e 0x124c5898ec91309 0x232458a8ac9092a) (w 0x21b439089f91196 0x1b1c4c38a391556 0x1b1e25f870f08fe 0x19de32486770be5))) (q (q (w 0x17b2436c3cb0951 0xa7c0cd49878bb6 0x1d761c1875c970f 0x248a644c7010d8d) (w 0x302e605891901d2 0x3b264f680e31261 0x21b21c1c3831bfd 0x3b444aa4dff823e)) (q (w 0x322447e4ed196e6 0x3d562b28f549dff 0x3d7e0e181c911f1 0x3d7c4a081cd11f5) (w 0x3d8e03f813e9ebf 0x15bc60e85df05c9 0x3ba44e1840b0aea 0x49400182e90e6a)))) (q (q (q (w 0x322477f8f551eb6 0x232456489b30d8e 0x1c844658b150926 0xc4425f847f0e1e) (w 0x3d62172cc89196e 0x1b1e172851f0e02 0x321a644c31b1231 0xb9428f85650e02)) (q (w 0x1c0450946c78d8e 0x3bfe1848a04990f 0x1dac2ea4f558d8e 0x23ac1fa8a0f08a6) (w 0x240c3828a071842 0x22dc09a805f00fe 0x1c8446988d11806 0x27144a580fd039e))) (q (q (w 0x3d9677484bf0e1e 0x3d927b3c6630be1 0x1564288852d0612 0x321c1728f571eaa) (w 0xc6c4974c878612 0x3d727b2c6c71eab 0x1c045394f699346 0x4947b4822f0a5a)) (q (w 0x156477489cf1eca 0x321c17486c705ca 0x1b1e3828a4a845f 0xd2c4db821913a5) (w 0x1c144ec89d10072 0x2db46c582f70ed6 0x251c07e81cf0d8e 0x12fc387898b1bd6))))) (q (q (q (q (w 0xc6c45440399dd2 0x262e7ae82e68433 0xd441a58b6d16d5 0x2d3c454498b9316) (w 0x26de07b81070636 0xdfc5b6834b1655 0x26dc2dc898a93a3 0x8bc29680391912)) (q (w 0x15641728511190e 0x274e07e898a936f 0xf2440349d98b72 0xbec102821512b2) (w 0x6a525c70512ae 0x2de45254b2b969e 0x276438787211192 0x12fc2968039136e))) (q (q (w 0x321c17285110ab2 0x3ba47114039845e 0x292e3808962936f 0x7ba54dc31b1535) (w 0x2b1424b85ed01ce 0x2ad40c88893162a 0x2a342ed8d2b04ae 0x11fc17d8205042a)) (q (w 0x359c3828ee9097e 0x2d3c43d4c89937a 0x3222711c0f30202 0x292c295894f0fb6) (w 0x352400189b7039e 0xe454d81250e02 0x321c17482e5045e 0x226402f8e8c845f)))) (q (q (q (w 0x2a340c883c9026a 0xebc17d8205042a 0x8bc71184bf1ace 0xe44db8a9b0e02) (w 0x27c05c4039990e 0x1d945eb8f4c813f 0x26de10a829e845f 0x24040e282f50336)) (q (w 0x27d434486c3056a 0x23443b1875f116e 0x1c844a48d4f0702 0x14842d3896b13f2) (w 0x12fc38785650a3e 0x3ba44e182e50ab2 0x292e01c830913c2 0xfd2643c0391ec1))) (q (q (w 0x4d402f807f1962 0x17c5124c899386 0x114c1f683f5120a 0x32244fa876b0baa) (w 0x3afc4824c899386 0x45c2548cb18786 0x30741d8857d0f1e 0x14442ac847f1912)) (q (w 0x2b240e78ee91386 0x1c844698c031192 0x27842968949190e 0x1c3c25f89eb0612) (w 0x14a427e88ff07f2 0xe44f182e51496 0x3ec5a788b88afb 0x15d44b54c8981e2)))))) (q (q (q (q (q (w 0x321c6448b130afa 0x270c172852d1292 0xe418489e11dd2 0x46c04a81848afb) (w 0x125a04ac7c102d2 0x1e6458a8095183a 0x12fc23f88d51196 0x73c4a4819f13c6)) (q (w 0x1c3c39081d31202 0x27e437e8575097e 0xb5c5eb8160812b 0x5863b2875b06fe) (w 0x125c1f683cb0f81 0x232c4698b151806 0x252439084bf08fe 0x17542298c1d02c2))) (q (q (w 0xd7c37e8f61012a 0x102c3b285750eb6 0x292c4f5857d13f2 0x270c4c7830913c2) (w 0x12fc387803913c6 0xb9428885591dd2 0xb0412a40398622 0x26dc3af40958576)) (q (w 0x125a0b4cb0d0336 0x46c436418583ae 0x15f66b98d748817 0x21b61be837704a9) (w 0x2a3c57787051505 0x26de21a843b170a 0x398a525cb851429 0x2a3c1e48c878bb6)))) (q (q (q (w 0x1c14541840b1496 0x26dc6bd8dfd0fc2 0x1c844648ac916f2 0x12fc387847f13f6) (w 0x28f477489df09fa 0x2854172851f0a52 0xb9618483110072 0xb945558701196d)) (q (w 0x3cbc70240398072 0x128c758802b0096 0x2b2458f84931a8a 0x232446980c7162a) (w 0x1c8467d89b31196 0xb9625f870f08fe 0xe4172851f1535 0x26de0758eee85cb))) (q (q (w 0x1012172c31105c9 0x11fc24a8eb1036e 0xc241724a3d897e 0x2c7c7a885ac85cb) (w 0x1c844d988d301a6 0x1c3c38f849f0912 0x2b62525c5a3097e 0x3c409c4a9b8cfe)) (q (w 0x2c541888a3c996f 0x1c844698b1f1196 0x27e251ec70f097e 0x26f4509896313a6) (w 0x3ae448049d393ba 0x35ce0e181cd12d6 0x3aea54dc7631535 0x1c044f08d731912))))) (q (q (q (q (w 0x168c38f849f0912 0x1c044a44c89897e 0x274e4e98e451912 0x6a644c1c31e75) (w 0x35ce0078019002a 0x2c7c774830913a5 0x1c3c25f872111a6 0x49451e85210a3e)) (q (w 0xb96188803905ca 0x5d24e9cefd13d5 0x262c4a04d7b829e 0x33ec202811112da) (w 0x3b8a702c9b301a6 0x355c1cc4e458e02 0x24c449981a11cc7 0x1fb406f83431dde))) (q (q (w 0x2e1412b8e0506be 0x34ac3828b1305f2 0x20846f58d531eae 0x1e1c5bc8acd11aa) (w 0x232456484a30096 0x11fc249802b018e 0x232c58a8d451366 0x25c425f870f0e42)) (q (w 0x3516722803919f6 0x38164c281111279 0x33ec086c10d1c0d 0x232456484a3073e) (w 0x11fc38784bf0e42 0x246408889409d1b 0x3d5c58982f913a2 0x3ac667d89711bd6)))) (q (q (q (w 0xe7c67d810d1249 0x125c4648ac90946 0x232c58a847f01a6 0x43625f870f0e42) (w 0x246407b81071151 0xbec1098e8d1dc7 0x3ac40698497021a 0x232c58a8deb08fe)) (q (w 0x145c38784bf0e42 0x1c04702410d8a5a 0x33ec0868f571626 0xc247b080391a8a) (w 0x10643968a96821b 0x10141a187410e7a 0xc24a8493018e 0x232c5668b15024a))) (q (q (w 0x232456484a30096 0x11fc38784bf0e42 0x262c502440599f6 0x3f479d8b7313ca) (w 0x12244e789a312aa 0x1b6a4f2c71f093e 0x190c34f86130466 0x73c5048453026a)) (q (w 0xf0c4a583c907ea 0xf244ac42338ed6 0x3bc2309c9d9170a 0x73c507813508ca) (w 0x184c4a5823307ea 0x73c3634233897e 0x27144a38d2b13b3 0x124440e80210466))))))))) (q (q (q (q (q (q (q (q (w 0x12c092800301a6 0x3ba44b8852d0a22 0x34ac07e89d88467 0x251e4b889c5128e) (w 0x1aac4ecc63f0c19 0xf247308a090696 0xf0c3098c211296 0x184e774894712e2)) (q (w 0x3cc0808b2b1295 0x125c4a3861301fa 0x3ba425f847f0466 0x2432119c52d0a22) (w 0x8ca309c07f0e0a 0x2c5477489e50612 0x128c4698c031196 0x12fc39088c91592))) (q (q (w 0x14b467d847f0e1e 0x2e144824233880a 0x22e2202c9c313c2 0x5d403e8077029e) (w 0x10120bac98f026a 0x2b2425182330612 0x1c3c23f87211192 0x2ad2119cee9097e)) (q (w 0x25e2355c7050e02 0x1bf460e490d9812 0x22645f187f4928f 0x85454681910792) (w 0x284c6b38b69040a 0x11f423f87010e1e 0x43401c82e50466 0x1c8467a84a2821b)))) (q (q (q (w 0x436184810c8467 0x11fc1e28e071e0d 0x128a172c519097e 0x1c844648ac9080a) (w 0x3ba425f870f08fe 0xc441848039021a 0x10162f188be821b 0x8be2a4875d045d)) (q (w 0x14660e781d311f1 0x1d942a4827b15b1 0x1d942c7822e84f7 0x1fd628f8a4a845f) (w 0x2e1454783c90465 0x1c3c23f8309142a 0x4344ef8039097e 0x10bc1fc40399dd2))) (q (q (w 0x16c466d8edb1e66 0xe7c2b1812701c2 0x12fc79989d6821b 0x1f043c7836a824f) (w 0x80a119c0e701b2 0xdae11c823f0c92 0x2daa217c3b1166d 0x2aec55c834b10da)) (q (w 0xe42b18f549133 0x354070878e92e3 0x17a40148de493bf 0x24c449985db0bda) (w 0x29dc4ef8f0a93cb 0x2e146c883cb1266 0x11f458a8f570e0a 0x2b24254839f13ae))))) (q (q (q (q (w 0x1c84465847f1192 0x391425f870f0072 0xebc3ee89e49497 0x3ba4001893113ae) (w 0xe439088cb158a 0x49a4f2c70f097e 0x279409480e11d36 0x12fc01c87211196)) (q (w 0x292c5c287050e1e 0x321a4f2c47d1eae 0x20ee49889331076 0x5dc17381511659) (w 0x25e40e382970696 0x269e38289a712ae 0x1f9441d8127076e 0x348c288839d13ae))) (q (q (w 0x11fc4f289b3092e 0x2de44658b151dd2 0x1c3c25f87211192 0x25c401c85770ab2) (w 0x292c5c287050942 0x49e722847d1eae 0x20ee56d869710cd 0x3b8a093c309024d)) (q (w 0x348c18d8925169e 0x49c1848e4501a6 0x1a4c3a5412788fa 0xebc3f8867110cf) (w 0x12447678ef717ca 0x228456e8acd0e1e 0x1cac25f8c230ffe 0x1cec41f8bf69143)))) (q (q (q (w 0x32c198834b0bbe 0x226c00e807d1576 0x252c5048edd1af6 0x4942ac899312da) (w 0x226444f40cb9da2 0x20fe4ac897b1356 0x85417b8c2b0c29 0x227a30ac0c5107e)) (q (w 0x25644bd89ab1af6 0x1854076801d170a 0x36441e580cb1dba 0x2b2456684a90786) (w 0x494395855915ba 0x158c2bb8ed10ada 0x48400080ec8197 0x144429680cb018e))) (q (q (w 0x232423f88a10926 0x15b42bb847d162a 0x1ec43958c230ae6 0x49400189d70f76) (w 0xe439088cb024e 0x274a065c4bf0e1e 0x18561d78f47134e 0x18523d8c0171af5)) (q (w 0x26cc24b8d230a22 0x232c58a847f0196 0x156438784bf0e42 0x11f401c85770ac6) (w 0x300c64e83f48197 0x1c3c25f872111a6 0xc76882430822 0xfc1f84615824a)))))) (q (q (q (q (q (w 0x232456483cb0952 0x1f0441fc8d31806 0x1c8423f84910c2a 0x15dc2b1870f097e) (w 0xc01c85730ada 0x1f060658127024a 0x1aaa32fc7050cbd 0x2c543e084930196)) (q (w 0x11fc38787211196 0x21b417a47c1897e 0x1aae35584969133 0x2c5423f80cb0f82) (w 0x1c3c25f87211196 0x95c1d7883a8197 0xd7c43689590e96 0x251400d8b51170a))) (q (q (w 0x1cac69189411296 0xc4648add159a 0x11fc24b8417024a 0x1c3c39088cb162a) (w 0x1f0601c89b3097e 0x2daa41dc6e716b1 0x18fc11e494586fa 0x34c3554971842e)) (q (w 0x1c844658b1508fe 0x1aae3e084bf0e1e 0x34c07e80f30202 0x15cc2bb85630196) (w 0xc24093847d0072 0x1ed46fe880a8197 0x1cac67c812106da 0x2b746b288cb0fa2)))) (q (q (q (w 0x11fc251804b073e 0x12fc39088c91592 0x49e01c8cfb0e1e 0x77c34d86b50be1) (w 0x12c445f8d4b051a 0xb3c42283f709fe 0x1e34249861507ea 0xa43d987b70f76)) (q (w 0x4841d880e70042 0x232c5628b151002 0x2b746b288d31806 0x128c1e4804b073e) (w 0x1fdc67d80c7024e 0x1c844648ac908fe 0x49401c870f097e 0x217c6ad41df8196))) (q (q (w 0x10bc1198493103a 0x77c68e836f0e62 0x300c56e88cb162a 0x128c025839f11a6) (w 0x1fdc67d80c7024e 0x1c844648ac908fe 0x49401c870f097e 0x2d1430941278196)) (q (w 0x2ee409084631a3a 0x4ec0cf80210052 0x3aec40e84910f76 0x399c51e8d2f09e6) (w 0x122406381270b46 0x232c562871f093e 0xe7c4698b1f15ba 0x32c67d84a30096))))) (q (q (q (q (w 0x11fc3fb847d024a 0x12fc39088c91592 0x2192090c0390e1e 0x4d476e807d0e0a) (w 0x20040628f450396 0xb946ad4127824a 0x77e3e8836f022e 0x12c1cf89d3024e)) (q (w 0x168c7a88b02824f 0xec41d783e1024e 0x4844d98497082e 0x2c5438f849f0912) (w 0x234c58f8add1196 0x2324564847f0946 0x33ec38784bf0e42 0x48623e80390196))) (q (q (w 0x232456487f70d55 0x34c08080f301fa 0x1c3c01c872108fe 0xe7c56e81df097e) (w 0x232456484a30096 0x11fc24b841719f6 0x1c3c39088cb162a 0xe406989b3097e)) (q (w 0x49c3fa865e824f 0x4840698497075e 0x11fc06588cb162a 0x11f438784bf0e42) (w 0x49e5c289328243 0x128c1e4831b124a 0x1c844648ac908fe 0x32c23e870f097e)))) (q (q (q (w 0x176c32e40cb8242 0x24c2090cac5162a 0xc2406541df8dfa 0xb3e0ba89c28197) (w 0xaac4f681ef0a61 0xf0c4828dad1d7e 0x1f544fc83ed1abe 0x1dfc43589f308a6)) (q (w 0x3844ef85d10ba6 0xb3c49184f701aa 0x20fc1198949038e 0x2b1438f849f0912) (w 0x234445b88d31806 0x278477489c313c6 0x27ac2b9856d0ab2 0x32c2bb896b0ac6))) (q (q (w 0x124c288849701a6 0xe439088cb162a 0x8ce25f847f0e1e 0x232446588a11975) (w 0x278c38784bf0e42 0xe460e85730ada 0x2652167c2330196 0x1d2c0fb8f4912e2)) (q (w 0x1dc5a8835f10da 0x5d407d80f11172 0x263c395852d1292 0x357c2ea41758a22) (w 0x381c1f9845308ca 0x17c03e88b9018a 0x39ec09a8edd1202 0xe7e4f581cb13c6))))))) (q (q (q (q (q (q (w 0xfde75f86af083d 0x1dc421c8d5513de 0xfcc22985d51abe 0x2de43a2842f007e) (w 0x270c4f188d31806 0xec406589eb1dd2 0x2b2425483af0756 0x12fc01c87211192)) (q (w 0x3cc221cc47f0e1e 0xafc36088990cc2 0x114c48080c30542 0x27d43a389a91d42) (w 0x1f401b803b0cee 0x10e406280cd1172 0xe7c0858cb10952 0x5d44fc824302ca))) (q (q (w 0x1ffc16789b30a22 0xa5c60e83ab075e 0x2b2423f84890396 0x234c60188c915ba) (w 0x12fc39088d1116e 0x3ba44e189e30e1e 0x15b42ac89e1131e 0x25ac2b189eb0ae6)) (q (w 0xea406580390aee 0x3360658f610466 0x17b41af86e71705 0x8544f6802905ea) (w 0xb944828cb1103a 0x270c4f18add158a 0x128c02580cb13c2 0x31c24988c91592)))) (q (q (q (w 0x232c58a847f092e 0x33ec25f870f0e42 0x3ba40928039019a 0x307201cc0cb1ec2) (w 0x2b2423f84a31962 0x1c3c25f87211192 0x32c77489c313c2 0xc4418480cd0072)) (q (w 0x3a476881348073 0x306c12a40cb81a6 0x1e1c6fe40cd90da 0x124c06d80eb02eb) (w 0x33042514233892e 0x95c64042438792 0xb9620883ec859f 0x81410a85ff1509))) (q (q (w 0x2de417d86590cae 0x12fc38787211192 0xe45058ee913aa 0x945be40398612) (w 0x9ee13d8d2a873f 0x212c296834719a1 0x1f46368b5a8873 0x4e409a84f10963)) (q (w 0x25aa25fc1cf1dba 0x12fc27bc9830df6 0x8b462d8a7e897f 0x27dc29683430e0a) (w 0x4e227fc4f112c2 0x13fc27b85318396 0x172e2e5898e8be3 0x29c225fc4bf0be1))))) (q (q (q (q (w 0x12fe25f85f18f0a 0x7cc309c86d05f1 0xa5e14b834b05ce 0x18566c88b0b0321) (w 0x19764f786f713da 0x10bc1f889d7105d 0x197408981291e66 0x15cc2b6847f0792)) (q (w 0x3544f1803913ee 0xbec10289ef01c2 0x15dc25f8923170a 0x71c14b847f0ac6) (w 0xe406985cb0ab2 0x191476a86108227 0x258406f893a8253 0x44c60586fb0cbb))) (q (q (w 0x158c2bb84bf09ee 0x17c423f803901a6 0x2ba2089c5630072 0xe408984bf95d6) (w 0x27ec3b48d4e8227 0x172c0e3829713ee 0x19de4c58aa88cbf 0x1abe01c86ab8df6)) (q (w 0x1d1e0e784f10271 0xbec4f782050c29 0x1d1c4918111170a 0x25ac37b89ed0f0b) (w 0x197c2e586af13ee 0x257232fc47f0072 0x197c35589eb0aca 0x1aae2ac80390b96)))) (q (q (q (w 0x6441d787931125 0x2e1417d8a8b040a 0x1c04553852d0686 0x1c1401c896114fe) (w 0x8dc645478d8df6 0x1da4278813b0e52 0xe44fb80d305d2 0x15947a947b39816)) (q (w 0x1e344fd87b313d6 0x44e06981130d56 0x2a2a14bc1c7052d 0xedc0148ac5130e) (w 0x44477c88ed170a 0x29fc23f8bb31a3a 0x2a9c39581650e0a 0x64a355c0390e02))) (q (q (w 0x151c3f382f90696 0xa5c2c6858311ae 0x64e2e584f7038e 0x21cc06383351015) (w 0x3c8470f8bc50d2e 0x1cac38a847f1b82 0xa5e1c783d10a3e 0x67c0de8ebb1275)) (q (w 0x29c45c28a8b052e 0x1c0455386ab0326 0x44c069849f0912 0x2baa14bc039146a) (w 0x90c02f813b09fe 0x2e145458715075e 0x1c1401c8a7f08fe 0x1e3c1b78d4a89ff)))))) (q (q (q (q (q (w 0x12c0908add1dde 0x387c439887117da 0x29c40cf8e670a42 0x2e1454584ff1d76) (w 0x197406f80e701b2 0x28d453f829712c2 0xe423f849f0912 0x1c1438a811305d2)) (q (w 0x128a06fc6fb01a6 0x37d44778bb1120a 0x1c545c282f906be 0x2d0406f811308fe) (w 0x37e01c80df13ee 0x2c7c55f810d0945 0x43638a847f17c6 0xa5e06986af0f19))) (q (q (w 0x27dc069847f0f09 0x163c4f6896b0072 0x27dc069865f0dee 0x27d227fc9fb0072) (w 0x3caa32fc9ef1a72 0x1abe43886ab8e32 0xbec5aa89ef040a 0x27dc5a0895d170a)) (q (w 0x13fc3c2c9eb0072 0x172c08980df052e 0x198c4fa44ff8072 0x27b4394864d0c16) (w 0x1da427889ff0a5a 0x25244fb8ae90dee 0x27ec27f87851816 0x11fc08980df052e)))) (q (q (q (w 0x90a06fc0390b96 0x4d42bb805f075e 0x1c5423f81cf0326 0x2e14545870514fe) (w 0xdbc4c141138072 0x147c0cf81c3089e 0x12240898a711d76 0xe43808aa7093e)) (q (w 0xa5e0888bb28227 0x2b541b683631e2d 0xf3c372844f178a 0xe3c0de851f1516) (w 0x64c5388b850ac6 0x1cac089893b052e 0x1c143808a7f154e 0xe451a80df08fe))) (q (q (w 0x64e5a78b5a8227 0x44c227c0f7020e 0x14846dd41138072 0x30c227fc47f1cce) (w 0x2c9a2e5c72b0686 0x14ae29583b5010a 0x11fc4b085cb15d5 0x44e06f81130072)) (q (w 0x1ae1d7806b1061 0x44c4dc844f0ced 0xf3c616444f8072 0x18043a08287083a) (w 0xe640b5816d1a22 0x20843e48b7911ca 0x307c429884916e2 0xd7c57585db0a5a))))) (q (q (q (q (w 0x95c2838a8b040a 0x34ac5c282fb05f2 0x26e451a847f0662 0x29fc58989830342) (w 0x3d7233bc0390e0a 0x19dc17347859372 0x19de01c878512c2 0x19dc08080f30325)) (q (w 0xf4400446778072 0x1d040a1841d003e 0x23940b5816d0952 0x2dc42b787c91592) (w 0x4bc42688531092 0xd0c23f852d183e 0x1c1453f8aeb0bb6 0x141c54589830222))) (q (q (w 0x24ec0d78b851626 0x2aa422789610cee 0xba401c8a350226 0x31c4301400981be) (w 0x2200fc68b15b6 0x233c3e840098df6 0x27b41778cde8227 0x27bc01c89f70dee)) (q (w 0xbec10a820501be 0x198c4f640098012 0x2625e800881bf 0x23ac097cae319c1) (w 0xae415d89151542 0x84430a8a8a85df 0xc1c49d444f840a 0x1e1662d822c8cef)))) (q (q (q (w 0x2afa3c6c3430a5a 0x183a3d9c5631d12 0x12c409a47b58d46 0x235a258c0fd1dba) (w 0x12c433b47b78a72 0xe46658983038e 0x24ea3ddc0391422 0x29c43d981151912)) (q (w 0x127c6fb84890f76 0x245088ccb1306 0x1e344b047b38072 0x1ece01c847f0f66) (w 0x20cc3ddc05f07e1 0x794102885b0472 0xf2442c86151b22 0xaec34386431516))) (q (q (w 0xe423f876b0d4e 0x24523e0c3af0bbe 0x8e43fac8eb00fe 0x31d447181e5116e) (w 0xd4a177cce105de 0x364410684350fca 0xbcc2548abf1bfe 0x22344068ac916e2)) (q (w 0x1b9c2f4888f110a 0x8361d7847f0dd6 0x14a4106844f05dd 0x1f0455086630c16) (w 0xcc41a583510502 0xe44dc822308fe 0xcbc12a420d8e6a 0x1f040aa82548503)))))))) (q (q (q (q (q (q (w 0x2a8417381f301a2 0x4741b38831041a 0x1fc4c18b5b122a 0x12c402f807d00ee) (w 0x1cd407e81cf026a 0x19dc1d780391372 0x28444fe80391552 0x1ecc004849f1bee)) (q (w 0x6fc769420d8072 0x15940d68e1e85df 0x1224644867685e7 0xcbe01c849f1422) (w 0x260c1a9c11d05e5 0x37dc508847f065e 0xe4538851f093e 0x2fd2106c009041a))) (q (q (w 0x366454583c90a06 0x2394550873d0ed6 0x198c33688571126 0x30243058db316e2) (w 0x5fc2d1847f075e 0x14b401c8aa90b1e 0x24a4545432f8686 0xe646c8876b0542)) (q (w 0x198c40c88571542 0xebc3058db30cc2 0xd9c0d0803908fe 0xd0c1978983023a) (w 0xe44b0852d1552 0x127c6fb8a1113fa 0xe410687b30012 0xd947318a8a865f)))) (q (q (q (w 0x156c2298b4d1baa 0x1f2c2d983390ab2 0x21cc44988e50f8a 0x19b45508819105e) (w 0x36cc5b886610cde 0xebc604860b0852 0x14b401c89b908fe 0xcbc5388343036e)) (q (w 0x37dc3d98aa912c2 0x284410689fd093e 0x37ca1b2c0390012 0x6dc1b28983023a) (w 0x127c6fb8a1108fe 0x8344b0852d0012 0x83601c832f14e2 0x2d9a197c58d11ad))) (q (q (w 0x2d6a1b2cc0908c2 0x118c5b3443580ee 0xe4575444f9812 0x11fc5798c088963) (w 0x19de15a8b428a07 0x29fa106c20d0961 0x2d6a258c0390e0a 0x1ece76e813500fa)) (q (w 0x34d2106c20d0961 0xd5467544b180ea 0x83625e820c86ab 0x1cf23e0c119085d) (w 0x1dcc39447cb98b6 0x20066198ca08fef 0x21ea0a5c51f0295 0xd92405c07d00ee))))) (q (q (q (q (w 0xd2c1734365836e 0x14841b2480d81fa 0x20fe03b812886cb 0x36441f6855b0f81) (w 0x37fc1e48aaf1562 0x3bd23e0c47f0e3a 0xfc46048f390042 0x2b246018b7117ea)) (q (w 0x46408f8885111a 0xf243d188590bda 0x21161d7847f0bb6 0x3a82426cb171811) (w 0xc1c49e485f9162 0x223e102823c90d7 0x29bc544851f0a05 0xfb43448c149143))) (q (q (w 0x12c2467c3c91026 0x69c70f44b1857e 0x25c63348daa834f 0x2402106c6fb0419) (w 0x34c232813f03a6 0x9f47188c4d00be 0x11fc4f789050bb6 0x27dc2788c1d13da)) (q (w 0x1dc755498b8072 0x3c412788b903ca 0x3b445d3874701a6 0x27ec686878d1292) (w 0x262c32287290ed2 0x13c475289f50cc6 0xe44fb847f13d6 0x1f023c6cc1d13da)))) (q (q (q (w 0x19144fa89ef08c2 0x1f0601c89f70c9a 0x34e434483e313e9 0xa8414882211c96) (w 0x197a1f1c23d0482 0xe44fb88450f2e 0x85c0c889ee908b 0xf8e11e83e3040a)) (q (w 0x17c03f8c270599 0x21140f283e29317 0x52c4fd803913ee 0x20cc3e088b716f2) (w 0x30244248ac9109e 0x244fe89e108fe 0x834491851f1316 0x244f089230f1a))) (q (q (w 0x80a1f1c20d13da 0x9ae13581290016 0x8340048bef07c5 0x18540f2888e8013) (w 0x8fa1f1c47f10b2 0x27e2135c23d04d6 0x27dc37b820d0012 0x124a004c039041a)) (q (w 0x1b9c63f461599ae 0x198c249861516e2 0x1f0660289228f1b 0x220d3c565034d) (w 0xe410689f70dea 0x8360df89008013 0x22422c82d0f89 0x239439c4009897a)))))) (q (q (q (w 0x124c30a8b710dce 0x5d2447c66d076a 0x13c475241758aea 0x233c33086149317) (w 0x21245bc83af0bb6 0x11fc604884f1066 0x1ede2a387b69327 0x2a0455a87bb07c5)) (q (w 0x364442d88330792 0xebc30a43e388fe 0x14dc2a28f428c2b 0x215c58a8d408a6f) (w 0x12f423f8d9110b2 0x17b23ddc5db075e 0x2b14420849705b2 0x75c3d142d9962a))) (q (w 0x8e44d3c3f903ca 0x355402f8dd9040a 0x224c1f883ed0322 0x145c3dd82d9105e) (w 0xf243e585db0a52 0x1b3c54584bd075e 0x28d4004847f0c86 0x6cf8072))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(3,118761685328007),(4,6235476935654773530676),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,2576175540341064600133235500367910),(23,1121523314164293729),(24,1376296),(26,8117540287059636330629),(28,66527433515093),(34,572010483016966175),(35,8892402627796626940069),(39,128450951049373550557331463),(43,113260906021007),(46,7305734904839054360711),(53,37783101282029766648733713),(55,99135754527527676150095897),(64,1843241),(65,1153058409375604889),(74,1085469776657326242),(79,53199193144132843315757192),(82,549711271537550549223010877575),(83,1144045712428351662),(90,11806425148020893155345),(100,38387564200851427920691238),(101,46246430547039911959314453),(102,549700692219197857197966221469),(103,837758051981418645),(107,1376309),(110,954848886466486293),(111,8412526014271543156788),(114,1193490186344906756),(124,117108659953811),(133,954862087519248519),(134,71282427402458385694621018403612336149),(137,314474553264177512983009214495),(144,1032473428635801320755160563789),(145,1121515609998917656),(147,824251650742730776),(148,9187518997880366219398),(150,2109610786955935948807241818439705),(151,13614260143428863828028),(155,69521204589668200392892564),(164,972870438983245969),(165,4686035998007800537143),(166,7822243738899901522004),(171,120407060545683),(174,1531274456680013844),(176,42374274372414038500227488408430444701),(179,257519336712220041676589662216),(180,631421963775930971221933686943),(183,99135754595086069882454024),(186,170158797658472577358491870530887147896836),(189,74961370570721160960606224),(193,13245230667667914391560),(194,8296347353719751609328286917107718),(195,117657945423925),(200,1612345298226176038),(201,9150409312210277924984),(211,2393564521407059343750799619727382),(218,711654512695975969),(235,15089819494550180372486),(236,118757523628041),(237,9445872508950931800237),(238,13245334269153927553118),(239,139098422280216),(240,105015844151461),(243,1148554810150944999),(247,10773132750418941878276),(248,10773348923201055662084),(255,2109625644956490476513404419096584),(256,279807093712985204193801535505),(257,1026919682631049348),(261,262460819745340580137078677510),(262,810727104273874977),(268,684627416702812281),(270,3691814546196360548097185681571974),(271,1035923583082487942),(272,1035927981531652230),(274,139654620700759),(275,59489605699247644798197262016091332645),(278,1711437685778513980),(279,631425892895399069774387585172),(281,462804790350063770747394164116429618978822),(282,31133566511758590756814889),(289,2393581855892376708450114781872136),(290,3791270978429380427069598030200042401133142022),(294,122060220833945),(295,20771479603946579948194065947702886420),(296,32154452287398636290799854303080767508897197293600),(297,123709958054041),(298,102266259734690),(301,14020088501504192159789),(302,136901412487222),(304,13134550210374361653293),(309,5050894465311373113922152805220488),(311,72845455238512379174199438),(313,6383316631413488566420),(316,67103352950413652806238343),(317,631425892895493646466141102228),(318,267426484283635823772774727688),(320,77075957759925228714320029),(322,14093884496544902029359),(324,108203214755541699262930991),(331,38388006855147505152417817),(332,38388006850629059836379167),(333,138555176222820),(334,16040517807),(335,131957436235919),(343,1535796199658586172),(345,4169450597801190039569),(350,72845455265533977341075596),(355,1711437685778645052),(356,119989023840511190087385094),(358,31435797966662248050589704),(359,428365641083155444199657586746),(363,1148557009174143198),(364,567611261144642932312032000848149011267637),(370,99135754550050072937676868),(375,1585320401323098129),(377,292183169117072673797705031702),(382,12752183335),(384,4381527881580363904293359432728593),(385,108203399286036679835312166),(393,127243907112951499488690244),(398,11275280409),(401,13577312602189103489072),(402,262462330902642123870004674578),(403,126035017979635242799374362),(407,74961702855362755492569208),(412,1711436584052023325),(421,851279847053607069),(422,1139514621721690274),(425,292183169117072673797705228319),(426,1139510222534189209),(429,3449191),(430,7748766872050815147554488925798438),(432,1783483730783207455),(434,34155881083313711586361373),(437,596741507091464576815783280772),(440,3791270980257251470388837298136545044487118854),(441,14093884498192558907423),(449,1148544913472086175),(450,9445881505702544326814),(451,314474553079800153585719427120),(454,108505778346419773464436837),(455,4686035998007800537158),(461,80273342496835),(463,10883889788148015767558),(465,31058303734153268415375268764444711876756533985284),(466,125358554259588),(467,896305396087570564),(476,11953940565911115702276),(478,116561924366468),(479,125358017388676),(480,5192923328738667914020240177209492),(489,12027736550504854511622),(493,126458200178887),(494,117661570228358),(495,126457663250566),(497,343043178092991584577792924628841656918038),(507,76775645023141753464930473),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(514,1022575349041108863298931408933),(515,986377388634980484),(516,761196308493181061),(517,103367511405016791359152135),(527,1071983720276615337),(532,309519165702428384635591819296),(535,262470492295739758674184388614),(538,74959636504734939191738488),(540,309521886043736398337828888605),(543,124825649582289029129879566),(551,250093207781369743351623188497),(552,8892371093253319286929),(559,555401969594952438438998576675246869856304),(573,131956429430928),(574,1376377),(588,136899398893592),(594,12617996333166656798742),(597,1148536666665377990),(598,7896161325634938413108),(600,52292277418492987725455495),(607,8322482228),(634,1121519467081941144),(635,86869472083998),(639,38386973837479377618837524),(640,12544213862120780636180),(641,31133566511759140646985750),(643,136354877857879),(652,1013398437112283152),(661,2048733844561317598386226358026257),(664,1013428674085724308),(665,136905304703060),(667,9335065932723052249140),(681,1135030266232471708),(683,3088737),(702,37729248639774514470961873101197299724317882728485),(719,106389051190801168849281056),(732,1499299),(734,119989097627488584571437060),(741,38388006855146405640773652),(750,815235655193903188),(760,123153356161076),(764,7281642569768113944765577919234101),(771,14093884498194169970750),(772,1049465721267609783),(773,309517654545131346151762182204),(777,100616857993375),(778,267426484283635825973006082130),(796,2231322579063421599475568906747957),(797,1148550411634647238),(803,13171430182774425428050),(809,1711436586065502237),(814,9150287705672744869909),(815,9408960972862650105908),(824,13429734148748914294828),(825,13429788193594314162220),(826,13429788191944442740780),(827,15975389308679251820561),(834,1144045712428294318),(835,633901471333153050184327233708),(845,13503521126143398363182),(846,13503584177088541343790),(848,2271899778577775274351287710793772),(853,124825428261901888117202982),(854,6715425574331791884309),(855,106691540967682450496610342),(856,12618144956902162473030),(859,136901412159542),(860,1134986279256858705),(861,5152328797761643523430703074508974),(867,66497598579374392717058196),(871,192332887409485126255533239595889486618974573854105660),(882,240187873930778823019364352020),(889,15790962431127678763058),(913,434217),(927,63140865368410444705342629295335899156),(931,1121520012810723476),(935,1720444884026638398),(936,1589840494832894014),(942,9445881505701805949087),(944,1157565308677881968),(951,614083547715527965501539106936),(959,1751936540138848260),(960,106389936675054051691593757),(961,1769950938648330244),(962,314474552637006229425351180348),(963,1787965337157812228),(964,124824173590529663033212935),(965,1823994134176776196),(966,2535581006341135265598331419246660),(967,1842008532686258180),(968,9924825742699498405954),(969,126035128795223068785541180),(970,15532572889613377093652),(971,4612194980717128228900),(972,3547423),(973,3547445),(974,1643872141999194156),(975,136903425556564),(976,1769972931565568044),(977,257522661737852840271551954964),(980,3547409),(982,108203214782563847118798935),(983,1013396238090010760),(984,549711874266461908909560070291),(985,74959636536263985612341368),(986,1085495069048692902),(987,9150598491985956544632),(988,139104864895060),(989,302093036697795609217032691734),(990,38388006967746293205008422),(991,1008926177124515936),(992,100067638968372),(993,9335047910074916995096),(994,99135754568064472118321220),(995,98966247473193),(996,3547421),(997,309521885785499997353873653820),(998,103367843595034403728408646),(999,1044931881915957381),(1000,1720444885033213983),(1001,3350817),(1003,3219749),(1004,3252517),(1006,3350821),(1008,3252519),(1010,3350823),(1011,1499311),(1012,208924121587804),(1013,3791296842547986088716047394270324168887156740),(1014,1783483730447679532),(1015,14352044320389790793794),(1016,1819524075560099884),(1017,1842030525603495980),(1018,7464540803486061464095452673482853),(1019,1121528813937500376),(1021,14499618272979467206722),(1022,14794766178158820032578),(1023,14942340130748496445506),(1024,7708197100478707265419444872773700),(1025,139103656788052),(1026,93394131665628081068408852),(1027,13208413748962578186278),(1028,1044962121572753543),(1029,9297920205609078169724),(1030,6678505071188846551193),(1031,3252537),(1033,108203214782563847118823511),(1034,99135939067030406135652422),(1038,163423802254450953630540414980),(1039,1711436586065633325),(1040,3547457),(1041,119687567288493311217205314),(1043,3219781),(1044,11990861078954968186946),(1045,3252551),(1048,37783101282029765507817480),(1049,3481929),(1050,4685981958110874042435),(1052,4464580494630958309396),(1053,14093884491596093481022),(1054,136904231534688),(1055,75264155630635960069464201),(1056,15385134061506068627506),(1057,15938536383717355175986),(1058,124523196779971684787150916),(1059,13503521126143398363185),(1061,102763306749625409194074141),(1062,13023856230184749015122),(1064,1135007172124975158),(1066,2924887),(1068,3800484190580992409622),(1070,14093884498192760496183),(1071,1855545176266440721),(1072,80273342496875),(1073,756685010740740136),(1074,1026900988382969956),(1075,115457101795695841719599151),(1076,111230030337156604477898832),(1077,138548666662967),(1078,860288145685758111),(1079,954843394345042004),(1084,1135033560404377661),(1085,1134987379439861884),(1087,1143994578694602878),(1088,1080944183911415920),(1089,963850593599782998),(1091,1032474637598514425730978979908),(1092,3449189),(1093,3481957),(1095,309516445619311731522587476045),(1096,6937198172226019211501616725942354),(1098,103367511472574634463518802),(1099,3481959),(1100,824253300950188191),(1101,819735405523927094),(1102,208915598770235),(1103,1035908187637710950),(1104,39881505382391236735550624450378113046),(1108,684627416702812184),(1109,1008886589873487968),(1114,36574359983910065415782417),(1115,3481969),(1116,810728206269186100),(1119,15237560108916392214578),(1120,657604719426961424),(1121,38387896309796549677416479),(1122,544992186069606422),(1123,138548934582325),(1126,140202833805527),(1127,32704756805980703324639773474162073918199665713220),(1131,1117012568181407864),(1132,309516142871316449359024087069),(1134,314470925933343354736590848032),(1135,1148541615004549255),(1140,118757994471557),(1141,1657393389933207569),(1150,12215287929),(1151,2555846082366163931527589801771038),(1154,1035926876180766772),(1158,841868141315362127636515667998),(1159,117661972242521),(1160,13577312604388730732561),(1166,15053034108739421585474),(1171,13208440776058035019846),(1172,77380661380311127124476073),(1179,37783101291044113199308853),(1185,314470019275912684102266372134),(1186,100617059377311),(1187,1139509667476054068),(1191,122407650373614628820762655),(1198,824257696311443486),(1203,711649014467035166),(1204,1612380482732597335),(1207,2292182188181463838263381710028846),(1208,2535581007852476998544656895000622),(1215,208915598762037),(1219,13134550211474074664996),(1220,37480722203630075017445425),(1221,1121528813467279513),(1222,15385147562958430838861),(1224,126458334470291),(1225,348489191426225220509497507472148601167957),(1226,8855473082259450224692),(1227,1144039658134085701),(1228,103366404595866019574505497),(1230,77078319244940828349309135),(1232,9445746396616225054880),(1234,12101519022650443505689),(1235,123477341929840959203773305638723754651324374634110982),(1236,500916249433740747871160036878566971506754),(1238,14429184071),(1239,139650191056927),(1240,8855464076159304409142),(1242,1026907584580100126),(1243,210466129132569437224426446854),(1245,4464643552722658508832),(1247,38386973864499874327928857),(1248,1026920778719633462),(1251,1135024768069632089),(1252,1026937271394050132),(1254,314466089676631058704939343894),(1256,631407152995754114171500994708),(1260,1071983720276738217),(1278,1491011),(1279,98966516506685),(1286,1148541062563495966),(1292,77380144799411771899838671),(1294,1026919679208005684),(1296,1135032458745421929),(1298,9408924972107942928520),(1300,1071984270166646953),(1301,17114259628),(1302,1148550411634270377),(1303,9408924972111030050985),(1304,1035953272983052388),(1305,12987016787981905428505),(1307,9297978755151536250903),(1309,262468981064678267941168398340),(1311,12544240884268098887705),(1326,1008875592206434334),(1334,631425591512805177070152302751),(1341,139100301328436),(1347,12987016787982040137816),(1353,98964368818228),(1355,17614096576441723279861470218716069894),(1357,631425893485956101556804010141),(1359,13134550210373489418276),(1366,9445818464103182475345),(1367,12618036870511575359570),(1369,1008923978503233625),(1370,1135032458745126981),(1371,16644489257),(1372,99517413433477),(1374,14093884498194169839678),(1375,103367511432038939215175702),(1376,940937193163728710173769506884),(1377,1720444882952806462),(1378,3416421),(1379,279807698323500494243930701892),(1380,3383639),(1381,2810185),(1382,3416445),(1383,3121505),(1384,4612235505416387600413),(1385,309521886043776935682948923424),(1387,12618036868861905264662),(1388,633902378470230605125892980893),(1389,115457101809206640602046526),(1390,3383679),(1391,3137917),(1392,4686035995259021262879),(1393,3121521),(1394,309521886228302930912586989648),(1395,136901278269492),(1397,12147720312),(1398,1013428674085724296),(1399,108203214782563847118823494),(1400,3137913),(1402,14093884498192089202719),(1403,12950091770787864870978),(1404,13577880095875534782568),(1405,2892119),(1406,3137889),(1407,314470019017617729175188652064),(1408,12654862798066708676628),(1410,1148554809748234456),(1411,1148536116774953113),(1412,7969804157050457325598),(1414,140200014823583),(1415,1148544910854791327),(1416,1148549858656649246),(1417,17114259615),(1418,3416405),(1419,2892117),(1420,103668968123693699798007840),(1421,131953610063925),(1422,1044962120432017577),(1423,3514721),(1424,240188780625111996147993804832),(1425,14130642861308592652320),(1426,3449173),(1428,123709555400863),(1431,1720444884831944759),(1432,314470925933316346881916411912),(1433,8412724170455587283040),(1434,309521885453440587979123294228),(1436,689132662241525788),(1437,8191070527389791625358),(1438,14130714927699797540944),(1439,3023207),(1440,16711122996),(1441,1950092727538810912),(1443,16979525716),(1444,16979230772),(1445,15200554017583478210592),(1446,262470492037476332793191841836),(1447,12282306695),(1448,104465886945415),(1449,15348127969073642995744),(1450,106390084249006641569767455),(1451,113260906135695),(1452,14093884496544566927422),(1453,1116972980930379896),(1454,9445872508950931939516),(1455,9445872508949925167261),(1456,2793781),(1457,2924885),(1458,2109620692289638961272484285153300),(1462,1148522920622260386),(1463,240188176162224716727684694036),(1464,3514709),(1466,3449209),(1467,10846928735012546469897),(1468,3383655),(1469,2941285),(1470,1328598175166021636),(1471,77380587521269540660576461),(1472,2576175540341064627155385100779568),(1473,14093884496545103724606),(1474,15503646889),(1475,72544367756494956485935263),(1476,8892375573760652378248),(1477,3121529),(1478,14020097521897922011165),(1479,136901277941812),(1480,125732897434903800833507376),(1481,1135023662652203097),(1482,954862083559333940),(1483,103065538353158300222816316),(1484,1715941285405900855),(1485,954863183070961718),(1486,954846690396545048),(1487,9445818464106941358256),(1488,38388007003775639376035900),(1489,118757524570133),(1490,116560447045685),(1491,7969754636151019479173),(1492,116559507521589),(1493,38386973855493776128655380),(1494,86871619936289),(1495,2271904730338006202848682145497134),(1496,3449175),(1497,38388006855147505152417814),(1498,2576168111189302633407583976308806),(1499,3449161),(1500,257520848090868998546137546760),(1501,257520848017082022251433558024),(1502,257520848090868998546271764488),(1503,15532626932808569896968),(1504,1878069772278267964),(1505,257520848017082022251299340296),(1506,309521885637935054162676383776),(1507,309521885637926044763861516320),(1508,3579060210201847570461),(1509,7708197100478707265419444872511524),(1510,309521885785468468857410125844),(1511,13577312604388730724423),(1512,2793801),(1513,1139531116677685405),(1514,100065759109144),(1515,1139514621251829917),(1516,54708505568580830419976277),(1517,2576168112700238546999185020272672),(1518,99136086640987944151187464),(1519,7221379650771543236786418746949652),(1520,3121495),(1521,3514711),(1522,1711437685778645084),(1523,102762273731957281459183645),(1524,309517654397557393561750044704),(1525,34155881083315910609518624),(1526,2393564522011669832017055712854048),(1528,240188780625134525140777033757),(1529,963870381587210265),(1530,103366625961301253502320695),(1532,8458230324885248585012813404741700),(1533,981901280825409620),(1534,108203214782563847118676038),(1535,1711436586065731629),(1536,14020088513050473570349),(1537,3514697),(1538,12215287833),(1539,16711598105),(1540,12544240884268300673106),(1541,810733705034899477),(1542,3121493),(1543,940937193163656650380506791956),(1544,136904097587353),(1545,12544348967910376710164),(1547,1121527164602982497),(1548,14093884496544566927454),(1549,8191210155471317229725),(1550,1026919676791791668),(1552,1026920776303419446),(1554,12544457057050414456900),(1555,810727104274112564),(1556,98967321215001),(1558,2150128559605231334346751075393563),(1559,307042983687519092713074475045),(1561,13134635782615975370820),(1562,14610298737421724516418),(1563,1711436584052219964),(1564,2292184663456931934276724996833312),(1565,126458804101254),(1566,257520848017082022251433852960),(1567,2231322579062941979623303044972566),(1568,103366240018453),(1569,14094316844858177626215),(1570,99136086627472197265522758),(1571,1157562001888608368),(1572,1148538865956675741),(1573,240186967125702113058630115348),(1574,267426484283635823773445832772),(1575,1148550411634647206),(1576,102762273731957281459380292),(1577,1499199),(1578,106389051204313617334009887),(1579,6715317457704702353462),(1580,63473212966842433723160157218182643756),(1582,1711436586065690677),(1583,1148548761762848927),(1584,14497275999),(1585,62870636653085369849487502),(1586,12654903335411560087584),(1587,240188780625143531241661005846),(1588,72845455256526777146785932),(1589,103669742959008987713650758),(1590,87421711712403),(1591,1148548761762881695),(1592,3137895),(1593,4868332964280174423327107244474504),(1594,37783433377473435774976036),(1595,977398225181523992),(1596,16711483516),(1597,139650795937950),(1598,117659019165749),(1600,314470321470415540720478142508),(1601,66497856833787026402869393),(1602,9371806272641328906387),(1603,59488916131983744046693912907222417414),(1605,136900338171956),(1606,139650191573045),(1607,138550679928885),(1608,1035946675980918952),(1609,3121509),(1610,972864941223780500),(1611,1607853794636169276),(1612,38388006954236044213231703),(1613,12654903335411828588624),(1615,1013428677844263110),(1616,14020088513050473963612),(1617,69125048709059247403235761365296275538),(1618,1013430327178879174),(1619,881516070503235678486193799188),(1620,14093884498193632993367),(1621,1657386792460812336),(1622,2941269),(1623,1153061707440439455),(1625,19608222563471558921442954922405707798),(1626,99516473909395),(1627,972865490979594387),(1628,13356163207),(1629,125906161991732),(1630,2576175540340474259280834415018016),(1631,123315119627687931564097602),(1633,314472436869243447634991497248),(1634,972869339471618183),(1635,309517654471344368206515503124),(1636,3800443658184345960468),(1638,13171484235866900856880),(1639,63477898215840277688793395428265082942),(1641,20771479603946580317128939724305834004),(1642,12544222869320035377220),(1644,703177750965524787600768081940),(1646,126034354072504369630814285),(1648,14020088513050473963580),(1649,963869282277171252),(1650,2535603290470878943056945564057636),(1651,1499175),(1652,1121528813870391512),(1654,1153061706769293471),(1655,127005875363999),(1656,37783396443447944108728380),(1657,2576106208444534865831480120311828),(1659,77078171589914098054824056),(1660,38388007003775639510253630),(1662,108202698242201285109932073),(1663,123709958054101),(1664,1013428124397019272),(1665,8855473099851636269140),(1666,1035945576267300947),(1667,1080981565830127687),(1668,127558852092039),(1669,309521886228293921513503588400),(1671,314474553079800153584981114928),(1672,108203214782563847118823462),(1673,99135754527527676150095889),(1674,15503646855),(1675,108203214782563847118708774),(1676,8191210148874247463057),(1677,62870636594538024132477063),(1678,1720444884831887391),(1679,1144019321397559454),(1680,9150589481488032718968),(1682,62870636594536924620849285),(1683,136903425753172),(1684,7822126636516986896468),(1685,140200014872738),(1686,14020088513048594579485),(1687,123314344747336099095494722),(1688,12282282047),(1689,12281438247),(1691,1076455979057537158),(1692,140204444623079),(1693,126455112474729),(1694,106390084249003342833516576),(1695,14020097521898996146236),(1697,1711436584052031547),(1699,307042983687519092713074475052),(1700,1134976383651856414),(1702,1148557009375576286),(1703,1153061707239055519),(1704,1148557009375445182),(1705,208915598639163),(1706,108203214755541699262603271),(1707,108203214755541699464142895),(1708,8560113501852780404871),(1710,13134568226422474448964),(1712,314474553264290111771061502000),(1713,1720444884563615838),(1714,1720444884764835899),(1716,12147720276),(1717,108203214755541699463929863),(1718,299617156656100325165124681760),(1719,8228216230858358964254),(1720,99135754527527676284313625),(1721,981897982155915292),(1722,940942028867007175288410374204),(1723,77078319276465475716628670),(1724,13909313454321458249736),(1725,4503239674595355770091976715829395),(1726,1603340298196131908),(1727,14093884494345342009403),(1728,1153061708514443471),(1729,13909390023763541147686),(1730,4259615217133407037068699517697311712884391967),(1731,981902380337037398),(1732,1878070871991222332),(1733,9445881505702342918306),(1734,12544348970109601751108),(1735,9335169515514481582200),(1736,12618036865563303231510),(1737,14056905430107817787460),(1738,107598567378292548068548676),(1739,122060287959111),(1740,1153061708514517214),(1741,1148554810352263390),(1742,314474552489441286234153910304),(1743,122408425186410819356295234),(1744,119688342092277903713206338),(1745,163423802254450952530827460612),(1746,14093884496544365264951),(1747,1080987069898653895),(1748,7261652348774667611242077862289446),(1751,14899929159),(1752,9297978721614351212598),(1754,8458074323888559693652228924153924),(1755,15385071003414905503812),(1756,13023815695588877959188),(1758,240188780772721990180549165076),(1759,9445881515601102094542),(1760,2576175540340953888138649257287712),(1761,14093884498194169970782),(1762,314473646385435442613838397520),(1763,1148557009375060127),(1764,53198639737299335484866695),(1765,106390158035981836896362576),(1766,15089670863666976956420),(1767,574468258824014910867908100249),(1768,13134644787616005505101),(1769,972877036053012627),(1771,36574359983904018034589727),(1772,108203214755541699263078479),(1773,14462814868921438027822),(1774,72845344589573134576918664),(1775,106389051190798420002734111),(1776,99135754595086069882552388),(1777,1148538315999994054),(1779,2535600813381616266739538607964192),(1780,9445881511752274337926),(1782,120894574344944062606491654),(1783,12987052816779059044381),(1784,314474553079800153585719410768),(1786,14093884498192559169598),(1788,1693419988264476760),(1789,111225344855152483302244369),(1790,119688268305299409180672066),(1791,103367511405016791359348743),(1792,1693419988264484949),(1793,616564567463073756074655277190),(1795,262470492369558261266127536146),(1796,940942028867029693286547226677),(1797,31133566493743092534116372),(1798,126457663250569),(1799,314470925933316346881916477457),(1800,1035951623850614921),(1801,123709487833241),(1802,15975623494759893843988),(1803,12282044551),(1804,972878135564640391),(1805,972878135094837383),(1806,309519165813126866775161995317),(1807,2393564522011669832017055712542742),(1808,2393579378198909426282569822519328),(1809,76169078959297067257864316),(1810,981897982155816976),(1811,1724948484660625468),(1812,314474553264218049226603929629),(1813,309514329740854972839673200669),(1814,1693419988264558680),(1815,720662262310903941),(1816,2190757759251544668354817846444052),(1817,9150292209824074612856),(1818,972864940955279496),(1819,1148554810352271576),(1820,972864940955279495),(1821,13208400243661388660815),(1822,14093884491596093440062),(1823,14093884491596093464607),(1824,250093207781369743351488970772),(1825,299612925157454736733852270623),(1827,1026913082138239016),(1828,8458022326779910829354518493823029),(1829,1121527164670107745),(1830,12986944725439730024479),(1831,6957124016109687217982421898657845),(1832,2089338282383977228402261456756818),(1833,12544240887017348177940),(1834,314474552895283167754157989920),(1835,2393564522011669832017055712854047),(1836,13134590746619634556964),(1837,37783101264009319147634713),(1838,215421516141055859897210675204),(1839,1032478869355378394698168442901),(1840,1031427680908943508),(1842,86871083065377),(1844,14315015698960621871108),(1845,1711437685778513949),(1846,257520848017082015651813531656),(1847,12215058485),(1848,77379554490087314904318097),(1849,14497276111),(1850,1148554808607285455),(1851,136904298913951),(1852,761196308224704657),(1853,761195758468890769),(1854,12986944728738600517663),(1855,8560113505701406646407),(1856,118757524570145),(1857,108207678930658481849253958),(1858,1153061707239088283),(1859,1720444885033271351),(1861,14020088513050473963573),(1863,126035128817741066922393660),(1864,981897982155882520),(1865,1481750805778071640),(1866,99516138332307),(1867,77380144857966262831538351),(1868,8302007694811383079048),(1870,1148541614803345562),(1871,65894058146388948185825332),(1872,1657386792662138897),(1873,131956831363177),(1874,1121528813467664553),(1875,1711436585126035509),(1876,1927609367239819317),(1878,9445881514498435940514),(1879,2576128491667288936085707345477676),(1881,8560329682331811217544),(1882,1013428673951506580),(1883,9445746363622755115089),(1884,12986944728738331615249),(1885,74961665921338909939409044),(1886,1013431976379072665),(1887,1040457421293019305),(1888,716156463324733576),(1889,140202833797318),(1890,14462751817976295047214),(1891,37783433305411993647448093),(1892,8412526029114077519893),(1893,13577312602188096593959),(1894,118761685704873),(1895,1711436586065559597),(1896,725163659088871452),(1899,1148541614467629209),(1900,13134550210374361849892),(1902,761196308224704647),(1903,54407786769205916978675764),(1904,1843368),(1905,6678405983748827086872),(1906,972894627769245832),(1907,1121524411662123108),(1909,12987079847173117673559),(1910,139104327958612),(1913,309521886043794948981678317650),(1917,534850247008262335703626612870),(1919,123157517115488),(1920,886422498856803787927416791110),(1921,314473646385417427664969072727),(1922,126457663250575),(1924,10773132750418941878293),(1925,12544240882069076066324),(1926,54708505568580830420017237),(1927,7221260807318735326679160785797124),(1928,115457101795695841048797263),(1929,1842030525804879918),(1930,1135026966690889852),(1932,107598235323386772274356229),(1933,1720444884563640379),(1934,6235715655576511996049),(1935,1711436585126027349),(1936,106390084249006641502658592),(1937,13577312604388730732585),(1938,14647106653327127003140),(1939,118761685573767),(1940,126457663250599),(1941,1022574139598789430053159231526),(1942,1693419987324952664),(1946,18777597050402363529304283675741339692),(1947,15385039471619571621970),(1950,1711436585125765173),(1951,14093884498193834369118),(1952,927850936927592582),(1953,981897982156111924),(1956,1085493417432424617),(1957,9408699767386824523935),(1959,59488916131983744046680402108340305943),(1963,12215058553),(1964,138550679928953),(1965,12080840825),(1967,725163654659670032),(1968,98966248038452),(1969,7969754636150751002769),(1971,107599010140684363212816420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x376410289a70479 0xfb40c88d5500be 0xb64417889307e2 0x11fc2ed87bb0792) (w 0x269e1d784bd0012 0x28424d5c30f1275 0x2a2c5c289b385fe 0x1f2c2948517134e)) (q (w 0x1b3c51a847f097a 0x89401c8aa90e56 0x29fc004833f0ed6 0x36c1d146cf8072) (w 0x125c2f48bcf0796 0x2c9444488b70952 0x236c47088e31592 0x31d467087bb03da))) (q (q (w 0x198c3058529075e 0xf2c3f543a388fe 0x2dc445984a9179e 0x22144468ac51592) (w 0x38c42f480db01d6 0x182c29483a30dce 0xe8e331847f075e 0x212c2968b711d51)) (q (w 0xcfc51a83a28fd7 0x17a24e9c0390012 0x33844708889075e 0xcfc36f86e113af) (w 0x34c73c49df8cc6 0xebc4758497122a 0x2384592847f039e 0x26ac4f2c8e3116e)))) (q (q (q (w 0x22cc3fa813493e7 0x17a47188ac501a6 0xe423f81cf075e 0x71c0b447f58cc6) (w 0x28444c183810b1e 0x1fd449d81150222 0x274c4f98c5d0dce 0x11fc3f5896113be)) (q (w 0xe455086630012 0x2be43074115897a 0x1b3c08a877482d3 0x1b3e01c8aa714fe) (w 0x34c074874712bd 0x3c403b88808feb 0x73c5d38531027a 0x23b458a8f0a93a7))) (q (q (w 0x257c4e989811a3a 0x13c423f87f50b96 0xb7c63a49d3954a 0x2c9423f8f0b067e) (w 0x2419f8ce111c2 0x38c24e9c00913a6 0x73c1d7813901a6 0x2a9433187eb12ca)) (q (w 0x13c44e986e70e56 0x24e23f5c00908fe 0x243b989d3861e 0x198c72c812693bf) (w 0x1cac67088e11112 0x101424b49f3927e 0x2c944f982df05a6 0x1cac67088db11c2))))) (q (q (q (q (w 0xc3c17f893f124a 0x24202c33f08fe 0x1fac20289de93e7 0x101600487730ed2) (w 0x17ac0f281690475 0x23844718889116e 0x198c6708645042a 0x1c745528a8f142a)) (q (w 0x1b7c37087150e32 0xcfc3b98769080a 0x1d1c4b141698012 0x9aa202c0d301d2) (w 0x1a2c31c483f907e 0xbfc5098b85151a 0x18e60048aab08fe 0x24f24efc3c9124d))) (q (q (w 0x18e45514a3d861e 0x1b3c3b481690ee6 0x3b243a3895682d3 0x18e616880d301d2) (w 0x3c4576807710c9 0x73c5d389790272 0x125c54b84a29497 0x14a428b8b151762)) (q (w 0x45c08d88ed11de 0x34745d98ae10aee 0x1c5451184f11496 0x11fc2e589570e56) (w 0x288c18789309447 0x1da45418639067e 0xc3c0044a4b8012 0x2ac617f8a06952f)))) (q (q (q (w 0x1b3c0b48a4b1501 0x35ec3d94169897a 0x7dc43646cf9372 0x3ec5ad8b511ab2) (w 0x292e4dc86cf01e2 0x23bc5c28bb11121 0x224638a85770fa2 0x73c2e285bb1495)) (q (w 0x1dbc07885309497 0x73c44889831496 0x1cac23f8ad112c2 0x1d143ba89ab0c92) (w 0xe455381690012 0x8cc0208c3e9123 0xfb41f884570d6a 0xcfc62e873d0922))) (q (q (w 0x215c5668b150792 0x11fc6c8885b1066 0x292e11b82fa8d6b 0x3c40c94abb826a) (w 0x2b560d088d88327 0x2aec0c9c0fb0325 0x32dc3b745cd8b9a 0x2b544b085cd039e)) (q (w 0x260c004863f1516 0x4d22e6c0391626 0x2d0c41b41938326 0x119417c83f306be) (w 0x1fc48a81a9056a 0x73c0c9883780be 0xcfc1e48ad512c2 0x20da55dc0391306)))))) (q (q (q (q (q (w 0x2a2c75f8eb30786 0x173469581f71576 0x2a84004833f1372 0xe43b58b131306) (w 0x66c14f875e8b9b 0x2aa42e689aa853f 0xe455381691122 0x16ec6bd45cd8012)) (q (w 0x26e409c87b30b8a 0x34c071893b038e 0xe42e689b28b8b 0x85409445cd8012) (w 0x1ece42088928253 0x22448c30f127d 0x1bdc0b44abb9cde 0x2a2a0b4c4bd0b9a))) (q (q (w 0x173610282150322 0x2c344c1856516a9 0x3a3c43988930b9a 0x1c22574c4bb075e) (w 0x1c2600482d10912 0x3a3c02f882f02dd 0x3d240fb83a90482 0x28bc6958a8b0582)) (q (w 0x192425d80391372 0xcfc38489b302df 0x2a9c3be8a710eee 0x1c260b480090072) (w 0xbcc0d686df1789 0x8b45f08abe945f 0x2be617f8a0495e7 0xbfc50387851429)))) (q (q (q (w 0x1e1628f833f08fe 0x2bce28f856315e5 0x2c0e38a871d1429 0x22517c565145d) (w 0x1eec5344b0b9636 0x299c53a8b850e56 0x2e142818a8e8f77 0x1eec28f8af31506)) (q (w 0x2e1454747bb867e 0x269a58dc7150e32 0xc593c5290a2e 0x1cac53487cb024a) (w 0x11fc5338a75170a 0x2cae58d8009067e 0x2d343d6828b0321 0x224c5c287c5151e))) (q (q (w 0x1cbc747866f105e 0x182c373872b0e5a 0x223c58d87cb075e 0x1e52596c47f0a3e) (w 0x8b402588e1136e 0xcfc23f838f008a 0xc59647958a3e 0x2cac3ca8a83024a)) (q (w 0xcfc1748b1b0f76 0x1eee32681250012 0x2bcc1168b990f29 0x2419f8c8d0ac6) (w 0x2be4581851f024a 0x5a400487790f76 0x2dc411947bb8e12 0x313401f888d08ae))))) (q (q (q (q (w 0x176c1e4827d0bd2 0x11fc1d78b8514d2 0x198c09280030012 0x29a213ec76714de) (w 0x9f41d18b850e32 0x2419f8a6714de 0x9f63b381250006 0xe8c4c08b0f1141)) (q (w 0x70c09e43a38012 0xcfc17983a29143 0x1d9c09280030012 0xbce23f827d0a3e) (w 0x2e145448d071e9d 0x224c3e283f90fca 0x3a3c373872d105e 0x127c1d787cb0f1a))) (q (q (w 0x223c17487670446 0x39f21d1c47f0a3e 0x2c4c4bd47e58aca 0xcfc1d182f2911f) (w 0x9f409280030012 0xe8e2b28e5685e7 0x29dc1e48b1312f2 0x147c179847f170a)) (q (w 0x2c3c51842f384fa 0x124c3f283af121a 0x23844728b25163e 0x147c17986df0e7a) (w 0xcfc23f849f04fa 0x20bc622427d8012 0x243657c800885e7 0x11fc1d7878d1615)))) (q (q (q (w 0x6fc1004b038a3e 0x245818ab08403 0x1eec3b3827d121a 0x24ba13ec70902d2) (w 0x240b487bb861e 0x1e545794b0384fa 0x198c3054795867e 0x1e5449f87671272)) (q (w 0x147c19f847f05d2 0xc3c5ea8009061e 0x1b7c3e54af38012 0x147c187893115e6) (w 0x11fc19f827d1606 0x2aba13ec7090012 0x176c23f83af1c9e 0xe9a579c5631502))) (q (q (w 0x3a427f4b039972 0x2c3e23f8e509617 0x2aac5c28af31519 0x9f40b48a730012) (w 0x355472689b69637 0x2de443b84970952 0x20b44198b151592 0x11841e48c45105e)) (q (w 0x26de2ed847f075e 0x2c6c3b08b85151a 0x5a4539800905d2 0x1c24092827d1502) (w 0x5a6004827d191e 0x208c3e28acb157d 0x3ac0eb87871a5e 0x223b0c51d01b6))))))) (q (q (q (q (q (q (w 0x2cae5098b1b85fe 0x1c745468b851425 0x5a613e81690e32 0x11fc1d78b01155d) (w 0x9f40b48a3c965b 0x10430041698012 0x20cc44b86e707e2 0x102c08d885b0d6a)) (q (w 0xfb213ec3c908fe 0x15d422b84a31596 0x124413e878f07f2 0xf2423f85290a2e) (w 0x5a213ec0eb01b6 0x8820b4c7090dee 0xbfc4b642918522 0x5a625e81688817))) (q (q (w 0x38c2248c63f1d65 0x145c5a646b58cc6 0xebc3c647098a52 0x1e763ce86708f1b) (w 0x2b2e2308c9b155d 0x2a2a59bc6e718d5 0x190c0f28a7f0f46 0x25411f82390c92)) (q (w 0x2d6c5a8821306ee 0x26e409a80cb01e2 0x260c53881cf0812 0x2d160788c6c9687) (w 0x10245a1807716b6 0x2d0e4c18a71039e 0x258419f89e519c1 0x3a824f2c72b15a2)))) (q (q (q (w 0xafc4788915116e 0x2a2c11c868b16b2 0x21b41be83f703ee 0x2d6c5a8821306be) (w 0x1d144dc813501e2 0x2a2a1fbcaa10812 0x245415a8b851662 0x29fc1fb805f00fe)) (q (w 0x260c5a18aa113ca 0x11fc5688961039e 0xe4553872b14e2 0xf14703823287ef) (w 0x145c58a8bb10946 0x45c08d88ed11de 0x2ecc3e8857715c2 0xcfc51a847f07ee))) (q (q (w 0x1c5401c8009154e 0x8ce01c80091366 0x29fa1fbc7370bd1 0x8e432481e50f46) (w 0x3c45ad82131cfe 0x73c204813501a6 0x28945458ad512c2 0x26e469582c108fe)) (q (w 0x60c2e647a38072 0xef20c1c039075e 0x19ec7a486dd08de 0x8dc1e4818314fe) (w 0x1f45c282fb1516 0x122416087a300be 0x2c4c4c189b91a56 0x73c0c941838072))))) (q (q (q (q (w 0x12445458ad512c2 0x2a2a0c9c1f71306 0x20dc1e48491970a 0xcfc08a8a7f0326) (w 0x260c4dc8d2b0012 0x240c180391542 0x8cc5548b13154e 0x24ec0b4803914e2)) (q (w 0xdec60d41158072 0x2408a89b28307 0x52c3ca41158072 0x29fa0c9c2251552) (w 0x26cc01c8ae902de 0x5be004833f0072 0x46c1d8878706c1 0x28bc7478b21022e))) (q (q (w 0x16cc4c188730aca 0x95c0df82b51626 0x28d423f8d2b02f6 0x168c279851f1372) (w 0x2a842308489093e 0x2a842308bc91366 0x2419f819302de 0x2b7c42e416f8072)) (q (w 0x2c4c4d9417b845a 0x2a9c0b781148327 0x456004830f0072 0x4520b7c46f0bb1) (w 0x269c0934115897a 0x1cac3e585290a2e 0x24c449f833f0e2a 0x2a5c004847f0006)))) (q (q (q (w 0x193437b8ea509e2 0x262c55d4233822a 0xfda119c233022a 0x145c65189a7158a) (w 0x1c644c985db0a52 0x34e44988933075e 0x19340b4847f0dee 0x8cc00181151316)) (q (w 0x244c58a3d152e 0x27cc49c4233822a 0x18e451147a38fd6 0xcfc3d189311506) (w 0x191439447a38012 0x1c6449f8a8f09e2 0x1bdc11987a30e2a 0x32ba3d1c169022a))) (q (q (w 0x9f409348378702 0x11fc49c891b0f1a 0x1e32093c0090006 0x256413ec47f04fa) (w 0x4e40e78ed112be 0x2407480d30b46 0x49c27887290c8a 0x20dc37b80030c72)) (q (w 0x49e0b481150012 0x382454485db1945 0x2c545b8888b11ca 0x11fc1d78497109e) (w 0x73c525813c934f 0x25e47738ad512ae 0x1ca432286f7134e 0x23942be49e589e2)))))) (q (q (q (q (q (w 0x213c5b886ef1116 0x125c1278e311092 0x24c43c68663075e 0x11fc09389e51272) (w 0x2419f88370dee 0x2562093c169022a 0x13c439486450e8e 0x24e433189d6849f)) (q (w 0x34c0748639049e 0x1ad2127c33f0dee 0x3b9c544857d875e 0x15f449846398c8a) (w 0x18e439484f11272 0x1b7c3708719049e 0x1bdc004847f024e 0x8cc3d18169022a))) (q (q (w 0x192c3f58ab0824f 0x5a400484f10e52 0x93e0048bd5022a 0x4e402f88310a31) (w 0x13c41d787f50276 0x2455880e901a6 0x1c6438e8a088afb 0x15f44d38ab08c73)) (q (w 0x1bdc39486450c72 0x2408a816909e2 0x49c004824f17aa 0x249c55541278466) (w 0x212458a8b791946 0x2ad423f8405092e 0x2a342ed83c90e32 0x1ca43258a810c8a)))) (q (q (q (w 0x49c551893d09e2 0x8cc08a81690012 0x4a4684826a824f 0xc3c0934129842a) (w 0x191409441278012 0x1c5434588128253 0x4a637b81288467 0x1e543e58b2714d1)) (q (w 0xcfc001847f0e56 0x147c4c9424f8012 0x93e1278a75151e 0x9ae38a8719151d) (w 0x21cc3f2424f849e 0x29a44bd851f1d1e 0x2b141fb82d8880b 0x1c644c985db1946))) (q (q (w 0x4a41278b13080a 0xb4423f849f075e 0x1934004833f05d2 0x1e52127c11502d2) (w 0xf241d142d98e2a 0x2c4c53b8a3112f2 0x147c16c8a830252 0x11fc24f824f14ce)) (q (w 0x1bdc174800905a2 0xe34119424f822a 0xfde3ca8a6914de 0x29d455289b7151d) (w 0x1e32135c26b07ee 0xfde5348a890a3e 0x25dc331827d1c61 0x176c1d7847f14de))))) (q (q (q (q (w 0x2c3c2b2898084fb 0x2c4c13e851f136e 0x1c6400182e90012 0x2423f826b07ee) (w 0xb4424f812905d2 0x9ae12781150012 0x159413ecb1312f1 0x2a0c0948a771596)) (q (w 0x299c53e851f05b2 0x11fc24f824f04d6 0x1bdc174800905a2 0x93e54b8127022a) (w 0x283c504864d119d 0x1984417889305fe 0xebc3c6860b1d1e 0xcfc08a816908fe))) (q (q (w 0x243428f86390012 0xbfc69c8a0e84d7 0x2423f878d0f0a 0x9ac486851f0bbe) (w 0x1bdc503426b822a 0x2408a82ff05b3 0x93e127812704d6 0x1bdc0938af314e5)) (q (w 0xb4408a8129151a 0x9ae127849f0012 0x46c1b88f2b1089 0x261458a82050aca) (w 0xf8c5898ca305f6 0x49c539847f0c9a 0x176c38c8ab51472 0x241688129151a)))) (q (q (q (w 0x45437b8a81093e 0x93c1358aab02d2 0x5a44db8aa282d3 0x4a45408a8d0e32) (w 0xb4424f82e90dee 0x4540938a730012 0xc3c1278b2b049e 0x34e450a41158012)) (q (w 0x12f408a41279412 0x3a42e28960822b 0x2de4119849082d3 0x11fc0b484971092) (w 0xe45508aa9075e 0x8cc6388e3c82d3 0x260c2bb836f0922 0x1dc45548aa102d2))) (q (q (w 0x4540048a710eca 0x76412141698072 0x1c541d7847f165a 0x13cc01c84910ac6) (w 0x766244849f0b46 0xe428389b71515 0x2aa43b18aa1170a 0x24174816903b2)) (q (w 0x5a601c893b022a 0x28420ecc6e70e99 0xe40b482339636 0x8e01183f082d3) (w 0x454127c6fd14fd 0x141a0b4c03902d2 0xc3c0b4426b970a 0x216424841698012)))))))) (q (q (q (q (q (q (q (w 0xdc617f82df1422 0x2aa42bb86cf1305 0x15242ac89b902c2 0xdc40044161839e) (w 0x364424843718072 0xebc24b88491592 0xb8a1f1c03908fe 0xf8a1fbcb650dde)) (q (w 0xe400489b306e2 0x25840b089b286e3 0x58601c80d301d2 0x260c48a82bf1131) (w 0xa841cc81810366 0xcf41fb81e50472 0xd7c2ea854912c2 0xfc417a845300be))) (q (q (w 0x2de441985cd07da 0x212442788210f36 0x11fc1d7849710a6 0x12842ac80391372) (w 0x2d841fb418182c2 0x1e3c1db81ed092e 0x15d408d811707f2 0x260c19e852b0ade)) (q (w 0x74c0e58961122a 0x28d423f819f039e 0x60453843e38072 0xf8c4d980391276) (w 0x24538837102c2 0xe449d8169022a 0x2aa46a789b282c3 0x5a42b289830ac6)))) (q (q (q (w 0x58400480390ab2 0x6060bf80ca82c3 0x17c5c282431515 0xe423f81810487) (w 0x11fc0ec8e488303 0x2afc5f188f310ae 0x6044c1836f075e 0x2aa417f8a11075e)) (q (w 0x60601c8009044a 0x26cc0e789b904f5 0x34c07489610302 0x58449d81150012) (w 0x2afa0c0c03914e2 0x125c4248ac904d6 0x6040ecc47f075e 0xe400489b302c2))) (q (q (w 0x8cc12181348303 0x34c0b0847f044a 0xebc0748961039e 0xe4004893b14e2) (w 0x47413d8a108467 0x73c4dc822f1306 0x34c07489610466 0x29c449d81150012)) (q (w 0xbea0c0c1810072 0x125c4248b790b9a 0xe40c0847f075e 0x60601c80091366) (w 0x168c24f84891d75 0x3c4279876e845f 0x8be069822e8467 0x1d841fa804307d9))))) (q (q (q (q (w 0x11fc1d78c0908c6 0x215c42d8b151066 0x73448a8a35157e 0x240748961045e) (w 0x37ea121c26b0072 0x90c0ec426b856a 0x24ec00480391366 0x7660c081610072)) (q (w 0x70c4c182dd0089 0x3aec5548b0b12c2 0x168c24f848901a6 0x3aea121c0390012) (w 0x168c24f84890466 0x245548b0b12c2 0x32044a1427b8072 0xbec54582050bb6))) (q (q (w 0x284428e8a35170a 0x47419d833319e6 0x1b944c1804506de 0x90c13d819f0386) (w 0x11fc5548b0b12c2 0x113a121c0390012 0x9ee4dc8a9b0a22 0xad423382dd1641)) (q (w 0x3a44b0827b1542 0x1e1c695825706c2 0x260c08e811b1422 0x67c0e681c3122a) (w 0x3a40758961045e 0x454004847f01b6 0x90c01c89b9146a 0x24a45968a8a845f)))) (q (q (q (w 0x258213dc67f0582 0x2c4c4c18bf10466 0x127c2448a111d76 0x168c01c800908fe) (w 0x34aa119c2431636 0xe44dc8a1104f6 0x5a408a800905fe 0x2b6213dc22f0486)) (q (w 0x125436285110cc2 0x21cc43b8b15116e 0x245415a84670b62 0x260c5f88961039a) (w 0x67c55089b91626 0x8bc13d82331366 0x2401c847f0486 0x6040ec8169022a))) (q (q (w 0x93c01c893b02c2 0x38f20b0c1150072 0xad446e416986de 0x766198817c8303) (w 0x586004830f02c1 0x4560b086f50229 0x128a117c4f10bad 0x1a2c1e48bb5166e)) (q (w 0x2bec55742338e2a 0x9ee5b88be68487 0x344a1b0c84d0b51 0xe74217437188c6) (w 0xfde38c87ac87c7 0x2582051c0a304a9 0x1a4c5a644058a42 0x29fc3158aa0885f)))))) (q (q (q (q (q (w 0x119e3178930889f 0xd72250c8730b51 0x29fa295cb7915ba 0x7dc5c445498be6) (w 0x15d633f82548adf 0x3ab20acc1590a1d 0x15f65eb83570d4e 0x3d2a2e2c1af12a9)) (q (w 0xc344ed437b86f6 0x39622e6c6f513ee 0x73409e4639999a 0x1b3e38c88948d6b) (w 0x1d0a1acc32906b1 0x1a0e5eb82550d06 0x3cd2372c1b71291 0x2e1c62f47618d1a))) (q (q (w 0x3fc694476f8702 0x1e362c884b68f0b 0x28ea3cac4e51dc9 0xc6d143a18742) (w 0x1eb638c88128f47 0xe323f5c7131ac1 0x1c4c56d438d8c32 0x1f1626187c48feb)) (q (w 0x3c42409c0031039 0xd2c140481d8e26 0x20c638e8dfe8503 0x15f2281c4bd0a05) (w 0x6b44e6457d8ec6 0x13fe25d84fe906f 0x1aa052c0110149 0x92454d406b89aa)))) (q (q (q (w 0x211625d8b0e8493 0x25ba426c65512e1 0x1c4c29548598caa 0x1d8632b87608a57) (w 0xd7244ac0e919a5 0x188c781435d8e26 0x132e2658e0e9133 0x8ca467c4c31595)) (q (w 0x1c741a942338c46 0x69e26381a686a7 0x89a31cc6190c71 0x358c62c42278c3a) (w 0xe761ce845e91bb 0x12c222fc61d0f59 0xebc11a44b1838a 0x29620180a4846b))) (q (q (w 0x69a3d6c0f10f61 0x32ac1ce41a78222 0x1ec629085b2873b 0x17ca486c47f1b79) (w 0x187408a43bd877a 0x250e1828a049253 0xcba4b7c6f714cd 0x1874248432f8b06)) (q (w 0x2a542e68161049e 0x1bd44fb89b30dea 0x21b468c80cc82c3 0x5863808160819b) (w 0x2d320a9c1530331 0x12f40b044918e62 0x6dc0de891882c3 0x130425d892e8b07))))) (q (q (q (q (w 0x25c618280308b9b 0x79e31e86a903cd 0x160446f80191d3d 0xc1c50846a98b16) (w 0x119e233892091bf 0x582490c6371c8d 0x186c547497b88fa 0x186c4f749939506)) (q (w 0x26de18889a793da 0x23f24e6cb3314d1 0x26dc0b0897b170a 0x25ee37e81610072) (w 0x25ea2b7c56f1a55 0x186c499497b8e02 0x189453b49b79262 0x18844f749d78c5a))) (q (q (w 0x73c08549db93ea 0x270c31889ec93cb 0x35c3e3803093e7 0x288e1b688668f8f) (w 0x66a517c5b90c25 0x9dc1014a318142 0x952101c23b0f9e 0x25ec5a342938526)) (q (w 0x28ee1888b488f9f 0xfc251ec3a71639 0x18d4037440f881e 0x2a5e2be8b5e9497) (w 0x14ee29d854b1e85 0xc3bf87ab01dd 0x152e1888a7081df 0x10d254dc09d0175)))) (q (q (q (w 0x87c17a443580fa 0x19fc13686d89563 0x29c418c89ce8cff 0x2de467381909577) (w 0x2b56162823e9597 0x2b664ac81b11265 0x149622d85250b65 0x8ce44c86e90465)) (q (w 0x1a6a44cc0730269 0x1292146c749051a 0x1b3c1e486ed1e9e 0x2b0e56186ce95b7) (w 0x25021bac3750e9d 0x2b0a574c8f91cf6 0x16f2561cac915ba 0x117c54245bd8232))) (q (q (w 0x195c4344af38cae 0xa2c6ed48698caa 0x2bcc22f81910ff6 0xfb401283b895e7) (w 0xc2450343b987e6 0x2c2e31289ee95f7 0x34742bb86e90d9d 0x3d3a587cadd1592)) (q (w 0x20ec1fb4b1b96fa 0x20ee3458b7915ba 0x1834307805b07b9 0x86e10d82f48c1f) (w 0x8ca58ec4c314e1 0x6fc47c4b278ac6 0xebc6da4b2b836e 0x2e1423e4b2d8c56))))))) (q (q (q (q (q (q (w 0x2a4423088689663 0x275618689d490d3 0x2752599c4eb0969 0x27c24eaca0b170a) (w 0x27564ea8b378df6 0x282c4ea8b311529 0x1be452449d5950a 0x2a525a8c4cd1687)) (q (w 0x27c25a8cb5109b2 0x12e44664b618622 0x2a7452d8b5114d6 0x2d9627388cc96a3) (w 0xc6c54a830f166d 0x2d9e62e89f0966f 0x24d2270c4e1095d 0x1c045b04b37966e))) (q (q (w 0x23325b4c6f5152a 0x1c1c5b04b6b89d2 0x6b4569851f1492 0x166c4be865b0caa) (w 0x29ac54c84b30ab2 0x147c5a14b6196d6 0x25f40d68ad29687 0x196c32a85590b36)) (q (w 0x2d8454a84b31686 0x2b4e5b58a6b1532 0x1c343908b8b0fd1 0x292454a86250a3e) (w 0x29ac56984e509d6 0x2cdc5b48a9916d6 0x296c54e89d516a2 0x27565c28ee08fd3)))) (q (q (q (w 0x196432b86250bfd 0x2cc4542465999ce 0x1d2c477835b0cb2 0x195c32d82f906be) (w 0x1d3a32cca0b0e16 0xbd4259835f0ab2 0x2b3437d8b669493 0x196c32a874f11da)) (q (w 0x2a6417c835f0cae 0x2a162758c610dea 0x282c54286591529 0x2a161d78d7c8cb3) (w 0x296c3f48659166d 0x1fa61d788948cb3 0x2a8a44ac3471789 0x21a569ca730ee6))) (q (q (w 0x2b0c5a54b37883a 0x2e345284ac3837e 0x29344c586f51486 0x205c46d8399056a) (w 0x16ca5a1c33d0366 0x239458f8463029a 0x1bd45288b8d0a4e 0x2d4652181b71486)) (q (w 0x17744f38e291a4d 0x4ec0e18b4f12a2 0x2e145238713027a 0x118c5614b618ac6) (w 0x158c5b0807f120e 0x21ba561cb85148e 0x2d8603e80771322 0x12cc25a859907bd))))) (q (q (q (q (w 0x25445a889e696cf 0x70c5a785dd120e 0x2d8409e813b0392 0x2e145218ac31482) (w 0x241c5768b509587 0x17744f389510392 0x4f40e1813b169e 0x2d465898a5295db)) (q (w 0x16945614aed95da 0x262c39e8df51486 0x225c5268acd11e2 0x1cac19f87bd1126) (w 0x1bd45228a510322 0x81437d86f713ce 0xbe417d8a5306be 0x2bb45b08a411626))) (q (q (w 0x29322d2cb85148e 0x2bd4529876711d6 0x2de444b88b111e2 0x1bd45228a510322) (w 0x8dc1af87290dee 0xbec17c8a41040a 0x241c5c28991148e 0x1f403f807710de)) (q (w 0x38da3dec5a512e6 0x149c2144ac38c9a 0x23aa0a6c14d0853 0x29044838191167e) (w 0x5345218b6503a6 0x67c52386f7148a 0x1e142ee895113fe 0x4f417d82050426)))) (q (q (q (w 0x1bd452887bd0276 0x5365c28ac3149a 0x11fc4c1811d1765 0x5845538a11097a) (w 0x1d963b28dbe82c3 0x25ec380831113d1 0x1bd453047858966 0x1e144bd84b315db)) (q (w 0x2bd64c58ee08f0b 0x1e163c28a3b168d 0x27b251dc0a90171 0x27a259fcc1d17be) (w 0x29825b0c9e712f6 0x2b146ae4b698f9e 0x2df61d78d5c96e7 0xf7a5c3c44b0db1))) (q (q (w 0x39c25c4c441002a 0x15fc3c24b8b8b0a 0x111436584769733 0x31225d3c75f0eb6) (w 0x188c6f04bb38a7a 0x2f5638289d6979f 0x2f861a083351d5d 0x2dba5f1c70d1375)) (q (w 0x18f43064bef899a 0x2df442a86ce8c7b 0x313a42ac47f097a 0x12ba5f8c63b00b6) (w 0x25ec5004bf7874e 0xc344f34c159406 0x1bec5d489e69837 0x306a60fcb851753)))))) (q (q (q (q (q (w 0x1bec0944c1b8df6 0x308e2788ce88253 0x25cc615c33f0089 0x2d462b18b509863) (w 0x291c5de861d0f3d 0x2d444b9479f983e 0x72469b4b518aca 0x11c13a80c3017a)) (q (w 0x118c483807f0482 0x7dc522404788a6 0x21c402f8acb0482 0x291c1e485b10f3e) (w 0x11c5a884c3183e 0x193417d8213041e 0x241a023cc1b1396 0x6fc4a889731e3a))) (q (q (w 0x25ca13ac1b7035a 0x34ac3098a53008a 0x1e7e37d89e71336 0x9d44a8840910dd) (w 0x11a13ac19f036e 0xcfc3cf82750582 0x84c69386fb13ce 0x11e60d89cb05f6)) (q (w 0x87c70d89e51989 0x262c17c82fb052a 0x11c521427589e2 0x11e37d8c1f04ea) (w 0x2b0c2d28c3114a5 0x290c02381231752 0x279c0928d2704ea 0x294a023cc1f0df6)))) (q (q (q (w 0xcfc022814d829a 0x9d669386fb13ce 0xdbc3a58add1685 0x279c389872b1a06) (w 0x11c60f8a470df6 0x29444a88907029a 0x290c37a81cf03a6 0x5363de813d04ea)) (q (w 0x9d6397872d1099 0x2ea20a6c14d1751 0x5360a689730b4a 0xa5672685650d5d) (w 0x81414a8b1312e5 0x2c9c52984610c46 0x12e460f8a470246 0x290c0238a4d024a))) (q (q (w 0x2b6a2d2c14d09e2 0x1e3c3ef839d0562 0x12140128e3b0f06 0x45c3678bcf0dda) (w 0x2de45db88b70082 0x21dc5de8c671592 0x6b414a887110ea 0x2c344b98e4d0aca)) (q (w 0x188c1748a170b4a 0x294c23083c90e32 0x307c5238123164e 0x49425c8047149a) (w 0x1060a684f11486 0x24aa023c4c3164d 0xe76020814d861e 0xe761ce86fb13cd))))) (q (q (q (q (w 0x1b3a2d2cdd11699 0x3a92357c4850ada 0x108435d478f89ce 0x27cc03746bb87f6) (w 0x1be4f38c1d1386 0x1e7e2cb85911e85 0x226a3dec6ff16c1 0x3400b85b905fe)) (q (w 0x26e437d88b90026 0x272e00b800d0026 0xf2423084c318cd 0x16e4184889a942f) (w 0x36009800d002e 0x15ea009c41705c9 0x161c16b401795ee 0x1274288874085af))) (q (q (w 0x3600689ca85cb 0x13941268c3b0969 0xea42f382e4882f 0x15ee1e383ec85cb) (w 0x36c16445e79bb2 0x3ac1e687868593 0xf7c25b49cb81b6 0x2bde22083de95b7)) (q (w 0x2c9e56e8d310fe9 0x218a5a1ccf10929 0xc1c44d4b51862e 0x307e37c886e9753) (w 0x118428f8b2d0941 0x30c66dc85a88943 0x2b061d586691581 0x1b0261dc5430939)))) (q (q (q (w 0x1864345872b025e 0xc6c5ad412f8cc6 0x312627384ae987f 0x313e5ad84e90431) (w 0x12bc00683a71892 0x12d262cc00d074e 0x259c0d28e9109d2 0xe9c2038c590b12)) (q (w 0x316600683fd0802 0x21ec38083111171 0x21fc5ad863319f2 0x15642cd84b909d6) (w 0x341d384b7096a 0x6f40d68e9112ce 0x10042038c590f7e 0x1cf262cc00d07fa))) (q (q (w 0xe4c62c4c5b8a2e 0x31246278bf68727 0x313e00683a70b0e 0x2f8a62cc6fb1171) (w 0x2e1425b889f0ab2 0xe9c23e83091136 0x100462787bf0726 0x226e006840707fa)) (q (w 0x13ac5f1c30f1151 0x13342504c4f896a 0x235c6278c588943 0xff420083a71136) (w 0x2d6a44dc00d080e 0x26944314c4f8622 0x392c31e864510ca 0x5a43a7889f0d12))))))))) (q (q (q (q (q (q (q (q (w 0x21c443a8add176e 0x138c43784610b62 0x15ac2d08bf70972 0x10041d384070b46) (w 0x259c1b78393001a 0x28f231ec89b10fe 0xf842f449a58c8a 0x219474588b8947b)) (q (w 0x23b456686f70df6 0x218c4d2889f02d2 0x1bd443d872b0102 0x18f43df8c490ab2) (w 0x10041d3840712ce 0x226c43f800d07fa 0x188c699852a8c7b 0x344d2889f1c7a))) (q (q (w 0x16c44388b5115ba 0x156425c87bf08c2 0x18f425b84b51cee 0xff420083a7080e) (w 0x226c43f8393001a 0x14a4560452b9752 0x14ae2958c3e8c7b 0x1efc5ad870b1375)) (q (w 0x21fc1c984e909d6 0xff42958e911136 0xe4e00684070802 0x34295c3a70969) (w 0xe4e2ac83930f7f 0xe4c44dc3a7096d 0x38ec5a64393801a 0x4b626d812c934b)))) (q (q (q (w 0x218a5a8c5871891 0x2cb41794863822a 0xc3443142f388c2 0xe4c6c384bd10c2) (w 0x3420383fd0802 0x22e437b88650c56 0x313c430cc1f0df6 0x2ea62768c3a90c7)) (q (w 0x21bc43187071171 0x21845ad86330072 0xff420083931b0e 0x2921c9c00d080e) (w 0x12ca052c58d0396 0x1dac6cc458d8afe 0x1b7c37484a890c3 0x124c5e88bce90c7))) (q (q (w 0x8e25e8c47f097a 0x1b9c30a4bf78426 0x307e39c86158dd2 0x30ee3868b8514b1) (w 0x295c3808f0d14c5 0x290452a8c3b0e0a 0x3cc0808882987f 0x280c61f847c9893)) (q (w 0x1c1c18889e90612 0x243a61fc31113d2 0x313e18889e90e0e 0x31661738b4f1891) (w 0x254a3d7c0fd0f5d 0x298c3c9834b0a5a 0x295c38083af0fce 0x189439088cb0e0a))))) (q (q (q (q (w 0x29041988b8514b2 0x30ec4cf870718b2 0x31ae11882fa98b3 0x31fe27683af1481) (w 0x4ec0828ed91481 0x2b142f68c6b18fe 0x186c2ed87211196 0x7ec52b8b8514b2)) (q (w 0x30ec6278c5903ca 0xc24501831113d2 0x30fc23e831b125a 0x30fe2968bd89877) (w 0x313e03b807d1105 0x2cd262cc3cd0741 0x201417186eb0de2 0x201625d87e48dd7))) (q (q (w 0x124a635c6e70e79 0x2a7e58a8ac5153e 0x111e06184470171 0x285a63fc5930965) (w 0x14f40074a178aca 0xf5464f4c898a9a 0x32760db8d6c9937 0x1d020b7c54102dd)) (q (w 0x1eb21a4c3490cd6 0x1dcc2e747ad8386 0x3fc5d44c9f88d2 0x328e27781389753) (w 0x3672127c6f5049d 0x134469e4cab8ac6 0x110c2118f42995f 0x314c4f044438a12)))) (q (q (q (w 0x1c543958b2f0e9a 0x32de56f87f49963 0x33064ff8e271d0d 0x27b411ac23513dd) (w 0x33360048ee09997 0x3d0a159cce30565 0x3022238c47108d6 0xec74c4cd1897a)) (q (w 0xa8415a82411202 0x2c144fd4cd380fa 0x27a415a829899af 0x12cc480896b13fe) (w 0x17040e981cb039e 0x13c439488e9033e 0x335c61189f51682 0x13c458245c189e2))) (q (q (w 0x27846988b80960b 0x344410282070562 0x1dcc4fa8619071a 0x1bdc4f684f10e52) (w 0x79431c42078e26 0x270c03e8cd3047a 0xe346888205040e 0x27d44ca86630c32)) (q (w 0x27ec38987290ee6 0x1bdc4f684f1160a 0x81e5a085c113de 0xde09f80370185) (w 0x27d22e0c4af13d1 0x2b7c6504cd395ea 0x37a45a84cd786e6 0x279c00489e90b0e)))))) (q (q (q (q (q (w 0x2c4f887690df2 0x27a25a8c2070c2e 0x249c4ef83c31d7a 0x2d0437b89ed071a) (w 0x27ec103864513de 0x277e04089c316a2 0xa8448081d3006d 0x37141c3845308ca)) (q (w 0x27ec39589df0ab2 0x191403e89ef16a2 0x13c433180811386 0x81c30b86f713da) (w 0x279a01bccd31682 0x3b844f886f90012 0x27a44fd8b050c2e 0x8d63208234840f))) (q (q (w 0x12f44efc6151de5 0x81a582c66308fe 0x3342103c9fb0b0e 0x27d465088e1164a) (w 0x27e44e1872b046a 0x279c5b0847f0012 0x1be430b849f13e2 0x144410386f713da)) (q (w 0x8d627885b50e52 0x19045a8ce110279 0x335c4fa4b6189e2 0x16244b585b716c2) (w 0x1bdc4f687290e56 0x27e42888559040e 0x13c42da85850a6e 0x2d425b0c23513d2)))) (q (q (q (w 0x1ca45b089e10c12 0x16d42db823513d2 0x18241ef423589e2 0x12d22dac007096a) (w 0x4ec37c810b1c06 0x16d62c284f10b6a 0x3247708b8513dd 0x322c1b789f5040a)) (q (w 0x25ac2da87290ee6 0x156410384f10b12 0x16d64f086f713da 0x81c4ff8e271961) (w 0x33042da89e90ab2 0x279a2dac2070ab2 0x2ea403689e9059a 0x3d0c1df89010afe))) (q (q (w 0x114c237847513e6 0x1dcc4e185d91342 0x1bdc4f684f11316 0x8d60e78235006e) (w 0x22e4003815d13d1 0x4f406980f11672 0x32844708b250e8e 0x5940e7823513ea)) (q (w 0x27b401b84f10b6a 0x81e103872b0dee 0x240460e82b31385 0x22e40398077000e) (w 0x1d1c09e80f11672 0x1bdc2788165039e 0x14b45c74037806e 0x198c10380371292))))) (q (q (q (q (w 0x2d0466986f713da 0x1ca430b86c4806f 0x14b43a088e3116e 0x1bd44fc866313fe) (w 0x114c4808949056a 0x174c2e781d3039e 0xdc37b89ed09e2 0x23aa103c9e713ea)) (q (w 0x27fc3a088e3116e 0x198c0e981cf1202 0x17a211ac6f713da 0x22cc3738ac5183a) (w 0x198c15a86c51a16 0x114c30b89f513da 0x1ca437b89e71202 0x144411a822f09e2))) (q (q (w 0xace103803713ea 0x1d5c58286050b81 0x279c37b89ed1b7e 0x11ac27887290c2e) (w 0x144411a822f0566 0xace01b89f5040e 0x27bc32282b11385 0xacc4fd8d0f1be2)) (q (w 0x185c11a822f08a6 0x144401b84f10e52 0x27b44fc8663040e 0x1be437a89f50dee) (w 0xe34493420795ea 0x18ac6668b8e845f 0x27d425989e913e2 0x27b401b82070ee6)))) (q (q (q (w 0x36da01bc4f10dee 0x1afc57288b30dce 0x1bdc4f642078cc6 0x279c37f89f8846b) (w 0xb3618289c28567 0x3d0a2dac46d1e85 0x132a234c46908de 0x11c2265c901056a)) (q (w 0x16de2e985d90afe 0x14e45c585471e85 0x2bba2a3c1d10b6e 0x23845bc8889147a) (w 0x8d22dbc5db11b6 0x128411a45c18c56 0x1b8c60445d995ce 0x22344498b710bfe))) (q (q (w 0x80c5be8887040a 0x1b6c36e86890cc2 0x342a101c5db0c3a 0x147c3cb86150452) (w 0x181633184610c6a 0x182633186191ab9 0x197a36dc51f1219 0x244f685c10c3a)) (q (w 0x332a32fc9f10dee 0x279a3b9c6f71a72 0x1bb46c945d98bb2 0x18ac6048ca10f2f) (w 0x24364f68c1d0cc6 0x28724d0c15102e5 0x13947b04a3d8e06 0x1a4031878695cb))))))) (q (q (q (q (q (q (w 0x27a401c89e680d3 0xefa577c4e909da 0x127421083bf8e06 0x56c0a7855495eb) (w 0x79c06f415b832e 0x366c4fa84771e46 0x2b7445b87d113f6 0x2eec4388877120a)) (q (w 0x144422981ad0fca 0x27dc57384230886 0x22e206fc9eb0986 0x1e405b807302b6) (w 0x2de21184430162 0x2eec48286411c95 0x6fc4f584c313ee 0x240423d8479088a))) (q (q (w 0x27ac211851108a6 0x270c06f896a82b7 0x17c0ad807f016e 0x37e4fb8ae70e6a) (w 0x2b7434f87d113f5 0x21c44f78c1713ea 0x1f9431389f30c6a 0x30444f484c301be)) (q (w 0x27ac221851113ee 0x154206fc07f1386 0x4c4272855302ae 0x18dc72189e90966) (w 0x22e44b580df09b2 0x1e403980b71386 0x110c288845300fe 0x2de4fc89eb0846)))) (q (q (q (w 0x12da06fc46d0419 0x12ba0adc4410886 0x56c3de41e789ca 0x2c546048a7a82b7) (w 0x16cc6b688730dc6 0x25242888453036e 0x133c2118f430a7e 0x14dc4f5853b13ce)) (q (w 0x1bf450e415b82b6 0x12c409415b82b6 0x128c55f802b0097 0x2c5456484950926) (w 0x158c2d4887310e2 0x2e144e1420d88fe 0x23f4585863708f7 0x18ec5f883dc8a6f))) (q (q (w 0x27821eecb0b143a 0x1c0c4d345558612 0x18de25989e88c4f 0x3d0c29a89e70072) (w 0x170c29b84230886 0xa9c15685a48c77 0x1b14373872d0e5e 0x2b3456286631942)) (q (w 0xab646888b71196 0x278c15689d913d9 0x1114216845313e2 0xab623589010882) (w 0x1c3c4fd8ed713d1 0x3b8415687210e16 0x14dc288863b0882 0x3d840ad89f913ea))))) (q (q (q (q (w 0x11ae0f389e8855b 0x1df43ab45a58e1e 0x1c7c2888eeb13f6 0x234c58f844513d6) (w 0x100c2a885a50e42 0x108c1568da708ee 0x27d429b84431ec2 0x100c2a8846b02b6)) (q (w 0x110c15684771b4e 0xab67b0815b0846 0x279c29a8c9b1e85 0x136426989e913d6) (w 0x108c15684b90992 0x27ec4ff8ba0855b 0x279c6cc84d30b4b 0x171c23485350a72))) (q (q (w 0x56c4fc84430a22 0x101a31dc2ad0a6e 0x2bc0b980f101f6 0x25ac25b819707b2) (w 0x234c58f85a90ad6 0x1c2c5d087210662 0x13e40e6850b131e 0x27e429b89eb0966)) (q (w 0x1c7c22985110886 0x108c2a8840308f2 0x190631d815b0aa6 0x307476f8f490439) (w 0x2bc1f683a9075e 0x65c12a83c307b2 0x31bc62f83830f1a 0x234c0d68c0312d6)))) (q (q (q (w 0x17d44c787211ada 0x73405b850b0d66 0x27ac4f384b309f2 0x1c7c22985110a6e) (w 0x1a7c2a9840308f2 0x18ec2a8864113f6 0x110c156815b0846 0x22c1ec8a3a815f)) (q (w 0x317c5b6837f0f1a 0x1b44057871113c2 0x27ec6cc869f174e 0x13e405b81cd0c82) (w 0x110c4c784790966 0x100c2a982ad0e3e 0x56c211863b0aa2 0x6c41268922815f))) (q (q (w 0x248a05bc53d1292 0x11440f389010376 0x25ac05b8f430882 0x234c58f85a90ad6) (w 0x114c38587211ada 0x14dc21184430a22 0x2bc31d89eb055a 0x11040f38f60816f)) (q (w 0x2892057c0af0886 0x11f47ad88fd00fe 0x2dc4fd80af08f2 0x2be31d82ad0846) (w 0x3d0a05bc53d0dc9 0x279c6b680b701be 0x2bc4f480390e1e 0x14dc211851108a6)))))) (q (q (q (q (q (w 0x136431d89eb055a 0x932057c63b13d6 0x248c4f489e70886 0x2de26e84c5099e) (w 0x137c264846b1245 0x110c29a8f430882 0x2de05b89eb0846 0x2de05b84d313cd)) (q (w 0x37e57b809d032d 0x142c0d6896b096e 0x108c221846d1e86 0x27bc3868d6d033e) (w 0x14442298537015e 0x79c2a841bb816e 0x6ec23c84030882 0x110c2d1831b1246))) (q (q (w 0x9e20ddc15b0846 0x170c25941e78216 0x6ee0dd89eb0886 0x17f40f38c0b1071) (w 0x79e38683c315ee 0x1d840f38de30b49 0x252456083390692 0x13ec29a853913ce)) (q (w 0x14dc221851113c6 0x2de44658acd162a 0x6ec4fa8e2d1192 0x2bc4f7870d016e) (w 0x79e2e4815b13f2 0x12ac4fd89951d41 0x3d0c2388b891202 0x22dc29b842303ce)))) (q (q (q (w 0x6ec4fa8e2d11a2 0x2bc4f7870d016e 0x79c6d384ae83cf 0x79e0dd84230886) (w 0x11dc2018ae50aa1 0x108c0dd81e70b86 0x1dbc4b541bb82b6 0x14446b68e43033e)) (q (w 0x79e35989ef0e1a 0x8767a184450ead 0x108c22185c70a6a 0x6ec4f4803913ce) (w 0x79c4f542798a6e 0x110c22988fd04f2 0x6ec4f480b7015e 0x2ecc2da41e78a6e))) (q (q (w 0x6dc4b589011292 0x114c6b68e43037e 0x27bc38684230a22 0xe44f380b7015e) (w 0x27d429b81bb13d2 0x14d4234427983ce 0xab413c89ea855b 0xe44f381e713ea)) (q (w 0x79e29b81bb13d2 0x19a436182a71d5d 0x265419c89011832 0xab44a4847113ea) (w 0x372c4f585430a6a 0x2c7c45b8be504ce 0x234c4688acd15ba 0x2e8439088cb1192))))) (q (q (q (q (w 0x279c0f389fb0e56 0x2dc0dd89e90072 0x14dc05789ef0e1a 0x27c44f1815b13f2) (w 0x342a057c51108a6 0x1bdc4f6862b0cc6 0x11c44fa8901056a 0x1cac288845308d2)) (q (w 0x2de05789f715ce 0x27fc605847f1669 0x2dc29a853913ce 0x2b9c39580370a22) (w 0x110c31b80af13ee 0x13544f3415b8b86 0x79e22084e10377 0x79c7a185350375))) (q (q (w 0xdc49184230886 0x6ee0ad80af13ee 0x6ec2568535016d 0x2bc4fb803702b6) (w 0x444431873c816f 0x26644f0838112d6 0x2b244f580371246 0x12545b888e51092)) (q (w 0x1cfa0adcae708fe 0x30744fa862b0cc6 0x241437b8d3913da 0x12545b888e502b6) (w 0x12b44ff8c0b08fe 0x14d429c875b13ce 0xdc57384430a22 0x27ac05b89fb0b8e)))) (q (q (q (w 0x87424f80af13ee 0x27ec2e384230886 0x12aa05bc9eb016e 0x2dc31b415b8882) (w 0x2de22189eb0b86 0x1ca43ab86c908ed 0x27dc05b85a30806 0x6ee2218423015e)) (q (w 0x1dcc0f3c65f1385 0x1444275847713d2 0x168c05789f70846 0x1874096421d816e) (w 0x11dc60e8d9b13de 0x279c10e8923037a 0x6ec37b86f913da 0x108c221851108a6))) (q (q (w 0x2bc4fb80b70b46 0xda46d241bb8806 0xa745c280a6843b 0x1b54344821d13c2) (w 0x27ec395864d058a 0x1ce433087c715ce 0x21cc4388acd15ba 0x12e42d9847708f2)) (q (w 0x168c211851108a6 0x6ec4fd872b0806 0x2dc0de812515ce 0x3b12053c0af13ee) (w 0x1ce476787a1109a 0x1c4c21e828f1aa6 0x2b740c58abd0e9e 0x21cc4388799159a)))))))) (q (q (q (q (q (q (w 0x15ac1b785af10fa 0x29c259418b8e56 0x15c17a40a78886 0xd7c0cc819d0166) (w 0x27844b58add157a 0x16bc18388c310e2 0x27a438a8563098e 0x144422981bd014e)) (q (w 0x142c20180b70886 0x2b9c0dd89fb0e56 0x32c202bc0af13ee 0x21c456e8ae70ac6) (w 0x29c60889e8814f 0x16ba059c9230b66 0x12cc4f48563014e 0x18da053c0b30972))) (q (q (w 0x832059c4b90976 0x2cc60889e90e2a 0x6dc4a4853d13ce 0x27ec02b8923014e) (w 0x110c28884530376 0x15e05789f7016e 0x1542053c4e3095d 0x108c02b80b38df2)) (q (w 0x2b9c05b85a30e6a 0x257202bc0af13ee 0x1ce436f872b034e 0x4544f684930bca) (w 0x1be44f386f708fe 0x131c573851113e2 0x69e3318f22833b 0x4944f0819d0f8d)))) (q (q (q (w 0x16cc4398acd162a 0x6f42298511098e 0x67605789f7016e 0x168c059c4030165) (w 0x2b9c39a8423016e 0x11da0ddc0af13ee 0x99e05b85a30846 0x154c25d81650419)) (q (w 0x27ec37c871513ce 0x6740dd82670ece 0x168c39a851108a6 0x2bc4fb8ae7016e) (w 0x14f44a4419d80ae 0x16bc25d81b713ce 0x21744798b1f0b52 0x11da0ddc5110ac6))) (q (q (w 0x3d0c0dd89fb0ece 0x27dc2298ae7033a 0x168c2118057015e 0x168c21180b3016e) (w 0x27dc5738735016e 0x29c2a840b3815e 0x11dc6d38403014f 0x1104053419d8846)) (q (w 0x1ba053c4230806 0x2c460b802f047e 0x1b440e2819701be 0x154c43a8bb70d96) (w 0x248c25b850b08f2 0x2e542d984b309d6 0x15c0ce86cd0df2 0x29c7a184530a22))))) (q (q (q (q (w 0x2b9c39a80b70b46 0x2bc4fb84230886 0x33ca017c0b313d2 0x15ac0c5836f0256) (w 0x13ac491802f12d6 0x14444f889e30966 0x1be44f38b9509f6 0x15c0ce876713f6)) (q (w 0x27a421180a71e86 0x1cd422984430166 0x168c05789f715ce 0x3044491402f816e) (w 0x27a40178057837a 0x2bc4fb80b70166 0xc6c4fb402f8886 0x29e38189ec80df))) (q (q (w 0x105a057c6f913ed 0x23f47ad89e9169e 0x2c639084c91dc2 0xb41fc82ab1b99) (w 0x374471d81a70d8a 0x2de445b8e591aba 0x232c46488d1158a 0x27b405885db0cc6)) (q (w 0x13ec22989f113c6 0xb638686210bea 0x13b4059c1d30291 0xb205bcee11eb6) (w 0x279c37c89f70e06 0x1acc1ff840308ee 0x2de456e8cce805b 0xb415940df8d16)))) (q (q (q (w 0x4ae1268f5a805b 0x37a072c0e500e1 0x2e5c5a1418b98a6 0xc244ea89e0832f) (w 0x69e2308d6c833b 0x3d0a0ddc59312d5 0x17f2106c5930b32 0x99e37684af0786)) (q (w 0x23f213cc5870ec9 0x34c44f0429d85f2 0x1d0c0ac8574854f 0x2f5c5af8f430a7e) (w 0x30cc5c142ad931e 0xc4c46588ef158a 0x3532159c70b0e42 0x30ba189c6a50b2e))) (q (q (w 0x2b1476c8b7d0242 0xce61d58c508243 0x1d24399836d0fe5 0x228c1f684370e9e) (w 0x351c339856708aa 0x1c2c35989f113c6 0x1cd457389f709b2 0x16a44d683ec8707)) (q (w 0x9941c1851d19ba 0x2b143de8ed90bd2 0x2c7c60188c915ba 0x232c58a8cd511a6) (w 0x1364316870b0e42 0x99639a8ae713ee 0x169c146c28d0e99 0x3b400283d307da)))))) (q (q (q (q (w 0x1fec3d5882b114a 0xfb2002c7ef186a 0x159c22a8749086e 0x841e983f081db) (w 0x30d4002882b0002 0x3024785852101da 0x1b9c37685db0672 0x278c60e8cd504ca)) (q (w 0x1acc3de849f13e2 0x232456e88cb162a 0x1c2c39088d31806 0x27dc26c89ed0c5a) (w 0x2a6a000c73515ce 0x45a4400580e6 0x2e1479440ed824a 0x3b8447e82fb096a))) (q (q (w 0x18b407689eb15de 0x2b9c4fb87bd13da 0x161c3c240ed8e6a 0x2b9c4fb87bd15de) (w 0x28b44f742658e6a 0x2dd4700870d11fa 0x16c403688751386 0x114c23989011772)) (q (w 0x27dc37f89e709b2 0x3d021c1c73515ce 0x1ef425a847d169e 0x23f439a8ae713ee) (w 0xf4e39a8ae713ee 0x116c22a8d47110d 0x6dc3908d6d1196 0x143c742825504ae)))) (q (w 0x1acc31689e309f6 0x3534353898f09b2 0x1d8c6cc89ef0e1a 0x148439a8ae713ee) (w 0x86f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5132046385738221288462039044751384),(1,548888),(2,62870046294220767264604295),(3,118761685328007),(4,6235476935654773530676),(6,163),(7,119860593524869),(9,12101532537847909294150),(10,119860593524871),(11,2150173131189928875084353894891550),(12,119860593524883),(13,702641815212294172),(15,2576175540341064600133235500367910),(17,99135754527522178591924229),(22,66196400173633820154298420),(23,121510062096436),(24,1376296),(26,8117540287059636330629),(27,1121520014354227252),(28,66527433515093),(32,1121512867729973332),(34,572010483016966175),(35,572019281996030039),(37,21460351885657318893985796),(39,128450951049373550557331463),(43,75263823593752275607519265),(46,7305734904839054360711),(52,1787965337627672585),(53,4612194980716322430993),(55,136351521865753),(64,1843241),(65,1153058409375604889),(74,1085469776657326242),(79,53199193144132843315757192),(81,6862963503626974257287),(82,8301967165713808564359),(83,117110068772916),(87,117110068936756),(88,7626755531401035831343372726763572),(89,1013428674756812945),(90,11806425148020893155345),(91,1013427026227503225),(100,38387564200851427920691238),(101,46246430547039911959314453),(102,549700692145365843807275557009),(103,837758051981418645),(107,1376309),(110,954848886466486293),(111,1022576860198437436877838008382),(114,163420175329391131706479656964),(118,626470506071677338607841959988),(119,25388475337673277540712452),(124,117108659953811),(133,954862087519248519),(134,71282427402458385694621018403612336149),(137,314474553264177512983009214495),(138,6235476935654840655957),(144,38091769221602748638182229391201695356692877393986),(145,1121515609998917656),(147,9187564016281567674422),(148,1121523315171057833),(149,999917329071898745),(150,257520848017068511452417228825),(151,38388006967746293205008432),(155,69521204589668200392892564),(164,972870438983245969),(165,4686035998007800537143),(166,116558433779765),(169,8191340761509778415773),(171,120407060545683),(172,999920078253678749),(173,1148536666665394383),(174,1531274456680013844),(176,74960116142588407275249749),(179,257519336712220041676589662216),(180,14093884491596093440031),(183,77380144799408472895103136),(186,170158797658472577358491870530887147896836),(189,38388006895682650913603639),(192,314470925933343354736590716945),(193,9408839379524223492253),(194,8296347353719751609328286917107718),(195,117657945423925),(197,1022593785491975957959062380614),(200,1612345298226176038),(201,1148554255092613173),(203,309521583664725558138837106708),(206,1040455221061296180),(211,299617156988173246438335774752),(218,711654512695975969),(221,8228234263402434166814),(235,15089819494550180372486),(236,8117288054694178029629),(237,9445872508950931800237),(238,13245334269153927553118),(239,139098422280216),(240,105015844151461),(243,77078208289677084631400488),(247,10773132750418941878276),(248,10773348923201055662084),(255,2109625644956490476513404419096584),(256,34156139369260889183813649),(257,191583959063845219131762161635848095226575914676166724),(259,309519166034501308107826266180),(261,262460819745340580137078677510),(262,8228216242956611608628),(268,684627416702812281),(269,127006345191559),(270,1720444884832075831),(271,1035923583082487942),(272,1035927981531652230),(274,139654620700759),(275,7261914757906635714977640892145701),(278,1711437685778513980),(279,4686036006804967432262),(281,4685981958111276761175),(282,136901278072884),(289,13023865240133185495122),(290,3791270978429380427069598030200042401133142022),(292,77078356138422375678320797),(294,122060220833945),(295,16979525732),(296,32154452287398636290799854303080767508897197293600),(297,123709958054041),(298,102266259734690),(301,14020088501504192159789),(302,136901412487222),(304,13134550210374361653293),(306,77078356066342789394006068),(307,7261652348774667611242077862289491),(309,13577312604388730871825),(311,72845455238512379174199438),(313,6383316631413488566420),(314,37783470270965980770877486),(316,77078356133924276428005582),(317,129660873218382780596396061),(318,1148543261586784286),(320,77075699505508196780597405),(322,14093884496544902029359),(324,108203214755541699262930991),(326,7748786679091591310113873104453710),(328,1035927981732978822),(329,860289795288826018),(330,257522661590278888781252968479),(331,38388006855147505152417817),(332,38388006850629059836379167),(333,138555176222820),(334,12752158841),(335,77077876473537963310186655),(339,810739196620095540),(342,5192923329040677944940221066092596),(343,1535796199658586172),(345,2576165633798103713145391122251838),(350,72845455265533977341075596),(355,1711437685778645052),(356,14647097636781151133702),(358,98967321239604),(359,428365641083155444199657586746),(363,1148557009174143191),(364,136901412290614),(370,7707850503865366739109016880250917),(375,1585320401323098129),(377,37783101282034714652876870),(382,12752183335),(384,4381527881580363904293359432728593),(385,108203399286036679835312166),(393,1148557009375387855),(398,11275280409),(401,13577312602189103489072),(402,262462330902642123870004674578),(403,126035017979635242799374362),(407,9150598493085333971064),(412,12544222867670566584397),(420,14020088508101261893661),(421,851279847053607069),(422,1139514621721690274),(425,29319845722928921511911455),(426,1139510222534189209),(428,860291444757594268),(429,3449191),(430,945894393560867997995703713830),(432,250093207855174735694440054864),(434,34155881083313711586361373),(437,596741507091464576815783280772),(440,99135754568064470842941457),(441,14093884498192558907423),(442,14093884489946221633567),(445,1148522919883980959),(449,2843689418615211344508404491459418906461372448),(450,9445881505702544326814),(451,314474553079800153585719427120),(454,13245334270803194994789),(455,4686035998007800537158),(457,80273342496881),(461,80273342496835),(462,136903426236500),(463,10883889788148015767558),(464,32039670540121858879045636),(465,292183169117072673797705351199),(466,125358554259588),(467,896305396087570564),(476,6653432566578965880630885573296198),(478,71335183677954199131553924),(479,117111680180356),(480,5192923328738667914020240177209492),(489,1139529466806435892),(493,126458200178887),(494,631422265712310025641423347764),(495,126457663250566),(497,32039855016569794759639046),(507,13208364209916567371863),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(514,9150287688079015387221),(515,986377388634980484),(516,761196308493181061),(517,100066161762334),(519,99135754527528226510127112),(523,1035946126090641542),(527,1071983720276615337),(532,309519165702428382434689286173),(535,21103786620225480697445307646606786604),(538,9150346253019401756792),(539,23295503717297971634038726429906504539545220317213),(540,309521886043736398337828888605),(543,124825649582289029129879566),(547,7637744768020833730696),(551,1117024664285020265),(559,1612349146651205719),(563,8412471985919958523928),(564,8892344073304956895284),(568,8302016732799110881332),(573,1040432131316547624),(574,1376377),(584,2576170584952838601561957374214188),(588,136899398893592),(592,4612194980717128302677),(594,12617996333166656798742),(600,6383334645262242160775),(607,8322482228),(613,445701940158224983724780847129),(634,1121519467081941144),(635,86869472083998),(639,4685909891720541347860),(640,12544213862120780636180),(641,3800484193329906098198),(643,136354877857879),(652,1013398437112283152),(658,12986944725439058542621),(661,7969961802832651796612),(664,1013428674085724308),(665,136905304703060),(669,9335047913926496256052),(675,633893310161429836368423559220),(676,74962108724252676436459620),(677,136354475016245),(682,100067638714420),(683,3088737),(695,631422266376496396738885861512),(701,99135754595086069412782148),(702,77078356138405333248000157),(705,85772108308513),(710,123709756735703),(719,106389051190801168849281056),(731,943345977305908543191161544785),(732,1499299),(734,14647106643980540108804),(736,1121495270845915188),(738,1008892084880678937),(741,38388006855146405640773652),(742,1008889885388103765),(748,75263454501207980819333172),(750,815235655193903188),(755,7261914762440218286556985621602372),(760,123153356161076),(764,7281642569768113944765577919234101),(770,37783101282034714652876841),(771,14093884498194169970750),(772,13134644792563942072388),(773,309517654545131346151762182204),(775,1071984270166900942),(777,100616857993375),(778,37178453918299661143834709),(787,8486461639591191191604),(796,34156213174254881670037540),(798,114860497212371975826743373),(803,13171430182774425428050),(809,1711436586065502237),(812,7181353014),(814,9150287705672744869909),(824,13429734148748914294828),(826,13429788191944442740780),(827,15975389308679251820561),(831,77380587593335930254500013),(833,633901772789696058665725083805),(834,1144045712428294318),(835,633901471333153050184327233708),(845,13503521126143398363182),(846,13503584177088541343790),(848,2271899778577775274351287710793772),(852,9408852910117267865652),(853,124825428261901888117202982),(854,6715425574331791884309),(855,12618144960200965816407),(856,12618144956902162473030),(858,972863841443651720),(859,136901412159542),(860,1134986279256858705),(861,5152328797761643523429053203087534),(867,66497598579374392717058196),(871,12618036868861905264722),(877,309514329740854973941332312084),(885,309512818362206001125912772628),(889,15790962431127678763058),(900,2535563671855448907461402672087084),(913,434217),(927,63140865368410444705342629295335899156),(931,1121520012810723476),(935,1720444884026638398),(936,1589840494832894014),(942,9445881505701805949087),(944,279808000370424893023302664236),(951,77077876473537962840424607),(953,5172631015915161951510392234999849),(959,1751936540138848260),(960,106389936675054051691593757),(961,1769950938648330244),(963,1787965337157812228),(964,124824173590529663033212935),(965,1823994134176776196),(966,140202431144134),(967,1121528813467656361),(968,9924825742699498405954),(969,126035128795223068785541180),(970,968391028141875336),(971,14056905430107817664580),(972,3547423),(973,3547445),(974,277331515939669825596911108140),(975,9408843898519966613556),(977,15717068780756244143063044),(980,3547409),(982,8191345248066774179987),(983,1013409432498020488),(984,106389051190801168848912413),(985,13245311748955760640050),(986,1085495069048692902),(987,9150598491985956544632),(988,139104864895060),(989,123155503644725),(990,139102583685172),(991,972895726811005060),(992,100067638968372),(993,9335047910074916995096),(994,12101532540046865457220),(995,12080971928),(996,3547421),(997,309521885785499997353873653820),(998,103367843595034403728408646),(999,16979525719),(1000,1720444885033213983),(1001,3350817),(1003,3219749),(1004,3252517),(1006,3350821),(1008,3252519),(1010,12986944727638820446239),(1011,1499311),(1012,309519165813126866774692110365),(1013,38388006967746293205024816),(1014,1783483730447679532),(1015,14352044320389790793794),(1016,1819524075560099884),(1017,1842030525603495980),(1018,14093884498193834369086),(1019,1121528813937500376),(1021,14499618272979467206722),(1022,14794766178158820032578),(1023,14942340130748496445506),(1024,7708197100478707265419444872773700),(1025,139103656788052),(1026,12986944727638753320991),(1027,13208413748962578186278),(1028,1044962121572753543),(1029,9297920205609078169724),(1030,6678505071188846551193),(1031,3252537),(1033,15717068780757343856017412),(1034,99135939067030406135652422),(1038,14093884496543895789647),(1039,1711436586065633325),(1040,3547457),(1041,119687567288493311217205314),(1043,3219781),(1044,11990861078954968186946),(1048,12617969311018801094663),(1049,3481929),(1050,4685981958110874042435),(1051,38386973837479377283309590),(1053,124826276857169123924959294),(1054,136904231534688),(1055,5050894465311373113922152805220505),(1056,15385134061506068627506),(1057,15938536383717355175986),(1058,31133566534280437654282325),(1059,13503521126143398363185),(1061,102763306749625409194074141),(1062,309519165997544756919495245870),(1064,1135007172124975158),(1066,32644834516288612569112661),(1068,279807395833728110513388732462),(1071,1855545176266440721),(1072,1148550411634614494),(1074,1026900988382969956),(1075,115457101795695841719599151),(1076,1657456611449176161),(1077,138548666662967),(1078,860288145685758111),(1079,954843394345042004),(1084,1135033560404377661),(1085,1134987379439861884),(1087,1143994578694602878),(1088,1080944183911415920),(1089,963850593599782998),(1091,1032474637598514425730978979908),(1092,3449189),(1093,3481957),(1095,1148544361098428446),(1096,139648178307125),(1098,2535603287145963963700644466130973),(1099,3481959),(1100,720660062952104071),(1101,8191322731717166416004),(1102,208915598770235),(1103,1035908187637710950),(1104,972864941223780488),(1108,684627416702812184),(1109,1008886589873487968),(1114,36574359983910065415782417),(1115,3481969),(1116,810728206269186100),(1119,15237560108916392214578),(1120,657604719426961424),(1122,544992186069606422),(1123,138548934582325),(1126,140202833805527),(1127,34155954870293305429254226),(1131,1117012568181407864),(1132,309516142871316449359024087069),(1134,7748194942241508022844499318915116),(1135,136351656640537),(1140,118757994471557),(1141,1657393389933207569),(1150,12215287929),(1151,2555846082366163931527589801771038),(1154,1035926876180766772),(1158,56496814655944754755382827487066759220),(1159,117661972242521),(1160,13577312604388730732561),(1166,15053034108739421585474),(1168,125355600846953),(1171,13208440776058035019846),(1172,51081027052388001918935125),(1179,37783101291044113199308853),(1185,123157516910633),(1186,100617059377311),(1187,1139509667476054068),(1191,122407650373614628820762655),(1203,711649014467035166),(1204,1612380482732597335),(1207,136904230862944),(1208,1376311),(1213,16979255381),(1215,208915598762037),(1219,13134550211474074664996),(1220,37480722203630075017445425),(1221,1121528813467279513),(1222,15385147562958430838861),(1224,126458334470291),(1225,9371981942711529709673),(1226,8855473082259450224692),(1227,1144039658134085701),(1230,77078319244940828349309135),(1232,56826413324834500674486412),(1234,3991994022591663856214842161575115810438234156),(1236,500916249433740747871160036878566971506754),(1237,136349643374645),(1238,14429184071),(1239,139650191056927),(1240,8855464076159304409142),(1241,136351656640565),(1242,1026907584580100126),(1243,8486529178192438960152),(1245,4464643552722658508832),(1247,38386973864499874327928857),(1248,1026920778719633462),(1251,1135024768069632089),(1252,1026937271394050132),(1253,119989688008876135176118293),(1254,8486529217774857560160),(1256,631407152995754114171500994708),(1257,131951596798005),(1258,15503990967),(1259,126459139006569),(1261,8855473082259047522356),(1263,309517654655852345189890433106),(1266,68009899583546597808709767),(1278,1491011),(1279,98966516506685),(1286,1148541062563495966),(1291,34155954870289453111566358),(1292,77380144799411771899838671),(1296,1135032458745421929),(1297,14093884496544902553647),(1300,1071984270166646953),(1301,17114259628),(1303,12282331295),(1304,8191286718314249969809),(1305,12987016787981905428505),(1307,9297978755151536250903),(1310,959365684797448244),(1311,12544240884268098887705),(1316,115460385735011465050447982),(1317,99136086568921002922024985),(1326,1008875592206434334),(1334,631425591512805177070152302751),(1346,1603340298196131925),(1347,12987016787982040137816),(1353,98964368818228),(1355,633902378470253114877692625053),(1357,62870046294216368882516103),(1359,1032473428561973812063675908132),(1366,9445818464103182475345),(1367,12618036870511575359570),(1368,8486358058452586397830),(1369,1008923978503233625),(1370,1135032458745126981),(1371,16644489257),(1372,99517413433477),(1373,136354475606112),(1374,14093884498194169839678),(1375,103367511432038939215175702),(1377,1148554810352140457),(1378,3416421),(1379,279807698323500494243930701892),(1380,3383639),(1381,1860087258330996823),(1382,3416445),(1383,3121505),(1384,4612235505416387600413),(1385,9482761497890326970464),(1386,8892375571561427640456),(1387,12618036868861905264662),(1388,8486204919017993150497),(1389,1035949974515990662),(1390,3383679),(1391,3137917),(1392,4686035995259021262879),(1393,3121521),(1395,136901278269492),(1396,51082871952001188873076752),(1397,12147720312),(1398,139102583193686),(1399,68010084050982934709862452),(1400,3137913),(1401,487322567291523635773375323645597236953154),(1402,8117540287063730061444),(1403,126457864577158),(1404,123157516910645),(1405,125356540371044),(1406,3137889),(1407,314470019017617729175188652064),(1408,12654862798066708676628),(1409,896316942033502340),(1411,1148536116774953113),(1412,7969804157050457325598),(1413,1035926878462746676),(1414,140200014823583),(1415,15237582618667520811039),(1416,1148549858656649246),(1417,17114259615),(1418,3416405),(1419,2892117),(1420,103668968123693699798007840),(1421,32702415020820246538978403044664498968936233091076),(1422,1117015860943986775),(1423,3514721),(1424,240188780625111996147993804832),(1425,14130642861308592652320),(1426,3449173),(1427,124828343131208805505704039),(1428,123709555400863),(1429,85771571437601),(1430,126035128889805808591372373),(1431,1720444884831944759),(1432,15503646841),(1433,136903627686041),(1435,9887945740058032709636),(1436,689132662241525788),(1437,8191070527389791625358),(1438,14130714927699797540944),(1439,59157542396249061473144762581500985364),(1440,16711122996),(1442,87421711753363),(1443,16979525716),(1444,16979230772),(1445,15200554017583478210592),(1446,262470492037476332793191841836),(1447,12282306695),(1449,15348127969073642995744),(1450,106390084249006641569767455),(1451,113260906135695),(1452,14093884496544566927422),(1453,1116972980930379896),(1454,9445872508950931939516),(1455,9445872508949925167261),(1457,2924885),(1458,140204444491991),(1459,1035946675980722310),(1460,139104865665144),(1461,140202833797273),(1462,1148522920622260386),(1463,240188176162224716727684694036),(1464,3514709),(1465,15385071003415039746116),(1466,3449209),(1467,10846928735012546469897),(1468,3383655),(1469,2941285),(1470,13134568226422474448981),(1471,77380587521269540660576461),(1472,2576175540341064627155385100779568),(1473,14093884496545103724606),(1474,15503646889),(1475,77380144848943670346965168),(1478,14020097521897922011165),(1479,136901277941812),(1480,125732897434903800833507376),(1481,1135023662652203097),(1482,954862083559333940),(1483,103065538353158300222816316),(1484,1139534415481471191),(1485,954863183070961718),(1486,954846690396545048),(1487,9445818464106941358256),(1488,38388007003775639376035900),(1489,118757524570133),(1490,116560447045685),(1493,38386973855493776128655380),(1494,86871619936289),(1495,2271904730338006202848682145497134),(1496,3449175),(1498,2576168111189302633407583976308806),(1499,3449161),(1500,257520848090868998546137546760),(1502,257520848090868998546271764488),(1503,15532626932808569896968),(1504,1878069772278267964),(1505,257520848017082022251299340296),(1506,309521885637935054162676383776),(1507,309521885637926044763861516320),(1508,3579060210201847570461),(1509,7708197100478707265419444872511524),(1510,309521885785468468857410125844),(1511,99136086636479396654481476),(1512,34155954847771458531885124),(1513,1139531116677685405),(1514,126455984889961),(1515,1139514621251829917),(1516,54708505568580830419976277),(1517,2576168112700238546999185020272672),(1518,99136086640987944151187464),(1519,7221379650771543236786418746949652),(1520,2576175536713622981926657091674158),(1521,684627416702812213),(1522,1711437685778645084),(1523,102762273731957281459183645),(1524,309517654397557393561750044704),(1525,34155881083315910609518624),(1526,2393564522011669832017055712854048),(1527,29319845709414273399390228),(1529,963870381587210265),(1530,103366625961301253502320695),(1531,6752301057431852613767),(1532,8458230324885248585012813404741700),(1533,981901280825409620),(1534,108203214782563847118676038),(1535,1711436586065731629),(1536,14020088513050473570349),(1537,3514697),(1538,12215287833),(1539,16711598105),(1540,12544240884268300673106),(1541,810733705034899477),(1542,3121493),(1543,940937193163656650380506791956),(1545,12544348967910376710164),(1546,1139528367697477686),(1548,14093884496544566927454),(1549,136903425425449),(1550,1026919676791791668),(1551,940872212773717115899065598037),(1552,1026920776303419446),(1553,1121528813870391449),(1554,12544457057050414456900),(1555,810727104274112564),(1556,98967321215001),(1557,572025878662783007),(1558,2150128559605231334346751075393563),(1559,307042983687519092713074475045),(1560,240188780772721990180415242260),(1562,14610298737421724516418),(1563,1711436584052219964),(1564,2292184663456931934276724996833312),(1565,14362288214),(1566,257520848017082022251433852960),(1567,54708505568580830419918877),(1568,103366240018453),(1569,14094316844858177626215),(1570,99136086627472197265522758),(1571,1157562001888608368),(1572,7896021699202881994838),(1573,240186967125702113058630115348),(1574,267426484283635823773445832772),(1575,7895967656007152246870),(1577,1499199),(1578,106389051204313617334009887),(1579,6715317457704702353462),(1580,262474421304676029165612883972),(1581,14020088513048997437500),(1582,1711436586065690677),(1583,1148548761762848927),(1584,14497275999),(1585,62870636653085369849487502),(1586,12654903335411560087584),(1587,240188780625143531241661005846),(1588,72845455256526777146785932),(1589,1711436584522055740),(1590,87421711712403),(1592,3137895),(1593,4868332964280174423327107244474504),(1594,37783433377473435774976036),(1595,977398225181523992),(1596,16711483516),(1597,139650795937950),(1598,117659019165749),(1599,120411020517535),(1600,314470321470415540720478142508),(1601,66497856833787026402869393),(1602,9371806272641328906387),(1603,59488916131983744046693912907222417414),(1604,995412629462950021),(1606,139650191573045),(1607,138550679928885),(1608,1035946675980918952),(1609,3121509),(1610,972864941223780500),(1611,1607853794636169276),(1612,38388006954236044213231703),(1614,299617156656100325165124681757),(1615,75264524615086170844102863),(1616,14020088513050473963612),(1617,1121513415942283412),(1618,1013430327178879174),(1619,881516070503235678486193799188),(1620,14093884498193632993367),(1621,314474552489432276835808804896),(1622,2941269),(1623,106390084249001693230137369),(1624,115459057173089500084756532),(1625,19608222563471558921442954922405707798),(1626,99516473909395),(1627,14056991010046415265854),(1628,13356163207),(1629,125906161991732),(1630,2576175540340474259280834415018016),(1631,123315119627687931564097602),(1633,314472436869243447634991497248),(1634,972869339471618183),(1635,309517654471344368206515503124),(1636,3800443658184345960468),(1642,12544222869320035377220),(1644,703177750965524787600768081940),(1648,14020088513050473963580),(1650,2535603290470878943056945564057636),(1651,1499175),(1654,1153061706769293471),(1655,127005875363999),(1656,37783396443447944108728380),(1659,77078171589914098054824056),(1660,38388007003775639510253630),(1662,108202698242201285109932073),(1663,123709958054101),(1664,1013428124397019272),(1666,1035945576267300947),(1667,1080981565830127687),(1672,108203214782563847118823462),(1674,15503646855),(1675,108203214782563847118708774),(1677,62870636594538024132477063),(1678,1720444884831887391),(1679,1144019321397559454),(1680,9150589481488032718968),(1682,62870636594536924620849285),(1685,140200014872738),(1686,14020088513048594579485),(1688,12282282047),(1689,12281438247),(1692,140204444623079),(1693,126455112474729),(1695,14020097521898996146236),(1697,1711436584052031547),(1699,307042983687519092713074475052),(1700,1134976383651856414),(1702,1148557009375576286),(1703,1153061707239055519),(1704,1148557009375445182),(1705,208915598639163),(1706,108203214755541699262603271),(1707,108203214755541699464142895),(1708,8560113501852780404871),(1710,13134568226422474448964),(1714,1720444884764835899),(1716,12147720276),(1717,108203214755541699463929863),(1718,299617156656100325165124681760),(1719,8228216230858358964254),(1720,99135754527527676284313625),(1721,981897982155915292),(1722,940942028867007175288410374204),(1723,77078319276465475716628670),(1724,13909313454321458249736),(1727,14093884494345342009403),(1728,1153061708514443471),(1729,13909390023763541147686),(1730,4259615217133407037068699517697311712884391967),(1731,981902380337037398),(1732,1878070871991222332),(1733,9445881505702342918306),(1734,12544348970109601751108),(1735,9335169515514481582200),(1736,12618036865563303231510),(1738,107598567378292548068548676),(1739,122060287959111),(1740,1153061708514517214),(1743,122408425186410819356295234),(1744,119688342092277903713206338),(1748,7261652348774667611242077862289446),(1751,14899929159),(1752,9297978721614351212598),(1754,8458074323888559693652228924153924),(1758,240188780772721990180549165076),(1759,9445881515601102094542),(1760,2576175540340953888138649257287712),(1761,14093884498194169970782),(1763,1148557009375060127),(1764,53198639737299335484866695),(1767,574468258824014910867908100249),(1768,13134644787616005505101),(1769,972877036053012627),(1771,36574359983904018034589727),(1774,72845344589573134576918664),(1775,106389051190798420002734111),(1779,2535600813381616266739538607964192),(1782,120894574344944062606491654),(1783,12987052816779059044381),(1784,314474553079800153585719410768),(1786,14093884498192559169598),(1788,1693419988264476760),(1790,119688268305299409180672066),(1792,1693419988264484949),(1797,31133566493743092534116372),(1798,126457663250569),(1800,1035951623850614921),(1801,123709487833241),(1802,15975623494759893843988),(1803,12282044551),(1804,972878135564640391),(1806,309519165813126866775161995317),(1807,2393564522011669832017055712542742),(1808,2393579378198909426282569822519328),(1809,76169078959297067257864316),(1810,981897982155816976),(1812,314474553264218049226603929629),(1813,309514329740854972839673200669),(1815,720662262310903941),(1817,9150292209824074612856),(1818,972864940955279496),(1819,1148554810352271576),(1820,972864940955279495),(1821,13208400243661388660815),(1822,14093884491596093440062),(1823,14093884491596093464607),(1824,250093207781369743351488970772),(1830,12986944725439730024479),(1833,12544240887017348177940),(1834,314474552895283167754157989920),(1837,37783101264009319147634713),(1838,215421516141055859897210675204),(1839,1032478869355378394698168442901),(1840,1031427680908943508),(1842,86871083065377),(1844,14315015698960621871108),(1845,1711437685778513949),(1846,257520848017082015651813531656),(1847,12215058485),(1849,14497276111),(1850,1148554808607285455),(1851,136904298913951),(1852,761196308224704657),(1853,761195758468890769),(1854,12986944728738600517663),(1856,118757524570145),(1857,108207678930658481849253958),(1859,1720444885033271351),(1863,126035128817741066922393660),(1864,981897982155882520),(1865,1481750805778071640),(1866,99516138332307),(1867,77380144857966262831538351),(1870,1148541614803345562),(1872,1657386792662138897),(1873,131956831363177),(1875,1711436585126035509),(1878,9445881514498435940514),(1882,1013428673951506580),(1883,9445746363622755115089),(1884,12986944728738331615249),(1885,74961665921338909939409044),(1886,1013431976379072665),(1888,716156463324733576),(1889,140202833797318),(1891,37783433305411993647448093),(1893,13577312602188096593959),(1894,118761685704873),(1896,725163659088871452),(1899,1148541614467629209),(1900,13134550210374361849892),(1902,761196308224704647),(1904,1843368),(1905,6678405983748827086872),(1910,139104327958612),(1917,534850247008262335703626612870),(1919,123157517115488),(1920,886422498856803787927416791110),(1922,126457663250575),(1924,10773132750418941878293),(1925,12544240882069076066324),(1926,54708505568580830420017237),(1927,7221260807318735326679160785797124),(1929,1842030525804879918),(1930,1135026966690889852),(1932,107598235323386772274356229),(1933,1720444884563640379),(1935,1711436585126027349),(1936,106390084249006641502658592),(1938,14647106653327127003140),(1939,118761685573767),(1940,126457663250599),(1942,1693419987324952664),(1947,15385039471619571621970),(1950,1711436585125765173),(1951,14093884498193834369118),(1953,981897982156111924),(1956,1085493417432424617),(1959,59488916131983744046680402108340305943),(1963,12215058553),(1964,138550679928953),(1965,12080840825),(1967,725163654659670032),(1968,98966248038452),(1969,7969754636150751002769),(1971,107599010140684363212816420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221c1cc8cd51311 0x232c22a8821162a 0x6dc3908d6d11aa 0x3d0c33e87430662) (w 0x1c344a48521086e 0x1a9c1af89ef055a 0x278c6a68d511b32 0x27dc26c87630c5a)) (q (w 0x19fa21bc73515ce 0x278414e8b6d0eaa 0x6b41c187630612 0x263c2ac859b12d6) (w 0x2b9c4fb87bd0f3e 0x1e7c33e87430e6a 0x13944f38c1d086e 0x27ac3b187bd07a6))) (q (q (w 0x18b407689fb04ca 0x1cd457389f713da 0x30243718e00853b 0x21cc43a8b1516ea) (w 0xe0e26c862d0b5a 0x25ac2a789490346 0x1ef42ac859b0f3e 0x2b9c4fb851113f6)) (q (w 0x335461741a38e6a 0x116c58a8887153e 0x1c846b684311196 0x1c344a481b70706) (w 0x366435389ef055a 0x279c60e81a31a9a 0x136414e85110a76 0x27ec3b1826513d6)))) (q (q (q (w 0x27b431689e301da 0x1acc39a8ae713ee 0x159c22a85a881db 0x99603d8d248347) (w 0xbe2eb802f0ba5 0x38607083a10925 0x3d8214ec3d90969 0x3c9461a42ad839a)) (q (w 0xf4e2b18695155e 0x384201ac1030069 0x4aa0cec4e5033a 0x10c64b5853b0b32) (w 0x10f6272820d0965 0x2e8421e854d13fd 0x25ac2888a3d09b2 0x27e4272849f1612))) (q (q (w 0x27fc6f344318862 0x3d0c4fc854d035a 0xf542ac85090a76 0x144420b824d096a) (w 0xf5626c8a3d09ca 0x3ae4480807f08f9 0x15641f8883310ee 0xea425a84b30786)) (q (w 0x22e407a83d5093a 0x136451e805f09ca 0x10f6272800687ab 0x12cc1e185591779) (w 0x240423181ab096a 0x136421e83d500f2 0x6ae51e805f09ca 0x6ae0d5819d13d5))))) (q (q (q (q (w 0x12d439083c31af1 0x22e21eac49d0752 0xd41ea80f5000e 0x6744f584d90862) (w 0x28f40d58b090e16 0x2bc02f84e5093e 0x6765b988b2806b 0x6ae30e88eb0cc6)) (q (w 0x1e5409d81031605 0x13944c788fd096a 0x72c0174035806a 0xd601a80ae87ab) (w 0x2be37c89f71ec2 0x2a6a218c5411e85 0xdbc4b5443d80aa 0x15fc2c28f428887))) (q (q (w 0x38f4699835c888b 0x114622a8dde86bb 0x2252218c5350861 0x35d2235c72b0a4e) (w 0x1b0223ccac5159a 0x6763458619033a 0x2c544f68663167d 0x198c5ef44ab958a)) (q (w 0x12b65628b15075e 0x12be0b48c71124d 0xa4e194826d0525 0x13767398e0d0969) (w 0x3b1a26fc5f515e5 0x35ac1e944e1836e 0x1b3c25283b3090a 0x2ec41ad8dd10bda)))) (q (q (q (w 0x1c4c47688ef158a 0x32641e485db0ac6 0xecc01144fb8c3a 0x3744024848507a6) (w 0x644367845f094a 0x158c1e484fb0c3a 0x2edc5d888ed158a 0x8e2ed88ef06b6)) (q (w 0x20fa1adc07f15a9 0xf4e32284eb0df6 0x129425186ed1e9d 0x2542252cb791592) (w 0xe4c44044fb8686 0x143e23e893a8a13 0x24b229ac1a51281 0x25da29bc92b12f6))) (q (q (w 0x6d429cc90b0352 0x14ee57789f6836b 0x279c4fb803913d1 0x293c4bd8a608a7b) (w 0x386070849a8a83 0x154e3738e830ebd 0xaca20fc41f1dc1 0x107c60e89ed10b2)) (q (w 0x1a44398830913c2 0x2e0c4f786890d26 0x25ac1b781690e9e 0x278c2ac85891aca) (w 0x2052159c0af13ce 0x2b340098be50826 0x1c844698c031196 0x13c409e441f8e16)))))) (q (q (q (q (q (w 0x1bd45b445758396 0x16962648b1c8b27 0x33fa134c269166d 0x19341ad45af8b12) (w 0x14ee01b853a86b7 0x2cb22a7c54f0d05 0x18a439045b5899a 0xbce26682f28b87)) (q (w 0x33219cc4cd0671 0x188c41d40cd838a 0x172621386ba8b8f 0x2a7a2e9c4bb0db5) (w 0x133430245d7875e 0x37e38980de8bcb 0x16da302c5591135 0x1b8c13345b78c3a))) (q (q (w 0x4de739813684cf 0xa52086c4bb0219 0x19242b742958986 0x18a638289c08adf) (w 0x18945c28bd513dd 0x18dc31489e08c6f 0x2a02314c3110612 0x3b8231bca8d0c36)) (q (w 0x18ee01c86298c52 0x19060fb8dcf1e91 0x22bc1fc856d0519 0x288c426428d997e) (w 0x1cac2b9856d058e 0x2b744658acd0e1e 0x13f439e465f9192 0x116c2cf46738e5a)))) (q (q (q (w 0x10ae340842a8b3f 0x124c01582ff1cb9 0x36f470f8873162a 0x147c25d847f1e42) (w 0x1a0e12c85ea8cff 0x3282349c01115b5 0x25ec40146bb8e56 0x70c0a946c194b2)) (q (w 0xc3c5a046c98b2a 0x11fc5808d908d97 0x1b464e381148d9b 0x294430b8a9914c6) (w 0x279409d46db8df2 0x39cc26e83df027a 0x1c7c57586db096a 0x24f432287270df2))) (q (q (w 0x12f478544dd8d96 0x2e1464746cb88fe 0x1b964ee86db9682 0x8141af80c915a5) (w 0x32617d82f90e52 0x21aa257c4af15a5 0x32450984af0106 0x15644c286e5151a)) (q (w 0x12cc73b8aab0786 0x168c2738b65096a 0x277426e86f71502 0x2a6430e86d08107) (w 0x1be452886f71502 0x20e0418a6313ba 0x277404186db1519 0x3260e98f628107))))) (q (q (q (q (w 0x20a257cab507e9 0x2b1465344dd8102 0x18ec55346d1962a 0x2cc455346db89ba) (w 0xc4438289f88dcb 0x2a9c01c86e50c6e 0x31e431bcaa71eb2 0xd8623083608dcb)) (q (w 0x1c741e8811f1965 0x1c460238a8c87a3 0x1b9454c84bb0229 0xa6a393c6db14e6) (w 0x18dc393829b8c56 0x3c427f89628e63 0x4d436d8a7301a6 0xec09a44ff927a))) (q (q (w 0x24f403f82c50482 0x18dc3728aa30c9a 0x21ec1098c8e8077 0x1fc1ad84ff0076) (w 0x311c551893d0dca 0xa3201dc6370e62 0x2abc1e283e5030a 0x2b2456e83390d62)) (q (w 0x16c44398871162a 0x1c5425d847f08c6 0x90c2d841858ac6 0x11fc5c286b9151a) (w 0x1b9436d8a730976 0x158c01d82ff1426 0x18dc36d8a73188e 0x1f14090403b8e62)))) (q (q (q (w 0x1874289882d10ae 0x176c4228acb155e 0x4a45408ab5151a 0x11fc24f8a390dee) (w 0x1b9436d8a730976 0xf9c2d541218c6e 0x2c5456488730d62 0x90e2b184bb1092)) (q (w 0xf941f48b190d61 0x12ec23f82430926 0x47c02742438ac6 0xd6c04981d7040a) (w 0x1ae413783f9092e 0x114c22a83eb07d2 0x11fc51c8a9918ca 0x90c28e85130976))) (q (q (w 0x158c0908a130e4e 0x1cc455186370dca 0x216c36d8a73127a 0x912027c857162a) (w 0x13c1e583c507ca 0x28e454c8857162a 0x147428984bb08fe 0x1b6c53987270486)) (q (w 0x85c5a2887a809f 0x2a3420486f707a6 0x13c55f8aaf146e 0x1c9c121852112c6) (w 0x11fc38a85630242 0x1ca436d8a730976 0x18dc372803b0c9a 0xee49e87311546))))))) (q (q (q (q (q (q (w 0x34e454089291519 0xec555804f8dee 0x1b6c53984bb1532 0x1cc455186370dca) (w 0x12ec54c804e8077 0x18dc37286db14e6 0x612027c7311546 0x1ae44c288370236)) (q (w 0x258c0e681c3122e 0x28e454c82430a42 0x1c9c36d8a730976 0x1cc401d804f1556) (w 0xa6c08a403b927a 0x1b9425d8a991546 0x13e36d8a730c6e 0x47e3728215191d))) (q (q (w 0x2a040fb8613191d 0x26f408f8a8d0c3a 0x12ec54c86e5022a 0x29cc01d81ad130a) (w 0xd6c16282410db6 0x24f40df891700fe 0x1b6c53986370dca 0x1c9a01dc03b009e)) (q (w 0x2d04187803b0c2e 0x360c6fc403b8c6e 0x11f45c28a8d0e1a 0xe0c2ac84b70786) (w 0x6b426787051502 0x8143a282e91a92 0x294401d8a6305f6 0x274423e404f8e0e)))) (q (q (q (w 0x26f4290896301fa 0x13c3838a5105f2 0x47e3828a20809f 0x3d62090c1c91131) (w 0x7340bb404f809e 0x258c28886b901fa 0x133c6f785ad0b62 0x38020c2c70714a2)) (q (w 0x61443a8b75023e 0x31ec12a832d0652 0xc2450982f90fce 0x1c2c3838a51137a) (w 0x2aac2b581ad02fe 0x14340af4185809e 0xcac0b884b3031a 0x298c09d880b01a2))) (q (q (w 0xb9c3838a510076 0x4fc6e9880a82e3 0x1c2c700417182e2 0x90e0278aaa831b) (w 0x1fc35c8705095d 0x2944269811f00be 0x6144c242458e0e 0x300c122813484df)) (q (w 0x2944121818d11a6 0x258a122c11f0e0e 0x39ec0e186b90f62 0x134c137828d833e) (w 0x9be122870714a2 0x21d45ba818d0485 0x5c42748a7304de 0x294408f803b14c6))))) (q (q (q (q (w 0x155c14641718e0e 0x6145558985031a 0x2944269811f009e 0x3d62027c2450e0e) (w 0x13a409d823105f6 0x298c0b8804f14e6 0x2bac3838a510076 0x2a9c7118f58809f)) (q (w 0xf8a027c04f0df6 0x126c24a84810906 0x13c23e8aea823f 0x374478c83a0809f) (w 0xb1a0b8c6310dda 0x2b34562866f04c2 0x27bc4ed8f2c830b 0x33e418582a6831b))) (q (q (w 0x127c3de89f90992 0x1c341e48601040a 0xfca121c6250dda 0x229c3fd8069081e) (w 0x2dda034c69d114a 0x18c3c187df0616 0x179c1f98d71004a 0x27c412180690866)) (q (w 0x121c24284c913c6 0xf2430085fd0516 0x1a631286ed0e1a 0x37b2121c70d1d25) (w 0x1a545978d1d0ffa 0x13241e48625083e 0x91624384850dd2 0x9860e5858f005d)))) (q (q (q (w 0x1dac0b786a9005d 0x19441608d2a82df 0x198434486d90da6 0x1bb439d87030bfa) (w 0x17d41e486cf0dd2 0x279c387876b131e 0xdc4fb84c90c76 0x1b4c3218ee084df)) (q (w 0xa343408eac851b 0x2de413789ef0d3e 0x232c4648acd1592 0x1dac4c784c90e42) (w 0x16047a185bf0ab2 0x27fc4f4870f0b16 0x27e40e7830913c2 0xdc4fb85870f7a))) (q (q (w 0x161c2c583dd13d6 0x9be4f5803713ee 0xdc4fb88611615 0x27ac3b58d80851b) (w 0xa9e3b083f68537 0x17945c742c78cd2 0x88c77089eb15ce 0xcae18c89f68617)) (q (w 0xacc4fd430b8616 0x27dc3de8ebd1dae 0x25aa159c9f915ce 0x6f4657435b96aa) (w 0x147c05789e68707 0xeee1dd849c87a7 0x27ba1eec0370f81 0x1bdc4f681290c3a)))))) (q (q (q (q (q (w 0x1be44f3800907ba 0xf76770849f13e2 0x27a41f1c78f1dc1 0xabc51f43e587ba) (w 0x151c4a489ff0a5a 0x27b4331806b1202 0x248c37c86f713ce 0xf744f484e7006e)) (q (w 0xabe57383e513ea 0x1cac4868c0d0d75 0x15e438443e793da 0x2ffc44e8867157a) (w 0x20b43708acd15ba 0xf0c6228c4d105e 0x27c42298471194a 0x198c60e872b13c6))) (q (q (w 0x2ca44b5836f0c56 0x27b4035890107ce 0xdc49184d50dee 0xf944fa80af13ce) (w 0x2b9c1ee89e909ce 0xfa6157876913f6 0x12ac67080d303b1 0x7664f6862b159a)) (q (w 0x1a244ca86451451 0x23b41b9874f13c2 0x1564222808d03b2 0x25ac1b783e90ba2) (w 0x14b44a48b2903a2 0x270c48083e70a22 0x1bdc4f6830b00d6 0x139c01b892309aa)))) (q (q (q (w 0x2b9c39583e513ea 0x1da44fd80af13ce 0xde1ee89e9055e 0x15e02b81ad0375) (w 0x1ae0d6856b17b5 0x2e5426d80351245 0x27ac1e98ae68377 0x16d443941d9806e)) (q (w 0xdbc03542af9466 0x307c6498b7c80d7 0xbcc2ac8d9686e7 0x2b0c4fa42f38942) (w 0x279c37b89ed05e6 0x2b9c01b89eb0df2 0x248c0a4890087a7 0x2f6c0cf81bd037e))) (q (q (w 0x27ec395871706d2 0x6ec0ec8ae707a6 0x3b344f0803713d6 0xb340a4c4b30ab2) (w 0x52459987c6859b 0xf760a487c687a7 0x34e41668c9113c1 0x1bdc4f6830b13ea)) (q (w 0x1e8a166c1491386 0x7a41f8848300ca 0x175c5db8c091ca6 0x13844398875162a) (w 0x6ec60e86310b5a 0x2b9c0ec803713d6 0x15640a489c30bbe 0x279c39583d30786))))) (q (q (q (q (w 0x2b9c16689fb015e 0x5ca0f4c3dd024a 0x53c07887930662 0x1e41f888b9105e) (w 0x2b9c4c78efb00be 0x3074318843d0786 0x2524239808d0376 0x6dc7a185a11202)) (q (w 0x7a40cf8057037e 0x27ac2ef830b13ea 0x5244e181d9006e 0x2bc4f383d30892) (w 0x12cc11a83dd059a 0xfec201855080af 0x1bdc60e89e68293 0x147c5c741738df2))) (q (q (w 0x6ee01b89eb15ce 0x27bc52581291385 0x28cc43a8bb7179e 0x27a426381bd0376) (w 0x27ac230817300ae 0x4a660289f5006e 0x158c2498b171e41 0x279c4fd851f08fe)) (q (w 0x6f457386f91586 0x27a401b89eb098e 0x30a4094817300ae 0x25ac45089488253) (w 0x1c542b1806b09c2 0x17c09489230e56 0x147c02b89e90986 0x6ee01b89eb15ce)))) (q (q (q (w 0x27a456187731385 0x27ac573851f00ae 0x170400441e9806e 0xb3602b89e913e2) (w 0x270c185c30b0469 0x27ec0f489f5059a 0x10a20ddcb8f0376 0x27d2166c1b70686)) (q (w 0xedc025430b8616 0x2ec42498495157e 0x12ec23f838f162a 0x279c47688ef0a3e) (w 0x1c5409486f91962 0x27a401b89eb0ac6 0x59a025cae700ae 0x7a44fa84610c56))) (q (q (w 0x279c4fd851f08fe 0x27b437c81730096 0x27a426181bb15ce 0x1bdc01b89eb00ae) (w 0x4a63748bc08097 0x32ac4f381e913f5 0x149c1a181b70df2 0x27a42618ae70096)) (q (w 0x59e01b89eb00ae 0x59c4fa82cd0469 0xdc4f58ae70986 0x12e025805713d2) (w 0x2b9c28f87730615 0x13bc4f3803713d6 0x15e02584eb13d2 0x124c253802b1025)))))))) (q (q (q (q (q (q (q (w 0x23bc58a8bb102ba 0x28bc12b88dd11da 0xf2c1e283c912d6 0x138403585d913c2) (w 0x1c542b1814b071e 0x147c09284b90e56 0x11fc01b89eb15ce 0x13ac4f484ef13ce)) (q (w 0x15c0f3414b8096 0x27a44f3814b13f6 0x15e02584eb09de 0x1f1a0a5c8730b3d) (w 0x5764918c05170a 0x138c0ec82af13cd 0x27ac0de804b15ce 0x15c0ae4167806e))) (q (q (w 0xb04392820282bb 0x4b4309864d08a6 0x18744c78c050f8e 0x6f415789f5183a) (w 0x25ac4f680571246 0x27bc389851f00d6 0x1cac02584b902ba 0x4b601b89eb15ce)) (q (w 0x37d20a5c98d0295 0x158c01189e118a6 0x279c05789e9060e 0x27ac4f189f1025a) (w 0x12c25c8ae7006e 0x5744f780571246 0xf1c61e402393da 0x12145f6412d88aa)))) (q (q (q (w 0x127c27a41738ab6 0x6ee01b80570096 0x21cc0318b1501c1 0x3860de83831786) (w 0x1f1c32682c50405 0x38422984631202 0x30740a58767025a 0x7640b389e713ea)) (q (w 0x27ec0dd89e909c6 0x12c25c89f10046 0x27ac02b8923037a 0x27b430e8ae7006e) (w 0x16b2011c15d13de 0x1bdc0114037935a 0xfe43388f1e8047 0x1a3c61c404b9146))) (q (q (w 0xe3c2fb8dc080af 0x1ba070c7190ac6 0x22c634406f8046 0x16242218abc82bb) (w 0x8c4fb870b0ab2 0x11ec011832a82cf 0x76603789228377 0x166c2d881ad12d5)) (q (w 0xd6c4f541e78ab2 0x7a62ac85870b36 0x27dc101c2531eb5 0x32ec07642358046) (w 0x27ec2c2816713f2 0x134c6fc40ed8b0e 0x23bc5ba81678e1a 0x27bc11a81d901da))))) (q (q (q (q (w 0x3b601189f70376 0x22c45c821306d5 0x99409a80c301e2 0x11f415682c500fe) (w 0x252448084531eb6 0x6b43c08eb90b62 0x1c346fc88d3163e 0x27ac26c81bb13de)) (q (w 0x8d601189f701da 0x126c4f683a91e91 0x8c4fb84d91ca6 0x175c2b789ec84cb) (w 0xab44a480e703de 0x1fc13280d3026a 0x136423185a71202 0x95c58a802313ee))) (q (q (w 0x25220f7c98f1a56 0x147c29089f90492 0x34ac0f785b30a22 0x263c7ad831908fa) (w 0x37e44698b1f1196 0x13640dd89ef0e1a 0x10da0f7c02313ee 0x27e45498313075e)) (q (w 0x9264fd85110a3e 0x8d42b581ef13f5 0x167c22883f90fba 0x37e44698b1f18aa) (w 0x27ac26c81ad1616 0x1c344f189f101da 0x8c4fb81bb13de 0x3b4585853c81db)))) (q (q (q (w 0x122401189f70376 0x6b428f81a681db 0x276c4fa89ef0e1a 0x3b401189f70376) (w 0x7bc10189ea83df 0x6344698b1f03d2 0x3b44ed84890a7a 0x134c01189f70376)) (q (w 0x9e20f4c02313ee 0x27d416b82b30896 0x8c4fb81bb13b6 0x251c1f641ef93f2) (w 0x27ac4fa84611806 0x1c346fc88d313b6 0x27e426981bb13de 0x79c6d7802313ee))) (q (q (w 0x234c58f89f508c2 0x232456e81ef13d6 0x14f44f7870d1bf2 0x3b424481bb13b6) (w 0x8c4fb81e909a6 0x79e01189f71eb6 0xf0c2ac8ebd13d5 0x2b7406f8e3d1c7e)) (q (w 0x7a61b781bb13de 0x7640f488c902cd 0x276c29e81e713f6 0x6ec4f780ed13ea) (w 0x3b601189f70912 0x27bc011816713ed 0x18843868f0083cf 0x26544f7802313ee)))))) (q (q (q (q (q (w 0xd720f4c1bb0d66 0x232456e8b790ab2 0x27bc4fb862103ce 0x14f20f7c0230376) (w 0x27bc2448621096e 0x7bc01189f70376 0x37c1af81e883df 0x23245bc81ef0786)) (q (w 0x27bc4fb862103ce 0x240206fc0230376 0x317c0e486891d42 0x37c4fd859b0ede) (w 0x14f40f388d1116e 0x8c4fb86b30c42 0x25ac24481bb13de 0x309c2d940df81da))) (q (q (w 0x2b6a0f3c19f0392 0x2743af859b0d4a 0x79c0cd82ef1202 0xe0406f89f50492) (w 0x3b44b589fb0b36 0x1c346fc88d3163e 0x27dc26981bb13de 0x13a41ea41e78046)) (q (w 0x27aa0f4c59b0ed6 0x25ac4fd81e903ce 0x79e06f89f501da 0x2df41f687771559) (w 0x1d144f68c1d0002 0x8c4fb89eb09b2 0x3d242e486408003 0x21b404a80010c92)))) (q (q (q (w 0x12244f7898f06ee 0x1d1434283c3024a 0x12dc17c81bb128a 0x11f401184890a7a) (w 0x232c4698ac51806 0x1c344f584d90e42 0x25ac4fb81bb13de 0x79c06f89f501da)) (q (w 0x384c01184890a7a 0x122429e80ed12d6 0x118c2d840018046 0x27dc26c8095837e) (w 0xb1423e41e78046 0x2ac20f4c02313ee 0x2fc061819500fe 0x23415e800503d2))) (q (q (w 0x70c0f3890108e6 0x234c58f8def1292 0x8344f584d90e42 0x14f400085590b12) (w 0x12240dd89ef0e1a 0x3b44b5802313ee 0x12ca000c0df13ea 0x2002c2f9031e)) (q (w 0x6ec01189f71616 0x601189f71eb6 0x14ec23884cb1245 0x71c2ea802f005a) (w 0x279c05789e90a86 0x197c1b185c6805b 0x13246fc82331192 0x278c01689ff0e1a))))) (q (q (q (q (w 0x2bc3de89f913d2 0xb601189f713ce 0x30644778b750161 0x27bc386802d0ab2) (w 0x276c4fa89f90e56 0x279c05787bd0eea 0xb63a2802313ee 0x13646548af10319)) (q (w 0xbe4ca802313ee 0xdbc2bb84c919f1 0xbc4f5802d12d6 0x1ef44fc89e913b6) (w 0x8c4fb89e7015e 0x2bc26489e8805b 0x27dc00089e7005f 0x2c2c39040b18046))) (q (q (w 0x27bc38680b101bf 0x3b601189f70376 0x8c4fb81bb0c4d 0x2de417e8d10831f) (w 0xd7c0c780a71192 0x3b44648add0e96 0x1cac0dd89ef0e1a 0x279c05787bd13f2)) (q (w 0x63e01189f70002 0x1bb40348d550489 0x278c4f888c50d9e 0x8c4fb84c90e1a) (w 0x6440368b7680d3 0x11d41dc83f31202 0x14ec0e585d108a6 0x2094288806f1246)))) (q (q (q (w 0x1ffc3f7822d0fc6 0x1a42ac856d17c2 0x2c2c48284c9083e 0x1acc17489e313e2) (w 0x1ef44fc87d112d6 0x2bc4f4802313ee 0x1a5434b800113ce 0x300c0c781bb13de)) (q (w 0x2b345648b7915ba 0x3b446588c911a6 0xb60dd8001005a 0x1aac3e680490489) (w 0x37e446288c91592 0x27bc3868b0b120a 0x27c44f1831b0376 0x27e426c89e90ac6))) (q (q (w 0x44f380af0f7a 0x37a034c02313ee 0x27dc26c89ef0e1a 0x1a46e1406f8046) (w 0x158c03788c915ba 0x27a40dd89ef0e1a 0x279c05787bd13f2 0x1a601189f70002)) (q (w 0xb6034802d13d5 0x278c22a84df014d 0x27e428a852313d2 0x1a64f380350f7a) (w 0x1c0c586896913d9 0x23245bc81bb13de 0x27ec0dd896b00de 0x279c01a89e9005a))))))) (q (q (q (q (q (q (w 0x3932037c9230002 0x2de458f87e500d2 0x37e44dd88c911a6 0x8c4fb84d90e1a) (w 0x279c01a89e90aca 0x27bc491806f035a 0xc6c01680010376 0x1a601189f713d6)) (q (w 0x1be14182870c05 0x2be01180b713ed 0x234445b88eb014d 0x8c4fb89f5031a) (w 0x24040dd8b4913f2 0x44f38069015e 0xea4067849c814f 0x114c23483ed1d3a))) (q (q (w 0x92c46985cf1806 0x362c13087210862 0x1dac146829b02de 0x13b44f48905014e) (w 0x27bc3868f5b0256 0x1a42ac85a30376 0x44f3802d13f6 0xbc01189f7131e)) (q (w 0x44f3802313ee 0x168c137816e805f 0x19c1f940a789da 0x173c3ef84530f06) (w 0x46c08b8431094a 0x231414d82431192 0x984146896b1bf2 0xba44f1876b014e)))) (q (q (q (w 0xb44fd89ef0e1a 0xc64276802f0b46 0xd405889e9120a 0x6ec01189f703b2) (w 0x279c03480af1202 0x209c1dc402d8002 0x300c33186690fbe 0x232446988b5094a)) (q (w 0x276c0c682b508ca 0x2414480802d13ea 0x1ef44fc8319015e 0x2c40ec803513d2) (w 0x1c341748069005e 0x8c4fb81bb13de 0x1ce2000c00113ce 0xb629185a90826))) (q (q (w 0x8c4fb80010aa9 0x8e2018dbe8003 0x295a017c44d1e09 0x148452840358be6) (w 0x1a63b88b7e80cf 0x29e5a682a50d41 0x1c82057c59719ed 0x2f1a058c70f0992)) (q (w 0x2c541a38be70dd2 0x2de28f85b310e6 0x33e531803b14a1 0x1252011c5910045) (w 0x158c2e940df8a3e 0x1c3c3868a5881db 0x254c31d89508257 0x361c31d8bfa82df))))) (q (q (q (q (w 0x63e02982f4831b 0x65652c863b148d 0x24f20ddc56b1579 0x149c4a841c7809e) (w 0x35c00041d98a3e 0x79e020892a81af 0x29ca0a9c59502a5 0x25ec52a41e989ba)) (q (w 0x198c31589de83df 0x280408a8a028407 0x12e450586f909d6 0x8d66038924841b) (w 0xc3c121c6fb0001 0x2494315820c848b 0x281c50786fb180a 0x284a106c6f7170a))) (q (q (w 0x45450186f505e6 0x282c2448b9b0c56 0x83450786f7140e 0x2e1435b8b85140a) (w 0x308426a8496822b 0x240c05989250d5a 0x22dc2f488eb0dda 0x23844718b251112)) (q (w 0x285419f8c211a7e 0x1da40008a010cc6 0x1bd437d86f90106 0x18ac32282230e52) (w 0x83408a86f7140e 0x80a041cb85141e 0xc3400040b38a3e 0x1bec06b41158df6)))) (q (q (q (w 0x328a041c08301af 0x2f2a106c0ff039a 0x9263318ac5159a 0x28143918b85139d) (w 0x308c11a42618486 0x8d44ea8260846b 0x5c211ac08304c2 0x20cc44583f500ca)) (q (w 0x280a032c3af0c62 0x11fc069813f09d6 0x302424d807f0392 0x23841778b251206) (w 0x3a3c39e896d10e6 0x147c395833f1856 0x28045cd8243075e 0x17d449281270df2))) (q (q (w 0x1bdc50382350106 0x9741228115138a 0x2041c0d7170a 0xbfc04140d785fe) (w 0x11fc25d80de8107 0x90a093c97b0076 0x1bec06b40838106 0x2b14566880081af)) (q (w 0x32241dd41718cc6 0x178c6634235801e 0x236c3cd88bf05c6 0x3a41a3873d11ce) (w 0x185421c425d8a5a 0x98631586630a5a 0x392132c6f503d1 0x2dbc24180210086)))))) (q (q (q (q (q (w 0x9be1b28beb1786 0x158c0bd83970cfd 0x147c38e82e913fa 0x2f7402183a082f7) (w 0x7be0f78a428087 0x9e633183af08f1 0x20ba141c7070001 0x238a143c3710bae)) (q (w 0x81c60f843b00ca 0x198c1d784a10166 0x19623086350a3e 0x922059c47f0165) (w 0x2b34331847905ca 0x926395806a840f 0x147c5fc83311d1d 0xa6e0db8c4a851b))) (q (q (w 0x198c35d87970405 0xabe3488afe855b 0x12b47b383311881 0x18ac1d78ac504f2) (w 0xebc31582ac8567 0xaf63a885ac855b 0xb5e58a8567023d 0x34fa172c30f1265)) (q (w 0xc2e79f82fd95be 0x2822195cbf31259 0x186470e435b85fe 0x7ac31c43658bb6) (w 0x124a1b5c2ab0cce 0xdc623f84bb0a3e 0xe0e4bd8c130075 0xe5e33186690771)))) (q (q (q (w 0x28c21dbc3c7087d 0x15457b43b98b3a 0xbc0458c630172 0x1a6237806880ab) (w 0xeee3538e970eb1 0x20b9c51502e5 0x1c4c12440fd81fa 0x1cb428a8bc48493)) (q (w 0xf4e58a83388797 0xf566b983431e29 0xf7642988e7181d 0x14b41ee87c902d9) (w 0xd461a8800087cb 0x20f9c1f30001 0x41400043e79572 0xb9e1738000820b))) (q (q (w 0x2083c1070001 0x3cc00040f781ee 0x406080800081e7 0x21f4c7010001) (w 0x7e400043eb8e0a 0x7ee0fd800083f3 0x21a5c34b0001 0x32d4000434d869a)) (q (w 0xfee5fc800087eb 0x2201cd690001 0x3a54000440f9cc2 0x107e2ee80008827) (w 0x2214cdd30001 0xb44085443197b2 0x10ce78680008217 0x221bc2d11815))))) (q (q (q (q (w 0xa0400044399dc6 0x10ee36380008503 0x221ec9d10001 0xd540004443901a) (w 0xb46168835886ab 0x21acc7af0001 0x30fc000404f809e 0x71e0e38000888b)) (q (w 0x2225cc490001 0xacc000428d851a 0x293c0418a468003 0x29840b08aa88567) (w 0x1b7421085f2889b 0x34c73d44698cf2 0x11e60f282e688e3 0x1c245a683b502e1))) (q (q (w 0x5c63318acd1e3e 0xa061a58c830501 0xc0a23dc50b02bd 0x324c39f43038dbe) (w 0x1ba427044839aba 0x125e57d8a7e890b 0x3612250c3110505 0x97c34144a78e56)) (q (w 0xee4bd803a8957 0x34b2256c4bd0465 0x5bc4b044af868e 0x131e31885d682df) (w 0x22cc1d782071481 0x32448488eb0356 0x1fa452044c98c46 0x132407d810312a6)))) (q (q (q (w 0x298c52b833f0bb6 0x188c12186f50dee 0x2964770898b14be 0x1fa2265c4f10106) (w 0x124226ac6230bb6 0x117456e8b591afe 0x221415282ab08ae 0xebc5be819d158e)) (q (w 0x1a2c30e87130bb6 0xe346738d10833b 0x254a22ec7130d16 0x220c26484d501e2) (w 0x1be45a7833f1482 0x13c437a8a630486 0x297c0418a590996 0xbf43fa44919316))) (q (q (w 0x124406b8a0285fb 0x1bdc52b8a611dc2 0x35c530449194c2 0x188c331837281af) (w 0x132603f8e3486e7 0x2422265c59314c5 0x2c941778e5308e2 0x25d43c988e110e6)) (q (w 0x147c26683af0e7a 0x2994520872b1856 0x1bdc52b8ac30df2 0xcfc2488a5514c2) (w 0x147c266837288e3 0x30b416f816a89bb 0x13244a98975036e 0x2424347868d041a))))))))) (q (q (q (q (q (q (q (q (w 0x17ac47586bf03d6 0x238c3e48889116e 0x1d041d688e711c2 0x176c50d8a5b1c3a) (w 0x1184331833f0c3a 0x11c452f84dd1482 0x124452a86f714ae 0xeb6530808314b2)) (q (w 0x83407f83011211 0x29041d6852712a6 0xcfc2388a5f09ba 0x295c30e849114aa) (w 0x29840418a590dee 0xc0637a8a62841b 0xc02106ca61041a 0xeb60db8461016e))) (q (q (w 0x904238c1e50dd5 0x1bd432682c514c6 0xcf407483ad14be 0x34c09a43ad8a42) (w 0x147c0f286eb0993 0xb145318241067e 0x254c0e686f50c9a 0x494091807f075a)) (q (w 0x124452a820d0972 0x73473c44f594c2 0x220c0f28d5889ff 0x34c07d80f10dd6) (w 0x137452b864b09fe 0x20c52c833f0a3e 0x48c03f83ad12a6 0x280c10684b9024a)))) (q (q (q (w 0x13d452f8a6101ae 0x3ee265849114aa 0x124452a851f0995 0x494530820d0246) (w 0x30241d48034875b 0x19844398b150f26 0x2f1c5f482ef0dd2 0x7dc23181bf067e)) (q (w 0x34ac6048a570c96 0x1cac4398a65162a 0xcfc5e382ef0dd2 0x267c1d68aed14c6) (w 0x48c25c80d71406 0x6fc0928a61041a 0x295407d890908c6 0xd653082430922))) (q (q (w 0x2da06bc88b130d 0x31f412140fb899a 0x1b5201aca61006a 0xd2106c7590526) (w 0xd1c50943ad9876 0xc7428744919296 0x2de45fe84a2863b 0x158434683cf1592)) (q (w 0x5a659181688997 0x1632026c04d0415 0x3b2c181420b89ce 0xeac22d83ec8607) (w 0x13fe5bb83f289eb 0x47a144c2891349 0x5ec01d411f807a 0x1ba4621826682f7))))) (q (q (q (q (w 0xcd40b842678d16 0x23b415282ab02e3 0x6dc2308bee8557 0x15145ae43358a42) (w 0x143e56b8a608a1b 0x24aa29dc57f11ad 0x29e206ec0dd086e 0x99c24a4437950a)) (q (w 0x14f637a8aa084cf 0x24522a1c2ff07d1 0xac415a80310192 0x7760ee89268193) (w 0xebc30e80d7109d 0x202401840d79ca6 0x2d6a2a2c6170c62 0x2e4018807b00ea))) (q (q (w 0x224a05cc2a10562 0x161c300893f1b12 0x12d4259892f0786 0x14b40cb84b9099e) (w 0x1c3406984390686 0x3d5c18882fb040a 0xd2c2228918832f 0x9540f982e70a8f)) (q (w 0x176c0cb80d1065a 0xfac4958931136e 0x24cc386891f0506 0x1f9c17c8b4f170a) (w 0xc7418883e9127a 0x151a0cbcf570e3e 0x111421c4547923e 0x1c34498854705ce)))) (q (q (q (w 0x24ac1f581f91266 0x24f40cb88a90506 0x2e145a787e707d2 0x3d5c188871f063a) (w 0xe41f589b6832f 0xfaa2a3c2831256 0x151c49645558622 0x1c7c18e8b85032e)) (q (w 0x1f420cbcf570622 0x24ba18ecd3f15be 0x1cb462d45479dc2 0x15be30e8b7c8aaf) (w 0x28022bfc1971275 0x147c159458b9b62 0x16362fa8083154e 0x19e0ec806712c5))) (q (q (w 0xaca2c9cc571401 0x10162fa8083080a 0x1656529897b14c9 0x2814500863b1405) (w 0x168625c82328b3b 0x4e407a84351dc1 0x3a8448a4435827a 0x23c445b843503a6)) (q (w 0x1f3c5278aa71e7e 0x168434584ad0c46 0x2984554893b1516 0x61e01a8186886b) (w 0x2442256cb3d0e95 0x2640c445a188ca 0x30ec53041898af2 0x16fe12080308b4f)))))) (q (q (q (q (q (w 0x294a0fdc1fb0061 0x2e5c6788a831812 0x118c5b745c19742 0xa1a2e4c4cd075e) (w 0xa1e31884cd075e 0x175c30e85451515 0xd4003813a8a8b 0x1945cf8aa08ba3)) (q (w 0x12fc3a9875503c2 0x345453f865105ce 0x28441f582f906f2 0x2bc54a8223060a) (w 0x2d542a2887280cb 0x29fc0f284bf0a3e 0x194018840f05ce 0x1962ac859b1306))) (q (q (w 0xb9c53f81e50a89 0xfac53f4223881e 0x2d54439851f098e 0x21cc111803108f2) (w 0x13a182c51f16aa 0x2c0c25b437987d2 0x103e0058011001a 0xbbc0108cfd00e1)) (q (w 0x176c30e87a507e2 0x20bc439889301ae 0xebc2a28a8b0ff6 0x29fc1e183d90296) (w 0x2a5400183eb096e 0x25c2010c51f007a 0x82038c8730446 0x157c09282e703ca)))) (q (q (q (w 0x28440d683050ad2 0xbba010c379081e 0x260c090891500e2 0x28441bc851f0042) (w 0x13945278065081e 0x174425c84e914e2 0xdc401d4021806a 0x127c31d844c80cb)) (q (w 0x88e2b28e2080e3 0x2eaa182c1e7149d 0xc21b8c03b03b2 0x20c4c8407780ee) (w 0x8f4018437989d6 0xfd444c8b5a847b 0x1fd21ecce2f01fa 0x2b7479e8c010512))) (q (q (w 0x22cc4588acd16f2 0x37c435f85230a2a 0x118439586630bb6 0xa26311868b0e26) (w 0x103e31186331515 0xfac4b9843312f1 0x13dc589870d0506 0x223c58983e9038e)) (q (w 0x90c49d444d835a 0x13de2268546898f 0x246421c843d05f1 0xafc0f98bf68a2b) (w 0x84c03a82f716da 0x6a447b84f70a2a 0x34589891b0342 0x24680895289ef))))) (q (q (q (q (w 0x14564a8895b12aa 0x25cc0048d0112e9 0x14540d0897712fa 0x90414184430c2e) (w 0x67c12382bf03e6 0x11340068d2b00fe 0x4d2120c4f71626 0x14560cf810100fa)) (q (w 0x151646081a912cd 0x90c141816f09e5 0x151e17c8139087a 0x10f42a384e90369) (w 0x151417c80f30272 0x2d3c589819f0a2a 0x6cc0d088fa836b 0x2c4c0068241036a))) (q (q (w 0x18ec4c141b589ee 0x13c4120c97512e6 0x16c6628ed709da 0x2c4c3f382fb043e) (w 0x11340cf81a112ee 0x14560da84f71626 0x255476b84f102dd 0x331409a80fd020a)) (q (w 0xbec10f805300b6 0x13dc0da85150fce 0x2502029c19f089a 0x6bc0d2805b9626) (w 0x3dc4b341b580a6 0x34ac21e821307ce 0xbe458985b905f6 0x14c0d281b51dc2)))) (q (q (q (w 0x14c0d281bd141a 0x244237842a80a7 0x6bc0d0891a8123 0x6d429a8918836b) (w 0x25dc0d2892e836b 0x6dc00d421f975a 0x6b44a0442b9156 0x6844aa443d836e)) (q (w 0x24ba27bc43d14ba 0x6d228ac5830b8a 0x275402941b59626 0xe4536892c8a6b) (w 0x3a443e1854d1256 0x6fc47b83b90502 0x24ec497843908ce 0x67c0a981650106))) (q (q (w 0x2c340f18317043e 0x87c1c0821b19de 0xc41f581b50a6a 0x29720a9c053170a) (w 0x318c732890b0352 0x142c5ab85510846 0x10ec0f082730292 0xfa407e82830886)) (q (w 0x1d140cf82e909ee 0x343f38b13170a 0x28ac12582f905f6 0x259a0a9c05302a6) (w 0x404079801b0342 0x2e1477081528037 0x684120405380a6 0x13b427884e902de))))))) (q (q (q (q (q (q (w 0x6d60cf813882a7 0x54c0da8e190035 0x18ec483401b833e 0x172a0a9c909122a) (w 0x17477041b588fe 0x5bc0d98153013a 0x385c09a8575020a 0x29468a8e1307b6)) (q (w 0x112a02ec01b033e 0x107c2748b5b0c76 0x4f42ba810101e6 0x18ec46b40a5826a) (w 0x1efc20382430896 0x4c420f83fd0802 0x786006810101e6 0x6cc0a98e7b1dc1))) (q (q (w 0x13b427884e902de 0x17405281e10a62 0x21ba00dc19f0036 0x313c204863b1dba) (w 0x13b41ac819f1dc2 0x3f4636853109d2 0xf9c309405d8036 0x31b402e8e1716b6)) (q (w 0x3f4006874706b2 0x26d4004405d8036 0x25f44c1897312ea 0xfac03f81530352) (w 0x13a4276874700ba 0x67c00d80fd0272 0x6c07e81351dc2 0x399429c401b833e)))) (q (q (q (w 0x242c0d9895480bb 0xcc3f384431656 0x67c080813500f2 0x22aa019c01b001a) (w 0x3f409a8e1718da 0x39ec23e85f080f3 0x1e44aa81b31216 0x29600d819f0066)) (q (w 0x7bc52a81b5009d 0x13ac55d41b59486 0x38e425c81b5169e 0x34c08280f30856) (w 0x25540d9890b014a 0x67c4bb8a7500f2 0x1e6019801b00a6 0x59c67c82d71195))) (q (q (w 0x2d3c17c8d3b06be 0x256401e895b01a6 0x29659c80fd1a2a 0x13ac4a983c906e1) (w 0x13c03380a512c2 0x38e44ac84b907d2 0x2cac4b2842b1a2a 0x4140798b39087a)) (q (w 0x6c02980d301fa 0x2582052c1b70066 0x6fc0db8ae908fa 0x41603c80a50486) (w 0x59e4c183d91229 0x248443f860519f1 0xbe41f5835f190a 0x1cc03f8ebb0fce))))) (q (q (q (q (w 0x4e425c8135001a 0x1ce1f4804f0486 0x17470b8c6d1181 0x414141816700e6) (w 0x6fc05281350486 0x6c029819f00f2 0x1fc55d40338066 0x255407e81350486)) (q (w 0x5fc0d081ad00ba 0x6e0cf801b0066 0x6c019c31b032d 0x23dc0de890a80bb) (w 0x6e40df892e80e7 0x17c40de84c680f3 0x131a052c01b00ba 0x2452082c05d0036))) (q (q (w 0x17408281b90486 0xcbc0468a9a82cf 0x57443680cd031e 0x23623a89b9013a) (w 0x21b41f383f516b5 0x26e404682f9019b 0xbe44dc80cc811b 0x187c5c084be819b)) (q (w 0x12c453f80b90062 0xd7c43683eb0116 0x2a2c389868b05f2 0x3340088d15013a) (w 0x26e4554808d1542 0x4140d282431306 0x67c02e80a502ce 0x6bc49d401180a6)))) (q (q (q (w 0x4402e824312c2 0x1dc428640118036 0x14e37f8c148037 0xf2a02ec1251ead) (w 0x1bd446b408d8ce6 0xff443d84070622 0x2e7204ec00d0802 0x1e403940a589b6)) (q (w 0x1e61c7803a80e7 0xea05cc1cd1c5d 0x42411a40cd81da 0x416568803a81db) (w 0xea084c0831b7d 0x187442a415d9e42 0x63e266859e82cf 0x13d2059c4bd0165))) (q (q (w 0x19543ce41a5899a 0x6ce46c803a835f 0x1b320dac0831aed 0x13340a541b9897a) (w 0x78610483d08297 0x1a820f1c657175d 0x18ac13c41ef8caa 0x86e38c84ca8413)) (q (w 0x154a086c5630219 0x12ec070421f8dbe 0x8d6266836081c3 0x1292106c7630419) (w 0x97c05342418e32 0x97e30c845c814f 0x239423f84bb04f5 0x9ce01d872b095e)))))) (q (q (q (q (q (w 0x140c2b787371cbd 0xc400485db0e32 0x216c44b8833044e 0x261c0dc85df086e) (w 0x12f46c88857158a 0xebc01d861d08fe 0x6e632680308013 0xc2113c2bf0061)) (q (w 0x7d401842798582 0x7ce0f9803083eb 0xc213dc64b0061 0x18fc01842818c92) (w 0xb063218030857f 0xc2162c2c50061 0xae401842bb8576 0x1fe03f80308573))) (q (q (w 0xc203ec07d0061 0x1d4018407b80f6 0x7e60fc803080eb 0xc211bc2370061) (w 0x844018420f841e 0x85e10b80308423 0xc210ac2150061 0x7f401841f783ee)) (q (w 0x8c6118803083fb 0xc2109c2130061 0x8e4018423b8476 0xc611f80308473) (w 0x1efa11fc713094d 0x2741f442d789d2 0x2dec76c409d90f6 0x220a197c5db0322)))) (q (q (q (w 0x17b21b0c70f0a56 0x18b437086e30c8e 0xdc62678433075e 0xb9c0f281fb10ca) (w 0x100419883d501fa 0x1cd4006840707fa 0x128443788ab013a 0xee65cb8492871f)) (q (w 0x10cc1d7862d0dc6 0x21bc45584cf071e 0xfac432809d0942 0x13a41b08430871f) (w 0x1284437838f031a 0x100420383fd013a 0xd861f58865001a 0x147c45582d70319))) (q (q (w 0x274250886f06c2 0x34200840707fa 0xb84729418d8632 0x147c58a85d71d1e) (w 0xc440c642d7875e 0x6e427887f6831b 0x16fc069847085c3 0xb1403f81c9027e)) (q (w 0x239458f82ef1c4a 0x133428f833f045a 0x21fc12489670486 0x227c3948767099a) (w 0x21bc28f81b90802 0x3420383fd0df2 0x2d6c17088ab0106 0x92604e8509031a))))) (q (q (q (q (w 0x15842ad81a509bd 0xb5c422882f1126 0x1bdc43282430c3a 0x13ac44183c900f2) (w 0x21bc28f82490972 0xe6c17088ab0df2 0x227c04e85090726 0xc340c68b5b0106)) (q (w 0x2760c68b5b0486 0x18320c6c24316b5 0x142434f800d074e 0x2745f141a590fe) (w 0x142416081a48493 0xb5e0dc8728834b 0x8620c6c2490319 0x90210cc18d013a))) (q (q (w 0xc6c0e342418792 0x258432e8cd886c3 0x9e415d8254871f 0x70c2cd829e8727) (w 0xe6e28f8ea6853f 0x120a11bc23705f5 0x14ea1d3c52d075e 0x1d8c54b43cb8b0a)) (q (w 0x30c02880be87a3 0x2fe10a82fa80a3 0x8621eac0770431 0x1fc09e43d981e2) (w 0x4e400383d887b7 0x3421ecc8e9027a 0xe4c36b415582aa 0xa740d282c102aa)))) (q (q (q (w 0x290a0d2c7450d3e 0x100626983fd8942 0x2812204c5970965 0x3f417f841f85f6) (w 0xf7c79480770276 0x108e0418409096a 0x12d41efccb907bd 0x108c4a1842b8106)) (q (w 0x39cc21544098812 0x29c425c84088847 0x91453844098802 0x10244978401048b) (w 0x10c637c8a708813 0x12f421bc6f91485 0x29c42048a550873 0x30b40b544018802))) (q (q (w 0x45453844098342 0x1284218443b8632 0x2f623980bc8863 0x29bc225c1b91c6d) (w 0x29a45338a7309aa 0x12e404186f70dea 0x290c20089550876 0x29c2200c54b0862)) (q (w 0x10c4521824309a6 0x3cc10988aa8877 0x10ea22ec2fb0202 0x8146d444018802) (w 0x2b741ae8a490ab2 0xbea1aec68b16f2 0x117409d443b8426 0x3bfc18883190972)))))))) (q (q (q (q (q (q (w 0xb5e3b682d688bb 0x16fa224c4491e51 0xb2c1c988431c2a 0x18744c343218642) (w 0x23b4562884105a6 0x155c1908c810e96 0x290c247848d0916 0x207c53781b90df2)) (q (w 0x268c50f85db0cc6 0x29c40418a690e26 0x106c19f830d08ba 0x100453a872b18ba) (w 0xb4c33785ee8837 0x122c19088bf1902 0x13f4294848f091a 0x2b7444486070e9a))) (q (q (w 0x287c20d88db11c2 0x1cac2ed87131346 0x29bc0dc86f91486 0x29d437b8a6705fa) (w 0xcfc0418a690802 0xb4e22e8a71061a 0xb543098bcd059d 0x15b445f89770596)) (q (w 0x12cc52a847f0aee 0x2b74303874d0ab2 0x176c38989a3143e 0x299c37c8a430e56) (w 0x100453a84b90dee 0x281419f808314d2 0xb4c11642cb85fe 0x100453a82cb11b6)))) (q (q (q (w 0x314c19f845d14e2 0x29ca165c2ff140a 0x117453882cb0dea 0x4040fc82e68597) (w 0x29c41658242859f 0xc6c53842cb88ba 0xc3c165892f0486 0x1a165c2cb125e)) (q (w 0x1f2169c2cb0972 0x29c41bc818d022a 0x10c452182cb09a6 0x135c12242cb85a6) (w 0x10c452182cb125e 0x295421c85a48597 0x7fc52142cb8596 0x17c17d86f9040a))) (q (q (w 0x29a430e83c90596 0x6e411e41ff8106 0x644304820514de 0x21244278b791116) (w 0x34c7058f0b03ca 0xec23f83af0276 0x7fc0418a690596 0x20f421b86f714ce)) (q (w 0x16fc148823c85a7 0x299c17f83ea8523 0x20c534811d0012 0x47616984ef1486) (w 0x3d3a16ac1a10365 0x2de458d43218fbe 0x3b64705888501d6 0x18742ed81e503e6))))) (q (q (q (q (w 0x10c613c85be8837 0x2de464344378372 0x2214294894f0fc6 0x198c304820302ce) (w 0x45c20d843714de 0x7fc00483af0236 0x34ac37b8a670c3a 0x474502811314ea)) (q (w 0x29ac4d18a1f12ee 0x29a41e487190596 0x290c23f803b0106 0x182220dc2d309de) (w 0x299c1d7819116f6 0x1dc21b8a6f0dee 0x20c53482050442 0xb4c2778a430076))) (q (q (w 0x9e411d4221848e 0xac3d144398372 0x36342808653067e 0x23fc34782750aae) (w 0x20c475085a10646 0x2b2445d863d17ea 0x20b46018b15159a 0xad423283f3105e)) (q (w 0x1fc455890b018a 0x29ac50f805f00ee 0x11fc1e481250596 0x29a4311841b02fe) (w 0x13bc521803b0106 0xebc0d5402b85a6 0x89c533890b018b 0xac11e823904f6)))) (q (q (q (w 0x2814110843914de 0x20c53487451626 0xb4c2778a430076 0x194c4aa402b8836) (w 0xbfc2e3844311b6 0x8841b4843914de 0x20c53489a3140a 0xac53a872b048e)) (q (w 0xb4c2778a430076 0x7e311801e8443 0x29bc21b81ff12dd 0x81417c835f003e) (w 0xac53a822105f6 0x20c53483c90e32 0xb4c2778a430076 0xac309883c8057))) (q (q (w 0x632015c9a30836 0x66c0a781510146 0x104447f40a38332 0x1cb41f685e71812) (w 0x300c5b88bf50e56 0xbc45648b79117e 0x3b641978885111a 0x176c30e8009075e)) (q (w 0x287c17f81fb14ce 0xf2438c82cb14d6 0xec23f808314d2 0x5fc16984ef1486) (w 0x54601581e50836 0x7dc0658e0b14cd 0x107c118861303e6 0xac0f28151140a)))))) (q (q (q (w 0xb2c4d1841b02fe 0x290c23f808314d2 0xc82015c2d309de 0x1243c1811d16f2) (w 0xcbc06d80cb110a 0x18740048e0b1db2 0x7e40fe8a670bb6 0x1c641658a1f03ca)) (q (w 0x11fc0418a690792 0x7416984ef1486 0x59a024c02b00fa 0x80c08d811702ea) (w 0x1bdc53380090cc6 0x29d4695843714de 0x29ac4d18a1f0226 0x29a41e487190596))) (q (q (w 0x7423f803b0106 0x145c22b88fe82a3 0x80c0b38c4d0a52 0x29ac50f822f0cc6) (w 0xec23f83c90596 0x5d61d7861d0bb6 0x25ba0c6c4370c25 0x25dc0c68a6f02ea)) (q (w 0x20c53489a302a2 0x1f416984ef1486 0x299a0a8c0490056 0x6e413d8a6f02ea) (w 0x544502811d0522 0xac005807d0092 0x29a416984ef1486 0xae08a800b8106)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126035128889805807987367988),(1,548888),(2,972895729294254239),(3,118761685328007),(4,463926292795531286),(5,9187487439142970384424),(6,163),(7,119860593524869),(8,12281348129),(9,12101532537847909294150),(10,119860593524871),(11,2150173131189928875084353894891550),(12,119860593524883),(13,1139543211977056444),(15,314474553264290111768981127206),(16,5172628524015820398903995317010484),(17,9445881515601102069975),(21,1121519462786007127),(22,940940819941250607205258559565),(23,15436669071),(24,1044931881714384936),(25,1245305),(26,117658012811350),(27,106393404662938809777315872),(28,66527433515093),(29,8322211925),(32,1121512867729973332),(33,29962043701684232309417782947447225279153581883396),(34,572010483016966175),(35,572019281996030039),(37,555403963680349886941672969790262272868396),(38,262464748901864310168371920935),(39,138548733771828),(40,7674638256168252833927),(41,139102583701558),(42,69520577224711166858862737),(43,18777455066105684417001626940752650272),(45,1148518520762646556),(46,12214804505),(50,1531277205459083332),(51,1135023664799686749),(52,9335137992517187469517),(53,38387896309796549945917471),(55,108203214755541697383768111),(56,76775940143999494851846229),(57,123155504037921),(58,79723788034088),(59,84121834545192),(60,572010484829167686),(61,79723788017704),(62,84121834528808),(63,84122371432488),(64,1843241),(65,2040039),(70,114852564986307396525064224),(72,72846082657519208192385181),(74,1585320401457315857),(78,84122438516868),(79,53199193144132843315757192),(81,4503165401215386987793049950650488),(82,116558433886297),(83,2211045120312826832450082897870897),(87,9408956492909435781240),(88,206716307046487),(89,4612194980717128245333),(90,11806425148020893155345),(91,309514329519480530407497400349),(92,86321931624581),(94,72845344589564887233036424),(95,15503646760),(98,4612194981816908292113),(100,614086269532584511198471266353),(101,46246430547039911959314453),(102,4685909891720541372436),(103,138552828133500),(107,31133566534279337672474644),(110,954848893110493205),(111,102763306790159455309414420),(112,314474552784629726558865236000),(114,163420175329391131706479656964),(118,8043753310768690602117),(119,25388475337673277540712452),(121,84122639949876),(123,86321663205428),(124,117108659953811),(125,37782510914157413711216669),(126,86321931657268),(128,84122639835188),(130,549486988999696413),(131,86321663090740),(132,9445881520549575508174),(133,954848892909838389),(134,1062190941012775680964485652501),(137,314474553264177512983009214495),(143,841840031871594703842410348564),(144,716156463324733575),(145,1121515609998917656),(147,1531277205459083284),(148,1878069770264928316),(149,126458199482487),(150,257522661590296903729451401248),(151,38388006967746293205008432),(155,8486475169634144428180),(164,1135030266232471759),(165,4612140935321771155488),(166,116558433779765),(169,9150598488138068394000),(170,102814874501267),(171,120407060545683),(172,999920078253678749),(173,1148536666665394383),(174,12986944728738264948768),(176,74960116142588407275249749),(179,3984960646214528458837),(180,2576145825246059586599376893771807),(183,9150598488138068492316),(184,4649875533854591027643909413584288548414406700),(185,309520676712101926535529283616),(189,4685909891720541560860),(192,314470925933343354736590716945),(193,9408839379524223492253),(194,126035202730826948493983789),(195,117655797940277),(196,708140088780875086135868735505),(197,1022593785491975957959062380614),(199,1585320400853245984),(200,1612345298226176038),(201,1148554255092613173),(202,8486515701484524347494),(203,10201538584),(206,2576145826757548943048334918565950),(209,12987079838376689074255),(210,2843673084231277882353128968078239608851169320),(211,299617156988173246438335774752),(213,4612194981816908152849),(215,33853944789819433645621292),(217,31133049971380634243031069),(218,9408974511706595901630),(220,136905372803112),(221,115457101809206639527968799),(227,138546787024920),(235,15089819494550180372486),(236,954848891298914397),(237,9445872508950931800237),(238,38387896287281850947977286),(239,139098422280216),(240,257522661627172376928806428679),(241,277332120254960645426268094510),(243,1121512867729408024),(244,138555176222816),(247,277331515718263861816842534956),(248,10773348923201055662084),(249,95118829191208),(250,95118829854760),(251,125905692565544),(252,90718635196456),(253,125905154768936),(256,34156139369260889183813649),(257,37783101282031965873807442),(259,8458299659200478544801664596746300),(260,15385147569556373020732),(261,136904298946775),(262,631425893486037195491114459298),(263,100617059360808),(264,127005338427432),(265,100616522227752),(266,127005875298344),(267,127004801294376),(268,9798992004),(269,1022572628441514911766288195663),(270,1720444884832075831),(271,886442145340542829720847048774),(273,2393579378198835621291326383063071),(274,139654620700759),(275,97318390079528),(278,1711437685778513980),(280,91820295004200),(281,4685981958111276761175),(282,34155881083317010591031378),(283,128105386680360),(284,792724804889280552),(285,1044931881714614312),(286,1044926384022028328),(287,63473212974265539158703144723340951583),(288,8377363106487111451338147499524136),(289,2039860),(290,123153356161049),(292,80273342496821),(294,122060220833945),(295,16979525732),(296,32154452287398636290799854303080767508897197293600),(297,123709958054041),(298,102266259734690),(301,14020088501504192159789),(302,20771662180297450013018200686637498397),(303,6752080356857432825957),(304,309519165702387848390252077085),(306,16711123040),(307,34897343887485756683050349024509348589261533388820),(308,1207024624592855044),(309,13577312604388730871825),(311,692765815737377156928549031526933116467188849493013626896),(313,4685909891720541544477),(314,37783470270965980770877486),(316,132503030833192),(317,136904835899432),(318,1148543261586784286),(320,132506789388328),(321,1744948),(322,14093884496544902029359),(323,30528956027997584028368913),(324,2576175538829649066693219771236405),(326,8458074321168365901035524510482484),(329,105016045478050),(330,31435871776156540689760287),(331,38388006855147505152417817),(332,38388006850629059836379167),(333,29319698135461683722952724),(334,127008090284167),(335,631421964071191470239590359193),(339,487303126885849985666127102890797844348972),(341,521333357602486625273169214227205371437105),(342,38388006967745193089630293),(343,2576145823432560149684795973550112),(345,116556286443604),(348,97318524297256),(349,132503030849576),(350,314470019017617731374748778528),(351,128108608659496),(352,132506789404712),(354,132503030603816),(355,3992003550497998492198021622131641697513717804),(356,14647097636781151133702),(357,15033172057),(358,4612194980717128253469),(359,846760851511083048),(360,860291444220592181),(362,3800421139084550070301),(363,1139547611097399336),(364,136901412290614),(368,1121528813467148328),(370,126454038577205),(371,103365100077108),(375,1585320401323098129),(377,65289926922153753148399701),(382,38388006967746293205024828),(384,136903559970902),(385,7464813136390581461053062255345711),(386,954863734370238488),(389,38388006967746293205286972),(393,1148557009375387855),(398,38388006967745192753856543),(402,262462330902642123870004674578),(403,126035017979635242799374362),(405,963870386016665653),(407,31435871794170939534786596),(410,4169401056556021424148),(412,1531277205324841037),(420,14020088508101261893661),(421,851275997957562420),(422,1139514621251829812),(424,103915459944500),(425,29319845722928921511911455),(426,1139500876215558196),(428,1013396238089912372),(429,126456051843125),(430,8377170021391626054008298485383271),(432,138546787590196),(434,37783101291044113199169589),(437,4169459613248996679725),(440,309521583554067613893739839524),(441,37783101291044113199333461),(442,14093884489946221633567),(444,136903627317395),(445,1148522919883980959),(449,1531271707766267924),(450,9445881505702544326814),(451,314474553079800153585719427120),(454,13245334270803194994789),(455,386601978054487695099226113023435073650719),(457,1085469776657268776),(459,54504919637412299927881261193955508294),(461,14020088505352818696245),(462,136903426236500),(463,10883889788148015767558),(464,32039670540121858879045636),(465,292183169117072673797705351199),(466,125358554259588),(467,2535568626940816239302622966947860),(470,14362550358),(475,124825649622829122424791054),(476,2535600813381431772273355054940220),(477,9445881516151260446895),(478,71335183677954199131553924),(479,117111680180356),(480,5192923328738667914020240177209492),(485,9150598493086072537208),(488,77078356138414129341022365),(489,1878054376632369229),(490,689131016531509288),(492,972895727750717593),(493,972865490711093288),(494,130568600618777928190623764),(495,126457663250615),(497,136905372737751),(498,309511609325593316669022961676),(499,95118292983860),(500,2072628),(501,1876020),(506,87421711704116),(507,13208364209916567371863),(508,15053020595190753755202),(509,8458230301613315836432163663282228),(510,123153423269972),(512,140202765713497),(513,8322187316),(514,8523350610944776216669),(515,986377388634980484),(516,3166850113202627131669033295454389267786342420),(517,100066161762334),(519,136354877808745),(521,84672664199220),(523,1035946126090641542),(529,136903694934199),(532,972865490711109684),(533,1121515068901146807),(535,21103786620225480697445307646606786604),(536,8892375573760316604456),(537,37783396506503287298236468),(538,5152346127108546462809597175119896),(541,12282028072),(542,86871888371745),(543,124825649582289029129879566),(545,6420205617060791918644),(546,37783396506503286492659741),(547,7637744768020833730696),(548,126458804101287),(549,1148554810352140328),(550,77077507326918577893941272),(551,1117024664285020265),(552,12986944725439192760351),(559,1612349146651205719),(564,77380144830940816575168676),(565,314474552489441284032781615133),(572,103364025548837),(573,995397782834741403),(577,20771378191899166632398626289141383188),(578,4612122919274195607581),(584,9297978754047796494389),(587,136354744156260),(588,136899398893592),(592,1745017),(597,13134550210374361554989),(598,2576168112700828914875934930763838),(607,8322482228),(612,87971198992405),(618,37783101291044112729284637),(622,4612194981816908390485),(623,59485508672314747789346716269643661378),(624,4612235510914550005789),(637,954848891298807869),(639,54504311113123151871345682441579069479),(643,136354877857879),(644,131951194325124),(647,846825948167763167173963087894),(650,123155772538913),(652,1013398437112283152),(658,12986944725439058542621),(664,1013428674085724308),(665,136905304703060),(667,1139528367697231896),(670,139104328024176),(672,1139547059529613432),(673,2072631),(676,74962108724252676436459620),(679,77380587431177754084917405),(682,1876089),(683,1711436583985127484),(695,1603340847884836949),(698,1121520012944941192),(701,99135754595086069412782148),(702,77078356138405333248000157),(703,16644243480),(709,9298113876332685008950),(710,9298199461219823001693),(713,7822239228153448603702),(714,1144053407936053374),(718,7896161326732369723446),(722,136354474958935),(723,16644751446),(727,123709488275615),(730,15385147569556373119061),(731,115154538245350163896639569),(734,14647106643980540108804),(735,1044931881580167208),(736,5152296604063119091674465165836348),(737,13872496543863264813144),(739,15237582624166085582910),(740,30528956027997583424258065),(741,38388006855146405640773652),(742,1008889885388103765),(747,126034354072506568855429156),(755,7261914762440218286556985621602372),(764,7281642569768113944765577919234101),(771,14093884498194169970750),(772,13134644792563942072388),(773,309517654545131346151762182204),(775,1071984270166900942),(788,15100485737),(797,123703179010133),(812,7181353014),(814,9150287705672744869909),(826,13429788191944442740780),(827,15975389308679251820561),(835,633901471333153050184327233708),(841,1035949974515990675),(845,13503521126143398363182),(846,13503584177088541343790),(853,124825428261901888117202982),(855,12618144960200965816407),(858,972863841443651720),(861,14020097521898996146268),(864,139103657705574),(868,9408825870374541697177),(869,1531279404482338836),(872,126034354072504369630445588),(885,309512818362206001125912772628),(889,15790962431127678763058),(904,76170812710020874381303895),(942,9445881505701805949087),(944,279808000370424893023302664236),(951,77077876473537962840424607),(959,1751936540138848260),(961,1769950938648330244),(963,1787965337157812228),(964,124824173590529663033212935),(965,1823994134176776196),(966,140202431144134),(968,9924825742699498405954),(969,126035128795223068785541180),(972,3547423),(973,3547445),(977,15717068780756244143063044),(980,3547409),(982,8191345248066774179987),(985,13245311748955760640050),(986,1085495069048692902),(987,9150598491985956544632),(988,139104864895060),(989,123155503644725),(996,3547421),(997,309521885785499997353873653820),(1000,1720444885033213983),(1001,3350817),(1003,3219749),(1004,3252517),(1006,3350821),(1008,3252519),(1011,1499311),(1013,38388006967746293205024816),(1014,1783483730447679532),(1015,14352044320389790793794),(1016,1819524075560099884),(1017,1842030525603495980),(1018,14093884498193834369086),(1019,1121528813937500376),(1023,14942340130748496445506),(1026,12986944727638753320991),(1027,13208413748962578186278),(1031,3252537),(1038,14093884496543895789647),(1040,3547457),(1041,119687567288493311217205314),(1044,11990861078954968186946),(1049,3481929),(1050,4685981958110874042435),(1056,15385134061506068627506),(1058,31133566534280437654282325),(1059,13503521126143398363185),(1061,102763306749625409194074141),(1062,309519165997544756919495245870),(1064,1135007172124975158),(1071,1855545176266440721),(1076,1657456611449176161),(1078,860288145685758111),(1084,1135033560404377661),(1091,1032474637598514425730978979908),(1092,3449189),(1093,3481957),(1095,1148544361098428446),(1096,139648178307125),(1099,3481959),(1100,720660062952104071),(1104,972864941223780488),(1115,3481969),(1123,138548934582325),(1126,140202833805527),(1127,34155954870293305429254226),(1131,1117012568181407864),(1135,136351656640537),(1140,118757994471557),(1141,1657393389933207569),(1159,117661972242521),(1166,15053034108739421585474),(1171,13208440776058035019846),(1179,37783101291044113199308853),(1213,16979255381),(1215,208915598762037),(1219,13134550211474074664996),(1225,9371981942711529709673),(1227,1144039658134085701),(1230,77078319244940828349309135),(1232,56826413324834500674486412),(1236,500916249433740747871160036878566971506754),(1237,136349643374645),(1238,14429184071),(1239,139650191056927),(1240,8855464076159304409142),(1241,136351656640565),(1247,38386973864499874327928857),(1248,1026920778719633462),(1252,1026937271394050132),(1253,119989688008876135176118293),(1254,8486529217774857560160),(1257,131951596798005),(1259,126459139006569),(1278,1491011),(1291,34155954870289453111566358),(1292,77380144799411771899838671),(1301,17114259628),(1311,12544240884268098887705),(1347,12987016787982040137816),(1367,12618036870511575359570),(1369,1008923978503233625),(1371,16644489257),(1374,14093884498194169839678),(1378,3416421),(1379,279807698323500494243930701892),(1380,3383639),(1381,1860087258330996823),(1382,3416445),(1383,3121505),(1388,8486204919017993150497),(1390,3383679),(1392,4686035995259021262879),(1393,3121521),(1402,8117540287063730061444),(1403,126457864577158),(1404,123157516910645),(1406,3137889),(1407,314470019017617729175188652064),(1411,1148536116774953113),(1414,140200014823583),(1415,15237582618667520811039),(1416,1148549858656649246),(1417,17114259615),(1418,3416405),(1423,3514721),(1424,240188780625111996147993804832),(1426,3449173),(1427,124828343131208805505704039),(1429,85771571437601),(1432,15503646841),(1437,8191070527389791625358),(1443,16979525716),(1445,15200554017583478210592),(1446,262470492037476332793191841836),(1449,15348127969073642995744),(1450,106390084249006641569767455),(1455,9445872508949925167261),(1457,2924885),(1458,140204444491991),(1459,1035946675980722310),(1461,140202833797273),(1463,240188176162224716727684694036),(1464,3514709),(1467,10846928735012546469897),(1468,3383655),(1475,77380144848943670346965168),(1478,14020097521897922011165),(1480,125732897434903800833507376),(1481,1135023662652203097),(1483,103065538353158300222816316),(1484,1139534415481471191),(1485,954863183070961718),(1489,118757524570133),(1490,116560447045685),(1494,86871619936289),(1498,2576168111189302633407583976308806),(1499,3449161),(1500,257520848090868998546137546760),(1502,257520848090868998546271764488),(1503,15532626932808569896968),(1505,257520848017082022251299340296),(1507,309521885637926044763861516320),(1508,3579060210201847570461),(1511,99136086636479396654481476),(1512,34155954847771458531885124),(1513,1139531116677685405),(1515,1139514621251829917),(1517,2576168112700238546999185020272672),(1524,309517654397557393561750044704),(1525,34155881083315910609518624),(1526,2393564522011669832017055712854048),(1534,108203214782563847118676038),(1536,14020088513050473570349),(1540,12544240884268300673106),(1542,3121493),(1548,14093884496544566927454),(1549,136903425425449),(1552,1026920776303419446),(1554,12544457057050414456900),(1557,572025878662783007),(1559,307042983687519092713074475045),(1560,240188780772721990180415242260),(1562,14610298737421724516418),(1563,1711436584052219964),(1564,2292184663456931934276724996833312),(1565,14362288214),(1570,99136086627472197265522758),(1574,267426484283635823773445832772),(1577,1499199),(1578,106389051204313617334009887),(1580,262474421304676029165612883972),(1582,1711436586065690677),(1584,14497275999),(1585,62870636653085369849487502),(1587,240188780625143531241661005846),(1589,1711436584522055740),(1590,87421711712403),(1593,4868332964280174423327107244474504),(1594,37783433377473435774976036),(1595,977398225181523992),(1597,139650795937950),(1599,120411020517535),(1600,314470321470415540720478142508),(1602,9371806272641328906387),(1606,139650191573045),(1610,972864941223780500),(1611,1607853794636169276),(1614,299617156656100325165124681757),(1615,75264524615086170844102863),(1621,314474552489432276835808804896),(1622,2941269),(1627,14056991010046415265854),(1628,13356163207),(1630,2576175540340474259280834415018016),(1633,314472436869243447634991497248),(1635,309517654471344368206515503124),(1636,3800443658184345960468),(1642,12544222869320035377220),(1650,2535603290470878943056945564057636),(1651,1499175),(1654,1153061706769293471),(1656,37783396443447944108728380),(1660,38388007003775639510253630),(1666,1035945576267300947),(1667,1080981565830127687),(1672,108203214782563847118823462),(1675,108203214782563847118708774),(1677,62870636594538024132477063),(1679,1144019321397559454),(1680,9150589481488032718968),(1685,140200014872738),(1688,12282282047),(1695,14020097521898996146236),(1697,1711436584052031547),(1699,307042983687519092713074475052),(1700,1134976383651856414),(1703,1153061707239055519),(1705,208915598639163),(1707,108203214755541699464142895),(1710,13134568226422474448964),(1718,299617156656100325165124681760),(1719,8228216230858358964254),(1733,9445881505702342918306),(1735,9335169515514481582200),(1736,12618036865563303231510),(1738,107598567378292548068548676),(1740,1153061708514517214),(1743,122408425186410819356295234),(1744,119688342092277903713206338),(1751,14899929159),(1754,8458074323888559693652228924153924),(1760,2576175540340953888138649257287712),(1763,1148557009375060127),(1764,53198639737299335484866695),(1768,13134644787616005505101),(1771,36574359983904018034589727),(1774,72845344589573134576918664),(1779,2535600813381616266739538607964192),(1784,314474553079800153585719410768),(1790,119688268305299409180672066),(1792,1693419988264484949),(1797,31133566493743092534116372),(1806,309519165813126866775161995317),(1807,2393564522011669832017055712542742),(1812,314474553264218049226603929629),(1813,309514329740854972839673200669),(1817,9150292209824074612856),(1818,972864940955279496),(1820,972864940955279495),(1821,13208400243661388660815),(1824,250093207781369743351488970772),(1830,12986944725439730024479),(1833,12544240887017348177940),(1834,314474552895283167754157989920),(1837,37783101264009319147634713),(1844,14315015698960621871108),(1845,1711437685778513949),(1846,257520848017082015651813531656),(1847,12215058485),(1849,14497276111),(1850,1148554808607285455),(1851,136904298913951),(1854,12986944728738600517663),(1856,118757524570145),(1859,1720444885033271351),(1863,126035128817741066922393660),(1872,1657386792662138897),(1873,131956831363177),(1875,1711436585126035509),(1882,1013428673951506580),(1883,9445746363622755115089),(1884,12986944728738331615249),(1885,74961665921338909939409044),(1888,716156463324733576),(1889,140202833797318),(1893,13577312602188096593959),(1896,725163659088871452),(1900,13134550210374361849892),(1910,139104327958612),(1919,123157517115488),(1924,10773132750418941878293),(1925,12544240882069076066324),(1927,7221260807318735326679160785797124),(1929,1842030525804879918),(1933,1720444884563640379),(1939,118761685573767),(1947,15385039471619571621970),(1959,59488916131983744046680402108340305943),(1963,12215058553),(1967,725163654659670032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac538803907f9 0x1242aa89cc8093 0x1260158a710bea 0x29a208ac2831485) (w 0x452024c049017e 0xfac533862f0072 0xc540158a710092 0x3bfc0158a710092)) (q (w 0x4d2015c02b14e2 0xafc308404980fe 0xc6c1224115842a 0x372208ec02b125e) (w 0xa4c11d415180ea 0x1a5c303417585ee 0x7ac2f5418d86da 0xd143378c970cde))) (q (q (w 0x66e2208b868333 0x14fc5e981590709 0x179c61741598b22 0x7f62ed856f130e) (w 0x7fe25a84490965 0x1ed2099c13305f6 0x862110c2c10422 0x3e00780150032)) (q (w 0x362a00ac5851431 0x1e44134401983b6 0x5ac0b68147004e 0xa040fd85f283b7) (w 0x252c2308c9c845f 0x28145cd8a0f0b26 0x1dc03e82488477 0x9c413b85be848b)))) (q (q (q (w 0x9a626c8400848f 0x1df4138c31107d1 0xac52a42778e3e 0x35bc3ae84428523) (w 0x67c0d681fb12da 0x1c346b68a070476 0x28242c584dd08c2 0x9a43a28a01141e)) (q (w 0x13c13b8ea3001a 0x16fa11dc31104e2 0x86403e82cf04da 0x110c327815f0826) (w 0x10ec12581f307d6 0x345898d2b0fce 0x9b411d8a0484db 0xc4413b871f0046))) (q (q (w 0x280401c8a028047 0x147c0d38a5e8477 0x375c4b941a78072 0xa440d38a4d1482) (w 0x4ac11d8b130022 0xc44138804f0046 0x8e0198ea304d2 0x8a095c68d076d)) (q (w 0x8bc53b40238612 0x1cf43a0821f0cc2 0x23241f08acd16f2 0x15647008d6d1196) (w 0x124c1d48c091bce 0x69e28f8b9719e2 0x69c38682f91411 0x69e188835f0716))))) (q (q (q (q (w 0x7ec162807f0b7d 0x7ee50389030502 0xf0c1a1806f0731 0x12dc53b89570fe6) (w 0x7cc22183eb0096 0x7ec69587e704ae 0x2c7c6a985ad0ab2 0x11544108acd16f2)) (q (w 0x2324469846308b6 0x10cc6b688d51196 0xc00686b31c02 0x69c28f8659024a) (w 0xe461d83e9009e 0x1f2c53b404b8622 0x7cc22183eb10f2 0x1c345048d2b0fce))) (q (q (w 0x3402586df0dc6 0xc441f4804f0a3e 0x1be66a81fc8097 0x12e01182690095) (w 0x28240fd870d0865 0xc441f4844d009e 0x8c02581bf024a 0x8c2aa89d68047)) (q (w 0xda011c0330612 0x814221880703b2 0x4417d8a4503e6 0x266c1f58d2b0fce) (w 0x12e1848a00806f 0x2de458f8311006e 0x294439088c911a6 0x1894386826904e2)))) (q (q (q (w 0x291201bc023148e 0x12c0d3c3eb1596 0x290439088c90622 0x18943868269006e) (w 0x8e0198023148e 0x7cc222844312a9 0xfac69587e714ce 0xfa40278eff1346)) (q (w 0xcc534870d0622 0x1dba011c0231486 0x2dac01940378b1e 0x8c31d8c3b009f) (w 0xde0e5803683b3 0x8a0fdc2051a2d 0x284007402396d6 0x8e01180328143))) (q (q (w 0x2c44648311034d 0xc2452086251402 0x8e0ec8a470046 0x62058c67b0779) (w 0x15f400785910a7e 0x663b1831307a2 0x10c20d3c4cf0801 0xed46ca41d983e6)) (q (w 0x30d4334874083fb 0x37a10fcdfd0aae 0x147c58a8acd186e 0x8be184859c81bf) (w 0x111c13f842508ed 0x24ba134c08b0186 0x91409e426d8522 0x162c67883b884e3)))))) (q (q (q (q (q (w 0x1cd44e08a051842 0x9fe237800e84ef 0xa063b585871b31 0xa4649c82f31261) (w 0x21441b880fd08f1 0xfac13b8a070662 0x69c05f8a050b16 0x8c18883e906c2)) (q (w 0xc20d3c3090066 0x9de16082bb0422 0x69a11dc9c10475 0x69c31d8c3b009e) (w 0x12c05f8022809f 0x1ffa011c319009e 0x13e62a818f08a2 0x3a3c6a98419035d))) (q (q (w 0xcfc566851f0736 0x69e19b8d42831f 0x14220d7c4a10045 0x272149c07500f6) (w 0x109c0d2409d8206 0x3b407f849d0842 0x165c2c8800f0a9a 0x12da081c00d09ca)) (q (w 0x36bc1f941a587ae 0x28406042d380be 0xb14050c1c51bba 0x11b400740c180fe) (w 0x2861628ddd0142 0x5de0bb814f0489 0xbc664083751699 0x9a218ac6f51421)))) (q (q (q (w 0x1b4448a81e5039a 0x21cc02f82a1056a 0x15a42288bb91642 0xebc23084cd0b46) (w 0xffc23b4321835a 0x30c22380f102c6 0x22c03f817d02f2 0xa8415a8915039a)) (q (w 0x10c62240c38496 0x1b445db8f0b03da 0xe6440c881b162a 0xebc23084cd0642) (w 0x26b42d84043835a 0x13344178873188a 0xb6c368416388c2 0xc3c49d84cd0086))) (q (q (w 0x5e605f8a8a8087 0x2b1402182df130e 0x260c0d680c302c6 0xd7c1c0893b075e) (w 0x1bf417c86f514fe 0x14442d18d2b06ae 0x10e006830f0a3a 0x14f2061c6f51551)) (q (w 0x196418a80c30086 0x13ac2114043893e 0x2a9c509893d0187 0x10e28f830f0086) (w 0x289a0b1c2151619 0x159c15741ed906a 0x235c0d28e328543 0x1bf42a783c11a42))))) (q (q (q (q (w 0xbe41be837717ae 0x10ba157cbd30386 0x3415742a18542 0xdbc1508afe855f) (w 0x1140d6833b0666 0x1dec15789830ad6 0x144423086f51276 0x196428e85130b46)) (q (w 0x10c3a284cd093e 0x14f4187800305d2 0x9c61bc82708087 0x224045837b0145) (w 0x1bd44d940a3801a 0x282021c0430543 0x2f4c05041c5838a 0x6b448a898300fe))) (q (q (w 0x2bfa18ac19f037e 0xc862b384550d2a 0x84c71981770269 0xbe41be8bd705f6) (w 0x1b420bbc00d0386 0xbc4476824f05ba 0x11416d833b0666 0xc840bb89830ad6)) (q (w 0x24ec62980bf1516 0x2aa451a8a95061e 0x1bd426682a10032 0x1444289851d0086) (w 0xc5449d42a1801a 0x1bd415082f1837a 0x1a8c54540438086 0x2d7c30e8bd7041a)))) (q (q (q (w 0x56453f88d70cfa 0x185c37e87630626 0x30448a420d801a 0x5e2060c45308c6) (w 0x26cc12782a18c3a 0x1bd43dc86f50086 0xc561828ba48087 0x2d1a191c6231265)) (q (w 0x1bd402189610a42 0x105c65c84b48087 0x24ec17f8a11066f 0xd1624f8a4f18ee) (w 0x24ec63b81030965 0x293c4b08345093e 0x147c2938aa9061e 0x4da081c043154e))) (q (q (w 0x24ec63b80ff0386 0x30ac4c1830f093e 0x3b46368218826f 0x3fc14e8e7318fe) (w 0xc3c24f893b18ee 0x40c6158983026e 0x147c527852712c2 0x1ad2076c043154e)) (q (w 0x22cc135891500fe 0x29fc2278663040e 0x24ec63b80ff0e06 0xc3c550833f093e) (w 0x149c4b080ed149e 0x3b60218aa70a3e 0xc14081c2ff0b15 0x3b437c851f061e))))))) (q (q (q (q (q (q (w 0x108c08141378086 0xc3c49e86f909d6 0x10e02180ed026e 0x10a076c7671a9d) (w 0x2e410c4043861a 0x32544c141038242 0x3b62cd80ec8243 0x1be409bc0411749)) (q (w 0x82e105827e84d7 0x42213fc4e70fed 0x1da42c385cf02b6 0x56e37c814c8213) (w 0x2be214ec0430f75 0x30e021829d0186 0xa7627381b90fed 0x246c498836f05f9))) (q (q (w 0xcfc4e986f7061e 0xa740418e7705ca 0x4262738108860b 0xc1614e83051122) (w 0xc3418281cf04e1 0x1bd40f480c309ce 0x82a061c0430a22 0x161c08485cf193e)) (q (w 0x255a084c4e70ed2 0xbfc4a586f704be 0x25644b2829d12be 0x42418682650a5a) (w 0x10c288815b0f76 0x9920adc0c30106 0x5a105c9550a5a 0xbf41858e3b06de)))) (q (q (q (w 0x255c38985db071a 0x25644ad896512be 0x231c29685170a52 0xb8437b86f503d2) (w 0x9ac1058109061a 0x30c0ad81250006 0x10c288849f0106 0xf62061c9ab002f)) (q (w 0x30c084c4e9039e 0x56e021801714e2 0x3a105cc7b05a1 0x1dc40348b99002a) (w 0x82c17c89b2802b 0x542c483cb0036 0xf6a00ac74509d2 0x6040bc401b83a6))) (q (q (w 0x2844040801b122a 0x2a84274833d05fe 0x260c1b781a10ab2 0x54034c2530b12) (w 0x30c0ad89610a22 0x56021801714e2 0x12d404080bf07bd 0xbfc508818189d2)) (q (w 0x30c0218a710b0a 0x293c061824d002e 0x258400a8aa70a5a 0x2aa200ac01702b6) (w 0x30c00a815b96d6 0x56021801714e2 0x5e0178af70175 0x12b2021c2b9013d))))) (q (q (q (q (w 0x293204fc7130d16 0x291a05dcaa30a3e 0x3902061ca8d0a3e 0x39a40b6420b88c2) (w 0x1f2422d84630fde 0x239c5e3855d0ace 0xd1c5c6872b08d6 0x956006825484bf)) (q (w 0xd2a135c00d17ad 0x341a64271801a 0xb460068406853b 0x110a182c00d10d9) (w 0x342a7434b801a 0xd5e0068d8a869b 0xe4a00cc00d0031 0x340ba4361801a))) (q (q (w 0x5d607a8244801b 0x13345b783af049d 0x6dc00a8b4701d2 0x93e5508a7108c2) (w 0x293a1b8c43b082d 0xbfc508837101f6 0x6dc4d5824f154e 0x29c4550846112c2)) (q (w 0x2fc50840fb861a 0xc3407d824f85fe 0x56c03489aa81f7 0x1a64b080fb1356) (w 0x38a207dc489168d 0x3c9c4b087131a62 0x31dc07d8aa70ab2 0x105c126849f024a)))) (q (q (q (w 0x2a2c17f8a111356 0x9e404780bc82b7 0xc3409e8a2b03aa 0x56c5548b07015e) (w 0x93425a800700b2 0x49424f8c77082e 0x26ac17f8a1100d2 0x9446ae400794e2)) (q (w 0x4b4445887308b6 0x7ac4278b1516de 0x35c72983af0c3a 0x1cd437e8a7f099a) (w 0x293c54586b3146a 0x9c12f40599552 0x2a9c1f286eb04c6 0x28d454a8aa900b2))) (q (q (w 0x133407481b7067a 0x11542bd408f949e 0x51c20e8d47015f 0x222c0b5816d1aba) (w 0x214c42787c91066 0x29fc72983af0c3a 0x1d8c67689830dfa 0x13343598a350e6a)) (q (w 0x2f6515825714e2 0x5ac3d385050fdd 0x118c01387c9010e 0x38ac1ee845b08aa) (w 0x2a9c05b83e50dd6 0x2a545158257017a 0x6dc545833d146a 0x23c52784cd01d2)))))) (q (q (q (q (q (w 0xbfc5088a71000e 0x1e00a896100d2 0x26ac2748e730301 0xdbc0a2823e804f) (w 0xbfc0138a1080d3 0x1e186824f000e 0x53c25b802f1675 0xbe1228134804f)) (q (w 0x34840d280271c66 0xddc157834d1b1e 0x1c0e182f906fa 0x32dc11640879356) (w 0x314c0438aa7067e 0x2a2c55080151366 0x5a2043c77b1552 0x21a047c1ad0ad6))) (q (q (w 0x2aa40478983061a 0x2a842308a8b002a 0x47c719408794e2 0x4d2047ca9501a6) (w 0x10b42cb808f05a6 0x293c25c8007002a 0x21cc58a89ab09ca 0x4aa05bc875176e)) (q (w 0x26623085690132 0x23c04985690255 0x21c405b8b1518e6 0x188c003801510e6) (w 0x12e45388aa108c2 0x1fc09a84e5149e 0x3c412240939356 0x26ca05bc13d0272)))) (q (q (q (w 0x1c4d5829f0702 0xf1c3718bfc817b 0x34c04784950d1a 0xeac33a40f18c46) (w 0xb7445180d716de 0x208405a8f1305b6 0x3a84347820110fa 0x16cc43b88b70c46)) (q (w 0x89c049411f88c2 0x24e4d58007039a 0x2a5400a8c53023d 0x95c5388aa11516) (w 0x234426411f9456 0x1a3c08f833f1aa6 0x245475082010132 0xbfc5088a2b0126))) (q (q (w 0x21c443b8acd116e 0x13942d98a4f10e6 0x26ac51a80150972 0x2a842308a8b0c46) (w 0x21c05e8983035a 0x4941a2408d94e2 0x3c409d40939356 0xf6458a8b790266)) (q (w 0x16cc508887310e2 0x23404984cd05fe 0x5405e8983035a 0x118454580071356) (w 0xc3453880871542 0x207457e81a2810f 0x4d430e82d2811b 0x363c0698a7f0b32))))) (q (q (q (q (w 0x28440bb80590dfa 0x16cc43a8bb705fe 0x541788bd30182 0x70c27284b91516) (w 0x91202cc9ab000e 0x23c2ac8135004e 0x314c56e8b25157a 0x23450888db11c2)) (q (w 0xcfc39582ff045a 0x540e18059154e 0x2a2c5548713000e 0x26ac2728a4f0972) (w 0x1a5c1e98b4c80b3 0xccc19086e910e6 0x330c2d682bd0676 0x15ac022836f00d6))) (q (q (w 0x162022c713035a 0x293c0228983061a 0x28d400a84b909ca 0x2a2c55489ab152a) (w 0x2a9c615812080b3 0x1c4d586ff01fe 0x260c0e183d8811f 0x23c52784cd008a)) (q (w 0x26ac54a8a35002a 0x2a2c5548059000e 0x371c1a688d680b3 0x23e189876317a6) (w 0x28c3c68151002d 0x166c0c183610142 0x21cc26480de802f 0xcfc00b891505de)))) (q (q (q (w 0x9c122808f154e 0x540e1859b0306 0x293c25c8059000e 0x1ba00bc9ab09ca) (w 0x2c545628b79176e 0x16ac439887110ea 0xeec1c284530ab2 0x19f41d7826b069e)) (q (w 0x1c6c53f840d16be 0x284410686fd11ae 0xc4c3b1801902b2 0x663598a35154e) (w 0x1a641e38569087d 0x30240c781ef012e 0x1ba43968b150672 0x2f1c5f4887310e2))) (q (q (w 0xcfc0d6846305de 0x1e3422388d6804f 0x73402a808b1bba 0x9e4013891500fe) (w 0xbfc5088a2b04ae 0x5c4c181ad0032 0x2a2c0038a35002a 0x293c25c80590d66)) (q (w 0x5e18689ab09ca 0x26ac02ac1c3016d 0x9c48a406f800e 0xf6451581cd04ae) (w 0x133400c82ff1422 0x1bc4c181ad0126 0x1c4d58a35002a 0x5c02c86b31516)))))))) (q (q (q (q (q (q (q (w 0x4245388087061a 0x952003c0071356 0x5e021826b1342 0x9ac11381f504d1) (w 0x5e0448043002e 0x1e186824f000d 0xc8c3458e3b1351 0x1bb4240830f1266)) (q (w 0x2de445b84950dc6 0x21cc4388877162a 0x7b45b785b30756 0x274c105801988c2) (w 0x14543dd80dd029a 0x390400c40279122 0x6623080e3037a 0xf3407580db01c9))) (q (q (w 0x2fac5b78bc3056a 0x10e1d784611872 0x344478d8ecb0fe5 0x2de456e88b707f2) (w 0x212442785670aba 0x1a2c2308e531862 0x92202cc3af0e26 0xe84149803d002e)) (q (w 0x12e4374808d18da 0x272c0c5401789ce 0x302411a88491b42 0x3ac17f8925002e) (w 0x67c039805901a6 0xdac56386650086 0x246c0ef83af0bb6 0xc8c3458713008a)))) (q (q (q (w 0x7b400c89351266 0x139c25c808308c2 0x545a389d30e6a 0x1c27387bb000e) (w 0x5439a80271122 0x139c27184b90106 0x1bdc4984017800e 0x24cc49e82890033)) (q (w 0x11840f6830f126a 0x1c25c89d30106 0x1c27387bb002e 0x6200bc30d1122) (w 0x1c00a8b6f075e 0x2492013c93908c2 0x9c5d682ff1626 0xf600c8006804f))) (q (q (w 0x30240fe812d18b1 0xf41d785db17d6 0x16cc4398b15158a 0x24cc3118935002a) (w 0x24e423080070106 0x2eb45898e6e807b 0x48c01380eb007a 0x1c25c849f061e)) (q (w 0x2d8c3044017802e 0x1eea013c3af0936 0x5e00384e7002e 0x196454e8369013d) (w 0x1a01ec6550cb6 0x3c6c02640438dee 0x2b7417f8d11124e 0x30e443882a516f2))))) (q (q (q (q (w 0x1a2c1b587130b66 0x16637a8006809b 0x29da037c6f9000d 0x1262039c6230c56) (w 0x16449e80430522 0x5e00b8007061e 0x1a2c38985b71be1 0x64021c6630d76)) (q (w 0xc3c499893f0646 0x1640f48083002a 0x664e98007002e 0x24ac37b89371261) (w 0x21e041830f1266 0x640438b6514dd 0x5402c81e900de 0xd6a00bc017000e))) (q (q (w 0x3a0402640198106 0xf417f8b9b140e 0x1bdc275849f0032 0xf62308379048a) (w 0x2de456e826714ed 0x21cc43883af162a 0x67c06985b316de 0x10409e813b099a)) (q (w 0x1bdc2758083007a 0xf62308379048a 0x2a0c52982f31555 0xf637b84eb007a) (w 0x283c4c080050279 0x2a8c55282ff1856 0x1ca437c8617007a 0x13ac00a80590ef2)))) (q (q (q (w 0x1c00b8379048a 0x13ac19b8af8800b 0x2124612403d8106 0xbfc502835d0276) (w 0x1c4c01e8a43075e 0x29bc5338a750c46 0x5400282cb14d2 0x91437b84eb0106)) (q (w 0x16003801706f2 0xf62758e750855 0x34c2d980df10e5 0x133409e813b033e) (w 0x1365408a45067e 0x2dba020c0411401 0xebc6a481ad1746 0x13402084cd05e6))) (q (q (w 0x91437b846105fe 0x13ac37a874506f2 0x120c3e481da809b 0x52c4af80d707ba) (w 0x67c0e680d31302 0x283c09e813b1626 0x2bc177891305fe 0x1874747882f10e6)) (q (w 0x29f419f84cd075e 0x2a245488aa3149a 0xc04186f9009a 0xde412286f7024a) (w 0x2be2026c4eb0dea 0x7a41b98a43007a 0xb2c5348a6f14ce 0x5400286f5009a)))))) (q (q (q (q (q (w 0x5c00386f70106 0x34c28c813e800b 0x1bb466388eb04ba 0x387445986ef0dc2) (w 0x1cac1d782090cc6 0x1cc5478a4714ee 0x265c1b2403d867e 0x236a026ca8314a6)) (q (w 0x8b43898a0706ba 0xf4026804305fe 0x5aa01ec073067e 0x2604069895f00d2) (w 0x15d409d819f039e 0x2b744448dd1027a 0x239c46d88e10f92 0x18742ed873d0332))) (q (q (w 0x2a9453e872b067e 0xc041803d1512 0xde412286f7024a 0x13ac37a85a303d2) (w 0x5400288cd0df2 0xc3400b800709d6 0x126c16f8986800b 0x8b44708b251112)) (q (w 0xebc37a893d067e 0x187437c892b014a 0x24ba00bc0831266 0x24fc498801704fe) (w 0xc3437b81b9061e 0x5e0028007002a 0x1d403d82d1001d 0x1a9412386810d26)))) (q (q (q (w 0x114c1ab87570dba 0x2eb45aa85b30ab2 0xbfc49280ed1236 0x21cc17788f7058a) (w 0x1bd449e833f0f26 0x6e437b8931075e 0x29449580830ece 0x24ba007c30d0df2)) (q (w 0x5c187800f16ca 0x3e0028007002a 0x22845b3810b0275 0x2e4c0228984802f) (w 0x2a345288aab1532 0x3234615840a807b 0x1be42118017007a 0x13ac04182d7048a))) (q (q (w 0xc341bc81250006 0xb842118af8802f 0x5e186801709d6 0x13ac00b830d0895) (w 0x540038005001e 0x2de40fd8b26800b 0x15cc5da40078d16 0x15cc0ee400f879e)) (q (w 0x2d2a00ac72b079e 0x2a1a00bc21b08b2 0xf62938b8d159e 0x1b0c1cb868d1051) (w 0x4a443940438d8a 0x11623085a9119e 0x2a9a026c0f50139 0x9cc2358059968e))))) (q (q (q (q (w 0x16945548563036e 0x1a62d1800514c2 0x3fc0e180f9005d 0x24540e68048805f) (w 0x2c3c438809500df 0x293c07f802f1306 0x2aa42b183c900f2 0x168c0028a610b4a)) (q (w 0x5e403489611356 0x1a618682ff1422 0x2fc20740738326 0x46c1cf40759542) (w 0x2f3c1208bbd090e 0x28d41e48aaf0a1e 0x29842b285a30b4a 0x1ee0bc8ac908c2))) (q (q (w 0x6dc293848517d9 0xf240d98059010f 0x169405f8a8b0a0e 0x28442b281b70b46) (w 0x2984039898305fe 0x1ea02cc30d000a 0x39344388875176e 0x1d45898983035a)) (q (w 0x169403489b305d2 0x11842d1800514c2 0x712039c30d1542 0x81414a407b80fe) (w 0x2262df82390c2e 0x3bc30e83b3130d 0x7940fb82e314fe 0x1522046c9ab024a)))) (q (q (q (w 0xfbc5de83a90c3a 0x234044805f046e 0x1bc4374873b0cc2 0x2edc51584a304f2) (w 0x1e6c5628acd1592 0x21c443a81170236 0x3ae4633887d10e6 0x12242d185a508c6)) (q (w 0x141c07d8aa7067e 0x1cc05f8a8b0792 0xbc4c1856500d2 0x26ac4d9805912c2) (w 0x3fc037800514c2 0xc344d5805912c2 0x141c1118982805f 0x1a405f8b131516))) (q (q (w 0x11fc4d985a30b4a 0xbc527803b0a3e 0xbe186800514c2 0xe04364830d00f5) (w 0x6fc0d689151306 0x258403989b3005e 0xbe03489ab00b2 0x16609d843b0099)) (q (w 0x72c29881750279 0x84c17a406989da 0x81c05a804d06be 0x23ac45e88b31042) (w 0x2a9c03a870314fe 0x4f40e98915168e 0x68419e84ed1542 0x293c034898312c2))))))) (q (q (q (q (q (q (w 0xbc53889b31356 0x12741ff83be80df 0x28ac125847b02be 0x34455382991552) (w 0x1f407a80c90dfe 0xcf40d0806f048a 0x2a840028a6112c2 0x293c034898309da)) (q (w 0x26ac0178a711366 0x1ce0e780b680df 0x29c452784ed00de 0x2a2a037c9ab005e) (w 0x1d41a48ea7058e 0x2dc45bc88e5017e 0x1b9c396872f1092 0x28d429681051096))) (q (q (w 0x12f423f8aa11366 0x14530806f0076 0x1a2c2e3885e80f7 0xafc1138a8b122a) (w 0x7dc11e82390c2e 0x34fc60686ca8113 0xd7c182808914fe 0x32c719821305ea)) (q (w 0x298401d833f026a 0xbc53881cf000a 0x2264d989ab02fe 0x224122813118d9) (w 0xbc53881cf016e 0xf0c08a40899356 0xc74089843514fe 0x89404489830aee)))) (q (q (q (w 0x29c44d581251552 0x12f423f89b3005e 0x14530803b067e 0xde0b180368113) (w 0x23609a843b1c65 0x2a2c40d83c9177d 0x11941af8215016a 0x245417c82fb0352)) (q (w 0x12f4046805f00fe 0x14530803b067e 0x26ac0178a71039e 0x1d401b89831366) (w 0x1bc03d89610112 0x26ac4d9802f14e2 0x13b402c406f9542 0x26ac0178a711366))) (q (q (w 0x6241938b4c80b3 0x14bc15182a90f32 0xa6447a88ed0a36 0xdbc3e88ae10e56) (w 0x173a03ac33f0352 0x57c23d858115ea 0x2aa43b58a2b0496 0x5040e7896100ea)) (q (w 0x1bfc0688139154e 0x1f403f80f5122a 0x1a44c18059048a 0x298454a8a3509da) (w 0x26cc0178a71000a 0x29fa02cc06f1356 0x8e40f281f71c16 0x84c17a830504f2))))) (q (q (q (q (w 0x32c4b081351c66 0x44c08289831da2 0xec23f802f0e56 0x141c02c8a4f097a) (w 0x1bc05f8a8b0792 0x1453089ab1366 0x25840e7808c80d3 0x2aa4589898305aa)) (q (w 0x29c405f8a8b00d2 0x293c4d589b3005e 0x1a60028a6100b2 0x25840a78e3301a1) (w 0x1cac08981051306 0x293c25e803b08fe 0xf24283807700b2 0x1a412280bf1516))) (q (q (w 0x1453089ab1366 0x1ee23480b080eb 0x26743db809111ad 0x38cc0ab807b074a) (w 0x9e411882d512c2 0x28ac11b82fb1306 0x1d4554876b1626 0x1dc03e80bf1516)) (q (w 0x293c2a08069048a 0x29c40028a6100b2 0x1bc4d589b3005e 0xbe0178a710102) (w 0x22c63180510151 0xd1c2938bc680a3 0x2564023896480b3 0xf44a9406992be)))) (q (q (q (w 0xba01eca5f14ca 0x114552406f8dea 0xd1c293846b151e 0x20c002803d00d2) (w 0x118402c4075805e 0x158c3958a5f12a6 0xb3437b8a8280f7 0x23608e8a548113)) (q (w 0x2994531807b0079 0x1d43888aa2807b 0xf401780830ac6 0x136c496407b800a) (w 0x224555408f8986 0xf403d8069154a 0xbc0418005011e 0x20c02386c08113))) (q (q (w 0x24e37c85948123 0x9d433480a700ad 0x1645f485610e5e 0xb3403a852702e6) (w 0xf242308623067a 0x2a745528aab0e32 0x20c034807b151e 0xf202bc4c3005e)) (q (w 0x23c4a9892d0362 0x1d60378088807b 0x2b6449c8047127d 0xf403480750362) (w 0x1bc0178083000a 0xba01ec005011a 0x14cc00280350122 0x1401a897b005e)))))) (q (q (q (q (q (w 0x15c002802f0126 0xac0018069036e 0x1401e8125006a 0xcaa015c02f0106) (w 0x1b0a01ec005006a 0x19a405388b70ec2 0x2fa443b872f0cd6 0x6dc16685b300b2)) (q (w 0x149c022855b0ac2 0x284c24884610c46 0xbfc5058a0f1412 0x20c4fe803d0986) (w 0xc0a01ec06f005e 0x22dc71d884d0ec2 0x1cb4397866b16f2 0x21c443b86df0dce))) (q (q (w 0x16cc02c8be91cb6 0x188c0d883470a4e 0x24b45318461011e 0x297c01a8a1b14b2) (w 0x11e0178083000a 0x17fa02bc08305c9 0x1d845bc88b71d96 0x21c443b8561109a)) (q (w 0x1b9c397866b0cd2 0x5cc5f485b3008a 0x24f41a3852700b2 0xf24311830f0006) (w 0x118426180570e32 0x11c01789d3036e 0x1be4020405780de 0x16623082e91792)))) (q (q (q (w 0x11a034c6f9005d 0xf402b806f00b2 0x15945884057805e 0x2a8c6838719010e) (w 0x11c26180571512 0xac0418005007a 0x16a01ec06f005e 0xac45bb40478aca)) (q (w 0x30d40218ecb0fc2 0x21dc3558bb7116e 0x2ef42d8887110ea 0x11842618173002e) (w 0x5e31183c90e32 0x10f409c8e390099 0x13bc00b819f1656 0x11403385230a3e))) (q (q (w 0xcfc17f894b008e 0x256c261830f1232 0x257c4ac8963129a 0x20c002803d12a6) (w 0x5e037802b005e 0x5e00b80050119 0x24b2015c005030d 0x9940174035806a)) (q (w 0x135416c403d8b46 0x6437c82ff1402 0x6600b802f007a 0x982021c5a304c9) (w 0x1be40f38d05097a 0xbc04186f714ee 0x2132022c005006a 0x180471d8ea70516))))) (q (q (q (q (w 0x1cbc5bc88e507ee 0x21245b886e70e5a 0x3a42968383020a 0xf2431186f903ce) (w 0xc01780450e32 0x6401e8005006a 0x2a9200cc30f002e 0xb542e58981006e)) (q (w 0x293423f84bd01d2 0x2040418a890df2 0x24e401e82ff141e 0x1418780350032) (w 0x5a00cc017005e 0x6c47c4037807a 0x1bdc4ab83af0356 0x2564187891909e2))) (q (q (w 0xbc03489510106 0x644af8017006e 0x2a3200bc0170102 0x1e0a00cc0830dfe) (w 0x1f7c5e78487004a 0x2b241208bb7155e 0x16c401f887110ea 0x118431183c9177a)) (q (w 0x159450b82ff0986 0x13bc02a8985035a 0xc13686ff127a 0xc0400b8019061e) (w 0x661868005005e 0xec52881370a6d 0xc3c01780050602 0x3bb455140198032)))) (q (q (q (w 0xbc180803b0032 0x150c0204019800a 0xbc02180188037 0x25fc57188688033) (w 0x29a40598a46804b 0x2b3416e8c6a806f 0x12a4164885703c2 0x11fc1e485bd1992)) (q (w 0x1bdc53b403d8e32 0x1a40178083006e 0x1418780350032 0x10e0f38ba4806f) (w 0x7c4472866b0735 0xcfc09386eb16e2 0x1b9c15340458a3e 0xe6c39e81a70cd6))) (q (q (w 0x215c42d8acd112e 0x2f441d58623067e 0x11fc467855b08c2 0x1b9c7a740478a3e) (w 0x20b45668b790e7a 0x364401f83f3105e 0xf402281d7008e 0x208c1fc87d90fc2)) (q (w 0xeac1d8855b0ac2 0x11fc28f8bd1119e 0x118426180250086 0xc19f86230792) (w 0x64034802f0e32 0x14187803504da 0xe745d24025806e 0x64034802f09ba))))))))) (q (q (q (q (q (q (q (q (w 0xc3c1368037004a 0xc52012c30d000a 0x3d7c3b7403780d2 0x201417785591302) (w 0x215c4398a0f155e 0x11fc54480df05fe 0x12201ec33f0976 0x201417789131ebe)) (q (w 0x28aa01fc4bb10e6 0x29f413d85f303ee 0xe6c1d486611812 0xfc58a8acd1d1e) (w 0xf406982ff141e 0x5946838079154a 0x2ec0418a89002e 0x297c52684bb08fe))) (q (q (w 0x274c017833f000a 0x1a400c873514de 0xda012c30d004a 0x13c40394037861e) (w 0xfe0418933007b 0x13fa01ec03d1249 0x7c1cc82a50d7a 0x87c3f087ff0fe2)) (q (w 0x1f4c0e0897f0c46 0x30040098ea1123a 0x20b4458822d18ba 0xf4003881711b6) (w 0x8cc089800f0ada 0x59431183c9097a 0x11fc001833f0b46 0x1a2c39582ff0e32)))) (q (q (q (w 0xac1878037007e 0xbc00b8019004a 0x1bdc0628930800f 0x3e0e781d111ee) (w 0x24fc009c4f1016d 0x80c75b8c4c803f 0x198c2ed83af02ce 0x12f41e4862308fe)) (q (w 0xf40098930807b 0x3c00f87690dee 0xac1878037007e 0xbc00b8019004a) (w 0x1044954007800e 0x940408006801f 0x13c405b8938800f 0xc3c0408939039e))) (q (q (w 0xbc00b8025000e 0xbfc37c800e800f 0x4e37b802e801f 0x21cc5478805111d) (w 0xebc3e58e8f0e56 0x20c504801314ee 0xbc17f851f08fe 0xd401b803b067e)) (q (w 0x2a0a00bc005061e 0x5c1e480790026 0x1401b830f006a 0x1bdc13e8a068033) (w 0xe8c01782ff0032 0x147c00b87190792 0xd401b847f0076 0x137a00cc005061e))))) (q (q (q (q (w 0x156c2b0866d1126 0xebc422860b1d1e 0x5c1e480790032 0xc00386b3067e) (w 0xd401d851f08fe 0x5e01b8005061e 0xbec10285f90321 0x176c30e82ff124a)) (q (w 0x24cc0098931075e 0xdc23f808305c2 0xc3c00b826d006a 0x204003802f000a) (w 0x14187801704da 0x4c2e684988027 0x141878035005e 0x6e400984b90fee))) (q (q (w 0x3a00bc02f000e 0x5c170800b0976 0xc3c01a8007005e 0xc441868013000a) (w 0x1e10782f6800b 0x29d2005c1af1429 0x14c509400f835e 0x5e0d78a828027)) (q (w 0x294a00cc0230b29 0x83c1c4401f8046 0x9617d815505f2 0xae22f86af1901) (w 0x90a017c0050505 0x141f54035800a 0xf61d6892c806f 0x32f2005c3090015)))) (q (q (q (w 0x158c1b4817b036e 0xfe01d851f0976 0x1bca020c7f9056d 0xd042fd836d064a) (w 0x32f46e080d5021a 0x158c0668cab00f2 0x11fc0de84d10e56 0xec1804043800a)) (q (w 0x11e1848a4e808b 0xf9a024c00506a1 0x14173404d800a 0x15600280f280a7) (w 0xc7a02bc0050201 0x141f44059800a 0x1a600284be80b7 0xa72037c00504e1))) (q (q (w 0x141fa4073800a 0x1e600283fa80eb 0xc9203dc0050805 0x142094087800a) (w 0x23600287a28113 0x10ca047c0050851 0x141a54091800a 0x25600283548127)) (q (w 0x3c3a04bc00506b1 0x142224099800a 0x27e00281c6813b 0xa32050c00501ed) (w 0x1407e40a3800a 0x60028000814b 0x7e2053c005020d 0x1401040a9800a)))))) (q (q (q (q (q (w 0x4600280108043 0xb3a058c00503e5 0x140ec40b3800a 0x160028f08816b) (w 0x2a9a05bc0a70431 0x1142a040bb83d2 0x7c5274045819e 0x3e0078a70803f)) (q (w 0x2f6530802314c9 0x8e2060c0a51d69 0xb2a062c07f0572 0x134416540c9899e) (w 0x33c00c80448197 0x1162e589608033 0x112067c0d3014a 0x1c5c50840458cba))) (q (q (w 0x214411640d18e16 0x39ac4b040d58612 0x26bc0dd40d581aa 0x12c52740d78e8a) (w 0x17446f404b805e 0x2a41ea813480bb 0x25403a80a50386 0x36e0178a4e812b)) (q (w 0x10ec06ec0b30431 0xca419680890632 0xbe43f38c7b04aa 0x1702071c0330e8a) (w 0x24c528806709f6 0x2c402d89c909b2 0xc1418c80370fce 0xbc019874505f2)))) (q (q (q (w 0x12e02580db01c6 0x12e025802f1485 0x35c071c05b013d 0x35e39088c915ba) (w 0x68c0db8525185d 0x164c4a588870bae 0x3354051809f012a 0x2c7c06b896d1842)) (q (w 0x1c8446588d3162a 0xdc50389fd0912 0x2adc7ab83091382 0xdc02580c901a2) (w 0x32744a540e59dfe 0x118404f80950b26 0x232c4b68c211b6a 0x28144d885c301ae))) (q (q (w 0x2adc7ab8309140e 0x34424480e50d66 0x25601b804b0192 0x25206bc7db0131) (w 0xcc403c40958636 0x21cc3748f3680f3 0x3962668bdb0b5a 0x260c48a80750205)) (q (w 0x3a605281ad037e 0x3ae538851f00d1 0x70c09a807d07a9 0x3942b5898300ea) (w 0x12c05280e901d6 0x28441b48a7f01a2 0x2adc04a893b14e2 0x178406b40eb806e))))) (q (q (q (q (w 0x2b142eb88870f16 0x21cc07380d900c2 0x118c17785c91786 0xebc26681b70a42) (w 0x8642298d1a81af 0x34c02a80570536 0xb1403f81c9026a 0x211c14780ac80af)) (q (w 0xe8445380850d36 0xf0c1f780610f0e 0x3024374821d096e 0x1ea458a8add176e) (w 0x21d407380d90c3a 0x35c43e887310e2 0x245423182ef0b92 0x148454a8aa100ae))) (q (q (w 0x29fc1d784cd036e 0x3b0448a4061806e 0x2f0c06b80d300be 0x184230862b066a) (w 0x15642b585671306 0x6dc26683af01ca 0x2adc07589610a42 0xda406889fd1276)) (q (w 0x29c40258a7f1422 0x28441838037012a 0x1bc06e405f812a 0xbe43f380a5190a) (w 0x18621d87450066 0x14c19680b104a9 0x2cc10c80550112 0x27c03385c080ab)))) (q (q (q (w 0x275c02a833100e6 0xcc17c87e7017e 0x12243a2843b00c2 0x1860648319006e) (w 0xbe410c804d0609 0x182026c43b00ea 0x18602f804b0636 0x1cc4aa809d013d)) (q (w 0x299c21d805500de 0xdc49787e705f2 0x2264642821880cf 0xbe405281cd0172) (w 0xc6403340858fce 0x17c030831b00cf 0x2a82030c04b0e16 0x35c26e891500ae))) (q (q (w 0x18744b0809f0712 0x1cc19484cd075e 0x2fc02a8a8b00de 0xbe453f8a350876) (w 0x1ce01b893b0fce 0x79448a851f050d 0x16c0498085013e 0x1cc49d87e714fe)) (q (w 0x8a476c4085806e 0x1bb447083991112 0x28c3e5822d1032 0x18c4034872b0686) (w 0x258429084cd075e 0xbe41af8073010a 0xdc3a28a7f0022 0x21cc3718f3680e7))))))) (q (q (q (q (q (q (w 0x15ac5aa851f197a 0x16c4c18aa706de 0xdc53f8011009a 0x367c0558040810b) (w 0x23b420a8399031a 0x37c1f28bc71032 0x1c4c26e872b0686 0x95c02d8a8b154e)) (q (w 0xbe417d8305042a 0x314c4df856b1306 0x2144b0865d0a42 0x1cc09280cb062e) (w 0x28d453f8a710022 0x17c174865900c2 0x1062d380370096 0x1f2a025c0a1016d))) (q (q (w 0xd4020405f8686 0x18603c87928083 0x29fa039c81100b1 0xfc06d40798612) (w 0xfe02087150612 0x2de458f802d0055 0xd8c56681851592 0x33e446588c911a6)) (q (w 0x1c5430d85db0e42 0xae262872b0ac6 0x2912016c0e10071 0x440168085805e) (w 0xdc001802b140e 0xdc24f823a8057 0x32f41c58caa805b 0x1cd42b187150186)))) (q (q (q (w 0xb400880bf098a 0x2102015c02b005e 0x21cc34b866f010e 0x395465e8e1f018e) (w 0x12ec066815d1b82 0xbc527847f0a3e 0x1cac2b187150bb6 0x28440088a7f152a)) (q (w 0xac5088179006e 0xae01f804101c6 0x104016c03b00f5 0x22618d802a810f) (w 0x293c28f804302f1 0x22454a8a11005e 0x1c5401f802b010e 0x3aea015c0350082))) (q (q (w 0x13844c189610386 0x147c25d80cf00d6 0xc64527893b08fe 0x1042b18715093e) (w 0x21c01783170e56 0x293a015c0350056 0xfe24f84bb1566 0xae015811d0081)) (q (w 0x10601b805b1501 0x10e01b803500f1 0x255a035c3e314fd 0x1bc26985c10a5a) (w 0x10ec02a89d70662 0xbe401585f50102 0x1d140178a450fce 0x2cc453b4079806e))))) (q (q (q (q (w 0x24c401a8a7f00f2 0xdc0218a070082 0x295c03580418636 0x10e01b8a7d0056) (w 0x10c015863b0109 0xd453f4043806e 0xf52021c0370086 0x1ae047813d11d2)) (q (w 0x86203cc4e90396 0x9621d804b004a 0x65c042c1091275 0x1f9c03740878212) (w 0x9405480a700a6 0x1d1401983071422 0xac04080870212 0x2740178a008113))) (q (q (w 0x23e04f83091296 0x10241fc87dd0009 0x176c4c38dd10956 0x96400240958686) (w 0x22946728cc70fae 0x78c423866d1ba2 0xa142bc8571012a 0x22241cc8e87043a)) (q (w 0x238441087c915ba 0xebc06a88e711b6 0xdbc1a180db0a5a 0x260c4b08a110342) (w 0x204068808f152a 0xc02180890056 0x1602d809f0e56 0xbe43f38d1f00a9)))) (q (q (q (w 0x142bf808f8876 0x1601580810e8a 0x2564708b25147d 0x293c1a1852d0e7a) (w 0x1a43958961005e 0x224002831b013b 0x1e401940058086 0x8b2019c02b0102)) (q (w 0x25842968343012a 0x16bc0268069149e 0xcc49d83071422 0x204021800500f2) (w 0x1601a85a70056 0xce00286290055 0x236c56e8c611d0d 0x284406d852d01aa))) (q (q (w 0x13a403c808f013e 0x21449d805b12c2 0x21601580810e8a 0x14c54582150019) (w 0x9402580a90c3a 0xc1c508804d0876 0x185c01580810e8a 0x10c0198085013a)) (q (w 0x3601583e3000a 0x169c041861d14b1 0x160218005001a 0x1401980351541) (w 0x25c03a83d4800b 0x1eb410c400d8166 0x1a1c03e80770b76 0xaec16086a304ee)))))) (q (q (q (q (q (w 0xa840384025806e 0x14021802b0e8a 0x1f2c28880248067 0x34198806f0092) (w 0x14b402f40258182 0xec02380128093 0x1ecc0c84013893e 0x176c00482ed05d6)) (q (w 0x1240b7404788fe 0x11c54580250093 0x293c23f8161097a 0x8bc39a872b1422) (w 0x1742bf802f0026 0x1c5424f80430b46 0xd40158081000a 0x9601680048027))) (q (q (w 0x2de41e48ce7100d 0x1c5402187211192 0x2fc0ca4047800a 0x2724487804700bf) (w 0x204002849f0c76 0x182023c0370056 0x44c47683c51bfa 0x1c544c180330fa2)) (q (w 0x2a54001802b0102 0x11fc02183af097a 0x31b40244003800a 0x4d403e80770432) (w 0x11fc06780030396 0x16452784bd101e 0x15fc012872b008e 0x204002849f0086)))) (q (q (q (w 0xbc00982e90056 0xa5c02689828007 0xec23f84c1008a 0xc092831b149e) (w 0xac0408005005e 0x2932001c0350026 0xac550863b005e 0xe01a8003000a)) (q (w 0x2b7455e855904a5 0x25b469f836f11b6 0x1e40018a0710a2 0x1601b87350056) (w 0x34fc48a867711cd 0x1ac1a181a103a6 0xda453f89611306 0x1e407180050612))) (q (q (w 0x204001808709d2 0x1601b80d10056 0x15fc0028079011d 0xf401580810e8a) (w 0x1fac1ca82fc800b 0xd400240138006 0x1418d8068800b 0x29fc0098178804b)) (q (w 0xac040805d18a6 0x4ba019c0370636 0xf600180130722 0xf2019c0350065) (w 0x92009c0130716 0x312002c0050066 0x18ec03d402583ca 0x8ba019c0050056))))) (q (q (q (q (w 0x1424f85a3005e 0xbc02f403d8056 0x127c01e80410026 0xac0408033000a) (w 0x293c00d892a8027 0xac2d1803b0176 0x54a00dc013000a 0x23ac63a8211004a)) (q (w 0x2a2c459833100de 0x12f40ce8001001a 0x127c015874500e2 0x2a5439589fd000a) (w 0x28441b48a4f1276 0xc0098a7f0cc6 0x3601b802f0036 0x5bc29684bd0559))) (q (q (w 0xac53f8a4f001a 0x4c002849f0006 0xd401b802f0036 0xac040803500ba) (w 0x6e0168004801b 0xc2c60c82ab070d 0x1cac51a8a950aee 0x6c00280150cc6)) (q (w 0xc0098a7f0c32 0xa940b84025806e 0xbf43f5825711da 0xbe41af83050fea) (w 0x5430c80251306 0xc00d8a35152a 0xbc527800d14fe 0x5e401b80050026)))) (q (q (q (w 0xac040800d0026 0xdc24b4003806a 0x2e001800a800b 0x4d2006c05d01c5) (w 0x96a009c0a5039a 0xadc34e866f0b6e 0xe643fc88ad1aae 0x15c4c18367009e)) (q (w 0x25841a181b70b66 0xbbc48a807f0026 0x20bc4398893015e 0x133455080a31032) (w 0x7c26e851f075e 0x344fe861d005e 0x1c6c49d8a95000a 0x4e001800b1422))) (q (q (w 0x4c00acb6b001d 0x2c554893b14c2 0x7a009c05d0006 0x186c01c801b805e) (w 0x960018013000a 0xc00984bd0035 0xa4296808c8057 0x224c58a86cb1812)) (q (w 0x4641768191065e 0x7c23f800903c2 0x176c015861d005e 0x2844009800d000a) (w 0x1602e8003004a 0x23c03c809100cd 0xbc00f8023017a 0xc0718017032e)))))))) (q (q (q (q (w 0x264c01c400d806e 0x34017801f0046 0xdc38680050bea 0xdfc003400d8006) (w 0x3618d800c800f 0x1e4c439804f00e5 0xcc4266851f075e 0xbe45b58055001e)) (q (w 0x2a5400882e91276 0xbc00f8a7f146a 0x2a9c58989830876 0x14554800700b6) (w 0x4e01b8003001a 0xc55480b11455 0x12c0378052802f 0x12e446680ca804b))) (q (q (w 0x9e40cd86928053 0x2a842c38ec30ed6 0xe9c01384f90cc2 0x28ac01481ff0c3a) (w 0x197453f821905f6 0x14b41a18013024a 0x10ec00b802512c2 0x1c05e805b154e)) (q (w 0x34554802f003e 0xdc00185f5000a 0x43c0318788804f 0x1fbc3bf809b078e) (w 0x5143ea87d90fda 0xe3c0b580990286 0x213c33687c91116 0x28fc1d388531092)))) (q (q (q (w 0x81412b861d075e 0x2a5400882fb1456 0x260c53f85db146a 0x4c092865d1626) (w 0x944b0852d0686 0x16c553843b002e 0xbc00f8007017a 0x74002800d1552)) (q (w 0x4e01b8003004e 0x12f40c88cad1811 0x2c404989610a5a 0x29fc17d8a2b040a) (w 0x7c23f803b000e 0xdc0018aa9005e 0x1400680131276 0x260c0888008800f))) (q (q (w 0x7c0038a7f1626 0x140068aa9005e 0x1601b80030026 0x952003cb131305) (w 0x864058822102aa 0x2aa401080b300a6 0x26001893b014a 0x21cc03f82ef1229)) (q (w 0xcc4037879304ee 0x163426683af0012 0x24ec53f802f0566 0xa04007805b154e) (w 0x145458aa914c2 0x4c0370006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15385147569556373045333),(1,127),(2,16643842088),(3,1148554256703225886),(4,74962292853881654802186264),(5,1491065),(7,136354475262048),(8,1499169),(10,9408956488507227881568),(12,963886876946563157),(13,16644030548),(15,136353669955668),(17,17114497145),(23,213),(24,1044931881714384936),(26,249),(27,229),(29,8322211925),(31,9150593983431211425879),(40,4219251282054889334046328387510417),(42,7047503008554774741032),(45,253),(46,16644489241),(48,1032479775533247787904971481156),(50,1531277205459083332),(52,1015928),(55,12685000861),(63,84122371432488),(64,1843241),(75,123705595469960),(82,10537345173),(90,1085495065156059176),(95,15503646760),(107,257522057127355559120226983953),(116,9150292209822128152609),(164,1135030266232471759),(188,1116993320955723816),(215,2089081),(218,9408974511706595901630),(257,37783101282031965873807442),(267,127004801294376),(298,12483674284),(311,692765815737377156928549031526933116467188849493013626896),(315,1085494515534463016),(320,1148550411634614487),(345,116556286443604),(352,132506789404712),(354,132503030603816),(375,1585320401323098129),(425,29319845722928921511911455),(514,8523350610944776216669),(551,1117024664285020265),(672,1139547059529613432),(710,9298199461219823001693),(730,15385147569556373119061),(775,1071984270166900942),(969,126035128795223068785541180),(1011,1499311),(1026,12986944727638753320991),(1141,1657393389933207569),(1230,77078319244940828349309135),(1278,1491011),(1301,17114259628),(1371,16644489257),(1417,17114259615),(1418,3416405),(1449,15348127969073642995744),(1480,125732897434903800833507376),(1540,12544240884268300673106),(1549,136903425425449),(1751,14899929159),(1818,972864940955279496),(1846,257520848017082015651813531656),(1854,12986944728738600517663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2751072 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xa0400784cd0035 0x152006c0031552 0x9540da82170652 0xb1413b80b50062) (w 0x16b448a855900fe 0xebc3c9887305de 0x149c006802f0566 0x244b08343036e)) (q (w 0xa04007805b154e 0x145458a7f0582 0xc49d8a611552 0x16d45a94009806e) (w 0x16c0748aa70b1a 0x1334550846114fe 0x1454580090566 0x9ba006c0371276))) (q (q (w 0x258420281b701ae 0xacc26683af001a 0x29fc4fe8461005e 0x14545844f1542) (w 0x5401b800b0012 0x2c5308aa91276 0x38d2004c05d0006 0x21cc177891500fe)) (q (w 0x29fc2798c09162a 0x147c1a989831276 0x168c01f849f0032 0xbc159847f1422) (w 0xc0058009000a 0x183a006c05d006e 0x2a2c160869f133a 0x140068a711552)))) (q (q (q (w 0x2424f802f0a82 0x3e00180370016 0x23ac48a807f012d 0x429688b312c2) (w 0x11fc0068a710406 0x127c00c8aa11276 0x29fc0078009097a 0x14005802f0566)) (q (w 0x602e80370006 0x2fc00181af151d 0x40bc8001000a 0x2adc000c035000a) (w 0x2618b8000800b 0x40178c1b003d 0xc64554400b8006 0x39b2001c0030002))) (q (q (w 0x2c00084cd00da 0x18c42da8b90801b 0x3e000800b08c2 0x22c0be814900a1) (w 0xbc05281cd00de 0x8ac6d783f08027 0x4c4b083430732 0x16cc161855908a6)) (q (w 0x20bc43989151cfa 0x147c030800d1032 0xebc008805b154e 0x29c42668a7f0c62) (w 0x2c4c4c18a2b0fce 0x2449d82f906be 0x4005802314c2 0x1a2004c037005e))))) (q (q (w 0x2455082b1001e 0x8c53f800514e2 0xbc01b80010006 0x21cc40280068013) (w 0xec032851f162a 0x29fc1d780050012 0x2c001802314e2 0x40408037005e)) (w 0x6a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h36 h64 h75 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z4054,Z932,Z932⟩,(R u101 Z1894 101),Z2618⟩,⟨⟨(R Z190 u100 100),Z3773,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,Z4146,Z1129,Z1129⟩,(R u57 Z2070 57),Z2795⟩,⟨⟨Z499,Z3901,Z499,Z499⟩,(R u28 Z1397 28),(R u37 Z2287 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z731,Z3977,Z731,Z731⟩,Z1598,Z2411,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,Z4086,Z988,Z988⟩,(R u101 Z1932 101),Z2652⟩,⟨⟨Z335,Z3816,Z335,Z335⟩,⟨Z1182,Z4162,Z1182,Z1182⟩,Z2188,Z2838⟩,⟨⟨Z533,Z3922,Z533,Z533⟩,Z1447,Z2342,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u32 Z780 32),Z3999,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u37 (R u1 Z1677 1) 37),Z2432,Z3345⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1041 u92 92),Z4114,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1985 101),Z2678⟩,⟨⟨Z404,Z3835,Z404,Z404⟩,Z1221,Z2227,(R Z2881 u64 64)⟩,⟨⟨Z618,Z3940,Z618,Z618⟩,(R u32 Z1515 32),Z2366,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z799,Z4016,Z799,Z799⟩,(R Z1762 u100 100),Z2471,Z3446⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3735,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u21 Z1081 21),Z4130,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u36 Z2028 36),Z2753⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1305,Z2250,(R u57 Z2920 57)⟩,⟨⟨(R Z669 u69 69),Z3958,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1556 32),Z2387,Z3291⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4034,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u36 Z1819 36),Z2548,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4058,Z956,Z956⟩,(R u101 Z1901 101),Z2630⟩,⟨⟨Z284,Z3778,Z284,Z284⟩,⟨(R u21 Z1140 21),Z4150,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z2117,Z2806⟩,⟨⟨Z503,Z3908,Z503,Z503⟩,(R u32 (R u28 Z1401 28) 32),(R u101 Z2304 101),(R u122 Z2998 122)⟩,⟨⟨Z748,Z3981,Z748,Z748⟩,(R Z1603 u96 96),Z2415,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1000 28),Z4090,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u101 Z1941 101),Z2658⟩,⟨⟨(R Z352 u69 69),Z3822,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1196 32),Z4166,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2194,Z2849⟩,⟨⟨Z567,Z3927,Z567,Z567⟩,(R u85 Z1475 85),Z2346,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u32 Z785 32),Z4003,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1712,(R Z2456 u64 64),Z3399⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1061 85),Z4118,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1995 101),Z2686⟩,⟨⟨(R u1 Z411 1),Z3858,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1230 u96 96),(R u36 Z2231 36),Z2891⟩,⟨⟨Z630,Z3944,Z630,Z630⟩,Z1520,Z2371,(R Z3232 u64 64)⟩,⟨⟨Z808,Z4021,Z808,Z808⟩,(R u36 Z1773 36),Z2476,Z3458⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3746,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u21 Z1086 21),Z4134,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z2045,Z2767⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,Z1341,Z2256,(R u57 Z2924 57)⟩,⟨⟨Z678,Z3963,Z678,Z678⟩,(R u32 Z1560 32),Z2391,Z3296⟩,⟨⟨Z899,Z4040,Z899,Z899⟩,(R u36 Z1830 36),(R Z2562 u58 58),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z4062,Z969,Z969⟩,(R u37 Z1907 37),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z293,Z3784,Z293,Z293⟩,⟨(R u85 Z1156 85),Z4154,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2135,Z2814⟩,⟨⟨Z519,Z3913,Z519,Z519⟩,(R u32 (R u28 Z1407 28) 32),Z2329,(R u57 Z3003 57)⟩,⟨⟨Z764,Z3985,Z764,Z764⟩,(R u32 (R u28 Z1611 28) 32),Z2420,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z4095,Z1018,Z1018⟩,(R u37 Z1960 37),(R u36 Z2663 36)⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,(R u32 Z1200 32),(R (R Z2218 u75 75) u105 105),Z2858⟩,⟨⟨Z606,Z3932,Z606,Z606⟩,Z1500,Z2353,(R u57 Z3117 57)⟩,⟨⟨Z790,Z4008,Z790,Z790⟩,(R u36 Z1727 36),(R Z2460 u64 64),Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1068 85),Z4122,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z2009,(R Z2697 u100 100)⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z3862,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,Z1288,Z2236,Z2905⟩,⟨⟨Z647,Z3950,Z647,Z647⟩,Z1543,Z2376,(R Z3236 u64 64)⟩,⟨⟨Z818,Z4026,Z818,Z818⟩,Z1785,Z2483,Z3467⟩⟩,⟨⟨⟨Z162,Z3758,Z162,Z162⟩,⟨(R u85 Z1106 85),Z4138,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z2052,Z2776⟩,⟨⟨Z486,Z3884,Z486,Z486⟩,Z1355,Z2268,(R u57 Z2928 57)⟩,⟨⟨Z700,Z3968,Z700,Z700⟩,Z1571,Z2398,Z3304⟩,⟨⟨Z906,Z4044,Z906,Z906⟩,(R u36 Z1842 36),(R Z2567 u58 58),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z4082,Z980,Z980⟩,(R u37 Z1911 37),Z2648⟩,⟨⟨Z309,Z3791,Z309,Z309⟩,⟨(R u85 Z1168 85),Z4158,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R Z2142 u58 58),Z2825⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,(R u32 (R u28 Z1412 28) 32),Z2336,(R u57 Z3013 57)⟩,⟨⟨(R Z773 u75 75),Z3995,(R Z773 u75 75),(R Z773 u75 75)⟩,(R (R u32 Z1630 32) u64 64),Z2426,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u92 92),Z4099,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1971 37),Z2669⟩,⟨⟨Z400,Z3830,Z400,Z400⟩,Z1214,Z2223,Z2866⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z3936,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1510,Z2359,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u32 Z794 32),Z4012,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1737,Z2466,Z3428⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1077 21),Z4126,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z2019,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,Z1296,(R u36 Z2240 36),Z2909⟩,⟨⟨Z654,Z3954,Z654,Z654⟩,(R Z1547 u96 96),Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4030,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1811,Z2487,Z3491⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,⟨(R u85 Z1110 85),Z4142,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R Z2059 u100 100),Z2791⟩,⟨⟨Z492,Z3896,Z492,Z492⟩,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),(R Z2275 u100 100),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z721,Z3973,Z721,Z721⟩,Z1592,Z2402,(R Z3314 u96 96)⟩,⟨⟨Z923,Z4048,Z923,Z923⟩,(R u37 (R Z1888 u5 5) 37),Z2601,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z4055,Z934,Z934⟩,(R u101 Z1895 101),Z2619⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨(R u21 Z1130 21),Z4147,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u57 Z2074 57),Z2799⟩,⟨⟨Z500,Z3902,Z500,Z500⟩,(R u28 Z1398 28),(R u37 Z2290 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z737,Z3978,Z737,Z737⟩,Z1599,Z2412,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z4087,Z989,Z989⟩,(R u101 Z1933 101),(R u36 Z2653 36)⟩,⟨⟨Z343,Z3817,Z343,Z343⟩,⟨(R u32 Z1190 32),Z4163,(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2191,Z2839⟩,⟨⟨Z536,Z3923,Z536,Z536⟩,(R u21 Z1449 21),Z2343,(R u122 Z3089 122)⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,(R u37 (R u1 Z1678 1) 37),Z2435,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1057 21),Z4115,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z1986 101),Z2680⟩,⟨⟨Z405,Z3840,Z405,Z405⟩,Z1224,(R u36 Z2228 36),(R Z2884 u64 64)⟩,⟨⟨Z619,Z3941,Z619,Z619⟩,(R u32 Z1516 32),Z2368,(R Z3208 u125 125)⟩,⟨⟨Z804,Z4017,Z804,Z804⟩,Z1765,Z2472,Z3447⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3737,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u21 Z1082 21),Z4131,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u36 Z2029 36),Z2764⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,(R Z1313 u58 58),Z2252,(R u57 Z2921 57)⟩,⟨⟨(R Z670 u69 69),Z3959,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1557 32),Z2388,Z3292⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4036,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u36 Z1820 36),Z2551,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z4059,Z957,Z957⟩,(R u101 (R Z1904 u69 69) 101),Z2639⟩,⟨⟨Z287,Z3780,Z287,Z287⟩,⟨(R u21 Z1142 21),Z4151,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2118,Z2811⟩,⟨⟨Z510,Z3909,Z510,Z510⟩,(R u28 Z1404 28),(R u101 Z2311 101),(R u57 Z3000 57)⟩,⟨⟨Z749,Z3982,Z749,Z749⟩,(R u32 (R u28 Z1607 28) 32),Z2416,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1006 28),Z4092,(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z1957,(R u36 Z2659 36)⟩,⟨⟨Z369,Z3823,Z369,Z369⟩,⟨(R u32 Z1197 32),Z4167,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2195,Z2850⟩,⟨⟨(R u28 Z568 28),Z3929,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u85 Z1481 85),Z2347,(R u57 Z3106 57)⟩,⟨⟨Z786,Z4004,Z786,Z786⟩,(R u36 Z1723 36),Z2457,Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1062 85),Z4119,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1996 101),Z2688⟩,⟨⟨(R u1 Z414 1),Z3859,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),(R u36 Z2232 36),Z2893⟩,⟨⟨(R Z639 u5 5),Z3945,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1532,Z2372,(R Z3233 u64 64)⟩,⟨⟨Z810,Z4023,Z810,Z810⟩,(R u36 Z1774 36),Z2479,Z3460⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3749,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u85 Z1103 85),Z4135,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z2046,Z2768⟩,⟨⟨Z479,Z3881,Z479,Z479⟩,(R u28 Z1344 28),Z2259,(R u57 Z2925 57)⟩,⟨⟨Z694,Z3964,Z694,Z694⟩,(R u32 Z1561 32),Z2392,Z3298⟩,⟨⟨Z901,Z4041,Z901,Z901⟩,(R u36 Z1837 36),(R Z2563 u58 58),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z4063,Z970,Z970⟩,(R u37 Z1908 37),(R Z2645 u123 123)⟩,⟨⟨Z300,Z3786,Z300,Z300⟩,⟨(R u85 Z1157 85),Z4155,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R Z2138 u58 58),Z2815⟩,⟨⟨Z521,Z3914,Z521,Z521⟩,(R u28 Z1408 28),Z2330,(R u57 Z3010 57)⟩,⟨⟨Z766,Z3986,Z766,Z766⟩,(R u32 (R u28 Z1612 28) 32),Z2421,Z3331⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,Z4096,Z1021,Z1021⟩,(R u37 Z1961 37),(R u36 Z2664 36)⟩,⟨⟨Z388,Z3827,Z388,Z388⟩,Z1201,(R (R (R Z2219 u75 75) u105 105) u123 123),Z2859⟩,⟨⟨Z609,Z3933,Z609,Z609⟩,(R u32 Z1501 32),Z2354,(R u57 Z3118 57)⟩,⟨⟨(R u32 Z791 32),Z4009,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u36 Z1728 36),(R Z2461 u64 64),Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1073 85),Z4123,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2011,Z2700⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,(R u28 Z1290 28),(R u36 Z2237 36),Z2906⟩,⟨⟨Z648,Z3951,Z648,Z648⟩,Z1544,Z2378,Z3247⟩,⟨⟨Z821,Z4027,Z821,Z821⟩,Z1791,Z2484,Z3475⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,⟨(R u85 Z1107 85),Z4139,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z2053,Z2777⟩,⟨⟨Z488,Z3885,Z488,Z488⟩,Z1367,(R Z2270 u100 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z718,Z3970,Z718,Z718⟩,Z1572,Z2399,Z3307⟩,⟨⟨Z920,Z4045,Z920,Z920⟩,(R u36 Z1843 36),(R Z2590 u113 113),Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z4083,Z982,Z982⟩,(R u37 Z1913 37),Z2649⟩,⟨⟨Z320,Z3797,Z320,Z320⟩,⟨(R u85 Z1169 85),Z4159,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R Z2143 u58 58),Z2829⟩,⟨⟨Z530,Z3919,Z530,Z530⟩,(R u32 (R u28 Z1413 28) 32),Z2339,(R u57 Z3014 57)⟩,⟨⟨(R Z775 u75 75),Z3996,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1659,Z2427,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u92 92),Z4100,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1972 37),Z2674⟩,⟨⟨Z401,Z3831,Z401,Z401⟩,Z1215,Z2224,Z2869⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z3937,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u32 Z1511 32),Z2361,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z795,Z4013,Z795,Z795⟩,Z1756,Z2467,Z3430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1078 21),Z4127,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u36 Z2022 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u28 Z1299 28),(R u36 Z2241 36),Z2910⟩,⟨⟨Z657,Z3955,Z657,Z657⟩,(R Z1548 u96 96),Z2383,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4031,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1812 u100 100),(R u57 Z2490 57),Z3495⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,⟨(R u85 Z1111 85),Z4143,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R Z2062 u100 100),Z2792⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),Z2276,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z722,Z3974,Z722,Z722⟩,Z1595,Z2404,(R Z3315 u96 96)⟩,⟨⟨Z924,Z4049,Z924,Z924⟩,(R u101 Z1889 101),Z2606,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z4056,Z936,Z936⟩,(R u101 Z1896 101),Z2626⟩,⟨⟨Z262,Z3775,Z262,Z262⟩,⟨(R u21 Z1131 21),Z4148,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u57 Z2076 57),Z2802⟩,⟨⟨Z501,Z3905,Z501,Z501⟩,(R u32 (R u28 Z1399 28) 32),(R u37 Z2291 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z745,Z3979,Z745,Z745⟩,(R Z1600 u96 96),Z2413,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z991 28),Z4088,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u101 Z1934 101),(R u36 Z2655 36)⟩,⟨⟨Z344,Z3820,Z344,Z344⟩,⟨(R u32 Z1191 32),Z4164,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2192,Z2840⟩,⟨⟨Z565,Z3924,Z565,Z565⟩,(R u21 Z1458 21),Z2344,(R u122 Z3090 122)⟩,⟨⟨(R u32 Z783 32),Z4001,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2436,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4116,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1987 101),Z2682⟩,⟨⟨Z406,Z3841,Z406,Z406⟩,Z1227,Z2229,(R Z2885 u64 64)⟩,⟨⟨Z621,Z3942,Z621,Z621⟩,Z1518,Z2369,Z3211⟩,⟨⟨Z805,Z4018,Z805,Z805⟩,(R u36 Z1770 36),Z2473,Z3449⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3739,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u21 Z1083 21),Z4132,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u36 Z2030 36),Z2765⟩,⟨⟨Z476,Z3878,Z476,Z476⟩,(R u122 Z1333 122),Z2253,(R u57 Z2922 57)⟩,⟨⟨Z671,Z3960,Z671,Z671⟩,(R u32 Z1558 32),Z2389,Z3293⟩,⟨⟨Z883,Z4037,Z883,Z883⟩,(R u36 Z1821 36),Z2553,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,Z4060,Z959,Z959⟩,Z1905,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z288,Z3782,Z288,Z288⟩,⟨(R u21 Z1144 21),Z4152,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2128,Z2812⟩,⟨⟨Z516,Z3910,Z516,Z516⟩,(R u32 (R u28 Z1405 28) 32),(R u101 Z2317 101),(R u57 Z3001 57)⟩,⟨⟨Z754,Z3983,Z754,Z754⟩,(R u32 Z1608 32),Z2417,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1012,Z4093,Z1012,Z1012⟩,Z1958,(R u36 Z2661 36)⟩,⟨⟨Z377,Z3824,Z377,Z377⟩,Z1198,Z2201,Z2855⟩,⟨⟨(R u28 Z579 28),Z3930,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u85 Z1487 85),Z2348,(R u57 Z3111 57)⟩,⟨⟨(R u32 Z787 32),Z4006,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u36 Z1724 36),(R Z2458 u64 64),Z3415⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1064 85),Z4120,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1997 101),Z2691⟩,⟨⟨(R u1 Z420 1),Z3860,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),(R u36 Z2234 36),Z2902⟩,⟨⟨(R Z643 u5 5),Z3947,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1533,Z2373,(R Z3234 u64 64)⟩,⟨⟨Z814,Z4024,Z814,Z814⟩,(R u36 Z1775 36),Z2480,Z3462⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3752,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u85 Z1104 85),Z4136,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z2047,Z2770⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,(R u28 Z1349 28),Z2262,(R u57 Z2926 57)⟩,⟨⟨Z697,Z3965,Z697,Z697⟩,(R u32 Z1562 32),Z2394,Z3301⟩,⟨⟨Z903,Z4042,Z903,Z903⟩,(R u36 Z1839 36),(R Z2565 u58 58),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,Z4064,Z971,Z971⟩,(R u37 Z1909 37),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z305,Z3787,Z305,Z305⟩,⟨(R u85 Z1166 85),Z4156,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R Z2140 u58 58),Z2823⟩,⟨⟨Z522,Z3915,Z522,Z522⟩,(R u28 Z1409 28),Z2332,(R u57 Z3011 57)⟩,⟨⟨Z770,Z3990,Z770,Z770⟩,(R u32 (R u28 Z1617 28) 32),Z2424,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,Z4097,Z1022,Z1022⟩,(R u37 Z1969 37),(R u36 Z2666 36)⟩,⟨⟨Z391,Z3828,Z391,Z391⟩,(R u32 Z1202 32),(R (R (R Z2220 u75 75) u105 105) u123 123),Z2862⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z3934,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u32 Z1504 32),Z2356,Z3158⟩,⟨⟨Z792,Z4010,Z792,Z792⟩,Z1729,Z2464,Z3425⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4124,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u36 Z2016 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,(R u28 Z1291 28),(R u36 Z2238 36),Z2907⟩,⟨⟨Z650,Z3952,Z650,Z650⟩,Z1545,Z2379,Z3257⟩,⟨⟨(R Z827 u96 96),Z4028,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1808,Z2485,Z3488⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨(R u85 Z1108 85),Z4140,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2057,Z2778⟩,⟨⟨Z489,Z3886,Z489,Z489⟩,(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z2271 u100 100),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z719,Z3971,Z719,Z719⟩,Z1573,Z2400,(R Z3312 u96 96)⟩,⟨⟨Z921,Z4046,Z921,Z921⟩,(R u36 Z1844 36),Z2594,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z983,Z4084,Z983,Z983⟩,(R u37 Z1915 37),(R u36 Z2650 36)⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,⟨(R u85 Z1170 85),Z4160,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R Z2165 u105 105),Z2830⟩,⟨⟨Z531,Z3920,Z531,Z531⟩,(R u28 Z1414 28),Z2340,(R u57 Z3015 57)⟩,⟨⟨(R Z776 u75 75),Z3997,(R Z776 u75 75),(R Z776 u75 75)⟩,(R u37 (R u1 Z1666 1) 37),Z2428,Z3340⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R Z1039 u92 92),Z4101,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u37 Z1974 37),Z2675⟩,⟨⟨Z402,Z3832,Z402,Z402⟩,Z1218,(R u36 Z2225 36),Z2875⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z3938,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R u32 Z1512 32),Z2362,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u32 Z796 32),Z4014,(R u32 Z796 32),(R u32 Z796 32)⟩,(R Z1760 u100 100),Z2468,Z3433⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3722,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u21 Z1079 21),Z4128,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u36 Z2023 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,(R u28 Z1300 28),Z2242,Z2911⟩,⟨⟨(R Z665 u69 69),Z3956,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1550 u96 96),Z2385,(R Z3261 u125 125)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4032,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1813 u100 100),Z2511,Z3496⟩⟩,⟨⟨⟨Z181,Z3764,Z181,Z181⟩,⟨(R u85 Z1112 85),Z4144,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R Z2063 u100 100),Z2793⟩,⟨⟨Z497,Z3899,Z497,Z497⟩,(R (R (R Z1393 u75 75) u89 89) u123 123),(R u37 Z2278 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z723,Z3975,Z723,Z723⟩,Z1596,Z2406,(R Z3316 u96 96)⟩,⟨⟨Z925,Z4051,Z925,Z925⟩,(R u101 Z1890 101),Z2615,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,Z4057,Z945,Z945⟩,(R u101 Z1898 101),Z2627⟩,⟨⟨(R Z270 u5 5),Z3776,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1133 21),Z4149,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u57 Z2080 57),Z2804⟩,⟨⟨Z502,Z3907,Z502,Z502⟩,(R u32 (R u28 Z1400 28) 32),Z2299,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z747,Z3980,Z747,Z747⟩,(R Z1601 u96 96),Z2414,Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z4089,Z992,Z992⟩,(R u101 Z1937 101),(R u36 Z2657 36)⟩,⟨⟨(R Z349 u69 69),Z3821,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1192,Z4165,Z1192,Z1192⟩,Z2193,Z2841⟩,⟨⟨Z566,Z3926,Z566,Z566⟩,Z1470,Z2345,(R u122 Z3092 122)⟩,⟨⟨Z784,Z4002,Z784,Z784⟩,(R u101 (R u65 Z1698 65) 101),Z2437,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1060 85),Z4117,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1988 101),Z2684⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1229 u96 96),Z2230,Z2888⟩,⟨⟨Z622,Z3943,Z622,Z622⟩,Z1519,Z2370,Z3225⟩,⟨⟨Z807,Z4020,Z807,Z807⟩,(R u36 Z1771 36),Z2475,Z3454⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3742,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u21 Z1085 21),Z4133,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z2031,Z2766⟩,⟨⟨Z477,Z3879,Z477,Z477⟩,(R (R Z1335 u89 89) u92 92),Z2255,(R u57 Z2923 57)⟩,⟨⟨Z677,Z3962,Z677,Z677⟩,(R u32 Z1559 32),Z2390,Z3295⟩,⟨⟨Z898,Z4039,Z898,Z898⟩,(R u36 Z1824 36),Z2560,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z4061,Z967,Z967⟩,(R u37 Z1906 37),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z289,Z3783,Z289,Z289⟩,⟨(R u21 Z1145 21),Z4153,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z2130,Z2813⟩,⟨⟨Z517,Z3911,Z517,Z517⟩,(R u32 (R u28 Z1406 28) 32),(R (R Z2325 u105 105) u125 125),(R u57 Z3002 57)⟩,⟨⟨Z760,Z3984,Z760,Z760⟩,(R u32 Z1609 32),Z2418,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z4094,Z1016,Z1016⟩,(R u37 Z1959 37),Z2662⟩,⟨⟨Z383,Z3825,Z383,Z383⟩,(R u32 Z1199 32),(R (R Z2217 u105 105) u123 123),Z2856⟩,⟨⟨Z587,Z3931,Z587,Z587⟩,(R (R Z1496 u89 89) u125 125),Z2349,(R u57 Z3112 57)⟩,⟨⟨(R u32 Z789 32),Z4007,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u36 Z1726 36),(R Z2459 u64 64),Z3418⟩⟩,⟨⟨⟨Z113,Z3712,Z113,Z113⟩,⟨(R u85 Z1066 85),Z4121,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z2000 101),(R Z2694 u100 100)⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,Z2235,Z2903⟩,⟨⟨Z645,Z3948,Z645,Z645⟩,Z1536,Z2375,(R Z3235 u64 64)⟩,⟨⟨Z816,Z4025,Z816,Z816⟩,Z1782,Z2482,Z3463⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3756,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u85 Z1105 85),Z4137,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z2051,Z2771⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,Z1353,Z2265,(R u57 Z2927 57)⟩,⟨⟨Z698,Z3967,Z698,Z698⟩,(R u32 Z1563 32),Z2395,Z3302⟩,⟨⟨Z904,Z4043,Z904,Z904⟩,(R u36 Z1840 36),(R Z2566 u58 58),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z4081,Z972,Z972⟩,(R u37 Z1910 37),Z2647⟩,⟨⟨Z308,Z3789,Z308,Z308⟩,⟨(R u85 Z1167 85),Z4157,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R Z2141 u58 58),Z2824⟩,⟨⟨Z525,Z3916,Z525,Z525⟩,(R u32 (R u28 Z1411 28) 32),Z2335,(R u57 Z3012 57)⟩,⟨⟨(R Z772 u75 75),Z3991,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u32 (R u28 Z1618 28) 32),Z2425,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z4098,Z1025,Z1025⟩,(R u37 Z1970 37),(R u36 Z2667 36)⟩,⟨⟨Z397,Z3829,Z397,Z397⟩,Z1205,(R (R (R Z2222 u75 75) u105 105) u123 123),Z2863⟩,⟨⟨(R Z613 u75 75),Z3935,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1507,Z2358,Z3166⟩,⟨⟨(R u32 Z793 32),Z4011,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1732,Z2465,Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,Z4125,Z1076,Z1076⟩,(R u36 Z2017 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z465,Z3866,Z465,Z465⟩,Z1294,Z2239,Z2908⟩,⟨⟨Z651,Z3953,Z651,Z651⟩,Z1546,Z2381,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z830,Z4029,Z830,Z830⟩,Z1809,Z2486,Z3489⟩⟩,⟨⟨⟨Z175,Z3761,Z175,Z175⟩,⟨(R u85 Z1109 85),Z4141,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R Z2058 u100 100),Z2790⟩,⟨⟨Z491,Z3895,Z491,Z491⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2273 u100 100),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z720,Z3972,Z720,Z720⟩,Z1591,Z2401,(R Z3313 u96 96)⟩,⟨⟨Z922,Z4047,Z922,Z922⟩,(R u37 Z1875 37),Z2600,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z4085,Z985,Z985⟩,Z1931,Z2651⟩,⟨⟨Z334,Z3811,Z334,Z334⟩,⟨(R u85 Z1171 85),Z4161,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2170,Z2837⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,(R u28 Z1418 28),Z2341,Z3052⟩,⟨⟨Z777,Z3998,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2430,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1040 u92 92),Z4102,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1983,Z2677⟩,⟨⟨Z403,Z3833,Z403,Z403⟩,Z1220,Z2226,(R Z2880 u64 64)⟩,⟨⟨(R Z617 u92 92),Z3939,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u32 Z1513 32),Z2365,(R Z3183 u58 58)⟩,⟨⟨(R u32 Z797 32),Z4015,(R u32 Z797 32),(R u32 Z797 32)⟩,(R Z1761 u100 100),Z2470,Z3445⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R u21 Z1080 21),Z4129,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z2025,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R u28 Z1302 28),(R u36 Z2243 36),(R u57 Z2919 57)⟩,⟨⟨(R Z668 u69 69),Z3957,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,Z2386,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4033,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1814 u100 100),Z2541,Z3500⟩⟩,⟨⟨⟨Z184,Z3769,Z184,Z184⟩,⟨Z1128,Z4145,Z1128,Z1128⟩,(R u57 Z2067 57),Z2794⟩,⟨⟨Z498,Z3900,Z498,Z498⟩,(R u32 (R u28 Z1395 28) 32),(R u37 Z2284 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z724,Z3976,Z724,Z724⟩,Z1597,Z2409,Z3317⟩,⟨⟨Z926,Z4052,Z926,Z926⟩,(R u101 Z1891 101),Z2616,Z3559⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
