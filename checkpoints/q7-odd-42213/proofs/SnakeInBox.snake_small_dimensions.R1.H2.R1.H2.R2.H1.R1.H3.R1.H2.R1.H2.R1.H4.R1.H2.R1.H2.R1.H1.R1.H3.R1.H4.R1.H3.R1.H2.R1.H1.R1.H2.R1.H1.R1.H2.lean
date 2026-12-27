import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2753180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (node (lf 53328528777241) (lf 136351522422836) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029082) (lf 16980386005)) (node (node (lf 110510650499205) (lf 3457353) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218610196615) (lf 136354475212896) (lf 96218610196615) (lf 96218610196615)) (lf 55530236715013) (lf 1892455)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 876635) (lf 139104127590573)) (node (node (lf 84628054144109948558278664) (lf 116558836432926) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638307581975) (lf 14698602707) (lf 16712007864))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 14227767363) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021021) (lf 53332690001951)) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 16913358972) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 66527500755045)) (node (node (lf 7822230220957885309074) (lf 136349106503696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 26941189333009) (lf 1712333) (lf 62129856946257)) (node (node (lf 828750302635262088) (lf 1597603) (lf 828750302635262088) (lf 828750302635262088)) (lf 828762948696850582) (lf 1761367) (lf 16980484285))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 55528088969221) (lf 16912449603) (lf 55528088969221) (lf 55528088969221)) (lf 11732412989545260630046) (lf 14967038159)) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 876603) (lf 127007083520135) (lf 66528037642281)) (node (node (lf 47830836371463) (lf 126454038577176) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 16040730831) (lf 811059)) (node (node (lf 10805813397) (lf 917539) (lf 10805813397) (lf 10805813397)) (lf 8120639541) (lf 53332287348821) (lf 925793))) (node (node (node (lf 40134925950983) (lf 3408193) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526040113757855906) (lf 14227996756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 401441) (lf 8634112179769926238370)) (node (node (lf 46730922074131) (lf 3244399) (lf 46730922074131) (lf 46730922074131)) (lf 7315267629) (lf 99135754527527676485877768) (lf 893035)) (node (node (lf 100615985488007) (lf 117658213859356) (lf 100615985488007) (lf 100615985488007)) (lf 93091568025198314593337364) (lf 123709085573265) (lf 8389566517)) (node (node (lf 105014032031895) (lf 11275165736) (lf 105014032031895) (lf 105014032031895)) (lf 136901614280857) (lf 66526426767385) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 109963377180726) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860061) (lf 16980385949)) (node (node (lf 110511187435657) (lf 3195211) (lf 110511187435657) (lf 110511187435657)) (node (lf 127004935774343) (lf 15772450916) (lf 127004935774343) (lf 127004935774343)) (lf 97926681079912863791333380) (lf 108203214755541699262988326)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1794253) (lf 1135037413930401964)) (node (node (lf 84628054252200188107194376) (lf 126454441230366) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104703966975552176150) (lf 48933972254741) (lf 8389615675))) (node (node (node (lf 4630814725) (lf 3408169) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (lf 139100905906333) (lf 123710025195735)) (node (node (lf 17043571204103) (lf 3490135) (lf 17043571204103) (lf 17043571204103)) (lf 89464347826477860678582280) (lf 47833655336967) (lf 62129454243913)) (node (node (lf 17044108140563) (lf 10200834072) (lf 17044108140563) (lf 17044108140563)) (lf 62125695672361) (lf 1941709) (lf 7584194609)) (node (node (lf 50029859676187) (lf 14228414548) (lf 50029859676187) (lf 50029859676187)) (lf 3825655861) (lf 103367511432038939215151174) (lf 16779165886))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 123158724870216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015642808479) (lf 8265145767599913156766)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 1532077) (lf 127008023044231) (lf 128108608659657)) (node (node (lf 87421443301523) (lf 136349643374616) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 16040845519) (lf 2056403)) (node (node (lf 18144022454295) (lf 16912449571) (lf 18144022454295) (lf 18144022454295)) (lf 3825541145) (lf 53332287348809) (lf 3227907))) (node (node (node (lf 40134925950981) (lf 3547567) (lf 40134925950981) (lf 40134925950981)) (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (lf 581699) (lf 107598678076773038304280644)) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (lf 11879686309) (lf 128106595147913) (lf 1941739)) (node (node (lf 6715326495144419672198) (lf 10469859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916265447603) (lf 941365585509941392) (lf 8121147495)) (node (node (lf 8191210140077751713934) (lf 138549740404776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1116994424628641944) (lf 12765696389844703002650) (lf 3522833)))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 88521357631633) (lf 125356540198966) (lf 88521357631633) (lf 88521357631633)) (lf 4094009373) (lf 16980222109)) (node (node (lf 15944059559941) (lf 3440973) (lf 15944059559941) (lf 15944059559941)) (node (lf 6715398561535624495238) (lf 15435956326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 99516071190661) (lf 83572547584016) (lf 99516071190661) (lf 99516071190661)) (lf 16040468655) (lf 1053962173398220994) (lf 13503521126143666798638)) (node (node (lf 88520954912905) (lf 11274616867) (lf 88520954912905) (lf 88520954912905)) (lf 101717107957911) (lf 12544308436063486623764) (lf 16980599003))) (node (node (node (lf 13221601413) (lf 3522857) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 15435874371) (lf 1368227) (lf 1368227)) (lf 1135011022027194524) (lf 15101321431)) (node (node (lf 113809185431687) (lf 3277151) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034123428) (lf 98530627489893313900199942) (lf 57731273269289)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 62125695639569) (lf 5436465223) (lf 958547)) (node (node (lf 120409073901723) (lf 15033720928) (lf 120409073901723) (lf 120409073901723)) (lf 3825655849) (lf 103367511432038939215052822) (lf 8389599345))) (node (node (node (lf 11208417415) (lf 3473719) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 13422690376) (lf 99517145063557) (lf 99517145063557)) (lf 860289795624386718) (lf 15101321425)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 1925295) (lf 1646665) (lf 128108608430249)) (node (node (lf 100615985504407) (lf 10940022812) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 53331750412361) (lf 1728691)) (node (node (lf 34636696838159) (lf 11274838056) (lf 34636696838159) (lf 34636696838159)) (lf 101717107974313) (lf 48934106505241) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 14362214486) (lf 56628540153895) (lf 56628540153895)) (lf 1630403) (lf 130307766132933)) (node (node (lf 46730922074117) (lf 3539315) (lf 46730922074117) (lf 46730922074117)) (lf 15906218149) (lf 1044945627757707400) (lf 1941613)) (node (node (lf 7896026205551422750854) (lf 10603487262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163571364) (lf 6107603027) (lf 7986798647)) (node (node (lf 2214846493) (lf 109963242962996) (lf 2214846493) (lf 2214846493)) (lf 8254906427) (lf 14698569883) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954577) (lf 136351656640566) (lf 123705863954577) (lf 123705863954577)) (lf 68723570745373) (lf 1826911)) (node (node (lf 9887797121271134789636) (lf 3391829) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1384489) (lf 1925232) (lf 1384489) (lf 1384489)) (lf 125908377182341) (lf 1071984270166769830)) (node (node (lf 117110136348821) (lf 109960827043856) (lf 117110136348821) (lf 117110136348821)) (lf 12819226767) (lf 7315497029) (lf 131407143362735)) (node (node (lf 720660063086346376) (lf 12214255651) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642841239) (lf 14295916741) (lf 2072701))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 917571) (lf 29140078370853) (lf 29140078370853)) (lf 4228309039) (lf 15101321375)) (node (node (lf 82209907429036952849072140) (lf 3408225) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 385069) (lf 127007486189767) (lf 66527500738633)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 97318457409704) (lf 7449731143) (lf 974899)) (node (node (lf 33537051025429) (lf 15436374118) (lf 33537051025429) (lf 33537051025429)) (lf 66524279136297) (lf 122060220809366) (lf 1024113))) (node (node (node (lf 1122313) (lf 3244349) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 516145) (lf 123709957996704)) (node (node (lf 14161240211) (lf 3539303) (lf 14161240211) (lf 14161240211)) (lf 1417261) (lf 99135754527527676485877828) (lf 136904835670185)) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 53331750363153) (lf 8121131093)) (node (node (lf 86441664369572614550765582) (lf 117659019165736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 66526426865737) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3260743) (lf 92919001325703) (lf 92919001325703)) (node (lf 56628540137479) (lf 126458870415456) (lf 56628540137479) (lf 56628540137479)) (lf 46734412161093) (lf 1062977070778040484)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 745549) (lf 68726792429645)) (node (node (lf 18143619768329) (lf 100066161770526) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 6107586579) (lf 113643491687329514818043960)) (node (node (lf 53328528793617) (lf 125356405981236) (lf 53328528793617) (lf 53328528793617)) (lf 16845873339) (lf 16980336853) (lf 3424537))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 138550545711156) (lf 2214830097) (lf 2214830097)) (lf 1548349) (lf 15101239453)) (node (node (lf 92919001325701) (lf 3490121) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 57731273252903)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 3154436111) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 84628054252200188107210772) (lf 117658348077086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93694038668630720082395158) (lf 14430134419) (lf 16712007864))) (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (node (lf 725166411895472272) (lf 14228676692) (lf 725166411895472272) (lf 725166411895472272)) (lf 103915996946589) (lf 52232909938719)) (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 89462576903014139050622984) (lf 16643981424) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47834058006599) (lf 57731273498697)) (node (node (lf 7822230220957683957892) (lf 138548129792016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695688745) (lf 15906513101) (lf 62129856946225)) (node (node (lf 1269787) (lf 13422362659) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 48934106587207) (lf 139105000063164))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 122609976598687)) (node (node (lf 7674638247921714299016) (lf 3342691) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 10994736881380318609442) (lf 127008023109831) (lf 62129453998121)) (node (node (lf 47832447049751) (lf 10201423896) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 14027448463) (lf 679987)) (node (node (lf 12684894365) (lf 1335408) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 48934106603593) (lf 3162371))) (node (node (node (lf 40133315338245) (lf 3440961) (lf 40133315338245) (lf 40133315338245)) (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806195463340117327904) (lf 1876069)) (node (node (lf 29139004465171) (lf 3285391) (lf 29139004465171) (lf 29139004465171)) (lf 4094009381) (lf 99135754527527676485861384) (lf 909419)) (node (node (lf 118208171532423) (lf 123155772080156) (lf 118208171532423) (lf 118208171532423)) (lf 93091568007182266614972436) (lf 123709085556937) (lf 7852564565)) (node (node (lf 8191075032088930599054) (lf 15771959336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136901614182553) (lf 1794139) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 116560447045686) (lf 6509830169) (lf 6509830169)) (lf 4094074925) (lf 16980287693)) (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875364007) (lf 15301738596) (lf 127005875364007) (lf 127005875364007)) (lf 97926681115943859833552900) (lf 108203214782563847118569510)) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (lf 91277957943850287122137102) (lf 1695939) (lf 1957999)) (node (node (lf 88520954929301) (lf 10604118046) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407757334) (lf 64327403610133) (lf 8255135803))) (node (node (node (lf 10000343173) (lf 3424553) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (lf 851282596235411612) (lf 15101321435)) (node (node (lf 25840603766799) (lf 3539287) (lf 25840603766799) (lf 25840603766799)) (lf 89464347826477860678565896) (lf 56629748359175) (lf 62129454243881)) (node (node (lf 30238247673875) (lf 10939990040) (lf 30238247673875) (lf 30238247673875)) (lf 7583703085) (lf 1679501) (lf 111225344864161882050265136)) (node (node (lf 10404369013426501148690) (lf 14362001443) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772813353) (lf 103366625961301253300994070) (lf 16779034814))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 12819292335) (lf 1843297)) (node (node (lf 3422724115) (lf 3457381) (lf 3422724115) (lf 3422724115)) (lf 1925293) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 16040714383) (lf 2056371)) (node (node (lf 34636831121431) (lf 16912769148) (lf 34636831121431) (lf 34636831121431)) (lf 8120639529) (lf 66526963769431) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 680003) (lf 107598678076773038304280612)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 12685025453) (lf 128106595131529) (lf 1958123)) (node (node (lf 7895918115861830975622) (lf 10469900316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973740181) (lf 1008921229322190992) (lf 8121147479)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 1827035) (lf 3358995)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 126456051843126) (lf 123705863954589) (lf 123705863954589)) (lf 8389107741) (lf 1008926177527169180)) (node (node (lf 24740957921293) (lf 3211601) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707362447522) (lf 136354877866086) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 117111478853765) (lf 1071984270166999238)) (node (node (lf 117108257235077) (lf 98965710602256) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 101715631349909) (lf 11275624488) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091751) (lf 102762974708232082422267924) (lf 16980598971))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 15436636262) (lf 1466531) (lf 1466531)) (lf 1564735) (lf 123710025162911)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 66528037642341)) (node (node (lf 47830836387863) (lf 10201096216) (lf 47830836387863) (lf 47830836387863)) (lf 7583703057) (lf 6376005711) (lf 958515)) (node (node (lf 981886983952629915) (lf 15301640227) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825655833) (lf 103367511432038389123694614) (lf 8389599329))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 136352864600136) (lf 125906229469349) (lf 125906229469349)) (lf 4228358177) (lf 15101321377)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 1532067) (lf 44535120453701) (lf 136904835899593)) (node (node (lf 118208171548823) (lf 92369446043676) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 62127843434569) (lf 137454121795762)) (node (node (lf 86440483642843358226989070) (lf 13087604776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 101717107974297) (lf 66526426882073) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613383) (lf 136353804124246) (lf 56627600613383) (lf 56627600613383)) (lf 1728707) (lf 130307766132901)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 1044949476249747592) (lf 68727060930661)) (node (node (lf 1253401) (lf 10940039198) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 5704933395) (lf 7986667575)) (node (node (lf 2214846489) (lf 116560312827956) (lf 2214846489) (lf 2214846489)) (lf 8254873627) (lf 15101288661) (lf 3211543)))) (node (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 138550679928886) (lf 88521223381137) (lf 88521223381137)) (lf 95509714816837451367415836) (lf 53332690034775)) (node (node (lf 86321394720901) (lf 3424597) (lf 86321394720901) (lf 86321394720901)) (node (lf 26940786663461) (lf 16643981419) (lf 26940786663461) (lf 26940786663461)) (lf 7822338331541218279556) (lf 1071983720075411622)) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (lf 16040583343) (lf 5167947789) (lf 16040714415)) (node (node (lf 828750302635278484) (lf 12215148598) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 117112149942421) (lf 8389615725))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 1597552) (lf 55528357437477) (lf 55528357437477)) (lf 4228309023) (lf 14967070935)) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 483373) (lf 113812943986823) (lf 66527500738601)) (node (node (lf 30238650327059) (lf 117657945423896) (lf 30238650327059) (lf 30238650327059)) (lf 97318457409680) (lf 5302181903) (lf 1007715)) (node (node (lf 10478020867438799962132) (lf 1925155) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 66524279136281) (lf 118211594469526) (lf 1024097))) (node (node (node (lf 40133315338247) (lf 3211583) (lf 40133315338247) (lf 40133315338247)) (node (lf 125905692565637) (lf 125358553464916) (lf 125905692565637) (lf 125905692565637)) (lf 516129) (lf 6913040483)) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288703013) (lf 99135164195684672269221896) (lf 1117020816129425576)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 62127843385361) (lf 8121131061)) (node (node (lf 105014166282395) (lf 123156577386536) (lf 105014166282395) (lf 105014166282395)) (lf 136901614297241) (lf 48933972287513) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 110511187370119) (lf 110511187370119)) (node (lf 88858040197222780681601030) (lf 15033262176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530505183301) (lf 1044961022799544484)) (node (node (lf 46732801122309) (lf 3473785) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 876621) (lf 68726792429613)) (node (node (lf 48929945329673) (lf 10603749406) (lf 48929945329673) (lf 48929945329673)) (lf 1499191) (lf 14430150867) (lf 2040040)) (node (node (lf 6509830175) (lf 126455917625396) (lf 6509830175) (lf 6509830175)) (lf 12819325107) (lf 14698586269) (lf 3473689))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6509830173) (lf 12214362166) (lf 6509830173) (lf 6509830173)) (lf 4094124085) (lf 16980385997)) (node (node (lf 110511187370117) (lf 3539273) (lf 110511187370117) (lf 110511187370117)) (node (lf 100616656707719) (lf 126459138850916) (lf 100616656707719) (lf 100616656707719)) (lf 55531042021381) (lf 108203214782563847118798918)) (node (node (lf 99516339626131) (lf 3342715) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 1695949) (lf 1135037413930598604)) (node (node (lf 84628054252196339615170568) (lf 123155906297886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407855654) (lf 8043744303020015894674) (lf 2056315))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 14362001475) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 52232641437727)) (node (node (lf 918828892453707908) (lf 3408215) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 89464347826477860678582308) (lf 16912449648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630151028807) (lf 57731273498665)) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288703017) (lf 1679557) (lf 7584211025)) (node (node (lf 17044376608787) (lf 13423108168) (lf 17044376608787) (lf 17044376608787)) (lf 855784546461073558) (lf 48934106488855) (lf 16846282943))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 55528894275589) (lf 116561655005256) (lf 55528894275589) (lf 55528894275589)) (lf 12819325111) (lf 14967038111)) (node (node (lf 7674638256168252833928) (lf 3375461) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433773) (lf 118211393151111) (lf 66527500509225)) (node (node (lf 47832446984199) (lf 15771828248) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 14966972615) (lf 111830139851395718072385586)) (node (node (lf 6936696433977169445004) (lf 16643981347) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524279119913) (lf 66526426882133) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 3506497) (lf 22541666164741) (lf 22541666164741)) (node (lf 8412526037914533249156) (lf 138552693194836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 55531981545509)) (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (lf 3020201997) (lf 128106595147973) (lf 876643)) (node (node (lf 118209782210711) (lf 125354795368476) (lf 118209782210711) (lf 118209782210711)) (lf 93091568025196665124454420) (lf 123709085556881) (lf 7852564533)) (node (node (lf 8191210140627843104918) (lf 11275206696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 833265998702641304) (lf 8255168603) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 117659958689846) (lf 6509830161) (lf 6509830161)) (lf 4094074909) (lf 14295867549)) (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427527) (lf 136354743648356) (lf 127005338427527) (lf 127005338427527)) (lf 117111747322053) (lf 128108608643271)) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 1794255) (lf 62129856897071)) (node (node (lf 101715094462613) (lf 136350046027806) (lf 101715094462613) (lf 101715094462613)) (lf 93696104730988573316399126) (lf 12544308436063486623812) (lf 13946297033705294348346))) (node (node (node (lf 11074084997) (lf 3457321) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 15301640259) (lf 811043) (lf 811043)) (lf 1135011022429913244) (lf 123710025195679)) (node (node (lf 43432789811215) (lf 3359067) (lf 43432789811215) (lf 43432789811215)) (lf 128105521160329) (lf 56630687948871) (lf 66527500755017)) (node (node (lf 47830433718291) (lf 92369177608216) (lf 47830433718291) (lf 47830433718291)) (lf 3288670225) (lf 15906480269) (lf 974965)) (node (node (lf 87421711769747) (lf 14362632278) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813337) (lf 103367511432038939215151126) (lf 15973728446))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 126457259802696) (lf 95119098552453) (lf 95119098552453)) (lf 12819292319) (lf 6510338129)) (node (node (lf 5570224147) (lf 3506533) (lf 5570224147) (lf 5570224147)) (lf 1433763) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 118207768879251) (lf 86871887822876) (lf 118207768879251) (lf 118207768879251)) (lf 92484965266054652776169490) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 34636696870935) (lf 98967321215016) (lf 34636696870935) (lf 34636696870935)) (lf 8120639513) (lf 53332287348761) (lf 3260675))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003282983) (lf 14362173526) (lf 56628003282983) (lf 56628003282983)) (lf 811075) (lf 107598678058756990325784612)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 15906250925) (lf 1044949476249747652) (lf 1925347)) (node (node (lf 7896026205551489900690) (lf 136349911810076) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 103916265447589) (lf 1728595) (lf 8121147447)) (node (node (lf 18144022470681) (lf 12080144436) (lf 18144022470681) (lf 18144022470681)) (lf 4228358203) (lf 1794259) (lf 3522835)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 12214689846) (lf 88521357598865) (lf 88521357598865)) (lf 33538661785629) (lf 1135030266031079580)) (node (node (lf 42333143965709) (lf 3342673) (lf 42333143965709) (lf 42333143965709)) (node (lf 8486285992611741450374) (lf 138553901154406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571875973) (lf 1071984270166999206)) (node (node (lf 117110136316053) (lf 100065222246416) (lf 117110136316053) (lf 117110136316053)) (lf 11745419407) (lf 5436448837) (lf 16040911055)) (node (node (lf 101715631349897) (lf 12080021539) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091735) (lf 12544308434414017740820) (lf 2056411))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (node (lf 1859747) (lf 1925187) (lf 1859747) (lf 1859747)) (lf 4228341815) (lf 15101321423)) (node (node (lf 113810124955783) (lf 3342687) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123400) (lf 98531217821735768159698950) (lf 62129454227529)) (node (node (lf 30238247673863) (lf 13087473688) (lf 30238247673863) (lf 30238247673863)) (lf 97318524493969) (lf 7449747535) (lf 974947)) (node (node (lf 981886983818403986) (lf 15302156388) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639543) (lf 122609976631447) (lf 1024121))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 125905424130181) (lf 138551887888456) (lf 125905424130181) (lf 125905424130181)) (lf 516157) (lf 123710025113761)) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (lf 1925307) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 100615582834823) (lf 98966515908636) (lf 100615582834823) (lf 100615582834823)) (lf 12550856883) (lf 53331750395977) (lf 8389599349)) (node (node (lf 86441664369572614550798358) (lf 109962437656616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297269) (lf 53332287332425) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 3211591) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 1859779) (lf 128108474179749)) (node (node (lf 29139004465157) (lf 3375481) (lf 29139004465157) (lf 29139004465157)) (lf 15906218125) (lf 1044949476249731208) (lf 62129722662989)) (node (node (lf 18143619768341) (lf 92369580261406) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 6107619411) (lf 2039929)) (node (node (lf 53328528793625) (lf 117659824472116) (lf 53328528793625) (lf 53328528793625)) (lf 94905178124558541550665754) (lf 16980386011) (lf 3375385)))) (node (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 13422362691) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 53332690034719)) (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (node (lf 22542605918217) (lf 16644923512) (lf 22542605918217) (lf 22542605918217)) (lf 8412634141899923931268) (lf 1908841)) (node (node (lf 6641530511650192507012) (lf 125353990062096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452239) (lf 12249124497688531337228) (lf 1076488969238724782)) (node (node (lf 828746454143238280) (lf 1597475) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552530086) (lf 14295802005) (lf 14020088513050675347516))) (node (node (node (lf 2617319431) (lf 3522863) (lf 2617319431) (lf 2617319431)) (node (lf 29139809902597) (lf 16643981379) (lf 29139809902597) (lf 29139809902597)) (lf 4228243487) (lf 122610245099679)) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 876589) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 47830836371475) (lf 123155503644696) (lf 47830836371475) (lf 47830836371475)) (lf 97318457376912) (lf 14027448519) (lf 1007667)) (node (node (lf 10478020867438799962124) (lf 1335403) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 3825639465) (lf 122060220711062) (lf 991345))) (node (node (node (lf 22541666164743) (lf 3350935) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229436549) (lf 126458065109076) (lf 125906229436549) (lf 125906229436549)) (lf 499761) (lf 106993846205060452603936802)) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (lf 4094042157) (lf 99135754491495030974873608) (lf 1049465172316979368)) (node (node (lf 118208171532435) (lf 109961632350236) (lf 118208171532435) (lf 118208171532435)) (lf 93089501971846011145191444) (lf 101553901350691461298487312) (lf 8389566565)) (node (node (lf 105014166282391) (lf 125355600674856) (lf 105014166282391) (lf 105014166282391)) (lf 101716973658265) (lf 66526426865689) (lf 3383707))) (node (node (node (lf 110512261111943) (lf 3375433) (lf 110512261111943) (lf 110512261111943)) (node (lf 88859811120685952352403462) (lf 15772418144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042054213) (lf 1062975421309026468)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 745551) (lf 110016824881924623630434348)) (node (node (lf 48930482233353) (lf 13087522846) (lf 48930482233353) (lf 48930482233353)) (lf 34638307680279) (lf 14698586323) (lf 16712007864)) (node (node (lf 18143888220177) (lf 12080472116) (lf 18143888220177) (lf 18143888220177)) (lf 12819325083) (lf 16980336797) (lf 3490073))))) (node (node (node (node (node (lf 1106053) (lf 3440925) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 13087719478) (lf 2214797329) (lf 2214797329)) (lf 4094124061) (lf 15101173917)) (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005875314855) (lf 15301697636) (lf 127005875314855) (lf 127005875314855)) (lf 97926090784102505085681668) (lf 108203214782563847118798886)) (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 4228243471) (lf 1679555) (lf 1067481769849749676)) (node (node (lf 84628054252200188107210760) (lf 125354929586206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855638) (lf 1744981) (lf 8389615707))) (node (node (node (lf 4630683653) (lf 3375401) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 14362894422) (lf 303139) (lf 303139)) (lf 139100905971869) (lf 12913153249393756454942)) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 89464347826474012186542088) (lf 138555109113976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687899719) (lf 66528037642343)) (node (node (lf 1237015) (lf 86871619387416) (lf 1237015) (lf 1237015)) (lf 26941055115281) (lf 15906480325) (lf 7584194641)) (node (node (lf 32437673631771) (lf 14227767331) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 52232641372183) (lf 16779165918))) (node (node (node (lf 9597689991) (lf 3473717) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 14966972575)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 1417379) (lf 127007486173319) (lf 136904835916005)) (node (node (lf 84022336846697872777953286) (lf 10201464856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187603) (lf 16040714439) (lf 2056419)) (node (node (lf 1302559) (lf 16644333688) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 48934106603545) (lf 3195139))) (node (node (node (lf 40133852209157) (lf 3522881) (lf 40133852209157) (lf 40133852209157)) (node (lf 8412526040113556504708) (lf 123159664394326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 7315234853) (lf 128107132035271) (lf 1007723)) (node (node (lf 118209782145159) (lf 126454307012636) (lf 118209782145159) (lf 118209782145159)) (lf 93091568025198314593222676) (lf 123709085524113) (lf 7852433461)) (node (node (lf 8191210140627843072142) (lf 136350717116456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1116994424628740264) (lf 8255135771) (lf 3490065)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 123157516910646) (lf 88521357631641) (lf 88521357631641)) (lf 8389107765) (lf 16980287645)) (node (node (lf 7379454313395251101828) (lf 3342667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298439) (lf 138553766936676) (lf 127005875298439) (lf 127005875298439)) (lf 125907840344261) (lf 131407277777095)) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 1794243) (lf 13503521126143666995278)) (node (node (lf 101715631349911) (lf 138549069316126) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091763) (lf 12544182333624451366932) (lf 2072827))) (node (node (node (lf 13221568645) (lf 3506473) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 15302418532) (lf 1351843) (lf 1351843)) (lf 1135011022429847708) (lf 123710025162959)) (node (node (lf 9961593105864873598982) (lf 3211615) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 6789194545579406164104) (lf 56630687883271) (lf 66527500754985)) (node (node (lf 17044108140551) (lf 98966247473176) (lf 17044108140551) (lf 17044108140551)) (lf 7583703081) (lf 1695823) (lf 958563)) (node (node (lf 102815008792731) (lf 15033172003) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 103367511405016791359471638) (lf 137454927200446))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 13422649416) (lf 125905692598437) (lf 125905692598437)) (lf 12819226783) (lf 12986944728738332016672)) (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1532079) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 87421443301511) (lf 10469269532) (lf 87421443301511) (lf 87421443301511)) (lf 12282405043) (lf 1712209) (lf 1859763)) (node (node (lf 52228882915351) (lf 100066832859176) (lf 52228882915351) (lf 52228882915351)) (lf 66524279021593) (lf 66526426882121) (lf 3293443))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239321546759) (lf 15772336214) (lf 30239321546759) (lf 30239321546759)) (lf 1614019) (lf 107598678076773038304034852)) (node (node (lf 29138736029701) (lf 3473779) (lf 29138736029701) (lf 29138736029701)) (lf 12684992677) (lf 936859236700815496) (lf 2056427)) (node (node (lf 7896026205551489900678) (lf 138548935098396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996881045) (lf 5839167571) (lf 7986798679)) (node (node (lf 18144022470673) (lf 13087703092) (lf 18144022470673) (lf 18144022470673)) (lf 8254890043) (lf 1794203) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 12214730806) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 1135026967093543068)) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8486322024707295297670) (lf 917611) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840311429) (lf 1044962122311188646)) (node (node (lf 99516339626117) (lf 9664225296) (lf 99516339626117) (lf 99516339626117)) (lf 16040452263) (lf 7315529805) (lf 16040911023)) (node (node (lf 6789122479188201341064) (lf 12080930868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 12544308436063486509076) (lf 2056379))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1597547) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 123710025097375)) (node (node (lf 927837190414786694) (lf 3375457) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034107016) (lf 118211393167559) (lf 62129454227497)) (node (node (lf 47830433718279) (lf 109961363914776) (lf 47830433718279) (lf 47830433718279)) (lf 97318390276241) (lf 6375989319) (lf 974931)) (node (node (lf 1286173) (lf 15435874339) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 122060220809414) (lf 8389533793))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (lf 4228259873) (lf 15101206689)) (node (node (lf 14161207443) (lf 3506535) (lf 14161207443) (lf 14161207443)) (lf 1053944579064430754) (lf 57729259986953) (lf 128108474212521)) (node (node (lf 118207768879239) (lf 100066027552796) (lf 118207768879239) (lf 118207768879239)) (lf 12282388627) (lf 62128917192777) (lf 8121131109)) (node (node (lf 86441664369572614550798350) (lf 116559507521576) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 101717107875993) (lf 53332287332377) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 3227975) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628003266567) (lf 125359358771296) (lf 56628003266567) (lf 56628003266567)) (lf 1613893) (lf 1062977070778040516)) (node (node (lf 46731190509573) (lf 3408249) (lf 46731190509573) (lf 46731190509573)) (lf 8707709976289488437388) (lf 647245) (lf 62129722662957)) (node (node (lf 13745439023113) (lf 98966650126366) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 5839151123) (lf 8121032761)) (node (node (lf 2214846481) (lf 123157382692916) (lf 2214846481) (lf 2214846481)) (lf 12819341499) (lf 15101288605) (lf 3408153)))) (node (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 123705863938193) (lf 13423370312) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021045) (lf 53332690001999)) (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 16912449643) (lf 57727112241161) (lf 57727112241161)) (lf 8412670172895966150788) (lf 62129454243941)) (node (node (lf 7822122132367603810436) (lf 9664593936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 14027432133) (lf 7584211053)) (node (node (lf 828750302635278472) (lf 1335363) (lf 828750302635278472) (lf 828750302635278472)) (lf 855785096552530070) (lf 117112082825364) (lf 139105067180221))) (node (node (node (lf 4764803079) (lf 3277107) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 16644595832) (lf 55528894308389) (lf 55528894308389)) (lf 34638307647519) (lf 14967070879)) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (lf 483375) (lf 118210990497927) (lf 66528037642313)) (node (node (lf 47832446984211) (lf 125354526933016) (lf 47832446984211) (lf 47832446984211)) (lf 97318323159184) (lf 14966989007) (lf 811091)) (node (node (lf 10478020867438799912972) (lf 1925283) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 3825639449) (lf 999917328870719638) (lf 991329))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 40133852209159) (lf 40133852209159)) (node (lf 6641602578041397330052) (lf 15772319828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 499745) (lf 15504023779)) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (lf 3288702989) (lf 99135754527523827993837576) (lf 1117020816129196200)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025198314593337380) (lf 123709085573321) (lf 8389566549)) (node (node (lf 105014166282383) (lf 126455112319016) (lf 105014166282383) (lf 105014166282383)) (lf 136901614280873) (lf 53332287234073) (lf 3178761))) (node (node (node (lf 84122371432581) (lf 3408201) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059377319) (lf 15033303136) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692805) (lf 1062977070777794724)) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 876623) (lf 139104127590605)) (node (node (lf 84626873552489231146975240) (lf 109961766567966) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 30239992635415) (lf 14295916691) (lf 2039992)) (node (node (lf 2214830105) (lf 12080513076) (lf 2214830105) (lf 2214830105)) (lf 16845889723) (lf 15101239501) (lf 3522841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x273a3c6c6e70f19 0x16a2554c3cb076a 0x16a2555c4a70b92 0x285a556c4ad0c3e) (w 0x62557ca130d4e 0xe7a558c07500fe 0x15bc2d64ab3869e 0x1ec0428018956b)) (q (w 0x2ae648488c6956f 0x16ae2d887370b55 0x61c3fa87dd1146 0xd822d8c6210b9a) (w 0x2aee1a1876701e6 0x228a55ec6410b6d 0x2b0643e8abf921e 0x214c34487410711))) (q (q (w 0x22a43eb87d911aa 0x1ac413885ab114e 0x21323ebc773094e 0x2b163fa8ac3921e) (w 0x3cc1a18183070e 0x241e4848906958f 0x2b2609c85c70305 0x144405280b10185)) (q (w 0x2b363a487a69597 0x16b4567cabf0fe9 0x1ce43a185ac95a3 0x50c1a1838695a7) (w 0x15bc2e1859095ab 0x2b660a985b895af 0x1dcc2e181430b5d 0x12dc2de4adb8ade)))) (q (q (q (w 0x124c2cf4add8c5e 0x3ac1b04adf8236 0x1d0c39883bf081a 0x2b8e10b819e95c3) (w 0x2012572c65b0d09 0xf843c148059212 0x2ba636c878295cf 0x2bae451890f112d)) (q (w 0x2bb642288f9100d 0x1d12577c90910c1 0x279a475c7dd11d6 0x1dea578c3dd07c2) (w 0x29245408af38d9a 0x23e44224af594f2 0x276c5748a80908b 0x12fc02b4af79492))) (q (q (w 0x235447488a695f3 0x2bf6561884095f7 0xe7a57fc44d0745 0x242444c4b01889a) (w 0x24fc36989489607 0x1b5c33b4b05926e 0xebe1d78362960f 0x2bb60df8aed06c9)) (q (w 0x22f2584c4bd0d2d 0x2bbc42148bd917e 0x2c2e1ae8aef88c6 0xfce2f383f30355) (w 0x179e3ea884306c5 0x226a586c4bd0b75 0x1654403c80711f2 0xae4057489b837e))))) (q (q (q (q (w 0x27341f18a00815f 0x1e3c3d14b0f95e2 0x2c4e25f85bc9623 0xf7c5744b158c8a) (w 0x51e3f98146962f 0xd9a3f9cac310bd 0x118c3998863108a 0xc0c1c248459616)) (q (w 0x21341c24307860e 0xebe1a183ae9617 0xd761b3873306b9 0x20221b3c74b0f45) (w 0xbc416b48098fb2 0x20e4459888c9633 0x165a58dc2c30a06 0x15a2c7c58f0e62))) (q (q (w 0x1d043364597850a 0x2b663228ad8963b 0x2c7e4e683d713d5 0x2c7c1ee83d3139d) (w 0x13c428f84f2963f 0x2c8e17482d69643 0x62592c9091085 0x2862593c9c7147e)) (q (w 0x2122594c3d707c6 0x2cb644f8b2b917e 0x2cc62c98b2f86c6 0x2cce46588e91139) (w 0x24fa59ac66d0b26 0xdca59bc9470d66 0x111416b4b39884e 0x2cf645f889e9677)))) (q (q (q (w 0x1df259fc7671661 0x83c4c24b4187be 0x8c41594b43843a 0x18a45894b45845e) (w 0x2d1e31985bc9627 0x23145a4c90f11a1 0x2d363a185929697 0x196241cc8390585)) (q (w 0x2a025a7c2170c72 0xcea5a8c9db07c6 0xad4159844b05d2 0x1b441438b538746) (w 0x2d5e3de894696ab 0x25f64b9897d0031 0x6259cc34f1671 0x242a5acc1550296))) (q (q (w 0x2240cc490b91f2 0x1a46348877a96b7 0x2d7649c83e113e5 0x2d7e49783d51261) (w 0x2d7c1ed83e113d5 0x210c484882896bf 0x1adc1af82a516c3 0x6825b1c23f065e)) (q (w 0x23e44314b658216 0x1f6c455482b9056 0x19ea5b3c8550b66 0x1d0c1b04b698922) (w 0x2db60fd892696d7 0x1e9a5b7c2370549 0x1bc4884b718f1e 0x2dd647987c896e7)))))) (q (q (q (q (q (w 0x1c225bbc005106e 0x2de633b867b05e2 0x2dee20f842505ad 0x140c0028b751115) (w 0x2df6479888a96eb 0x21fa5bfc34f06e9 0x19da5c0c8991212 0x1bfc33c4b838dfe)) (q (w 0x2e1e1a18384970b 0x10a416b4b898752 0x1f4c3e844218842 0x1f4e1a980da8fa3) (w 0x16345c5c73f0cd1 0x231e3ea8899118e 0xbbc16b4b8d90fe 0x2acc1ba83730886))) (q (q (w 0xd543a94b8f869e 0x2e4e45f88a89723 0x8fc1524b9590a6 0xb5a5ccc6b7172f) (w 0x3e42c84b9b86aa 0x1af43364b9d8ece 0x103c55d4b9f847e 0x227c3ec8849075a)) (q (w 0x15bc3b985a88fb3 0x16ae5ca85aa9743 0xb5a56ac77315a9 0xcbc1544ba38f2e) (w 0x2e9e5ca8388974b 0x220a2d8c1330b61 0x2ea64178883917e 0x1ffa5d5c2a909c2)))) (q (q (q (w 0xecc4f547ff8fb6 0x11f42c64bad877e 0x2ec60768954975f 0x1f263e587c90009) (w 0x136a3e5c7dd1615 0x164226dc58f1702 0x1af426f4b0b8e86 0x6be0d781e49767)) (q (w 0x2eca5dac06b030d 0x11f44fc4bb380e2 0x11f45044bb793e2 0xd3c1b84bb99422) (w 0x20c63ed88309777 0x21525dec8850552 0xa0c16b48558fb6 0x155c36184e0977f))) (q (q (w 0xeb41a183628aaf 0x1f6c4254bc181e6 0x212e5bb82c28fb7 0x2dfa5bbc2591775) (w 0x20dc1614bc387aa 0x2f163a08384906f 0x140a5e3c6bd1515 0x107416b488b9116)) (q (w 0xda43a9441d8846 0x239e47488e69793 0x2f2e23e86b509b1 0x1fda5e6c7c11549) (w 0x624421c8431212 0x2f4655c887e979f 0x25725ccc32f1731 0x2ae44144bd381da))))) (q (q (q (q (w 0x2f5e019837297ab 0xd8a5ecc2ef06e5 0x22025edc76701e6 0x2f763fd888191d2) (w 0x6225d8c0f31761 0xf545dd4bdf97ba 0x1c45ef855697c3 0x2f7e1ea8ab28aaf)) (q (w 0x136a5f1c7010cf1 0x2c0c3fb44db81da 0x1f143e1800497cb 0x1f161d98a1a8f87) (w 0x1f563ea88990b21 0x21025f3c3d50f01 0x23a44164be9957e 0x1eb25f5c7fb105b))) (q (q (w 0x2b3c2d74bed8866 0x15bc3b981391592 0x2fc65d385ae97df 0x2e8a5f9c7db17b5) (w 0x2f940c14ba38dde 0x2f942c84bf58b22 0x89c1158bda97ef 0x2fee09a818697f3)) (q (w 0x2ff61d983c9139d 0x1fe22d8c1f50b61 0xe2a3fcc86311f2 0x1ea2431c7730876) (w 0x1ce41c14bff8f1e 0xe2e21983838716 0x285a600c61916e1 0x4cc4bc4c038f82)))) (q (q (q (w 0x301e1a18388980b 0x2f32604c4990cf5 0x1d0c2d74bcd8f76 0xfe61fc842e9817) (w 0x303611f86bd054d 0x1f763ee884d0711 0x2cac1b04c0f8262 0x61a595c72d0ffa)) (q (w 0x1c46064c1197ba 0x15fc1ab8752981b 0x30563e089fe9827 0x23343374c1787c2) (w 0x1fc0604c19917e 0x306487882680ff 0xcb4491484d909a 0x2fc63b98bf09837))) (q (q (w 0x2e2260ec3e30f05 0x15ec2dc4c1f8876 0x1fe04d807e9843 0x16ba04dc08d0341) (w 0xe363b9838d172a 0x10c2177c2ef085d 0x29fa216c42d0592 0x308e54184318f72)) (q (w 0x29c2612c7b9142d 0x171c4fa4c278f72 0xd82614c92f13e6 0x1ee45414afd95fa) (w 0x19ec29386789857 0xaa45d484de985b 0x2ea6038847d0bb6 0x167a617c8310549))))))) (q (q (q (q (q (q (w 0x1cd43344c318af6 0xd8c3a0866a9867 0xaa45f58188986b 0x2fba61bc0710d86) (w 0x1c41544bef8b8e 0x1a1261dc6c31873 0x30fe2d78c3d8e7e 0x1382620c0ed12ad)) (q (w 0x6a458d4c438ab6 0x197c34b4c45834e 0x1c0b54c478d8e 0x2e04271416b8012) (w 0x242e48588c89703 0x2f82624c62f0b6d 0x16da5ebc34f17ae 0x16ea625c5810c52))) (q (q (w 0x2c9a626c15f0b06 0x2bac2c84c4f82be 0x1ac48c4c51956a 0x18e43d5491980e2) (w 0x6065fb818098a7 0x1e025fbc7630b25 0x98c1b84c558da6 0x234a62bc2c906a2)) (q (w 0x1541d04c599212 0x2f4426f4c5b80a6 0x317639f868897a3 0x1a5262fcac109bd) (w 0x1b343c04c618cbe 0x2b5c57585ae98c7 0x15bc3b784a70b86 0x684016837498cb)))) (q (q (q (w 0x235c344402d8222 0xe344548741117e 0x23221c6c76f0b5e 0x242c33548a991f2) (w 0x1d7437d823b0f3a 0x235e45f88cc9193 0x1e8a47ccb330cd1 0x23a446a490b8de2)) (q (w 0x226662c889891ab 0x15bc5db85c30b25 0x18cc32c4c5989a2 0x106620c88c898cf) (w 0x2d92060c0c111a1 0x2ac62248c9810a 0x2d9638587a691a3 0x165244fcc19113d))) (q (q (w 0xac0474c19965a 0x67c0cd83a10096 0x232e47488ca98d3 0xdd41b983f705dd) (w 0x66c0808ab085df 0xe72474c221033e 0x31742d74ab18516 0x31ae55f88f498bb)) (q (w 0x19b2636c47709dd 0x1441484c6f88ee 0x2942638c3130736 0x2c8a639ca71094e) (w 0x13434b4b23861e 0x31de08a859e98eb 0x138a63cc74f06e1 0x1d3c1ba4c7b8ab6))))) (q (q (q (q (w 0x31de2bd8c7698fb 0x12052c52d0149 0x24c622452d8fa2 0x7be0f781bb037e) (w 0x138a3e8c6310b79 0x1aec5454c7f80de 0x129c1c64c818d82 0x285c0a1898a9907)) (q (w 0x2cee2258b3a990b 0xdd2643c2cf085d 0x1ee45514c8984ba 0x40455b8c689917) (w 0x23a60cd819f11d2 0x228c48788970b19 0x15bc2e1847d0b5a 0xc5c1ce48a38ec6))) (q (q (w 0x1e3c22587a9156f 0x2acc18983a098d3 0x31a416b4c8d869e 0xe9c647c425083e) (w 0xec450c834f153a 0xb5a648cc8b154e 0x2c623c9c793191a 0x31a455987a3088a)) (q (w 0xdcc1b8818b0f1e 0x2a741d38c910317 0x2a9c1d88a19069e 0x2d644744b199916) (w 0xe9c14c8b19005a 0xec450c834f147e 0x28fe32d868691d3 0x16e258ccbd906e9)))) (q (q (q (w 0xf2c4744b598c62 0x24003817091d3 0xe9c3bf88e897b3 0xcbc196891e91d3) (w 0x219e43488669923 0x1a22649cb3b1565 0x1dbc2538c958cb6 0x323e1a78c8e992f)) (q (w 0x5b246bc8d70ff9 0x47a0b6c16f001e 0xe720b7c00f000e 0x1ee44a54c9980a2) (w 0x25144a38c8f1937 0xf241d383b11262 0x14a43834c9d91d2 0x251458882f10ce6))) (q (q (w 0x251c64d8bbb17ce 0xec449883a7193a 0x23a41e583c91292 0x32762e18ab491d3) (w 0x171464fc56f0b21 0x1dfc4e34ca18eaa 0x23a61d388e90796 0x16a2628c56f18a1)) (q (w 0xef45004ca3894e 0x27fa474c3cb11d2 0xe9c3bf4ca58f72 0x204a474c8e9194f) (w 0x227c2c6481390d2 0x24bc1e78a00913f 0xf141e189489953 0x12842774ca99952)))))) (q (q (q (q (q (w 0x2df44364cab8b5e 0x2a925bec4890a06 0x32be3da8cad8f7a 0x1b1636286c114a1) (w 0x32c61a781511601 0x32ce4c781431435 0x1eaa65ac7470cf9 0x32de5d182d7088e)) (q (w 0x32e64c481431425 0x32ee52a847d151d 0x5c61a7835302e1 0xa4a638c23118e1) (w 0x8cc1ac42938462 0x133e23884ce86b3 0x133238ec6eb0e39 0x11d433044cd88e2))) (q (q (w 0x132e23884ca8cc3 0x127a2c2c4730b09 0x11bc24d449f88de 0x1276237849c8937) (w 0xa5a148c2310521 0x8c414a42978462 0x1c163748704852b 0x1c22383c6e90e0d)) (q (w 0x8bc13147098dd2 0x97e117825e84c7 0x99a132c22f04c9 0x8bc1304267845e) (w 0x32c61e98cb084c3 0x1bf2591c22f1645 0x8a413d46fd8dc2 0x9f6114827c84f7)))) (q (q (q (w 0x122a1a6c22b0699 0x119c244448b88ce 0x12c623484b08913 0x12ca25ac4690969) (w 0x1b8c38844b388d2 0x121e23384868e23 0x1c3a389c6e30e25 0x1b9432e470f8dc6)) (q (w 0x91e11382468cbb 0x2aea124c2270491 0x1d6c1d74abb875a 0x2c560b18b14875f) (w 0x2f5a5e0c7671781 0x86c03f4bd787aa 0x325e3518c9680ff 0x2ab2555c76f1555))) (q (q (w 0xef45cc4aad8ede 0x2e7e3b28b9e9733 0x1642431c14310c5 0xb4c62b4cbd8ebe) (w 0x2b1e1d68ac698af 0x2ea25b1c3bd16c5 0x32345c74ba98d7a 0x2b2e0098aca971f)) (q (w 0x123e7c7cf0009 0x1f3400247c78f8e 0x1f363f580ce800b 0xb0a067c7ed019d) (w 0x20d416147eb9066 0x1fb641d830a8587 0xd32185c83d0615 0x215c1fa434d907e))))) (q (q (q (q (w 0x20ce443850287eb 0x140a41ac8890a05 0x223c281483b911a 0x1476448851c8a07) (w 0x19722f4c8ad0bd1 0x230432e483d9186 0x20fe47687448cbb 0x1d1242bc8f10e89)) (q (w 0x24143c6474591de 0x2036487880c8f1b 0x1fb23e6c90f0f99 0x243c1fa47ed921e) (w 0x17a648785e887eb 0x1f9a41fc909107d 0x22fc3fe47e7917e 0x204645f88108ffb))) (q (q (w 0x1fa2405c8691015 0x21a406747e990d2 0xc2e434830a819f 0x1faa434c90110e5) (w 0x240441947eb9202 0x205e48188169067 0xb0a3e3c9030f8d 0x240c41a42c39206)) (q (w 0x1fc647987f0906b 0x208a40cc8f31031 0x23cc436482391e6 0x21ce479887690db) (w 0x21e240dc8e31035 0x238c002487791c6 0x1f8e45987e2800b 0x1f3a437c8b310dd)))) (q (q (q (w 0x22cc41d47cf9166 0x207e42e881e9077 0x62285c50b0031 0x11bc00c447388e6) (w 0x21764ce801888df 0x6243cca370031 0x11c400c446588ca 0x11d623a801888e3)) (q (w 0x62283c5070031 0x274c00c450f8a1e 0x22265178018910f 0x62446ca1f0031) (w 0x290c00c488f9446 0x22b651d80189123 0x62459ca270031 0x28cc00c48bf940e))) (q (q (w 0x230e49a80189183 0x62471ca2b0031 0x256c00c48ed93de 0x5e00b85108033) (w 0x1442477c9a10a21 0x4c288400d801a 0x14464df88ee8027 0x2172330c2350cc1)) (q (w 0x26f443c485d844a 0x11964cf846490f3 0x20f223ac23508e9 0x8b432e483d845a) (w 0x221e4c988868cbb 0x2232444c9b51111 0x26a4447488d934a 0x22464e58890911f)))))))) (q (q (q (q (q (q (q (w 0x22ca456c9c31159 0x266c45f48b3935a 0x23064dc88c0917f 0x238a461c92b1185) (w 0x265c47648e39362 0x664a8801891db 0x2b2a477c76516c5 0x8fc61a48f1800e)) (q (w 0x1fce3f9846291e7 0xd7a480c43b15aa 0x25ba481c23f163a 0x212a482c40d081e) (w 0x8f4484c347068a 0x240a487c35d06c2 0x240e3b28b251572 0x340098017164d))) (q (q (w 0x2ae43354935953a 0x5540a58b2692b7 0x10ec0a18386933b 0x26fe14386969343) (w 0x4a4e9c855070d 0xcea4f7c62b0c6a 0x10bc1b9433b861e 0x281e3a587971632)) (q (w 0x2c6a50fcb3b073d 0x19b437082e10a32 0xf044f54a238cd6 0x129c4fd4a27876a) (w 0xc6c2284a2b93e2 0x28be3c78b710f56 0x27fc50b83431341 0xd3c12883749467)))) (q (q (q (w 0x27fc35989f8946f 0x28443598a169477 0x1acc35f8a4a9487 0x1dac2e28ab49597) (w 0x1a843598a90963b 0x1214048889a96c7 0x6943e64c358ec6 0x23440ec47cd868e)) (q (w 0x23460ec80ad03aa 0x240620683a91201 0xea41a18afd15a9 0x52c4434afd8876) (w 0x232c3354cbf82aa 0xcc1b84cc1908e 0x315e62b83511987 0x2dd2662c86b090d))) (q (q (w 0x163a5bac5730ae2 0x2f942c74cc781da 0x3b4665c1891993 0x333e1788706999b) (w 0x2d341b04cd18c22 0x212a669cb251606 0x1eaa66ac26d04e6 0x315c1b94cd78f1e)) (q (w 0x4ac3e44c5786a2 0x3a6074818899b3 0x1d4a66dc271147d 0xe0415445b58b6a) (w 0xd244254cdd830e 0x337e15383850482 0x338611482270549 0xd4c2c1815d01b5))))) (q (q (q (q (w 0x337206dc105035a 0x1642082c8310ffe 0x4d429641ad81da 0x6240c380f101c2) (w 0x4ac070818299bb 0x19402e852c99c7 0xe1a671cce319ba 0x339e0958ce58696)) (q (w 0x33a636086b71519 0x2c42675c64519ad 0x28b43348ced8de2 0x60a677c46708da) (w 0x1c1a678c0e10252 0x18ec49a4cf38a52 0x1d0c39b838699eb 0x1fd45818ac30b22))) (q (q (w 0x33de09881830fee 0x33e608b825706ed 0x1a2267dc23706ed 0x33fe32d8cfd84e2) (w 0x2af2680c4bb09dd 0x11f42714d03896e 0x9bc1c44d0580e2 0x17409781869a0f)) (q (w 0x342e33589b29a13 0x3362686c227045a 0x1bcc3344cd9826a 0x119c2368a2d1482) (w 0x344632185bc9a1f 0x1632627c167189d 0x1bf2689c46b08ce 0x20ce370883311b6)))) (q (q (q (w 0x1bf268ac4bd0b6d 0x113466b4d1785c2 0x11a42338bb29a33 0x3476372866a9a37) (w 0x347e1148227054d 0x28fa690c0430d11 0x62217fc2ff05f6 0x23ea691c06501e2)) (q (w 0x196c3bc866b1196 0x2dd2692c7570ed2 0x344c2c8858f0906 0x34860208d209a4f) (w 0x1eaa694c7ff11fd 0x1e3c2268d2b8c8a 0x34be3a083869a5b 0xe1228bc5171a2d))) (q (q (w 0x196c3344d318866 0x34d625e86929a67 0x138264ac7691929 0x1b8468e4d3780e2) (w 0x34e601b846e9a3b 0xa9a5fdc05d17f5 0x3342c84d3b804a 0x4c44440cd81c2)) (q (w 0xaaa69ec00d002e 0x2c3269fc24100ca 0x46c4484d418af6 0x1fec41682a89a87) (w 0x6245f582aa9a8b 0x34e61178d389a8f 0x6f20b2c1650749 0x1b943344d49812e)))))) (q (q (q (q (q (w 0x4c41c44d4b8dc2 0x167c29286149a9b 0x354600b84709a9f 0x354e18f83251071) (w 0x5c00680131165 0x15c42c64a6f94de 0x1f043df8aa29aab 0x35663ff81869aaf)) (q (w 0xaa26adc77119b5 0x9c466d8d5d8182 0x22042714d5f8ee2 0x2f541534d618ff6) (w 0x196c138866d1ac7 0x336c29c86889acb 0x9c43b8865b0d4a 0xd2c21f884a99b7))) (q (q (w 0x4c46a683830692 0xa94170866a887f 0x353421f87330476 0x234c42a88311572) (w 0x15ec68a443f91b2 0x35a625085bc9acf 0x12726b5c3d50efd 0x4246b6c59f0a4a)) (q (w 0x2b146734d6f8012 0x235e46b81889ae3 0xf545dd8bd704c5 0x35d637888c69ae7) (w 0x16e42db805302d1 0x35e62bd8d6f1aef 0x34246788d230f91 0x167c23b84de99e3)))) (q (q (q (w 0x11c43fd811b1102 0x49c0b184a1030e 0x15ec6b785b90b6e 0x35ee006849c9a13) (w 0x35ea6bec1690b75 0x23626bfc59f0a4a 0x360e1c28d8190aa 0x36160c38ac50705)) (q (w 0x33643e48d71030d 0x34266848d789ae3 0x15442aa8d551075 0x22041548d051aa6) (w 0x1fdc3fd8b03105a 0x20ee23e86bd0ec6 0x221425a85511a09 0x8ec5d481051aca))) (q (q (w 0x336443d883708b2 0x61c5fd8d2319ba 0x145c68241059076 0x214455c88810cd2) (w 0x20dc1a48385109e 0x35941208d7111ba 0x1af43b1865b0ee2 0x145e6c2813508fa)) (q (w 0xd243e5c7cb104d 0x8ec28b88370552 0x1af46b282411ae2 0x361409a876308fa) (w 0x20ac23145178ee2 0xafc18f841b0552 0x8ec6b888590a2e 0x1d8c3b88d650482))))) (q (q (q (q (w 0x361409a847d0d7a 0x347c5ea866c857f 0x1fda20dc227045a 0x2eca28bcb111aea) (w 0x3612415c89d1102 0x2e345d9483b8262 0x21ec46f84b51a2e 0x216635e847d0ec6)) (q (w 0x41241dc43b1075 0x1af420d84350872 0x337a082c76308fa 0xaa41928d171866) (w 0x21fc42a88311572 0x13dc2a88d05110a 0x1d8c23e86bd0836 0x30ce45d864e971b))) (q (q (w 0x2ecc42c88810aaa 0x21ec23e84b51752 0x341418f8bbc90b3 0x237c42c8551171a) (w 0x361409a812b0d7a 0x90441682a690b3 0x216466e852d0ff6 0xafc6c2812b026a)) (q (w 0x106c66687bb020a 0x4163b1847d0d7a 0x154468288811865 0x155432742bf8d7a) (w 0x2e365ba858c90b3 0x220458188bb10b2 0xafc25a8bb310fe 0x106c6918cdd10f6)))) (q (q (q (w 0x9c43b1847d0d7a 0x4161ad810504de 0x1dc41388d5d0d11 0x5fa15fc6a50cb6) (w 0x294220dc8530ffa 0x22ee03888598f82 0x61a5d4c6c3178d 0x2f1e1548bbd97d6)) (q (w 0x285a5f5c7c114c1 0x355c619c7c11ad6 0x33760b98d0899b3 0x341266fcd751621) (w 0x1fdc43f81050c9a 0x109c58886f1118e 0x33344b587bb154a 0x3374530847d0ec6))) (q (q (w 0x2a2c51c8a971386 0x22ec3e08ba906f6 0x4a326ccd910b2 0x35fc08d88ad0c16) (w 0x1eec552863b0c82 0x2a64530857b1ade 0x109c28b8104918f 0x33344b587bb154a)) (q (w 0x2a5c463847d0ec6 0x2ea445d8a8b1472 0x193430c8cd910b2 0x177c42c41058f82) (w 0x8bc1b84105820a 0x303c3fa45178466 0x21ec3e38ce30696 0x336c34484b110ea))))))) (q (q (q (q (q (q (w 0x196c032805d087e 0x47a21fc2710ee2 0x12842df44b18382 0x82c08245bf824e) (w 0x19363b18cde820b 0x22ee25b84bf1aa1 0x11ba463c77119f9 0x4c4564c0f8026)) (q (w 0x11c2666ca99002e 0x15ec56f4cdd8212 0x338e1a8837699bf 0x3426590849f09e1) (w 0x1a5c34983170521 0x198637686609a3f 0x1bb6279802f09d9 0x167a6a8c49f09d9))) (q (q (w 0x330c1b94d5d8212 0x167c3748c0e9987 0xd4c1b4836b1622 0x182c3a985f90466) (w 0x1b34330877f0f1e 0x35742384c0f8ef6 0x337c2bd84bf09ca 0x340c6078bcc9ae3)) (q (w 0x1c72607c57b19be 0x335c5b88d758636 0x35fe2948b109af3 0x3445d80131af9) (w 0x18ec5888d7f0dd2 0x8cc1a983690c8a 0xf5468187531af2 0x1e3c3bd86cd0efe)))) (q (q (q (w 0x10ec21f8d8486d3 0x184a21fc2710262 0x14145bd8cb719f2 0x335c6bc88ad089e) (w 0x10fc4c58645162a 0x29844e18a910bae 0x28e454b89c11532 0x1a74268864b1516)) (q (w 0xda42c085830ea2 0x4143bd86cd0cc2 0x303c3e081731aae 0x355c0828bcd19b2) (w 0xda6201890a820b 0x10fe25f81670b79 0x13ba485c58308e5 0x82c0824c0f893e))) (q (q (w 0x33663e08a70820b 0x33e61ea8c8f1ae5 0x2ac2082c10519b1 0x10741b94ab18892) (w 0xbc45f04d738232 0x1e3c6478cf90f46 0x17b43a94cf987aa 0x361e09889829afb)) (q (w 0x16da6c4c87b0969 0x32f26b8c57b1ae2 0x1be43344cbd81da 0x288223dc75d08f6) (w 0x2cf42c64d139a26 0x9d41c24d8b919a 0x1a126c6c7710872 0xdd229ac5350a62))))) (q (q (q (q (w 0x9e43444d8f846e 0x364e31d85b69b23 0x3656098843b0705 0x1a526cbc75918a1) (w 0x1332348c6930d22 0x366e3478d998a8e 0x19626cec0d70b09 0x368631b8d9f8abe)) (q (w 0x7940f18319016d 0x18b6286862d03cb 0x6826d1c7b913c9 0x27a26d2c0850222) (w 0x1ed44f34da78f6a 0x36ae1788b109b53 0x36b65dd834f143e 0xd3c4c989e30315))) (q (q (w 0x62e4c989e3191e 0x264c4f18c8f1b59 0xb465f49e3874e 0xe9c1a7818b13c6) (w 0x1dfc1e089e6805b 0xb61d3802d139a 0xe9c554877f13cd 0x329c6d4402d805a)) (q (w 0x1e9a016c02d13d2 0x12c63a418b9b36 0xe84025819c93c7 0x31d637886689553) (w 0x32fe4ee86b313c9 0x36a62a3868f0e39 0x13326d6c07b08e5 0x160c2dd85b90a8a)))) (q (q (q (w 0x8540a7819e9b5f 0x1cdc2c8407580ea 0x1f0c43584889b63 0xdd458c82629b67) (w 0x36de35f89e49b6b 0x276c6dcc7c113c9 0x227e23e889e9b77 0x19da5d7c763175d)) (q (w 0x2ada6dec6c70cbe 0x15ec2dd4ab78636 0x37061478c469b7f 0x32661a78c9917bd) (w 0x1df2663c47d198d 0x2bec3444dc38d8e 0x371e28286129b8b 0x1eb43d58ab71745))) (q (q (w 0x11f459a4dc99676 0x37360368c7a9b97 0x30fe55f8b49187d 0x1eaa6e7c8f90b25) (w 0x1b46214dd18e96 0x374e06e8b189887 0x279a5bbc42316ed 0xb449683cd194e)) (q (w 0x331e2ed8cc69bab 0x36fa6ebc1171911 0x11f42c74dd982ce 0x19aa6eec5d51bb7) (w 0xe126efc65b0d3e 0x16ba6f0c2290456 0x197c3a94de38272 0x379e369877a9bcb)))))) (q (q (q (q (q (w 0x1332664ccc90305 0x60a6f4c6d90d9e 0x82c0c14deb81d6 0x1c44e84ded8766) (w 0x37be1d383df030e 0x11ac23485c71bc5 0x2cb41b04df18ee6 0x1eb418e81e69be7)) (q (w 0x37de20689589beb 0x28f46fcc7bd1471 0x1c5425c86929bf7 0xf7412983789bfb) (w 0x38062bd8ad89bff 0x1eb2701c8131155 0x342324e058c6a 0x12542774465802e))) (q (q (w 0x19642a181e69c0f 0x382e07c83609c13 0x33f212fc2f104bd 0x167a67ec46d08d2) (w 0x1bb46a84e0d8922 0x274e4e988aa9aa3 0x2ba2707c7c11451 0x1b345184e1187c6)) (q (w 0x385661788ce9c27 0x385e3c7844f18a5 0x233a70cc5610cb1 0x2b3c0c14e1b8fb6) (w 0x16e42a285ba9c3b 0x38862a38b709c3f 0x2d6a711c3e113d9 0xf841b94b5b842a)))) (q (q (q (w 0x23ac42083609c4b 0x38a61d683869c4f 0x1d9c07c8c1906c1 0xaaa60cc46708d6) (w 0x14942cf4e2b9052 0x38be2618abc9c5b 0x38c63b886b119f9 0x1dea719cd0f1471)) (q (w 0x1ee451c4e358d3a 0x2b543b98b669c6f 0x25ec512843b0286 0x11ac23486390c62) (w 0x1d746874b678c32 0x38dc5204e39945a 0x38ee363877a9c6f 0x38f66fc877b1479))) (q (q (w 0x1a1451886c71c65 0x1e1421987a90e16 0x2ae441f88d5070e 0x22ac45288a710aa) (w 0x1a74236846b08d2 0x343c5a58cfc907f 0x28e451889d11c7f 0x287436986cd0db2)) (q (w 0x4e441f8de30ba2 0x1a7423584690ee6 0x1a143c28b64907f 0x11ac2348b4911d6) (w 0xf943bf4b6588da 0x2d944628d0f0daa 0x2894318869d0ee2 0x29043b083ad107e))))) (q (q (q (q (w 0x281449989ed0686 0x1c42ed8bd0907f 0x1b3451c8a1d1a1e 0x1d74331846708d2) (w 0x1962720c69d1482 0x14c2dc4e438432 0x13142de4e458b6e 0x1dfa723c163098b)) (q (w 0x15ec7224e4987c6 0x14fc2c080129c97 0x13cc59085bb0b7a 0x19ea590c04b00a2) (w 0x2c0c5d74e4d8936 0x10ec0fb81d49c9f 0x137c5608de283ef 0x24cc36180710ba2))) (q (q (w 0x11a41ef83e113a2 0x2b063b9846708d6 0x1df2687c8cb1a1d 0x1e45714e518daa) (w 0x395603681869ca7 0x395e3d38d750f55 0x335c0ed8e599b42 0x38fa0edc6390f1e)) (q (w 0x28b451c89d10eba 0x290434e86d30db2 0x15e14980569c7f 0xd82149c7491c89) (w 0x123c2774e5b8686 0x180c6894e5d8ac6 0x2b7458980129a27 0xee435d87789627)))) (q (q (q (w 0x119600984648d77 0x119235dc76d0d75 0x55c2624465946a 0x12fc72e8b12898b) (w 0x66251ac07b02ae 0x17143bc4b1381ba 0x15fc7064e5d8eb2 0x398632f867a9cbf)) (q (w 0x662731c1ff0305 0x164a732c12700b2 0x18bc2324df39be6 0x2c941b04e678c52) (w 0x14fc2a087ac9cd3 0x150c05f81e49cd7 0x11e0f18199008e 0x2fe261857b1891))) (q (q (w 0x1dfa0f2c4171831 0x1b547194c1987c2 0x22743c188cb0d3a 0x16541d388e9005a) (w 0x11ac1a180f903ca 0xb6520875f08ce 0x281449983ad16cd 0x2d9e2ed8dee83cb)) (q (w 0x28b26f7c6051c6d 0x176c3b18a1d0da6 0x119c235858f0b2a 0x38de3b88cfc9c67) (w 0x130c2de812716cd 0x289471988a10ffe 0x119451080ed1be2 0x1ee452085f50c02))))))))) (q (q (q (q (q (q (q (q (w 0x28c43668a1d157e 0x7fc5a4869d1c6e 0x28825b3c3e11266 0x256430486031c82) (w 0x2b045128e6716ce 0x1b3450e83e11266 0x38dc51886c7145a 0xf925b3cb490d3a)) (q (w 0x170c5104e33843a 0x399c3018d13144a 0x37dc6f78e330cb2 0x23343ed8b3d06be) (w 0x2e7c3b2823f119e 0x28b45b389ed0686 0x28c436686c7143a 0x11b423382991c6e))) (q (q (w 0x37bc6fc8a3d140a 0x23361d3869d1692 0x1d940f2877116c9 0x27b45188a2d0686) (w 0xf8c1ef86cf0daa 0x28143bf88cd13a2 0x79634e8df9147a 0x1dea466c5c31449)) (q (w 0x7966fc8a3d03ca 0x25ec5b3c6391c85 0x21540358d95122e 0x33f419788d90552) (w 0xf7c49989d104e2 0x344e1d3877107c2 0xf9460f8b4f12f5 0x236442a89ed140a)))) (q (q (q (w 0x1dc414c827119fa 0x38f434e877f1a26 0x37e451e81e5104e 0x2aec5104cfd940a) (w 0x1d9467786010806 0x1b54499883f145a 0x27b467e89d107c6 0x209c502877f1a26)) (q (w 0x231471e869d1082 0x20fe6fc8a3d03ca 0x35bc10c81690b71 0x288448b8e4b0af6) (w 0x196426e85db0ab6 0x24cc73380711a36 0x1dfc56083e1144a 0x28b44e88b9f13da))) (q (q (w 0x1b3436386cf143a 0x38f434e883f1462 0x11a40f2887d118a 0x28f4502846d08ce) (w 0x79651c8def1bf2 0x28844ac85db09b5 0x119c23485f30bee 0x136e0f2854f00e2)) (q (w 0x388a41fc5811c89 0x17dc4ac877f005a 0x136c49985f31442 0x37e451e8a05143a) (w 0x38fc709402d8f32 0x160468a44db8ef6 0x1dc43b98a31144a 0x38e2016c02d09b6))))) (q (q (q (q (w 0x38c41348a31188e 0x20c455c8b490552 0x1374442887f10fa 0x245c361833100de) (w 0x158429e8a39143a 0x119c23484650abe 0x136e3cc88e90a9e 0x79426d87990059)) (q (w 0xb65028df9147a 0x1d345d785b71199 0x28c4623869b145a 0x2d241548e3104d2) (w 0x21fc43e88311606 0xcc403784dd110a 0x14f451c8a1d122e 0x11942af85610a82))) (q (q (w 0x11a430085f51442 0x23a42a7846708d6 0x794502877b0d3a 0x37e451e802d1482) (w 0x14fc3158464805b 0x395a016c1e5005a 0x343c3a244db8a1a 0x1d9426d87850f22)) (q (w 0x1b545188a2d0ee2 0xd0c3bd869d0d9e 0x11b423583df13da 0x37e451e862b1472) (w 0x1dfc01689d1140a 0x1e0226dcdf9147a 0x2d9443e47458d9e 0xd0c3b2806d09ba)))) (q (q (q (w 0xf7c1f189ed1266 0x28b434e846708d2 0x1b3c51887710daa 0x287448b877b0efe) (w 0x11942af853f0ac2 0x37e451e8a0509b6 0xb44e881e50a9e 0xb670781e50a42)) (q (w 0xd7a0f2c40f06bd 0x160c5864465964a 0x347c590869689b7 0x197c26ec6cd097a) (w 0x1e465f281848a7f 0x19fa016c02d1471 0x1ec0cc487d846e 0x245e26685b6919b))) (q (q (w 0x25662c0863b0b71 0x19da502c5810b71 0x97e3a6867b04be 0x397a50ec2870565) (w 0x5545544a218206 0x1de463585ae9463 0x2aa63b5846b08d2 0x2b062268dd11601)) (q (w 0xb4590c3db0efd 0xa1c1d04b659bf6 0xbc01a819c973f 0x94c080837499df) (w 0x343e046819e99fb 0xe92689c70b17fd 0xf441b94d15889a 0xf441298b7e9a37)))))) (q (q (q (q (q (w 0x37be21383769ba3 0x29926fbc08109dd 0x37e652a8a750b86 0x37ee534876f1509) (w 0x2a9a707c7b914c9 0x2b22709caa30f72 0x2b4c1c44e2381e6 0x3400b888e9c63)) (q (w 0x242a52fca5f0026 0x242e2de85b90992 0xe2421a80c91095 0xdc2719c3851b1a) (w 0x127a71bc25306a2 0x137a2cec0350b3a 0x38e664b84a7053a 0x1a14344830504f5))) (q (q (w 0x38f632f89be860b 0x323c3d1867317c1 0x2db271fcbe70f1e 0x1cb41c34b6d8416) (w 0x3ec2964e418e66 0x113c6954e4381ce 0x5c4614d2b8f1e 0x230e4a2800d0026)) (q (w 0x1f4e2bf81090fa5 0x4a1fec3fd0369 0x2a424a2c55f0ac6 0x2ffa356c6ad0d7e) (w 0x2b4c1c346bf9676 0x2afc56181390ee6 0x25ac3078a609cbf 0x3332733c0eb01e6)))) (q (q (q (w 0x37aa666ca99001a 0x24241b041ed83da 0x364e2c08d929213 0x2c626f5c3fd03c5) (w 0x5642de4e6d8222 0x38f63658e3c9cdf 0x20640a28d07048d 0x206641c88370f9e)) (q (w 0x341e18e854b0e39 0x2afc1c480450b5d 0x51447f88f510aa 0x26ac32287ac9ce3) (w 0x25c421981390e16 0x36546f08389147e 0x33844138ac31692 0x1b344e089b7065e))) (q (q (w 0x39ce11582290d3a 0x796113822b03c9 0x50c4298b931939 0x217273ac77315aa) (w 0x1b3c03c80831b5e 0x1d840f24e77811a 0x60c694877883cb 0x39ee1978ce09cf3)) (q (w 0x2f5c1b980d110b9 0x32641ce827f16f6 0xd3c4dd822517be 0x92c67c4e7d87aa) (w 0x112c5bd83711676 0xf541a782251376 0x39fc12c8b3a9cff 0x8942258b7b06e2))))) (q (q (q (q (w 0x39fe1ea834f1376 0xf544dd82251c7d 0x39f44dd822519f2 0x1eec4d74e3f9cfe) (w 0x39fe3dc89c09cfb 0x38fe71f8e819392 0x16c603884a70b61 0x1a226e9cdd30b21)) (q (w 0x8b4114876f094e 0x33845ea8d0c9d07 0xcbc474875d0de6 0x1b3c36389911366) (w 0x1ed44e24e858d3a 0x39be3188e6e9d0f 0x89c744c47d0cd9 0x1ef44e04e8b845a))) (q (q (w 0xf440888a369d1b 0x2ae43788d0c946f 0x34a669481889d1f 0x3a46128802b0565) (w 0x2dc2630c28b18c1 0x2712749c6190e16 0x270471f8e958f7a 0x3a5e19789c09c7f)) (q (w 0x271274cc00d10b9 0x1dfc4e24e9b9d1a 0x242c2a38d749d3b 0x18c43e88b7119ae) (w 0x3a7e112800702ae 0x2d642a385831d31 0x3274cc9bb0fa2 0x63c42e86590a82)))) (q (q (q (w 0x18142fa8e99029a 0x3a664dd863116e2 0x3a6273dc6c11cf5 0x18c466b4e999d3e) (w 0x1a1a750c4331d3f 0x3a72751c85111aa 0x3a6674c8e9d9d1a 0x269a752c6c11381)) (q (w 0x20b447d8e5d0c02 0x39ec4e04ea78ee6 0x27144c88ea51d4e 0x3a741d383e107ba) (w 0x38fc4cc8e991356 0x3a662198c529cf7 0x3a767468e351389 0x3a96746877b1389))) (q (q (w 0x26dc4d987711ce5 0x3a344e286cd0da6 0x39ec49483b71d4a 0x342a739ce3f1332) (w 0x378437887010e5a 0x2dec65b84331622 0x25c431c8e1719ae 0x8b44dd82251b2a)) (q (w 0x209c56188291572 0x39cc4d18071054e 0xedc11382291d3a 0x38fc4cc8e7b1252) (w 0x342e1ef877e844b 0x3a344e282251322 0x344e2198d12844b 0x3782739c25917c5))))))) (q (q (q (q (q (q (w 0x2702689c6871a26 0x3a364d78e7b8f82 0x15ec7064225844a 0x25c42198cea9d3b) (w 0x8ac1148d4d1bc2 0x8a41c481391356 0x197c69a4d4d8456 0x8943dd89c89a6b)) (q (w 0x1dec74289c09bc3 0x26dc6f089af1d0b 0x272471f89990ee2 0x3a144e44de1844a) (w 0x12843e84e85844a 0x2d241c48689024e 0x8b411582291586 0x3a5e74b8ce09d4b))) (q (q (w 0x1dec34e8ea5104e 0x38fc4cc8e85136e 0xf7c4c883a71bc2 0x39f611289c91cfa) (w 0x1dfa742c5270935 0x1a7474b4e7d9cfa 0x2144752c82d0ef6 0x264449481390712)) (q (w 0x1dfc1d383df07c2 0x38fc4cc822b0452 0x378673e89ab1bc2 0x3a1a4adc95b1051) (w 0x89611289c91bc2 0x378634a85470995 0x26cc68686f31381 0x26543b0869d0daa)))) (q (q (q (w 0xefc0f24d0d844a 0x79271fc225132a 0x39f61128995077a 0x3a2a33bc5230ced) (w 0x1edc4d74b4b9696 0x3a9e1ec87809d0f 0x26ca43ac8750965 0x3a0a745c9a31d16)) (q (w 0x26dc4d989a31696 0x1a7436786d50db2 0x1df411289950ece 0x18244a74b4b87b2) (w 0x89c115836301f2 0x3a0e11289950ece 0x307c2198c5312e1 0x3a0c4208ac31712))) (q (q (w 0x265411483a70f1e 0x272474d877f044a 0x211a4b8ce8d1cfe 0x23a44948bf91d4a) (w 0x264473d89af1642 0x3a6c4b889991696 0x253a4b8c225132a 0x20a25a5c40d0c1e)) (q (w 0x18044d745e78bce 0x269c73f89c91cf6 0x3924494497192e2 0x8945a589949cf7) (w 0x20a47478b109697 0x1ee45cc84031392 0x1b3c4d9899111de 0x8ac114869d0d8e))))) (q (q (q (q (w 0x27043968225132a 0x1dbc4db876b138a 0x1dac4e2877d12e2 0x1f044d74e7f92e2) (w 0x23bc71d89b2935f 0x8944ca822b0452 0xf644c8876f136e 0x27143b989991cfe)) (q (w 0x1642746c9710ed6 0x171c5fc8e8f965a 0x3a345a589a701e6 0x8944ca87b91392) (w 0x24a41d387370e5a 0x1dac4e28e7f07b6 0x27044b887731332 0x180c74389c892e3))) (q (q (w 0x2654075894f0c1e 0xd724e2c9c1044a 0x272411389c51696 0x8944ca83c31c7e) (w 0x26541e18e96938b 0x2714423882d044a 0x14fc1cb8c46938b 0x268c4db8d41097a)) (q (w 0x1b0c35587811366 0xa644e2869d0d6e 0x27044b889ab1376 0x38fc70d8d0c938b) (w 0x213c5a58464988f 0x1dc462389c91a9a 0x1dfc1d383d91332 0x1b3c4db82270456)))) (q (q (q (w 0x1dec36a89b30eca 0x8944ca89c51322 0x24a24e2ce7b08cb 0x2662232c4651642) (w 0x11944db872d1a26 0x2d2442386c706be 0x209c41689b31586 0xcbc2068ce111de)) (q (w 0x253c4e28991077a 0x89c11582290c1e 0x27041128995045a 0x8b63bd8e810d3a) (w 0x3134278849510b9 0x26dc25e853f1b82 0x1b0c35580591346 0x338415189b30d3a))) (q (q (w 0xa641de832f1732 0x265411389bb0452 0x27044b889ab044a 0x3a2a114c847105a) (w 0x1d9c34e86d50db2 0x8944ca822d134e 0x232c11489910ef6 0xefc5fc4229908e)) (q (w 0x8b44d38225132a 0x3a0c4d742a38452 0x269c4e0877f074e 0x672232c229045a) (w 0x266406e81591cee 0xe9c1d483651322 0x27240f2840f1cfa 0x8ac151892908ca)))))) (q (q (q (q (q (w 0x1d9c4b889ab044e 0x8944ca822d134e 0x79674a877b0452 0x2702112c14d09b5) (w 0x35a434441e583ca 0x8a63ee8840844f 0x1972115cb651265 0x11b441e422d88da)) (q (w 0x1196292859c8547 0x8aa26dc3d51931 0x1a8464a453f9be2 0x19761d98d948b3b) (w 0x1aea41ec76b1cb9 0xf7467e46bb8eae 0x38e07187cc8eaf 0x24023e6c7731341))) (q (q (w 0x1e3c503485d83e2 0x1a863508d249203 0x36ba494c3b717f5 0x1dcc6f14933801e) (w 0x25c61d68e22929f 0x34124c8c76719a5 0x1dac6cb49958d7a 0x26863b78c3e9333)) (q (w 0x23ca4d1c7731ce1 0x3dc61a48f38eca 0x26ae3528d64934f 0xcfa4d7c7731c61) (w 0x49219ec33d058a 0x3752090c1210012 0xd4c3ab41258796 0xf2e3528d5a867f)))) (q (q (q (w 0x26523abc57f1add 0x17144cc49958bb6 0x279c04589209333 0x279c03e8b269367) (w 0x1c00784b080fb 0x15440308b8c8963 0x3ec26c84df0aaa 0x1d94336455583ca)) (q (w 0x24da4dbc65b047e 0x212a48cc91916e6 0xbf41f680c91a42 0xe24152836306be) (w 0x215441887db170e 0x79413887710686 0xa9416e835e85fb 0xd0c41887db05fa))) (q (q (w 0x1f2c15242fd84e2 0x1dc435282ff0612 0x1f3a1f6c3cb04e2 0xe240138d210192) (w 0x2ae456183630cda 0x1d944148827164a 0x196c1bd802d0686 0x9c4352823f0ee2)) (q (w 0x741b147cb83ca 0xb41a187db05fa 0x15cc42b42fd86f6 0x345c3e784870f0e) (w 0x8426a85190e46 0x233c336866b1446 0xa9c152803f05fa 0x1fac43788db0f96))))) (q (q (q (q (w 0xdec01687651072 0x9c4352868919b6 0xd0c1f6865b0ee2 0x7941e586e3047e) (w 0x1e2c2bc885687db 0x121c5ba88568af3 0x222c419886d0f12 0x33123e5c1e50a32)) (q (w 0x15e442b87c30ae2 0xb841f687cb0f16 0x19ac26a85190e46 0x1d9417e88cf0cda) (w 0x1b8c66d837b005a 0xa9c01f82a50796 0x1dc413886a50d12 0x1c42170c1e50cb6))) (q (q (w 0x238437188370dee 0x17415342fd83ca 0x7946d9457984e6 0x1f2e596835c8e47) (w 0x1e8c20188338b22 0x215e33087529097 0x19b2436c899192d 0x2d2444088cb1c72)) (q (w 0x15bc5d78897113a 0x22663b1865b0b86 0x236e5618abf135d 0x129c0c28acf129d) (w 0x16ba470c13900e2 0x129c2e88577025a 0x386c33649af8ede 0x2ad24ddc76506c6)))) (q (q (q (w 0x1a1a4e0c183159e 0x19d424e49c5978a 0x2a4a33ace2d006e 0x1a124e4c76b0ede) (w 0xf2c4ed4a07894e 0x281a511ca0f14f2 0x4e40c24b4b8cb6 0x2a265448d3c96cb)) (q (w 0x2a225b9c78f0ea5 0x263a5c6c5f50c0a 0x280c4a58a1b1962 0x3c0038122978b) (w 0x20d445786268247 0x1dbc25385ae97f3 0x30d608d8cdc97f7 0xd2e09f834b0711))) (q (q (w 0x7943e187ef01f9 0x2e8429984e08fdf 0xb6c1244c3f8946 0x1aec46d88f485b7) (w 0x311e1dc85d30272 0x2c7658e8c6b1079 0x2b2c54586b914a1 0x1dac3b68a0c9597)) (q (w 0x313638b87ae8edb 0x1db450c877314e5 0x4fc0a287ee8edb 0xd3c68d4c6b8272) (w 0x14402a85bc992b 0x12402685bc80ab 0x334e25e8c4a9933 0x303a66ec4931bed)))))))) (q (q (q (q (q (q (q (w 0x78a670c00700ee 0x188c2d64cfd8432 0x21ec2594d058266 0x15942b0800c9a1b) (w 0x4cc0f981869a27 0x31160f28c449a37 0x243a0f7c1e503dd 0x79466a490f83ca)) (q (w 0x1f0e0f287c299ab 0x1f1a002c1e50009 0x7945ba47c783ca 0x14b60f2852c96eb) (w 0x1f3a3e4c1e50f91 0x79441c47cf83ca 0x23460f288d09073 0x1faa41bc1e5106d))) (q (q (w 0x79416147eb83ca 0x34960f28d268587 0x354a58dc1e51635 0x7946784d2783ca) (w 0x34f60f28e3299e3 0x390a484c1e51211 0x79440c4d4d83ca 0x20661de8dd483cb)) (q (w 0x9ea69ac6c91a69 0x32469087cf104a 0xa1c365869484f7 0xe5c34c4d538cbe) (w 0x27621cbcd41097a 0x318a6a0ca69047e 0xada1cbc6cd072e 0x1f0c3ef4c63811a)))) (q (q (q (w 0x356e5b88a1a8fbf 0x27026b2c65b1b95 0x3b46b4c7730272 0x3400988e29adf) (w 0x140a6caca7d002e 0x1d043434d978a5a 0x36be42a8b490712 0x36ce2c1815f0b71)) (q (w 0x13ba6e0c23f06c5 0x1234716802b0a42 0x32a66548dd4891b 0x372e4eb85db13a9) (w 0x378e2f085db14c5 0x37c607980eb12bd 0x19a25dfc231177d 0xf4c6464bd197a2))) (q (q (w 0x15464c8af89bef 0x171c55a405582ae 0x12a46a682a295f3 0x1f1c0a34e23894e) (w 0x7cc09989c0828f 0xb14167842a9383 0x38ce1e88bba9c63 0x38e63df860914fd)) (q (w 0x222a3f7c0c90fdd 0x2e6a71fc61f0c36 0x2e6e1d1839f04fe 0x390e08883d31911) (w 0x382a72ecb3b0f5d 0x365a738c767081a 0x3dc0728e7788f2 0x1d542e78ca10b1a))))) (q (q (q (q (w 0x173e25484a30ade 0xe1a3aac3b70209 0xd0c3b983ad0272 0x39ee134869a9943) (w 0x39f644588730965 0x1aec1dc8c2f11fd 0x39fe0a1838c985f 0x2e1a740c84d0551)) (q (w 0x4c41c14e8384e2 0x3cc0c24e8784e2 0x3a363ff81849d17 0x3a56725857b122d) (w 0x311a74bc741140d 0x9c41544c4784e2 0x38543354e9b8772 0x2bee57d8aaa9c2b))) (q (q (w 0xaaa752c7fd03d9 0x2d841af4ea996c2 0x1d9411f83430556 0x34362968d0c9d57) (w 0x3ab61c48743129d 0x11c2757c8e91ba9 0x86c0cc810b01fe 0x2a743de8a988437)) (q (w 0x16742d38382953b 0xd141a38cd49d63 0x1ce3ef80729d67 0x1f7e257814518b9) (w 0x314a19cc2990671 0x3ac46234c5d889a 0x2d2447f885504e2 0x54c2de4c4791ea)))) (q (q (q (w 0x3ade35888989d6b 0x28fa61cc3c91871 0x1e9a060cb970182 0x1bbe37586ef0c72) (w 0x3ae618287cf1049 0x2c6e37b86f51635 0x182422883d50855 0x1d941af46ef8dde)) (q (w 0x2cf46634ebb847e 0x1bbc5ff4ebd9092 0x1f045508a7d1622 0xb4437582cb0f72) (w 0x2a643bf86e905aa 0xb4623e85928597 0x264216ac40306c1 0x3552374c0f308fa))) (q (q (w 0x335434446eb88fa 0x8ec19282aa8ddf 0x2a66070818494fb 0x2a8612084850cd9) (w 0x3afe13984af0b39 0x3b0641b826f0f91 0x14b2165c2cb1539 0x1f2254ec12d026e)) (q (w 0xf47564ec380ca 0x14b201ec139007e 0x1cec3434ead808a 0x50c56987cc9d8b) (w 0x9e43ef4ec78c42 0xc0418486868fbf 0xc26017849a8603 0x163a764c26f0f9d)))))) (q (q (q (q (q (w 0x3ec3e44ecb88fe 0x3b3e11d88389d9b 0xfc768c0450551 0x10c3f74ed38966) (w 0x15bc3b58b1d0b52 0x20f447a8abf0b8a 0x18e468c4ed58456 0x7cc0998e789daf)) (q (w 0x1c8c2c64ed98ed6 0x14b425785ae9db7 0x12246aa4edd953a 0xa526aac8710a06) (w 0x11340f3804f062a 0x2a52027c2131a2a 0xc5653c89670c12 0x253276fc4830b19))) (q (q (w 0x23aa770c9571a2a 0xb0637382c1069a 0x29fc4b58609195d 0x167429c8710869b) (w 0x345c350829b147e 0xa6e17f88df11ca 0xd32027c639009d 0x3b5c4c542ff8f7a)) (q (w 0x1ef46578a7f142e 0x1d642e28ed90b3b 0xbfa46fc7bf024a 0x237e46f82ff81da) (w 0x14b42d7805d1da1 0x9a468a4a3f953a 0xb0637282c09a2f 0x23dc581856f175d)))) (q (q (q (w 0x237e3df88de9da3 0x369e4ed86091b4d 0xf2c1a586e31b2d 0x1d642c84ed984e2) (w 0x15bc47b8b031dc7 0x1a82772c83d0b8a 0x1b8c17e88370476 0xf2c3e484350872)) (q (w 0x23d45a48ebf188e 0x14dc7688d0c8d43 0xaa2623c0e101e2 0x9bc02e838308ae) (w 0x3843508c471252 0x1ffc42a8ee501e2 0x14dc29f88ff1062 0x2be42e2856f129e))) (q (q (w 0x20f447a8abf0272 0x15bc77144578ed6 0x38fc6d346a18b8a 0x1d642578edf0f92) (w 0x17142b7894f0a7e 0x3c43b5813915f2 0x1a84076895301c2 0x2c0c47a8abf13c2)) (q (w 0x237c22b883d11ee 0x2ebc6864457824a 0x15bc4a785370a7e 0x1dac09c8af90b8a) (w 0x2afc35080e101e2 0x20f447b8b0311ea 0x115e22b812511be 0x1140c3845b0705))))) (q (q (q (q (w 0x4e44a78457007a 0x21543ff8abf11be 0x49441e88ff11ea 0xf62e2856f0ed6) (w 0xa9c15582fb04f9 0x115e03582aa85f7 0x1742d78045054d 0xd3c68a453f826e)) (q (w 0x3b9246fca1b131e 0xae413e4c47879e 0xbec16d82490552 0xb8c220846284fb) (w 0xb6c12482bb0572 0x345430489848883 0x369e50b834f1dc2 0x9a46d387b511bd))) (q (q (w 0x1efc3de8441054e 0x1f1c3e7885b103a 0x3b4078817502ee 0x219c01e835b188e) (w 0x4e409388ff1062 0x2c740998137025a 0x1dac2e285a908d2 0x20f447a8abf0ade)) (q (w 0x14cc28148df879e 0x1439182c11a6e 0x4b409c8467153a 0xcbc2ae4da78b4e) (w 0x34dc22082ab065a 0x369c71f872309fa 0x216c3e485a70266 0x207400282c11126)))) (q (q (q (w 0x4e409b87c70f9e 0x4cc313444186b6 0x1efc09b87c7115e 0x163422084f709f2) (w 0x17142b7876b0eb2 0x20c443388f5007a 0x220c47b8b0311fe 0x237c1e7883d11fa)) (q (w 0x5dc0ba80e101e2 0x2e9451c4175988e 0x25ec1a78d1504d2 0x4cc0bb8175005a) (w 0x20f447f8831024e 0x14fa0bacc47079e 0x207c51f852d05b6 0x14124853e8883))) (q (q (w 0x2afc15e82c11036 0x206e31082fe8a7f 0x1f3c410881d04f9 0x1c425384a90f8e) (w 0x14fc31384f91aaa 0x16bc29b88f71606 0x1d645548441116a 0x23d455f80f101c2)) (q (w 0xf3c41e88ff1062 0x9f63b5856f0b8a 0xd246938d8f0555 0xa8c3e788eb0682) (w 0x355403884a70952 0x189c28084f90bca 0x1dd413e837b07d2 0x16bc29b80dd02e6))))))) (q (q (q (q (q (q (w 0x2aa422088b511be 0x311c07880e102ea 0x23fc41888f5157e 0x2c0c3b5835b007a) (w 0x15bc1e7883d11ee 0xa9a01ec5c50eb2 0x20741388e9b05b6 0xf20bac7cf1a1a)) (q (w 0x237c623881b0f7e 0xa9c16d82a8807b 0xf46ea8ee484fb 0x27da01ec7bf05fe) (w 0xbfe4bb8a031dae 0x10341ae43e993d6 0x1ed41f44441847e 0xf46548ee48a7f))) (q (q (w 0xfa240dc77502e6 0x1ef44ff485b8266 0x206c01e80f311bf 0x102c121835c807b) (w 0x25ee5818c9e9037 0x24f449286091295 0x24c476b8926947f 0x282476b897e9553)) (q (w 0x283c6588984988f 0x32c63de8a7e9953 0x2ce26c7c62b1185 0xe8259cc10d07a6) (w 0x128c6cb4da787a6 0x1ef454b4e3f88fe 0x1e4e16587929da3 0x3b92770c28f0d2d)))) (q (q (q (w 0x7469d4ee3824a 0x7401282aa9a77 0x252c1e98a1a9dcf 0x283c30489569dd3) (w 0x3bb61a78da69dd7 0x1b9e37386e511d5 0xd72190c321106d 0xbea777c2390816)) (q (w 0x3b92778c4d5094e 0x3b5c4c34ef3878a 0x20da77aca1114ee 0xc82191c3290646) (w 0x18244b24321864e 0x38e44b5432794ee 0x3e4194ccaf0f7a 0x2924304895c9c73))) (q (q (w 0x3be6304896a9def 0x3e41a64efb94fe 0x1cc17d434d8f7a 0xd361a68ee29dfb) (w 0x73623181cd0379 0x92416d841105ca 0x101c66a4eff83e2 0x2e40e884630822)) (q (w 0x8ac15582a500e6 0x69c0de40b983e2 0x343405c845d1a4e 0x1c8c27b85150a36) (w 0x20741608eff1de2 0x1f3c00281f11042 0x9c3f781470f8e 0xf411587590b1a))))) (q (q (q (q (w 0x219c77180c9069a 0x23fc3f4880b1062 0x16a402188f71606 0x171441e88f5157e) (w 0x49458e856f0ed6 0x10dc21e88368173 0xc0c03982a883a3 0x6e441b81d70156)) (q (w 0x7440f88463080e 0x3522055c22b0f92 0x1174693832d034e 0x16345d784830156) (w 0x140f887e10582 0x1fbc0a387c90f9e 0x8ac3ac80250476 0x3b8c064834d007a))) (q (q (w 0x202c409883110ce 0x10c47b8b0311fe 0x20f447a8abf0b52 0x2c742b7876b0b8a) (w 0x732002c0b9024a 0x2ac03984110126 0x7c4064822b0556 0xcb414d8efc8127)) (q (w 0x14b43e388210126 0x9c24187ef028e 0x1468e858d175e 0x2d242d480430172) (w 0x202c5818ab9157e 0x32443388311026 0x2c7447f88f711ea 0x4943da87bd107a)))) (q (q (q (w 0x17142b7876b0eb2 0xd34771803d0456 0x1e24204879c800b 0x2ae64783728127) (w 0x2e60e581c907e9 0x51e152826b106d 0xd7c22e840b080a 0xc1c18541a78686)) (q (w 0x794693843904d6 0x23ac23c8e3f0f16 0x1c3c3508e230b1a 0x21542e284a3094e) (w 0x23d437388f71606 0x1f3c3ac876b0ade 0x20f447f852d11ca 0x8e411f83430772))) (q (q (w 0x72e1388d3c8393 0x34340e6c4f71db5 0x7242c881cb03a3 0x1ef40d3823f0472) (w 0x1f6c41888550b8a 0x1b9c47b8b0311fe 0xee441e88f50686 0x1f243ac876b0ade)) (q (w 0x7263d0867c834f 0x4fc01e822b034d 0x8f41d741a7828a 0x349c0a341d781f6) (w 0xd0c1af840b080a 0xa6e14e8b86828f 0x23fc3ed81d7034d 0x2dc20d3c3b9107a)))))) (q (q (q (q (q (w 0x18e46668cb70e36 0x2a944e18c850c0a 0x197c0e4429d8596 0x178c14e8a7e8393) (w 0x134c23c872b0a06 0xaf417387130b1a 0x92416d82d90572 0xdec2e2856f0eb2)) (q (w 0x23ec47388f71606 0x14b447283b9107a 0x4fc3e784a3103a 0x163214ec4a7028a) (w 0x23aa15ec2ab09aa 0x25c1bf81bd07e6 0x163426a8479054e 0x50c22e832d08c2))) (q (q (w 0x1f2440087e11016 0xaf425387cf045a 0x69c7718ed5053a 0x23dc5818abf0b52) (w 0x4fc0a288ff1062 0xee458e883d11ea 0x171401e822b000a 0xc943ac876b0ade)) (q (w 0x20c43ac829d057a 0x69c47b8b0311fe 0x16a458e803d0456 0xee441e88f5157e) (w 0x15bc3b585c5000a 0x23ac3c385ce853b 0x135413e837f0dce 0x1d64116829d0b1a)))) (q (q (q (w 0x23dc58188ff1062 0x20740d38ee31daa 0xf4115813f0f9e 0x16a42538b1d028a) (w 0xee441e88f5157e 0x15bc3b585c5000a 0x20f447b8b03175e 0x141dc856f0b8a)) (q (w 0xa9413881d0853b 0x1f3c40e856f0492 0x6f20e8c145027e 0x5d40d580730406) (w 0x163439184f709f2 0x50c2e2856f0eb2 0x2c0c47f880b1062 0x20041dc883d11ee))) (q (q (w 0x8ac0a2813f0f92 0x74415d82e305ca 0x15bc55f85a91daa 0x23fc41888f71606) (w 0xee458e883d11ea 0x1d643b585c50456 0x13f43c688ea8357 0x9c41bf8d0d045a)) (q (w 0x74415d81ab054a 0x2c0c47f88310eb2 0x23d455f85a911ee 0x15bc3b585c5107a) (w 0x8ac09f87cf0a5a 0x6ae1dc8b1d028a 0xcb403981cd02e9 0x23fc41887590356))))) (q (q (q (q (w 0x69c77188f71606 0x20f447a8abf0b52 0x4fc2b7876b0b8a 0x2c740a2803d0456) (w 0x6ae14e80050772 0xae43ce87111d89 0xc84152824905c6 0x5d4049827100e6)) (q (w 0x13dc27d85191a1a 0x6ac3d8858d0e46 0x2c0c47f88310eb2 0x3b545a488f7120e) (w 0x2afc2d481a71dc6 0x1dac2e2883d11ea 0x14b447287c90ade 0x8ac09f87cf103a))) (q (q (w 0xee458e8145007a 0x118a049c29d000a 0xdf42f481758372 0x140c0e582030e7a) (w 0x1b8c76f80730476 0x9c41e58e9b185e 0x2d241dc87591a1a 0x20da0d5c22b0a5a)) (q (w 0xd241be837f0616 0x252c5ad89228373 0x6f60938cb314aa 0x17d40e8c6051999) (w 0x6f653f81bd0a5e 0xfc41f784630406 0x514296837b0f1a 0x8b627e813f0456)))) (q (q (q (w 0x80c41b840708c5 0xa94039826b0702 0x8b447586650556 0x13fc3e480dd0372) (w 0x24c0d5853b0a72 0x4fc0a28855053a 0x219c418858d0f7a 0x69c7718ed511fe)) (q (w 0x2c7447a8abf0b52 0x2c0c3b5803d0456 0x141dc883d11ee 0x6ae2e287590ade) (w 0x1cc1c0820308c5 0x8ec2088a7d054a 0x51409f822b0356 0x3b5447f883110ce))) (q (q (w 0x16a40d38ee3007a 0x171441e88f5157e 0xee458e856f0ed6 0x1ce049829d000a) (w 0x239468687110795 0x1ef418f81bd0a5a 0x3b8c06e8b4906f6 0x20f447a8abf0b52)) (q (w 0xa742b7876b0b8a 0x514039832d0126 0x2c7409f803d0456 0x23aa039c0050772) (w 0x1ca049c38507e2 0x9c2c640738f6a 0x23dc5818ee300e6 0x15bc00283b9107a)))))))))) (q (q (q (w 0x163df85c50eb2 0x1ce23c84a91c7d 0x1eba0d3c0f91df5 0x83c66681e70a96) (w 0x17f43088151089a 0x251c50b896b1316 0x18643c781a70c42 0x5046a641a781f2)) (q (w 0x11e403985030b5e 0x189431180e70ade 0x6e63df8a828357 0x1477981a71549) (w 0x85c4a641a7807a 0x83e68c898a837b 0xaa20d3c7bd034d 0x10541ae422d80b2))) (q (q (w 0xa6c270429d8472 0x14dc29981cd086a 0x179445a86270f1a 0x8e40e582a311d6) (w 0x20c442a87cd028e 0x23f444188f71606 0x1d643b588f50dce 0x39c3e487cf1a9a)) (w 0x17141a189a31de6 0x1f6c0eb822b0ade 0x141e2883d11fe 0x72e3df803d034e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004306307181355049),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(22,1491011),(30,6198651001501764984857),(35,549708549720457967030062203028),(39,569520426900938313425690534038),(42,8191322753158112985223),(43,4665444488107986224187216522969223),(57,2150158273491421285300415744196626),(58,828749752879423623),(62,74960817064825511073480744),(63,7674552683927042113669),(73,562197980131838572073289304580090375847974),(77,7416419872882147139732),(82,1067447680156934276),(85,626468388828075952280349982868),(87,9961593105315117785094),(92,1022575346901097381969671741463),(95,1040455223410860239),(96,19608344260406572546786495825784938534),(102,102762974708232078596694035),(103,130869245464505973024653331),(109,968373436358566035),(113,124824616379946375282081811),(116,693273020434023943173495128069),(130,68915449876284992429301785),(144,954862087519273109),(145,954862087519248519),(146,11275280441),(163,4505289588553670359312412563298211752801804324),(178,7932955736241568268447),(181,963857191877664901),(182,963870386419859607),(183,954848893111279751),(184,7896021713497137275014),(186,792300365559098929319363436565),(192,2352977417163207073074155171774472),(197,9224421497627167219846),(211,3407751859117066763501077770182697),(213,31240913386210273125364440671700057763868808830997),(214,102762974708232082421948441),(215,67102393593621030745907350),(220,138553498501241),(222,8301759998481479745564),(228,9335092958718191968420),(229,3407751859117066822048974518001705),(232,1139534415414280304),(235,93091752605228492617228293),(237,9335088452919876640923),(242,1900382778440186671201445867715959339278727740152667586564),(246,693273020434118519865450110998),(247,386578382675346380550001040468561434411025),(251,86441664338046867067813905),(263,1139532763797258270),(269,492749102924242514252317917318),(274,1040449724912705683),(275,7261652348470038079605539724869670),(276,93393873249063318258499606),(277,548888),(278,89465565527763906139070502),(291,10773348923201055662084),(292,10773348927599370608644),(303,70126147096801536703266948),(304,1026919682631073957),(305,1026915284316102788),(306,1026919682362613892),(307,1026919682631049348),(317,32702415020820246538968495897277609186466591842308),(318,49187358565167906968323662714765377540),(328,819750800968704134),(329,138003609215111),(330,1035923583082487942),(331,1035927981531652230),(334,93089354384378223936118804),(337,224307217989731),(351,255046176052530008154142220296),(353,1769972931565568044),(357,235),(360,841834289289466077568756686868),(362,93094261502034655320621076),(368,487333532955966191557898434356806246760452),(375,76169374120719644240347284),(381,49187399129987718734583325122975825926),(382,119687751809980541771923502),(383,6752319047086786379806),(384,108203214755541699262930991),(386,59488916131983744046680402108340305926),(388,954875284611965065),(394,1035896090862026780),(401,14610330271413866733609),(403,1139536056761974812),(404,991260),(412,97318457409577),(413,105015240130704),(414,11879645328),(415,1031423831812808851),(421,93696104843579114092019731),(428,837769598330101906),(430,11363464596172608667668),(435,139104060145843),(436,139104999022653),(449,11437260579666835849238),(453,11437841544018766643222),(454,17282053251296826546188019068156821526),(459,75264413961639477590433975),(471,11363739315200122454036),(485,13208364209366676987945),(500,6641386365669414961182),(502,7261357684282907819923501408944169),(508,1135045107491635356),(510,981889732597473426),(524,309521885896220999687650746397),(525,93996048654502607250948104),(526,8633927506343123763357),(528,9335106447525364908189),(534,138551150149788),(536,15033409632),(543,999917328266616967),(544,93091014604860054724386836),(555,732891937394506634678811959313),(562,15302434965),(567,887298196832829572),(568,896305396087570564),(569,950348591616016516),(570,124804368744580),(573,107599010100150317097787465),(579,11953868503918762827780),(580,11953940561512800755716),(581,11953940565911115702276),(582,7859258844035449143429),(589,954875284611965060),(590,1026932878649892996),(591,1026937276964839556),(600,954851641890349191),(601,12027736546106405347334),(602,12027736550504854511622),(610,999917328669024391),(613,963883583378350214),(614,1035941177416278150),(615,1035945575865442438),(621,1121500773102297223),(622,616564870247980526487073112232),(641,15053020595190753755202),(643,923326993851793540),(645,932334193106534532),(647,986377388634980484),(648,119860593524899),(651,103366442524835),(654,15495751454661412421644),(662,1842008532686258180),(666,108203214755541699263078479),(671,6641372854870532849694),(682,2084439384913644601597975004565513860915542125198881136661),(683,18777313052093003310028687415124893716),(700,732891939128536606404528775175),(706,981902380739747986),(711,1531272257522401300),(715,59848580340445931772117127),(718,66526896373790),(725,11474298200596664598550),(728,255044967753976253774043537433),(730,9224389972980537901207),(735,999917328869679127),(755,89767022003242036384530452),(790,557139212270719285252192338054),(806,1032518464258541976168451186756),(814,1396146123605008409),(816,15436906723),(826,70427788251393435828002964),(827,8560320698774741164228),(840,1121527164670107874),(854,126451958227017),(861,13872496534515737878569),(863,9335124486663490076834),(866,109959283810345),(883,15237542093418975084594),(884,8458014895210186520411667782082585),(885,102762974766782176515760201),(886,1044949476249747589),(887,32702415023542671729326757736682564768141433520132),(894,13429788193594314162220),(898,138554371768524),(899,130307430383788),(900,138554371571884),(904,1648379043718479918),(910,131407076245678),(913,247610980104290664207699984388),(930,136904701313193),(938,68915449876284992362192921),(939,1026937826452086931),(950,136353804632183),(968,103064173001319434529439752),(969,626473526762809314453939830934),(993,1751936540138848260),(994,1135007169977458713),(995,1769950938648330244),(996,1787965337157812228),(997,12580949705037439074324),(998,11437373169657520209951),(999,1823994134176776196),(1000,123709488152726),(1001,959366236768223379),(1002,15385107023414757572628),(1003,2089320948503085798942478038278166),(1004,12581242454956271116313),(1005,3547445),(1006,124825944559043676800860182),(1007,7261949424761318277199185171636231),(1009,3318029),(1011,3514641),(1013,1751958533056086060),(1014,124825649438156246720233486),(1016,3252501),(1017,11474154070013345398816),(1020,2629913),(1022,3514649),(1023,3547417),(1026,3416349),(1027,2793757),(1028,3514653),(1029,3547421),(1030,3383583),(1032,3514655),(1033,3547423),(1035,3219749),(1036,11274756149),(1037,11363649243757330931732),(1039,3350821),(1041,3252519),(1045,844305635416530375101013893145),(1046,3481897),(1048,3547433),(1049,2352977417163207199191989248884756),(1050,14499618272979467206722),(1052,1819512527466643500),(1053,217894373905014535678849130504),(1054,13872496536164938457144),(1055,122060489285767),(1057,2531609),(1058,153522700824955426951527661588),(1061,344407298485793898796376122307242885414932),(1062,2548009),(1066,3547447),(1067,1126026365982359730),(1068,13422567496),(1069,445695894385311657478219571223),(1070,3209981195945246973981),(1073,11437373169657520111647),(1075,3547457),(1076,3187015),(1078,12581143384562709635110),(1079,3318085),(1081,3252551),(1082,14462706763836066160646),(1083,3285319),(1084,80273342496875),(1086,1062977070777794597),(1088,3481929),(1089,3514697),(1091,756685010740740136),(1092,1026900988382969956),(1093,14610298737421724516418),(1094,900800198816596040),(1095,954843394345042004),(1096,1134987379439861884),(1100,257522661737848336671320866857),(1101,2352969988615760613352108355387404),(1103,2353026940507877359964009188106276),(1105,35667038344320649416744982),(1108,3449189),(1110,80273342496880),(1113,963850593599782998),(1117,579421832775745762476176982148),(1118,3514721),(1119,819735405523927094),(1120,1035908187637710950),(1121,981897982155882520),(1123,108202698242201285109932073),(1124,7416419867934143488133),(1125,3481957),(1126,7416311777694326096007),(1128,3189150858733424164177580376726053472253952017),(1130,3481959),(1131,107899876279781799720288264),(1133,1022566885453503851782761398294),(1135,12080586804),(1136,17115595513202265719068957569800413204),(1137,1008886589873487968),(1139,3481969),(1140,15099961385),(1141,124826092412252981700476978),(1142,810728206269186100),(1143,34155880916661281571020838),(1144,38884340957047103400135936313234882695),(1145,7221300422609028972431230869250068),(1148,103065206253218178899132484),(1152,1130504673687732372),(1153,1032473428561865710277509947433),(1154,138548934582325),(1156,3434472669205577010997255577311419462680887300),(1157,8523395679379461947524),(1159,3434472669205577010997255577311419464090288134),(1163,69521425950599287018160262),(1164,900803498021822473),(1172,84628054247701536751951879),(1177,1035946125218201747),(1178,1117012568181407864),(1186,8634089656273023344775),(1191,103366404595866019574505497),(1196,14698602646),(1197,89767022237457257977364516),(1208,84628017489329076144701465),(1213,15385107023414891814932),(1214,711649014467035166),(1224,1032468592268291441402105470996),(1226,99135643833552435346219033),(1228,4464535452037144559636),(1230,9150409303414520447096),(1232,1022571721747150195846537592854),(1233,933433389199311043900706537479),(1235,250089580634849888059726635013),(1237,2353014560199572512209739983388680),(1239,12618036865012607426579),(1241,9150490359409638965264),(1243,107598235332395619655786537),(1245,2109620692288900960889202582781972),(1247,8560329705973257527465),(1248,2393557092557860909344880725270548),(1250,59489240650539215899052608955766726694),(1252,136354877857879),(1257,103669742742809814099181590),(1265,1044962122310688903),(1271,1053966022829768839),(1282,122060489285782),(1283,886400735498763035597200875593),(1294,70126220762173494038659208),(1295,70728949673531531723030678),(1296,1031441426146336915),(1297,886434589627921210525738639456),(1299,100067638714425),(1301,8486403092793753395252),(1303,1139532763999158430),(1304,6789226075723727536263),(1305,767577837123087588934864535583),(1306,70730610069669692843434119),(1307,824258248953766021),(1309,1026919679208005684),(1311,684615319523917848),(1313,1026920778719633462),(1327,981901280825409620),(1335,981902380337037398),(1342,89464348029144242225225736),(1348,1026940575633997924),(1356,693273021504043183640481521672),(1358,15089828501747556081668),(1360,881448370657337264749968433157),(1364,9335065894779699314712),(1365,103366958043230825345597513),(1366,103366958043227526810714191),(1367,1035927977974374454),(1368,8523224525002509770911),(1369,855785096552554646),(1370,103367511432038939215175702),(1371,1076461478293684399),(1372,3416421),(1373,11363577188362450542617),(1374,118211594543302),(1375,3383639),(1376,999900284628230294),(1377,3383607),(1378,2547993),(1379,2393542236369772647757286555721750),(1380,693272719272588296476533399572),(1381,125357748330601),(1382,15973728467),(1383,2810137),(1384,84931392682915844300881942),(1385,12617996333166656643094),(1386,93694961032856553415680031),(1387,12544308435513730736148),(1388,118211594150041),(1389,103366367693365725098336287),(1390,1013428127551529110),(1391,959382182841196677),(1392,1387154318519672857),(1393,8301863582922177691784),(1394,108203214782563847118823494),(1395,136904768397465),(1396,136902688047273),(1397,2810197),(1398,2352908082848419961259257281806348),(1399,11400367093718507192352),(1400,833265447134494760),(1401,16711999689),(1402,1008872294074548296),(1403,8264970073330456002600),(1404,103367511432038389324652566),(1405,108504892776592999338098761),(1406,35062058772539289297477652),(1407,828762947891486870),(1408,828762948696793238),(1409,3416405),(1410,8596867351469420511256),(1411,8707894651363880632489),(1412,8560329705974398525606),(1413,12544308436063486369812),(1414,1040449725517078678),(1415,833250051756556328),(1416,16980476092),(1417,720660063086247957),(1418,118210990170247),(1419,136902688022697),(1420,828761849185280148),(1421,2292182188181463838263381710028846),(1422,36573843389496063554945046),(1423,833250047327371304),(1424,16711606425),(1425,1053947328648847525),(1426,3416373),(1427,1116972980930379896),(1428,833258850064728118),(1429,84931429423264009921380372),(1430,2793781),(1431,103065206019002957306298388),(1432,19275591001400993670928681107156402196),(1433,2924885),(1434,19275915559573569796066474858350149652),(1435,1026904286045216792),(1436,1139511323186667673),(1437,1053947328447479970),(1438,3514709),(1439,1785062519713513823478733091405844),(1440,136904768397481),(1441,725165861937872926),(1442,1044936279962443912),(1443,1013428126947205270),(1444,3383655),(1445,886400735498763035597402202185),(1446,102762974708232081482604564),(1447,123709018071193),(1448,8264974595073636040744),(1449,574459795568388251079484244104),(1450,571989053461507392895148228744),(1451,10201538584),(1452,123709488251030),(1454,9187433413538822389784),(1455,1121498015665127448),(1456,2531625),(1457,126451958227045),(1458,693273021577830176428195479560),(1459,123709018071185),(1460,8560320698775009566884),(1461,93091568128783305247465492),(1462,86871619936289),(1463,89466598545432033873960998),(1464,16980492510),(1465,139103389237426),(1466,262468981064678267941168398340),(1467,8449437548707872874653),(1468,76170960756909156876255428),(1469,9335106447525834768546),(1470,2150183033198643116711202311913476),(1471,828762948898160788),(1472,103064763441275221303656456),(1473,9335097462319832735940),(1474,9335097462319832735908),(1475,93696104730989123407880230),(1476,11437512784544503603238),(1477,107598678076773038304157764),(1478,1139536065151484004),(1479,579411555725583813176189960340),(1480,1126024165750956215),(1481,3514711),(1482,2810167),(1483,732891939054749636707565772838),(1484,10920981453922841731110),(1485,579413369151215735964855189654),(1486,12544182333624451244061),(1487,8523224525002509721750),(1488,103366625961301253502320695),(1489,138000387637410),(1490,89464680084048367610806280),(1491,103669742715787666243502102),(1492,125351372595241),(1493,17281748995341499459412008397556727816),(1494,100067638190105),(1495,12544240882069076066377),(1496,810733700538114069),(1497,812119194395110487953636663321),(1498,693273020434064477219409018897),(1499,8412616116498780954676),(1500,8412616117598292582454),(1501,846777897297813668),(1502,89765988985562362099712008),(1503,8634116660276118233255),(1504,11363577185613537116185),(1505,1121496924677243028),(1506,9297717489193711812632),(1507,17281748935912820717348933904443293704),(1508,9224389965831967547573),(1509,812122821652252239999162458182),(1510,2064481),(1511,93392766444406249623814152),(1512,19275996696640531701773550594036367368),(1513,7379400237759766667285),(1514,2924841),(1515,1121499673590669445),(1516,963870386419851397),(1517,93090424309049696622772249),(1518,2695449),(1519,1121500773102297238),(1520,1121499673590669476),(1521,9335097462319832473764),(1522,2793753),(1523,136904768413877),(1524,2810165),(1525,14227873876),(1526,15973728319),(1527,215427259092119380839597547540),(1528,1785067471473744751977227037753366),(1529,130869356172006858332340249),(1530,2352977417163207181164394720706580),(1531,102762421305909871135719444),(1532,262472306053458110236139733022),(1533,103366958002694580072947734),(1534,100066832883737),(1535,16980492478),(1536,16980492383),(1537,12214607926),(1538,6715326459403781218327),(1539,93696104703966975753502742),(1540,8560320698775009263749),(1541,103367511405016790554009622),(1542,732891031327367257607480066073),(1543,564564738657337360201624387716),(1544,99437395542479395497361416),(1545,1126024165952250003),(1546,12080390196),(1547,1121498022309273652),(1548,16711590041),(1549,1134986279256465449),(1550,136904768299161),(1551,11437512780696078565407),(1552,122060220833942),(1553,16913268832),(1554,12214837302),(1555,14362320982),(1556,7896161325634938413108),(1557,138553498411104),(1558,1044961022799618212),(1560,118211795779732),(1561,136901345157174),(1562,7859209291242790887558),(1563,18777130473263230519975806581998821396),(1564,89464347903039054343880729),(1565,732894658104826098746225115161),(1566,108203214782563847118676038),(1567,56831149707673279064043743775665086472),(1568,6715317451105014849557),(1569,812122821762932697843678519313),(1570,2150128559605231334346751075393563),(1571,9335065921169186537502),(1572,1013428127752904902),(1573,123709756727494),(1574,1126026915335356591),(1575,9150553435095270719608),(1576,292188911588502819581324345364),(1577,137454054523039),(1578,136904567234744),(1579,8412562077158187901096),(1580,6896583820305423996690734640431124),(1581,896317493198864519),(1582,137454054465695),(1583,103669226351078687398985736),(1584,8781695141208258961583),(1585,70125113957525223174865049),(1586,35062649189963331958652948),(1587,1013428127618302111),(1588,1139511873076871343),(1589,215421516141055859897210675204),(1590,936859236700323909),(1591,107601666485341776270606372),(1592,105014636109975),(1593,963880278937100359),(1594,107603142224867673034735684),(1595,968391031027835033),(1596,1022420481855627428),(1597,812122821762932697843544236040),(1598,1022418282630906004),(1599,812120101089506725772176728081),(1600,125352446599209),(1601,17282053251296826546201529867038933014),(1602,819742001116930071),(1603,1135011021691650204),(1604,8449437547608159715461),(1605,16644022392),(1606,828762948898250902),(1607,76473192018133288295506082),(1608,9664077865),(1609,70728949673533180990472342),(1610,846777347407683732),(1611,13208332683068834390054),(1612,122060220211335),(1613,138548666572824),(1614,103367511432038389325045782),(1615,12544308436063620866068),(1616,11437373172956055117849),(1617,846786653983331405525146026057),(1618,12080619572),(1619,2039865),(1620,8264956580673515601950),(1621,56828716058713851290015781383639285782),(1622,16912449657),(1623,2064505),(1624,15033376864),(1625,9297978755151536250903),(1626,1130533264211607716),(1627,8634076121282402074783),(1628,8486322015906839584791),(1629,9298185943824139460677),(1630,102763306749625409193877529),(1631,1026913082138239016),(1632,93393799696301145501483044),(1633,846777897163571333),(1634,14315051745353585434628),(1635,12544240880419002884121),(1636,217903139096903152449704083476),(1637,217903139096903152449704067080),(1638,119860593524848),(1639,130307430383781),(1640,1139541013154799773),(1641,1040455223679312073),(1642,2150190453584585897409895756611588),(1643,16980361406),(1644,14362091606),(1645,13208332683068297371689),(1646,7859249834636969386117),(1647,968391031363379333),(1648,564564738657337360201624461447),(1649,846779546430898324),(1650,93696104730989123407626259),(1651,93696104730989123407650835),(1652,1117018059497611305),(1653,139102650876063),(1654,16980082797),(1655,887310291930628229),(1656,65968618583418611683686311699910221849),(1657,15906668716),(1658,9150589481488167305336),(1659,19275591001394948599104235046479011860),(1660,626472924144776577593654968482),(1661,846776247694557221),(1662,68010268423848631332905102),(1663,886400735277397602011667947561),(1664,7674777890300112208007),(1665,118211594543305),(1666,846786653540582525608260788249),(1667,16040902799),(1668,70126110207819738898301060),(1669,16711590057),(1670,252563344724350999821138575364),(1671,7416419872882147139734),(1672,968387732626989206),(1673,8634089656273022886021),(1674,824256599485046934),(1675,824256599015211047),(1676,139103120580767),(1677,84628054391824971097907208),(1679,70126220951332925597876358),(1680,108203214755541699262603271),(1681,693273021504043192437245681669),(1682,56494542842846765144636671431842775044),(1683,1819512527466668073),(1684,113944505377854945593819144),(1685,139102650753183),(1686,139102650818719),(1687,93696104897625608222597142),(1688,93698798207825464135139366),(1689,107598678076773038438522948),(1690,1071983720276877513),(1691,812120101089506725772310945817),(1692,108312969494662),(1693,89464347826474012186419205),(1694,28317910111549796070663083291575642685238505684996),(1695,732891939054749633958316810245),(1696,8412679160296561352741),(1697,76170185763930494244798588),(1698,84930876002923001273434120),(1699,17281748935912820717339926705188536328),(1701,13134604256868827963460),(1703,76170591758968490734878868),(1704,70126110207823587592184006),(1705,1071983720276615337),(1706,4549814823795215719097471312661905644190187524),(1707,2031713),(1708,130869466852459754039721992),(1709,1071978769319690294),(1710,959382182505652371),(1711,2231322579063421455342786161483784),(1712,84930876147055783683063816),(1713,107900466575597107100811272),(1714,19275915564526236647572706930163220500),(1715,1040453574143418569),(1716,1906764406487444022121956890583060),(1717,16711606453),(1718,8412674679794329354372),(1719,1906764406487444022121956890615833),(1720,70428120315311907830931618),(1721,579420320474669516182225436829),(1722,131407076245695),(1723,67103316034419602213765266),(1724,139103657771214),(1725,70730573144651400432124101),(1726,137454121869490),(1727,16980222140),(1728,2941239),(1729,108505446021268330798006310),(1730,1785005566613209172068741805162504),(1731,7895918079571503816727),(1732,15053002578593220976646),(1733,13171497734569611378756),(1734,11437445227251558137903),(1735,8302039249149590962200),(1736,886400735277397600362400505863),(1737,14698602694),(1738,1008926177124515936),(1739,262470492037476332790507159556),(1740,1076486768202145926),(1741,1076488417469587590),(1742,981902380739747991),(1743,1013431975842226336),(1744,1013423729102028959),(1745,11275313192),(1746,7416419879479216906373),(1747,6752323580377926148246),(1748,131407277514926),(1749,139100838797477),(1750,63778253305456582278062212),(1751,71952842199211978329579463414175285270),(1752,12544321962255732875284),(1753,122060220588179),(1754,68915560935102388437680260),(1755,756671264898752552),(1756,11275083816),(1757,15033761832),(1758,1121526065091354820),(1759,118211795796118),(1760,762606126775057607192803090452),(1761,136904701681848),(1762,103669742931986839857840166),(1763,1008926177527193756),(1764,70730351630587482458128546),(1765,7822320299543273734169),(1766,812122821762932697843544301585),(1767,19275996696640531701773557191911440404),(1768,1031424932129874068),(1769,6896474881886486121721952186572882),(1770,11274756136),(1771,8449437547608159789189),(1772,968391031162069127),(1773,12544240882069075992596),(1774,12544240887016878317588),(1775,107598678099293235598630948),(1776,574474002033391393989526339718),(1777,1117009261793714201),(1778,1126026915805282482),(1779,16711983305),(1780,9187528000683587739782),(1781,4503234731599910820776388678795406),(1782,84628386437721347338715156),(1783,9334867750697129189524),(1784,954848886466486293),(1785,19275591001400993670946697155134767124),(1786,8191210148874247463062),(1787,824258249356419222),(1788,9298122900031526633561),(1789,1035953272983052388),(1790,1044962122311262409),(1791,8449455562006065258644),(1792,118211795476633),(1793,2810143),(1794,130856984895678),(1795,8449545644995674964101),(1796,68010268640041205327192214),(1797,762606126184779812882075762717),(1798,1031441426750709908),(1799,138552693104724),(1800,136902687924377),(1801,16913465464),(1802,19275996696640531701629421660118761508),(1803,139103321841823),(1804,1013431975841890449),(1805,2924853),(1806,103668635911130597608833044),(1807,118211594543254),(1808,139103120777415),(1810,9187325324955051303060),(1811,20273120547284908781218140492195577876),(1812,767558489956258394258014412822),(1813,125732122414916735919751176),(1814,117112082899092),(1815,127008023134415),(1816,103915929854108),(1817,846777347407683748),(1818,2039913),(1819,8449455565305607004329),(1820,66526158168085),(1821,16711999717),(1822,1040457421293019305),(1824,11437508280944943357974),(1825,8449433044008532385925),(1826,122060220809351),(1827,999917328669073543),(1828,16711491737),(1829,122060220833927),(1830,574473397570472581674774593668),(1831,15385039469420347015241),(1832,136904567095465),(1833,68008866516337774661124231),(1834,693273021061321329719944331281),(1835,137454390329550),(1836,75566350241620205252116639),(1837,93091568025198314727579668),(1838,75566645430057780043415714),(1839,1022566885453503855081363529753),(1840,1044962122512498852),(1841,84628054252198538839769108),(1842,720660062951104521),(1843,1139472281932865557),(1844,126034796609696959604080660),(1845,14027448510),(1846,6789217068525815013509),(1847,1013428126947401881),(1848,11363577186163293044765),(1849,9335097462319832539309),(1850,1906761930002459846718472539512863),(1851,17614096571487847391846150224063021060),(1852,20106967047813607907177487843408920596),(1853,1071983720075411495),(1854,2150187984958800258232302042628102),(1855,17282053251296826546188019068156821535),(1856,93997819650032720083730440),(1857,767558491468922935149192454185),(1858,1067469673342738564),(1859,767553956484439344097144332313),(1860,881448370657337264749968695332),(1861,693273021504043199033845661704),(1862,130869466852455905547681800),(1863,11400610303493494423572),(1864,70124486754712069675851909),(1865,16979451999),(1866,8486502191235465855176),(1867,886400735498763035596462563379),(1868,137454054268991),(1870,1031442526463664276),(1871,139103322169534),(1872,139103322169407),(1873,93998336402091954316001318),(1874,1062179152141161841785389129750),(1875,136904768413865),(1876,93393356740225405496360968),(1877,2109620680803662948188856632287240),(1878,15089756444154457636868),(1879,15100870713),(1880,487335859470047153388454588490772243734566),(1881,2150190453584401461496005454520324),(1882,999917328065093785),(1883,31133566489239492303028265),(1884,3991994021096221501340137090413146846458331140),(1885,93091014622876103306788905),(1886,11400542747849010683929),(1887,108203325431501441642864647),(1888,17613609726801645310645872814238875652),(1889,119988322751631005075972102),(1891,846844682201284956691416670239),(1892,122406174453919455710953476),(1893,12544182333623846993925),(1894,119989023840511190087385094),(1895,122105418945716624359235621),(1896,991339),(1897,54172044679000361373051270024059551785),(1899,139103321907359),(1900,2194765594839553207262495396354352888779693438820270784516),(1902,556758779173054506858215528194726961496068),(1903,102762974766780527046967373),(1904,8560329705973257527431),(1905,6198651001501764984852),(1906,4464580488033418543124),(1907,89464347826477860678443013),(1908,9297992278594801811480),(1909,1139510767725756444),(1910,824258248752439446),(1911,11363446580124294914068),(1914,9335079376994097872926),(1915,1139520663330553884),(1916,139103321325596),(1917,139095737892892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753180,get4 s2753180 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753180 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7364b3860914f1 0x39c3e787c9028d 0x268c0e5823f075e 0x69c1a181d70dce) (w 0x17142b7876b0eb2 0x20c447a803d0456 0xf1441e88ff0fb6 0x18426f41478f6a)) (q (w 0x9c434540618952 0x1224437881c834f 0xec02084e104fa 0x429b85330b5e) (w 0x52c0aa88908077 0x322458c822f1926 0x286c774834f16fe 0xb2c501894b151e))) (q (q (w 0x270c1e980aa8083 0x285c165834f128e 0x237c3de80dd0082 0x2ae654893c8083) (w 0x3b8c0a3803d0081 0x72e1dc8ee48083 0x33920ebc71716e1 0x84153429b827e)) (q (w 0xa61a5852d0052 0x163401380731a19 0x9bc13887bd152e 0x1d6421d88630536) (w 0x2c0c47f88550456 0x17140a185af11ee 0xee441e88f5157e 0x18940e5856f0ed6)))) (q (q (q (w 0xfc13e40738c46 0x16ba13ec26f007f 0x1f1c0a2826f007e 0x51c46f403f902e) (w 0x21a413884b28573 0x207c435827d0052 0x13e42808d550912 0xddc0e48a908053)) (q (w 0x1ef41558a8b046e 0x23ac1a083491a4e 0x1dac29687cf0546 0x11dc06e83b90456) (w 0x3a644a641c9804e 0x18240e480e50536 0x21543b587590f1e 0x2fec25488ff1062))) (q (q (w 0xee441e88f5157e 0x32c426a856f0b8a 0x1dac3ac85a70052 0x20c442a822b0b8a) (w 0x20f447b8b0311fe 0x179428080270772 0x1d0469887ac8053 0x9c40d386890e16)) (q (w 0x19fc32f86de8393 0xddc3d08a8b0cfa 0x349c3de82a5046e 0x23ac1a0834906fe) (w 0xee43ba81c90546 0x14b423b80dd1692 0x9c11580c90f9e 0x215400286190eb2))))) (q (q (q (q (w 0x16bc0a288ff1062 0x20f447a8abf0b8a 0xf42b7876b0772 0x3240a2872309a2) (w 0x13e42f280290b5e 0x17142b7876b0a02 0x51c002803d0456 0xee441e88f5157e)) (q (w 0x11e42594029804e 0x16bc373827117f2 0xc09f80cb0696 0x22bc458803f10ee) (w 0x1dac3ac80290c4e 0xf411585c50ade 0x20c442a8147000a 0x20f447a8abf11fe))) (q (q (w 0x3332001c0270772 0x1814014c5f50f7a 0x246c10a8198807f 0x1bc01f893d130a) (w 0x3243918c3f00b2 0x14dc01d85af024e 0x9c001852f09ee 0x8ac2e2856f0ed6)) (q (w 0x23d455f88ff1062 0xee441e88fd1106 0x10403981cb01ba 0xae401e8005028e) (w 0x17142b787590b1a 0xee441e88f71606 0x3332001ccad0082 0xb5a01dcb710e2a)))) (q (q (q (w 0xb2c478403f8596 0x1ce1658b8e8083 0x1072064c2cb0841 0xb2c5bc40cb8596) (w 0x72e1658b228393 0x2dea10ac2cb1675 0xb2c65b427d8596 0xae61658c8e8547)) (q (w 0x287a15dc2cb1925 0xb2c00642bd8596 0x4e1658012801b 0x27ba00bc2cb002d) (w 0xb2c6bd42c18596 0xb6e1658d7285af 0x22ea172c2cb19f1 0xb2c6e442e78596))) (q (q (w 0xc1e1658a348607 0x1afa185c2cb09b9 0xb2c4a2431f8596 0xc961658d128643) (w 0x2efa1a6c2cb1cb9 0xb2c5cd437d8596 0x24e1a480928597 0x23b2055c0ab13ed)) (q (w 0x10e441c437f801a 0x1ed43df80028703 0x196c17d40038532 0x400e80251542) (w 0x63f8882301fa 0x3afc76f8aa11db1 0x1d642b7865b19b6 0xa6401e822b0ed6)))))) (q (q (q (q (q (w 0x2c0c47f88550772 0x23d45a488f71572 0x3f600185c50d76 0x31c10e88c91121) (w 0x280c774800112de 0xcbc55240019296 0x3afc0a085af1da6 0x21cc00080e50a5a)) (q (w 0xd3c44585031462 0x3ba452a86250c46 0x252c5e28a1b1506 0x51c002876b1406) (w 0x20c43da803d0456 0x2d2455f8ab911fe 0x3745d787bf11ea 0x163424184850b22))) (q (q (w 0x49441e88f71606 0x17143ac856f0532 0x5c45f40018006 0x368419082fb801a) (w 0xebe4bc8217169e 0xdcc1ba822f0571 0x18141d7834f07a6 0x2ac6238aa90bea)) (q (w 0xd3455b827c8157 0xf4c3c78b1906e6 0xebe50789b1069e 0x16bc01d832f1da5) (w 0x5042fa86051426 0x3bac07287c91d7e 0x23fc41886190ed6 0x1efc47a8b49157e)))) (q (q (q (w 0x21cc2428baf0b22 0x163424186251116 0x49441e88f71606 0xc2e287590ade) (w 0xf411580050c46 0x8bc18143b98532 0xd3c1e98b1906ea 0x37400286190772)) (q (w 0x15bc2e287590b22 0x49441e88f71606 0x2ac5ab83af0532 0x1430c803d028e) (w 0x164406e8baf0f7e 0x49441e88f71606 0x17143ac856f0532 0x51c46f80010006))) (q (q (w 0x1ef450b40018532 0x39f413788628157 0xf411580fd17f2 0x43df88ff10aa) (w 0x2c0c2c68483175e 0x15bc092883d11ee 0x14dc00185c50eb2 0x22420a3c299000a)) (q (w 0xc8400683af802e 0x2d5a1dcc5630abe 0x1efc65843c5807a 0xfc638a8b7087df) (w 0x23021f9c7cf1d9d 0xfd600680170026 0x10262fa86050076 0x3f41f78caf0c32))))) (q (q (q (q (w 0x2fe43de852f0002 0x23dc581858d0906 0xc2e287590ade 0x1401e822b0f7e) (w 0xf614c8125107a 0x9c43858bed1d61 0x2a4207ec6190796 0x3f43de86050076)) (q (w 0x1430c803d0bc6 0x23d45a488ff10aa 0xfbc0018caf0002 0xe14c8125107a) (w 0x50c31181470b5d 0x17143b5856f0006 0x20f447a8abf000a 0x3b440008299024a))) (q (q (w 0xe3a387a68003 0x2fea002c1a5019d 0x4c1bf403d95d6 0x2b5450740cf802e) (w 0x54422682ca81fb 0xdfe0a88ac0828f 0x10560068017110d 0x196c335441d8642)) (q (w 0x1176227803e8843 0x28ba230c2b91929 0x92c679448986a2 0x12ce6ff83791622) (w 0x53c05a8deb03cd 0xc16690830489ab 0x13761e983d10789 0x218c14d8ead0b5d)))) (q (q (q (w 0x2fe4281843b0286 0x13e63658e6089ef 0xebe0068013075d 0x13ee202840b1071) (w 0x13f649e80f313ed 0x2dc438a86051185 0x20e417c827c89ff 0x140637886f71622)) (q (w 0x164428cc0ed0651 0xf3441e88f71606 0x17143ac856f16ae 0x2d3c6d0841c8a67) (w 0x188c27b441d842e 0x181420e89750c4a 0x23d442a8abf0bea 0x273c4ea883d11fe))) (q (q (w 0x1dac2b78dd513b6 0x8ac65780010b8a 0x14e63df853302e6 0x22344be82170135) (w 0x1814009800d002e 0x189465883dd0bea 0xdd229dc47d0a5e 0x29422d3c233045e)) (q (w 0x262c1ee82170136 0x13dc31187bd14fe 0x23d442a8abf0a76 0x2ac1da883d11fe) (w 0x17143b5856f01ba 0x1efc0b9822b195e 0x11f424184850a72 0xed450b44f78a66))))))) (q (q (q (q (q (q (w 0x2c0c3de88f7107a 0x15bc27b85910a73 0x19b227bc5c50eb2 0x14e42c6453b8cb6) (w 0x17143ac856f09ee 0x14e62278cd689ef 0x37fc1ba827d0912 0xaca2e7c2530b4e)) (q (w 0x341c0f342818502 0x113c6fa41e78f5a 0x17a638087a28bcb 0x85c2f2827d0546) (w 0xf742e746278f1e 0x3743de89e51516 0x20f447b8b030b22 0x15bc27b80ab076a))) (q (q (w 0x186400085c50eb2 0x374a055c533195e 0x20f447b83031606 0x1d642b78dd51326) (w 0x13741a780010b8a 0x13de2d384608607 0x55462d8d070b2d 0xec5b9847500f2)) (q (w 0x29fc2fa86050b0a 0x13dc08087bd16e2 0x13741a785a10b0e 0x1efc181c303146e) (w 0x32bc30c85330156 0x251c07989fe8157 0x249407c892e8a67 0x113c62645979762)))) (q (q (q (w 0x1a8630489da8ccb 0x237a35dc5e50545 0x6f44b146bf8156 0x1ef44f241bd9686) (w 0x3e43de8efa8dc7 0x164465787bf0d7e 0x289c41e88f71606 0x15bc2e287590156)) (q (w 0x2c0c29985908d7f 0x27fc1e0883d11ee 0x1ef42e287590ade 0x1c3e10e896a8dcf) (w 0x26a389c0f914fe 0x1cf64f28a5107ae 0x374389898b0356 0x2c0c55f85910b1a))) (q (q (w 0xf0441e88f711ea 0x1d642b78d1913fe 0x8ac00085c50ed6 0x1afc3df86e702e6) (w 0x1ef430c8caf0156 0xf341da89308157 0x1afe3da8a828357 0x369a373c25309f1)) (q (w 0x2340ce4713850a 0x1e2622f835c8f0f 0x252a0f6c13303d9 0x1ee4528478b9552) (w 0x273c76b89748f1b 0x94c71947c793d2 0x1124221803e8fd3 0x4e41dd8b1c8887))))) (q (q (q (q (w 0x1fbe2a387a68893 0x19223f8c4cf0a8a 0x192666b8bff0a92 0x62165c2150595) (w 0x200600680170026 0x377a40bcc411261 0x252a342c6850e3e 0xe844cd481f88c2)) (q (w 0x207a410c2330462 0xf340d580dd1256 0x6ae1e28b1d1332 0x11844c781331295) (w 0x208450b834f1602 0xf344a3481f824e 0x164458188f7107a 0x1ef40d5881f01ba))) (q (q (w 0x17143ac856f0f6a 0x14fa0d5c0ab078a 0xf3458e83c58266 0x1efc05581ab125e) (w 0x286c0d68eea8357 0x24c42e287590ade 0x23dc58184dd0f6a 0x24ba0d6c3a7107a)) (q (w 0xe9c58e81ad078a 0x6ae3df80ab0356 0x2ac0d5844916ad 0x285c27b8cae8357) (w 0x4941da87bd01ba 0x49658e8999074e 0x18140808013110d 0x2c6473686350c56)))) (q (q (q (w 0x27a41a782bb0606 0x6b64108001139e 0x31f4181c6cb0cf5 0x285c2308cae878b) (w 0x458f88210f7a 0xa144564449824e 0x1ef450b834f0742 0x6b422481010222)) (q (w 0x4940938001163e 0x2ebc31389dc835b 0x17d4302841d13aa 0x264c4f489750c72) (w 0x25fc5d78986883b 0x31f41818a948893 0x32ec52a8253094e 0x109435d430388ee))) (q (q (w 0x169c31c82170966 0xf1465c44b387ba 0x25fc22484a704a6 0x1e1c18184b30ade) (w 0x37423b841d07ba 0x2afc2c8858d0b52 0x20f447b88f51606 0x6b41bd83b50286)) (q (w 0x15bc6588125024e 0x42e2876b0eb2 0x2ac3df81ab0f6a 0xd1c002400191be) (w 0x102c121835e800b 0x195438e8b708157 0x13c427786d10abe 0x6ae3048952824b)))))) (q (q (q (q (q (w 0x2c00887bd1159 0x38e400041ad802a 0xf1600984148607 0x164217dc01305f5) (w 0x20f447b8b030606 0x1d642b780010782 0xd3c5cf40018b8a 0x102e378866a8607)) (q (w 0x105646086d1137d 0x65a20ec401007d 0x39da224c079029e 0x3c429644dd88fe) (w 0x105444644f781c2 0xc3c157441588ea 0x1b2c159447584fa 0x23457142898512))) (q (q (w 0x1aee5818ede8a7f 0x91a3dac2f1007d 0x91e1b1836105c6 0x1a5a000ced10001) (w 0x137a40fc6cf1bc2 0x3b44a4482190fe 0xbac10a482392da 0x24f241bc39d055e)) (q (w 0xaea41ec96301da 0x3b44934869933a 0xdbc23a486f929a 0x120c04a889a86df) (w 0x92c128886888eb 0x1c4c5934873938e 0x1c4e0888101133a 0xbbe1b9827d05dd)))) (q (q (q (w 0x1c4a050c0a10389 0x3441d141c5869e 0xac4159830f00fa 0x374414c86d71d22) (w 0x1fa413e827f04a6 0x271c5538a8d14a6 0x21de1278be28e27 0x226e0a4814f164d)) (q (w 0x2b22457c7910b25 0x22c62b7859317ca 0x226a45acdc5129d 0x294c4a482171b4a) (w 0x22ee0b98a530a7e 0x40408884d5164d 0x23ae0ff8bf49193 0x23c64a4896d1046))) (q (q (w 0xf62b7803d175d 0x2c9a47dc97b109d 0x65e22481970106 0x18ac224c6051269) (w 0x173e2e788fd8c6a 0x24d2483c6d709e5 0x394c59348c99192 0xcfc10b81970222)) (q (w 0x25165f1803e832f 0xc3c4bdc31117fd 0x9f40b88051055e 0x16841bc878706ea) (w 0x2a4a4bec08d138e 0x226c0cb49998da2 0x38dc63c8944832f 0xacc15b830d04fa))))) (q (q (q (q (w 0x94c04686d71137 0xde429c827c928b 0xc7618e81e88a73 0x11bc01f807d0501) (w 0x19ec5f18353006a 0x38dc1bc8c7906e2 0x1b5c12989c70532 0x140c3ef852c8503)) (q (w 0x13d24d1c773155a 0x3424282853d093e 0x169c29c8a2e937f 0x136229cc379083e) (w 0x1c1c58844d98e42 0x362c33649ef9afe 0x2d1444d4a1f8ec6 0x1d8c6e7489b84a6))) (q (q (w 0x28d627b85029463 0x22c2554ce8d1155 0x22c607683b303fe 0xd47424aad8ec6) (w 0xfa55bc67b0cf2 0xdcc1bc83510496 0x1c3413a86869583 0x17dc303801684eb)) (q (w 0x23e647c858c95c7 0x3902575c7630b19 0x2fd458ec7f51586 0x2c8e38d87ae963f) (w 0x61a59dcc5f129d 0x1e3c6294b5b9ac2 0x271c0e2846096f3 0xdd25bdcaa707a2)))) (q (q (q (w 0xd3c00081c510e6 0x450c894907a2 0x21ce3dc8946838b 0x322a0e2cd0b0389) (w 0x196c2054b8f8002 0x227454987a31196 0x3442c883030f26 0x8dc125811f0ec6)) (q (w 0x32547198cc3151a 0xd3c4e385870fd2 0x182415c882307a2 0x2a041e88b8f154e) (w 0x42b78a19138e 0x1ee44e1440b82e6 0x2e7e06a85849737 0x2d025d8cb730bea))) (q (q (w 0x342c2054bbf8daa 0x322c5bd41c5838a 0x171c6858a191292 0x2a8a0e2c001038a) (w 0x2dee000840b8f82 0x384a0e2c1c51a16 0x1d8c4784bc58002 0x25241d981390ade)) (q (w 0x24d41f88a9297db 0x17d4302803d17f3 0x30fe5468639185f 0x1dcc4518619185d) (w 0x2322617ca8d1502 0x18e425985f50c0a 0x49c0a1898d042e 0x12ce5408609185e)))))))) (q (q (q (q (q (q (q (w 0xdc4385836f0f59 0x1cbc24488d5140e 0x319416088a704d2 0x18142538bfb071a) (w 0xa240a1843b1526 0x65c593898d00f2 0xcfc2e780dd0222 0xdec2b784b304a6)) (q (w 0x454089c70ee6 0x2ae446a8684832f 0x12842d788a5114e 0xc64157854d046e) (w 0x1eb432d833b0626 0x9f40eb871b1526 0x18d455189c7084a 0xdc412587068513))) (q (q (w 0x884144833f9622 0x18d42af84890cb2 0x1d8c2fa8605126a 0x25144c68a8d0286) (w 0x65c52988bb011a 0x271c3b9837b0ade 0x65e0008aa71502 0x2a4c32f86cb156d)) (q (w 0x2632144ca53094e 0x10cc21d87ad063a 0xccc06880d308c6 0x9f44d9808700fa) (w 0x1b5c140889b0806 0x2a3412985390512 0x18643fe886517da 0x7fc6b78bef1592)))) (q (q (q (w 0x65c4a488230766 0x271c1bd82990b0e 0x2a04551860912da 0x147203ec001154e) (w 0x9e42968503012a 0x2b9434487250e3e 0x19b446288a91692 0x21e32d837b005a)) (q (w 0x200c2968b491b21 0x162424181ef0a06 0x1d8c1bd802d010e 0x380c0fb40878cb6) (w 0x21c31181a90b66 0x128425d850b018e 0xabc2a6823704a2 0x1eb419d83130632))) (q (q (w 0xbe40eb871b1526 0x100c212827d134e 0x2a3404687730ade 0x7c40a189c7128a) (w 0x18244b688bb131a 0x196411089210a5e 0x18d42e18a530abe 0x42e389491546)) (q (w 0x24d431a8489067e 0x22ec4a285f50c0a 0x171c2e1894914a6 0x2a044e3837b00fa) (w 0x7145c78001154e 0x39042198cd680fb 0x18643fa8ac311e2 0x208c0ff8d691592))))) (q (q (q (q (w 0x2e3c553860912da 0x2c3c4a485c70272 0x15bc540807d074e 0x102c00081c50532) (w 0x1c9c334407d8002 0x31e7288a84810f 0x280a069cd0b00f9 0x7160698197994a)) (q (w 0x215446a8e97070d 0x1dcc5fd88ab114e 0x43bf8a0083df 0xa06304895483ef) (w 0x2c3c4f5892f1162 0x2edc2e181f707b2 0x27e43b1829913e2 0x7de0008a0113ee))) (q (q (w 0x7dc144c6d90ef5 0x27fc0008a010f82 0x10cc38581ee83ef 0x33a0f7ccd716e2) (w 0x1dea189c5f50c0a 0x450083198daa 0x71606981c503ee 0x13c427a853d099d)) (q (w 0x14cc387873c83ef 0x2cf464f431d81ba 0xdbe55d833f9092 0x7da241c3471c4d) (w 0x55412a8495143a 0x23436b83d7133a 0x147662d84708967 0x173e5ce8b2d1ce1)))) (q (q (q (w 0xa5a336c3430752 0x5844484297861a 0x18e41bf430d82b6 0x1a163b38df286ff) (w 0x24d20d7c447035d 0x1d9c1b747078c56 0x7cc0c1436f81e6 0xf43fb89890e1f)) (q (w 0xefc20780f30dd2 0x7cc70e8bfa8e4f 0x15bc3938987018e 0x325a063c3bf01e6) (w 0x262413486e911a6 0x49c09983a1130e 0x1cf623e86848e4f 0x103c1ec8727018d))) (q (q (w 0x7cc5fa40c7877e 0x31c4bf87278266 0x3cc3b3856f077e 0x10cc23140c7838a) (w 0x22a63ea884e9007 0x25aa464c6d51d4d 0x1ee454549558f72 0x1dbc3b98a12934f)) (q (w 0x21cc7248bc49367 0x2b6c5ca87cc971f 0x2e3c724894a95b7 0x49c01e4b8f978a) (w 0xf640638a911602 0x2a2c23e86850682 0x71420780f3077e 0x2ba446487450ade)))))) (q (q (q (q (q (w 0x2e3c3dc8bc507b2 0x2f141ec8ae90f1a 0x103c1b78c24818f 0x18e472c4b9d838a) (w 0x2e3c0638b9c97db 0x2e761ec8744818f 0x129c5a584d91461 0x2e7454a876f0cb6)) (q (w 0x225c44e8b491102 0x2a3c65d8a550b26 0x15bc1ec88c915d2 0x7cc21d8ac689b3) (w 0x32842298bf4973b 0x286c09c836f11f6 0x31c55283bf09b2 0x1d9c2b78b8f01e6))) (q (q (w 0x10c2063cbc5038a 0x1eec52444d98f76 0x30be18c893e971f 0x2702620cbcd1505) (w 0x1b3c5484c4d8c42 0x12bc2568d9698b7 0x2f14574878c98bf 0x395a574c0c70b86)) (q (w 0xa2449b4c798a82 0x171c645c3e318fb 0x31c5e28ae90b86 0x37e4708894a95d3) (w 0x2f1406385c715d2 0xe1a063c5a10b0e 0xd0c3b3856f1152 0xcdc19a803e95d3)))) (q (q (q (w 0x274e4e98ab4866b 0x1d9c59a874106c9 0x323e304896c978b 0x31c0e28c9381f2) (w 0x112264ac0011502 0x150449a44498bea 0x2a0430286590bea 0x32a60008c9f96e2)) (q (w 0x31ec02d80630a59 0x2664159405b88fa 0x31143f6826904ee 0x91429680a903a6) (w 0x492031ca3d046e 0x1ce423b85af0942 0x2340318365178a 0x11d4281805b14a6))) (q (q (w 0x32a411089210666 0x1f6c55f888105b2 0x112c10a840d1026 0x1894071870b0866) (w 0x225c44e81f10c46 0x2dc466b896d1142 0x3b5c3048591131a 0x1d9c2b783d71546)) (q (w 0x271c51e80c7038a 0x454086191292 0x3a3c738405b992a 0x2a6304896d00c7) (w 0x286413bc3430752 0x15bc64a805b06cb 0x2a0406381c50ece 0x4649405b8002))))) (q (q (q (q (w 0x164c5968bc48fdb 0x140c2968485048a 0x188c3128141027a 0x24844c6840d08ea) (w 0x874110821712da 0x28f43b3856f03d6 0x186465449998002 0x31162068c8e965b)) (q (w 0x24d2656ca810d0a 0x294c3028da10bea 0x1fb44cc8b2c9963 0x31c0e28a8100b6) (w 0x2fc202dc0011292 0xe1a3f6c279095e 0x2dec02d445588aa 0x464f80c680b7))) (q (q (w 0x23443ea880e9333 0x2664110892108ea 0x85420681f105b2 0x182466b896d0866) (w 0x28f40e287670ade 0x31c76b898d138e 0x2a044a4805b192a 0x1814540480f8002)) (q (w 0x31c47e880e91a3 0x323a407c0011502 0x2ad445587db1ce2 0x28643b683430752) (w 0x31c0e285a1101e 0x16e0008a8100b6 0x181449a86351951 0x454080c70bea)))) (q (q (q (w 0x6a42978502901f 0x17d430281bb126a 0x2f14122852d147a 0x164c45087db1016) (w 0x31c0e287670ade 0x1fc247ec001147a 0x1e1c092812316aa 0x11dc23e8a53011a)) (q (w 0x884490847511fa 0x25b420681f1101e 0xb140a0813d0c12 0xf5c76b82cb131a) (w 0xd6c2b785a10b0e 0x25244e381c50ece 0x16c09380011502 0xd94063878f192a))) (q (q (w 0x31c0e287670ade 0x2dec64a80011502 0x4f621a838080b7 0x50638b844f17fd) (w 0xe6c38088371621 0x95466b82150732 0x2864594899d0106 0x2a212ac619138e)) (q (w 0xd0c54087670ade 0x2ba2054c2550752 0x9561d487730876 0x2a4a054c0a91519) (w 0x181463289350e2a 0x343c5298b710bea 0xd960008b290c32 0x16bc048809518bd))))))) (q (q (q (q (q (q (w 0x2afc4e48a93037e 0x225c38a880b000a 0x18142c889351142 0x10343118b710bea) (w 0x85c4b68921131a 0xd940f5821d0442 0x28f40e287670ade 0x186406380011292)) (q (w 0x15bc64a80a904ee 0x16c4a481c50ece 0x160008a81018e 0x73c0dd88070b21) (w 0x25b44c6840d03e2 0x324c3b3860906fe 0x42b78a191652 0x252410b8cb08123))) (q (q (w 0x3a3c12340959502 0x25423f87cf103a 0x4fc4c68c95195a 0xd0c0a183a9028a) (w 0xa642b780050122 0x252451e81c50ece 0x454080c700b6 0x294c0468906800b)) (q (w 0x272454985a9094e 0x2dc42a087150a8e 0x24d444b8635157e 0x3e42fa86050b22) (w 0x1d9c2b7860912da 0x2460008a811292 0x18a054c4770d09 0x1d9c304896d01f2)))) (q (q (q (w 0x714002809080c7 0x4063805b151a 0x16e3808b10800b 0x1922002cb7b0009) (w 0x2c4438085fd042a 0x2a0476b80c68123 0x1824063413f8002 0x23c20e7c0011502)) (q (w 0x73c09f898d0266 0x5cc00087670ade 0x102c0e28005077e 0x2a0209fc0011432) (w 0x1f6c55d41cf8c12 0x2be44e984531156 0x1dcc1df80f31ad2 0x9de09c82478686))) (q (q (w 0x7fc738884312e1 0x25b21b2c343077e 0x2fd21bfc365039e 0x4e41bf83818416) (w 0x1d9c2b783bf027e 0x140798001018e 0x8045fa4005838a 0x8061ec877e827f)) (q (w 0x1dea229cb211425 0x1d9c63246858d9e 0x203e5818aea900f 0x1c3413d481d914a) (w 0x203c4698c9715ca 0x15bc23e865b007a 0x9ee07d84a70ede 0x234c5e5872115c9))))) (q (q (q (q (w 0x196c518880f10fe 0x181417d483788fa 0x284c38a85f510ff 0x23f63cc8a0f1ab6) (w 0x1f3c46988250609 0x914407812d026e 0x359423e865b007a 0x1dbc07987670ade)) (q (w 0x4cc3874305894e 0x209676b89888e1f 0x3cc3b3856f0e4d 0x1f0462d4907877e) (w 0xf643678a1292e3 0x20da4ccc77f0ef6 0x394450b8a1104f6 0x8ac100893107c6))) (q (q (w 0x129c3b782990ade 0xc64508427b9332 0x9ec100802d060a 0x140e282991332) (w 0x8041448a0884f7 0x165a13dc00504f6 0x20de27e83058c12 0x250227fc5f509fd)) (q (w 0x272672489998d0a 0x234c5d08e931695 0x15bc23e880f114a 0x20da572c4a70ee6) (w 0x1dfa41bc35b1c92 0x10340544ae99916 0x1c0412789250cfe 0x18e415186090daa)))) (q (q (q (w 0x24ac49e893f1c2e 0x20dc56d8e49124e 0x272457484a715ca 0x2a61d483430ade) (w 0x26641f189710ef9 0x25c632383f0906f 0x1413d88370151 0x2a2a41bc1c5018e)) (q (w 0xf8c72889998f82 0x2a441b8ae5185e 0x140e280c704f6 0x27267088858906f) (w 0x2724572c7c1128d 0x1406380a9106e 0xe02054c1c504f6 0x3cc1d487670ade))) (q (q (w 0x22a465043818272 0x186466b88378866 0x2a407989c984ee 0x7143b3856f04f6) (w 0x239c39540a9818e 0x186441b87aa818f 0x1d9c2b7878f048e 0x1c24d424781e6)) (q (w 0x9a427c8b85103e 0x9ee5e08389046e 0x16b227ccb4905c1 0x5143f6472b974e) (w 0x8fc23e8b308fdb 0x2cbc2c8481f8ece 0x284c5798a08906f 0x2ba62ac8c7e91cf)))))) (q (q (q (q (q (w 0x2be650486d31421 0x233c462883109f1 0xd0c32d823f0cd6 0x24e561809289f3) (w 0x1ea4596c54919ad 0x19cc1b34b2f8f1e 0x22621b3c3791c4a 0xde626889f9176e)) (q (w 0x184c28685eb1cad 0xf846bf8367021a 0x69a086c6c70f1e 0x335c385861915f6) (w 0x129c3b7878f0f52 0x8261048bb486cf 0x2cd23d4c3c31ba9 0x2ad240fc81f0e82))) (q (q (w 0x11f440f48999552 0x2fea40fc767047e 0x119c26e4aa99552 0x1c43c88c58956b) (w 0x198c4f589f10272 0x23844f847918ec6 0x1caa470c9fb13d6 0x4e41388c510e66)) (q (w 0x4e41234afb8ade 0x1f6c46588f2848f 0xbea598c8a1113a 0x243a17dcd7f0bd6) (w 0x1f6c1ae429d853a 0x9f402d82a296ab 0x28c202dccd7089e 0x2dee5438a3188fa)))) (q (q (q (w 0x9ea5d0c3170e39 0x16842c388fb067e 0xd0c07987670cbe 0x9bc395427b8ee6) (w 0x97433d433f828a 0x320465f4ba7892a 0x2ede36289d4976b 0x2f0653f86b314ed)) (q (w 0x2d164d2808d1689 0x2a425e2c7170d29 0xb825e5c9df0d82 0x2ae441688d51542) (w 0x196c3b1884f10a2 0x263262dc343047e 0x3a8c1c44c5f812a 0x225a397c7330e5e))) (q (q (w 0x1cbc2c888a11b5e 0x34009888c8e5f 0x17b42c24c7f802e 0x210e421835c9917) (w 0x325654586a71509 0x382240fc6bd103d 0x49c0f44c978c6e 0xfc1be8bc483d3)) (q (w 0x2e0e2478b82993f 0x3bdc2c8840d0f95 0x32a662d8e828f97 0x2112210c6a50841) (w 0x7fc4b14cad8866 0xd2c21a81e49963 0x8f442a8e831b1a 0x164441b88a10472))))) (q (q (q (q (w 0xd0c1de87670ade 0xd1437741e584e2 0x227a377c741068e 0x227e35e8767047e) (w 0xd7a22ec44708b9 0x22843ed8a1f0e82 0x1af411f847d175e 0x227a50fc7670ade)) (q (w 0x29da44fcb110de2 0x14ca65bca8b0f82 0x2bcc42c4cb98f82 0x336e3408af5197f) (w 0x2a42672caf314a1 0x1bc433584210d6e 0x8fc41b87411622 0x1d9c2c8889d1196))) (q (q (w 0x261c3238d1899f3 0x313467c8a891422 0x91e2b78819048e 0x24fc0f28b211421) (w 0x8ac67c8a87150a 0x91e40c856f048e 0x20641238cf914ed 0x12bc48742478ade)) (q (w 0x324355868905f2 0x28b45458a8519aa 0xd1c1a28a87136a 0xd8411e823f0e82) (w 0x3bbc123840306ba 0x228444b87db1692 0x20643b3856f0b22 0xbe63e08a90848f)))) (q (q (q (w 0x285a487c6f71a79 0x34764a38d139642 0x348659784331951 0x1f043528ccd1a3a) (w 0x349e079881905f2 0x1aac5908d21141d 0x29fc53c8d9509fa 0x184466d82471a4e)) (q (w 0x91e65b88190bfa 0x33e4450840316a9 0x2d5611f87670b22 0x12e43be83930d31) (w 0x2a243668715165e 0x20dc11f8a4b1422 0x12e63b385fd0c22 0x168425c8b551bf5))) (q (q (w 0x1dcc39c88190ade 0x34743e08af48973 0x1dcc3b784b901e6 0x1bc45984247848e) (w 0x10344b586b71622 0x1f6c11f835d0806 0x15bc2c88cb71142 0x12e612388190ece)) (q (w 0x9c427c87ed121d 0x26cc4ab834318b6 0x1adc5798b2112ce 0x25ac4ae896512d2) (w 0x3ec2cb822b0fdb 0x91c25c80f301f2 0x91e40c87670ade 0x8fc3e544b98c12))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c2b78af31496 0x1c745ff47cb8c96 0x1f2c2b78b54906f 0x1c3c49f490f9032) (w 0x284477a87ff1642 0x15bc2c881e51142 0x28b4543864b0ece 0x1f2c4878a851bf6)) (q (w 0x91e12388190b42 0x8ac25c87ed0b2d 0x91c07980f901f6 0x91e40c87670ade) (w 0x2afc28184851db9 0x189407186bb101e 0x4cc3fb87f50c46 0xd943e3870f1382))) (q (q (w 0x20643b387990ade 0x38e3b789d113c2 0x25d425cc21717d9 0x24b459089cf15fa) (w 0x277c3b3878f01c6 0x18244a9840d15e6 0x27744ea8db913b6 0x254c6dc86a081c7)) (q (w 0x38e12380e301f2 0x91e03582071a8d 0x9ac5cc884d170d 0x188410745038872) (w 0x21f4425420f8c32 0x1bfe3b386ff0a4a 0x2ffa3e5cde714a1 0x2bfc36386471742)))) (q (q (q (w 0x5443bd8d19089a 0x1f043e547ed87b6 0xf9462a8ef68f97 0x203e0b9837b06ca) (w 0x311a43ec61919ad 0x203c6f38a490e4e 0x203e40c87670ade 0x1b1c3b981e51499)) (q (w 0x24dc590877b1412 0x203c1158de7149e 0x203e07186630f96 0x1f2c3bd86d31ded) (w 0x1f2e40780f901c6 0x38c3e58de713a9 0x1f2e2508d1e81c7 0x3052407c20b1ad1))) (q (q (w 0x27045af490f81c6 0x25da4e8c79907d2 0x28b6219843b18a6 0x18d4544cb4f145d) (w 0x27bc16483130abe 0x2e542d64b559bce 0x25dc5c3c14310c6 0xdec13883e50972)) (q (w 0x1e3c4e6856f13a2 0x2bcc4fd876f0efe 0x1c3c5af49d193ee 0x1ffc5a483cb07d2) (w 0x1c2c2c888a1112e 0x1d8c4e8861916e2 0x379c3bf89fb13f2 0x1e642b7890f15e6))))) (q (q (q (q (w 0x38c4e68ca713e2 0x25dc1388b8687d3 0xc140b984b916be 0x1dbc3bf878f0ade) (w 0x28ba4e8caf313f6 0x85c5908b5507ee 0x157c30486590b2e 0x274430c8cd71cae)) (q (w 0xfa448789f715e6 0x27344f8878f194e 0x2c0c56b40e381c6 0x2a4455583e9914a) (w 0x207c3b38a8b1c76 0x243e40c87c10ade 0x2a2c44f8403143d 0x3a0a4e8c56f1c76))) (q (q (w 0x1ac43b783670866 0x1a2c13984dc943f 0x1544324870b0bc6 0x10a4327844b063e) (w 0x262c04881fb0192 0x155450f8a170fda 0x220446a88b71516 0x2afc42a8b031c9e)) (q (w 0x2aac45588a5114e 0x2a443b786b1094e 0x2a5c299896b13a2 0x1d9c2b785a11386) (w 0x8ac07380f90c96 0x206448787c101e6 0x2c443808a8a83f7 0xa8c4b58429113e)))) (q (q (q (w 0x335c50b844f0cda 0x15bc4e1820f1316 0x155a107c6210c32 0x1f0410744dd8416) (w 0x39a20fdcdb903f6 0x2a2a107c7f70e72 0x20642b7881f1c76 0x155607c8ef88aa3)) (q (w 0x15460fd8a7f0aa2 0x24fc0f8813317e9 0x1d9c1bd8b211dea 0x2b5a2abc56f103e) (w 0xd0c7388849167a 0x25942ab8a110bc7 0x207c3b38a770c12 0x155e40c8e3b0ade))) (q (q (w 0xc7c4c2843301f9 0x1c5c0a0884f17fe 0x100c06484291206 0x29dc4d8847d113e) (w 0x399207ec6090ade 0x1f341558c9d037a 0x240c4278829114a 0x255c20187730686)) (q (w 0x2c8411f847d113e 0x15bc07e859712ca 0x155c71d80f901ba 0xcbc36181fb1032) (w 0x2e3453b41418aa2 0x17d43028800837b 0x207c07c80fd12c6 0x1c5471d856f037a)))))) (q (q (q (q (q (w 0x1b0c0a0861916e2 0x3f60fd88190aa2 0xfa20a0c8310459 0x854507422d8ece) (w 0x32458881e50e02 0x18645b88cd70636 0x1dbc253822d0b52 0x28a44d88a7b14f2)) (q (w 0x8b62b7881f14ee 0x1c3a2a8c6dd0ef5 0x83e3b389c1041e 0x8b640c86090459) (w 0x3bbc738847f0ddd 0x229c3ed899111aa 0x11fe20688ab114a 0x395c282850d0c25))) (q (q (w 0x129c23f85a90c32 0x258c53c86c30ede 0x161c53f8a2914f6 0x251a23fc78f0ade) (w 0x2c843ff898b0e1e 0x2b5c50b88a11dae 0x28e4548876f03ca 0x15bc40f8767152e)) (q (w 0x284c107882483cb 0x25044b38277081a 0x9de5978836841f 0xfa625383e90b51) (w 0x1d9c2b7820f0ede 0x114c2f18966841f 0x26cc1f484538ece 0x1d9c2b7820f1642)))) (q (q (q (w 0x1dbc651420f88fe 0x6243fc846287d3 0x103403881ff0aaf 0x33522d4c9671282) (w 0x2494202823d025a 0x11b4738836106c6 0x281c34587410dca 0x225c3ed8b491dde)) (q (w 0x1d9c56b8c651142 0x10aa096c4a70ede 0x4b42d4440587ee 0x255c2068462825b) (w 0x19644d98e8303d6 0x21540968b2108a6 0x150456b88a110ce 0x335c72b870b0866))) (q (q (w 0xcbc107861916e2 0x8b423f81e50d86 0x4b63c788190ece 0x1fb422580c90121) (w 0x26c42198e83141e 0x2cbc2fe8d948123 0x393c53b86110122 0x168445588a510aa)) (q (w 0x283a048c76f0ade 0xa8c10a89850286 0x227c5888a770e02 0x335c72b871b0192) (w 0xfa45fd861916e2 0x13f44d88a790122 0x363a048c78f0ade 0x2420f2ccd7165e))))) (q (q (q (q (w 0x24609688190c12 0x18e45a78c7916e1 0xd0c56d894d041f 0x259c59084a712ae) (w 0x3e4048859712c6 0x206407e878f025a 0x241c3e3409183f6 0x254c07ec79906ca)) (q (w 0x1cf2096c9db0c12 0x38ec4e789dd0686 0x1034096892d1642 0x20642b7860912a6) (w 0x3f44ed412d93b6 0x2bf4107897481fb 0x3f44968b21139e 0x4b43508953081a))) (q (q (w 0x1e3c0fd89db0ece 0x3e40d540fd8122 0x7ec04889db01fa 0x3f61a18e708123) (w 0x4b6331876318b1 0x1e643c8870f05fd 0x2aa41bd885a83f7 0x27ec268807111c2)) (q (w 0x50c1078976845b 0x2d7c5168271071a 0x8b449782ff8efe 0x13443cc89fb1456) (w 0x27dc3c789ff0d86 0x2dc42a08312845b 0x2c6a1f4c639169e 0x9ac3118a310c4a)))) (q (q (q (w 0x218c64e87410692 0xfa44bb81430f9a 0x24bc3bf8b5f0ee6 0x21543ff8abf03f6) (w 0x15bc09688a1112e 0x1b0c4f689fd09a2 0x27e2096c9f713fe 0x3abc116812d1c76)) (q (w 0x27fc2b787c113ee 0x4b60718091139a 0x11f42b7881d1939 0x1c5418941fb8ee6) (w 0x7ec30c8b71045b 0x2d7c1f489770286 0xfa618281730efe 0x198c1f4837913f5))) (q (q (w 0xbfa1bcc9ff0d86 0x27ec515830502e6 0x27dc1bc89f91c76 0x15bc3c7812d182a) (w 0x27344ff86c309a2 0x3182048c0e30122 0x1a3c27740e38e2e 0x18ac49a856309ea)) (q (w 0x4b666b8b2f17fe 0xbfe54081f1191d 0x228459788671005 0x17d43028591126a) (w 0x1eac5978706860b 0x18d438a8acc86f3 0x73e20581ce87d3 0x11b6206845392da))))))) (q (q (q (q (q (q (w 0x3b5c4c681f10609 0xc164b68a010ece 0xc1450c834300c5 0x11b42058a810c12) (w 0x20644f38aa3065e 0xc16048856f1402 0x36606c85f10b09 0x11b61aa8b910802)) (q (w 0x280418280f908a5 0xd3c72144538122 0xc0e1e8830288ff 0xd2a2d4c6a5136d) (w 0x1dcc14d434b8ee6 0x16763df859c8537 0x3412235c46b16e9 0x1dbc5a545758aea))) (q (q (w 0x17c623387228bc7 0x3a0a311c3b71d0d 0x11a4686466d8ee2 0x69e3b881a68ddf) (w 0x1baa383c7631541 0x1d9405546eb8ec6 0x51e1eb81468157 0x9d2391c3dd1289)) (q (w 0x145c56042758ee2 0x1ce2d380728a2f 0x35a21f6c3ab07d9 0x119c5be473d8b8e) (w 0x1e463b987de88cf 0x1ba2234c4691cf9 0xd3c24446e98bb6 0x135600784d48913)))) (q (q (q (w 0x22ea389c3d10e25 0xf4423047c787ba 0x1f7e0988b9c88c3 0x2cd23f6c3ab18b5) (w 0x171c4e047f98ec6 0x30635280c09003 0xbba401c7631dbd 0x1d8c47c42ef8b4e)) (q (w 0x13e635284f8903b 0x1caa40fc5d11551 0x1dcc4e9472b8ee6 0xcfe3b9833e904b) (w 0xb8241bc7631a49 0x18e431342e1847e 0x212e3b3884a8c4f 0x19b22f1c6a30bc5))) (q (q (w 0x11f475b466d8756 0x135628684d490b7 0x13e23f6c6a50fd9 0xeac17044f98eca) (w 0x227e6b5809085c3 0x4fa453c76317e9 0x29fc4b581390ec6 0x1c546008c50827f)) (q (w 0x36543b981390ec6 0x1f045078a77127a 0xf8421385fd1afe 0x23863b188ea9177) (w 0x29dc4b1893d0272 0x23e62b787c1141e 0x241e13e861903ad 0xe9c1f088bb11f1))))) (q (q (q (q (w 0x1b343e08a489177 0x23aa45dc8bb0efa 0x23e62b788eb8272 0x1d8c47c8c19126d) (w 0x18245048a4b12ba 0x339445d88e915e6 0xd446be8ccc9177 0x270c13e803f1afe)) (q (w 0x11c468f490f8f1e 0x5c0068511125f 0x197c2fe86110026 0x8cc1fd803e928b) (w 0x17ac2f68cd71bca 0x1c5c3c78d7f0c26 0x17b6363865f0d22 0x17b43e089b104f9))) (q (q (w 0x1a4438b8e730b0e 0x31fa2f6c6c70cbe 0x269413e8d7f0bea 0x243c4a285ed15e6) (w 0x39cc34887150e2e 0x17b645d86c70cbe 0x275245dce4117e9 0x2d922f6c5ed15e6)) (q (w 0x82c665490f80e2 0x251c53f847d00e2 0x18243bf83a71516 0x285c09f8946928b) (w 0x15bc3bf83a71516 0x25ac72088f8827f 0x18645618cd70866 0x4e448788990fea)))) (q (q (q (w 0x251c3b988e900e2 0x30644a2813f142e 0x25163e08a0e827f 0x243c53b8e4f0fed) (w 0x28fa4c8c56f0f82 0xe9c4a289910f82 0x1e640db86090efe 0x11f45564945827e)) (q (w 0x283c53b8963127a 0x301445749918f82 0x23f43b180710c72 0x15bc5088bb91262) (w 0x23f6474864b09a2 0x10cc0de8e4105a1 0x2b0c5b88cd70e2a 0x1fdc3fa86191606))) (q (q (w 0x1c409c890f1132 0x1dcc474864b0ade 0x249c0a181fa837b 0x13fc49f86190c72) (w 0x25144c888fd037a 0x2fda09fc13f0d02 0x306409f41bd88fa 0x254a09fc5ed1c76)) (q (w 0x4e44588ded0d42 0xb4660c892c83f7 0x6f445087ff03f6 0x7ee2b7847d0ec6) (w 0x273c0fd8e3b13b9 0x24444f85ed027e 0x7ee38383f2827f 0xfce0388139103d)))))) (q (q (q (q (q (w 0x1ac6838cfd1229 0x18e40ed818916e2 0x4cc45089790ffe 0x15bc5fa8591024e) (w 0x7fc6f38a110ec6 0x28246018a0f1dd6 0x76e1d3835b16be 0x335c56184331175)) (q (w 0x82c6f686190fea 0x4e42b78a79101e 0x335c561838a8bdb 0x37b41c5c6190fea) (w 0x1cba350c139101e 0x4e42b78afb1d26 0x1aac53f472f84e2 0x22ee13886a10e5e))) (q (q (w 0x17b247ec05b145d 0x2a122f6c9b31176 0xc546f381ff114e 0x4e42b78799149a) (w 0x1a9454548a78c96 0x1cbe39788bb8d56 0x7fc564838b0e79 0x9c43978de712ba)) (q (w 0x4e42f68609114e 0xe2e0ed83a71366 0x1cbe461827d1afd 0x1cf6323863f089e) (w 0x249c3858b7117fe 0x2afc5a48ec70796 0x24ac450889710aa 0x229e2b787630b22)))) (q (q (q (w 0xa943c8827503f5 0x2d2404988cb0696 0x227442a8831157e 0x9c42b788a1112e) (w 0x16440fdc65b0ec6 0x22ec3b18947065e 0x25044a18de7127e 0xe9c0ed838b126e)) (q (w 0x1dfc4d9802d0ade 0xa6c24289a283b7 0x10cc4ee8aeb1006 0x2c0c5618abf1692) (w 0x1fdc3fa8cd700b6 0x186c5f789750d06 0x31343508ded0c32 0x27842b7880f0416))) (q (q (w 0x9d609c89931baa 0x379c4a988e113b9 0x4e413a89db0c12 0x277c4e78dd5125a) (w 0xb42b781db13aa 0x24409f889f1366 0x285a0edc0911832 0xa6e1e484a709ba)) (q (w 0x18e402d885b1421 0x4cc4bc829b141e 0x15bc1e48071103e 0x300c507429b9336) (w 0xa6c5af877e8717 0x60214dc35b1426 0x335c0ff84331c82 0x192c30c8ac3062a))))) (q (q (q (q (w 0xfcc2f688990fea 0x1e640388139121e 0xa6c1d889b30ade 0xfce60c89408303) (w 0x249c49f873d00b5 0x13761d888a71256 0x17b62b7886d0379 0x262a30dc7c11385)) (q (w 0x9f4227873d8f82 0x1df436e810d0c36 0xe340a184dd07c2 0x161c32583670866) (w 0x1ac425384d10ade 0x24fa086c3f304e2 0x18e402d43679832 0x137621d8e7e871b))) (q (q (w 0x24ac49e838d124d 0x4341b384dd1832 0x9c425386b10bda 0x15bc14d818107e6) (w 0x276c0ff81aa821b 0xb446ea827517de 0x4344ef89cf094e 0x227c01689b303b6)) (q (w 0x3682086c091027e 0x1ac4548413f842e 0x293c05441818d86 0x1a8434181c483b7) (w 0x2fbc1c089fd13f6 0x1d9c4e441c58416 0x7162b781c513ee 0x1dec34e86d903b5)))) (q (q (q (w 0x14246ce41db821a 0xa6e71a80a884eb 0x1b945bd42d1942a 0x1a741f9c0a90dc2) (w 0xb441ec877d1192 0x1a140e242d18ade 0x2a22f6c3b30c96 0x253c26b86a19a96)) (q (w 0x225c44e8abf1196 0x11f43b181bd115e 0x135e1d981390ade 0x1b864fc8365064d) (w 0x4e44fb827b0389 0x71636a85ed0766 0xd9413d88070399 0x1b541d9813909a2))) (q (q (w 0x197c1168690839b 0x7344ff86a913f6 0x1b840e286d50152 0xb4426884d70bda) (w 0xd943048968839b 0x1b840e281cd13fa 0x134416885ed09ae 0x73634e86a0838b)) (q (w 0x1dea116ca870151 0x6f444e88cb039a 0x4342b7847d0ec6 0xf8c61741cd83b6) (w 0x4340ed81c50efa 0x1b5411641c5839a 0x4340e681c50d3a 0x81c0368188838b)))))))) (q (q (q (q (q (q (w 0x1a7436a83f280db 0x76c0e28b410ade 0x179c5cc410d821a 0x9c41a18a7f047e) (w 0xf6c6f38a0f14ee 0x7163bf83bd0ece 0x292457a89f7127a 0x38c46bf41cd93b6)) (q (w 0x2114219827703ca 0x1824492840d03e2 0xdec68e878b065e 0x24dc1f2823f15e6) (w 0x1e643bf8c29125a 0x171c2e185a10b0e 0x38c417d41db9d5e 0x10cc66b8b2f04ee))) (q (q (w 0x25e420681f1108a 0x285c25c8957065e 0x2bcc3c7823f0c12 0x3abc4e78a0913d6) (w 0x21744b341e59642 0x2a443048989065e 0x32a2116c9df13f6 0x9ee4f2898b0876)) (q (w 0x1f34477840d1299 0xd0c3f6860904e2 0x2bf420681aa85a3 0x3abc13d82d112ea) (w 0xa020d5c7730ec6 0x2b0c42f846303e2 0x9c4197840310c6 0x28b44ff8b5512ee)))) (q (q (q (w 0x12e411681ab139a 0x2c847578af30f1e 0x31fa0d5c1e50d3a 0x2dc42a085f50c0a) (w 0x1f344bf8b4f0c72 0xd0c1b188411586 0x6ac4ea89f1047e 0x1d8c0ed877b03ca)) (q (w 0x1dea0d5ceaf0b86 0x217419341db960a 0x27744fc832f130e 0x2bcc3698a8b0972) (w 0x10cc33641e58f1e 0x21044bf8ac318a6 0x29342068e7115fa 0xd0c3048e3b12ba))) (q (q (w 0x27544f88a4b0ece 0x1dec57c878f03ca 0x3abc0d581db1642 0x17042e385c3039a) (w 0x20b417041ab821a 0x16463641cd9692 0x20c458182a90b2a 0x151c1e588d911a6)) (q (w 0x18d42af8b710e16 0x23a46bf85f51186 0x2504352876304e2 0x217c23141e595e6) (w 0x218c0f887f2845b 0x9f470b89270876 0x251c19781e50806 0x24ac2b78799147e))))) (q (q (q (q (w 0x35ac498827111d2 0x79649e8af31282 0x234c1c185a50d11 0x24da13dc76f109e) (w 0x171c2e085c303ca 0xa066c081a683cb 0x171c2e181e503b5 0x4342e3892d021a)) (q (w 0x6ae0d58c190356 0x4342e385c318f9 0x4360d58e490356 0x43454081ab8816) (w 0xb463a583a483cb 0x79217dc40b1501 0xe041bf43279dae 0x26321b2c5c7021a))) (q (q (w 0x1d9c2b783270e4e 0xd9450c85c7077e 0xc9e0868a011292 0x2a4c546869f1545) (w 0x2bfc3a7828710ee 0x1a744e381471602 0xf5c0868a9b000a 0x51e1938151060a)) (q (w 0xd0c1d4806303c9 0x28042b781471432 0x14c1654063821a 0x4b601b812c828f) (w 0xad4174821504ce 0x1a7c5498287143a 0xd9634e89c70cc6 0x28741bfc7f109e5)))) (q (q (q (w 0x343c091824f0cae 0x12cc3c382cb0c12 0x271c0468365151a 0x2864594878f0d3a) (w 0x51c26543659546 0x354c71e88770e2a 0x1ad45498a8d0cbe 0x2a8c1b28a530d52)) (q (w 0x1a744e38a191652 0x51c6228afc828f 0x1d9c002898d03ca 0x2804182832700c6) (w 0x43454d85870b42 0x158c2af800c80c7 0x226c5c28308828f 0x79632f82530dce))) (q (q (w 0x317a182cd810d11 0x2a8a184c1430272 0x1f045404327821a 0x28641938ed706cb) (w 0x322c5b94381821a 0x2c9c12c828f0cc2 0x9f4736810106e2 0x37dc15d839f05de)) (q (w 0x25241e98b391dda 0xd3c1c0898d0266 0x271c2c385a11432 0xbbe0938063021a) (w 0x111c1a881b10801 0x2e0c13e803f126a 0x197c3328dfd1ce6 0x6c63c789c70d92)))))) (q (q (q (q (w 0xbbc1f9c7c10611 0x23c2177c327021a 0x182408684018ade 0x2c4462b87b489af) (w 0xf4c63482b906e2 0x198c3b184d70b4b 0x18c1a7810d138e 0x135c39688008bcf)) (q (w 0xaea26bc10d1292 0xae44ce837104b2 0x135c2f6c3d308fe 0x4344e385e7151a) (w 0x23c226bc063069e 0x2a345dd876307a6 0x9f4588870105e2 0x18643d5844b042a))) (q (q (w 0x6ac540860909ae 0x15bc50c8381131a 0x4343c78063138e 0x6c4549438185de) (w 0x31422f3c2710363 0x19964c6843b1c82 0x21543ff8e63012a 0xbbc2b785ad1156)) (q (w 0x18244b683810ee6 0x1a8608681ab1502 0x2a32370c1730801 0x1ccc3b183890bce) (w 0x398c3fa8ac30dc2 0xbbc4f38a53012a 0x18244b683810ee6 0x43403181ab1502)))) (q (q (q (w 0x23c22f3c6a10c32 0x1c3c3fa8ac31c82 0x1b9621d856f1292 0x9c413582c310e9) (w 0x16bc203841104de 0x215455f846310c6 0x1dcc450889710ce 0xbfc2c882c38876)) (q (w 0x179c4c686a10c4a 0x6ac540860912da 0xc9c19782ef0702 0x15bc0868a9b13ce) (w 0x6540c88538880f 0x13b427786590ce6 0x163c49a84770abe 0x100c58885f50c0a))) (q (q (w 0x217c2d784630942 0x2a344298ac31726 0xb0c20387631c82 0x10ec31282ff0dca) (w 0x1a8430c85e7131a 0x6ac540860912da 0xbbc1c0837b0ee6 0x2a6c2b789e7065e)) (w 0x434529832700c6 0x323 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,15973769438),(2,74959636293042663672438869),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,1139534414608957561),(22,1491011),(29,9335092954871377789040),(30,31133566493744192247373846),(31,102266259734690),(32,4422080338314117699579800034803847),(35,549708549720457967030062203028),(39,569520426900938313425690534038),(42,8191322753158112985223),(43,4665444488107986224187216522969223),(45,9335083947669639676063),(48,812120101089538250969568321543),(49,76471199458972170373996564),(54,84628054328774575912026129),(57,6789226077373397647508),(58,828749752879423623),(62,614072969614363113974894600244),(63,7674552683927042113669),(67,881448370989392170525762658372),(72,626472922152257967014523101269),(73,8376927355219875934825392908984358),(74,76473708391824173130383384),(77,7416419872882147139732),(80,56825896815999337094086789),(82,1067447680156934276),(84,6235476935654840655957),(85,11363649243757330972717),(87,9961593105315117785094),(92,1022575346901097381969671741463),(95,1040455223410860239),(96,2393596711173106243296563449634854),(99,128452537793670347789828144),(100,1139514621251829917),(101,851279847053607069),(102,102762974708232078596694035),(103,981897982156111924),(105,54710128814497624928985140),(108,117661972979867),(109,968373436358566035),(113,1044962122512392367),(116,693273020434023943173495128069),(126,11363577186163427287069),(130,68915449876284992429301785),(134,9335173963580785205268),(144,954862087519273109),(145,954862087519248519),(146,5132006763497379267471860011638920),(150,42041865976275977738493939373434773624),(158,1819512527802261548),(159,1013423729102020761),(160,130871274849564955372757030),(163,1013429776953188485),(178,7932955736241568268447),(181,963857191877664901),(182,963870386419859607),(183,954848893111279751),(184,7896021713497137275014),(186,792300365559098929319363436565),(192,126450884223017),(197,9224421497627167219846),(200,5131865613848094112286770461081620),(203,16912908340),(211,108202919607636518030991401),(213,9334592986584470691860),(214,1335417),(215,8191196629828961018006),(216,5132063717202552598504293408899174),(220,138553498501241),(222,102762421305909871135760404),(226,41376765126254865524090760492090728468),(228,9298203974172413624516),(229,105015844151461),(230,8621046651157975999391358970568708),(231,139104865198200),(232,1139534415414280304),(235,139103724880047),(237,9187163161828126162968),(242,5132024103726016680109886097760425),(243,8486502177488013353110),(244,8191210140077751648279),(246,693273021577830175329086578713),(247,344402643510498397467852830119988245749782),(251,70126184003803232857030790),(253,2090412226147030781351096019993305943171308218610698551337),(256,16711606441),(260,693275741697817789794676293649),(263,9335178527662813733017),(266,105015642783906),(269,492749102924242514252317917318),(274,1040449724912705683),(275,7261652348470038079605539724869670),(276,93393873249063318258499606),(277,548888),(278,15200396372902674825248),(291,2109588493153420497722158551826449),(292,10773348927599370608644),(298,217903744186997766216063565844),(303,70126147096801536703266948),(304,1026919682631073957),(305,1026915284316102788),(306,1026919682362613892),(307,1026919682631049348),(314,963886882651480215),(315,139103657509038),(317,69121965406459675224003245069211983910),(318,1139514621721690274),(320,93998041227164625228193833),(324,16711753897),(328,819750800968704134),(329,138003609215111),(330,1035923583082487942),(331,1035927981732978822),(333,9187239715324404883541),(334,3434472669205577010997255577311417814017540102),(337,999894786331918495),(348,9334903782793958301858),(349,6789226077374270161046),(350,6789226075725002719382),(351,255046176052530008154142220296),(352,123710025072775),(357,6789226072426266509462),(360,1130507972356915350),(362,93094261502034655320621076),(363,8412697195593711812805),(365,64382089111547529435299997),(368,7261835529744121302002566739337220),(370,76473745596095335159365794),(371,65894390187793823386845316),(375,626433930900009674848736567316),(380,15435874401),(381,16644833400),(382,119687751809980541771923502),(383,9335169459981761388575),(384,108203214755541699262930991),(385,1040432131384615062),(386,93998336375069806460190758),(387,8449622213886123122823),(388,626472617706869497195896692759),(389,75264155684704446714396840),(390,9297983259302731743356),(393,1139534414608760884),(394,1035896090862026780),(396,16711983273),(398,4563995301281798630745121849835541),(399,1139541559890772130),(400,1013429776953188487),(401,14610330271413866733609),(402,1013429776952729733),(403,9334592994830807900180),(404,991260),(410,837766848812695697),(412,97318457409577),(413,105015240130704),(414,11879645328),(415,1906764406487333341657515841363975),(421,11437373169657520111635),(422,9224444015624163000482),(428,837769598330101906),(430,11363464596172608667668),(434,136354475212913),(435,1121521663688343576),(436,139104999022653),(439,26599578147829624672264217),(444,76473782579678566413746296),(446,1040433780048076967),(447,619040145826693944531045384326),(449,11437260579666835849238),(453,15033876534),(454,9335083949318907117727),(459,75264413961639477590433975),(471,1135026966690889852),(476,9298172442926567202940),(482,981897982156013608),(485,13208364209366676987945),(500,127008694231247),(502,886396201694690895436865437737),(503,1835129),(504,139103724880079),(505,626472617706946058389561991191),(506,1035947774888738918),(508,1135045107491635356),(510,981889732597473426),(512,41209232301600605717989186786751348758),(514,860291444757594268),(516,9335065933272807506022),(517,16643981409),(522,490279570148915054280358805576),(524,309521885896220999687650746397),(525,93996048654502607250948104),(526,619027450555899340452879679642),(528,107598678076772488547999780),(534,138551150149788),(536,15033409632),(543,999917328266616967),(544,93091014604860054724386836),(545,860288145685758111),(548,1139547060267761784),(553,76471199675162544740950101),(554,93696104726485523780485142),(555,732891937394506634678811959313),(558,105014904504479),(560,9334876759545986957460),(562,15302434965),(563,262473514794756239832910438404),(564,262474119257666047147497807878),(565,32039670540121858879045636),(566,619038331847659695132846284983),(567,887298196832829572),(568,896305396087570564),(569,950348591616016516),(570,19275854672725841474703588600423022609),(573,107599010100150317097787465),(575,1031424932129742981),(577,20273120547284908781218140492195332115),(579,11953868503918762827780),(580,1139532763663589534),(581,11953940565911115702276),(582,7859258844035449143429),(589,954875284611965060),(590,1026932878649892996),(591,1026937276964839556),(600,954851641890349191),(601,5030604622928554734056765014597752),(602,12027736550504854511622),(604,9224407988477619331225),(610,999917328669024391),(613,963883583378350214),(614,1035941177416278150),(615,1035945575865442438),(618,67103020661321796974485639),(619,23112503723244345897359539439317340970074301972500),(620,1835133),(621,1121500773102297223),(622,2109625641027444646751466701504543),(635,15089819494548301324294),(636,267426182051991750788048560132),(637,1819512527668027438),(638,8264952076524132671509),(639,9335092956520913240088),(640,8194719932245023845302328917532730),(641,292188005152248392858967859241),(643,923326993851793540),(645,932334193106534532),(647,986377388634980484),(648,119860593524899),(651,6936804533563708219540),(652,66526157938709),(654,60150848751903525773131908),(662,1842008532686258180),(665,810731503327289365),(666,108203214755541699263078479),(668,76472749273756421483430036),(669,107598678058758090038738980),(671,68009493773195773157253270),(680,1121522766354907304),(682,9335065872791547322389),(683,1785005567822171930207514672660488),(698,103367511418528140332621849),(700,732891939128536606404528775175),(706,981902380739747986),(711,1531272257522401300),(715,810733705034899477),(718,8120614942),(722,626466575402444033339975549081),(723,101167217795220),(724,13134545706772720951337),(725,11474298200596664598550),(728,255044967753976253774043537433),(730,9224389972980537901207),(735,999917328869679127),(743,26599504347340331794448413),(753,13208364209366677250121),(754,999895335282401430),(756,1139548160047677613),(758,5132063717201113662392902450618488),(760,30225949719762040749342724),(781,1335393),(785,93695551328666361425813529),(787,626466879183425430392174485654),(790,557139212270719285252192338054),(804,9335061427474694389918),(806,1032518464258541976168451186756),(814,1396146123605008409),(816,15436906723),(818,28319359730769258544992919267751010250324485259284),(822,11437445230550093045801),(826,70427788251393435828002964),(827,8560320698774741164228),(834,16711999657),(840,1121527164670107874),(854,126451958227017),(861,126034796794362138660061261),(863,138553498476640),(866,109959283810345),(880,41209232222371233244883061735212392470),(881,11275280424),(883,1040457421158785193),(884,1032472521277227706945060118553),(885,12544240883718544859209),(886,1044949476249747589),(887,30830486416546749686530052),(894,13429788193594314162220),(895,344407298404944070191838854271019434549268),(898,138554371768524),(899,107598235323386772274356229),(900,138554371571884),(903,84628054391824971097907220),(904,1648379043718479918),(905,614073574520278516832366526536),(910,131407076245678),(913,76473007604734096521314457),(917,1906764406487333341657515841339414),(919,626463553936445221958252167192),(926,10603995166),(930,136904701313193),(938,68915449876284992362192921),(939,1026937826452086931),(950,136353804632183),(963,7416419872881677353108),(964,11363446580123690868756),(966,13422796872),(969,626473526762809314453939830934),(980,92362802372633),(993,1751936540138848260),(994,1135007169977458713),(995,614086268241384489682369183816),(996,1787965337157812228),(997,70126220951324128565051463),(998,11437373169657520209951),(999,1823994134176776196),(1000,123709488152726),(1001,959366236768223379),(1002,15385107023414757572628),(1003,2089320948503085798942478038278166),(1004,12581242454956271116313),(1005,3547445),(1006,124825944559043676800860182),(1007,35666558688424741988196377),(1009,3318029),(1011,3514641),(1012,1031427681043259561),(1013,1751958533056086060),(1015,137453853335751),(1016,1126026365042745478),(1020,2109620692289638961272484285153300),(1022,3514649),(1023,3547417),(1026,3416349),(1028,3514653),(1029,3547421),(1030,3383583),(1032,3514655),(1033,3547423),(1035,6715317487940734992405),(1036,11274756149),(1037,11363649243757330931732),(1038,267426484283635823773781475396),(1040,125732122559045669837373448),(1041,9150287705672744869909),(1042,1906764406487444049144105954328598),(1045,844305635416530375101013893145),(1046,3481897),(1048,3547433),(1049,2352977417163207199191989248884756),(1050,14499618272979467206722),(1051,6896281739058520399835554216198148),(1052,1819512527466643500),(1053,217894373905014535678849130504),(1054,8264843990133075779605),(1055,122060489285767),(1057,10367340416192292880404),(1058,153522700824955426951527661588),(1061,42041906553433175445235715178368368660),(1062,2548009),(1066,3547447),(1067,1126026365982359730),(1068,13422567496),(1069,3800484190580992712745),(1070,3209981195945246973981),(1073,11437373169657520111647),(1075,3547457),(1076,5030493198955106028512255415451768),(1079,5829873772402676318229),(1081,10201571352),(1083,9335097462319832473769),(1084,80273342496875),(1086,16980099167),(1087,9335065931073784823862),(1088,3481929),(1089,3514697),(1091,756685010740740136),(1092,1026900988382969956),(1093,14610298737421724516418),(1094,900800198816596040),(1095,954843394345042004),(1096,1134987379439861884),(1101,76473118411300978417803400),(1105,35667038344320649416744982),(1108,11474397279788332630036),(1110,80273342496880),(1112,287228688692356057799315398681),(1113,963850593599782998),(1114,160630559239959010684460686724348699263001),(1118,3514721),(1119,819735405523927094),(1120,1035908187637710950),(1123,108202698242201285109932073),(1124,136904567087273),(1125,3481957),(1126,7416311777694326096007),(1128,1139547058924879968),(1130,3481959),(1131,107899876279781799720288264),(1133,1022566885453503851782761398294),(1135,12080586804),(1137,1008886589873487968),(1139,1121496369619075126),(1140,15099961385),(1141,19275591006353661038943748340603625492),(1142,810728206269186100),(1143,34155880916661281571020838),(1145,7221300422609028972431230869250068),(1148,2352977417767780771448796217548820),(1149,11474397279788466872340),(1150,76473007699312438347735202),(1152,1130504673687732372),(1153,1032473428561865710277509947433),(1154,138548934582325),(1155,9335092936726952558687),(1156,3434472669205577010997255577311419462680887300),(1157,8523395679379461947524),(1159,5679292592766211999118377204523028),(1163,69521425950599287018160262),(1164,900803498021822473),(1172,84628054247701536751951879),(1175,4706091024656361563805951980519556),(1177,1035946125218201747),(1178,1117012568181407864),(1191,103366404595866019574505497),(1194,10470006812),(1196,14698602646),(1197,89767022237457257977364516),(1208,139103724757151),(1213,139100973047983),(1214,2821381861122695204008484631596835364896964695),(1226,99135643833552435346219033),(1228,15301640289),(1230,9150409303414520447096),(1232,1022571721747150195846537592854),(1235,15301845092),(1237,2353014560199572512209739983388680),(1239,12618036865012607426579),(1241,126456051982423),(1245,2109620692288900960889202582781972),(1247,70126110207823037634510980),(1250,59489240650539215899052608955766726694),(1265,1044962122310688903),(1271,139103523274924),(1282,122060489285782),(1294,70126220762173494038659208),(1296,1031441426146336915),(1297,886434589627921210525738639456),(1299,100067638714425),(1303,1139532763999158430),(1305,767577837123087588934864535583),(1306,2150158272886700134584116373004294),(1307,824258248953766021),(1309,1026919679208005684),(1311,684615319523917848),(1313,1026920778719633462),(1327,981901280825409620),(1335,981902380337037398),(1342,89464348029144242225225736),(1348,76472860125371943567671449),(1356,693273021504043183640481521672),(1358,15089828501747556081668),(1367,1035927977974374454),(1368,8523224525002509770911),(1369,855785096552554646),(1370,262470492295739760873408970758),(1371,70126147164364328548991125),(1372,3416421),(1373,11363577188362450542617),(1374,118211594543302),(1375,3383639),(1377,3383607),(1378,2547993),(1379,2393542236369772647757286555721750),(1381,125357748330601),(1382,15973728467),(1383,2810137),(1384,84931392682915844300881942),(1385,12617996333166656643094),(1386,93694961032856553415680031),(1387,12544308435513730736148),(1388,118211594150041),(1390,1013428127551529110),(1391,959382182841196677),(1392,1387154318519672857),(1393,123708883837075),(1394,10201341976),(1395,136904768397465),(1396,812120101421584147895967621137),(1398,2352908082848419961259257281806348),(1399,11400367093718507192352),(1400,833265447134494760),(1401,16711999689),(1402,1008872294074548296),(1403,8264970073330456002600),(1406,35062058772539289297477652),(1408,828762948696793238),(1409,3416405),(1411,8707894651363880632489),(1412,8560329705974398525606),(1413,12544308436063486369812),(1414,1040449725517078678),(1415,833250051756556328),(1416,16980476092),(1417,720660063086247957),(1418,118210990170247),(1419,136902688022697),(1420,828761849185280148),(1422,10367597124669789364246),(1423,382492003651296324224686276110151416201236),(1424,16711606425),(1425,1126021966526398639),(1426,3416373),(1427,1116972980930379896),(1428,833258850064728118),(1429,84931429423264009921380372),(1430,139104261628094),(1431,16980238526),(1432,844307751627136604152753627156),(1433,2924885),(1435,1026904286045216792),(1437,17281749012675380203244990994883747848),(1438,3514709),(1439,1785062519713513823478733091405844),(1441,725165861937872926),(1442,8560118005452340666440),(1443,1013428126947205270),(1444,3383655),(1446,102762974708232081482604564),(1447,123709018071193),(1448,8264974595073636040744),(1449,574459795568388251079484244104),(1450,5132066191872930527852874240827444),(1451,10201538584),(1452,123709488251030),(1453,17281748995341499385625023305551626248),(1454,9187433413538822389784),(1455,1121498015665127448),(1456,2531625),(1457,126451958227045),(1459,123709018071185),(1460,8560320698775009566884),(1461,93091568128783305247465492),(1462,86871619936289),(1463,89466598545432033873960998),(1464,16980492510),(1465,139103389237426),(1467,8449437548707872874653),(1468,139103321964703),(1471,828762948898160788),(1472,103064763441275221303656456),(1473,9335097462319832735945),(1476,11437512784544503603238),(1477,107598678076773038304157764),(1479,123158725107784),(1480,1126024165750956215),(1481,3514711),(1483,732891939054749636707565772838),(1484,10920981453922841731110),(1485,1335421),(1487,981902380739747989),(1489,138000387637410),(1490,89464680084048367610806280),(1491,8560320698774204096645),(1492,125351372595241),(1493,17281748995341499459412008397556727816),(1494,100067638190105),(1495,12544240882069076066377),(1496,76472897032374190148567189),(1497,812119194395110487953636663321),(1498,125355600846953),(1499,900812292571865160),(1500,8412616117598292582454),(1501,846777897297813668),(1502,89765988985562362099712008),(1503,136904567070889),(1504,1026943868463816800),(1505,1121496924677243028),(1506,1044962122311000230),(1507,17281748935912820717348933904443293704),(1508,9224389965831967547573),(1509,1035920281392980070),(1510,2064481),(1511,93392766444406249623814152),(1512,19275996696640531701773550594036367368),(1513,7379400237759766667285),(1514,2924841),(1515,1121499673590669445),(1516,963870386419851397),(1517,93090424309049696622772249),(1518,2695449),(1519,1121500773102297238),(1520,1121499673590669476),(1521,9335097462319832473764),(1522,2793753),(1523,136904768413877),(1524,2810165),(1525,14227873876),(1527,215427259092119380839597547540),(1528,1785067471473744751977227037753366),(1529,130869356172006858332340249),(1530,2352977417163207181164394720706580),(1532,76473708675604832972636262),(1533,103366958002694580072947734),(1534,100066832883737),(1536,16980492383),(1537,12214607926),(1538,6715326459403781218327),(1539,93696104703966975753502742),(1540,8560320698775009263749),(1541,103367511405016790554009622),(1542,732891031327367257607480066073),(1543,564564738657337360201624387716),(1544,99437395542479395497361416),(1545,1126024165952250003),(1546,12080390196),(1547,1121498022309273652),(1548,16711590041),(1549,1134986279256465449),(1550,136904768299161),(1551,11437512780696078565407),(1552,122060220833942),(1553,16913268832),(1554,12214837302),(1555,14362320982),(1557,138553498411104),(1558,1044961022799618212),(1560,118211795779732),(1561,136901345157174),(1562,7859209291242790887558),(1563,18777130473263230519975806581998821396),(1564,89464347903039054343880729),(1565,732894658104826098746225115161),(1566,108203214782563847118676038),(1567,344406966016805568126483343147297676009494),(1568,16913268860),(1569,812122821762932697843678519313),(1570,9335169517707732688949),(1572,1013428127752904902),(1573,123709756727494),(1575,9150553435095270719608),(1576,292188911588502819581324345364),(1577,137454054523039),(1578,136904567234744),(1582,137454054465695),(1584,8781695141208258961583),(1585,70125113957525223174865049),(1587,1013428127618302111),(1589,215421516141055859897210675204),(1591,107601666485341776270606372),(1592,105014636109975),(1593,963880278937100359),(1594,107603142224867673034735684),(1595,968391031027835033),(1597,812122821762932697843544236040),(1600,125352446599209),(1601,17282053251296826546201529867038933014),(1602,819742001116930071),(1603,1135011021691650204),(1604,8449437547608159715461),(1606,828762948898250902),(1608,9664077865),(1609,76473708689061747798482965),(1610,1035953266741813348),(1611,8301967182756507279510),(1612,122060220211335),(1613,138548666572824),(1614,103367511432038389325045782),(1615,70126220951326327857029282),(1616,11437373172956055117849),(1618,12080619572),(1619,2039865),(1620,19608222563472465505014597166687494185),(1621,56828716058713851290015781383639285782),(1622,472911230960583537875501711380),(1623,2064505),(1624,1008892084880678937),(1625,9297978755151536250903),(1626,1130533264211607716),(1628,810731502320656405),(1629,9298185943824139460677),(1630,102763306749625409193877529),(1631,136904700600392),(1632,93393799696301145501483044),(1633,846777897163571333),(1634,14315051745353585434628),(1635,12544240880419002884121),(1636,217903139096903152449704083476),(1637,217903139096903152449704067080),(1638,119860593524848),(1639,130307430383781),(1640,1139541013154799773),(1641,1040455223679312073),(1643,16980361406),(1644,14362091606),(1646,7859249834636969386117),(1647,968391031363379333),(1648,564564738657337360201624461447),(1649,846779546430898324),(1650,136904700723272),(1651,93696104730989123407650835),(1652,1117018059497611305),(1653,139102650876063),(1654,16980082797),(1655,887310291930628229),(1656,65968618583418611683686311699910221849),(1657,15906668716),(1658,9150589481488167305336),(1659,19275591001394948599104235046479011860),(1661,846776247694557221),(1663,886400735277397602011667947561),(1664,7674777890300112208007),(1665,118211594543305),(1667,16040902799),(1668,70126110207819738898301060),(1669,16711590057),(1672,968387732626989206),(1673,136899466231862),(1674,824256599485046934),(1675,824256599015211047),(1676,139103120580767),(1677,84628054391824971097907208),(1678,136896714293272),(1681,693273021504043192437245681669),(1684,113944505377854945593819144),(1685,139102650753183),(1686,139102650818719),(1687,93696104897625608222597142),(1688,93698798207825464135139366),(1689,107598678076773038438522948),(1690,1071983720276877513),(1691,812120101089506725772310945817),(1692,108312969494662),(1693,89464347826474012186419205),(1695,732891939054749633958316810245),(1696,8412679160296561352741),(1697,76170185763930494244798588),(1698,84930876002923001273434120),(1699,17281748935912820717339926705188536328),(1703,76170591758968490734878868),(1704,70126110207823587592184006),(1705,1071983720276615337),(1707,2031713),(1708,130869466852459754039721992),(1710,959382182505652371),(1711,2231322579063421455342786161483784),(1713,107900466575597107100811272),(1715,1040453574143418569),(1717,16711606453),(1718,8412674679794329354372),(1720,70428120315311907830931618),(1722,131407076245695),(1723,67103316034419602213765266),(1724,139103657771214),(1727,16980222140),(1728,2941239),(1729,108505446021268330798006310),(1730,1785005566613209172068741805162504),(1731,7895918079571503816727),(1732,15053002578593220976646),(1737,14698602694),(1738,1008926177124515936),(1739,262470492037476332790507159556),(1740,1076486768202145926),(1741,1076488417469587590),(1742,981902380739747991),(1743,1013431975842226336),(1745,11275313192),(1748,131407277514926),(1749,139100838797477),(1750,63778253305456582278062212),(1752,12544321962255732875284),(1753,122060220588179),(1754,68915560935102388437680260),(1755,756671264898752552),(1756,11275083816),(1757,15033761832),(1758,1121526065091354820),(1759,118211795796118),(1760,762606126775057607192803090452),(1761,136904701681848),(1763,1008926177527193756),(1765,7822320299543273734169),(1766,812122821762932697843544301585),(1770,11274756136),(1771,8449437547608159789189),(1772,968391031162069127),(1773,12544240882069075992596),(1774,12544240887016878317588),(1775,107598678099293235598630948),(1777,1117009261793714201),(1779,16711983305),(1780,9187528000683587739782),(1783,9334867750697129189524),(1784,954848886466486293),(1788,9298122900031526633561),(1790,1044962122311262409),(1792,118211795476633),(1794,130856984895678),(1795,8449545644995674964101),(1797,762606126184779812882075762717),(1798,1031441426750709908),(1799,138552693104724),(1800,136902687924377),(1801,16913465464),(1802,19275996696640531701629421660118761508),(1803,139103321841823),(1804,1013431975841890449),(1805,2924853),(1807,118211594543254),(1808,139103120777415),(1812,767558489956258394258014412822),(1813,125732122414916735919751176),(1814,117112082899092),(1815,127008023134415),(1816,103915929854108),(1818,2039913),(1819,8449455565305607004329),(1821,16711999717),(1822,1040457421293019305),(1824,11437508280944943357974),(1826,122060220809351),(1827,999917328669073543),(1828,16711491737),(1829,122060220833927),(1830,574473397570472581674774593668),(1831,15385039469420347015241),(1832,136904567095465),(1834,693273021061321329719944331281),(1835,137454390329550),(1837,93091568025198314727579668),(1839,1022566885453503855081363529753),(1841,84628054252198538839769108),(1843,1139472281932865557),(1845,14027448510),(1847,1013428126947401881),(1848,11363577186163293044765),(1849,9335097462319832539309),(1850,1906761930002459846718472539512863),(1852,20106967047813607907177487843408920596),(1853,1071983720075411495),(1856,93997819650032720083730440),(1860,881448370657337264749968695332),(1861,693273021504043199033845661704),(1865,16979451999),(1866,8486502191235465855176),(1870,1031442526463664276),(1871,139103322169534),(1872,139103322169407),(1874,1062179152141161841785389129750),(1876,93393356740225405496360968),(1877,2109620680803662948188856632287240),(1879,15100870713),(1881,2150190453584401461496005454520324),(1882,999917328065093785),(1884,3991994021096221501340137090413146846458331140),(1885,93091014622876103306788905),(1886,11400542747849010683929),(1888,17613609726801645310645872814238875652),(1889,119988322751631005075972102),(1892,122406174453919455710953476),(1893,12544182333623846993925),(1894,119989023840511190087385094),(1896,991339),(1899,139103321907359),(1904,8560329705973257527431),(1907,89464347826477860678443013),(1916,139103321325596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753180 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85413e824b1775 0x2a4c143839d0896 0xd3c1e887130d3e 0x28620cac9c70f32) (w 0x2a6c002819507e6 0x1fd2161c10d00c6 0x1d8c62843818fba 0x398c4a48723151a)) (q (w 0x15bc2d688ab0ffe 0x6543b68a53138e 0xb0c2d08a9b000a 0x18244b683270322) (w 0x43403181ab1502 0x2a3434181b087e7 0x1ccc3b18ac30712 0x398c3708bef0fea))) (q (q (w 0x2864529809503fe 0x2a6c00281950eda 0xc9c0c882c30b42 0x6ac540860912da) (w 0xfcc30c810d00c6 0x182416184008363 0x6ac54083270322 0x18145fc4401821a)) (q (w 0x1c8c546869f0bea 0x1c3a203ca81138e 0x101c4a48401163a 0x18640d8898d0876) (w 0x286416181ab07e6 0x294c0c88005032a 0xc9c031810d1536 0xae46d58bba8323)))) (q (q (q (w 0x4cc4a483d30576 0x6ac5408ed7131a 0x49c031810d138e 0x181442d8bf88363) (w 0x189c54682bb8bea 0x25243e08a810c72 0x28640a18139131a 0x4344e381270362)) (q (w 0x6c60c8832700c6 0x1c54546885b1525 0x181458889350e02 0x112c10a827d0bea) (w 0x135c30c8b710f56 0x6ac5408ed7131a 0x1e3c03189c71432 0x4344f381b10322))) (q (q (w 0x2a341c686648587 0x229442a8b03037a 0x271c2b785ad1156 0x1dcc4f381b10322) (w 0x18c0d58a810586 0xe3461f43f3821a 0x9c426e4401938e 0x24d41f88a93094e)) (q (w 0x10044c685f50c0a 0x6ac54083f30c32 0x279c36181b10586 0xc9c031810d0ade) (w 0x107c67141b18322 0x197c5f18ab7193e 0x1aa45468a9304a6 0x6c4002869d0d6a))))) (q (q (q (q (w 0x161c193819109a2 0x18c08689c71536 0x43475782fa8323 0x186462841b18322) (w 0x2a343b181ab080e 0x1db41d989490e46 0xbbc55181951432 0x18c4e385a114a6)) (q (w 0x2a6c0d880050322 0x7945494195821a 0x1a7435a86a9151a 0x65455181ab89a2) (w 0x6441d381b1000a 0x43454d858700c6 0x2114219837880c7 0xbfc551832f188a))) (q (q (w 0x2544c6878f11a2 0x2a04757823f1502 0x18c2e185c70b82 0x367a0c8c10d13ce) (w 0x294c22481958c6a 0x6a423341b19502 0x6fc0dd85950a36 0x8f443088051606)) (q (w 0x2cbc219884508c6 0x64420684490a5e 0x2a6c2b78a010ece 0x7ac04a898d1d5e) (w 0x2484196821d12da 0x25242e181b10442 0x18c2e08a810b8e 0x16920c8c10d13ce)))) (q (q (q (w 0x64c1bb41e5869e 0x38540c9c23706e2 0x2a4c138865b0d4a 0x1224378844907e2) (w 0x248419686531622 0x2b423442c38442 0x7542d981d90352 0x9c454981d70c32)) (q (w 0x2b0c55f886304de 0x11d4231885f101a 0x10ec161840304fa 0x79450c876d0286) (w 0x15bc2d086630ec6 0x263475789c71536 0x8744b681eb012a 0x6c41108921065a))) (q (q (w 0x2a042e389490b86 0x4344f380630b82 0xd3c2f640ad8322 0x64c15241d9938e) (w 0x1aac4318851105a 0x11241f88a9304e2 0x26343298aa30912 0x28641108921065a)) (q (w 0x1b245e2419383b2 0x9a41388a930cbe 0x118c42f8ac310c6 0x64c201827d05df) (w 0x2a340ec8a190876 0x24841968191015a 0x26340d881eb0442 0x271c4f38eaf012a)))))) (q (q (q (q (q (w 0x170454085c71292 0x43403185c314a6 0x267410a812c815b 0x287415a8b5305d2) (w 0x2344e386d1050e 0x33bc1628124825b 0x2dca0c8c08d0596 0x17d43d58d9d0732)) (q (w 0x161c330878f0ca6 0x1e3c00387f10322 0x2ca411085a1025a 0x25b42068afd1432) (w 0x1d9c04a898d043a 0x294c05681b11402 0x25242e08a810b86 0x4344e380630b8e))) (q (q (w 0x1fc423281248323 0x1e1c1658123058a 0x1e3c0468191133a 0x16844e3812d0b0e) (w 0x103457e8a191652 0x2544c6821d12da 0x6c41108a010ece 0x2a042e18a53015a)) (q (w 0x18c2e389490b82 0x48c1bf4125821a 0x1b5c25987870cae 0x2864594812d024a) (w 0x28043b3840d15fa 0x2b404685870b42 0x2634110878f14a6 0x6c410e896d012a)))) (q (q (q (w 0x2a042e389490b86 0x49608680630b82 0x34c5518653080d 0x2b40d8812506b6) (w 0x170c4a48a8114a6 0x2a6c03185c70b82 0x82c4924063821a 0x11dc2c640ad840a)) (q (w 0x22d43a08bf081a7 0x24f2086c1390ee6 0x13ea092c5c70b82 0xeac2818b991d92) (w 0x17042e18a48825b 0xa7c33585f08323 0xddc1c18515046e 0x24a40c3858d0c9e))) (q (q (w 0xd04399874110aa 0x1fd444b88b7118a 0x16b472f88251156 0x7663b985c10ade) (w 0x81649580ed12a1 0x27bc16382e51805 0x814172429f884e 0x38aa14fc29f102e)) (q (w 0x7419786b70c9a 0x24fc4a38027004a 0xb41d8813918d6 0x4c497401d86f6) (w 0x9e3668dfd001a 0x1bbc06183cb1239 0x61c104894f00b2 0x3c410580e11252))))) (q (q (q (q (w 0x8261d885c10ade 0x8244a083cb127d 0x2e4c3858d070a82 0x2dc472b88d50ffa) (w 0x186430f885110a6 0x9dc2198825070e 0xdec3c784d1004e 0x9e2e083b10ee6)) (q (w 0x1f043e78a971071 0x209419f84350872 0xb41d885c10ade 0x1f04666420986f6) (w 0x18645b887150597 0x2b9407880e10412 0x74013877b0dba 0xddc1a0874f06a6))) (q (q (w 0xb6417882ed05ea 0x35fc4f782c5058e 0x6dc21385fd1622 0x170414f835b01ba) (w 0x9e38583ca803b 0x2b9407687c112d5 0x114a00ec01d0413 0x262a14fc5c11866)) (q (w 0x76430c862100b6 0x33344e18b2f0866 0x1bc430885fd0762 0x4e410584271622) (w 0x38ec1388a9080b7 0x2cbc03884331b0a 0x4e43e08ccd00b6 0x374078820b01c2)))) (q (q (q (w 0x18442fe85c10762 0x7414f820915ca 0x30642e0845300c6 0x766dc85c108a6) (w 0x16e2138cd11621 0x2c8a00ec01d0815 0x21a20ecc647089e 0xf4c1a7847f1632)) (q (w 0x2dbc1bb4209938e 0x1cac46d8341104e 0x1c2c38a8a22853f 0x191c4288b7111aa) (w 0xd042288433070e 0xddc16282c9165e 0x16c6bf89ef1b2a 0x20f409c84270bfa))) (q (q (w 0x1dcc53b80dd127a 0x16e4d882e5141e 0x16a176c1431145 0xb9450783b11832) (w 0x2a044ed89b100c6 0x1a4202dc453003a 0xbfe32f86c70e2a 0x23f4152835119f5)) (q (w 0xa7c4288619105a 0x29e413886ab0706 0x3654597843305fe 0x4e421385fd0c22) (w 0x3742b7893d107a 0xcbc50783b11362 0x16c6b58c1914fe 0x2a044ed806308a6))))))) (q (q (q (q (q (q (w 0x2f545cc405b803a 0x29fc53b82710b52 0x2c844fb86d3141e 0x30640c8877b15ea) (w 0x16c2e18589024a 0x18c00e8a8113b6 0x16e5e98936803b 0x1bc44278d2f1039)) (q (w 0xa7e23e87a31c9e 0xa9649680ed12a5 0xc9e13886b11905 0x2e4c1e58e930b59) (w 0x1dcc428885311aa 0x10cc629886e867f 0x9c419f838310c6 0x3b409c896512ce))) (q (q (w 0x23621b8c78f0ade 0x34c1e584ef0282 0x395c38585470a82 0x2bcc3c7863916e2) (w 0x9c43b1877b0d3a 0x50c19f886281a7 0xcbc0fd80d310de 0xd9c4a0894704e2)) (q (w 0x1dec34e83711286 0x1dcc304856f15e6 0x10cc13e829e81a7 0x5063c78c531c2e) (w 0x100c0fdc86508c5 0x7cc68d829f0ffa 0xcbc0a0886f0876 0x1c44b286bd12d6)))) (q (q (q (w 0x8142b780ed0272 0x5063b9878f0c12 0x186431c82ed10dd 0x18240a0836709fe) (w 0x216c4a041418ee6 0x16c0a0837106ce 0xb94016881701a6 0x3abc60c8205054a)) (q (w 0x5c2c240d38c12 0x35fc1a885f50ea6 0x39cc38b827d007e 0x197c36382ff0d22) (w 0x3b44a041418f1e 0x50c1938141062a 0x16c1c6886f0876 0x168410282a5102e))) (q (q (w 0x192c2b785870f32 0x30640698de70c12 0x7403180911ad6 0x27ac07c89568123) (w 0x257407c89f081a7 0x27ec07c89668283 0x27e407c896485db 0x9dc1fb8450862b)) (q (w 0x13e44a9433f9c62 0x2c4407c80fb0de2 0xbb425c833f16aa 0xc545908af301a6) (w 0x1e3c30485970282 0x2442e1801d1d5e 0x2ae463a40d380c6 0x10cc13e827b1622))))) (q (q (q (q (w 0x1e3c32d8c531c2e 0x19a438f83ca85db 0x9ec4288ab911aa 0xbb4437843b10c6) (w 0x196c13886a5128e 0x16c49f8af31282 0x30644988205054a 0x3abc0698d6b0c12)) (q (w 0x162c2e185c7003a 0x16e03180910b12 0x18c6f386090281 0x16c04885c3003a) (w 0x306433181da81a7 0x171c2e1805b01a6 0x324c500405b8122 0x24602d801d00c6))) (q (q (w 0x1bba069c6090039 0x16bc13782710c4a 0x2b0c55f88630b5a 0x506201846310be) (w 0x26340f582c30876 0x18e415d41db8362 0x16c54689e7003a 0xa7c4838a928577)) (q (w 0x50c21d83271146 0x3abc2b782bb131a 0x28643c78a8d003a 0x271c04881e50eda) (w 0x168403180d31046 0x16c4f38aa319d2 0x25418481da853f 0x1db4551832f053e)))) (q (q (q (w 0x15bc2d081e51432 0x271c00e8eaf0c96 0x244546876313ce 0x39407b80ed1046) (w 0x18c02d80d312da 0x5d60ba81d483b7 0xd243e785010cd1 0x218c3e6826f0e82)) (q (w 0x217c4308ac31572 0xb0c21d840308c6 0x3abc0f281b11432 0x2a344e38a3d1536) (w 0x33a43258095131a 0x7c455189e7065e 0x170c2c48095131a 0x1d8c00e864b03b6))) (q (q (w 0x3b44118091151a 0x34c4b680e501ee 0x208a069c06300b6 0x7403181d58c12) (w 0x170c22941db80b6 0x16c00e864b012a 0x10020f2c1db02e6 0x271c00e8627024e)) (q (w 0x7942e180d300b6 0x16c00e864b012a 0x64a04ac1db02e6 0x50c32581b10282) (w 0x5d20a0c98d0876 0x327445588671026 0xfc4224417583e2 0xc9c54981750c32)))))) (q (q (q (q (q (w 0x3dc07281f10282 0x1db44b681430876 0x168410486091432 0x3abc03180dd0ade) (w 0x26340ed80d3003a 0x2a8c1978091012a 0xbba072c05b13ce 0x100c13e832d0876)) (q (w 0x7ac11081931242 0x192c10481b11432 0x170c529898d138e 0x76c04a809101ca) (w 0x74757806301ba 0x76069805b13ce 0x18240318cb909f9 0x7472480630b2e))) (q (q (w 0x2504076896680b7 0x74685805a8123 0x25613e851680b7 0x18a069c05b05f5) (w 0x2804069805b1926 0x2bc40ea40e580b6 0x16c00e829900c6 0x34a07bc0e501a6)) (q (w 0x72c4bd41418c12 0x9f41be8175856a 0x5c60b88373083e 0x1a7c6848a9300a6) (w 0x25f454682510496 0x1f1c3c3808d0e46 0x208c55181ab14a6 0x34c07280f70282)))) (q (q (q (w 0x161c2d080050d3a 0x2a6c00e806301ba 0x133a002c05b138e 0x26fc684805302e2) (w 0x25f434e82510496 0x3e4500807d0e46 0x1e1c10e821712da 0x294c04680f70136)) (q (w 0x17042e189491502 0x2a6c4e380050b8e 0x18c06e801d00b6 0x2792002c5870b42) (w 0x29fa00ec6a70d5e 0x2eda02dc9db0d82 0x3332031c6c51b6e 0x1efc002407d8bea))) (q (q (w 0x34c014805a81a7 0x2f2c32f8b831bfa 0x2ed434e8063003a 0x115200ec0050002) (w 0x1ae45a2402991f6 0x167202dc69d136a 0xf3445087ff0e1e 0x3965b18c9480c7)) (q (w 0x15bc1bd80630b21 0x42e28b370eb2 0x23e419440f7800a 0x142e283cd0eb2) (w 0x459b80f71486 0x459b8519000a 0xcec66b40f7800a 0x26c27a82210caa))))) (q (q (q (q (w 0xcc01b87bf1782 0x287415a82e904ce 0xa1c565808d0d3a 0x407b83d701ca) (w 0x1052019c01d000a 0x28dc0a5815508e2 0xf5c02d80330606 0x1a0456584d1003a)) (q (w 0x3dc002800101ca 0x18e409f84088067 0x262c4548a32806f 0x1efc5e087bd006e) (w 0x1a043ac876b0ade 0xed407b8acb01ca 0x171400080331486 0x1acc4c54037800a))) (q (q (w 0x49c0a1853f130e 0xfc4204405b9596 0x225c55f85ad0c32 0x2f0402d87bd0b22) (w 0x290c01b83dd01a6 0x1d643b5856f0066 0x3dc07286810b8a 0xce00e80050002)) (q (w 0xde4e186b31369 0x1400087bf1781 0x16c3de8ef880b7 0x140008a3b01f2) (w 0x5d4159405b8066 0xf7404a82cf0506 0xcc06e803700b6 0x2b2c07280f7011a)))) (q (q (q (w 0x7400280010d3a 0xde1f780048067 0x2e4403e82750749 0x327c2a3821506aa) (w 0x38f46a9828710ee 0x16e4e1878f0cbe 0x18c4a383d718c5 0x93c588859105d6)) (q (w 0x1f459782150e02 0x17143ac856f0dfe 0x29444e1878f06f6 0x74019805b0d5a) (w 0x42d085870d3a 0x3e418e4095800a 0x27fc02d86ad012a 0x161c2d087bd0eee))) (q (q (w 0xa6400280010d3a 0x25601b8033003a 0x2bf44c5844718a5 0x18244b580f9081a) (w 0x1d6432f8877193e 0xcc00e80010d3a 0x27fc4e1878f006e 0x25400287bd142e)) (q (w 0xdbc09c80288137 0x4fc03e40298686 0x321412a898a80fb 0x1bfc014894700fa) (w 0x1a743ac876b0ade 0x1e3c51380370066 0x294404a8a1713fe 0x1ef4000809b0d5a)))))))) (q (q (q (q (q (q (q (w 0x27fc2aa80050b8a 0xa600280370f7a 0x1fa412987a10cfd 0x251c0468a50806f) (w 0x2934046894080fb 0x164c031807d0d4e 0xf4444d803708ee 0x17143ac856f06f6)) (q (w 0xa4019801d0d3a 0xde00280010d5a 0x18e52886a71499 0x107c71b83dd128d) (w 0x11dc50b8c9f1162 0x197c373805b10ee 0x1a743ac85870b42 0xca4019801d0002))) (q (q (w 0x1ef44e183ef0052 0x2fd202dc0050b8a 0x7fc01b8aaf0272 0x2944391894701da) (w 0x1ddc4e1805b0d5a 0xcc01487bd0652 0x17140008759003a 0x2b42000c56f000a)) (q (w 0x2422002c70f0266 0x1d9440d835d048a 0xa65798a62803b 0x1bba019c8f31515) (w 0x297a01bc5af0a6e 0xfa02dc5f50c0a 0x18244af407d861e 0x7204dc601012b)))) (q (q (q (w 0x398c04d401d89f6 0x2de44c040d38002 0x32843e684330c02 0x4e406987f51586) (w 0x34e1d683430002 0x365439882d51afd 0x2cbc30c863f0b5a 0x3702072c98519ae)) (q (w 0x10cc07240f78eca 0x2b0c55f8ca10f9a 0x1dcc3fb87f5164a 0xf92072c3430272) (w 0x1adc52541418d9e 0x30120a5cba914a2 0x150400941558272 0x2d841ae41718a3e))) (q (q (w 0xd0c75d41758556 0x6ae2e5840a8327 0x27920d8c5c9197e 0x72e3e089471c22) (w 0x20b413d8459172d 0x9c41de8847164a 0x183c4b541d58cb6 0x2a2c0ea8ebb081a)) (q (w 0x1dec1a1869d0da6 0x1f041de8d1d1522 0x6ac0d885cd0396 0x1dfa0d8c5c910b2) (w 0x6c40d58ae5182e 0x1c7c70a41ab8b9a 0x196c11f87650182 0x72e08188ac8363))))) (q (q (q (q (w 0x235407b80f505c1 0x213c4288b25105a 0x2b8207ac3ab0686 0x7b400287f7164a) (w 0x1cc41b0400581d6 0x2c9455f85ad15a6 0x7560c187f70fea 0x32841d68ea510a5)) (q (w 0x16ac3e641db8286 0x129c1a183a90286 0x255a0f2c97513aa 0xeac6ea4209881a) (w 0x192c2fc864884ab 0xb2422842678b42 0x1f5c0f24275858a 0x1b4c17c88590286))) (q (q (w 0x300c20289ef1c76 0xe9c1f1860f04ea 0x18843bd877f1642 0x99c0d58d570e7a) (w 0x79620289ee8287 0x7540c187391655 0x25ac733840d03ab 0x7d409986210f82)) (q (w 0x1cf40a18ae5077e 0x50e60a860f0356 0x216434e84a7034d 0xf2c4cc877b1bce) (w 0x10cc336885111aa 0x2dc43858c15165e 0xbe43238d191806 0x17e430582cb12e2)))) (q (q (q (w 0x7d66ab81431b72 0x1ff40c187c11ccd 0x2eb4650813910a6 0x7d47248ae50416) (w 0x2cbc68c84331806 0x17e430582cb0c8e 0x355c0d58143182a 0x1f6c69d80f68287)) (q (w 0x13e421088cf1062 0xd0c3b286a5047e 0xda475d41f584e2 0x622133c34303ea) (w 0x103407582839086 0xad660884e0853f 0x9c40fa87290361 0xe2439f83048363))) (q (q (w 0x1d0c0f742bb97e2 0x1f5c35882bb0c32 0x7be253877304e2 0x43608687430575) (w 0x1fd4219887d11b5 0xb0e09c81871b0a 0x1c2c1c18d810795 0x9c466b8b710866)) (q (w 0x16645e489ee85ab 0x191c2a284ef04ea 0x193c165854f165e 0x236c45b85f90c16) (w 0x266433082d50c32 0x1dfc340837b0f1e 0x16409c81ef10b2 0x50c10582710586)))))) (q (q (q (q (q (w 0x1dec36981ab1aae 0x355c0d581ef10b2 0x2b946dc8bfd0272 0xdec0a18d571832) (w 0x10cc3108e5e8587 0xba64b88b2f0e7a 0xba42fc860b0595 0x216403881870fea)) (q (w 0x36e41db82f915e6 0x82c0d581390586 0x50c6ab8c1915ca 0x342c0a18d571866) (w 0xd720a1c1431aae 0x1c468d41ab9c36 0x17e43058d948587 0x7f60fe8e5485d3))) (q (q (w 0x365a0eac13303a9 0x4320d4c1a9034a 0xfbc540410d8272 0x432177c14305db) (w 0x129c086430384e2 0x131c34d410d84e2 0x18a146c719051a 0x180417740638d5a)) (q (w 0xc16068811c85df 0x346a184c70b1341 0x246a187ce5f0fea 0x3940c1431580de) (w 0x4e41d981ff01d6 0xf2411f829e81cb 0x25c413a429f83fe 0x39243bd81e50dba)))) (q (q (q (w 0xc765978c191642 0x1fd438a8c011cbd 0x4e40f7818714f2 0xa7c4fb82e5141e) (w 0x26c44ed83c900e2 0xc9e0ff85d114ee 0x17440728d0b13ed 0x258c5978433064e)) (q (w 0x283a072c2e90c1e 0x24f419380e50402 0x258c5978433063a 0x2924177860f05d2) (w 0xedc18140e58286 0x2cbc6ca43038ede 0x19b43858280863b 0x2cbc323843316e2))) (q (q (w 0x29e45908a0f05d2 0x183c4b142819c76 0x129c140898510ba 0x2c8471d8a0f14f2) (w 0x7fc21985568503 0x258c59780eb081a 0x1744038860f05d2 0x27dc40c8281127a)) (q (w 0xa0653f89db065e 0x7bc53c82ff05d1 0x283c5fe85d10272 0xa0460c8d6b127a) (w 0x3940a18a4913b6 0xbbc072831905de 0x9540d88a7e81cb 0x30644ed8a0f13ee))))) (q (q (q (q (w 0x8b20f7ce111642 0x27bc116cac30806 0x191c21982750706 0xcbc16a82e9165e) (w 0x183c4b181ff14fe 0xf241bd813904e2 0x1dbc0f7893d13b6 0x39453b8af314f2)) (q (w 0x32b2140c14305de 0x2cbc075840d03fe 0xcbc30782e912c6 0x35ac4fb8a7f047e) (w 0x276c1e48281141e 0x29e43b781ef127a 0xbbc0728a7715e6 0xbbc07282890286))) (q (q (w 0x38d417780e51bce 0x11ca072c60105de 0x1aac52641438a22 0x29620c0c18114a2) (w 0x407281ef97d6 0xbbe31a83f08503 0x298c18cc7bd14c1 0xca60728001064f)) (q (w 0x419dc2ef00b5 0xa04194855101ca 0x17443b9810c86cf 0x10ec0ed809a821b) (w 0x36042f141db8002 0x2dc4219870b1942 0x76c4c0863918a6 0x3940008a5d0f1e)))) (q (q (q (w 0x1fd41848b7083b7 0x1dbc00281ed0c32 0x3b5c4c0809b0266 0x297425381db1416) (w 0x45308a5b0d6a 0x392449c833b01ca 0x24e2002c00101ca 0x39400285d11c92)) (q (w 0x2ec423040058002 0x342c4f941db869e 0x1600080e5000a 0xefc50581db13e5) (w 0x198472489390766 0xd9c00283a70e8a 0x26a42d082810652 0x1600080e5148a))) (q (q (w 0x26020edc6b10219 0x18244af885d041e 0x43449c877f16ba 0x1b0c19482811d5e) (w 0x1e3c4eb832f148a 0x1a04072800114c2 0xad439289a0821b 0x7cc68d81330fea)) (q (w 0x24e44c085d100e2 0x4345058b211dae 0xca41408eaf094e 0x29844eb8a450d86) (w 0x16a086c0e50002 0xca40868a5d05fe 0xa04002800101ca 0x3940008318821b))))))) (q (q (q (q (q (q (w 0x34c075809483db 0x1b5460e89390ba2 0x2efc4f988c91416 0xa0408681ed14c6) (w 0x3940008a45000a 0x25631a8658800b 0x10ec431822d1afd 0x18ac31a898114be)) (q (w 0x257c16a81ff0c72 0x6c45ae86090272 0x3abc3bf8a61065e 0x9c435282810ee6) (w 0x2974072800113ae 0x140f68a630052 0xa600080e514b6 0x2cbc20680eb1959))) (q (q (w 0x26040f9805b0136 0x298411f832f1dae 0x2c846b5893913e6 0xa450581ed14c6) (w 0xa0475789d714b6 0x298a014c0e50002 0x401483191bce 0x298a014c00501ca)) (q (w 0x39400081ed0512 0x3a2002c029000a 0x1f0c435405b80ca 0x34e08981ca8137) (w 0x124404686d709e9 0x3a636b8b6881cb 0x39e2086c00d08e5 0x3ae20d8c3c701d6)))) (q (q (q (w 0x115a0e5c4a7135e 0x126433e41ed8662 0x1e3c133420f84ba 0x2afc5a481ca8503) (w 0xad631885b68397 0x2a7a17fc3c90209 0x1fe2184ca970f72 0x1af423e89bb0e86)) (q (w 0x1f0454b4319847e 0xcc608d8c888653 0x2c446bf8673199d 0xcee5f382b917c2) (w 0xd9e768877f1535 0x151c009800d10f1 0xe543e88a050c0a 0x18c46d98b7119ae))) (q (q (w 0x16da184ca150612 0xc2453d43698af6 0xc2653683670652 0x1642194cd290ef1) (w 0x9ac760436796d6 0xdbe35b866e84d7 0x395a1b8c7bd14e1 0x1452b43799c76)) (q (w 0x27cc00089f486fb 0xe6625b85b686ff 0x34ca1e3c68d0cc1 0x330407b43cd88fa) (w 0xe66317839887af 0x10fc6d986ed08e5 0x18bc2af84b70732 0xfce3178d9e87e3))))) (q (q (q (q (w 0x1006537800114bd 0x10162db874d0d35 0x101e29e80130999 0x39e2205c62f1c31) (w 0x1c0b444118bba 0x17bc30183fc882b 0x10e63a885b68843 0x113e23884730b6d)) (q (w 0x224420686090031 0x2b32229c8ad0f72 0x1f445ac86310d1e 0x3a2439a8387024e) (w 0x1ad423e8903109e 0x8fc1af88471196 0x224475087650686 0x180444744558f72))) (q (q (w 0x1dec36e845308aa 0x22fc44387b91122 0x13441d383db07c6 0x282a229c889115a) (w 0x298222aca0d0002 0x116653284578f72 0x2fea230c7c114b1 0x1fd45928abf15c2)) (q (w 0x17440758e630fee 0x1cfc0de4465877e 0x8d434b44678632 0x144fa44698462) (w 0x11fe3dc89ca88eb 0x20a44e58b250501 0x1b4c4448b970f72 0x9c4355832f0ef6)))) (q (q (q (w 0x23b445f88c11386 0xf841ed88870616 0x5411a83a707c6 0xa063bf80110016) (w 0x1b1c229861b1361 0xa0444689b90ef6 0x443bf83e111da 0x16f2185c0150016)) (q (w 0x19140a98b711b36 0x114413b44538ef6 0xa0416982cd08a6 0x1a04008877f07b6) (w 0x2e6c4e542818616 0x144e542818502 0xa044d68b9b0617 0x2dc2140c92b138e))) (q (q (w 0x6b414044538c62 0x103407c829c835b 0x16f2140c9bd133e 0x18c46bc44b38c82) (w 0x135e0738ecc8973 0x1dc413c84ab0d15 0x13e629e84cc89bb 0x13ee11a822f1859)) (q (w 0x265a233c0f308cd 0x37407982051bde 0x8160b9822f0466 0xd0c42081cd108d) (w 0xb342198276839b 0x13f65f4894e859b 0x3082233c5db08cd 0x114c4e544ff8c62)))))) (q (q (q (q (q (w 0x1dec3668d9b0f72 0x1406008861b1362 0x17d438a86050a21 0x11fc11882350d36) (w 0x8d630d89b10a02 0x8d44d687b90615 0xc2e11e8eb2846b 0x186c4d8860108fd)) (q (w 0xb1c304842a8a03 0x11fc30d89b105a6 0xb1e23f82c713de 0x9cc3fb8b250501) (w 0x7fc61b818904da 0x1dfc1d382351182 0x176c4768767040a 0x1b544438071065e))) (q (q (w 0x223428089a90ef6 0x2c23f82c71bce 0x8160d680150022 0x26c4102860912a1) (w 0x11fa102c47f0c36 0xa0630d89b10c12 0x49c3a08633044d 0x19741c1838512e6)) (q (w 0x118c42f8ac31692 0x47c0ff83770806 0x9c419782810032 0x22fc4438771059a) (w 0x1a741028d6b07be 0x26a400088b30ef6 0x11fc3bf83a70a02 0x6b40b982351182)))) (q (q (q (w 0x440058233002a 0x6630d89b1045e 0x4400c87bd164d 0x1442008c00b002a) (w 0x2d1a00cc5ff0be6 0x1ee4448411f82a6 0x89e1658d94840b 0x11cc119c4710569)) (q (w 0x141c28582270022 0x3b0a113c0110a1e 0xd1c1a2832300ba 0x8fc07b8b97054e) (w 0xa060388e8a846b 0x812163c3431c51 0x142c1138a6f000a 0x816008850f0a0e))) (q (q (w 0x1102166c6d30391 0x2f940de42d3877a 0xc8e2e1856f121e 0x1352140c3c30501) (w 0x39121a2c637042e 0x18a4722447f8c5e 0x14060028e1289ab 0x167a281c6770391)) (q (w 0x3e45a645118226 0x145e5818b251ce2 0x1466666800d0409 0x147e2b18321002e) (w 0x171c2b784fd1575 0x171c07981d489fb 0x17c3b781ca83ab 0x2ef4155406780ce))))) (q (q (q (q (w 0x9c432d8e148397 0x14fe33a859e8a6f 0x97a2aac271180d 0x281212fce0d0922) (w 0x129c15d45578c7a 0x61a15dc77304e2 0x17e02f82790702 0x19642f985ff080d)) (q (w 0x151c2a485bc84f3 0x18342fd800c8b13 0x16562618c488b17 0xca603885e10651) (w 0xd722cbc65b1375 0x35722d2c0eb082e 0x145424545ab8afe 0x145611f85968917))) (q (q (w 0x14422cbc6291409 0x146c2f845118926 0x163c066805d00e2 0x60c02d8189037e) (w 0x3b43fe8809167a 0x10ec1d48ad480b7 0xe5434787d0819b 0x16b631887ab0f4e)) (q (w 0xad46cd83950f59 0x16b43a4829316b2 0x16b63bf863115e6 0x1c720cbc78f032d) (w 0x16ce22583950b12 0x16b40cb87ab0f4e 0x65e3bd86310efe 0x1706282850d0c29)))) (q (q (q (w 0xb9e17384b70019 0x17161d38e511d5d 0xdfa2e4c6d51839 0x172e6528a030c02) (w 0x114a2f1c3131405 0x1bc74045e78b12 0x102c21d89130706 0x49c0a9818f12ee)) (q (w 0x1dfc2e585e30bce 0x27c46528a03065e 0x171434e86d313fe 0x27ac2e489cd04e2) (w 0x1dec71d89fb1642 0x172e08581988b8b 0x178e1f9818f15b9 0x128426182bf13f5))) (q (q (w 0x244c2de832d00de 0x18bc1d38221031e 0x19642a084528bcf 0x18bc2f189f10bce) (w 0x2c3c300831306fe 0x280c590877f13d6 0x32942e289f90eea 0xe001869a8627)) (q (w 0x65c2e2c7c113ed 0xc4c2e245e787ca 0x1dec36a89ff0bce 0x9d40f245c58efe) (w 0x1dfc1ed8e010c1e 0xd622f3c5c51406 0xfec13a8e1f02ba 0x17e43a981e5019e))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c330860f0c16 0x1dfc3bd878f07ca 0x179c2e2857b1406 0x1d4c1e385ba86b3) (w 0x1e3c1ac838f072a 0x15ec501877f0ef6 0x182c06743598b8a 0xd6466b8b2f0c76)) (q (w 0x33e50184751406 0x280c06785c506fd 0xe3e0ee865886b3 0x7942a0858904ea) (w 0xf9436786091af2 0x1dfc229877b032e 0x33c1bf83130c62 0x27da0cbc3591406))) (q (q (w 0x65e0cb81e5982a 0xdfc0cb8e9f03c9 0x113a067ca03019e 0x58e485816302ba) (w 0x196208ec0070239 0x18bc23f85b709f2 0x27fc3dc80ce832f 0xa4c6cd82b483cb)) (q (w 0xd6631883138e92 0xdfe120895b1a7d 0xf1e3bd8da90b6d 0xe021fdc7ab0e92) (w 0x1d0c494813504de 0x1d243d543818e6e 0x364c41f84cc889f 0x12ac2528ab488eb)))) (q (q (q (w 0x13e65668abc88ff 0x28122e2c5410a7a 0x1d3416645e782a6 0x2d9a166ce0d0922) (w 0x2146d645ed8ace 0x3c4235858c8be3 0x186e26485ba8b1b 0x187e1ab815f0741)) (q (w 0x392c61080d108e1 0x3c08e462186d2 0x18963ca8e56823b 0x11f43798b8b0379) (w 0x252a313cab91606 0x1f2314c9e907c6 0x5a203ec3f705d6 0x18c42db87d10b06))) (q (q (w 0x24ec075896085d7 0x4a409787c88c6f 0x10f421b87ea8253 0x22440d187d2886f) (w 0x5b405380b103a6 0x128466e83690a9a 0x20441e586890e16 0x4c4428885311aa)) (q (w 0x8644c7843b0cba 0xebc32b865303d6 0x9c432d85ff0be6 0x1a946b58a1b0ee2) (w 0x252c5798a9513d2 0x1eb2053cb171832 0xf2c385854d03be 0xafc41384a11692))))) (q (q (q (q (w 0x9c419682230552 0x252c491806b0d4a 0x27a47578c19014e 0x180c6b58b171436) (w 0x17cc1d786570ca6 0x29e5798a950bfe 0x3ac0358ea90881 0x29d20d1c32d047e)) (q (w 0x263c2f181d390ba 0x2c8409f877f1436 0x1a9419681a31296 0x4fe5798a9511d2) (w 0x6a20d1c28913d1 0x6fc0dd80230a36 0x232c40485790b52 0x11044238849105a))) (q (q (w 0x8644a5898f01d6 0x8fc09f89230442 0x10340d188e90d4a 0x2bcc0538a951406) (w 0x25bc0f58a41153e 0x17cc1d7852f0c06 0x130477040a78bfe 0x68e10a846c827f)) (q (w 0xa2c630831b0749 0xe941fb81a28353 0xb2400a834f0cbe 0x35c2c1857f0e92) (w 0xfdc1c983728347 0x149c38441df869e 0x107c1b6867b0cf2 0xb2432f846d1566)))) (q (q (q (w 0x35c2c1857f0e92 0x35c0ef81a281af 0x2e8c3a940d781aa 0x5432f834f01ae) (w 0x5a06bc2c9059e 0x2adc3a98dfd0f2a 0xbcc1bb810901aa 0x96433d86790a4e)) (q (w 0xd3c32f828b007e 0x1d4a0d1c0d7002a 0x34406a83a50f4a 0x197c0d18695069e) (w 0x19e417983768347 0x38c01f41df84b2 0x5406b81a303be 0x270a00ac34f0cbe))) (q (q (w 0x107c01f40118022 0x125c0ef83770e12 0x2e9c33d8679156e 0x8c4147847104ba) (w 0x197c34a869318c2 0x107206bc015069e 0x1c5c10a80d904fa 0x197c7398b730f1e)) (q (w 0x126a06cc0d7069e 0x19e412e8d39027e 0x161428487090392 0xd3c32f8ba30ea6) (w 0x11ba06cc0d9002a 0x19ec01a8ab7027e 0xd3c32f825903be 0x36606c80e3802a)))))) (q (q (q (q (q (w 0x14c2388ba70995 0xa2c38c81a90d2e 0x541a7865f01b2 0x11ba06bc01101ae) (w 0x97406cc67b1812 0x1a54349828f08e2 0x35c00880150cbe 0x68e10288ac827f)) (q (w 0x19ea06cc0d904ba 0x1d4c12c81df0b36 0x14c1d287a5042a 0x197c06c828f0d2e) (w 0x35c0088015069e 0x5406c4053827e 0x3b8206bc0110cbe 0x107c384413f8992))) (q (q (w 0x34e424b83770cf2 0xd632f846f006a 0x19ec12e82271159 0xa2c071803f006a) (w 0x541a7869708d2 0x197c029813f01ae 0x1d4c3cf8708806b 0x125c1bb800d0b02)) (q (w 0x97433d8679156e 0x541a780e308e2 0x12f432f813f01ae 0x5602980350986) (w 0x2c11784fb1c99 0x35c01a84bd002a 0x2e32f8053027e 0x29ca00ac7bd06c9)))) (q (q (q (w 0x2e9453840358a02 0x7cc4a6405393b2 0x38e1b88a7281af 0xfbc17786310811) (w 0x112209fc6810f7a 0x1f0454081a985de 0xa4071813f1546 0xa600586cb0d8e)) (q (w 0xa409fccaf1c25 0xaf2005c00b0d8e 0x24ea014c34f1632 0x27620efc9390002) (w 0xaa2102c9d70002 0x30a10cc9191922 0x173a059c0b30ac2 0x29844b58a710ade))) (q (q (w 0x298c0008a72845f 0x40c089850a8463 0x44e2d6877a8207 0x163a12cc4cd0b75) (w 0x1804174428b8b1a 0xba631e85e6851f 0x76a0fac3ab03e9 0x160426a41db876e)) (q (w 0xd9632085c485e7 0x119a1b6c7630799 0x1d8c74443938786 0xa062ed8280879b) (w 0x13e21c0c3b70701 0xd0c170441d8c82 0x10f63b186ba85c3 0x1452220c3ab1d55))))) (q (q (q (q (w 0xedc19144498d4a 0xa62d380288647 0x32a2123c32d048d 0x1d6c0d844678ee2) (w 0x11a62e88b3a8363 0xaea236c6a50a6d 0xeac13342bb8d62 0x17e09a805e84cf)) (q (w 0x10b2033c07100cd 0x3cc501433f867e 0x409f446f9296 0x852265c7750993) (w 0xb1464344d58022 0x29a40008a5a89f3 0x5340ab88e289f7 0x197c3648b088a13))) (q (q (w 0x1d642ec87788a2b 0x149e60c89f08a37 0x1d1229bc6311c89 0x15d4445458587be) (w 0x15d63fe8b9319e2 0x245a2c6c52118cd 0x122c26f459b8526 0x155450d448b89c2)) (q (w 0x39c20a8c12702a2 0x14841d745a7874e 0x325c5a78c530f2a 0x2a522e2c2170866) (w 0x150429e866d0d36 0x1e543bf83af0c52 0x16422f1c1730e8e 0x21242b38b3d1bf2)))) (q (q (q (w 0x48c1b0856f016e 0x2414532876301ba 0x17cc547804703c6 0xebc1bc85ef0bee) (w 0x14842f187a70a82 0xd6c31c8b4f0bca 0x168410b83a90686 0x1dcc2e28b8904d2)) (q (w 0x2de60c80ce808f 0xee42b385ef0c59 0x299456b8a548b8b 0x171409188cc8bc7) (w 0x39c44248b3d0bc6 0x85c53280f90ece 0x25bc1d4834306b6 0x1084004808e8247))) (q (q (w 0xd1408181e30332 0xebc2a18561192e 0x17cc1dc86510a42 0x1dfc1f189cb042e) (w 0x306c1b481d2811f 0xebc4b785610a7a 0x194429085f30c06 0x18a45908a1b131e)) (q (w 0x1dfc1f08a0302e6 0x1dfc36c83e48333 0xd6c0b9837b0ef6 0x12746188a6483a7) (w 0x213c00480d10dd2 0x10cc0ee838702d2 0x37a43d68505032e 0x16dc72281271b36))))))) (q (q (q (q (q (q (w 0x18c41a1837b16b2 0x1dc436a8a8f02e6 0x29543bd86cf152a 0x1fdc0f58182832f) (w 0x1ba42ed8659024e 0x29942a0858901e6 0x1d242bd8acd1cae 0x1b3c36a8a8f032e)) (q (w 0xdec3bd877f07ca 0x5cc318835b14aa 0x49c0f58ac68307 0x15042c487710cb2) (w 0x176c367871d152a 0x2994219831b07ca 0x2b343d5877b0efe 0xd6c1bd87490af6))) (q (q (w 0x2b1a0cbc1730c62 0x1eb40f587710866 0x130c2a38659152a 0xeba1a2c6310a7a) (w 0x176c1a285f70c0e 0x49c1d48183120a 0x29540cb85b716b2 0x180c53241978c62)) (q (w 0xea40c18905032e 0x63c0cc86588307 0x18c46108e010efe 0x69416f826a832f) (w 0x6ec57688450706 0x7c41f58ac31012 0x11444208849120a 0xe9c31485a7047e)))) (q (q (q (w 0xd0c1bd8a41153e 0x25bc07c898f0ece 0x139c6cd41a58866 0x2a3c00d81a50f06) (w 0x1eac1bc850f0636 0x1e54093814d0f4e 0x17dc5028c4b107e 0x14841b283af05d2)) (q (w 0x299431889cb0cb2 0x2a920d2c94b032e 0x2c9443084630666 0xea4482843b1ce2) (w 0x8844b7898f1246 0x6940f5821d042e 0xd0c4a5819714ca 0x60e0e98182832f))) (q (q (w 0x10ba0d2c3650cb1 0x19641bb81dd04ea 0x14fc1b2874b0f2e 0x30d41d787a70f5a) (w 0x180c2ff85f31b36 0xda46108e4b1ae2 0x33c31889cb0af6 0x1d242cd41bb8ef6)) (q (w 0x332c65d8e3b06f2 0x18c452a85db00e2 0x19745b3898e85bf 0x236403588551246) (w 0x16dc2508689057e 0x1dc41388749065e 0x2a5472b8aa50cb6 0xb7c6f38af3151e))))) (q (q (q (q (w 0xe9c3bd869d0c62 0x33c3bf83df13d2 0xb7e1bd81bb14ca 0xb7c282850d0c2d) (w 0x25bc07681eb0cae 0xb7e1bd81bb14ca 0xba672b868f0ef5 0xf7c13184b106ed)) (q (w 0x60c00383f7019e 0x286c0b4827508a2 0x252c18d81dd072a 0x2b340c787ab06f2) (w 0x10e43bf87490b06 0x18c41b485bd056a 0x1e9c28282e884c7 0xba628282630c62))) (q (q (w 0x2dc0cb8b211435 0x60c16f41979296 0xb141304345832e 0x22443d683fb0072) (w 0x35ac6d983950242 0x286c0e982de84c3 0x13a4303852b04c2 0x5cc6f385ff09ca)) (q (w 0x1d245ac877f032e 0xba4149877b1bd2 0x74e28282630c62 0x7740b48ae30689) (w 0x366c2d687ad1436 0x1dec5ac81d3099a 0x98c17487490526 0x65c0b986310a0a)))) (q (q (q (w 0x2a543a8859482d3 0x361411b827106ee 0x1c60741d38396 0xb9c56e82eb0092) (w 0x74c2ed8a551bce 0xf7c4f4806b065a 0x33c3bd877f0d3a 0xecc09881830876)) (q (w 0x65c0b989cb1436 0xd9432c81eb14ca 0x74e4c78631075e 0x2b741cc8395089d) (w 0x9cc23542618c62 0x2c0c41685910552 0x1fdc3fd823d08f2 0x176c03682471996))) (q (q (w 0x16b454a826114aa 0x14bc54f869d0efe 0x18c41b2865903d6 0x1ac0b9846f1d5e) (w 0x8044f4832d032e 0x1dec6b58a030ece 0x7040e1892303a6 0xd9432c821f0426)) (q (w 0x180c2fb8a65075e 0x165c30b41c38c62 0xb9c2db41d39842 0x1eb43a4879506b2) (w 0x1dec3bf83950f56 0x60c0dd42618c62 0x98450d81970c2e 0x272c31881c303a6)))))) (q (q (q (q (q (w 0x1eac18d83c68307 0x60c2c087950f4e 0x148432c41838c62 0x18c40c18169032f) (w 0x15bc2e181bc82d3 0x2a7c2e3829a8307 0x1dfc0b48a750c52 0x180c4b741bb93d2)) (q (w 0x1b3c54a8465037b 0x2994144877b14aa 0x4e41ef8a030376 0x286c0b48a750c52) (w 0x6ee4f4877f07b2 0x10ec03885d1061d 0x88460d885c8387 0x17fc53241d392de))) (q (q (w 0x70c4a580b71cea 0x18ac4c783af0876 0x6ec47486390c6a 0xc8c54741c38c32) (w 0x29944b78dbd01da 0x17fc30385250a52 0x252c0dd81db152a 0x1c3e542619832)) (q (w 0x72423b849b08d2 0x98e71d8a948393 0x8ec4148ab90799 0x1d041a4826b14fa) (w 0xa2635e83870706 0x170c2b78e4f109d 0xb7e2198e6a8537 0x17dc3038387075e)))) (q (q (q (w 0x2d3c023896f024e 0x33459f898f01f2 0x23a405b8343047e 0x170c2b787730376) (w 0x2e8a174c29b08fa 0x1eac3d682d90e2e 0x12a43e78433027a 0x3c40708a950512)) (q (w 0x76c038832308d2 0xa6c174894b0272 0x290454f86bd08fa 0x1dcc0dd88e91396) (w 0x722070c56f0386 0xf9455282610d86 0x2a5432f86c71b86 0xa640b981db00e2))) (q (q (w 0x161c268837b0376 0x3c60708a8f0ade 0x3344c78151008d 0x2dc3b981bb11d2) (w 0x1645898590808f 0x85c581882d0552 0x32cc197884f10a2 0xaec5528047024e)) (q (w 0x1d9c54a869d04e2 0x2dc71d877b0686 0x38454780f11296 0x6ec474856f0b86) (w 0x180c04740e186f6 0xee452a408f969e 0x299409180e10bee 0x3c65a780b7011e))))) (q (q (q (q (w 0x12642cf870b1599 0x3842538a650d16 0x1dec52a818d0d3a 0xb845478de70efe) (w 0x53c0a488910036 0x2dc3b9863901e2 0x235441681bb04e2 0xeba00dc04710a2)) (q (w 0x196431a862b0bfe 0x1dfc0cc818f008f 0x39c4303896e8247 0xd0c066884f164a) (w 0x6ec47483db1436 0xebc0b48a75016e 0x29943bf86350c56 0x3e4101884482a3))) (q (q (w 0x1eac4b789050866 0x17dc4918c1b047e 0xee42b38a8f0f2a 0x19640708a551bce) (w 0x1dfc1ed818f1436 0x29d405b81bb11d2 0x5444c7418d82d2 0x5462c3818d0c72)) (q (w 0xcb40378441151d 0x295454a89231c76 0xee4482801b064a 0x5242f986031122) (w 0x286c34e8b4f029e 0x2994590877b0246 0x29d405b81bb02a2 0x664023401b82d2)))) (q (q (q (w 0x74a023c01b011e 0x286c4c78047043a 0x2dc0dd8b21011e 0x11e00d816914ea) (w 0x39c07d812d1549 0x379c54780f71d76 0x214452a8b25105a 0xd0c06680e1109e)) (q (w 0x1dfc1ed8a1b0ee6 0x6ec4748a41153e 0x29940b48a75016e 0x3c450d4047808e) (w 0x11c4c7877f07b6 0x6e0b48a750036 0x9aa023c0850b95 0xcbc35b8d3f14fa))) (q (q (w 0x36143a38e7a811f 0x15040ff84330f4e 0xebc4b78e6b0a7a 0x196454a85f30c06) (w 0x1c42e881db04c2 0xdec1f288e90386 0x29d409c81bb0532 0x33600d894b02d2)) (q (w 0x17fc1dc8095075d 0x1dfc0668a550be6 0xe1c1a4808e819b 0x1c541d7408f99ce) (w 0x10cc3d587ad0f2a 0x20b45478c3b011e 0x1fd43fd8e3b1586 0x2a940c38a95065e)))))))) (q (q (q (q (q (w 0x70c2e881db04c2 0x29d41f287730272 0x2a7c03881690efe 0x6ec47482991482) (w 0x7ac1bd801b1296 0x29c547408f819a 0x23c52a80cd1bce 0x29e0b48a74811f)) (q (w 0x213c429843d0ae9 0x15bc0f9843b0c46 0x3362e38303095a 0x39e0358207178d) (w 0x3344c785ed1246 0x2a3c09c85c704e2 0x29d434e8a951366 0x5a43bd8af31bce))) (q (q (w 0x252c4748a41153e 0x23c532837b0036 0x33655281bb065e 0x3c661d884d0705) (w 0x33452a80e1014d 0xa02047c08f14ca 0x3362b78bfb159e 0x38662e874b1601)) (q (w 0x13e62e874b009d 0xc64450874117e5 0x176c079823f0726 0x33e6b580ce8247) (w 0x23c50d88e90246 0x6c4a581bb14aa 0x35ac50d412d951e 0xa7c0de4149811e)))) (q (q (q (w 0x252c0388d6b1406 0x29540dd8a8f0036 0x23c50d812d14ca 0x4b42e880a6825b) (w 0x4b600d894b14aa 0x3ac0ff8269186d 0x3174226896f05a2 0xcbc474830d0c06)) (q (w 0x280c0dd808f1436 0x252c52a85d10292 0x341c0f4414f8036 0x1eb454a8465036a) (w 0x38ec4b787950f2e 0x180c62e8639089a 0x4b452a801b1296 0x53c004808f1436))) (q (q (w 0x122a0a7c1491406 0x129c4d782730136 0x220461c8e3b152a 0x1fec11e8abf105a) (w 0x7cc68d81cb0fea 0x17440a7898f0266 0x252c03888e91482 0x295436186630036)) (q (w 0x161c0dd812d065e 0x26e05381491406 0x37423783d50051 0xa6471d804e814f) (w 0x23c50d812d0376 0x39c411c830a809f 0x1fdc5018a95164a 0x30dc0c48d6b1c76))))) (q (q (w 0x2a7c4b781ff1a8e 0xcbc36180711482 0x2fec54a41498bb6 0x346c3fa8abf1c76) (w 0x524027898f0266 0x6ec03888e9014e 0x176c0478a1b025a 0x15bc00d894b14aa)) (q (w 0x26c532816914ea 0x280c0668262809f 0x29d402781271ad6 0x26c53285db02d2) (w 0x295400d894b0376 0x2a940478a1b025a 0x9f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1071983719806976166),(2,2072663),(5,127008962437301),(6,119860593524869),(8,163),(9,119860593524871),(10,16644833393),(11,119860593524883),(12,123709354000547),(13,1135044010395771004),(14,67132261031769992436801168411768029190),(19,13208945173718607781929),(20,828762948898046100),(22,1491011),(25,59156893359121192880757729979156209684),(26,16644751480),(27,3813588059175507233231130902045238543733800964),(29,9335092954871377789040),(30,31133566493744192247373846),(31,102266259734690),(32,4422080338314117699579800034803847),(35,7416311779893550694533),(39,1135044010396156028),(41,732925186986868935811542597640),(42,8191322753158112985223),(43,4665444488107986224187216522969223),(45,583943817470728148087276729202232067858457),(47,19608202243916197124102777795615334407),(48,812120101089538250969568321543),(49,126457259958377),(51,68623504908040331697814292930874253321),(54,84628054328774575912026129),(57,6789226077373397647508),(58,828749752879423623),(62,105016045478050),(63,7674552683927042113669),(67,881448370989392170525762658372),(71,1135044010395533367),(72,8486204919017993052181),(73,8376927355219875934825392908984358),(74,123709018464416),(80,56825896815999337094086789),(82,1067447680156934276),(84,6235476935654840655957),(85,11363649243757330972717),(86,85772108308513),(87,9961593105315117785094),(89,68009715098090362155139208),(91,136899466330164),(92,1022575346901097381969671741463),(95,1040455223410860239),(96,2393596711173106243296563449634854),(99,128452537793670347789828144),(100,1139514621251829917),(101,851279847053607069),(102,2089306092920309132497576909807638),(103,136901479596084),(105,959350843269759088),(107,711654505246326809),(108,574473397570477072627467960454),(109,968373436358566035),(112,1013411083510341782),(113,16644751446),(114,8449568166842304110745),(115,2109588493153420497723258063470609),(116,8449626716386238996644),(120,18776826209884495138927025204444209174),(122,93997782959210404992327709),(123,93091014604860055328464916),(126,11363577186163427287069),(129,7859245309593845407878),(130,68915449876284992429301785),(134,65894242622850079749456006),(137,1121523315909517495),(142,810733705035423879),(143,1013428126947205273),(144,954862087519273109),(145,30528513220555479965835289),(146,1008889885388103765),(148,14647012049144898576388),(158,1819512527802261548),(159,2064632),(160,75264229494182245739954328),(161,65894242622850078675615876),(163,1013429776953188485),(165,125357748199465),(170,819741999438700567),(177,8523395679379462021252),(178,7932955736241568268447),(180,1135044010396278908),(181,963857191877664901),(182,963870386419859607),(183,954848893111279751),(184,1076480171736342663),(186,2109519168511405015395448205246472),(192,126457259827241),(193,12544240881519320178708),(197,9224421497627167219846),(200,1008916273667170389),(201,93091014622876103441031209),(202,123708951306400),(203,123709957972128),(209,9798992004),(210,1013431976379146400),(211,108202919607636518030991401),(212,1139547060670570616),(213,13171245515396144726036),(214,1335320),(215,8191196629828961018006),(216,2454463747326441646688199405412374),(220,138553498501241),(221,1135044010395533352),(222,1135030815450693660),(226,41376765126254865524090760492090728468),(230,93393320049403090404974596),(231,139104865198200),(232,1139534415414280304),(234,1906761930001980204349307515822105),(235,139103724880047),(236,137452846440607),(237,3800421132487614603289),(239,1139528367697231896),(242,16711581748),(243,8486502177488013353110),(246,732894659248524227467590967313),(247,15034122324),(250,3984960646211910934569),(251,70126184003803232857030790),(253,15790692183261380476960),(254,693273021061321328070676889617),(256,16711606441),(258,1139528367697362984),(260,819740898182479925),(263,8707894651364685815941),(266,105015642783906),(268,732920955156384628131424968742),(269,492749102924242514252317917318),(274,1040449724912705683),(275,968354193227153521),(276,93393873249063318258499606),(277,548888),(278,11474726028265533079584),(279,529902415638470935541000347698),(280,1139547059529613432),(281,68010010399119578173063300),(282,28137207182734507936474898553905766685590931316756),(291,257518126605610622653940531217),(292,10773348927599370608644),(298,92362802389045),(300,69521167673662057521266822),(303,574473397090807682966138028164),(306,1026919682362613892),(307,762647537981720837778584281129),(309,2150098843603716459575852614696964),(314,105015575683230),(315,139103657509038),(316,69521536662590575531843744),(317,69121965406459675224003245069211983910),(318,1139514621721690274),(321,1785000614852978234564148115701768),(325,56494542842842836025010933151085830150),(326,1040455772629491847),(327,139102516789344),(328,819750800968704134),(329,138003609215111),(330,1035923583082487942),(331,1035927981732978822),(334,3434472669205577010997255577311417814017540102),(335,30528623810939681727782920),(337,999894786331918495),(338,6198808653876867432469),(346,123709488251078),(348,9334903782793958301858),(349,2089306092919866334079714331009046),(350,6789226075725002719382),(351,255046176052530008154142220296),(352,123710025072775),(353,693273021577906738172690423833),(355,93696104730988573517619222),(357,119860593524833),(358,76171514145711771711250580),(361,11363649242107258052628),(362,626464759061875204554702004246),(363,8412697195593711812805),(365,64382089111547529435299997),(367,14027448383),(370,76473745596095335159365794),(371,8043748802220925706402),(373,68010010345087378566348934),(374,16644833376),(375,139103724904655),(377,123709756727431),(380,15435874401),(381,16644833400),(382,119687751809980541771923502),(383,8412530502476195242009),(384,108203214755541699262930991),(385,257522661258232982507327135769),(386,6641530511650326749316),(387,8449622213886123122823),(388,7181353014),(390,9297983259302731743356),(393,75868913773947637013864648),(394,8264789916149677891593),(396,2048766032816022954160487756275732),(398,9335061427474023301216),(399,1139541559890772130),(400,1013429776953188487),(401,250090185208498719256916205588),(403,16644735060),(404,20106967047813607353775170580394483732),(408,8449568153646822473861),(410,837766848812695697),(412,97318457409577),(413,9335173998771600531618),(414,11879645328),(415,8486353554303605784732),(421,11437373169657520111635),(422,9224444015624163000482),(430,11363464596172608667668),(434,14430118095),(435,6896781871367863517011579679186964),(436,122060220833990),(438,107598382910852910686052425),(439,881448370989410184922258546724),(440,14362288214),(444,1126036811410030798),(446,139102583947348),(447,19275996696640531701629421660118654981),(448,26599430438758599270539271),(449,11437260579666835849238),(453,15033876534),(454,9335083949318907117727),(455,8302034746648602861719),(459,75264413961639477590433975),(460,1013428127752904905),(482,981897982156013608),(485,13208364209366676987945),(486,107598235323386772274618404),(491,157908964938879235699748244762639034777620),(500,127008694231247),(502,886396201694690895436865437737),(503,1835129),(504,70125999540869394259697826),(505,1013428127551529120),(506,1035947774888738918),(508,1135045107491635356),(510,981889732597473426),(512,9335034403677772824780),(514,8781690632659889864870),(515,8486484173537817460935),(516,9335065933272807506022),(517,1013428127551193233),(520,20106967047813607796497023401151610900),(522,6715326495144419672197),(524,309521885896220999687650746397),(525,93996048654502607250948104),(526,130856313807046),(534,138551150149788),(536,15033409632),(539,1751958533391613983),(543,999917328266616967),(544,257522055762161382530610438152),(545,860288145685758111),(548,255046175978743030759926603796),(551,14899896510),(553,139104194666711),(554,1139528367697477686),(555,14228103252),(556,16913170516),(558,105014904504479),(560,123159530315860),(562,31133049917337438513209366),(563,2109625644956379683443027552411689),(565,32039670540121858879045636),(566,2353026940205645760928668862193700),(567,9297969744653746610197),(568,896305396087570564),(569,950348591616016516),(570,8486502193434623328456),(573,107599010100150317097787465),(575,262474421489152474352848510994),(577,20273120547284908781218140492195332115),(579,11953868503918762827780),(580,1139532763663589534),(581,54504919585414888494128210767748595716),(582,7859258844035449143429),(591,1026937276964839556),(601,118211393142934),(602,12027736550504854511622),(604,1139537164663185614),(610,999917328669024391),(612,16643711061),(613,8120885333),(614,1035941177416278150),(615,1035945575865442438),(618,12819292332),(619,14647097636781151133702),(620,1835133),(621,1121500773102297223),(622,108202919607636518232317959),(635,15089819494548301324294),(636,138551150108828),(637,1139536064413335652),(638,26297272838395678129823769),(639,123709488275606),(640,16643981399),(641,9298203974172413665476),(643,923326993851793540),(644,8265109703064537825376),(645,932334193106534532),(648,959382182840967301),(650,1040457422434017446),(651,1032477054859785773840297533469),(652,981897982155833478),(653,113643491687322916473086008),(654,60150848751903525773131908),(655,1013429776953229513),(659,1121506268646277172),(662,1842008532686258180),(665,810731503327289365),(666,108203214755541699263078479),(667,123709488251015),(668,76472749273756421483430036),(669,107598678058758090038738980),(671,8597142120531425009812),(680,1121522766354907304),(682,767558491468895913001538101270),(683,120410952949910),(700,732891939128536606404528775175),(706,136904701288617),(708,131406069620886),(709,117111814070405),(710,1013428127416975519),(711,1531272257522401300),(714,1040455223410835663),(715,123709756727446),(718,8120614942),(722,93091900048575592447320089),(724,13134545706772720951337),(725,117111143178387),(726,9187528014429228294327),(728,255044967753976253774043537433),(729,8818579613357780181175),(730,9224389972980537901207),(735,999917328869679127),(736,138553499181212),(740,136904566972569),(743,26599504347340331794448413),(756,1139548160047677613),(758,123708548309137),(760,7785431311701242953865),(781,1040449725516660871),(783,968375087236694163),(784,8191322759755786788996),(785,93695551328666361425813529),(786,126458737156302),(787,69288544868725441439903952752473612308),(795,7895909108658213396501),(814,1396146123605008409),(816,15436906723),(822,11437445230550093045801),(834,16711999657),(863,138553498476640),(881,11275280424),(885,12544240883718544859209),(886,1044949476249747589),(894,13429788193594314162220),(898,138554371768524),(899,107598235323386772274356229),(900,138554371571884),(903,84628054391824971097907220),(904,1648379043718479918),(910,131407076245678),(919,626463553936445221958252167192),(938,68915449876284992362192921),(939,1026937826452086931),(950,136353804632183),(964,11363446580123690868756),(966,13422796872),(969,626473526762809314453939830934),(980,92362802372633),(993,1751936540138848260),(994,1135007169977458713),(996,1787965337157812228),(999,1823994134176776196),(1000,123709488152726),(1001,959366236768223379),(1002,15385107023414757572628),(1004,12581242454956271116313),(1005,3547445),(1007,35666558688424741988196377),(1009,3318029),(1011,3514641),(1012,1031427681043259561),(1013,1751958533056086060),(1015,137453853335751),(1020,2109620692289638961272484285153300),(1022,3514649),(1023,3547417),(1028,3514653),(1029,3547421),(1035,6715317487940734992405),(1037,11363649243757330931732),(1040,125732122559045669837373448),(1041,9150287705672744869909),(1045,844305635416530375101013893145),(1046,3481897),(1048,3547433),(1049,2352977417163207199191989248884756),(1050,14499618272979467206722),(1051,6896281739058520399835554216198148),(1052,1819512527466643500),(1053,217894373905014535678849130504),(1054,8264843990133075779605),(1055,122060489285767),(1058,153522700824955426951527661588),(1061,42041906553433175445235715178368368660),(1066,3547447),(1067,1126026365982359730),(1068,13422567496),(1070,3209981195945246973981),(1079,5829873772402676318229),(1081,10201571352),(1087,9335065931073784823862),(1088,3481929),(1089,3514697),(1093,14610298737421724516418),(1118,3514721),(1123,108202698242201285109932073),(1125,3481957),(1130,3481959),(1131,107899876279781799720288264),(1135,12080586804),(1137,1008886589873487968),(1139,1121496369619075126),(1140,15099961385),(1141,19275591006353661038943748340603625492),(1143,34155880916661281571020838),(1150,76473007699312438347735202),(1152,1130504673687732372),(1153,1032473428561865710277509947433),(1154,138548934582325),(1157,8523395679379461947524),(1163,69521425950599287018160262),(1172,84628054247701536751951879),(1177,1035946125218201747),(1178,1117012568181407864),(1194,10470006812),(1196,14698602646),(1226,99135643833552435346219033),(1228,15301640289),(1235,15301845092),(1237,2353014560199572512209739983388680),(1241,126456051982423),(1245,2109620692288900960889202582781972),(1250,59489240650539215899052608955766726694),(1265,1044962122310688903),(1271,139103523274924),(1296,1031441426146336915),(1303,1139532763999158430),(1306,2150158272886700134584116373004294),(1311,684615319523917848),(1335,981902380337037398),(1348,76472860125371943567671449),(1356,693273021504043183640481521672),(1358,15089828501747556081668),(1368,8523224525002509770911),(1370,262470492295739760873408970758),(1372,3416421),(1373,11363577188362450542617),(1374,118211594543302),(1375,3383639),(1377,3383607),(1378,2547993),(1381,125357748330601),(1382,15973728467),(1383,2810137),(1385,12617996333166656643094),(1388,118211594150041),(1390,1013428127551529110),(1391,959382182841196677),(1393,123708883837075),(1394,10201341976),(1395,136904768397465),(1396,812120101421584147895967621137),(1399,11400367093718507192352),(1401,16711999689),(1402,1008872294074548296),(1403,8264970073330456002600),(1408,828762948696793238),(1409,3416405),(1411,8707894651363880632489),(1413,12544308436063486369812),(1414,1040449725517078678),(1416,16980476092),(1418,118210990170247),(1420,828761849185280148),(1423,382492003651296324224686276110151416201236),(1424,16711606425),(1426,3416373),(1427,1116972980930379896),(1430,139104261628094),(1431,16980238526),(1432,844307751627136604152753627156),(1433,2924885),(1438,3514709),(1439,1785062519713513823478733091405844),(1441,725165861937872926),(1444,3383655),(1447,123709018071193),(1448,8264974595073636040744),(1451,10201538584),(1452,123709488251030),(1453,17281748995341499385625023305551626248),(1455,1121498015665127448),(1462,86871619936289),(1464,16980492510),(1467,8449437548707872874653),(1468,139103321964703),(1471,828762948898160788),(1472,103064763441275221303656456),(1476,11437512784544503603238),(1479,123158725107784),(1484,10920981453922841731110),(1487,981902380739747989),(1492,125351372595241),(1493,17281748995341499459412008397556727816),(1495,12544240882069076066377),(1497,812119194395110487953636663321),(1500,8412616117598292582454),(1501,846777897297813668),(1505,1121496924677243028),(1507,17281748935912820717348933904443293704),(1510,2064481),(1511,93392766444406249623814152),(1512,19275996696640531701773550594036367368),(1515,1121499673590669445),(1516,963870386419851397),(1517,93090424309049696622772249),(1518,2695449),(1519,1121500773102297238),(1522,2793753),(1523,136904768413877),(1525,14227873876),(1530,2352977417163207181164394720706580),(1534,100066832883737),(1541,103367511405016790554009622),(1542,732891031327367257607480066073),(1545,1126024165952250003),(1548,16711590041),(1551,11437512780696078565407),(1553,16913268832),(1554,12214837302),(1555,14362320982),(1557,138553498411104),(1560,118211795779732),(1562,7859209291242790887558),(1563,18777130473263230519975806581998821396),(1564,89464347903039054343880729),(1566,108203214782563847118676038),(1568,16913268860),(1569,812122821762932697843678519313),(1573,123709756727494),(1575,9150553435095270719608),(1576,292188911588502819581324345364),(1577,137454054523039),(1578,136904567234744),(1582,137454054465695),(1587,1013428127618302111),(1591,107601666485341776270606372),(1592,105014636109975),(1593,963880278937100359),(1595,968391031027835033),(1597,812122821762932697843544236040),(1600,125352446599209),(1602,819742001116930071),(1604,8449437547608159715461),(1606,828762948898250902),(1608,9664077865),(1612,122060220211335),(1613,138548666572824),(1619,2039865),(1621,56828716058713851290015781383639285782),(1622,472911230960583537875501711380),(1623,2064505),(1624,1008892084880678937),(1626,1130533264211607716),(1630,102763306749625409193877529),(1633,846777897163571333),(1634,14315051745353585434628),(1635,12544240880419002884121),(1636,217903139096903152449704083476),(1637,217903139096903152449704067080),(1638,119860593524848),(1641,1040455223679312073),(1643,16980361406),(1644,14362091606),(1646,7859249834636969386117),(1647,968391031363379333),(1648,564564738657337360201624461447),(1650,136904700723272),(1653,139102650876063),(1654,16980082797),(1655,887310291930628229),(1657,15906668716),(1658,9150589481488167305336),(1659,19275591001394948599104235046479011860),(1663,886400735277397602011667947561),(1664,7674777890300112208007),(1665,118211594543305),(1667,16040902799),(1672,968387732626989206),(1673,136899466231862),(1674,824256599485046934),(1675,824256599015211047),(1678,136896714293272),(1681,693273021504043192437245681669),(1685,139102650753183),(1686,139102650818719),(1688,93698798207825464135139366),(1690,1071983720276877513),(1691,812120101089506725772310945817),(1695,732891939054749633958316810245),(1696,8412679160296561352741),(1697,76170185763930494244798588),(1698,84930876002923001273434120),(1699,17281748935912820717339926705188536328),(1703,76170591758968490734878868),(1704,70126110207823587592184006),(1707,2031713),(1708,130869466852459754039721992),(1711,2231322579063421455342786161483784),(1713,107900466575597107100811272),(1715,1040453574143418569),(1717,16711606453),(1718,8412674679794329354372),(1722,131407076245695),(1723,67103316034419602213765266),(1724,139103657771214),(1727,16980222140),(1728,2941239),(1729,108505446021268330798006310),(1730,1785005566613209172068741805162504),(1731,7895918079571503816727),(1732,15053002578593220976646),(1737,14698602694),(1738,1008926177124515936),(1740,1076486768202145926),(1745,11275313192),(1752,12544321962255732875284),(1753,122060220588179),(1754,68915560935102388437680260),(1757,15033761832),(1759,118211795796118),(1763,1008926177527193756),(1765,7822320299543273734169),(1766,812122821762932697843544301585),(1770,11274756136),(1771,8449437547608159789189),(1772,968391031162069127),(1773,12544240882069075992596),(1774,12544240887016878317588),(1775,107598678099293235598630948),(1777,1117009261793714201),(1779,16711983305),(1784,954848886466486293),(1788,9298122900031526633561),(1790,1044962122311262409),(1794,130856984895678),(1795,8449545644995674964101),(1797,762606126184779812882075762717),(1798,1031441426750709908),(1799,138552693104724),(1802,19275996696640531701629421660118761508),(1803,139103321841823),(1805,2924853),(1808,139103120777415),(1814,117112082899092),(1815,127008023134415),(1816,103915929854108),(1821,16711999717),(1824,11437508280944943357974),(1827,999917328669073543),(1828,16711491737),(1829,122060220833927),(1832,136904567095465),(1835,137454390329550),(1837,93091568025198314727579668),(1841,84628054252198538839769108),(1847,1013428126947401881),(1848,11363577186163293044765),(1852,20106967047813607907177487843408920596),(1856,93997819650032720083730440),(1866,8486502191235465855176),(1870,1031442526463664276),(1871,139103322169534),(1879,15100870713),(1881,2150190453584401461496005454520324),(1882,999917328065093785),(1885,93091014622876103306788905),(1886,11400542747849010683929),(1893,12544182333623846993925),(1899,139103321907359),(1907,89464347826477860678443013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753180 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe204dc5c70e1d 0x1e22053cb3f0e82 0xaac6a38829164a 0x29c23b84f500b2) (w 0x1adc11f856f0b8e 0x1d943ea412d865e 0x1640bc8caa8293 0x52441488a50556)) (q (w 0xcbc2b780a708ee 0x4b43668a950ede 0x1adc12389230ace 0x252c55285c7047e) (w 0x13c0dd88e90036 0x26c2f6898e8293 0x252c0dd88e90fee 0x3020a7c04f0036))) (q (q (w 0x206c00e8eb30e1a 0xd1c3e7814f164a 0x15bc0538485153e 0x4b43668a950ede) (w 0x290412389230ace 0x5246a3805d009e 0x23a455286b7065e 0x6c4a585c7047e)) (q (w 0x2c940a740c18376 0x91c49180c117b6 0x8fc00d894b0b8e 0x6ec4748aa50d6e) (w 0x398c0de40c194ea 0x6c4a581bb11d2 0x3acc02e8036825b 0x1ce43a1834715a6)))) (q (q (q (w 0x206c11a8d3f0556 0x2c9455f882d01ee 0x4b43fb87f50ff6 0xcbc2688a41153e) (w 0x6c4a58aa50d6e 0x6ec474804f047e 0x4b616981bc806f 0x345c5cc41498376)) (q (w 0x263c0a48847105a 0x252c01b81270266 0x2a940478a1b0036 0x17b402740378376) (w 0x1bd421b8cc48293 0x8fc2d48ddf0dee 0x386c169414f8eca 0x25bc4828845029e))) (q (q (w 0x263c5798603152a 0xaac491817d0292 0x2a7c41481ed1a7e 0x134400d894b11d2) (w 0x2994197823f0d6e 0x5260dd8aa5009e 0xdc0a48b250259 0x30453281bb14ea)) (q (w 0x7cc0a78844806f 0x180c4c78a95120a 0x232c69f8c5d15e6 0x1d2c1b18847105a) (w 0x299419780370682 0x1adc11f87650182 0x252c0dd88e9153e 0x13440478a1b0036))))) (q (q (q (q (w 0x2a3a01bcaa5009e 0x33c02780371bce 0xde0b4808f1436 0x11bc07581bd14c9) (w 0xdc00d894b1406 0x6e0478a1b1ad6 0x310400d84cb154d 0x13e24281cc806f)) (q (w 0x1c44195823b08d9 0xc04472883905fa 0x1a1c29687cf0f92 0x2d24049834b0706) (w 0x196c13887731586 0x1d9c1e18bf4811f 0x763e7801c8127 0x30609f801b1881))) (q (q (w 0xd3c08881010a39 0x15c42b98ab4819f 0xe82096c58f0b22 0x16243d34149869e) (w 0x54625d84f2829f 0x332a0b4c70708d5 0x5e6038847d03fe 0x29ac1348d630a75)) (q (w 0x5ac2218ab1073a 0x36d458c82370196 0xd3c5e1802906e6 0x198c14c89ad07aa) (w 0x5ae30489608197 0x1c42ed818903fe 0x48c4fa82ff14ce 0x29d43ff86630792)))) (q (q (q (w 0x3b40b5417d984e 0x299c6138a7502fa 0xf2409189f505fe 0x1824533416b8cc6) (w 0x3b44fa896105fe 0x163a0bec66301e6 0x29d20c6c16b1142 0x1ea409141998c12)) (q (w 0x5e44b041b58532 0xbfc5338eaf0332 0x198c14c8a7502fa 0x5f60da89f50bb6) (w 0x6362ed847d0319 0x1af439f847b02d1 0x2ecc2988043175e 0x221445088cf132a))) (q (q (w 0x176c23e8a6d02d6 0x11ec51a404382fa 0x36220b4c65b0956 0x1cfc5d741bb89ee) (w 0x20b402941bd88f6 0x32c506838910a2 0x1d0439a851b14e6 0x1c40b987630532)) (q (w 0x10c06e81b513ea 0x23fc1e480ed12c2 0x1bac0b481bb008a 0x1af40be88cf1142) (w 0x28944ca853114da 0x6340b588851766 0x2f1a029c47d0bb6 0x1bcc2ae8207065a)))))) (q (q (q (q (q (w 0x20d444980530cd2 0x5a40dd8045037a 0x26545d986eb0a62 0xbfc44288a1119e) (w 0x63402183c902d6 0x1c40da89f502fa 0x198c5368a250bb6 0x10e23e86bd0ec6)) (q (w 0x2b0c55f8c0b070d 0x18846b640458ee6 0x22410d40538af6 0x20ac5d74089897e) (w 0x16e42de856d0942 0x21ec29884b48197 0x5dc27b84df09c6 0x29617a80a482d3))) (q (q (w 0x5ae0f288df1401 0x251a0bbc50d0c49 0x29ba0bec96b01da 0x2bbc1b0418d8c6a) (w 0x29ba0dec343081a 0x6320e1c5f50c0a 0x10c52b418d8c56 0x7260848d428087)) (q (w 0xa20e5c7950f55 0x190467a402987a6 0x79630d81a283a7 0x5aa0f4c1570c35) (w 0xdc53241ed9202 0x5dc666421b94ea 0x1dec32c86cd0ac6 0x5da11ac3f30c62)))) (q (q (q (w 0x13c22442378c76 0x3cc027c34301ee 0x15bc2e380928473 0x8ee17384b28127) (w 0x91e0b3815f0345 0x185a130c60312d5 0x143425b862f06d2 0x1241d142638a0a)) (q (w 0x14533404b8096 0xa263dd8a0e8503 0x10c414dc01b1505 0x72e31581ca85a3) (w 0x286a16cc00114cd 0x18041c542e18f72 0xba650b87b91436 0xbf638a84c30839))) (q (q (w 0x182c61885f905ae 0x884205887e85af 0x240c30482088603 0x245403782ab1052) (w 0xe2c11f85f50602 0x1a0436688e71772 0xba450583a70d6e 0x285c3dc8a1b065e)) (q (w 0x5cc5af8685139e 0x8263bd8e3b1422 0x164c4ca873f010d 0x1fec5818ab91102) (w 0x205c0ff81890fee 0x1d8c35b860912ae 0x284449885db00e2 0x283c17083a7139e))))) (q (q (q (q (w 0x24c4091816b020a 0x273c1d38a091772 0x38ec50b86851422 0x283410482e91416) (w 0xd6c1f2408795e6 0x8263dc80368247 0x282c04382e18002 0x5aa043ca1705d2)) (q (w 0x21c3bf42e99832 0x257c0008960810f 0x295c0da8a468603 0xc2e1028a6903be) (w 0xb940b580050226 0x2c8434280111c76 0x1ee400d8af3010e 0x44e3dc801b0c02))) (q (q (w 0x29440da8b21128d 0x2bcc4f28a8b02d6 0xa7c130430f94c2 0x1dec2d68a710ba2) (w 0x251c52889e500e2 0x5ac1878af31642 0x38ec0898d6b1516 0x2f32089c0870d0a)) (q (w 0x98653f801105ca 0x792172c0051799 0x6d467241e5848e 0x251c0b58a8b14c2) (w 0x1524666430f87b6 0x359c1cb848d0bd6 0x2f32192c57b097a 0x1c414f896b0c1e)))) (q (q (q (w 0x2a2c1928a510bbe 0x41c14f896a864b 0x29446b685df00e2 0xc9412381e5161a) (w 0x29c2083ca8b0af6 0x251c187810705ca 0x9840b5877f07b6 0x1a1471d8a7f13ca)) (q (w 0x1f04083c113010e 0x9862018cec83cb 0x3da14fc7b914a9 0xbfc0b542e5979e) (w 0xc3e3dc8a7485ff 0x29e18c873f014d 0xa6a18cc0050435 0xcae00283258f72))) (q (q (w 0xa3a1a2c77515e9 0x29641a4c57b1c5e 0x24f43408345036a 0x1ee4541800514ce) (w 0x1dfc1ed83d502d6 0x41c0f28a7713b6 0x38ec34280870226 0x41e5f3816a810f)) (q (w 0x44e3af875d14b5 0x1be439d845f0f39 0x13dc44a855d08f6 0x2ecc4ca80610946) (w 0x2cf444088cb121a 0x1af42ed8763113a 0x8fc0534061840e 0x6a053c47d0d7a))))))) (q (q (q (q (q (q (w 0x5c427941b58f72 0x58a0b8c4f10d32 0x943e741638c8a 0xd84055813d028a) (w 0x2e241c4834b06be 0xdec01688550fb6 0x963b983a90686 0x326a055c2d914b1)) (q (w 0x252a0a2c9470c02 0x75c39741e590e6 0xf942fa82ef0c62 0x77c342837b0efe) (w 0x79404381ad028a 0x1c5470241d7927a 0x262c195898283cb 0x262a16cc6310c72))) (q (q (w 0x1ee4666434b8f72 0xa6c1a58217032e 0x79421d82d919ae 0x72e21980870396) (w 0x1ee414d8ceb0501 0x10ec4c2843314fe 0x72e0eb81cb010e 0x7c42068aef1d75)) (q (w 0x2e409d826a85b3 0x1cd439d86f7070e 0x296423e83cd06de 0x232c43084630c1e) (w 0x211c59280691586 0x3aec47784411082 0x1adc53d837b005a 0xb644b1823f0eca)))) (q (q (q (w 0x1a61d8832f0686 0x27bc2fe82750639 0x258c03484031afe 0xec41bd81c705b2) (w 0xa6c0438343065e 0x1a653f8a770f72 0x58c2de80070315 0x1453381530c8a)) (q (w 0x2bcc57a8069130a 0x1ee414d878f0ef6 0x276c53f86810eea 0x38ec3bf83e102d6) (w 0x1a140e581d7035a 0x130c302800c80d3 0x118a05cc90b0b7a 0x4ee0f582211922))) (q (q (w 0x4c00b82270801 0x58e3028601001a 0x7440d6c5f505de 0xa0e3c2ef0bea) (w 0x2982001c7150a7a 0xd941e68ccd0be6 0x19640cb814b14a2 0x1dcc5388631046a)) (q (w 0x1e320a5ca8b0e6a 0x170c642891f0bda 0x8bc5308a710406 0x17dc2f9859712d6) (w 0x19640cb8003199a 0x71c14d8eaf06f6 0x1a404383430d0a 0x321453841d1824e))))) (q (q (q (q (w 0x2942101c6310c72 0x8bc5308a710b86 0x17dc2f985970ace 0xc2318ccd1922) (w 0x80c32c819703a2 0x2e241c38269024e 0x232c430813b0296 0x21044238b251586)) (q (w 0xdec545823f0326 0xa6c20783431d5e 0x21c0e58685038e 0x279471d81d700d2) (w 0x1ee40eb82e90d0a 0x1a603481c70536 0x29a0a5c1531a21 0x1a20e3c25501f2))) (q (q (w 0xec46ea41cb8f76 0x18ec41f818a83a3 0x2664034418b9b26 0x2f3403441d79c76) (w 0x275423e89d68407 0x62c30882ca844f 0x1a43bd82fd0f1e 0x71c05b418b8406)) (q (w 0x2944530896b0baa 0x21c342806913ca 0x62c3e081d70396 0x75c33182d700d2) (w 0x7a4069418b8406 0x29c05b40d38af6 0x29440698a610baa 0x1a140e8806913ca)))) (q (q (q (w 0x3740eb81cb010e 0x29e03487c10316 0x1a205bc00519b1 0x2dc03440d38f82) (w 0x251a034c0a70406 0x1a6579806901a6 0x361a053c1470dd9 0xc8408640b78272)) (q (w 0x13c2069c5630abe 0x50a086c4c113c6 0x1dc2b54143801a 0x51e27684f10a42) (w 0x5c6024805102e1 0xb420c5c75513b1 0xcac53f41c7979a 0x14a0e8ca670397))) (q (q (w 0xbdc15140538c62 0x2c405a822283af 0x114205ac6590a9a 0x150c146805103c6) (w 0xff43a386570006 0x7943d380b507fe 0x21c1bd84c70582 0xe38a806902e6)) (q (w 0x4e40fe80450fe9 0x29c44b5891f0ba2 0x1a6c25087b914a2 0x1f413a82910166) (w 0xc41bb842f09f2 0xffc3a3874b005e 0x1e9c2cf853f0866 0x21c1bd83e903ca)))))) (q (q (q (q (q (w 0xa6c0088eaf00d2 0x161438a877b0c96 0x38ec3ab81a30236 0x17fc2f980030c6a) (w 0x38ec3ab86010c06 0xbe00985188007 0x1d5c01780bf0005 0xe2ff85f31c76)) (q (w 0x38ba018c18b14cd 0x182c018802f0af6 0x1d5c0e380050bf2 0x21c2c280690006) (w 0xe0b58af31c76 0x2b343a5853f06ed 0x3b40bc40458f4e 0x29dc08289dc80a3))) (q (q (w 0xa2c37a8bd08167 0x1cfc3b1847d0376 0x261205fc5db175e 0x49c09885b90c8a) (w 0xe0405f855316b6 0xdec0168baf0ada 0x1c46658a7b0b42 0x61a05fc47d0bb6)) (q (w 0x1ffc440892902d2 0x332c05f88a1113a 0x176c2d0837b005a 0x6ea05fc07108fa) (w 0x26545d9826f0aa6 0x20c444081851872 0xb4450889d0ffe 0x1c423e85db06f6)))) (q (q (q (w 0x1bcc14d4105865e 0x12843478bd116e2 0x2ebc2b6873f0b6e 0x19140658127020a) (w 0x1a0405f81f3130a 0x176c2d0869d010e 0x1a4038876308fa 0x168405980870eaa)) (q (w 0x29fc03485850d8e 0x16843aa8a591492 0x21c1bd8bfd0d8e 0x2bcc6dd80690b0a) (w 0x2ce0b585850006 0x279410287b7006d 0x61a05fc9db13ae 0x2a2c1058baf17ca))) (q (q (w 0xdec5fe856f0f82 0x2fac03885cd0272 0x1ee410d40cb90b2 0x2fc06580ab14fe) (w 0x1a404380b30062 0xc579816b0b0a 0x1846ac40318d8e 0xc8c23e8baf1142)) (q (w 0xdc2b782e11516 0x16145fe802d0002 0x192c363837b02d6 0x1c404381390062) (w 0xc02030c0690ba2 0x2ce0ff80ab8c12 0xc030832b14c1 0x2912030c0310c96))))) (q (q (q (q (w 0x2bcc0308a5105c2 0x6b414d40618006 0x2fe3258a510f1a 0x6d4065c5f502c5) (w 0x17dc017410585fa 0x25ac0b1c60715c6 0x298454585db00a2 0x1a436382fd020a)) (q (w 0x10e0218a6880a3 0x10a017c017005d 0x1a45fe80bf00a2 0x1b1c043837b0b0a) (w 0x5ac0018af300c2 0x165406540438062 0x189c2c9829b0ada 0xc4325869d1606))) (q (q (w 0x27940348dcb13aa 0x27743b18af3044e 0x161402189d70d8e 0xa6a028c00302d6) (w 0x192c030c7b90c12 0x161402189e50062 0x18cc05c40bf82d6 0x4c414d859712ea)) (q (w 0x1fdc73187b9024e 0x2fc152895300a2 0xdec5fe801102e6 0x275c018864b010e) (w 0xc4f280691b96 0x5ac2c2804315e6 0x276410282088063 0x10c4eb89e50062)))) (q (q (q (w 0x1dec0b585850006 0x1c543208b708007 0x10e00981428063 0x1466bf85eb005d) (w 0xba05cccd914cd 0xb9205fc5fd0c22 0x5043bf40cb80e2 0x5cc043837b0ef6)) (q (w 0xe001835b00d2 0x1a62fc860b005d 0xba043cc2714e9 0x1f0414d41058c56) (w 0x1fbc72b41418f72 0x5a60ca81628287 0x2a400087b91bf1 0x2944527869d0b0e))) (q (q (w 0xa6a054c5a10db2 0x294432587b90c02 0x1dec36c80a9148a 0x1eac18987ac8153) (w 0xe3c2c441798c62 0x18c425c845306ca 0x6143c6801a830b 0x2a452381790006)) (q (w 0x27ba0c5c77b0db2 0x1ee414d8a2f07ee 0x18c40bc818b04ea 0x192c10080a9148e) (w 0x1dec36c8a510daa 0x395c28286168153 0xf7c0b5418b82ee 0x196410e8616832b)))))))) (q (q (q (q (q (q (q (w 0x16e20d6c50d0a0a 0x5420aec58302ba 0x97a0a8c02f0642 0x17c457381f7000e) (w 0x124436980030b3e 0x9e41b441bb9442 0x15ec1cc41c78006 0xc315817683c7)) (q (w 0x121412289ba83cb 0x19047108abc83d3 0x7f6661816a83ef 0x52a101c7490b3d) (w 0x4640b5414b896e 0x8263b08e5a8233 0x275c6d1860113d1 0x398c58f89ce844f))) (q (q (w 0x7dc09383950ada 0xa941e281ff0b12 0x10cc304860512a6 0x37546e584531d3e) (w 0x17d41138587125a 0x338417542358efe 0x18241ca82458446 0xd9456e84b7030a)) (q (w 0x12e474f850507e6 0xc3bf82351bce 0x27a2113c2270b0e 0x89e11382359b46) (w 0x8d64ec80050469 0xd942c4818f0cb1 0x95625c84530c62 0x368c4f4877f0006)))) (q (q (q (w 0x279a113c235044e 0x89e6dd82270dc6 0x11d211acbdf02d5 0x5aa12fc50d0c76) (w 0x2f5c0b5426986a6 0x3540688b5884d7 0x9be211816a81ab 0x5aa12bc25702d5)) (q (w 0xf840b5424b8496 0xa2e1ba816a84f3 0x5aa146c3d502d5 0xddc0b54115822a) (w 0x45e08b816a854b 0x5aa080c10102d5 0x4440b541098212 0x46e08d816a8223))) (q (q (w 0x5aa160c3dd02d5 0xf440b5425184a2 0xb5e1e9816a8597 0x10aa16cc34f02d5) (w 0xdac0b542e586b6 0xbf61a8816a85ef 0x5aa189c41f02d5 0x9740b5425384a6)) (q (w 0xc761ad83e684bb 0x10b2132c35b04c9 0x109c0b5432386b6 0xd2e212816a8657) (w 0x5aa1a7cbbb02d5 0x2b9c0b5407380e6 0xd4e63b816a86a3 0x5aa13ec27d02d5))))) (q (q (q (q (w 0x32340b542b98572 0xd7e644816a86b3 0x5aa06dc0db02d5 0xb6c0b5436195be) (w 0xdae26d816a85b7 0x5aa1b7cb7702d5 0x1f4c0b543739bae 0xdde66f816a86eb)) (q (w 0x5aa1c0cb7f02d5 0xd6c0904389986a 0xe3e1ad8e308243 0x5aa1c9c79302d5) (w 0xd6c29943978912 0xee63f4816a875f 0x5aa1e2c53902d5 0x23f40b5438d871a))) (q (q (w 0xcfe1ad833e878f 0x5aa107c20f02d5 0x35ac0b5433b8676 0xc161ad8304879b) (w 0x5aa1e8c5ab02d5 0xd6c08e40d981b2 0xcc6198816a823b 0x5aa005c00b02d5)) (q (w 0x33c0b541498292 0xd6e3aa816a819f 0x5aa014c02902d5 0x1140b541c98392) (w 0x298c0018a5c808b 0xf4e1a18e0a82d7 0x1bc41b68b33198d 0xb5449843d58f46)))) (q (q (q (w 0x12e456e8127072a 0x1dfc0ef8e9f0c62 0x24fc0a288730036 0x379c4a08eaf125a) (w 0x13444a480030152 0x151c3048244828b 0x114c282855f07e6 0x77e74f84b9030a)) (q (w 0xe5456e424588aa 0x29821eece9f0972 0x1ff4538898b0136 0xb4c4228849065e) (w 0x2ac20681ff047e 0x814757837d01e6 0x1814017409b8152 0x13ec04d8433165e))) (q (q (w 0xc1e68c5d07ba 0x1dfc26881e51bce 0x44c1409b8f1e 0x8b402840ab9302) (w 0xcbc16a86230c6a 0x10ec0018a7114d6 0x81475780b3000a 0x2ac05b84fb0152)) (q (w 0x360c1e540ab8c02 0x29aa059c77104e2 0x2cc1efc16b0002 0x1c2c17882a50682) (w 0x9f45b884331622 0x385c31c8c530546 0x81427d81230156 0x2a475780030022)))))) (q (q (q (q (q (w 0x6c3c786010efe 0x180404d824503be 0x13440018de70036 0xcfc13e40ab828a) (w 0x13bc24f86711622 0xbac0038c9902a2 0x14140c285f50c62 0x182425c85470abe)) (q (w 0x3a7c229831b0022 0x125419a86da82a3 0x20404e84ef0186 0xfc422282150446) (w 0x2b743048151048e 0x341c2af83f30a8e 0x114c0d484b9030a 0x180400882311d3e))) (q (q (w 0x4fa04ec0ab154e 0x17fc04e8799059a 0x6163cc813e8157 0xbf43a941a9813a) (w 0x1c6c02b41df8f2e 0xdd40d180b50162 0x139427581df0366 0x180c11184930b32)) (q (w 0x15e31a855f0cb2 0x337427780770345 0xf44058cacd0a8e 0x48c11180570b3e) (w 0x1344054800302da 0x19640f1877b0efe 0xbc31a86030abe 0x357a02bc5ff03ca)))) (q (q (q (w 0x2a4450b891f065a 0x1643dc89e51516 0x2b34385854709de 0x2a475780030b3e) (w 0x157c3bd869d09a2 0x17fc0f2802f0c6a 0x12bc120808e816b 0xafc4d585a3104e)) (q (w 0x9c40358bc70552 0x247c09c832d0eba 0x2a2c5488a97142e 0x1ee40168a7113ca) (w 0x15c2f680b508ee 0x2a475780030cc2 0x14bc3bd869d09a2 0x157c32c81eb03c6))) (q (q (w 0x17fc0f2802f0c6a 0x28c13281d680af 0x80c3d684930e36 0x88c19e8c5d089a) (w 0x196426880a90022 0xbc31a86030abe 0x23e1e685ff03ca 0x8fc2d48e1b0b49)) (q (w 0x27945458a9112d6 0x2d623b87b90147 0x2d42cf857f0161 0x15c1e68323011e) (w 0xbc31a855f0c06 0xc05481e51d5e 0x17fc05587050352 0x2743cc814509a2))))) (q (q (q (q (w 0x29c40498a6080af 0x49c1238da30f72 0xc5c06183a50102 0x341c6ba871d0622) (w 0x4cc049408f9be2 0x29c44f2898b14c2 0x1eb41ca85b90f72 0x134405485ed011e)) (q (w 0x1d2c3a483cd1be2 0x1414001818b0efe 0x158c32c81eb0a56 0x23e3cc81e50c2e) (w 0xca049c55f0a3d 0xaac54580a30cce 0x368c4168c910f72 0x1fdc3fd8b251572))) (q (q (w 0x133c277805902fe 0x59468a812702c2 0x11343d6871d062e 0x7ac28285250446) (w 0x1a7432c8617011e 0x1e640c5874b0ef6 0x13440548eaf0006 0xf346f881e50126)) (q (w 0x1ee40f9898a8067 0x262c0ea8a60811f 0x1e6448287b914e2 0x186431c8631011e) (w 0x2a475783cd0066 0x4e4612403389a2 0x171c4aa80ed17ea 0x44c61384570ade)))) (q (q (q (w 0xcc26880a91d5e 0x23e0a2809d00ae 0x4f403587e3012d 0xe0c0bf81bf0e0e) (w 0x21543ff880b1572 0x106434488d911a6 0x196c3b882710826 0x2a4454b8a1712d6)) (q (w 0xc3dc817d1516 0x1a7426880a91d5e 0x98c01785130ef6 0x368c09381e50f32) (w 0xad45ac84a108ae 0x18c40c587490f0a 0x2a40018799011e 0x27402b803309a2))) (q (q (w 0x7cc437408f828a 0x171c0aa89b318a2 0x18e43188457184e 0x23c0f586590c32) (w 0x15c08981450066 0x7940498003013a 0x1a9403581748067 0x2a2c548891f047e)) (q (w 0x3cc2078c910f72 0x23e3cc84591b46 0x9c40358e810cb9 0x2a4450b898b123e) (w 0x1a740018c910f72 0x23c1e6877b1b46 0xcc0b4821f0426 0x134400180a91d5e))))))) (q (q (q (q (q (q (w 0xce04e8057028a 0x32f2047c09d030a 0x5da04bc5c70ade 0x18c432c809319a6) (w 0x3643a68e0c813b 0x13b427a804d0712 0x191475a404d87a2 0x101463887ae8147)) (q (w 0x16f46fe87150da2 0x12f42db874d0e92 0x2c63db8aa28157 0x5c05ac57b1a05) (w 0x8ca00bc5ff0be6 0x2d40098019001a 0x15ec2f985ff002e 0x17d430282e6801b))) (q (q (w 0xe143a088c68027 0x401b40179692 0x18142fa802e8033 0xa206cc3f3006f) (w 0x18c40d2402982b2 0x5162af81ac827b 0xd9a0b2cb3d0b1d 0x5b63b38b251606)) (q (w 0x5d608580ff0a0d 0x25820bbcb211419 0x666206840f0332 0x307c2198b791305) (w 0x39c44208ac30cda 0x29ac13887710686 0x842d441a58006 0x73441688cb054e)))) (q (q (q (w 0x9c40cc8193108e 0x27646a081770d4a 0x3924534800314d6 0x329c53982e914e6) (w 0x6944b0402194e6 0x3abc300860914ae 0x2c84506808713b2 0x1724539877f04f2)) (q (w 0x322010ca730042 0x1e3c3d180bf03b2 0x8601080b8810f 0x14ea0bbc7c114cd) (w 0x3f452b41939196 0x6b621a83ec8353 0x820d9c7a10e11 0xc740ce41d586e2))) (q (q (w 0x77418e81a083af 0xe20d0c1d717b2 0xe612d867d05ea 0xe43d7834d0341) (w 0x151408184710e9a 0x13d436985470976 0x17c4072849109de 0x443a4857b1442)) (q (w 0x83c0d982a481cb 0x11c401c80e504ba 0x1d4428284bb0206 0x442f884ef0e9a) (w 0x4fa01cc4911442 0x15f402186d30c16 0x17c424884f50072 0x185201cca210022))))) (q (q (q (q (w 0x15f401c80d30a42 0x1c22021c0111442 0x3a4583824f0a46 0x39601c874d0922) (w 0x6ec55380b11501 0xe40698043021e 0x15ec510857d0022 0x1ec453f404381ca)) (q (w 0x4406981b90f66 0x10c01c8a210afa 0x10e00280208073 0x15ec021800506e1) (w 0x340401740398072 0x12442f985ff0642 0x144451081a300f6 0x2dc50640398072))) (q (q (w 0xa0435f404382aa 0x29605280c28163 0x4e41388d4502fd 0xddc08481a2816f) (w 0x9b414e40c39d3a 0x396146833a81a7 0x3a613782570549 0x1b2034c1f700d1)) (q (w 0xbcc266406d81e6 0x40e001850d1896 0x4b2020cc990081 0xd42087c76709ae) (w 0x37415241558da6 0xcc0e081688343 0x171c07688ea8367 0x371c6bc40ed8ade)))) (q (q (q (w 0xba0dcc003046e 0x18142fa812d0a5e 0x2600484148377 0x2a44ea82391499) (w 0x75e00183ad148a 0x76649a800307e9 0x77e003800904b1 0x1e3c30483d50601)) (q (w 0x6543bf41e38d46 0x80c00280e28407 0x2aec75e89608407 0x78c70b84030192) (w 0x295c49d87df1306 0xc1ef87710042 0x13ec00280110462 0x141b882030c02))) (q (q (w 0x80e010893a83c7 0x81600085db0bb2 0x78c102860114ad 0xc2a841e3800a) (w 0x78c268800514e6 0xc7c10a8b2c840b 0x1a8c0c9889c841f 0x64e3b18ddd08fa)) (q (w 0x89a119ccf30f45 0x2b342dc42398772 0x16cc3bf8631072a 0xdb2120c0030efe) (w 0x2d5c4a442458d46 0x282c2658a0c848f 0x96625e82b484af 0x2fd212ec9ad01c9)))))) (q (q (q (q (q (w 0xa0a131c7330e86 0x291a032c0ef00ca 0x26c18540ef9bce 0x299c3ba80211276) (w 0x299c300825d19b2 0x10cc0fd409b99b2 0x176c3b3840d00b6 0x291c52b8961165e)) (q (w 0x379c30086090386 0x29c4197809b0cc6 0x1dd4010893b0792 0x97466c8a67044e) (w 0x7cc76b898280b7 0x24ec66c8a6700b6 0x3ba02dc7750042 0x9d402189ef01e2))) (q (q (w 0x2cbc2198a71065e 0x6343d3871b04fa 0x29ac138878f0c0a 0x6944d681c30006) (w 0x18244b0860114ae 0x24ec1e4805b141a 0x26e11387750042 0x23c077cb9f0ea5)) (q (w 0x8140598a470682 0x26c1c68a690cc2 0x6943d384330e16 0x295c0c68961165e) (w 0x180430286090386 0x24ec1e489ad03ca 0x29ac3c787750042 0x16c50682270006)))) (q (q (q (w 0x5da02dca7102ee 0x16c53884d10152 0x29c46298176811f 0x2fc172409b8f1e) (w 0x335c16282cf00a2 0xc2198277165e 0x18040d489608153 0x2c943e08a670c12)) (q (w 0x10c3b882c7109e 0x29c40018a6b141a 0x8449d83bf0152 0x10e02d82010eea) (w 0x2aec23b81651091 0x295c0cc867f0bb6 0x1b54380824f0c6e 0x24ec10286090c02))) (q (q (w 0x291c02d87750042 0x1134506845d011e 0x5dc021809b135a 0x78c05c402194e2) (w 0x65419d8a0d1ca2 0x291c02d8021135a 0xadc1134021811e 0x16e12982268087)) (q (w 0x23e08082690515 0x2c9a04dcd81118d 0x89a054c14d02ae 0x9c45d5407980f2) (w 0xc0a689328167 0x40615982268173 0x5363c786450f4d 0x55e30585f905cd))))) (q (q (q (q (w 0x1dc43b6800314d5 0x7c4493416586f6 0x35c492417783fe 0x7cc49e40d782ee) (w 0x2a020bbcb6d130a 0x32c449e41998162 0x82c48d40ad815a 0x83449e41a59222)) (q (w 0x7fc4a441a9840e 0xbc41a741c392da 0x3a7c26a82b91622 0x18ec320802e83c7) (w 0x176c0798cc883f7 0x806105847d077e 0x820b2c77302c9 0x18c40c64205800a))) (q (q (w 0x81e3218e46831b 0x69204bc0970031 0xc74a41a58352 0x83600182768353) (w 0x2aa07ec3a901f9 0xc72b40ab8c82 0x33e16b80ce849f 0xf4a027c3ab009d)) (q (w 0x340e342538ece 0x9761e18c0c838f 0x119a076c3b301d9 0x1d9c28b42658756) (w 0x3362e880cc84ef 0x1b207dc0fb03d1 0x3941e3406d8bb6 0x17e3b8805e83d3)))) (q (q (q (w 0x6f2078c3b701e1 0x1d9401241bd8752 0x32e1e180ca804b 0xca09dc8e90275) (w 0x4404340338eea 0xa061e78328810f 0x2da029c00d00a5 0xf8c11340b7876e)) (q (w 0xf2152c783053b 0xcdc113403d8b86 0x9361268226854f 0x89a125c24b044d) (w 0x1b6411342b38daa 0xae636b8226856f 0x89a163c6d1044d 0x22c11342cd87b2))) (q (q (w 0x23604682268117 0x89a041c083044d 0xb2c113425184a2 0xab615682268597) (w 0x89a13fc27f044d 0xa141134287850e 0xb061608226850b 0x89a0cac195044d)) (q (w 0xabc11342b18562 0xa4614c8290844f 0x1b7a14ac2990529 0xa6436e42af8532) (w 0xb9614c86da85af 0xf52091c2990245 0x3ec0e642998d46 0x2c0c0798dda81f7))))))))) (q (q (q (q (q (q (q (q (w 0x225c0338820839b 0x1d2c08b80e880cf 0x78413780a081d3 0x28608b81dd08ba) (w 0x16443a1873f07ad 0x45e11f87671662 0x7867208db1070d 0x37e06f834706c5)) (q (w 0x187c1cf844b0529 0x68c112835704df 0x674042808d00f6 0x2dc4615407b82b2) (w 0x2363208abd0a8e 0xa6a112c29d0efd 0x3654173c7b90c22 0x236001825f011a))) (q (q (w 0x29fa178cb21141d 0xb5c14e408d811a 0x2a04001877f0ef6 0xacc15242f387de) (w 0x54c0a7824e854b 0x1fc48d414f8c8a 0x1e9c0d1806f0a96 0x19041b284c50552)) (q (w 0xb9c4288d95105a 0xba40a78985183e 0xa9419783b104e2 0x1aa45908a0f0ee2) (w 0x2343a482f314fe 0x29e452480b904be 0x2361f78a810006 0x11e02385830345)))) (q (q (q (w 0x11a173cde71501 0x2d0c56c8b1502a6 0x99413c4047930a 0x1a94179c43b0efe) (w 0xbc417ac00314f2 0x283a178c57b14b2 0xbd40ce82fd87b6 0x5641798a0e85eb)) (q (w 0xbd40018a790d4a 0x214085858b14b2 0x672042c2f11a06 0xafc132805904f2) (w 0x42e35283b10876 0x42c50783db00f5 0x246c306832d14b2 0x128425f808902ea))) (q (q (w 0x14244ac85bb1b2a 0x29dc1788d03010a 0xc53c89b105ce 0x2bda023c0471502) (w 0x2342688047053a 0x1e0a023c3ef1502 0xadc3bd407b856e 0x2261f78a81010b)) (q (w 0x29dc16a8641017d 0xedc3dc8de70536 0x29fc0018a79127a 0xfbc5408047024e) (w 0x16d466b40898112 0xe541c88c230f1e 0xc6f386610efe 0xfbc5408089141e))))) (q (q (q (q (w 0x10a410780be8113 0x5ec00e408d9622 0x20c43ed82ab01be 0x3854467827304da) (w 0x234378837f1bbe 0x8fc3b287b90536 0x28a46f38a770cb6 0x29e43558a7b1362)) (q (w 0xcbc1f78a810006 0x24f43bf8123074e 0x29fc1f78a81008e 0x35fc11d80be803b) (w 0x74218829b0656 0x25641f78a811362 0xfbc54080850112 0x10c4307829a803b))) (q (q (w 0x7452485db14b2 0xfbc5408047127a 0x11e102829a803b 0xfbc540801d03a1) (w 0x2263bd82ec803b 0xd2414780b5055d 0x2c43ba80890d7e 0x1a62bd80688113)) (q (w 0x2a04218829b040a 0xa541ce40898112 0xc176408d89f2 0x258c07c81c48163) (w 0x2b64322844e81bf 0x19b460f8433130a 0x9c407e88411586 0x1dfc1ed8a0f0ee2)))) (q (q (q (w 0x258c06f819114ce 0x29e40448a59003a 0x2261f78a810162 0x1c2c3a08d310f5d) (w 0x2b0c5a481a7118e 0xba2058c2710ee2 0x2261f78a810112 0x2d4206fc77f05d9)) (q (w 0x22604480df07de 0x37e25f80491b7d 0x36540ef83051c59 0x36fc1b48abd0c8a) (w 0x42e001825f0af6 0x1414716811d0999 0x151c5b885c0823b 0x4746ca81758c82))) (q (q (w 0x476001825f0af6 0x47455e828f1845 0x10ec311417b8af6 0x1fd46ec8ac3141e) (w 0x46c068817f11c6 0x36544c28e2d01ba 0xda455e81270c8a 0xc53c857b1b7e)) (q (w 0x106c32e40d18792 0x6461e482710262 0x283c14682d90a39 0x38b44c280dd0322) (w 0x365400780070c8a 0x15ec4d884cd0352 0x292403880d114f2 0x3440ba800304be)))))) (q (q (q (q (q (w 0x258c0ff807102f6 0xc12f8a49127a 0x5d60ca877e81a3 0x47408582cd0efd) (w 0x178454080d102ea 0x22449e801d1492 0x308c05a828e81a3 0x74454040b581a2)) (q (w 0x24f405a8a670ba6 0x8b432e40b58112 0x3464c280510876 0x7fc0dc86450c82) (w 0xcbc1388c2b12c6 0xe9c1468195141e 0x299c00e8a7f0efe 0x2a040018a79024a))) (q (q (w 0x24f405a8a590bba 0x32b4106410b8112 0x14453b838f047e 0x2a0c0dc86411bce) (w 0x258c206832f0f72 0xefc524808514fe 0x20f449e896303fe 0x299c085811d94b2)) (q (w 0x177409285db1502 0x22449e80b514b2 0x1264618401d803a 0x2d6088835e8113) (w 0x42e28e8dd90345 0x4961ab815f04dd 0x10e02182970201 0xfa0bac2b30ef9)))) (q (q (q (w 0x8541aa83a304fe 0x16c1c0403f857a 0x16840e5819882f7 0xe7403e82b08323) (w 0x15bc11f88328333 0x285a0cec0190ebe 0xe9c1da83c103c6 0xe5c0d041a78022)) (q (w 0x16c13e838d025a 0x68600880fd09ba 0x5f473c812f0375 0x167473781f116ae) (w 0x2c0c5a481a1142e 0x23fc47b88f50fb6 0x294403185d90a36 0xc6c3858759152e))) (q (q (w 0x18244b581a71d3e 0x114c01785470a5e 0x181401d8a910ed2 0x141b886310bea) (w 0x68a031c7bd07de 0x13cc05385830092 0x18c1cc8add0572 0x17d401785470a82)) (q (w 0x141b884530c0a 0x9f4588406387de 0x1bc4304896b04ee 0x146c47b8ab9048a) (w 0x114c18d80110ed2 0xdc43de81a71d3e 0x11f42ec83ef000a 0x2a440188408825f))))) (q (q (q (q (w 0x686318812f825e 0x18c45288acb025d 0x2a2c1f7800506e2 0x8ca097c7bd00c6) (w 0x6ee228827507ee 0x78c5ab85dd0361 0x1da40dd83dd1cde 0x49c0ee869d1522)) (q (w 0x1f446a8896b0076 0x195c30286090bea 0x4bc06c801303d6 0x18c4530801100c6) (w 0x3a7c229831b0f1e 0xfbc00283710f7a 0x215413889c480c7 0x4be47a8b4911fe))) (q (q (w 0x7c45ab817d0501 0x4bc50b859d1cde 0x25ac3ac83ef0a36 0x4be35787690f7a) (w 0x1542f88e070345 0x5f420840558b06 0x7ac093805516ae 0x294406c82b515ba)) (q (w 0x15043b486af025e 0xbc5488d070a8e 0x182430285f50076 0x10cc3ac86310022) (w 0x69c229870b1d3e 0xfbc00283710f7a 0x140d08370825f 0x32043de8a8b07de)))) (q (q (q (w 0xec17241a1825e 0x195c30285f51aa2 0x68452880d90026 0x29843188063025e) (w 0xdc400883ef0eea 0xa201dc7bd000a 0xc401b4029819e 0x39bc02a81ba8063)) (q (w 0x7dc1b2831b0f1e 0x18c422980370a96 0x4400987d103ba 0xea02ac09d1d3e) (w 0x245a01dc3ef0c02 0x32ba031c6310a6e 0x125c65a403b8076 0x286a067c70304b6))) (q (q (w 0x18a06cca9503b6 0x15ec1b487ad0a8e 0x17cc049412f8c62 0x69e31a802e8343) (w 0x4120d8c1a10cb1 0x4162ff81b10c6a 0x1e603c80830345 0x5220d8c24b069d)) (q (w 0x526165828502ce 0x59e165834b0361 0x16da0c8c19114cd 0x1eb43a482931b32) (w 0xa473741b18f56 0x1f411340298022 0x5c423941c58736 0x9643e880a70b06))))))) (q (q (q (q (q (q (w 0x29e1638cd3097a 0x84404f82a70189 0x1874087888a813f 0x43e09e84b8818b) (w 0x19620b8cee71d95 0x17d43028093031a 0x114c2c48036831b 0xb940408e068397)) (q (w 0x4c37682ef0446 0x63404980370c12 0x68c2d08ed70bea 0x4e3188db3087e) (w 0x197c08687170521 0x123c69a85150d92 0x7ec0ab83688103 0x2c2086c0110c16))) (q (q (w 0x38b20abc5550b7e 0x28620c6c57b022a 0xb340ba41d18efe 0x8fc0d585a883bf) (w 0x78e159877a8357 0x1f7a0f8c7710fbd 0x285c52887710bb6 0x492106c9471316)) (q (w 0xba007c003001e 0x2a42092c5610aca 0x2f746e6420f8f72 0x298a036c3bf00da) (w 0x235a10ac0f90c02 0x8b61e185a900e2 0x8ee2b9857108fd 0x96630685fb005d)))) (q (q (q (w 0x2c945818b0b01ed 0x155c01740f78ece 0x2c0c56181e084b7 0x3220f0c7f70fea) (w 0x4413e40c98022 0x9be00882a284cb 0xb6a139c0110a15 0x441c942778022)) (q (w 0xa06008844284fb 0x7a2147c0110719 0x4407241e98022 0xa46008862081cb) (w 0x1f214bc01108b9 0x44029407d8022 0x136008804c80a7 0x712085c0110215))) (q (q (w 0x440cc41c58022 0x28600880a08333 0x29a01fc011007d 0x4400940a78022) (w 0x398c09381ca8023 0x298c6f1816d0fee 0x294c1df82fb0c02 0x25b4206894901d6)) (q (w 0x4e09f81cf027e 0x5420e7c60105f5 0xbec009800d014e 0x22c1cd82268547) (w 0x2b740d182a7049a 0x36cc26a83dd0446 0x27425c8ed7087e 0xa8c3188e9f014e))))) (q (q (q (q (w 0x182409f82fb0026 0x542045c13f05f6 0x22c008803705de 0xbec009800d027e) (w 0x1d9c19981bc8027 0x7ac1108a631242 0x85408786010866 0x18c409f8d79165e)) (q (w 0x2a8c4b682fb0026 0x5640e5813e8117 0xbec009808b1432 0x22e018813e8027) (w 0x2a4a009c2fb0026 0x3fc03c408b8116 0x31203cc19f0336 0x193c23c84ab094a))) (q (q (w 0x220445e8ae909c2 0x213c42888531606 0x7e42ac806f0d62 0x3fe304813e818b) (w 0x163a009c01305f6 0x30f42c841599702 0x1fdc3fa8b031692 0x66e665818909a6)) (q (w 0x22042c8823b1a6d 0x5643fb87fb1606 0x232c122415980e2 0x1bc4380889d1516) (w 0x6e42978087025a 0x53432282971aea 0xd0c02f820d19d6 0xc548876706f6)))) (q (q (q (w 0x324309405f952e 0x1bc437e8b110a26 0xfc46e8245058a 0x90c09381291196) (w 0x804665889d003e 0x2a2c23e8ddd0326 0xb3469681751316 0x1e645f5805f142e)) (q (w 0xc548820b046e 0x3cc5f5401f9472 0xc240cd8158807f 0x7ec5b881570e16) (w 0x100c39b856d1afe 0x2c0c0b68ac30b22 0x16840c487f70fea 0x1d9c03883c30f1e))) (q (q (w 0xbe4105805f81e6 0x326001818117d6 0x1914043870104dd 0x17c05681771a56) (w 0xfc3e0801e80bf 0x4c3bf83a700d2 0x2b945e685df0c96 0xfe1038272803f)) (q (w 0x21e2ef80690191 0x2f32056c2d70ef5 0x4c00f8ae5010e 0x1f6c07e401f90b2) (w 0x18242c7896b1142 0xb345458a1708fa 0x1dfc07985db0566 0x251c53f8a610ef6)))))) (q (q (q (q (q (w 0x150404f408780d2 0xa5c48d81b91af2 0x1b43228ceb029a 0x29dc0f8847d130a) (w 0x1b6001801d14b2 0x72c18d81dd0375 0x1e3c0878e9f08a6 0x283c036893c813f)) (q (w 0xab4166809f14f2 0x1dec3bf81e30d3a 0x4c0018069010e 0x24029406d803e) (w 0x6c4159805383ba 0xc940094087827a 0x3f600f806d0193 0x18c43bd82cd010d))) (q (q (w 0x29fc3bf84ff00c6 0x4c001857b01fa 0x1f6450b4063803e 0x6c423e82410b1e) (w 0x18c407985db1516 0x251c53f8a6103c6 0x1b414d80630f72 0x18e00f80130006)) (q (w 0x75c27f8053038d 0x78c1208a4b1412 0x24dc52486310362 0x7c009800300c6) (w 0x18bc2ff802e80a7 0x1a402f8a58805f 0x740c0877b05ae 0x17e49e800314f2)))) (q (q (q (w 0x14c02f80c914fd 0x48a02fc013003e 0x18c40d8877f0482 0x17c52440638006) (w 0x4c00f805300c6 0x14e5908a0a803f 0x17e00f82250025 0x47c633858d080d)) (q (w 0xcfc6bf4063842e 0x2142036c0030c26 0x246c336855b018e 0x2c4437887c114f2) (w 0x1c2c68383f700fe 0x2dc451784330346 0x7ec5978365098a 0x1a40368611017e))) (q (q (w 0x60405c878f029e 0xdec197800304be 0xf6c1c540878282 0x71a043c0870efe) (w 0x31e31884ff031e 0x21c3bf82550369 0x341c03f40878006 0x131448f8acd0346)) (q (w 0x3140fb864106ca 0x1b460f85d5017e 0x262c138877114c2 0x2c840a78a1700d2) (w 0x5cc11580b90f1e 0x2a5c0018a9104be 0x29fc5e6808714fe 0x4f40b1406d810e))))) (q (q (q (q (w 0x217c129813b12d6 0x213c561840f164a 0x31c60f801b14c2 0x1dfc4c5843304aa) (w 0x1b431880630362 0x2c8450b82710ee2 0x97c0438a91077a 0x17c009801f0006)) (q (w 0x1dfc12a829e80bf 0x17c52888591492 0x7e0098003003e 0x17e00f80850025) (w 0x482031c1230efd 0x1b6019809d0382 0x16f203fc10d1799 0x12dc3208b2f072a))) (q (q (w 0x20dc39b8534810f 0x17459e884b0c9e 0x212437888b911a6 0x45c07b828300ca) (w 0x8fc1d785d706ba 0x2a445458a610cb6 0x186402884030f82 0x1dfc34e80871af2)) (q (w 0xef4001878f0ef6 0x16841bd83090416 0x2f346f3806300fe 0x21c05f811c80a3) (w 0xc086877f07ba 0xc94028806309a2 0x34036405d80a2 0x1446f3805d14fe)))) (q (q (q (w 0x48202ecae500a3 0x346f380330366 0x17c028805d127a 0x1ea028c013003e) (w 0x379c00f405d853a 0x1f041a2405f8026 0x2a443dc8a9500aa 0xa6a031c4d10006)) (q (w 0x1b653b87b900aa 0x7d447782610535 0x1b413883430f72 0x15417e406d80c6) (w 0x1b43dc829b0efe 0x2982036c05d0f82 0x4343c7826701f6 0x2f341a1865b0d4a))) (q (q (w 0x176689805d077a 0x93c0c7874916b1 0x18c43bf8145013a 0x17453f800d00aa) (w 0x17c031806d1516 0x4e009801f00a2 0x1fec759882d04b9 0x624065848105ba)) (q (w 0x8fc11682831a8e 0xd200fc0710786 0x34c34440518026 0x22843a088d30fb6) (w 0x105c04b85cf02da 0x642b780f30ece 0x1ac425380b280bb 0x18e09c846480bf)))))))) (q (q (q (q (q (q (w 0x1b602880130409 0x2f32031c063142d 0x1b4168407b80da 0xc3a036c07b00a2) (w 0x8f4032407b8042 0x4c02340658786 0x14403680478c96 0x2942043c7b900ff)) (q (w 0x21c5488a7100c6 0x18e02880030026 0x11e3dc804700a1 0x262c09382cd01c1) (w 0xc54884650266 0x21c4440848a812f 0x1740c48a9d0ff6 0x60400f807100ca))) (q (q (w 0x11942e88137012e 0x29c45288c730ede 0x11c5488a39152e 0x3ac0ff83bf00c6) (w 0x1b402880030026 0x69c32c401f881a 0x11e11081250bfe 0x17653085c3045d)) (q (w 0x65c2b482df0cd9 0x85c31c8b4f1586 0x2174154898b104e 0x11c48f8c9100de) (w 0xa740c0827103ca 0xd0c1d4805d0efe 0x14452880031522 0x7c1018087128e)))) (q (q (q (w 0x251c689806d0026 0x7e028801f010e 0x9c410481390451 0x21402840478686) (w 0x48c3c0405d803e 0x6b201cc6d30072 0x9437d866d11b2 0x2a2c13881f501ea)) (q (w 0x2a4454b8a71142e 0xc00980390f72 0x105c00f806d00a2 0x2a2a012c05d00fe) (w 0x298407c804f1bce 0x943dc8a91142e 0x1fc028801f0006 0x15dc241402580ba))) (q (q (w 0x8c243886b0f86 0x19ac37c879b037e 0x20b446588090af2 0xb4c0d588471092) (w 0x1a74545865b047e 0x3ac0ff877b1bce 0x13442c38b21128e 0x28e447484170ec2)) (q (w 0x8e0018a910ede 0x2a2c0ce85c71a39 0x8c53080f91bce 0x941bd808714e2) (w 0x1fc20b805d11d2 0x1b40288013003e 0x7c043896a803f 0x860108a74803f))))) (q (q (q (q (w 0x1b2011c7c10321 0x79a012c01f0c06 0x58a01cc639089a 0x13e10f8125012a) (w 0x73435180670305 0x5d4545865b08fa 0x294427e8a17059a 0x28e40018a9118e6)) (q (w 0x298420785c701e6 0x1fc0098a71004a 0x6ca02ec051010e 0x7c0b9805d1bce) (w 0xe202ec06d00a2 0x49c099898b0426 0x2a2c6f38a51019a 0x174023819d142e))) (q (q (w 0x3cc2e3840f077e 0x2984036807f003e 0xc548876f004a 0x4c0438a7100a2) (w 0x294401e8a8a8073 0x1e40938169054a 0x8740018a91053a 0x153c5a7403d928e)) (q (w 0xd0c15d805f190a 0x170c0378b21142e 0x13c528891f1922 0xf447481e502d2) (w 0x298401c8947043a 0x1b40438a9114e2 0xc009801f004a 0x173400e401380a2)))) (q (q (q (w 0x4e01d8012803f 0x2982012c27f0739 0x96a01cca51001a 0xba201ec1530296) (w 0xec0e780478026 0xcc418640518182 0x17600982d91602 0x12fc36980df09e1)) (q (w 0x17e00984910186 0x222007c00f0215 0xec0e740638236 0x1a406040658182) (w 0x66414281c880cf 0x16c16c823902f6 0x1a600982b3032a 0x51a036c1e300c9))) (q (q (w 0x128408c81c90b82 0x286c3a683030b3e 0x1b4c02681070a06 0x173400d8a550922) (w 0x19c01080511296 0x2a5455286ab0536 0x4c03680650006 0xa3402e898e80df)) (q (w 0x8403780d90b62 0xa6c028894b00ce 0x1b40328003152a 0x6540ba405d8026) (w 0x1e622381e880df 0x19c032820500b9 0x17403487c480bb 0xf2403280511296)))))) (q (q (q (q (w 0x19e028894b00ba 0x1b407283b11261 0x19c032805d00a2 0xf2403640518026) (w 0x24ea028c05d00a2 0x614028405d83aa 0x5e561801680cf 0x644034c7bb00a1)) (q (w 0x9a4084828a80db 0xe601c8a7080ff 0x1fa031c01300c5 0x1f4025407f8026) (w 0xa1416582b10202 0x7ec725404b8026 0x4c05c818d0346 0x1f4572893c80fb))) (q (q (w 0x1f6033805f00c6 0x392c0d180b910e5 0x17c03e8103005e 0x1dd4028820300c6) (w 0xfc12c407d80ce 0x353a01fc01301b6 0x262c322803f0522 0x1f042ef883b04be)) (q (w 0x9c42bd80030416 0x1e645c7843100e2 0xfe001820f0512 0x50c13a83f90089) (w 0x180c3cc812f0ef6 0x6a41b485470006 0xa440d1815d0026 0xfc081802f1c96)))) (q (q (q (w 0x14402f81e300c6 0x1bc033402f80ce 0x309c028403f8026 0x132017c07d005e) (w 0x19c24886d30342 0xba403340458026 0x17e02888730026 0x68c2e084a1028d)) (q (w 0x38341b083030232 0x7c53f874d0d56 0x13402283d10a06 0x1443cc84910da6) (w 0x1a43c6801300ce 0xbc02f81db00a2 0xc028820f007e 0x7e0288c2500ce))) (w 0x8e403f804b0345 0xa3416c833100b6 0x19c159801300ce 0x5f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,2040039),(2,2072663),(4,819742003801809029),(5,127008962437172),(6,123709488275657),(7,616559127186065401566869880873),(8,626472621581221743710172282921),(9,53),(10,16644833393),(11,68623788864252173429806663429142159398),(12,8322211925),(13,138555177050236),(14,15033172057),(15,125908377059384),(16,136903559970902),(17,15034138737),(18,7010591510958326538280),(19,13208945173718607781929),(20,1013428125940523060),(22,1491011),(23,125908377067560),(24,139103724904663),(25,9187505493130945429652),(26,16644751480),(27,16980385998),(28,1013371494581567560),(29,121),(30,968386083560874137),(31,15369674792),(32,36890498980702100099630855523652477063),(33,574473698252265853157117050920),(35,2039961),(39,123709689143441),(41,1121512865716142134),(42,1139534415212912793),(43,8301994210401048494200),(45,125905154768936),(46,14362001432),(48,1121520012810395744),(50,16644743292),(51,16644874453),(52,15369674849),(54,125909115519189),(57,6789226065278165745716),(58,828749752879423623),(60,76473745600620375934492724),(61,136903559880790),(64,69823915659917227130798121),(65,84121834528808),(69,1117016417075396710),(70,41875347291908033343314801680727457833),(71,828752501658509364),(72,8486204919017993052181),(73,123709689569481),(77,93997819861729392307134505),(79,9335088454570755154102),(80,7047372394819597934644),(81,118210788843673),(82,586846449257846766231025156228),(83,1040455223410761768),(84,9150553418602596302968),(85,127008023109833),(86,1121522766354907177),(87,9961593105315117785094),(88,8377254203427002950516163410845737),(90,8449437545957214429236),(91,17282053248811273806551123588829839368),(92,1121514518138265747),(96,2064508),(103,1130529414310109317),(104,2821349197671293938368482446573210128024338457),(106,123709487751315),(107,86871888822305),(113,16644751446),(114,139104932519988),(115,2109588493153420497723258063470609),(116,1130498624762978356),(118,4280036485001132613657),(119,75566202636138020875944085),(120,2292093043198753985496359578574870),(127,16644841629),(129,1121520016971981000),(130,123709353959584),(132,117107988783156),(134,139102651064521),(135,1139537164663185568),(136,84122639835188),(137,125358553669749),(138,117108257234996),(140,117108525670452),(141,117107988668468),(158,123709488226464),(159,2064632),(164,968374534258720808),(168,626467181415033483927408263320),(170,1121522214786768948),(174,122060220391571),(177,15101182109),(178,14362271799),(179,1139511322648936488),(181,116556286443604),(183,954848893111279751),(184,56498193671619733168523193562125639685),(187,123155906756641),(188,1049462422665494718),(189,8449437548705657290792),(190,702645112270397461),(192,126457259827241),(194,2031741),(197,9298285039515193737372),(198,968391031631585332),(200,15034138720),(202,136901613223976),(209,9798992004),(210,123155504037921),(215,8191196629828961018006),(216,1035949974515941566),(217,75264044999728705295286392),(220,76473745578102379408687260),(225,1116978479696379937),(226,472950223541218124266982146088),(229,139103322169494),(232,101167284551734),(233,1117015317564457080),(236,981897982155620454),(237,3800421132487614603289),(239,136904567087144),(240,5699575001764994931365388862275604),(241,16711983144),(242,16711950555),(244,9335174023513229443124),(246,1130504672009945140),(247,15034122324),(254,846777896961876020),(257,117655797940248),(258,16980582614),(259,118211392823431),(263,15436062822),(268,732920955156384628131424968742),(269,138552828133500),(280,1139547059529613432),(281,1139548159980568748),(282,1121500773102043188),(284,1031427681042202664),(290,13134568225872584286281),(291,16644243480),(292,10773348927599370608644),(293,95118829191208),(295,137455665397966),(296,90718635196456),(299,963886880704634934),(305,217903138654158776682537992212),(306,139100905914420),(309,1121499673590276148),(314,105015575683230),(315,7859141735599918260276),(316,136901614051380),(317,69121965406459675224003245069211983910),(318,76473819184913245789143092),(319,100617059360808),(320,105015642783903),(322,100616522227752),(323,127005875298344),(325,828760198978109492),(326,136901614297140),(327,1139536614906912820),(329,138003609215111),(330,1035923583015108649),(331,12819202207),(332,5132068656566829313473156024082457),(333,138555176222816),(346,123709488251078),(348,128108474212392),(351,255046176052530008154142220296),(352,101715093651496),(353,693273021577906738172690423833),(357,101717106917416),(363,1049465172316979241),(364,12282388532),(368,7584014421),(372,16711360564),(373,68010010345087378566348934),(374,16644833376),(375,139103724904655),(379,101716839276596),(383,8412152194057900466201),(387,8449622213886123122823),(393,139100906020916),(394,8264789916149677891593),(396,117661972267095),(402,138555176132704),(403,16644735060),(408,8449568153646620778548),(412,97318457409577),(423,846777897297674292),(425,968391031027605556),(428,828762948495392820),(429,68912350773723970624888857),(434,14430118095),(437,1121500773101920308),(439,8449437548707335872564),(441,8449437545957482864692),(444,1126036811410030798),(446,139102583947348),(449,11437260579666835849238),(459,1139532763529199668),(482,76472749273756420342448180),(485,13208364209366676987945),(486,16711606324),(553,139104194666711),(560,123159530315860),(612,16643711061),(613,8120885333),(618,12819292332),(620,1835133),(640,16643981399),(659,1121506268646277172),(708,131406069620886),(756,1139548160047677613),(758,123708548309137),(783,968375087236694163),(814,1396146123605008409),(816,15436906723),(903,84628054391824971097907220),(996,1787965337157812228),(1011,3514641),(1013,1751958533056086060),(1022,3514649),(1035,6715317487940734992405),(1041,9150287705672744869909),(1046,3481897),(1053,217894373905014535678849130504),(1067,1126026365982359730),(1079,5829873772402676318229),(1081,10201571352),(1089,3514697),(1130,3481959),(1140,15099961385),(1226,99135643833552435346219033),(1235,15301845092),(1311,684615319523917848),(1348,76472860125371943567671449),(1356,693273021504043183640481521672),(1372,3416421),(1377,3383607),(1378,2547993),(1382,15973728467),(1383,2810137),(1388,118211594150041),(1394,10201341976),(1408,828762948696793238),(1409,3416405),(1418,118210990170247),(1444,3383655),(1452,123709488251030),(1464,16980492510),(1492,125351372595241),(1507,17281748935912820717348933904443293704),(1510,2064481),(1545,1126024165952250003),(1554,12214837302),(1555,14362320982),(1557,138553498411104),(1563,18777130473263230519975806581998821396),(1564,89464347903039054343880729),(1569,812122821762932697843678519313),(1575,9150553435095270719608),(1578,136904567234744),(1591,107601666485341776270606372),(1593,963880278937100359),(1597,812122821762932697843544236040),(1608,9664077865),(1643,16980361406),(1653,139102650876063),(1655,887310291930628229),(1659,19275591001394948599104235046479011860),(1663,886400735277397602011667947561),(1667,16040902799),(1681,693273021504043192437245681669),(1707,2031713),(1718,8412674679794329354372),(1723,67103316034419602213765266),(1724,139103657771214),(1730,1785005566613209172068741805162504),(1737,14698602694),(1777,1117009261793714201),(1779,16711983305),(1799,138552693104724),(1841,84628054252198538839769108),(1871,139103322169534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753180 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2c040ad836b0345 0x4c14682d9089a 0xa3416c800e808b 0x4c1e6400f8026) (w 0x7e00f80670097 0xfc47483b1141d 0x1b201fc069003e 0xb64198800f11d2)) (q (w 0xfc017801f074e 0x10a007c01300ce 0x76200fc1a30106 0x2ac04084bd1b26) (w 0xec551402f9526 0x10e0078a60807f 0x355c00982e9128d 0x33ac3228078809b))) (q (q (w 0x1c4138883b1316 0x2a4410583b303c6 0x379c52885d70006 0x298400c8021154a) (w 0x285c3dd8013001e 0x1363e08d57009a 0x19141038293049d 0x6600c802080a3)) (q (w 0xa2a010c15d0345 0x4c08c405f8026 0x19e009810880c7 0x46a034c0130221) (w 0x4c16c406d8026 0x1e600982f680df 0x92203ec0130625 0x4c1a7407f8026)))) (q (q (q (w 0x20e00982348103 0x9aa039c01300e5 0x4c1a940858026 0x2260098264810f) (w 0x7b204ac01306b1 0x4c13b40978026 0x2ae00981fc813b 0xdca059c01306dd)) (q (w 0x4c13e40bf8026 0x31600983968187 0xa3a063c0130789 0x4c0f440c98026) (w 0x33600980e48197 0x2a069c01305fd 0x4c293400b8026 0x36e009835a81b3))) (q (q (w 0x9e206fc0130519 0x4c08a40e18026 0x3ae009815481cb 0x16a079c0130329) (w 0x4c160405b8026 0x3de009825081eb 0x92a07cc0130595 0x4c04740fb8026)) (q (w 0x3f60098238811f 0x59a080c01302f5 0x4c0a441078026 0x28600980a08213) (w 0x2d2074c01301d1 0x4c0c640b58026 0x4e00980288217 0x23c15c8307003d))))) (q (q (q (q (w 0x2a8a00fc05b01ea 0xa601d8947008e 0x5a047c0eb05d9 0x29fa00bc2710ee2) (w 0x128400b40eb809a 0x62409387f50b7a 0x25ac0be81ff1b0a 0x5e13883b302e6)) (q (w 0x7ac109883b1315 0x9c400b8163027a 0x60403884330bb6 0xe9c0d88a511522) (w 0x18c46f3800303c6 0xa401d8aa30efe 0x5e0078a6101d6 0x78c6f381db14a1))) (q (q (w 0x132c55180031522 0xa4530801714e2 0xec50c4017801e 0x5e00b8a1681d7) (w 0x294a088c0f30efd 0x2a9a06cc93701b2 0x4ac54c41158536 0x86c00c8230822f)) (q (w 0x1741dd8a728233 0x2524053801e8237 0xbb402e803b14a6 0x1ee408a401f809a) (w 0x5cc00b800f02a2 0xec52980a7009a 0x38c00f804d05da 0x29e01d8500803f)))) (q (q (q (w 0x1a4054401f803e 0x4fc31881cb018e 0x16c4a480f500d3 0xec539804d05da) (w 0x4543dc8016818f 0x13401d82ed0c12 0x98c0f08e62823b 0x324219898d0262)) (q (w 0x25b40e1813f19ae 0x5cc00783271046 0x31c6f1811d023f 0xbb401d8a730c62) (w 0x29c00f800f009a 0x46c0348948803f 0xe9c02d804d05da 0x7c1d9801f076a))) (q (q (w 0x2d200fc1e3014e 0x43c06280a9031e 0x4fc31880c90396 0x22c02682ed0d02) (w 0x38c02682ed0076 0xec01a4069848e 0x1a605380688117 0xbc3408151027d)) (q (w 0x1a40b9803b14a6 0x3c02682ed003e 0xedc07f811e805f 0x1a400f802f1bc6) (w 0x134176803b0c62 0x11c017c08b001e 0x3c46f38a4880d3 0x9c400b832f0876)))))) (q (q (q (q (q (w 0x7c017800314f2 0x134034893d0262 0xaa403a831480d3 0x2c405a88270346) (w 0x1d243a8832f0762 0x28c56c8a490942 0x9c404780e10172 0xbc0018a790d56)) (q (w 0x2614322801f002e 0xba03ac04d00d2 0x2bc04c408b9bce 0x129423c87e10fca) (w 0x2ec63d87c9017a 0x246c691855b1886 0xcbc355801d034a 0x30aa047c93d00e2))) (q (q (w 0x23c10881af0196 0x6dc0168127026a 0x261432288830fce 0x20bc3fe811700d2) (w 0x29e413886ab1872 0x5c197802f0006 0x740458a4900e2 0x24f41db800f14b2)) (q (w 0xb600f804d00ea 0xb4078845b178d 0x740458a4900e2 0xc53c86ab04e2) (w 0x1d449e83b7005e 0x7c00b804d065e 0x740dc8c2a803b 0x1914007802f002e)))) (q (q (q (w 0x760268069130a 0xb60db87b9147d 0x88c19c804105d5 0x1814167854706ca) (w 0x32c5b88037021e 0xb413a87b90182 0x379c31880030362 0x13400b801f03ca)) (q (w 0x106017801d008e 0x62c30b80cf0345 0x324028815d052e 0x6c4016804100d3) (w 0x7943188de7008e 0xc00b804d001e 0x3c2016c02f003a 0x5ac4c082710262))) (q (q (w 0xce40524041948a 0x1e8c1b2800900b2 0xaa4167807d1a0e 0x1e3c01b81cb0432) (w 0x45441680cb16e2 0x9c432e87b910a2 0x1dd40018a4d12fe 0x9d4197863111d2)) (q (w 0x1dec34e817900c2 0x7c017801d1bce 0xb40b9804d002e 0x30dc41d886e8013) (w 0x176c0b980d7065e 0x1ccc0f0405980e2 0x262467b81890262 0x1c402c82710122))))) (q (q (q (q (w 0x35c02080090bb6 0x5cc47487750006 0x5e42198061065e 0x740168de70ef6) (w 0x13400b801f005e 0x3c0308069001e 0x5c0f28003009a 0x379c3bd81790c62)) (q (w 0x62004c02f003a 0x814192401d8f72 0xbc004804d003f 0x78c0754009802e) (w 0x11c50c402d8012 0xbe00489310076 0x2401d8de71431 0x2d642c48acc8083))) (q (q (w 0x61c40b812702c6 0x16631881730312 0x32c40a83eb0fd5 0x1ee41718a1b00fe) (w 0xaac0b8846304da 0x2c0c41688651872 0x1643fb87fb0ffa 0x6c419781f30866)) (q (w 0x198c01d86311432 0x13450788e9142a 0x1b0c0078a0b0bb6 0x1045048071002e) (w 0x1a04017802d0012 0x33c0748616805b 0x84c09e402f801e 0x68c01783790316)))) (q (q (q (w 0x5740d88051052e 0xec0648a190206 0x1a0401689790c66 0x1340048a0f001e) (w 0xc075402d8082 0xb6004802d1426 0x95c50c801f002d 0x134004800f005a)) (q (w 0xec0ef8aa28013 0xec08c40178012 0x313c01581c4805b 0x22413f8095073a) (w 0x16c037803b154e 0x2407c810101fa 0x240ef80170f72 0xbe00783268057))) (q (q (w 0x383c007802b06f9 0xb2020c017001e 0xae020802b001e 0x5e01587b9002d) (w 0x17a2015cd5705d9 0x3a7c22584d50112 0xec553878f0056 0x10601f87b90012)) (q (w 0xa0414a80b302dd 0x12c020404d812a 0x1ee406040418012 0x174007831880a3) (w 0x1040c887bb0082 0xbc2658aa280b3 0x22017c04100ba 0x172017c02f0096))))))) (q (q (q (q (q (q (w 0xbc00f8041014e 0x7e02080590c96 0xfc19387b90059 0xb0a017c041001e) (w 0x31cc52885af159e 0x5c1e4876f18aa 0x4cc2e3800901be 0x104538856f003e)) (q (w 0x2c548802f0086 0x334707401f8012 0x3c00f802f0012 0x16400e801e80b3) (w 0x1ca00fc041005e 0x3c04183a1009a 0x37c00b800b00de 0x104538404d8012))) (q (q (w 0x21405f808c80b3 0x262c022844d000e 0xfc06f80430002 0x24005806f00b2) (w 0x1ea000c01f002e 0x1e01780010082 0x2fc066844d0119 0x5840ad81a3010a)) (q (w 0x3c0298981009a 0x5c005806f06f6 0x2401780df003e 0x6000800705c2) (w 0x54c677803d1ad9 0x15ec07280870216 0x1b40d140078002 0x3dc02f400980ce)))) (q (q (q (w 0x26c1c1400b80da 0x16e42db81270942 0xec546400f84e2 0x30c1438856802f) (w 0x68c2c1815f0c3e 0x3e408481070156 0x252200fc00100de 0x5a017c0f301ea)) (q (w 0xec01740178002 0x74c0628752805f 0x25242bd810b0f1e 0x1a04330803b0406) (w 0xf606080050002 0xec10180071291 0x30401e8005005e 0x1f0404f82ec800f))) (q (q (w 0xec00086811546 0x3040038327005a 0x2a8c0a88014800f 0x29cc55381730d02) (w 0xb6032803b000e 0xc6c4b680890531 0xbb474f84530c12 0xc9c0168a531aae)) (q (w 0x1c00b8a7300ca 0x1401d8aa70f1e 0x1e0c2803b154e 0x5e0d180971825) (w 0x3e4037844b0049 0x5e0048016804b 0x135407d81c50101 0xa141d0839d0092))))) (q (q (q (q (w 0x1bc005809d002e 0x7a005c02501f2 0x94071813f0112 0x2c19384c9000e) (w 0x43408661000e 0x1f0401882ec800f 0x29cc0038a93154e 0x2a8c3dc803b1546)) (q (w 0x44401d85010076 0x1c19680e6800f 0x1c00080d28017 0x7e1028bcc802f) (w 0xa400b85a11546 0x13ba00bca7f0076 0x118c25082a118de 0x1ff442f8cff02fe))) (q (q (w 0x214c5618ab911aa 0x197403b827b10a2 0x5cc4c582230876 0x9c4545865b0272) (w 0x96000800703d6 0x324448f806b016d 0x2b1432e402d800e 0x17b44c580250e1e)) (q (w 0x6c3ae8413005a 0x25ac300827103d6 0x2a44082869d0126 0x79406e80630012) (w 0x2a8c02b80030ef6 0x285c01c81650076 0x23a401481731516 0x40038017001a)))) (q (q (q (w 0x24025803e8013 0x24e2004ca6114a2 0x2b2006c327008e 0x1c00080178006) (w 0x24268803f004b 0x36408680508013 0x1184004803b0046 0x180406040238012)) (q (w 0x2401187b90053 0x434541400d801a 0x40698a4914ce 0x7c5414023800e) (w 0x8c2d0803b154e 0x340118005001a 0x1ee401480090f72 0x7e0f780058012))) (q (q (w 0x19840a8878f01dd 0x12c03c8e0f0002 0x7c01981e50efe 0x141938a450006) (w 0x4004800d02e6 0x5c00a8008800b 0x1c000800509a2 0xec3008aa6801b)) (q (w 0xc9c00680090f72 0x1426880248013 0x262c380058012 0x114c01b8715013d) (w 0x4015803b154e 0x2b3446a8026801b 0x10ec32e800f10a2 0x1c138865b0d4a)))))) (q (q (q (q (q (w 0x154008800c801f 0xec551813f0f72 0x2a22006c0070056 0x8cc4a482c90026) (w 0xbbc0448a930532 0xdc4b6871b0a82 0x4fc304878f08a6 0x2a34318800d14a6)) (q (w 0x14000802b0076 0x24da006c03b006a 0x1c5048a4901b6 0x11c00640118002) (w 0x35e405085888027 0xc66b81b916e2 0x34c49840158012 0x5e0038001141e))) (q (q (w 0x400fc0d315c9 0x2c540104023800e 0x29dc0078985002a 0x3e000800314f2) (w 0x1914320817701a1 0x1ee4138829b001e 0x29fc49e8a79065e 0x3400180110046)) (q (w 0x1c2d08013002e 0xf2c3908994801f 0x2ae45a48883048a 0xaa44148827105e) (w 0x29e4197807104e2 0x2ea453b8a7f127a 0x7c0008005000e 0xc0098017001e)))) (q (q (q (w 0x1c00085a1001a 0xe9c1d881d0801f 0x1c0068775001e 0x269a007c00d0096) (w 0x1ac48f40118002 0x1c15f87b9128e 0x3244008820f184a 0xad46bb84a10bda)) (q (w 0xcc0c580d50e92 0x27c16b801b0366 0x11c47487750006 0x1dec3bf80df0c62) (w 0x24003800d001e 0x136400c400f8002 0x46002800f001a 0x340078c270031))) (q (q (w 0x2c48e4013800a 0x1dec0f2869d009e 0x171c09c80ed12ca 0x2a140238271127e) (w 0x3c00c81130006 0x4c00888e9001a 0x2400380050002 0x3c4398018802b)) (q (w 0x5e002800d008e 0x6e4b5804f123d 0x14006800f0039 0x4e4076800b0036) (w 0x1a940f280170b8e 0x3c00c811304e2 0x4c00888e9001a 0x240028007002a))))) (q (w 0x64001820f0002 0x6002800d001e 0x3c00c804b1849 0x28001001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h32 h64 h108 h110 h120 h122 h123 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z790,Z4047,Z790,Z790⟩,Z1496,(R u110 Z2367 110)⟩,⟨⟨Z180,Z3656,Z180,Z180⟩,⟨Z968,Z4138,Z968,Z968⟩,Z1728,Z2594⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,(R u21 Z1140 21),(R u37 Z1885 37),Z2797⟩,⟨⟨Z587,Z3970,Z587,Z587⟩,Z1358,(R u121 Z2102 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z821,Z4081,Z821,Z821⟩,Z1536,Z2389⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,⟨Z1001,Z4159,Z1001,Z1001⟩,Z1765,Z2649⟩,⟨⟨Z508,Z3915,Z508,Z508⟩,Z1188,(R u110 (R u101 Z1933 101) 110),Z2862⟩,⟨⟨(R Z617 u108 108),Z3992,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1391 u123 123),Z2170,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z899,Z4099,Z899,Z899⟩,(R Z1579 u63 63),(R u127 Z2425 127)⟩,⟨⟨Z401,Z3773,Z401,Z401⟩,(R u21 Z1057 21),Z1801,Z2665⟩,⟨⟨Z530,Z3933,Z530,Z530⟩,Z1235,(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨(R u110 Z710 110),(R Z4009 u120 120),(R u110 Z710 110),(R u110 Z710 110)⟩,(R u32 Z1407 32),Z2224,(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨⟨Z151,Z3615,Z151,Z151⟩,⟨Z931,(R Z4120 u120 120),Z931,Z931⟩,(R u64 (R u32 Z1626 32) 64),Z2537⟩,⟨⟨Z463,Z3821,Z463,Z463⟩,(R u21 Z1080 21),Z1843,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z555,Z3951,Z555,Z555⟩,Z1311,Z2046,(R u57 Z2953 57)⟩,⟨⟨Z762,Z4028,Z762,Z762⟩,Z1436,Z2243,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4053,Z795,Z795⟩,Z1510,(R u110 Z2371 110)⟩,⟨⟨Z185,Z3663,Z185,Z185⟩,⟨Z972,Z4143,Z972,Z972⟩,Z1735,Z2618⟩,⟨⟨Z495,Z3875,Z495,Z495⟩,(R u21 Z1144 21),(R u101 Z1891 101),(R Z2803 u120 120)⟩,⟨⟨Z591,Z3974,Z591,Z591⟩,Z1365,Z2132,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4085,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1546,Z2409⟩,⟨⟨Z305,Z3722,Z305,Z305⟩,Z1014,Z1774,Z2653⟩,⟨⟨Z513,Z3920,Z513,Z513⟩,Z1195,(R u110 (R u101 Z1939 101) 110),(R u64 Z2874 64)⟩,⟨⟨Z622,Z3996,Z622,Z622⟩,(R u32 Z1395 32),Z2191,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,Z4105,Z908,Z908⟩,Z1596,Z2430⟩,⟨⟨(R u1 Z408 1),Z3778,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1062 85),Z1811,Z2676⟩,⟨⟨Z539,Z3937,Z539,Z539⟩,(R u57 Z1248 57),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z725,Z4013,Z725,Z725⟩,(R u32 Z1411 32),Z2228,Z3321⟩⟩,⟨⟨⟨Z157,Z3620,Z157,Z157⟩,⟨Z936,Z4125,Z936,Z936⟩,(R u37 (R u1 Z1672 1) 37),Z2562⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,(R u85 Z1103 85),Z1854,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z559,Z3955,Z559,Z559⟩,Z1315,(R Z2060 u120 120),(R u57 Z3001 57)⟩,⟨⟨Z776,Z4032,Z776,Z776⟩,(R Z1445 u96 96),(R Z2299 u46 46),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,Z4057,Z805,Z805⟩,(R u32 Z1514 32),(R u110 Z2375 110)⟩,⟨⟨Z258,Z3674,Z258,Z258⟩,⟨Z983,(R Z4150 u120 120),Z983,Z983⟩,Z1752,Z2630⟩,⟨⟨Z499,Z3895,Z499,Z499⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),(R Z2830 u63 63)⟩,⟨⟨Z602,Z3981,Z602,Z602⟩,Z1370,(R Z2140 u46 46),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3515,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4089,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1552 u96 96),(R u127 Z2414 127)⟩,⟨⟨Z333,Z3754,Z333,Z333⟩,Z1037,Z1787,Z2657⟩,⟨⟨Z518,Z3924,Z518,Z518⟩,Z1201,(R u37 Z1959 37),(R u57 Z2917 57)⟩,⟨⟨Z660,Z4000,Z660,Z660⟩,(R u32 Z1399 32),Z2195,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,(R Z4110 u120 120),Z923,Z923⟩,(R Z1600 u96 96),(R u110 Z2463 110)⟩,⟨⟨(R u65 Z434 65),Z3784,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1068 85),Z1818,Z2683⟩,⟨⟨Z544,Z3942,Z544,Z544⟩,(R u121 Z1268 121),Z2016,(R u121 Z2944 121)⟩,⟨⟨Z741,Z4020,Z741,Z741⟩,Z1422,Z2232,Z3327⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨Z945,(R Z4129 u120 120),Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),Z2579⟩,⟨⟨Z474,Z3841,Z474,Z474⟩,(R u85 Z1109 85),(R Z1868 u108 108),Z2753⟩,⟨⟨Z564,Z3961,Z564,Z564⟩,(R Z1336 u122 122),(R u57 Z2070 57),(R u57 Z3014 57)⟩,⟨⟨(R u32 Z780 32),Z4038,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u21 Z1462 21),(R u101 Z2320 101),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z812,Z4062,Z812,Z812⟩,Z1520,Z2382⟩,⟨⟨(R Z272 u5 5),Z3708,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z989,(R Z4155 u120 120),Z989,Z989⟩,Z1758,(R Z2645 u123 123)⟩,⟨⟨Z504,Z3906,Z504,Z504⟩,(R u85 Z1169 85),(R u37 Z1911 37),Z2851⟩,⟨⟨(R Z613 u108 108),Z3985,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1379,(R u110 Z2148 110),Z3158⟩⟩,⟨⟨⟨Z87,Z3524,Z87,Z87⟩,⟨Z894,(R Z4095 u120 120),Z894,Z894⟩,(R u32 Z1558 32),(R u127 Z2418 127)⟩,⟨⟨Z377,Z3759,Z377,Z377⟩,(R u21 Z1044 21),Z1797,Z2661⟩,⟨⟨Z522,Z3929,Z522,Z522⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z1970 37),(R u57 Z2922 57)⟩,⟨⟨Z677,Z4004,Z677,Z677⟩,Z1403,(R (R Z2219 u108 108) u123 123),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨⟨Z141,Z3601,Z141,Z141⟩,⟨Z927,Z4115,Z927,Z927⟩,(R u64 (R u32 Z1615 32) 64),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u65 Z450 65),Z3792,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1076,Z1839,Z2693⟩,⟨⟨Z548,Z3947,Z548,Z548⟩,Z1282,Z2029,(R u57 Z2949 57)⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1429,Z2237,Z3337⟩⟩,⟨⟨⟨Z175,Z3647,Z175,Z175⟩,⟨Z956,Z4134,Z956,Z956⟩,Z1723,(R Z2589 u122 122)⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,Z1129,(R u37 Z1875 37),Z2770⟩,⟨⟨Z570,Z3965,Z570,Z570⟩,(R Z1340 u122 122),(R u57 Z2083 57),Z3076⟩,⟨⟨Z786,Z4042,Z786,Z786⟩,(R u85 Z1482 85),(R u110 Z2361 110),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z791 32),Z4048,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1500,(R u110 Z2368 110)⟩,⟨⟨Z181,Z3658,Z181,Z181⟩,⟨Z969,Z4139,Z969,Z969⟩,Z1729,Z2604⟩,⟨⟨Z489,Z3868,Z489,Z489⟩,(R u21 Z1141 21),(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨Z588,Z3971,Z588,Z588⟩,Z1362,(R u121 Z2106 121),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z824 u96 96),Z4082,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1543,Z2395⟩,⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1010,(R Z4162 u120 120),Z1010,Z1010⟩,Z1770,Z2650⟩,⟨⟨Z510,Z3916,Z510,Z510⟩,Z1189,(R u101 Z1934 101),Z2863⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,(R Z1392 u123 123),Z2172,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z901,Z4100,Z901,Z901⟩,Z1591,Z2426⟩,⟨⟨Z402,Z3774,Z402,Z402⟩,(R u21 (R Z1059 u5 5) 21),Z1808,Z2666⟩,⟨⟨Z531,Z3934,Z531,Z531⟩,(R u57 Z1239 57),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨⟨(R u110 Z713 110),(R Z4010 u120 120),(R u110 Z713 110),(R u110 Z713 110)⟩,Z1408,Z2225,Z3317⟩⟩,⟨⟨⟨Z154,Z3616,Z154,Z154⟩,⟨Z932,Z4121,Z932,Z932⟩,(R u32 Z1627 32),Z2541⟩,⟨⟨Z465,Z3823,Z465,Z465⟩,(R u21 Z1081 21),Z1844,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z556,Z3952,Z556,Z556⟩,Z1312,Z2048,(R u57 Z2954 57)⟩,⟨⟨Z772,Z4029,Z772,Z772⟩,Z1440,Z2276,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z796 32),Z4054,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u32 Z1511 32),(R u110 Z2372 110)⟩,⟨⟨Z186,Z3665,Z186,Z186⟩,⟨Z980,(R Z4144 u120 120),Z980,Z980⟩,Z1737,Z2619⟩,⟨⟨Z496,Z3876,Z496,Z496⟩,Z1154,(R u101 Z1894 101),Z2806⟩,⟨⟨Z592,(R Z3977 u120 120),Z592,Z592⟩,Z1366,Z2133,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4086,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1547 u96 96),(R u127 Z2411 127)⟩,⟨⟨Z308,Z3724,Z308,Z308⟩,Z1015,Z1775,Z2654⟩,⟨⟨Z515,Z3921,Z515,Z515⟩,(R u32 Z1197 32),(R u110 (R u101 Z1940 101) 110),Z2882⟩,⟨⟨(R Z644 u5 5),Z3997,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1396,Z2192,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z4106,Z920,Z920⟩,(R u127 Z1597 127),Z2435⟩,⟨⟨(R u1 Z414 1),Z3780,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1064 85),Z1813,Z2677⟩,⟨⟨Z541,Z3938,Z541,Z541⟩,(R u57 Z1251 57),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z730,Z4014,Z730,Z730⟩,(R u32 Z1412 32),Z2229,Z3322⟩⟩,⟨⟨⟨Z158,Z3632,Z158,Z158⟩,⟨Z941,Z4126,Z941,Z941⟩,(R u37 (R u1 Z1677 1) 37),Z2563⟩,⟨⟨Z471,Z3833,Z471,Z471⟩,(R u85 Z1104 85),Z1860,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z560,(R Z3957 u120 120),Z560,Z560⟩,Z1317,(R Z2061 u120 120),(R u57 Z3002 57)⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,Z1447,(R u110 (R u101 Z2304 101) 110),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z807,Z4058,Z807,Z807⟩,(R u32 Z1516 32),(R u110 Z2377 110)⟩,⟨⟨Z261,Z3690,Z261,Z261⟩,⟨Z984,Z4151,Z984,Z984⟩,Z1753,(R Z2641 u123 123)⟩,⟨⟨Z500,Z3901,Z500,Z500⟩,(R u85 Z1166 85),Z1905,(R Z2832 u63 63)⟩,⟨⟨Z603,Z3982,Z603,Z603⟩,Z1372,Z2141,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4090,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1553,Z2415⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,Z1039,Z1788,Z2658⟩,⟨⟨Z519,Z3926,Z519,Z519⟩,(R u32 Z1202 32),(R u37 Z1960 37),(R u57 Z2918 57)⟩,⟨⟨(R Z668 u69 69),Z4001,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1400 32),Z2196,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z4111,Z924,Z924⟩,(R u32 Z1609 32),(R u110 Z2465 110)⟩,⟨⟨(R u65 Z437 65),Z3786,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1069 85),Z1819,Z2687⟩,⟨⟨Z545,Z3943,Z545,Z545⟩,(R u121 Z1271 121),Z2017,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z745,Z4021,Z745,Z745⟩,Z1423,Z2233,Z3328⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z946,Z4130,Z946,Z946⟩,(R u101 (R u65 Z1703 65) 101),Z2580⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,(R u85 Z1111 85),(R Z1869 u108 108),Z2764⟩,⟨⟨Z565,Z3962,Z565,Z565⟩,(R Z1337 u122 122),(R u57 Z2074 57),(R u57 Z3015 57)⟩,⟨⟨(R u32 Z783 32),Z4039,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u21 Z1467 21),(R u110 Z2356 110),Z3424⟩⟩⟩,⟨⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨Z814,Z4063,Z814,Z814⟩,Z1525,Z2383⟩,⟨⟨Z284,Z3710,Z284,Z284⟩,⟨Z990,Z4156,Z990,Z990⟩,Z1760,(R Z2646 u123 123)⟩,⟨⟨Z505,Z3909,Z505,Z505⟩,(R u85 Z1170 85),(R u37 Z1912 37),(R u127 Z2852 127)⟩,⟨⟨(R Z614 u108 108),Z3986,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1384,Z2152,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,(R Z4096 u120 120),Z896,Z896⟩,(R u32 Z1559 32),(R u127 Z2420 127)⟩,⟨⟨Z378,Z3761,Z378,Z378⟩,(R u21 Z1046 21),Z1798,Z2662⟩,⟨⟨Z524,Z3930,Z524,Z524⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨⟨(R Z694 u46 46),Z4006,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1404,(R (R Z2220 u108 108) u123 123),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨Z148,Z3608,Z148,Z148⟩,⟨Z928,Z4116,Z928,Z928⟩,(R u64 (R u32 Z1616 32) 64),(R u57 Z2490 57)⟩,⟨⟨Z455,Z3810,Z455,Z455⟩,(R u21 Z1077 21),Z1840,(R Z2695 u120 120)⟩,⟨⟨Z550,Z3948,Z550,Z550⟩,Z1288,Z2030,(R u57 Z2950 57)⟩,⟨⟨Z753,Z4025,Z753,Z753⟩,Z1430,Z2238,Z3339⟩⟩,⟨⟨⟨Z176,Z3651,Z176,Z176⟩,⟨Z957,Z4135,Z957,Z957⟩,Z1724,(R Z2591 u122 122)⟩,⟨⟨Z479,Z3862,Z479,Z479⟩,(R u21 Z1130 21),(R u37 Z1876 37),Z2771⟩,⟨⟨Z580,Z3967,Z580,Z580⟩,Z1341,(R u121 Z2093 121),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u32 Z787 32),Z4043,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u85 Z1484 85),(R u110 Z2362 110),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3452,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u32 Z793 32),Z4051,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u32 Z1501 32),(R u110 Z2369 110)⟩,⟨⟨Z182,Z3660,Z182,Z182⟩,⟨Z970,Z4141,Z970,Z970⟩,Z1732,Z2615⟩,⟨⟨Z491,Z3872,Z491,Z491⟩,(R u21 Z1142 21),(R u101 Z1889 101),(R Z2800 u120 120)⟩,⟨⟨Z589,Z3972,Z589,Z589⟩,Z1363,Z2112,Z3105⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z830,Z4083,Z830,Z830⟩,Z1544,Z2400⟩,⟨⟨(R Z298 u69 69),Z3718,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1011,(R Z4163 u120 120),Z1011,Z1011⟩,Z1771,Z2651⟩,⟨⟨Z511,Z3918,Z511,Z511⟩,(R u32 Z1193 32),(R u110 (R u101 Z1936 101) 110),(R u64 Z2867 64)⟩,⟨⟨Z619,Z3994,Z619,Z619⟩,(R Z1393 u123 123),Z2179,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z903,Z4103,Z903,Z903⟩,(R u127 Z1592 127),(R u127 Z2427 127)⟩,⟨⟨Z405,Z3775,Z405,Z405⟩,(R u85 Z1060 85),Z1809,Z2667⟩,⟨⟨Z532,Z3935,Z532,Z532⟩,(R u57 Z1242 57),(R u101 Z1995 101),(R u57 Z2929 57)⟩,⟨⟨Z718,Z4011,Z718,Z718⟩,Z1409,Z2226,Z3318⟩⟩,⟨⟨⟨Z155,Z3618,Z155,Z155⟩,⟨Z933,Z4122,Z933,Z933⟩,Z1659,Z2551⟩,⟨⟨Z466,Z3825,Z466,Z466⟩,(R u21 Z1082 21),Z1847,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z557,Z3953,Z557,Z557⟩,Z1313,Z2052,(R u57 Z2955 57)⟩,⟨⟨Z773,(R Z4030 u120 120),Z773,Z773⟩,(R Z1441 u96 96),(R u37 Z2290 37),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z797 32),Z4055,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u32 Z1512 32),(R u110 Z2373 110)⟩,⟨⟨Z187,Z3668,Z187,Z187⟩,⟨Z981,Z4145,Z981,Z981⟩,Z1749,Z2623⟩,⟨⟨Z497,Z3878,Z497,Z497⟩,(R u85 Z1156 85),(R u101 Z1895 101),Z2813⟩,⟨⟨Z594,Z3978,Z594,Z594⟩,Z1367,(R Z2138 u46 46),(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4087,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1549 u96 96),Z2412⟩,⟨⟨Z309,Z3733,Z309,Z309⟩,Z1035,Z1782,Z2655⟩,⟨⟨Z516,Z3922,Z516,Z516⟩,(R u32 Z1199 32),(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨Z645,Z3998,Z645,Z645⟩,Z1397,Z2193,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z4107,Z921,Z921⟩,(R u127 Z1598 127),(R u64 Z2443 64)⟩,⟨⟨(R u1 Z421 1),Z3782,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1065 85),Z1814,Z2681⟩,⟨⟨Z542,Z3940,Z542,Z542⟩,Z1256,Z2009,(R u121 Z2942 121)⟩,⟨⟨Z736,Z4017,Z736,Z736⟩,(R u32 Z1413 32),Z2230,Z3323⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,⟨Z943,Z4127,Z943,Z943⟩,(R u37 (R u1 Z1678 1) 37),Z2565⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,(R u85 Z1106 85),(R Z1865 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z561,Z3958,Z561,Z561⟩,Z1325,Z2064,(R u57 Z3003 57)⟩,⟨⟨Z778,Z4036,Z778,Z778⟩,(R u21 Z1449 21),(R u110 (R u101 Z2307 101) 110),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z4059,Z808,Z808⟩,Z1517,(R u110 Z2379 110)⟩,⟨⟨Z262,Z3696,Z262,Z262⟩,⟨Z985,Z4152,Z985,Z985⟩,Z1754,(R Z2642 u123 123)⟩,⟨⟨Z501,Z3902,Z501,Z501⟩,(R u85 Z1167 85),(R u37 Z1906 37),(R u127 Z2849 127)⟩,⟨⟨Z608,Z3983,Z608,Z608⟩,Z1373,(R Z2142 u46 46),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4092,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u32 Z1554 32),(R u127 Z2416 127)⟩,⟨⟨Z344,Z3757,Z344,Z344⟩,Z1040,Z1791,Z2659⟩,⟨⟨Z520,Z3927,Z520,Z520⟩,Z1214,(R u37 Z1961 37),(R u57 Z2920 57)⟩,⟨⟨(R Z669 u69 69),Z4002,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1401 32),Z2209,(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,Z4112,Z925,Z925⟩,(R u64 (R u32 Z1610 32) 64),Z2470⟩,⟨⟨(R u65 Z441 65),Z3789,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1073 85),Z1822,Z2688⟩,⟨⟨Z546,Z3944,Z546,Z546⟩,(R u121 Z1274 121),Z2022,(R u57 Z2947 57)⟩,⟨⟨Z747,Z4022,Z747,Z747⟩,Z1424,Z2234,Z3331⟩⟩,⟨⟨⟨Z172,Z3644,Z172,Z172⟩,⟨Z954,Z4131,Z954,Z954⟩,(R u101 (R u65 Z1704 65) 101),Z2583⟩,⟨⟨Z476,Z3858,Z476,Z476⟩,(R u85 Z1112 85),(R Z1870 u108 108),Z2765⟩,⟨⟨Z566,Z3963,Z566,Z566⟩,(R Z1338 u122 122),(R u57 Z2076 57),Z3052⟩,⟨⟨Z784,Z4040,Z784,Z784⟩,Z1470,(R u110 Z2358 110),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z816,Z4079,Z816,Z816⟩,Z1532,Z2386⟩,⟨⟨Z285,Z3712,Z285,Z285⟩,⟨Z992,Z4157,Z992,Z992⟩,Z1761,Z2647⟩,⟨⟨Z506,Z3910,Z506,Z506⟩,(R u85 Z1171 85),(R Z1931 u46 46),(R Z2855 u120 120)⟩,⟨⟨(R Z615 u108 108),Z3990,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1389 u123 123),(R u110 Z2161 110),(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z897,Z4097,Z897,Z897⟩,(R u32 Z1561 32),Z2421⟩,⟨⟨Z379,Z3762,Z379,Z379⟩,(R u21 Z1048 21),Z1799,Z2663⟩,⟨⟨Z525,Z3931,Z525,Z525⟩,(R (R Z1233 u96 96) u120 120),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨(R Z695 u46 46),Z4007,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u32 Z1405 32),(R (R Z2221 u108 108) u123 123),(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨⟨Z149,Z3613,Z149,Z149⟩,⟨Z929,Z4117,Z929,Z929⟩,(R u64 (R u32 Z1621 32) 64),Z2511⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,(R u21 Z1078 21),Z1841,(R Z2696 u120 120)⟩,⟨⟨Z551,Z3949,Z551,Z551⟩,Z1309,Z2035,(R u57 Z2951 57)⟩,⟨⟨Z756,Z4026,Z756,Z756⟩,Z1434,Z2239,Z3341⟩⟩,⟨⟨⟨Z177,Z3652,Z177,Z177⟩,⟨Z962,Z4136,Z962,Z962⟩,Z1726,(R Z2592 u122 122)⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,(R u21 Z1131 21),(R u37 Z1879 37),Z2777⟩,⟨⟨Z583,Z3968,Z583,Z583⟩,Z1353,(R u121 Z2096 121),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z788,Z4044,Z788,Z788⟩,(R u85 Z1487 85),(R u110 Z2365 110),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z794 32),Z4052,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u32 Z1503 32),(R u110 Z2370 110)⟩,⟨⟨Z183,Z3661,Z183,Z183⟩,⟨Z971,Z4142,Z971,Z971⟩,Z1734,Z2616⟩,⟨⟨Z492,Z3874,Z492,Z492⟩,(R u21 Z1143 21),(R u101 Z1890 101),(R Z2802 u120 120)⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,Z1364,Z2117,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4084,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1545,(R Z2406 u63 63)⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨Z1013,Z4165,Z1013,Z1013⟩,Z1773,Z2652⟩,⟨⟨Z512,Z3919,Z512,Z512⟩,Z1194,(R u101 Z1937 101),(R u64 Z2873 64)⟩,⟨⟨Z621,Z3995,Z621,Z621⟩,Z1394,Z2188,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,Z4104,Z906,Z906⟩,(R u127 Z1595 127),(R u127 Z2428 127)⟩,⟨⟨Z406,Z3776,Z406,Z406⟩,(R u85 Z1061 85),Z1810,Z2675⟩,⟨⟨Z533,(R Z3936 u120 120),Z533,Z533⟩,(R u57 Z1245 57),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z724,Z4012,Z724,Z724⟩,Z1410,Z2227,Z3319⟩⟩,⟨⟨⟨Z156,Z3619,Z156,Z156⟩,⟨Z934,Z4124,Z934,Z934⟩,(R u37 (R u1 Z1666 1) 37),Z2560⟩,⟨⟨Z469,Z3829,Z469,Z469⟩,(R u21 Z1083 21),Z1850,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z558,Z3954,Z558,Z558⟩,Z1314,Z2055,(R u57 Z2956 57)⟩,⟨⟨Z775,Z4031,Z775,Z775⟩,(R Z1442 u96 96),(R u37 Z2296 37),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,Z4056,Z804,Z804⟩,(R u32 Z1513 32),(R u110 Z2374 110)⟩,⟨⟨Z190,Z3670,Z190,Z190⟩,⟨Z982,Z4146,Z982,Z982⟩,Z1750,Z2626⟩,⟨⟨Z498,Z3881,Z498,Z498⟩,(R u85 Z1157 85),(R u101 Z1898 101),(R Z2827 u63 63)⟩,⟨⟨Z597,Z3979,Z597,Z597⟩,Z1368,(R Z2139 u46 46),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3514,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4088,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1550 u96 96),Z2413⟩,⟨⟨(R Z326 u5 5),Z3752,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1036,Z1785,Z2656⟩,⟨⟨Z517,Z3923,Z517,Z517⟩,(R u32 Z1200 32),Z1958,(R u57 Z2916 57)⟩,⟨⟨Z647,Z3999,Z647,Z647⟩,Z1398,Z2194,(R u127 (R Z3263 u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,Z4108,Z922,Z922⟩,(R u127 Z1599 127),(R Z2457 u46 46)⟩,⟨⟨Z429,Z3783,Z429,Z429⟩,(R u85 Z1066 85),Z1817,Z2682⟩,⟨⟨Z543,Z3941,Z543,Z543⟩,(R u121 Z1265 121),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z737,Z4018,Z737,Z737⟩,Z1414,Z2231,Z3325⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨Z944,Z4128,Z944,Z944⟩,(R u101 (R u65 Z1692 65) 101),Z2567⟩,⟨⟨Z473,Z3839,Z473,Z473⟩,(R u85 Z1107 85),(R Z1866 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z563,Z3959,Z563,Z563⟩,Z1331,(R u57 Z2067 57),(R u57 Z3013 57)⟩,⟨⟨Z779,Z4037,Z779,Z779⟩,(R u21 Z1456 21),(R u110 (R u101 Z2311 101) 110),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,(R Z4061 u120 120),Z810,Z810⟩,Z1519,(R u110 Z2380 110)⟩,⟨⟨(R Z270 u5 5),Z3707,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z988,(R Z4154 u120 120),Z988,Z988⟩,Z1757,(R Z2644 u123 123)⟩,⟨⟨Z502,Z3904,Z502,Z502⟩,(R u85 Z1168 85),(R u37 Z1908 37),(R u127 Z2850 127)⟩,⟨⟨Z612,Z3984,Z612,Z612⟩,Z1375,(R Z2143 u46 46),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4093,Z883,Z883⟩,(R u32 Z1556 32),Z2417⟩,⟨⟨(R Z349 u69 69),Z3758,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1041,Z1796,Z2660⟩,⟨⟨Z521,Z3928,Z521,Z521⟩,Z1220,(R u37 Z1969 37),(R u57 Z2921 57)⟩,⟨⟨Z671,Z4003,Z671,Z671⟩,Z1402,(R (R Z2217 u108 108) u123 123),(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z139,Z3589,Z139,Z139⟩,⟨Z926,Z4114,Z926,Z926⟩,(R u32 Z1614 32),(R u110 Z2476 110)⟩,⟨⟨(R u65 Z447 65),Z3791,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1828,Z2689⟩,⟨⟨Z547,Z3945,Z547,Z547⟩,(R u121 Z1277 121),Z2028,(R u57 Z2948 57)⟩,⟨⟨Z748,Z4023,Z748,Z748⟩,Z1428,Z2236,Z3335⟩⟩,⟨⟨⟨Z174,Z3645,Z174,Z174⟩,⟨Z955,Z4133,Z955,Z955⟩,Z1712,(R Z2588 u122 122)⟩,⟨⟨Z477,Z3859,Z477,Z477⟩,Z1128,(R u37 Z1873 37),Z2766⟩,⟨⟨Z567,Z3964,Z567,Z567⟩,(R Z1339 u122 122),(R u57 Z2080 57),(R u64 Z3070 64)⟩,⟨⟨(R u32 Z785 32),Z4041,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u85 Z1475 85),(R u110 Z2359 110),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z818,Z4080,Z818,Z818⟩,Z1533,Z2387⟩,⟨⟨Z287,Z3713,Z287,Z287⟩,⟨Z999,Z4158,Z999,Z999⟩,Z1763,Z2648⟩,⟨⟨Z507,(R Z3914 u120 120),Z507,Z507⟩,(R u32 Z1187 32),(R u101 Z1932 101),(R u64 Z2861 64)⟩,⟨⟨(R Z616 u108 108),Z3991,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1390 u123 123),(R (R Z2167 u108 108) u122 122),Z3193⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,Z4098,Z898,Z898⟩,Z1570,(R u127 Z2424 127)⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,(R u21 Z1050 21),Z1800,Z2664⟩,⟨⟨Z528,Z3932,Z528,Z528⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨(R Z697 u46 46),Z4008,(R Z697 u46 46),(R Z697 u46 46)⟩,(R u32 Z1406 32),(R Z2222 u123 123),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨Z150,Z3614,Z150,Z150⟩,⟨Z930,Z4119,Z930,Z930⟩,(R u64 (R u32 Z1622 32) 64),(R u121 Z2516 121)⟩,⟨⟨Z462,Z3817,Z462,Z462⟩,(R u21 Z1079 21),Z1842,(R Z2698 u120 120)⟩,⟨⟨Z554,Z3950,Z554,Z554⟩,Z1310,Z2042,(R u57 Z2952 57)⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,Z1435,Z2241,Z3351⟩⟩,⟨⟨⟨Z178,Z3653,Z178,Z178⟩,⟨Z967,(R Z4137 u120 120),Z967,Z967⟩,Z1727,(R Z2593 u122 122)⟩,⟨⟨Z486,Z3864,Z486,Z486⟩,(R u21 Z1133 21),(R u37 Z1880 37),Z2796⟩,⟨⟨Z586,Z3969,Z586,Z586⟩,Z1355,(R u121 Z2100 121),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u32 Z789 32),(R Z4046 u120 120),(R u32 Z789 32),(R u32 Z789 32)⟩,(R u85 Z1488 85),(R u110 Z2366 110),Z3439⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
