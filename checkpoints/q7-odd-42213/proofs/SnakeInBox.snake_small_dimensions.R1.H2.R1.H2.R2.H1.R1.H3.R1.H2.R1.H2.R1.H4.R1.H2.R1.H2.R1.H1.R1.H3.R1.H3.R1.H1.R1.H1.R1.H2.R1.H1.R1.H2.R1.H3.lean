import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (lf 1433773) (lf 123709085573265) (lf 110621361578709332567638062)) (node (node (lf 86321394720901) (lf 983107) (lf 86321394720901) (lf 86321394720901)) (lf 32988906012692) (lf 14967087323) (lf 16980598971)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 1548449) (lf 123710025162911) (lf 3195179)) (node (lf 123705863954589) (lf 1044949476249747592) (lf 66528037642343) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 17046683688) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 14430150867) (lf 508967238281003056)) (node (node (lf 96217938911367) (lf 139651399532616) (lf 96217938911367) (lf 96217938911367)) (lf 12819341499) (lf 68725987057749) (lf 9445872513899808129212)) (node (lf 1220745) (lf 1613893) (lf 1843297) (lf 3260741)) (node (lf 303139) (lf 1679437) (lf 128108608659657) (lf 10603626526))) (node (node (node (lf 7231862348606289805445) (lf 548918) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 990909030104334484) (lf 811091)) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (lf 12685107357) (lf 123709890928797) (lf 141304359002337)) (node (lf 981886983818403986) (lf 8412670170696942895236) (lf 8634112179769926238370) (lf 3228003)) (node (lf 88255274378863047984037892) (lf 15906611405) (lf 1941613) (lf 327715))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914795126800) (lf 1108007568553853078) (lf 1859763)) (node (node (lf 46732801122309) (lf 15301804132) (lf 46732801122309) (lf 46732801122309)) (lf 11732412989545260630046) (lf 69825498701911) (lf 3350935)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 1892455) (lf 9664102416)) (node (lf 127005338427527) (lf 14966972615) (lf 139104396091565) (lf 15033172003)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 132506252353741) (lf 140203907735759)) (node (node (lf 95118293049477) (lf 17046683715) (lf 95118293049477) (lf 95118293049477)) (lf 34638307680295) (lf 14967070931) (lf 68727732019261)) (node (node (lf 10671546503) (lf 16912449656) (lf 10671546503) (lf 10671546503)) (lf 2105521) (lf 140202699612375) (lf 3326251)) (node (lf 10805829777) (lf 647235) (lf 66527500754985) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 13422362676) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 14430134419) (lf 132507057856721)) (node (node (lf 927837191354310790) (lf 126458065109076) (lf 927837191354310790) (lf 927837191354310790)) (lf 16845856923) (lf 68725718556749) (lf 69827243663455)) (node (lf 32437673631771) (lf 97926090784102505085681668) (lf 141302345474257) (lf 3227975)) (node (lf 1351843) (lf 5436448781) (lf 128108541542600) (lf 109961766567966))) (node (node (node (lf 4764803079) (lf 14362001462) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 1098999269653250196) (lf 2023669)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 16980091053) (lf 139103053717709) (lf 17249067233)) (node (lf 121506572230805) (lf 56630687948871) (lf 486445941139456036) (lf 3309933)) (node (lf 1026915284114751620) (lf 1695823) (lf 68727060930637) (lf 442403))) (node (node (node (lf 22541129293829) (lf 15033172035) (lf 22541129293829) (lf 22541129293829)) (lf 16174686381) (lf 8120885333) (lf 16443547861)) (node (node (lf 117108525670547) (lf 15772467302) (lf 117108525670547) (lf 117108525670547)) (lf 12819226783) (lf 69825364451415) (lf 3227925)) (node (lf 8191210140627843072142) (lf 1646665) (lf 468430992672604198) (lf 117657408552976)) (node (lf 1035923583015338118) (lf 14966972559) (lf 8855504637150434525356) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 15033172008) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 918828892453732493) (lf 123158724870216) (lf 918828892453732493) (lf 918828892453732493)) (lf 34088551759894) (lf 16846119067) (lf 68727664771132)) (node (lf 118208171532423) (lf 565315) (lf 122609976598687) (lf 3277117)) (node (lf 15100813469) (lf 1794253) (lf 66527500738633) (lf 15771861020))) (node (node (node (lf 11074084997) (lf 15301640244) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 5704818709) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 14228062292) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570860085) (lf 123709890978005) (lf 69826371108926)) (node (lf 102814874558611) (lf 125908377215173) (lf 1153045214564941984) (lf 3195211)) (node (lf 1351717) (lf 7315496973) (lf 893035) (lf 125354929586206))) (node (node (node (lf 10134560903) (lf 876598) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 423386199232135190) (lf 2007219)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 1564735) (lf 9298167940976811344076) (lf 17248952545)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 128108474179749) (lf 3285391)) (node (lf 56628003282983) (lf 6375989319) (lf 68726792429613) (lf 1335363))) (node (node (node (lf 110510650499207) (lf 15435874371) (lf 110510650499207) (lf 110510650499207)) (lf 3959857203) (lf 6510256201) (lf 2056315)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 140200551768223) (lf 69825364353055) (lf 3211553)) (node (lf 53328528793629) (lf 128107132035271) (lf 8781695141208057757862) (lf 15771762704)) (node (lf 216195324652584968) (lf 62128917192777) (lf 69826572574823) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 1925160) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 113809185431687) (lf 15772221512) (lf 113809185431687) (lf 113809185431687)) (lf 8254890043) (lf 68725987057755) (lf 139104127525053)) (node (lf 1237141) (lf 1614019) (lf 9371954918371161194654) (lf 3277119)) (node (lf 1319057) (lf 1925327) (lf 66528037642281) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 16107044916) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 121510330785941) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570810909) (lf 121510733455517) (lf 9445881521099197104318)) (node (lf 120409073901723) (lf 117111747289221) (lf 1859683) (lf 3211601)) (node (lf 55528894308389) (lf 14027432077) (lf 1941739) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 16912449590) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 1108007568553951430) (lf 2023603)) (node (node (lf 29139004465171) (lf 126459138850916) (lf 29139004465171) (lf 29139004465171)) (lf 34638307647519) (lf 1826911) (lf 3252619)) (node (lf 1302559) (lf 127007083520135) (lf 8707908163813707907236) (lf 3219847)) (node (lf 56628540203047) (lf 14027448519) (lf 139104396091621) (lf 14227767331))) (node (node (node (lf 13490004101) (lf 1597547) (lf 13490004101) (lf 13490004101)) (lf 12550824083) (lf 1794139) (lf 8523833435)) (node (node (lf 47830836371475) (lf 1925240) (lf 47830836371475) (lf 47830836371475)) (lf 1564833) (lf 140202833862875) (lf 3211559)) (node (lf 1297089471455674396) (lf 1044949476249747652) (lf 1908841) (lf 10940022812)) (node (lf 468400752277356552) (lf 123709085573321) (lf 69826572574767) (lf 1335416))))) (node (node (node (node (node (lf 286725) (lf 426024) (lf 286725) (lf 286725)) (lf 1417379) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 95117487743109) (lf 1597560) (lf 95117487743109) (lf 95117487743109)) (lf 29140413874196) (lf 14832853203) (lf 17114816731)) (node (node (lf 10256777031044682629126) (lf 16107110512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 2105533) (lf 140202833862863) (lf 3244331)) (node (lf 10805829777) (lf 1044949476249731208) (lf 62129454243913) (lf 13087506460))) (node (node (node (lf 1409392645) (lf 442420) (lf 1409392645) (lf 1409392645)) (lf 11879686309) (lf 14698586323) (lf 508967238012370992)) (node (node (lf 113810124955783) (lf 117661971955796) (lf 113810124955783) (lf 113810124955783)) (lf 12685107355) (lf 53332555767837) (lf 9335178535360133824700)) (node (lf 87970997764232) (lf 55530505183301) (lf 53332690051153) (lf 3342661)) (node (lf 319523) (lf 5436448837) (lf 132506789404873) (lf 10603642910))) (node (node (node (lf 1105927) (lf 1597494) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 1098999269653364884) (lf 811059)) (node (node (lf 3422740499) (lf 14362280022) (lf 3422740499) (lf 3422740499)) (lf 16980091067) (lf 139103322218701) (lf 17249067261)) (node (lf 981886983952621714) (lf 8412670172895966150788) (lf 1876069) (lf 3309923)) (node (lf 125905692565637) (lf 14832738445) (lf 68727060930661) (lf 1335336))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (node (lf 10182981046450943836164) (lf 138553766936676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11732696719070832476190) (lf 53332690001951) (lf 3178761)) (node (lf 8191075032088930599054) (lf 7896134315035445444742) (lf 61029808365607) (lf 9664118800)) (node (lf 95668720124038) (lf 16040714439) (lf 132507057627309) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 13422362664) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 123709085556881) (lf 140203907735727)) (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (lf 34088551858214) (lf 16846151899) (lf 68726792364093)) (node (node (lf 14429708439) (lf 17046683768) (lf 14429708439) (lf 14429708439)) (lf 2105505) (lf 122610245099679) (lf 3178801)) (node (lf 15100813471) (lf 12175328519692063703106) (lf 57731273269289) (lf 123155772080156))) (node (node (node (lf 2508919334607006007301) (lf 14227767348) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906218149) (lf 14698569875) (lf 132507057856689)) (node (node (lf 1187857) (lf 14227955796) (lf 1187857) (lf 1187857)) (lf 9224227824150620029082) (lf 68725718556701) (lf 69827176546398)) (node (lf 87421711769747) (lf 117111747322053) (lf 123709890896033) (lf 3293511)) (node (lf 1368227) (lf 6241755205) (lf 131957033582792) (lf 116558836432926))) (node (node (node (lf 2617434119) (lf 15033172022) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 1761367) (lf 2056437)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 16980091037) (lf 121510330736797) (lf 141304224686305)) (node (lf 103914386186381) (lf 56630687883271) (lf 468429893160960036) (lf 3342701)) (node (lf 125355399856260) (lf 5436465223) (lf 68727060930605) (lf 1335350))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (lf 16174686353) (lf 6510272585) (lf 17114783975)) (node (node (lf 10537312389) (lf 131956831289446) (lf 10537312389) (lf 10537312389)) (lf 17114325167) (lf 69825364451359) (lf 3277077)) (node (lf 8191210140077751713934) (lf 3837283095438648967176) (lf 495453140528185382) (lf 123154966773776)) (node (lf 26940786663461) (lf 16040714383) (lf 9298240007368015970476) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 15301640232) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 132505178546321) (lf 9372026984762366017742)) (node (node (lf 918828892453707908) (lf 125357748158536) (lf 918828892453707908) (lf 918828892453707908)) (lf 279253416822489110) (lf 9224371956933029675162) (lf 68726725247036)) (node (lf 963857191810515078) (lf 581699) (lf 140202699579551) (lf 3326269)) (node (lf 10805813393) (lf 1925325) (lf 66527500738601) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 15435874356) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 51132995510293) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 138552693194836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570860061) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 120407060603027) (lf 117111478853765) (lf 9445746397716005126304) (lf 3244363)) (node (lf 29140078370853) (lf 14027432133) (lf 909419) (lf 126454441230366))) (node (node (node (lf 11208302727) (lf 1925174) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 135804653068487) (lf 2056439)) (node (node (lf 14161240211) (lf 15033368672) (lf 14161240211) (lf 14161240211)) (lf 34638576148511) (lf 8265136760400524181660) (lf 3162371)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 130307497435301) (lf 3342703)) (node (lf 30239321546759) (lf 7449731143) (lf 110016382146554406048989228) (lf 1597603))) (node (node (node (lf 13490004103) (lf 15436636262) (lf 13490004103) (lf 13490004103)) (lf 3557187603) (lf 8120967253) (lf 8523849851)) (node (node (lf 954848892909928580) (lf 16107044971) (lf 954848892909928580) (lf 954848892909928580)) (lf 1144019321196232862) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 53328528793617) (lf 114912455614601) (lf 9076843046387410583718) (lf 9664659472)) (node (lf 468400752277372964) (lf 62127843385361) (lf 62129856897103) (lf 16107044899)))) (node (node (node (node (lf 1597587) (lf 16107044904) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 6107603027) (lf 1974385)) (node (node (lf 96217938927759) (lf 131954818023496) (lf 96217938927759) (lf 96217938927759)) (lf 4228341811) (lf 68725718605909) (lf 9445872513900345131228)) (node (lf 10805764233) (lf 1630403) (lf 9371954918371161129118) (lf 3350935)) (node (lf 15100813457) (lf 1794243) (lf 62129453998121) (lf 10603487262))) (node (node (node (lf 11074183301) (lf 983092) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 134705007206597) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570745373) (lf 139103053766813) (lf 9445881518900173848766)) (node (lf 837756402579759250) (lf 125908377182341) (lf 6913040483) (lf 3178845)) (node (lf 55528088969221) (lf 14832738501) (lf 1958123) (lf 10604183582))) (node (node (node (lf 11208417415) (lf 17046683702) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 999917328870719638) (lf 2056419)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 69823216672815) (lf 53332690034775) (lf 3260675)) (node (lf 3468267126628559306774) (lf 127008023109831) (lf 9003056068993060733092) (lf 85771570872336)) (node (lf 56628540137479) (lf 14966989007) (lf 132507057823949) (lf 14228414548))) (node (node (node (lf 13490069641) (lf 1925315) (lf 13490069641) (lf 13490069641)) (lf 102266595197074) (lf 6376104027) (lf 8523833403)) (node (node (lf 47832446984211) (lf 16912449643) (lf 47832446984211) (lf 47832446984211)) (lf 2105535) (lf 123710025195679) (lf 3309863)) (node (lf 10805829789) (lf 936859236700815496) (lf 62129454243941) (lf 10469310492)) (node (lf 385059) (lf 132505178595529) (lf 69826438291535) (lf 16912449571))))) (node (node (node (node (node (lf 286727) (lf 442408) (lf 286727) (lf 286727)) (lf 1532077) (lf 132505178579145) (lf 132507192058063)) (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 270245118056103956) (lf 16846135515) (lf 17114816699)) (node (node (lf 10671546515) (lf 138554572243056) (lf 10671546515) (lf 10671546515)) (lf 12685025441) (lf 123710025097375) (lf 3260715)) (node (lf 1319071) (lf 647245) (lf 62129454243881) (lf 109961632350236))) (node (node (node (lf 2483200005) (lf 548916) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 14295916691) (lf 508966138500743216)) (node (node (lf 927837190414786694) (lf 123159530176596) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819325083) (lf 68725987057741) (lf 9445872510601273245884)) (node (lf 1269787) (lf 55531042054213) (lf 436900847076114464) (lf 3162439)) (node (lf 417827) (lf 6241787981) (lf 132506789388489) (lf 10603749406))) (node (node (node (lf 1543577607) (lf 13422362678) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 1098995421161226388) (lf 679987)) (node (node (lf 3025491222364862709779) (lf 138552827412566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 139100906021021) (lf 123709890863261) (lf 141304358904033)) (node (lf 1286173) (lf 1630279) (lf 59930162274341) (lf 3342691)) (node (lf 94569074278532) (lf 15906480269) (lf 62129722662989) (lf 426019))) (node (node (node (lf 22541129293831) (lf 14362001475) (lf 22541129293831) (lf 22541129293831)) (lf 16174686383) (lf 6510272597) (lf 16980549861)) (node (node (lf 10537312403) (lf 139653278580836) (lf 10537312403) (lf 10537312403)) (lf 12819325087) (lf 69825498701903) (lf 3178765)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 495453140528414790) (lf 13087408144)) (node (lf 126455515504802) (lf 13893165199) (lf 139104127590605) (lf 15301640227)))) (node (node (node (node (lf 1204357) (lf 14227767336) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 132505178579089) (lf 132507191861423)) (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 34088551858198) (lf 14967070875) (lf 68727664902236)) (node (node (lf 14429642887) (lf 139654889193596) (lf 14429642887) (lf 14429642887)) (lf 1153025970829394080) (lf 140202699612319) (lf 3211569)) (node (lf 10805813393) (lf 1695949) (lf 66528037642341) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 14362001460) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 1744981) (lf 141303419314385)) (node (node (lf 2951623176328392572936) (lf 15772319828) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1548349) (lf 68725718491165) (lf 69827176546366)) (node (lf 102815008792731) (lf 125907840344261) (lf 1153045214564942032) (lf 3342663)) (node (lf 1466531) (lf 7315497029) (lf 131957033566408) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 15301640246) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 52232641470535) (lf 2007267)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 139100905906333) (lf 139103053717661) (lf 17249050865)) (node (lf 6936696433977169445004) (lf 98530627489893313900199942) (lf 486445941139210276) (lf 3211631)) (node (lf 1368103) (lf 6376005711) (lf 62129722466349) (lf 548899))) (node (node (node (lf 9740205138888510980100) (lf 15301640259) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1080961229026328720) (lf 8120967255) (lf 17114783959)) (node (node (lf 14295474325) (lf 15436021862) (lf 14295474325) (lf 14295474325)) (lf 17114325151) (lf 69825364418639) (lf 3277079)) (node (lf 1318945) (lf 114912455614661) (lf 9076870068535266394310) (lf 125353990062096)) (node (lf 57727112241189) (lf 1712209) (lf 9298226494919463764140) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 15435874344) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 8855378520966094717072) (lf 8855513644349823500462)) (node (node (lf 87420906365063) (lf 126457259802696) (lf 87420906365063) (lf 87420906365063)) (lf 1531963) (lf 1810525) (lf 141304224653533)) (node (lf 10805764245) (lf 680003) (lf 140202699514015) (lf 3162431)) (node (lf 123705863938193) (lf 1695939) (lf 57731139051561) (lf 10469965852))) (node (node (node (lf 10000375941) (lf 876596) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 414377900465750036) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661785629) (lf 123709890977949) (lf 9445881521099734106302)) (node (lf 102815008776339) (lf 125907571875973) (lf 1153045214564843680) (lf 3293515)) (node (lf 55528357437477) (lf 14832771277) (lf 876643) (lf 10604077086))) (node (node (node (lf 13355786375) (lf 16107044918) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 122609976533143) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823216705591) (lf 9298167940976811278492) (lf 3187075)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 9003074085041039229124) (lf 3252619)) (node (lf 56628540153895) (lf 7449862223) (lf 110016824881924623630434348) (lf 13422362659))) (node (node (node (lf 9731907717) (lf 876611) (lf 9731907717) (lf 9731907717)) (lf 3959873587) (lf 8120868937) (lf 8389615707)) (node (node (lf 1237015) (lf 16108052592) (lf 1237015) (lf 1237015)) (lf 1564861) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 53328528777233) (lf 128106595147913) (lf 9076870068535266164902) (lf 86871887822876)) (node (lf 468396903785332744) (lf 62128917192721) (lf 62129856897071) (lf 16107462768)))) (node (node (node (node (lf 873787397950718084) (lf 983080) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 5704933395) (lf 62129856946225)) (node (node (lf 113810124972175) (lf 13422755912) (lf 113810124972175) (lf 113810124972175)) (lf 8254906427) (lf 68725718605853) (lf 9445872513900345131196)) (node (lf 1319063) (lf 1728707) (lf 9371954918370892693662) (lf 3178821)) (node (lf 1843361) (lf 1925339) (lf 66527500509225) (lf 10940039198))) (node (node (node (lf 13221666949) (lf 16912449588) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 121510330671253) (lf 1007715)) (node (node (lf 1543675923) (lf 14362173526) (lf 1543675923) (lf 1543675923)) (lf 11658617006051033448476) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 981871590655615122) (lf 7822338331541218279556) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 55528894341157) (lf 15906480325) (lf 1925347) (lf 138549069316126))) (node (node (node (lf 13355901063) (lf 13422362691) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 1108007568553951382) (lf 2056403)) (node (node (lf 29139004465157) (lf 15772450916) (lf 29139004465157) (lf 29139004465157)) (lf 69823216672799) (lf 69825498701915) (lf 3293443)) (node (lf 122606352326811) (lf 118211393151111) (lf 9003074083391570215076) (lf 86871082516496)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 132507057823917) (lf 14362001443))) (node (node (node (lf 900799099506311300) (lf 16107044931) (lf 900799099506311300) (lf 900799099506311300)) (lf 33538661720085) (lf 8255168603) (lf 17114833147)) (node (node (lf 30238650327047) (lf 16913358972) (lf 30238650327047) (lf 30238650327047)) (lf 17248542881) (lf 123710025162959) (lf 3326247)) (node (lf 88521357631633) (lf 8560226109437932765320) (lf 66527500755045) (lf 10469408796)) (node (lf 483363) (lf 114912858284177) (lf 69826438291503) (lf 16912769148))))) (node (node (node (node (node (lf 286739) (lf 548904) (lf 286739) (lf 286739)) (lf 1925293) (lf 114912724066449) (lf 132507192058031)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 32988905898004) (lf 14832853147) (lf 2072701)) (node (node (lf 14429642899) (lf 139654083887216) (lf 14429642899) (lf 14429642899)) (lf 1450145) (lf 140202833862815) (lf 3309867)) (node (lf 15100813471) (lf 745549) (lf 66527500755017) (lf 116558702215196))) (node (node (node (lf 4630683653) (lf 1597492) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 14698602707) (lf 132507192107217)) (node (node (lf 927837191354318991) (lf 125358553464916) (lf 927837191354318991) (lf 927837191354318991)) (lf 12550824091) (lf 68725987057693) (lf 2089087)) (node (lf 17044376608787) (lf 55531042021381) (lf 123710025212113) (lf 3211591)) (node (lf 811043) (lf 7315529805) (lf 131957033582820) (lf 13087522846))) (node (node (node (lf 2617319431) (lf 14227767350) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 9003002017000365523092) (lf 67076786634802)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 139103322218653) (lf 17249067249)) (node (lf 33537050976269) (lf 56630687899719) (lf 486445941139456068) (lf 3178861)) (node (lf 125355869642914) (lf 8707854109071898083468) (lf 62129722662957) (lf 1335348))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 11879686289) (lf 5839167561) (lf 16980549845)) (node (node (lf 14295408787) (lf 15435915366) (lf 14295408787) (lf 14295408787)) (lf 17114325179) (lf 69825498701855) (lf 3178773)) (node (lf 8191210140627843104910) (lf 8486466157489704943750) (lf 495453140528414758) (lf 116557896908816)) (node (lf 126455045701766) (lf 16040845519) (lf 139104127590573) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 14362001448) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 132506252353737) (lf 140203773452495)) (node (node (lf 918828891648401540) (lf 117661166649416) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239925518358) (lf 14698569883) (lf 68727664902204)) (node (lf 118208171532435) (lf 1597507) (lf 140202699579599) (lf 3178813)) (node (lf 1319069) (lf 1679555) (lf 62129454227497) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 15033172020) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 6241820755) (lf 132506789224625)) (node (node (lf 114908697059465) (lf 131955623329876) (lf 114908697059465) (lf 114908697059465)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 69827176415294)) (node (lf 120407194837147) (lf 112713432342661) (lf 1013431976714698912) (lf 3162443)) (node (lf 1859747) (lf 7315628109) (lf 1925227) (lf 123155906297886))) (node (node (node (lf 9597689991) (lf 15435874358) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 52232641470487) (lf 2007251)) (node (node (lf 12013723795) (lf 15772418144) (lf 12013723795) (lf 12013723795)) (lf 1135011022429847708) (lf 139103053652125) (lf 17249050849)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 125909316706469) (lf 3244399)) (node (lf 30239724216359) (lf 7449747535) (lf 68726792429645) (lf 1597475))) (node (node (node (lf 9731907719) (lf 15302418532) (lf 9731907719) (lf 9731907719)) (lf 3691421747) (lf 8120885321) (lf 16577781975)) (node (node (lf 14295408773) (lf 138553901154406) (lf 14295408773) (lf 14295408773)) (lf 140200551866527) (lf 69825364418591) (lf 3326231)) (node (lf 18144022470673) (lf 110514274869385) (lf 9076870068535266394278) (lf 126453501706256)) (node (lf 26940786663433) (lf 62127843418185) (lf 1957999) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 876584) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 96216999387271) (lf 13422649416) (lf 96216999387271) (lf 96216999387271)) (lf 4228358203) (lf 53332555817045) (lf 139104664527069)) (node (lf 10134659209) (lf 811075) (lf 8265145767599913156766) (lf 3211583)) (node (lf 15100813469) (lf 1794255) (lf 66528037642313) (lf 138548935098396))) (node (node (node (lf 11074117765) (lf 1925172) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 121510330785989) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570810925) (lf 139103053766869) (lf 9445881521099733975230)) (node (lf 120407194820755) (lf 125908377247941) (lf 1153045214430625952) (lf 3342667)) (node (lf 29139809902597) (lf 15906513101) (lf 1007723) (lf 15771877406))) (node (node (node (lf 11208351879) (lf 983094) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 135804116066455) (lf 2023635)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 9298154428528259072156) (lf 3227907)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 9003074085041039229092) (lf 3187075)) (node (lf 56627600613383) (lf 7449731087) (lf 110016824868412175078228012) (lf 13423108168))) (node (node (node (lf 110510650499205) (lf 1925187) (lf 110510650499205) (lf 110510650499205)) (lf 3691405331) (lf 8120967241) (lf 8389615675)) (node (node (lf 30238650327059) (lf 983147) (lf 30238650327059) (lf 30238650327059)) (lf 1564849) (lf 123710025195735) (lf 3309861)) (node (lf 1297054836638056464) (lf 114912455598217) (lf 9076870067985174806694) (lf 10469269532)) (node (lf 468400752277372936) (lf 101553310987325458780586000) (lf 69826572574799) (lf 983075)))) (node (node (node (node (lf 1089541) (lf 16912449576) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 5839151123) (lf 508967238281003088)) (node (node (lf 113811198713999) (lf 138551887888456) (lf 113811198713999) (lf 113811198713999)) (lf 4501284810151336230938) (lf 53332555767885) (lf 9445872513900345000124)) (node (lf 1237129) (lf 1859779) (lf 9371950412022486253726) (lf 3227973)) (node (lf 1335331) (lf 1053962173398220994) (lf 132506789404901) (lf 10603528222))) (node (node (node (lf 13221798021) (lf 17046683700) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 1098999269653364932) (lf 1007667)) (node (node (lf 1812111379) (lf 15772336214) (lf 1812111379) (lf 1812111379)) (lf 11658900734477227884572) (lf 139103322218709) (lf 141304359002353)) (node (lf 981886983952629915) (lf 8412634141899923931268) (lf 15504023779) (lf 3318163)) (node (lf 55528894275589) (lf 13758931085) (lf 2056427) (lf 139648580960286))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 1108003719927611542) (lf 1859795)) (node (node (lf 46732801187861) (lf 131956697071716) (lf 46732801187861) (lf 46732801187861)) (lf 69823216607263) (lf 53332690034719) (lf 3326211)) (node (lf 122606218076311) (lf 127007486173319) (lf 9003074085041038983332) (lf 10939924496)) (node (lf 88859811120685952352403462) (lf 14027448463) (lf 139104396091597) (lf 14362632278))) (node (node (node (lf 9887797121271134789636) (lf 16107724912) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 32988906012708) (lf 4501428942933745877018) (lf 16980599003)) (node (node (lf 47832447049751) (lf 17046683755) (lf 47832447049751) (lf 47832447049751)) (lf 1548465) (lf 140202833862871) (lf 3162411)) (node (lf 10805829789) (lf 1044945627757707400) (lf 57731273498665) (lf 10469425180)) (node (lf 10994736881380318609442) (lf 132506252353743) (lf 110620845065368920025317422) (lf 17046683683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243e23b84731119 0x2446424846d1095 0x244e451846d1149 0x244c2398469116d) (w 0x245633986ae9227 0xbac109491785ba 0x1b2429b491985ce 0x24761df808e9237)) (q (w 0x1a86352864b0d41 0x1a96336850f08b1 0x247e2b48643051d 0x157a490c4e7122d) (w 0xa2a2acc5590c9a 0x7040ff82db039e 0x1b5436c86f30e06 0x157e00486d30dae))) (q (q (w 0x2d2379c5f10d59 0x2661cf80930132 0x2d632b865d0d65 0x110c2ec803d067d) (w 0x199c33f869b087e 0xa8c0a149238846 0xa32492c14f02ae 0x24a635789278c7e)) (q (w 0x24ae28284fb073d 0x1106224864f0881 0x1a6c224c65d0885 0x9bc146492d8cce) (w 0x1a6a498c0ff125f 0x1172499c6670cfa 0x24de08589358cda 0x24e608281090039)))) (q (q (q (w 0x116e22d865708c1 0x111249dc4fd069e 0x1764418493d8666 0x229a49fc839107a) (w 0x250645788b30bb2 0x84a4a1c6530d35 0x15924a2c2e505d2 0x1b0c34f49478a76)) (q (w 0x62c3dd49498cfa 0x1d64398494b91a6 0x6740c287ae929b 0x25463648530929f) (w 0x188a4a9c18b0a0e 0xd5c03049558b02 0x2424361890a92af 0x256e2ec855492b3))) (q (q (w 0x117a4aec3550ae5 0x140422e495f86aa 0x258e195843e92c3 0x11824b2c67d0d39) (w 0x1186336851306ae 0x13fc4b3c35708b5 0x25ae2be88c892d3 0x22d24b6c18f0ee9)) (q (w 0x25be3ed88ad1232 0x58a4b8c32b0881 0x103c29b497382f6 0x25de137828292eb) (w 0x22c24bcc5d90d41 0x199c415497b8cce 0x1c1c39f873492fb 0x724bfc1ff0716))))) (q (q (q (q (w 0x199c34f498186ae 0x7fc37087089307 0x2616321854a8e13 0x48a49bc513126d) (w 0x3b4415498782f6 0xecc1c049898efa 0x1b84377498b86fe 0x1fe4441801c8ddf)) (q (w 0x2636327869e9107 0x263e26785df0d41 0x20ba4c8c35708bd 0xc6c4c04993833a) (w 0x26560ce88a49303 0x1a824cbc19d116d 0x13dc4b349998b82 0x2676280845a9337))) (q (q (w 0x7fa4cfc6790d5d 0x125429b47078e0e 0x61c28385349343 0x269624385309347) (w 0xf8424083bb073d 0x124a4d3c5350a6e 0x72215c42b0266 0x41c3d3c79d0f4e)) (q (w 0x1eb24d4c10b021a 0x26a43ef88671272 0x1f6c49c87aa9357 0xd44447493990c6) (w 0x129c34849ad86b6 0x26c62658970935f 0x14924d9c07b0245 0xcec22249b582ea)))) (q (q (q (w 0x26e6198855a936f 0x1aca4ddc2b904fd 0x1d5436b49bd8cfa 0x27060048703137f) (w 0x15542ad822b0bd5 0x244df87329387 0x9bc13f49bf8716 0x271e31e8548938b)) (q (w 0x272609784bb0925 0xa2a4e5c5e50aa9 0xb3410949cd84de 0x1b8436f42c5858a) (w 0x1b7e0dc81f2859b 0x19cc34646e18b1e 0x274633f8662939f 0xc324e9c2dd0d5d))) (q (q (w 0x170c42a49d5855a 0x89431849d7909a 0x276631885ed0c72 0x224edc6850425) (w 0x17b236bc6d90dae 0x1b663198639076e 0x277644985c31135 0x1a324efc7090ea5)) (q (w 0x27040ff49e1875a 0x1c0e38181fe9383 0x151a4f1c6430515 0x1ccc1c549e58c7a) (w 0x346068827a8e67 0x1aba4f3c08102ad 0x1b4c00449e98c7e 0x4ac0b246d38daa)))))) (q (q (q (q (q (w 0x276e2df89da8dab 0xa3a4f5c67d0d69 0x125422149ed84de 0xb743dc49ef81ae) (w 0x3d426c845c93e3 0x27d6095815093e7 0x1a424fbc085016d 0x27ee14089f98c7e)) (q (w 0x11024fec3c1087d 0x18fc14049ff8676 0x280e03a80b29403 0x542502c4cd0885) (w 0x37c1404a07825e 0x1a32505c2b91413 0x108422e4a0d8b86 0xaa41538662941f))) (q (q (w 0x172c15b868e8553 0xe2c4a6873c9423 0x280e0408a02929b 0x14ba509c5f90d55) (w 0xef42ab4a158a02 0xc842204a178ab6 0x286e1ec852e9433 0x152250ec4210889)) (q (w 0x28861418a1f8c86 0x288e31c83b70c65 0x1aaa123c2470151 0x103c2d34a258be2) (w 0x15ca513c37b06fe 0x13f422c4a298a7e 0x109c27b84589457 0xb041638212945b)))) (q (q (q (w 0x28be28386b68583 0x55a518c3e30c2d 0x17f44bf4a338452 0x7542b54a358bf6) (w 0x245a51cc5f1146f 0x18f42b24a3b89de 0x28fe2018536947b 0x170434e4a418986)) (q (w 0x291633986aa9487 0x209c41b892b0f41 0x291e1ff85349257 0x14d2524c5010a69) (w 0x14da525c3ff09fa 0x12d42984a4d898a 0x170c3474a4f89ee 0x294e24a844094a3))) (q (q (w 0x15a252ac6730d21 0x4b41554a57868a 0x16742c4889494b3 0x24c05b807c94b7) (w 0x91402d81e294bb 0x29862ec869c94bf 0x298e45785f11151 0x1ad2532c0550ae5)) (q (w 0x299e33585770cb6 0x14da534c66f0aed 0xb340044a6b876e 0x29b6335856e859b) (w 0x116a537c4f708b5 0x19bc2b94a7189fe 0x237a539c53f0b3e 0x15aa53ac5990b26))))) (q (q (q (q (w 0x17c43114a77868e 0x29ee29d856694f3 0x24d253ec3590701 0x2c0894a7f89fe) (w 0x17c43104113801a 0x2a0e29d85689503 0x22ba542c9db0d69 0xe02543c76704ba)) (q (w 0x110a544c40f0b46 0xb0c1094a8b897e 0x82c1674a8d8592 0x14fc2b642cf8402) (w 0x2a462f78576951f 0x1ab2549c0330889 0xd645444a958ce6 0x1adc30589da9513))) (q (q (w 0x166444d4a978d76 0x196c2ae4a998b3a 0x1ada54ec69b1537 0x276e4ed821305de) (w 0x1ae635c86530d75 0x72601b82290391 0x91a35dc0391239 0x6ac52f405780ae)) (q (w 0x7260d481c8848f 0x7920f3c1ab03cd 0x6b413d41e58356 0x18662dd861884f7) (w 0xd9a309c5bb0c25 0x16ec30a43678636 0xd9618d83648c2b 0xd8a2a0c31f0a81)))) (q (q (q (w 0xc641a143638636 0xcf618c833c8687 0xd0219fc319067d 0x6ac0f143418632) (w 0x7a60d581e883c7 0x17a230bc5bb0c2d 0x16e42f545e98b72 0x17b62dc85ec8bd7)) (q (w 0x72a0e2c1a90389 0x6a40e341cb8352 0x34615380d0838f 0x175a153c5bb1461) (w 0x16c42ea45d78b62 0x174e2d885d28bab 0x7720efc1a303bd 0xc4c1a641dd8346))) (q (q (w 0x18062d98600869b 0x17fa194c3110651 0x16d429e45ff8b66 0x7060d081c08a7b) (w 0x26e2230c11108c1 0x634501491d8cd2 0x280e3328a9c9373 0x248a4d3c319134d)) (q (w 0x16cc51a49238736 0x26600b80989463 0x157a51ac5851471 0x1b74004455f8342) (w 0x2636d80088dbb 0x7fa36dc6ff03fd 0x1c140ff46ff8e02 0x1c06397838a83ff))))))) (q (q (q (q (q (q (w 0xe2a382c7310715 0x1cdc1c5472f8e6a 0x1cc63a0853c8717 0x14f239ac7450a79) (w 0x1d5c38a453d8e86 0x1c963ab87248e2b 0x1c0236dc7570db5 0x1d6437f47018eae)) (q (w 0x1c163ac87048dff 0x1bd2374c7550dd1 0x1d5438f46f58eaa 0x1ca63aa87288e3f) (w 0x1c82398c7550e61 0x1d4400447218ea2 0x7fe3a881fe8013 0x1b72395c73f0e55))) (q (q (w 0x1cfc39746dd8e7e 0x1bf638d86fc8e5f 0x72389c71b0e25 0xe5400e471b90f6) (w 0xc7618e801c872b 0x7218cc3190039 0x21e400e47378f9e 0xc3e187801c8e7f)) (q (w 0x7218dc31b0039 0xe3c00e431f863e 0xe6e1cd801c871f 0x723a0c8090039) (w 0x217c00e474390de 0x1d46431801c8e8b 0x723aac8870039 0x21fc00e47579116)))) (q (q (q (w 0x1f3e433801c8eb3 0x72404c8430039 0x21ac00e484390e6 0x209e413801c90bf) (w 0x723b2c7650039 0x6c1cf401d8f06 0x1e0e3e9839e8037 0xe7a008c011073d)) (q (w 0x1fc43c14017802e 0x1c6e3f8871a873f 0x3422a0c1af0a81 0x67c39b40d1835a) (w 0x1cfe3f7873e8e6f 0xc7a187c7d1061d 0x69c39a431f835e 0x14f60d3853c8e6b))) (q (q (w 0x1d02398c1a70e61 0x1f9c3a147418f86 0x1d163eb87448e87 0x1d523a8c7db0ea1) (w 0x20043ab47558ffa 0x1d663fa87588eaf 0x20223c1c7df0f9d 0x1fac42147cf8f96)) (q (w 0x20263f1885e8fa7 0x1d92413c7c7104d 0x1de400e475f8ebe 0x1d961c88922803b) (w 0x288204cc00b0131 0x17042ae48438372 0x111424a865f0d26 0x153242fc6690882))))) (q (q (q (q (w 0x261413f48638372 0x1cc54448678372 0x1094199831c90d7 0x199c25f84430882) (w 0x16742c9889290df 0x9cc13889c090e7 0xa1c14081b710f3 0x1694198838290f7)) (q (w 0x6c441487f881e 0x221e47c8011002e 0x169420783350705 0x176c20486309117) (w 0x13e428180169247 0x2886117869e930b 0xef432e8a5f8bd2 0x24b433384430882))) (q (q (w 0xb74498492d897e 0x2a7613782809513 0x2a7e07380ef0e81 0x2a86234846f1119) (w 0x2a8e41483471065 0x2a9641c85f11065 0x2a9e2c685971125 0xef452fca5f0d35)) (q (w 0xfcc3124aa9887e 0x6e413f4aab8b2e 0x2abe1908446955b 0x2ac6528863f1559) (w 0x1c741944ab3855a 0x152431e868c8e3b 0x107420d89be956b 0x7440eb89c0937f)))) (q (q (q (w 0x2ae633e86b6956f 0x98e13382630425 0x14ec2f881d50acd 0x2af626e899e9577) (w 0x29ea55fc65d08bd 0x6840f94ac183aa 0x109c4e44ac38346 0x3524e4c67f0a16)) (q (w 0x15da562c429021e 0x1d242eb4ac786aa 0x163c47047498e5e 0x19b455c4ac98b32) (w 0x2b3628488869597 0x2b2a567c5ef0c45 0x2b46361851305da 0x15a2569c3bf0125))) (q (q (w 0x2b5e29d8ad583aa 0x2b6616e84e70d61 0x24a256dc35306f5 0x116422f84d901ea) (w 0x2b7e1e0869e95bb 0x258a570c34f0d49 0x142c4434ae38992 0x18fc1454ae58a22)) (q (w 0x2ba60e9828e95cf 0x240400880170ead 0x2bb63618ab895d7 0x1592577c2ed0619) (w 0x2bce29d8af18be2 0x187a57ac2d70d5d 0x1f9257bc5b10b66 0x2be60d081a70a92)))))) (q (q (q (q (q (w 0x2bee3c283550f1d 0x259a57ec5f10c3d 0x170c2a34aff8222 0xc4418b886d110a) (w 0x16dc34788fa9603 0x19cc5284b038b62 0xaf638782bc960b 0x2ad214cc2990db6)) (q (w 0xa62387c5c30942 0xa66349868d0b6e 0x2c1e1df8039067d 0x2642584c5b70d19) (w 0x144422d49918222 0x2c3633b86909617 0x19b435e4b0f8566 0x2c4e26588869623))) (q (q (w 0x2c5608781111105 0x2c5e11b82390d59 0x7d258cc6c312c9 0x2b9c58b4b1b8362) (w 0x2bba573c237046a 0x1b6c3854aef8d8e 0x9c2a6426184c2 0x19bc1aa84588e17)) (q (w 0x175610d85d4963b 0x9c19482cd0e45 0x1afc4de47238622 0x2c862da8548963f) (w 0xa2a591c6bf1595 0x16c45844b25846e 0x68c0d081f49613 0x2ca60c48aee964f)))) (q (q (q (w 0x173c1d189e50d19 0x2cb602685689657 0x2cb2597c53b0a91 0xb441454b2d8096) (w 0x2cce30186389663 0x1c2a59ac53b0a8d 0x1b3442a470b8376 0x10842214b3790b2)) (q (w 0x16dc2d986aa9673 0x2cf630186b89677 0x168c59fc3550ad9 0x10842234b418c06) (w 0x2d162e0869a9687 0x1a3a590c5b11641 0x2d262e88b478432 0xc625a5c9e50d1d))) (q (q (w 0x271c5a44b4d807e 0x940fa4b498ba2 0x2d46210895e969f 0x2d4e33686030ae9) (w 0x116a5a6c1a91699 0x2d5e07a8b5589b2 0x3d45acc34516a9 0x2d7633d86ac96b7)) (q (w 0x13525afc5390a95 0x25925b0c4450776 0x6c18d4b638bc2 0x2a5c134830c96cb) (w 0x2d9e36382ed02fe 0x1e0a5b4c7530bfd 0x22fc00d8011002e 0x118c32f856c96d7))))) (q (q (q (q (w 0x2db62d183550c06 0x15b4123865b0d79 0x19bc3018b5316da 0xcac1bd4b5386aa) (w 0x133c25d888696db 0x2c54572845a96df 0x1b1c48c8a96962b 0x99448c8a8496e3)) (q (w 0x152a542c6c704d2 0x168c5a94b738a76 0x2dd605a845896a7 0x15a25bbc1890619) (w 0x14ec2bf8ac107a6 0x180c5114b7983aa 0x180c5428b7b8b46 0x108458e4b7d8d8e))) (q (q (w 0x2dfe1a2845a963b 0x2e062d183550701 0x2e0e1fd8405110d 0x2d325c2c6810d39) (w 0x4419f4b87802e 0x2e2622184450776 0x2e2e27284dd0e5d 0x2e3630289ad0ae9)) (q (w 0x2bae480801b15d5 0x2e3e45a85130f55 0x189256bc57f15ad 0x9941094b918b86) (w 0xd8422f4b9384d2 0xd3c1ab8b64972b 0x6c00b875896cb 0xd5422d4b9791ea)))) (q (q (q (w 0xd3c28884589733 0x262c1a1837e9737 0x15b412481e2973b 0x104c1c04b9f8ae6) (w 0x262c20b4ba180e2 0xf6c1c04ba38702 0x15062de8540974b 0x2e9e1c0803306f1)) (q (w 0x18525d4c34306f1 0x1441bd4bab849a 0x2ebe203837a975b 0xdea5d8c4290639) (w 0x21c0ab4bb38686 0x2ede30586b4976b 0x2ee62ef84c91265 0x277e0ec89df0c01))) (q (q (w 0xa3a5ddc3bd067d 0xf2c2b241db83b6 0xb405b43cb879e 0xecc4434bbd8172) (w 0x2f062848458977f 0x2f0e30185a30ad9 0xd925a0c66d1681 0x3340a14bc587c6)) (q (w 0x2e40168092978f 0xfe429a4bc9816e 0x2925e6c5051797 0x2f3e0b281630496) (w 0xd9a5e8c39709f6 0x4243a04bd387c2 0x1b2c34d4bd5820a 0x2f6625f844097af)))))))) (q (q (q (q (q (q (q (w 0x2a125edc5d90d35 0xd925eec66b0c06 0x42c4b04bdf80aa 0x14e0298a6492c3) (w 0x1ac2532c5db0c75 0x41c3a04be19522 0x204c2c6881a97c7 0x2f9e36189ea97cb)) (q (w 0x18925f4c09b02c1 0x1cc18e4beb87ea 0x11741f0836497db 0x2fc62f886b097df) (w 0x20525f9c915103d 0x1aba5fac80b0b0e 0x165c40d4bf78cf6 0x394075874097f3))) (q (q (w 0x2ff629f855697f7 0x25225ffc42108bd 0x10fa600c2cb099a 0x5fc0a04c038842) (w 0x10fa0b5c16b02d2 0x12fc3504c058662 0x3026207863a980f 0x12ac605c2b90d21)) (q (w 0x15ec2a44c0d8ce6 0x103c29a4c0f8a76 0x68c0d2828a9823 0x21b42c68b009827) (w 0x22243398884982b 0x14c436486cf182f 0x306e33986469833 0x307621f803d0885)))) (q (q (q (w 0x1ae260fc0c9061d 0x93c0b44c218c16 0x3bc60f4c238d72 0x11cc4308443183f) (w 0x309e2398860984b 0x30a6243848f1849 0x22146148667184d 0x1b1c33988889853)) (q (w 0xc5460a887d0c8e 0x21843348687062e 0x30ae412826f08e6 0x180c438857d0ac9) (w 0x19cc44486b30bde 0xc4c60a887d0c8e 0x21b43438317062a 0x9bc23988610cd2))) (q (q (w 0x30943248c2b104a 0x123c24684871852 0x9bc3234c158922 0xc5c18a8c19104a) (w 0x30643234c25833a 0x6741378317062a 0x121c4408c1510d2 0x30564128841091a)) (q (w 0x1102614c40f0a59 0x110a615c0f10666 0x151a616c45d0c92 0x30be18b83110b1a) (w 0x30ba618c47510b9 0xd442b64c2f8b86 0x30d62c9854a9867 0x30de33586030d65))))) (q (q (q (q (w 0x14ba49bc421126d 0x13f450d4c3987da 0x22e04589249437 0x21dc187813d0022) (w 0x6440c3813c9877 0x14bc2018010987b 0x30fe08585011276 0x310627e83f90a5d)) (q (w 0x2172621c66f167d 0x11a4237886112e2 0x22241378c1a988b 0x312628186b8988f) (w 0x30f406980cd08b9 0x219427f866d0a6a 0x441874c4b88d2 0x313e1ff8c4d8036))) (q (q (w 0xd3c436833506f5 0x22140088c2f07f2 0x42c09e84c7098a 0x219442e80790246) (w 0x30f443b846908ea 0x314e1ef816898a3 0xc4418a80d70869 0x37c21a4c55892a)) (q (w 0x209424a8311062a 0x314443e4c578f02 0x13f41fc85350da2 0x11a423a886510ba) (w 0x315c2628011033a 0x314662a8877061e 0x217262ac46910c9 0x11a423a88651276)))) (q (q (q (w 0x6c262878098af 0x21dc21a8c5701be 0x218424a8311062a 0x21846288825019a) (w 0x31462398868886b 0x2dca21ac861086a 0x19bc22f4c598372 0xc440dc8c3498b7)) (q (w 0x14fc5cf4c35862e 0x21b462ec66f06aa 0x16242c9885d10e2 0x317e40385790b3a) (w 0x2214630cc1b1111 0x11dc43484bf14fe 0xcc4187885d019a 0xc5433484450676))) (q (q (w 0x20941378c1f062e 0x21b2631c4350842 0x30544128c63186a 0x712631c8071082) (w 0x155403c8c658456 0x19a4198887f123a 0x21f4438886d0a7e 0x15e42cc85890b26)) (q (w 0xcc442f4c67900e 0x9fc43681b118d3 0x1e0415c8c6710ce 0x217425f84c1110a) (w 0xc44236846f10d2 0x201c412826f183e 0x305421a8c6310ca 0xb2c35044359082)))))) (q (q (q (q (q (w 0x21b461a880698c7 0x199c27f8c1698cf 0x21a42108443184a 0x307c237847710ca) (w 0x21741988c66982f 0x20941378647182e 0xc5c18a8c1f0882 0x21840ce8c50982f)) (q (w 0x22243078576983f 0x1e9461d82dd06b6 0x3154066810b0cde 0x7340ea88710a7e) (w 0x309607a828d051e 0x2b524afc66f12bd 0x306261dc3170626 0xb2c34f4c1989fe))) (q (q (w 0x306660c8c5098cf 0x10a418e80791861 0x19cc44286650cc6 0x14fc3378c191112) (w 0x219462f8c3b10e2 0x19c4612812308d2 0x9bc61a864710da 0x1f4441280d1100e)) (q (w 0x307c4308317062a 0x210460a8435182e 0x217461f813c9833 0x11d4075886910ca) (w 0x324187847308d2 0x305c4308c1f1832 0x10d460a884110ee 0x30562048c4e886b)))) (q (q (q (w 0x21f260bc3310889 0x1ae260cc6d1185e 0xd541bf4c1f8a0e 0x182428a86b8984b) (w 0x199c26686a29863 0x2ea65d38ba8987f 0x199433e82c90d39 0x199c5454c4f8bce)) (q (w 0x317e338864698a3 0x48a635c317062a 0xb60758157005a 0x117a636c4010a69) (w 0x26ca637c45d07c2 0x10d44404c718306 0x110c1dd8444886b 0x2d865b0844298e7))) (q (q (w 0x30ea63ac35b0d49 0x21dc60a4c778b16 0x31e625e8440982b 0x31ee22c805d08b9) (w 0x17a2154c2a90285 0x43422d4c7d877a 0x32061ae845a98ff 0x4f400b81118222)) (q (w 0x320e00984c70986 0x185a642c6890a8d 0x15cc2b681e107ce 0x321e1ed801683c3) (w 0x14b2644c05b08bd 0x5a2645c3ed09b2 0x2eac35b4c8d8212 0xcc42aa4bab8d66))))) (q (q (q (q (w 0x6c406b885e991f 0xa02648c27f0502 0x19a460b4c9381ae 0x32562888016982f) (w 0x1084571c66715c5 0x1a042488140992f 0x199c0768a048923 0x4f264cc421140b)) (q (w 0x325c22d848d192a 0x48a64ac01306ae 0x281464a430b8616 0xa0264ac421021a) (w 0x19b46234c9b8572 0x1084442845f104a 0x21744308357192a 0xc5443b847708e6))) (q (q (w 0x2632623c10d062e 0x311c21a498d8cba 0x110a623c8411102 0x219264ac48f090e) (w 0x22046238c9d88da 0x327e1ac837e988f 0x284246818b1919 0x2a340a0813b05d2)) (q (w 0x199c367869f0546 0x21a443b87d1097e 0x10d40098491188e 0x12463328bda8143) (w 0x2204050846910c1 0x2f6e23488808143 0x14dc29883bd190d 0x2f6432e86cf0d36)))) (q (q (q (w 0x199c0768c950886 0x21dc0c88bdb10c2 0x21a405084c7086a 0x197434f40a1988e) (w 0x1234280813c97b7 0x29ae53586a0990f 0x5c26382a30d9e 0x13f46438c3d0286)) (q (w 0x4c43b848d0a02 0x320c36785308547 0x30f60098877187a 0x320e367819d0a61) (w 0x21941518c3d090e 0x311c43484350142 0xa8e2808afe8143 0x3b461ec4c10885))) (q (q (w 0x116c22f8c870c92 0x31dc4034c878842 0x434643836110e2 0x11bc23a886510c2) (w 0xae43c04c778026 0x321e137828101da 0x1e04646c26f1935 0x328606b80ed104a)) (q (w 0x26124d2c48d1349 0x328e48d85310806 0x1b244d2813d0982 0x21943d28a3b1112) (w 0x3284091810d0212 0x1cc0ce801310ee 0x328a09ecc7710ba 0xfe400b4ca38d92))))))) (q (q (q (q (q (q (w 0x269465184c51896 0x31840ce88770d92 0xc5c18a882504de 0x4f44308c7710ba) (w 0x318607981229897 0x312c630810d18a9 0x2174039813d10c2 0x2c009819d18ee)) (q (w 0x312e201852e827b 0x3156201832d06f5 0x21a4050813d1109 0x210421a8881188e) (w 0x4f636885368143 0x110221ac0171829 0x67429b4c158662 0x24ec4cd8016988f))) (q (q (w 0x31de3408b929337 0x201a626c0171899 0x328e4388c3b9876 0x10d25c2c5d91709) (w 0x10d61da83ff10ee 0x18da626c8771899 0x43464042418482 0x222e03c888a9903)) (q (w 0x4341ab8c551335 0x8c42f5499b80e6 0x32962128c1698ab 0x48a653c5050a5d) (w 0x19945304ca980c6 0x13dc27e8c4c94c3 0x30063338c009957 0x140c656c19d0a69)))) (q (q (q (w 0xf6c1ee86b8995f 0xf7c0578bce9963 0x13e0b18123009e 0x1a940838c7b0635) (w 0x11bc432866d14fe 0x10dc19d833110ba 0x6c4444885f0a06 0x35c323827f0ce6)) (q (w 0xc5c18a87d1153a 0x12f42588c4d04de 0x21b426087810572 0x2be25f8885185e) (w 0x10de18b83151835 0x10dc44486c5195d 0x221462680af10fa 0x9bc25f84b1097a))) (q (q (w 0x221450587809837 0x2c02657c4c3098a 0x21f42bc837b066a 0xc3c3688ba700f2) (w 0xd3c08681070a6a 0x12d46268c5709fa 0x21744428a0b0f02 0x674234886508ea)) (q (w 0x9bc60d8861195e 0x13f436785349603 0x32bc58084b3189a 0x21842348865033a) (w 0x2172580c26f1836 0x2184626847507f2 0x306e1da84bf0966 0x1e041fc84b51899))))) (q (q (q (q (w 0xed423a8a0b10ba 0x21f23c0cc1b110a 0x21842588435015e 0x2be1378b010f02) (w 0x41c3248c1d061d 0x108422d8459021a 0xf6442e846f10ca 0x14ba21ac3db07f2)) (q (w 0x2bc21a8781833a 0x2a244324435904a 0x140c27e87a51112 0x10d641284350a0a) (w 0xdec02c82fb02c1 0x14dc18780730212 0x100c19580ef01ce 0x61c27d8c4d188a))) (q (q (w 0x10d441280af0142 0x2c06237885d1082 0x3134364819d147d 0x1e94544888909f2) (w 0x2bc237885d1602 0x2c064208435104a 0x2a741568c6b0d45 0x10fc06b83bd04de)) (q (w 0x245c44286671516 0x13dc3d28889189a 0x2194210850109fe 0x209405784d91602) (w 0x1a6a580c841086a 0xecc1db843f0cba 0x317c2494c1b8cce 0xc5c18a8423188b)))) (q (q (q (w 0x102460c852c98af 0x321a60ccc2f10fa 0xcdc2208c5f81ae 0x315c6268c1910da) (w 0x9bc05784351602 0x10d60508841104a 0x10d444280af1905 0x10d642088251602)) (q (w 0x3112580c2dd0519 0x28418b8315084e 0x210441280af04de 0x10d4430846910ca) (w 0x31340ce8c409833 0x210441280af1832 0x11a4432847510ba 0x2194655843510c2))) (q (q (w 0x306621a886108d2 0x14da622c07906f5 0x245c442819d0d9e 0x222426c85010f4a) (w 0x100c234886509fe 0x218423a885d1832 0x210441280af086a 0x217460c84030f02)) (q (w 0x2bc21a886108ea 0x147a057c841104a 0x109c63d4435830e 0x2be05788808f03) (w 0xa323d2c42912bd 0x21c05d4c1981ea 0x31ae1fd863898af 0xfec2d2833106f1)))))) (q (q (q (q (q (w 0x30d44124c87869e 0x328a61ac881100e 0x21b2651c5790b46 0xd441c04c35986a) (w 0x2b7416e89aa9957 0x2bcc438866f12be 0x21b41998ca310fa 0x21041898c17088a)) (q (w 0x2b762bc88650842 0x116c03983db06f5 0x10f41ca8ca3821a 0x32be1a780ef01ce) (w 0xe0406a80730729 0x116c22f83db0cb2 0x41c1874cb3869e 0xccc6598cb5821a))) (q (q (w 0x2224657844515ba 0x21941a784210d4a 0x313423b846d10ba 0x1f4433384b70992) (w 0x220405788690142 0x21c42be8c3a95bb 0x21b41998cb512be 0x21744208c17088a)) (q (w 0x11b4432842108ee 0x30ee44080af10d2 0x2b744428ca11081 0x3541ab830e989b) (w 0x2860508cb508be 0x2a0c2b281bd13bd 0x10dc323854b0cee 0xc541c483130afa)))) (q (q (q (w 0xc5c18888750f9a 0x21041378881185e 0x21c42d18c248623 0x21f405080790622) (w 0x194421d8c2f104a 0x305c61d886d0c92 0x21744328421189a 0x2bc434847708da)) (q (w 0xe2656e88851102 0x116221dc0ef136d 0x32c431b47cd86ca 0x26de2108ae090eb) (w 0x2bc4348389184d 0x194405043899102 0xe2422084430666 0x317c43040a18842))) (q (q (w 0x2214420882508e6 0x277e44080af10d2 0x21c433580a11939 0x2224198886d0622) (w 0xe24220826f086e 0x2094239886113be 0x2bc43488851082 0x11dc42e40a19102)) (q (w 0x220405788690142 0x2bc23688688143 0xcc460143119102 0x11cc42e8861086f) (w 0x2204057886908ee 0x199418888650712 0x1172050c0a1186a 0x31942aa40af884e))))) (q (q (q (q (w 0x193c32f83118ab6 0x21060738ca48713 0x19f42ec86bf0d35 0x199c21f486d8cca) (w 0x1b044994871897e 0xe4428d4885897e 0x277e27f86b29113 0x2b7618b831315e1)) (q (w 0xaaa578c2290389 0x1dc1bd4135826a 0x2e9c1de834280ef 0x6c3a842ab86f2) (w 0x309645680170022 0x116c22e83611761 0x3ac3a84bb18cde 0x90c30b4c2781ca))) (q (q (w 0x30d6335856c985f 0x15bc2b8866f06c5 0xebc23d838a9877 0x2d463378b50989b) (w 0x317e301866b0ae9 0x319616a82db12fd 0x1a8264ec03f0389 0xb32650c2cb0d9a)) (q (w 0x502657c0db01c2 0x100c00b42a5854a 0xa841094cb387f2 0x1a7c34d822f0543) (w 0x23d40088b96996b 0x941668c4c972f 0x9fc34882810d1e 0x132c25c8b96989b)))) (q (q (q (w 0x21e643c8280996f 0x2f0221bc669086d 0x261a5e0c66d084e 0xa940b14cb98212) (w 0x26be15c89ae9977 0xadc3484cbd8ce6 0x23ac1aa8a28997f 0x15e454c8a750b12)) (q (w 0x258e25e89629453 0x1bd40808ae90381 0x1bd638387030dba 0x1852660c21f0d25) (w 0x9fa661c24f07d6 0x1f22660c2b71982 0x3316085879b1242 0x159a03fc3b100fd))) (q (q (w 0x170457c43b18be2 0x33262078634998f 0x2e2665c421182d 0x2a0c3f44ccd8336) (w 0x333e0d1834506aa 0x1f92668c66f173d 0x164c3ea87e918ba 0x15e43e0859d0b12)) (q (w 0x6940d1828e98bb 0x5c00d873699a7 0x27aa66bc01119ab 0x1a8a66cc6030cd6) (w 0x1cda66dc5c1055a 0x14fc59f4cdd8852 0x337e2c487e8967f 0x1172670c65d08c5))))))))) (q (q (q (q (q (q (q (q (w 0x68c1d84ce38cba 0xf9c00b43b1834e 0x15c41ec8c3a99cb 0x1b1c30186d89877) (w 0xa1415c87768db3 0x6840d280d701da 0x173c19442858f8a 0x684001854b0a92)) (q (w 0x164c3fb4ce7834e 0x1bac3908ce70f82 0x69415c828301c6 0x1f140d080070006) (w 0x1f5460b87e504fe 0xa143e281a1034a 0x2c9a390c7d90dd7 0x334c07a8ca99952))) (q (q (w 0x63c3fb87c10b3a 0x9fc15c87770f92 0x1f640d082850e42 0x69c3e286470832) (w 0xcc42234285834a 0x182463547218cd2 0xa3c07f82e298d7 0x1b9c3e487151826)) (q (w 0x2b0c3e042e381c6 0x6940d182e28e2b 0x7f40fd80070006 0x19cc141827f0572) (w 0x1f140d081a5050a 0x1e14787c88007 0x1fda0fdc3b70aa9 0x2662001c00308d2)))) (q (q (q (w 0x25dc3e441fd855a 0x17a2142c7c50342 0x1f92171c3c50462 0x16642c987f314c2) (w 0x1ddc263869e9333 0xa0c13f80df055a 0x339e3e281a1034a 0x9fa50cc0d71431)) (q (w 0x6141868ce9855a 0xb443e281a1034a 0x1e6c609871504a6 0x6940d1828f01fe) (w 0x33ae3058a8c8e2b 0x16644cc8c770fe5 0x9fc156830d0f82 0x6843f6819f0e2a))) (q (q (w 0x61460982d10f8a 0x68c14780ff0f36 0x1fdc00187fb034a 0x1b3c23687e08e2b) (w 0x1c543fb80030ff6 0x12fc5ed8a8a8007 0xf6c29b47158cce 0x5c0ce8c831333)) (q (w 0x19fc39b8871077a 0x1a7c07780e70cba 0x1fb41568715180e 0x1f22545c4bf0cce) (w 0x13fc29840038006 0x13dc0168cd497b7 0x1f743f684c70322 0x31745934c778006))))) (q (q (q (q (w 0x48c03180550f82 0x1fdc00187dd08be 0x3d466987c898bb 0x1ddc0c78c5d19a7) (w 0x69414180d701be 0x193c32487c50342 0x335a62ec6670fb2 0x3d40034cd58fda)) (q (w 0x335e03c837e800f 0x41c3d24ced866a 0x262c2138ce48f4b 0x434029895f08b6) (w 0x15b467687a50e6e 0x1fb4337853f06aa 0x1ffa39bc0030fba 0xf6c00b8bc10762))) (q (q (w 0x1cc22d83811316 0x1f743f6810d06ae 0x1cdc3f485810006 0x16041d84ce58fee) (w 0x337422f43b18fee 0x68c2b4834519da 0x33943fb8581034e 0x1fa41d887ff0cda)) (q (w 0x1c00187dd0e6e 0x1f02003c1a50346 0x262c66ec063164e 0x2f044de850f19aa) (w 0x68c53d8ccf0bde 0x1fdc00387e50b1a 0x1f741d887ff0cda 0xf6c66a4ccf8006)))) (q (q (q (w 0x334c4af845b084e 0xd5466e83811316 0x333c3f480030fba 0x1fdc00387e50b1a) (w 0x13f45358c76800f 0x1ddc22e84c70322 0x339c06f86530cba 0xc3ee8a8b0fb2)) (q (w 0x68413f82ad0506 0x1f82545c1a50f8a 0x1fdc6698a8b08ee 0x1fcc00387d51517) (w 0xf7430c400798ba 0x1f5263bc6330c76 0x164c2ce87e50e6e 0x18c0fa47378fee))) (q (q (w 0x1e6c0c28ca8999f 0x33643ff879b85ba 0xa0a654cc1305a2 0x69439b8ca901ae) (w 0x1f2400387c50342 0x177c58c4ca98f82 0x18242848a8d19aa 0x67c4f58acb0c16)) (q (w 0x339600187dd0fda 0x1e6e3fb85890f35 0x1e6c3ff866d19c9 0x35c00187dd05a2) (w 0x1fa43e089cd050a 0x1f140d187c91952 0x24f2003c00718ba 0x334c003479b8842)))))) (q (q (q (q (q (w 0x32a601f833c800f 0xab4129818f0619 0x102431d4ce585a2 0x19745214ce78bbe) (w 0x1f542d0895f15f2 0x9fc62e82ad1516 0xc3ee81a1034a 0x334c00385790f8a)) (q (w 0x14242878cd49487 0x1a7c4b286b30782 0x9fc2b382ad0bde 0x69c0d081a50346) (w 0x19b400385790f8a 0x1ffc33e80030fba 0x1fcc52187e90762 0x130c53543b198ba))) (q (q (w 0x2984663869c9487 0x317422e82ad0cba 0x6840d28cd304fe 0x15e43e280030fba) (w 0x15a2535c3b1000e 0x19bc3f48cd316fe 0x1f740d381a314d6 0x29ae00385790006)) (q (w 0xd32545c4770fed 0x159c3a383d30e4a 0x152c1d685d50ad2 0x1f9457c87e903e6) (w 0x1f542d285a30f82 0x68400281a31516 0x1c2bc8003034e 0x163fd83b10c36)))) (q (q (q (w 0x311a003c2cb131d 0x335426183d38812 0x143f084fd09ee 0x1f743fd83b114d6) (w 0x339460940058006 0x1f043e481f10763 0x68c669812300c6 0xae43bb81970342)) (q (w 0x68413f87c5000a 0x2c1a0f8c7c5034a 0x110c0ab84410cd2 0x1fa44af87d48bab) (w 0x339456185890b3a 0x33143e087c91826 0x35c3bb81f10fc2 0x106413f82850572))) (q (q (w 0x6840d286730c8e 0x1fdc00187dd034e 0x2b0a0d3c0050f8a 0x94c5ee87c119be) (w 0x9fc16882ad061a 0x1fb40cf81a51826 0x1ffc3e287f70342 0x2d820cfc7c9034e)) (q (w 0x26ec3bb41a781de 0x6840d2819f031e 0x1baa0cfc0050f8a 0xc3ee87d90842) (w 0xec40f9400388ee 0x9fc3e087c90b32 0x282c3bb81a10346 0x6943e2819f0fe6))))) (q (q (q (q (w 0x1400187f7000a 0x166466e40038fee 0x25dc06b81230f82 0x1f140d08cd30f92) (w 0x6743fb819f0fe6 0x110a001c0030fc2 0x1fa2002c4c10cd2 0x1fdc2bc85890e6e)) (q (w 0x334c185419f8f82 0xa0c06b8b2700c6 0x1f140d287c10006 0x14f2001c19f0342) (w 0xc5c398419f862e 0x68e18b87348343 0x313a0d2c3c518a9 0x1afc66c41f18d86))) (q (q (w 0x1e3668006850b 0x29ea18bc57d1505 0x9ac59443b18afa 0x1bae3348c048a7b) (w 0x2e12392c3b51835 0x12dc3b247318cca 0x1cde2c28aba8e6b 0x2cba2bdc57b15e5)) (q (w 0x166451447658afa 0x1d262d887488eef 0x2b023e0c66b16f9 0x15fc5b947c58afe) (w 0x85e10b8b488f93 0x146628c83970a39 0x14762b886550ae9 0x2caa2b8c3930f81)))) (q (q (q (w 0x164c46c4575874a 0x6e44bb47c18b12 0x125c24f838a8fab 0x127e00d8b86892f) (w 0x55a3ecca5b17e9 0x1f7635082e385c6 0xa5c05e8b2d1381 0x7cc141827f046e)) (q (w 0x75413789cd051e 0x86413f47e18006 0x75413787e103e6 0x1f8401082828fc3) (w 0x1f860fa80a104de 0x6e429d81d50afe 0x1fa63e285b30fcb 0x16cc38185c70c01))) (q (q (w 0xa0a3a7c0030e9e 0x1b044de41bf837e 0x1fce0ea828e8fdb 0x14da3fbc3bd0d41) (w 0xeec65447fb8822 0x263e4f185668fff 0xcfa11cc239046e 0x1546639803f0aa2)) (q (w 0x20424ddc5c30d25 0x270642588cb0f8a 0x103c26081970a6d 0x41c3ab49e38da2) (w 0x2c0794a0b821a 0x1cf427a4a298026 0x9dc14744f58e0a 0x138c4634a6b81f6))))))) (q (q (q (q (q (q (w 0x13843df4a7b89ce 0x226a53dca7b0f5a 0x164655388df0b22 0x29ea4e3c9c714a1) (w 0x197432b84d90d6e 0x1d740ba877494f7 0x5c40b9875a8ebb 0x11dc447475b8eba)) (q (w 0x6c3af475d88da 0x1dc63b880170022 0x118a4ccc9990a61 0x188a541c66d09fe) (w 0x14ca545c235047a 0x28ba553c3f90a06 0x10cc4314a2f85da 0x164c2e18ab51086))) (q (q (w 0x8b41504abb8372 0x25cc0a781510496 0x12c081424b82ca 0x116a150c28d0516) (w 0x116a4b9c05b00be 0x25fa560c05100aa 0x152c2a483ad0b8e 0xd545164ac38006)) (q (w 0xccc03b4af38cde 0x2c0388bb280ef 0x19e427486aa95f3 0x2c9e49386ac960f) (w 0xc27484ed12fd 0x102c200801089d3 0x297c2f3869a9653 0x28c60018a309657)))) (q (q (q (w 0x2ada43dc00310f5 0xc3694ab78006 0x2600180088da7 0xb324dfc003137d) (w 0xc36b42cd8006 0x1b7600186dc8daf 0x1c22383c0030e0d 0xc38147098006)) (q (w 0x1b6e00186da8e07 0x7fa37fc0030dfd 0xc14c41ff8006 0x25fe001897e8533) (w 0x1c8a130c00304c1 0xc63247238006 0x21e600188789693 0x32ba5b9c0031899))) (q (q (w 0xc37a4b7d8006 0x1bd624085168007 0x2dfe07280eb1105 0x7725c2c33306fd) (w 0x146a37dc6dd0df6 0x168459f4b878902 0x22e40dc880e967f 0x8ac11186349767)) (q (w 0x1b8e36986e297eb 0x304e0e086dd0ded 0x202260dc3f10c45 0x233c00d8011002e) (w 0xa3c3218566989b 0x76416d89cc989f 0x5540ae815698ab 0x5761dd87f682ab))))) (q (q (q (q (w 0x2f9a3fbc1b90505 0x8bc0ab4c5d99d6 0x123c0a0422f8462 0x2b0409140d381a6) (w 0x2b044ab448f821a 0x12ba4b9c10d12e6 0x116a632c7010e76 0x304a654cbb106ca)) (q (w 0x304e13f8281004a 0x1d413180830161 0x2a5411e89cc995f 0x12a424d8b4912fe) (w 0x187a662c2b70562 0x331e2fb86ab079a 0x334e25580df13f5 0x2a8444784751145))) (q (q (w 0xccc077844099ab 0x1104017837a99b3 0x78c2bb4cdd8666 0x33962c9881899bf) (w 0x22645b585a11885 0xe4c2dd847508d2 0x33ae2de839d0732 0x16e42dd840f0c61)) (q (w 0x16fc332869c99db 0x16846474cef8b72 0x323e2de85b90cd2 0x16e42df86670d39) (w 0x155c64e855499e3 0x16e4103866919e7 0x339446e85790b7a 0x33d606b897699cb)))) (q (q (q (w 0x7e267bc59f0add 0x11745b54cf98372 0xe641c984d909de 0x7544e64cfb873a) (w 0x33fe2c4881899fb 0x1552379c6730de5 0x16f42dc83310cd2 0x81c64e85569a03)) (q (w 0x214a64ec5bd0b72 0x226403581f703aa 0x206464e85a51a07 0xe4c1ce83990ee2) (w 0x226403581f8993b 0x15542ae85a50362 0x20642de85b9193a 0xe4c1ce83990ee2))) (q (q (w 0x23e467f826b04a6 0x34162398c4c993b 0xe641c985a519da 0x22b41848d03073a) (w 0x23e467f8c9d0cd2 0xe4c129826b0ee2 0x1dc640c839d0732 0x19b464ec469117d)) (q (w 0x33b62dd85bf0d6a 0xfb467fc4d90a69 0x17c433986230d56 0x23d42c28ced1202) (w 0x341447c88ad1032 0xc1c17f8cef11fa 0xe641c98253115a 0x23743b882f7073a)))))) (q (q (q (q (q (w 0x16aa183c8f90612 0x16e42ab855d0662 0x7ca676c6690b7a 0x6c42c2885303aa) (w 0x1584129830719da 0x206446e877111ea 0x1dc62e5897e860f 0x94c0f981b9106d)) (q (w 0x33be1a2831699db 0x15fc42981d519d9 0x7da183c3071032 0x65c26b4ced83aa) (w 0x1ad2681c52d0a6a 0x168c1364d058cd6 0x341e019833e84db 0x1eda684c41f0c8d))) (q (q (w 0x342e26c8501122e 0x2f9a686c0d71539 0x1640b54be78cd6 0x2582687c01300ba) (w 0x11dc45688cf0842 0xd54337889908ea 0x130466c831a9a23 0xae40918791020a)) (q (w 0x25dc13f806301ae 0x237447e81b903f2 0x22b46478ce5180e 0xd8c2368469119e) (w 0x214c1378d11117e 0xc2417f881911f2 0xe643f88185106e 0xc1c47482530b72)))) (q (q (q (w 0x240451d88fc9a23 0xbfc6828c0710a6 0x16e42dd85bf0612 0x1edc18388e905ee) (w 0x23e2689c8bf1a22 0x22fc68988cf08da 0x345623488f89a27 0x22fc6898d17915a)) (q (w 0x346626b85309a27 0xb7448b8c1919f5 0x214c48088fd04de 0xbfc41b8d0519e2) (w 0x16ec2df84210612 0x19bc68887b705ee 0x33ee18388e91a26 0x33ec456847511f1))) (q (q (w 0x23a468983551132 0x343c3db4cfb860e 0x226423788f89a1f 0x33ec1b08359117e) (w 0x30f267dc30711d2 0x15dc3c886490cae 0x9fc0e680d70572 0x23740dc81f312ee)) (q (w 0x33944678899191e 0x9bc47e846d08de 0x33c440c88f910a6 0x16ec18482ff106e) (w 0xc1c47482530b7a 0x16c0f14c3d99f6 0x10842bb845f19cb 0x16ec61e88bf0cde))))) (q (q (q (q (w 0xc1c47485bd041a 0x327447c4c3d99f6 0x2be40f14c9d8cde 0x2264467826d0822) (w 0x23e423a847319d6 0x22b464e85770ada 0xc1c4748cfb187a 0xe4c10685bb040e)) (q (w 0x32418d426d8b7a 0x39418d4307807a 0x2be60c6812301d6 0x1a6a299c4c10a65) (w 0x30f62dc85bf0cce 0x21c24f4c9e90515 0x108460e4c9d8842 0x1522675c4bf0cce))) (q (q (w 0x2262678c21d0442 0x15f42c388dd1a02 0x16fc33689de99f7 0x75436f49df8b76) (w 0x9cc55b4d018afe 0x19a42ab4d1184e2 0xd34166872c9a27 0x1b6371806c8e5b)) (q (w 0x1b8e33a849b0d19 0x48a68dc10b08b5 0x322268ec45f17be 0x17d44bf4c8980be) (w 0x170c0dc8c0e9a3f 0x348e339868e9a43 0x159a518c4991461 0x19d44bf4d2583d6)))) (q (q (q (w 0x171c2e2897e9a4f 0x34a602c83648b8f 0x712695c1b10ab9 0xab41404d2d8076) (w 0x34c618181569a5f 0x1aaa699c27104fd 0x285269ac4e50bf6 0x1b6c3a34d378982)) (q (w 0x34e655b85688e8f 0xc9e0dd83270a95 0xd2e0eb834b062d 0x237259cc6671671) (w 0x10442974c8f991e 0x1c0c0e986d69a77 0x19d423d868c9a7b 0x349e33b8d269a7f))) (q (q (w 0x350633b82b10d1d 0x1c0a61ec4bf1879 0x8644bf4d438bf2 0x351e3398a249a8b) (w 0x16f42dc86650ab9 0x1be637f86f89a93 0x172434683a50c3d 0x323e6478898874b)) (q (w 0x11026a5c2ad1a19 0x131c6314d4d8066 0x2a7441b4d4f8d9e 0x192432789609aa3) (w 0xab4186869d05e6 0x37c68a88bf1aa2 0x22b44298d4f0f22 0x8342df86cf187a)))))))) (q (q (q (q (q (q (q (w 0x1a9c13685b90422 0x27fa179c19d106e 0x11bc44c4c3d81e2 0x345445684410662) (w 0x125447c81b911ba 0x2a7413f881901ae 0x23f413786730d22 0x3456429883705e6)) (q (w 0x18c3838ae703f1 0x36c07081230dba 0x21dc2d780d704fa 0x1c6c0378cb890ef) (w 0x55c09580390d76 0x1304076844102a2 0xae43c88d17040e 0x28ec3db8d15055a))) (q (q (w 0x20dc17988fd033a 0xb743db4ae790a6 0x345607a810b051a 0xdcc20a80751951) (w 0x14bc24786d10246 0x2a7424a80d70a62 0xe641c987f10d22 0x333a1c9c45b033a)) (q (w 0x9f443b812303a6 0xb74687487781ae 0x1c6c4748cfd05a2 0x1fc407580e51762) (w 0x345422d839d0422 0xdbc2ac421184de 0x193c22e439d86ea 0xd94019866f0aba)))) (q (q (q (w 0x6e446e839d1952 0x16e41cc87f10362 0x283a1ccc45b0b7a 0x23a4456839d8cde) (w 0x7d44bb81d510ee 0x123c09180630732 0x20dc1378d150422 0xac415c87911032)) (q (w 0x342c68a8393056e 0x214c1378ae7117e 0x67417988fd0ce6 0x1eda108c8cf106e) (w 0xbce16882ed1262 0xe4e0ea80ff051d 0x341428388e90f6e 0x16ec2df82f30d72))) (q (q (w 0x2064429826f0d92 0x84448088cf106e 0x22fc36489de85e7 0x233c108890105e6) (w 0x23d466488988423 0x16e42dd85990b3a 0x15e446788f904da 0x159a108c8190422)) (q (w 0x17c4512826d8c7a 0x23e4236821085e7 0x16e603d80b88733 0x1a7238dc1010dad) (w 0x8fc2b347b78c92 0x11542bb47f18476 0x75433686bd11d2 0x339468a828f1202))))) (q (q (q (q (w 0x8342dd85bf01ea 0x83642988190b7a 0x11cc44c8ccb1159 0x9fc0dc88dd08ee) (w 0x20dc1378a9d01ae 0x22fc10888f910a6 0x2b1a2dfc8190732 0x7340ea88e90cde)) (q (w 0x8422ddc5bd0b76 0x1f822dec8f908e6 0x23743f0c1b90a76 0xcc46a44877982e) (w 0x6e415c88dd11fa 0x3b44bb81c50f22 0x20dc10380d701de 0x214c2dd88771032))) (q (q (w 0x11dc44c895f11d2 0x20dc2df82110b5e 0x16f4456842111f2 0x81e1cc88bf1032) (w 0x3d414682d10419 0x81c429826f10a6 0x81e41b8399117e 0x1b5a106c6650aad)) (q (w 0x1674647421181c2 0x22b467d88e90b26 0x81c2bc88f90b7a 0x1b0455c42079032) (w 0x16be31e86ac8733 0x1c422ddc61f11e5 0x8642dec2bf03fe 0x2d9c1638a968b7f)))) (q (q (q (w 0x1e4636589748e23 0x20662d1840f06f1 0x18ea41bc403172d 0x25e2429c5d90b4a) (w 0x9741fb48778d9a 0xd240e8897e87ef 0x22b60108b4e9133 0x22fe010802503f1)) (q (w 0x16de2db85b50c8d 0x1c0a467c5a318bd 0x273c47d48dd84aa 0x19ec57a48e98b62) (w 0x23e616a8bf691eb 0x6e413781b30abd 0x19ec14b86ae8abf 0x240610c81f291fb))) (q (q (w 0x167c301853f1869 0x2b1e397819e93bf 0x25d20cfc19f0c8d 0x95c3814ae78322) (w 0x126c3994af584b6 0x96446e4b4f8952 0x8d403681f491bb 0x28436b870311ba)) (q (w 0x2d9e1588d3291bb 0x7ca1fbc3f70c3d 0x23760508ab711ba 0x2ade07081b712ed) (w 0x2fde145829d0c8d 0x2b9a61ac63f0d19 0xdc5784c5f898e 0x235a647c55d15e3)))))) (q (q (q (q (q (w 0xa1a664c6c30d9e 0x33da667c1b3056a 0x33de335853f0c06 0x31609380f90189) (w 0x3e641786cb1071 0x49e35485f1033d 0x15520cfc65b0aa9 0xb2c3be46a98b3e)) (q (w 0x342e2f381c499f7 0x17bc3218b310d71 0x343e0ea8a370ad2 0x2462354c53f0d51) (w 0x81c1094919840e 0x26610380988427 0x25124d3c207134d 0x81c1624945840e))) (q (q (w 0x270e10389c2858b 0x2762160c2070581 0x81c54649d9840e 0x276e10389da951b) (w 0x98a008c2070021 0x81c00b4263840e 0x6e103801a802f 0x2a124c2c2071309)) (q (w 0x81c5c44a85840e 0x2dc61038b709713 0x2f725c9c2071725 0x81c5b24bdd840e) (w 0x266e103899a96cb 0x32ca65ac2071969 0x81c5944cb3840e 0x92e103824a9653)))) (q (q (q (w 0x1b6224fc207093d 0x81c65746d9840e 0x81e1038c5c995f 0x1faa5fbc27517ed) (w 0x1f9c40087f519ee 0x94c0f94c5d8356 0x6743c54d158362 0x2bd43114d17831e)) (q (w 0x352600888269a67 0x13d215ec6db0579 0x13d65a4897f05a6 0x2b26a8c63f0d1d) (w 0x6c3e740ad82f2 0x6c3aa41798022 0x6c00b87d29aa7 0x1b1c4684d558022))) (q (q (w 0x5c6a44d578d92 0x17742ab4d598036 0x4400d87409ab7 0x25b60c2896c9abb) (w 0x4240518cbb02d1 0x357e04080409977 0x27626b0c63f04fd 0x1c240d14d638c06)) (q (w 0x4400b8d529acb 0x35866b086909aa7 0xbbc35c8cc302d1 0xbbe4ed82130cd6) (w 0xbbe17782f11845 0x15324edc0790e81 0x3ac4044c238b86 0x4b41094d6781ca))))) (q (q (q (q (w 0xb140ab8151010a 0xf841f186b2810b 0x5c00e4d6986ce 0x92a6b5c0110036) (w 0x5c6ae424b8256 0x5e600b81789abb 0x92a6b6c2d102d1 0x17e4356424b820a)) (q (w 0x92e00c824a9adf 0xc326b8c5f90c41 0xa9c2b74d739726 0x35d66618166854f) (w 0x35de08281091105 0x221a6bcc4b5110d 0x35ee28184f9098a 0x18da6bec505110d))) (q (q (w 0x1b2c2484d7f8c1a 0x28f62f88a3c9b03 0x28326c1c5e70425 0x10d429649e593ca) (w 0xe341c883b70a6e 0x35c221aca5f0d36 0x17243b84d85962e 0x12d4262801a8ee3)) (q (w 0x2b0e31e8ac29b0f 0x3626307866b0fd9 0x15626bcc4c51af1 0x221a6c5c5db065a) (w 0x134a6c6c4f90a06 0x130c6ac4d8f8902 0x330c35e4d918966 0x100c4434d9382d2)))) (q (q (q (w 0x192432a855a9b2b 0x12a424d897e9b2f 0x1d1e3a385d28937 0x14da6bac66b1ae9) (w 0x101431d4d998812 0x26946ba8a2e9b37 0xed465888870d06 0x1ae40c585310a6a)) (q (w 0x221a517c2ed0a0e 0x4bc0a74d7589f2 0x367e29c856e9b3b 0x368625984c3110d) (w 0x14c45e684b3110d 0x22726d1c89d1482 0x221a6d2c8d31482 0x1f726d3cbcd09f6))) (q (q (w 0x61c6d14da9899e 0x36946d34da391a6 0x234c0c3889d1b46 0xcb40cf869a9b47) (w 0x16f20cfc6650bca 0x36ae14b8da7843a 0x15222afc1b70abd 0x36be29d8dad8372)) (q (w 0x1adc6d8c1f11231 0x36d616589489b67 0x19f435a83e71571 0x7740de86f89573) (w 0x7762598d5c837b 0x356237ccccf10f5 0x7f44214db78902 0x181428e4db9850e))))))) (q (q (q (q (q (q (w 0x36f62f089189b77 0x7126dfc18b0f3d 0x36f44b24dc1844e 0x181431c4dc3850a) (w 0xc3452c8b929b8b 0x17e42fb8ac294b3 0x2b0e47a86b10d5e 0x19942aa8d0b0ab5)) (q (w 0xa146de86329a17 0x220a6decbdd0c06 0x16c2b94dc780e6 0x127c1fd863a9b93) (w 0x155433f8b93065a 0x164c464449f8aae 0x29d45f24dcb9022 0x373654c880a97cb))) (q (q (w 0x2984398865b093d 0x2f9a24fc5d90cca 0x16344644be78c22 0x164c4184dcf91a2) (w 0x16644014dd19006 0x16644754dd39072 0x1b3440d4dd5902a 0x376654e88569baf)) (q (w 0x168c6de4ddb81be 0xb2448c8be69b7b 0x169424f4be7951a 0x214e2078852893f) (w 0x6c00880170e89 0x18cc3038a8c9bbb 0x1cc63988b929bbf 0x272a6ddc3511b75)))) (q (q (q (w 0xfec6e249cb865a 0x37862f082129b8b 0x221a6f1c5a31139 0x5440ab812f011a) (w 0x371e03c8dc6811b 0x2cba619c6051865 0x12ec3514b2f8afe 0x29040ee4de58cfe)) (q (w 0x9cc1388d3883bb 0x167c5fe4d398c86 0x360e3408d8297fb 0x379e2f284cf0d35) (w 0x37a634d865b19e5 0x1a826f5c3b714bd 0x360e162869f1b06 0x347a6f5cdeb0d35))) (q (q (w 0x35d42984d1f8be6 0x37b60d9827e9aeb 0x156a4f3c0eb13cd 0x1e419a81230076) (w 0x19e03381f68ab7 0x2b4a6f7c06f1105 0x3b46134ad38072 0x2cfe3378b3e984f)) (q (w 0x362a4b6c14512d9 0x168c6dd4d8b8b4a 0x31662bf8c589b77 0x317a673c6cb19cd) (w 0x60469b4c5f8d96 0x66e0cd8d3a9a6f 0x30ca429c6cb10a5 0x19946f34c338b46))))) (q (q (q (q (w 0xc5618a89be9bcf 0x33b24dfc5811501 0x2840364a818b12 0x31620f80c480db) (w 0x32ba20fc6651b05 0x4c65d4caf801e 0x1dc62d887709977 0x28ba2e3c5b10b8d)) (q (w 0x16cc68f4a2f8d92 0x8e60ec823899db 0x36ba388c2ed0e21 0xc4c44c4d1f8afe) (w 0x22660cc8cae8627 0x32ea657c2b919a5 0x3941254cbb872e 0x1c4636387108497))) (q (q (w 0x23aa669c1871799 0x37822c5c59b0b16 0x360e34f86a10d02 0x183431c42c5858a) (w 0xb4467e4daf87f6 0x19fc25984349bc3 0x35f627d8d7c9be3 0x424adc5a512b5)) (q (w 0x25926f9c40307f2 0xbc40b54adf95be 0x37d6097816485e3 0x1eec6fbca8910ad) (w 0x234c3678da31bf3 0x20ec485846708ca 0x35d64cc8d749b47 0x36846fdc5031795)))) (q (q (q (w 0x1b0444e8da51aea 0x368c0ce86c191a6 0x35d6233846511a6 0x48a33cc67912fd) (w 0x37c3c64da380ea 0x6c6a44da59062 0x140c6a4c4f9130a 0x37fe35d81569bfb)) (q (w 0x1f04409857d1029 0x20442c488ca9c03 0x16042c4881a9c07 0x20442cc88d09c0b) (w 0x2a645fc8dcc9c0f 0xdb41d9833c97f3 0x329e1fc8ca69b9b 0x33ca6bac4691ae9))) (q (q (w 0x382629f8bfd044e 0x1faa4b5c96b1195 0x29b2705c7e70afa 0x6ac0d788010c06) (w 0x196c326869e94db 0x1fd42c687e69c1b 0x20e42c088329c1f 0x384e27c8b969c23)) (q (w 0x25fa6dcc1b91b71 0x163c4214e15960e 0x77e02381de9c2f 0x1a6a70cc67f14bd) (w 0xec5ec4e1b8cfe 0x1684198891d1a16 0x13246ae4bd98a7e 0x13346314e1d896e)))))) (q (q (q (q (q (w 0x387e5f3894898c7 0x14c2710c03b0881 0x252c3dd8a411afa 0x24ca4a5c8d30d9e) (w 0x2886333867d1442 0xb14711c2650619 0x164c42142c58596 0x389e04e81689c4b)) (q (w 0x38a625984c31849 0x38ae29f85a11239 0x38b625b84c9110d 0x197433f8ae3110d) (w 0x12fc263878695c7 0x38c61de843e9c5f 0x38ce15782b50e0d 0xa0271ac3b3067d))) (q (q (w 0x3a44fa4e3784e2 0x38e61ee857693eb 0xe7c00b801b0631 0x219a71dc33b066e) (w 0x6cc0014e3d8642 0x27dc4a24e3f8372 0x38fa4fbc19305ee 0x24c271fc0a104de)) (q (w 0x10ac00d4e4185a2 0x12dc2648d589c87 0x1b4c37380e29c8b 0x17346a146d38142) (w 0x2bd41f786250c46 0x5f404243ef8e66 0xb6c0e789cc810b 0x15dc1f580608b9b)))) (q (q (q (w 0x3bc404435f86be 0x1ac0fb46e781ce 0x2540594d4384ba 0x25e04b80b08167) (w 0x35f4723ca890f75 0xecc1ee80169c93 0x4060808ae89c97 0xa34357844f024d)) (q (w 0x1b7416a867b16ba 0x49e13781010abe 0xe7c18e831910e1 0x102400b80110036) (w 0x25d429b89990e6a 0x674227c6cb097e 0x6e450f8aac95d3 0x1a6c46485c1143f))) (q (q (w 0x35c5574e4d8922 0x199c6dc8867155f 0x219c50c82869c9f 0x2da63848b689433) (w 0x394606c80dd0db9 0x38ca729c33f10e1 0x19945fe4e519ca2 0x395e1378aac9cab)) (q (w 0x297a0dfc0dd037d 0x9cc3914e59896e 0x108c21f4e5b850e 0x1d6272ec667096e) (w 0x2f9c6e14e5f81ce 0x39861ed86369b87 0x12dc34c88750a2d 0x167c70445178d72))))) (q (q (q (q (w 0x382655688e090eb 0x218a731c0d71b71 0x24641034aaf955e 0x108c33142078592) (w 0x39960d681af073e 0x1a72733c23504c1 0x13346334e69855a 0x19fc2484c678cce)) (q (w 0x182461885169cd7 0x12dc17a82ff189a 0x2ee44368b19110a 0x113a28bc5d90cce) (w 0x145c46b8c070602 0x3932180c5d90896 0x145e3338e4f0cba 0x111c436c32110c5))) (q (q (w 0x1a7c350865d0b82 0x36e406b8517055a 0x9bc42545178cce 0x4047284c0784fe) (w 0x393613785cd12ee 0x301a727c46f1121 0x39b646688691c9a 0x39be40881b91096)) (q (w 0x393a738c65d087d 0xb242ec8de90b4a 0xfec7274e738cce 0x1324626860d0c6e) (w 0xbfc5468e73096e 0x232a17fc7e30bb2 0x253c5fe830d1bc2 0x212c7368a890362)))) (q (q (q (w 0x1f8c33382ff0e62 0x1764631878b1022 0x111a17fc82f11a6 0x35fa223c55d1a5a) (w 0x18361618a8d1726 0x360a696c4f9186d 0xbb46184d7f951a 0x12dc2648c4c9863)) (q (w 0x199c60e8e529b07 0xcc44484e53897e 0x1794626846f1cba 0x39b646b8d831266) (w 0x1ebc4a7851505dd 0x9bc14780f501fe 0x232c41781d50fc6 0x212c4088ab90cd6))) (q (q (w 0x7c43f18db11cda 0x67448d41f191ae 0x199c33e8deb05df 0xc744384e6d897e) (w 0x38ec1cf80110036 0x12fc64184f9130a 0x10fa438c8850bca 0x1c941cf80170632)) (q (w 0x37c432e80ef01ce 0x67421a892d0a6e 0x25a21ac4bf0cce 0x98c04bc39b00de) (w 0xb0c546841501ce 0x1bac60e844315a6 0x397434f8c671656 0x1fd45cb867f0846)))))))))) (q (q (q (q (q (w 0x67429b87250cce 0x6744cc4885897e 0x37aa595c4bf15a7 0x12fc33382ef10e2) (w 0xfe42964df18cfa 0x12fc56984349ce7 0x110c1568c929ceb 0x394a649c6670d3e)) (q (w 0x199c6f587250cba 0xe7c18e4deb897e 0x226c2c288949ca7 0x160c40a458b8b16) (w 0x162e2c5881b1016 0x39de1ff85050a69 0x1f826c4c5031b11 0x11bc39147e183aa))) (q (q (w 0x2ab414380c10e47 0xeb42e08b19055a 0x6e41a58c590a92 0x393a060cd750a76) (w 0x2c843f0434b88da 0x16fc45f47e18372 0x10945f645bf8da6 0x39e666c84430246)) (q (w 0x110408481050631 0x232a73dccd91cf2 0x36f4060c82f0182 0x20443f1834b0cce) (w 0xec26decdcb1192 0x39ea73ecb2f03d6 0x371273fc0ed099a 0x39bc3c54dc58b46)))) (q (q (q (w 0x20444178517099a 0x36f446b88c91b96 0x8b45e4451788da 0xb246794bc9816e) (w 0x176424889790cb6 0x145c17f83009b7b 0x17c473e42ff88da 0x2abc6dc4301937e)) (q (w 0x61418645178cce 0x35c3904aaf85da 0x36e66008d6a8e43 0x372e47580f50fe5) (w 0xe0a740c07b06f5 0xa741704e8380f6 0x2d1214ecbf1144a 0x39c434f4b458ce2))) (q (q (w 0x7541794e718cce 0x3a1e0ea8c4e9d0b 0x3020ffc1ff0e31 0x232440887e317ce) (w 0xbfc2368e070cce 0xbfc23688d703e2 0x1c660dc8c068183 0x2d165128b45137d)) (q (w 0x19742d58331088d 0x170434d8de90cb6 0x111e3338561137e 0xd2c66c81c51c55) (w 0x3a26544884a9bd3 0xa0444880d30e41 0x1364321834702ce 0x7ac17985670ad6))))) (q (q (q (q (w 0x251404d8189180e 0x9743b58e890f5e 0x37a446585f1088e 0x20bc38c88c90586) (w 0xb243f18a8d0596 0x381c46882ad0182 0x1c86236881105fe 0x36406e81d70599)) (q (w 0x1d240d98ccf03e6 0x2c1c31183a70716 0xd2a745c5f1137e 0x199c29f8cf30b42) (w 0x7ac53b88909d1b 0x6245e48c0707fa 0x1dac744809f0f5e 0x17c4745825304ba))) (q (q (w 0x1a641e48e8d1196 0x232439084c91b06 0x2a343c5882f0e32 0x21a434382cb0592) (w 0x381c40887e3119a 0xab417f846d11a2 0x390455c409f8182 0x2abc335884b0f5e)) (q (w 0x6e41128b2f1196 0x7c42e088c90bd2 0x25941e082ff1022 0x235c33e869f1b06) (w 0x306236809f0cce 0x3040c4c46d105d 0x197428b882e8183 0x199c350869f0b82)))) (q (q (w 0x381c464809f1022 0x1c8a0f8c2ff08da 0x219c14385c504e6 0x11c6ba8a1f155a) (w 0x11e0dc81f90dc2 0x11c34cce4d1095 0x11e0dc88cd10d2 0x171430e82711c29)) (q (w 0x96c12b8a1f155a 0x21a40dc80470d32 0x360c41783c9119a 0x381c40888c903e2) (w 0x11b406082ff11a2 0x8f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,8449622212787215507604),(3,139104395829405),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,8117414157133615906949),(35,633901773084929547077847539741),(39,67103094448298091678449812),(41,9076843046387410083975),(43,113260906135695),(51,3837251556495415623687),(54,2656412220204165152772),(59,7859249834636969386117),(63,9887945740058838016004),(66,626464157218677831915835392145),(69,4462669916623847844076646281920645),(70,4462640200925449885942090529144952),(75,4442283510990026350577335271522436),(76,4422080338314117699579800034803847),(79,77380587516760991418228823),(80,67),(86,5841571674518847198156731424276488),(87,1108007568822427798),(89,62870046294216368882516103),(90,1153061708313116883),(96,77380587516760987190370391),(98,3209958665851207057427),(104,1466523),(105,116010960257179),(124,1157564199972110388),(128,391843407506776071),(136,999917328669073543),(137,117658348609669),(147,1416251145350842234205020179713939033307627524),(154,75564874335441879278280851),(158,1085491220020068512),(170,67405731857672160349945996),(174,1153060606586691772),(181,549711270910478344306795102350),(188,119860593524790),(196,123153423196212),(205,1013431976714641553),(207,77380587552798586611278025),(208,218259904036963),(209,224307217989731),(210,138554573168781),(211,623995532539951397781544075397),(222,17614340000011127101951973209923690502),(223,454892702778236933),(224,10773348923201055662084),(226,11544076420),(227,15302230181),(228,15302172813),(229,15302172804),(237,463901001544548359),(238,633901772974235567993786728488),(239,10847144912193109417993),(240,5152341178370962201361577613508743),(241,11678310534),(242,15436464295),(243,15436406918),(244,126455515504774),(253,73753035317191154398240964),(254,1153060607592603709),(255,1436706559140151340),(259,9408979023553701060770),(262,9335115478367811158180),(264,119989023840511190087385094),(265,102266259734690),(267,563007134804353069),(279,8744747577974843482260),(284,468430989786751023),(288,77380144857966262831538351),(291,12819161239),(293,8191345248616664244371),(304,33853833920188962826453008),(305,102266460979345),(310,554003234286264358),(317,12483715218),(322,1148557009375518910),(332,37782916774036839080493084),(334,787368252549702702412788514846),(336,84023517582450822507380754),(337,1013428127148531847),(338,981889732597473426),(339,5152341178370962201361576002699430),(340,609140252142313809124835680402),(341,71637415128354257066598598),(350,32038784983802034472189980),(352,103915527094429),(354,5192923329948073348981885446127773),(358,1842008532686258180),(359,138551150108828),(369,594282856124500891624589729940),(375,140202833838288),(376,5172564160201938812958670295548046),(377,4685981958661636603942),(383,77380587593328234008092759),(384,38387859393796452442218537),(387,7342691439533838475398),(389,141297311711368),(391,80273342496835),(392,9003056068993060733060),(393,17614360255194815450199064448174727207),(394,32039670540121858879045636),(395,544992186539229222),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(403,3837377684775725506565),(404,11953868503918762827780),(414,954875284611965060),(415,1026932878649892996),(416,1026937276696404100),(417,1026937276964839556),(421,123158725075031),(422,12027664488512367419398),(431,609136323133350497794323972231),(433,963883583378350214),(434,1035941177416278150),(435,1035945575865442438),(452,1044961021792911492),(453,15053020595190753755202),(455,923326993851793540),(457,3800421122591674408991),(458,932334193106534532),(460,9408979023552627589310),(461,986377388634980484),(462,1040453574143418518),(463,119860593524899),(466,4612235519711716900941),(472,544996034964398118),(485,468430992672694351),(489,1153054010859290829),(503,539028372989374371601827059867854607695913),(507,457358278718514239717263063601666773622825),(527,77380587539282836839481501),(533,9224371956933029240979),(538,5192925808548198156435245430907086),(539,1031445275377049801),(541,1099004217455689861),(544,120960574849172),(547,2854839791048728841946308225356791947117518896),(548,1130537661654278292),(551,1139543211977121952),(557,122060220711062),(560,1148536115969646727),(583,999917325514866823),(584,9445872513900143747292),(587,123314344747336099095494722),(589,2535563671855448907461402672087084),(591,77380587593330981982404770),(628,2576128491667288936085707345477676),(634,144295676237479092629783422816950273032236),(651,42540427859505032139119841441864917033),(652,1144037465621446814),(654,1071984270166769830),(665,77379554490085665703985309),(670,1148550408748392593),(672,15436906723),(680,604185166959516967586600624276),(684,1062977070777794724),(685,604184865318429932429323190405),(687,21103644531929143198848045331077283846),(696,9408924972109419585698),(698,563007134804615245),(701,572019281996062790),(709,131956832010345),(712,1080989268317249641),(727,69826371149886),(731,7181320242),(732,7674750854956036792462),(733,8854932610720404930640),(734,37480611392548597035008028),(735,1382790499314140931340552006288776257144504326),(739,279807395833728110513388732462),(742,571987392802971689),(745,13429734148748914294828),(746,544758000333995134207485255828),(747,13429788191944442740780),(756,1080994217999302828),(757,1135039063399170220),(758,1135037413527748780),(767,13503521126143398363182),(768,13503584177088541343790),(774,633901773564598933446817456290),(777,1144046262788341966),(778,1080995317645164718),(779,1144046262788145326),(780,1144045712428351662),(828,2576170584952838601561957374214188),(848,1153060608667254972),(850,1148536116574019782),(852,9003096605238333579460),(860,1153061708313116862),(861,108313439240333),(864,9408978976266580131912),(873,3099179116718851145732),(874,67102393472023290916814995),(875,1787965337157812228),(876,631425591254555267487008948396),(877,1751958533056086060),(878,1823994134176776196),(879,3837377660034230853670),(881,68726725238869),(883,1008923424519667808),(884,3252501),(885,1031445275242807497),(887,3350807),(889,572025879736934462),(890,8265145769249180598430),(892,2150098844208105591414070947512326),(893,252559716987521837668862312452),(894,3350823),(895,1769972931565568044),(896,14352044320389790793794),(897,1783483730447679532),(898,14499618272979467206722),(899,1819512527466643500),(900,1842030525603495980),(901,3984965149810598518789),(903,37783101295547713162223652),(904,77078097884006441846825117),(905,3350845),(906,9445872500154369015956),(908,8264596261364828643369),(909,119989097627488584571437060),(910,14315051745353585434628),(911,3252549),(914,1153060607123661005),(916,3252551),(917,3318087),(918,212949263467218831024366600196),(919,14942340130748496445506),(920,77380587593330981109899426),(921,14610298737421724516418),(922,9445872508950864896200),(923,4685981958111746252841),(927,80273342496875),(928,80273342496808),(929,1026900988382969956),(930,900800198816596040),(931,277331515939669825596911108140),(932,307042076661112988414421516332),(935,980486596373007170792585642030),(936,954843394345042004),(938,1134987379439861884),(939,1143994578694602878),(940,1080944183911415920),(941,711654512695975969),(942,117661166936161),(943,657604719426961424),(946,544994935452770340),(952,309519165997544756919495245870),(955,74357793311820262300000297),(960,1108007568822427783),(961,963850593599782998),(968,9335137992517053128864),(973,9002979499001624297605),(978,127008023060627),(979,711649014467035166),(987,9445872513900546457788),(992,1035953266741813289),(994,495452590638030889),(996,463926291520102436),(998,609136020754357694537387278470),(999,80273342496822),(1001,1035908187637710950),(1002,454893802491289620),(1004,126457259958377),(1006,5192923328738667914020240177209492),(1008,3837386693622234521641),(1010,3911173669917072728105),(1012,463926290647785513),(1014,9408979023553500029150),(1016,468430992672546863),(1017,463901001544704022),(1019,454892702778335252),(1021,9445746396615218036881),(1023,995412079304810661),(1028,1008886589873487968),(1036,8892371098750475092164),(1043,80273342496820),(1051,72543851193610551338541168),(1056,125908377215123),(1057,3984965149811403989012),(1065,9335137994716411928752),(1071,69218862368708617372147772),(1073,3984965149812410720297),(1075,3837377668281373466665),(1077,1085494518890438791),(1078,7268503610982702424105),(1079,76472860084835697019748486),(1080,9408979014206778679502),(1081,1026930674324283433),(1082,9003096605238333579453),(1083,1139543212245614780),(1084,2150098844208105591415719610859524),(1085,2150098844208105591415721020260358),(1087,8892362091552025682056),(1089,80273342496888),(1090,633901773527673929448258388080),(1091,119860593524856),(1092,9371954918370355814558),(1093,1085493419378811013),(1100,837764648178663557),(1110,468396903785209861),(1119,468400752277233669),(1127,9408924972109151125670),(1134,144297005627689582487645614026992335765508),(1140,138546988802140),(1146,69825297080351),(1148,69825297080375),(1150,69825297096763),(1152,3837197511650619736100),(1159,116561655308385),(1160,123159664599094),(1161,123159665344633),(1162,69827377741886),(1163,572025878461472799),(1164,140200551743650),(1165,1148541614803255456),(1166,8560320698775009566884),(1167,3837386676579804168214),(1168,572025878662799391),(1169,77380144857964065217847501),(1170,544759509646406076895413289100),(1171,67624126308374),(1172,572008833883758614),(1173,1013432525395492894),(1174,77380587588826834210037908),(1175,34088551882774),(1176,391847256133115935),(1177,9445881522748330311893),(1178,1148539965200285846),(1179,140202162692255),(1180,954846142989500446),(1181,1013428127551529110),(1182,9002970490153102114949),(1183,1067421288924741684),(1184,8744711522236567945300),(1185,9445872512251077689564),(1186,105014904504479),(1187,495453140528439366),(1188,1148557009576755388),(1189,9335043403724027068446),(1190,12950091770787864870978),(1191,10805313566),(1192,1148541614937571488),(1193,140202833838239),(1194,4464621033075656753200),(1195,64987179143083960426365063),(1196,141295700902008),(1197,76473561187226685007274180),(1198,74357498236005668642955430),(1199,1040449725517078678),(1200,1108009217821393055),(1201,9003024534998502449353),(1203,999917328266346631),(1204,9408852905719019782279),(1205,8486529217774857560160),(1206,10805813278),(1207,954868135906754644),(1208,990909029768831124),(1209,999917328266281095),(1210,9445818456959310438560),(1211,30240126828564),(1212,9445872508951536042172),(1213,139104663568468),(1214,139104663273524),(1215,262470492037476332793191841836),(1216,7933005284632488460420),(1217,9445872513898734330044),(1218,1148541615004549255),(1219,716158662482231432),(1220,81919253839900),(1221,1044947826982305928),(1222,1153060607593439420),(1223,4058752127206357917734),(1224,9076766473647195152519),(1225,10805313588),(1226,116559037857876),(1227,117658549485654),(1228,1153045214430617760),(1229,1031448024156020871),(1230,1013428126947205270),(1231,69825297342526),(1232,1153045213624926301),(1233,1153061707440586911),(1234,1153045214363123867),(1235,9445746390018014355616),(1236,118207634505758),(1237,83021986971678),(1238,1040445326731427912),(1239,563017030140600349),(1240,959379434061930644),(1241,905311496099233937),(1242,3579091739247529664529),(1243,1148536116775346377),(1244,936835043887792261),(1245,563012082607030332),(1246,9445881522749001547998),(1247,4686017992406793510960),(1248,1035951066980327520),(1249,623995533130310267332200071364),(1250,32989040255012),(1251,37783101313563761207377956),(1252,1139531116677685405),(1253,76473561146694288360972489),(1254,34088551882790),(1255,69827377856604),(1256,76473634987712128990462130),(1257,572024229194031135),(1258,1153025970023956541),(1259,1080989263283986486),(1260,633901471333153050184327495884),(1261,905303798645309480),(1262,8855464086055177527368),(1263,1148550411634647238),(1264,563017029805252677),(1265,1085491219550249117),(1266,37783101313563761207640132),(1267,8117414157133615865989),(1268,572008833883758630),(1269,9445881522749001547966),(1270,30240126844950),(1271,1098995421160382485),(1272,8855148793948214386743),(1273,1108003719926767639),(1274,66498779238544706425299091),(1275,62871190005867435479146638),(1276,68725651243059),(1277,563000534983155732),(1278,9003078578194030895300),(1279,1031445275242299525),(1280,67623992074260),(1281,77380587570812985120686244),(1282,139102516822173),(1283,66499000599473590939918484),(1284,382838957232504861),(1285,1144032512986611838),(1286,563017031214735452),(1287,1108007568553975958),(1288,563017031214342189),(1289,572024230469419055),(1290,8302025743298779676831),(1291,9003056068993060806820),(1292,544757996422839463842024857636),(1293,8302025743298712887456),(1294,1098996520874180756),(1296,9445881522747256512685),(1297,9445818464106941358256),(1298,572024230469492830),(1299,69521647356559219467255944),(1300,116558702747783),(1301,9076811512392852299974),(1302,1108009218089869510),(1303,1148549861475606648),(1304,21104030009139818081447655068085469228),(1305,66497856833789775383339156),(1306,4685981958109665878057),(1307,4058752127206894788649),(1308,38387564205356125449019433),(1309,572025877991710751),(1310,4686026999605779816518),(1311,9445746396615486808224),(1312,9445872500153832251552),(1313,9445872500153832145056),(1314,69827377872990),(1315,9445818456959444705440),(1316,9445746393866908729503),(1317,9445818456958974943392),(1318,9445746390018416705693),(1319,9445746396066401747101),(1320,563017031214735420),(1321,117111142907997),(1322,69827377725500),(1323,896273507364388902),(1324,42540367064262750699290301648612876445),(1325,1035937873579024425),(1326,283148828649031044570163163281741008912516),(1327,633901773896676373164203933900),(1328,9445872513900143747260),(1329,8855473099851636269140),(1330,77380144830940816776732848),(1331,77380661366797577248817318),(1332,8781690634858913120422),(1333,47832447107091),(1334,1085495069048594558),(1335,1013430327111630998),(1336,1148541614467629206),(1337,8892371100950437871782),(1338,1080989263015518249),(1340,4685981958661636489264),(1341,77379148612163800453095519),(1342,8560329696077853819015),(1343,1148541614467727510),(1344,4464575966839121977352),(1345,9408852905719624155286),(1346,9408947495607328972962),(1347,8855391997672062066729),(1348,572004985123282975),(1349,508963937866604583),(1350,139100905914530),(1351,9076870068535266418886),(1352,9076838540037124833391),(1353,9002970490149545255045),(1354,69827377872958),(1355,633902378211998707192077582498),(1356,1080973869852729385),(1357,9261364533069014925476),(1358,32989040254996),(1359,117107988676648),(1360,116561655308375),(1361,1035937871297044532),(1362,1080990362929848372),(1363,77380661308244735383117984),(1364,42540427933790804778730348264128422098),(1365,4464621031974131597329),(1366,454896551270432809),(1367,1153061704957296799),(1368,4612194980714644938793),(1369,6973432271944817221673),(1370,4612172464368527310884),(1371,382836208453361669),(1372,9445881522749001294014),(1373,37783396483985288355815465),(1374,69825498669118),(1375,1130538760830238870),(1376,122060220211335),(1377,172882219891470141420192829401150930583583),(1378,7932901679850289528979),(1379,262474119626695511910847709250),(1380,125351909728297),(1381,9445881522747390746814),(1382,9408843898520101027960),(1383,1076422440328495152),(1384,140204712845471),(1385,140752589652175),(1386,3837386691973973729321),(1387,463926291654434857),(1388,572017632325591071),(1389,7674777890300112208007),(1390,572019282063188035),(1391,77380661434362020106969276),(1392,1148536116574019785),(1393,9335183021915317543032),(1394,1004420928095117432),(1395,9445818456959310438557),(1396,139104395993301),(1397,1144034165945630846),(1398,1148557009710989502),(1399,9408924948467973095583),(1400,1351821),(1401,1040455223679312073),(1402,14610330271413866733609),(1403,62129588469840),(1404,60150036978055297937506438),(1405,7932996253789706584092),(1406,4685981960860727042128),(1407,999917328266420359),(1408,571987392601514006),(1409,16912310332),(1410,572025879736918076),(1411,69826371084375),(1412,8389484636),(1413,968387732626989206),(1414,68725651243067),(1415,68725651234845),(1416,9408965508355497582782),(1417,8154442782410202652792),(1418,7933018794881413316728),(1419,69827176046639),(1420,1148557009576886460),(1421,743151115872550920),(1422,1040453574143418569),(1423,9408979023553701462238),(1424,58830852235300),(1425,9408979020803647135934),(1426,247725470584791078),(1427,572017629976780822),(1428,1013429776952729733),(1429,1153060607929000143),(1430,468430992672219143),(1431,486445391383175204),(1432,105007051849766),(1433,77380661380308928101482672),(1434,486445941273698372),(1435,141295566585910),(1436,1139531666433941652),(1437,8523702366),(1438,9445881516150925017278),(1439,1071983720276877513),(1440,9408924972110828986569),(1441,9003002018100078477460),(1442,42540427918928266582901455745385742384),(1443,563017030878765101),(1444,2576128490155799620174094440783916),(1445,4612172464368527114300),(1446,108312969494662),(1447,119688268305299409180672066),(1448,1040449725718405270),(1449,9408924972110560551113),(1450,118210788769887),(1451,118210788319255),(1452,118207567093831),(1453,118203875909655),(1454,69826370846779),(1455,1022374296796299300),(1456,623995532539951397781544075412),(1457,77380661434358721370620077),(1458,65894390187793823386845316),(1459,68723436593188),(1460,277332120402588641210264829996),(1461,981902380337037398),(1462,7859249836836194402440),(1463,1139532215585316984),(1464,9408947495606255190178),(1465,170161456337575601869779096912309474443270),(1466,77380661402830224169296070),(1467,9445588753034396295313),(1468,463926292258414633),(1469,77380661380308376600780976),(1470,15089819494550180372486),(1471,86321663099000),(1472,8892371093253386739848),(1473,1085487370991116408),(1474,8560248627436069126277),(1475,9371954918371362455710),(1476,604183655986723406334272274580),(1477,122408425186410819356295234),(1478,609139345669368572183893950536),(1479,8228216247351033626654),(1480,4612194982366664065072),(1481,132503634845858),(1482,9076838533990616055943),(1483,1080983771162443888),(1484,1040453574143320214),(1485,9076766473647598149791),(1486,70126110207819738898301060),(1487,9076843046387410583686),(1488,8892375589155761168519),(1489,594281344819589377503037358216),(1490,8560293666731079549064),(1491,1044949476249747589),(1492,70126110207823587592184006),(1493,633902378359595187678180262094),(1494,7674750867053080666247),(1495,7564070402610823307400),(1496,8523395679379461947524),(1497,1026938368556441637),(1498,66498484090639526938181777),(1499,77380661420849022000152751),(1500,9445881522748665798861),(1501,1067478469435760772),(1502,7674638256168252850309),(1503,981899631557910648),(1504,140202431144134),(1505,77078097884011393944461510),(1506,1076486768202145926),(1507,981886983952621719),(1509,9445746397715132653728),(1510,9445746389468392456351),(1511,549707643026093256057979797638),(1512,557139212270719285252192338054),(1513,1035950524204638342),(1514,87421308928040),(1515,76473782561672966145056988),(1516,9335092958720138322121),(1517,9445881507354093740192),(1518,1148550411634221218),(1519,1035941177416278153),(1520,609136323133309965396133789758),(1521,968356942006222888),(1522,131956697145449),(1523,1148557008704086178),(1524,57430433512784046031290513),(1525,4169450606599229276177),(1526,7785431311700773118084),(1527,609136020496080754009288392838),(1528,572019281996005438),(1529,1134976931394469928),(1530,8892402627796626940069),(1531,441397847418920998),(1532,131954818097257),(1533,86321663098920),(1534,9003096605238333579428),(1535,1108003720128938134),(1536,140204712829085),(1537,1098999269787607236),(1538,9003042553245503996105),(1540,77380144848956865694474416),(1541,563017029805056029),(1542,572025877857476637),(1543,508966138433806372),(1544,9445818456959444656288),(1545,2028404386586195586886435954900998),(1546,1031445275242733716),(1547,1031441426750709908),(1548,83017289097266),(1549,4169459613798484222000),(1550,1098999269653364869),(1551,9445881514501254660255),(1552,9445881516150320775343),(1553,4612194982366663966756),(1554,981901280825409620),(1555,86321663098964),(1556,9445818456959444811977),(1557,990909029500035205),(1558,67103500524395383366008980),(1559,1144046262788145329),(1560,1153061708514320543),(1561,9076883578784056991945),(1562,68726725247027),(1563,9445881521099398504670),(1564,1013431976714305617),(1565,589329584920792349826102902918),(1566,1031445275242373253),(1567,9335178530960543547549),(1568,8302025743298712903840),(1569,8781695141208057897161),(1570,936859236700815493),(1571,140752589652176),(1572,9445881514501254799550),(1573,8302034753246612496544),(1574,1008926177124515936),(1575,4058752127205888016406),(1576,1139534415078768788),(1577,67103094659984316997820566),(1578,572013781216305199),(1579,62871706577752443885592712),(1580,463926291520200745),(1581,1040449725517054102),(1582,734156016010969188),(1583,1139543211977023645),(1584,64078972100322948356833412),(1585,1153060608667197597),(1586,2150173130585465956269840052797468),(1587,1153060609606721693),(1588,69218862391226615509000252),(1589,77380661380308926490812592),(1590,9445746397715132317841),(1591,1108003719927685270),(1592,905310946343420049),(1593,1098995421161300116),(1594,1148544913002610895),(1595,633902075796053850299794063534),(1596,1013427027905642644),(1597,1108007568553951367),(1598,1080994217999245484),(1599,122060220711047),(1600,122060220784775),(1601,139103322226908),(1602,37783470230429187420225597),(1603,8892362086054467592393),(1604,1108003719927357575),(1605,1153045214429700177),(1606,562980193548083220),(1607,9003074083391570215053),(1608,69218862368687170989236274),(1609,633901773896568271928530739250),(1610,1098998719897100436),(1611,1139528917520589001),(1612,139102651064477),(1613,562979093835128852),(1614,1139534415213011140),(1615,8560329692229227577479),(1616,1139543212715376797),(1617,7933032307332180639879),(1618,1031441426146295955),(1619,8302025738900263403679),(1620,549710364806472495737670254724),(1621,8560329696078257004680),(1622,140752589668560),(1623,68725181423645),(1624,1153061706366836926),(1625,1013429776953188487),(1626,633901773896676362166604251298),(1627,8855432568010047725680),(1628,716158662347915399),(1629,8191286701821508419719),(1630,572025878662783005),(1631,563017029805056045),(1632,563000534513369133),(1633,131957436235919),(1634,21104029996757394931255398484823957557),(1635,4686022496006420889679),(1636,141304223744096),(1637,1031442526463664276),(1638,8301971678658546483336),(1639,238715522013962260),(1640,8560329705974398500998),(1641,1153045213558153375),(1642,117661972889721),(1643,1044945627757707397),(1644,120960574890117),(1645,9335178535359059173437),(1646,8117526773515532419205),(1647,74357719596934552016502918),(1648,9261373532570748764310),(1649,1130538761300140182),(1650,11678310551),(1651,9335137996365679403184),(1652,103907406004260),(1653,1139534415213011077),(1654,279808000370424893023302664236),(1655,896282853213249574),(1656,468429893160902701),(1657,9003074085041039229100),(1658,81917307691044),(1659,1148550411634647206),(1660,3837377660034230853640),(1661,139100904914972),(1662,463904850171043881),(1663,1153045213624926303),(1664,3800484172986658979881),(1665,633901470742785174533928779980),(1666,9445881521099197178046),(1667,1026932878649893001),(1668,549493036447842323),(1669,9335097462319832662148),(1670,81917643251765),(1671,633902377325937933076073472041),(1672,2150190453584401461496005454520324),(1673,8707908163813708046500),(1674,797227850733527078),(1675,10805313564),(1676,5192920848324896149781944296800412),(1677,122060220711071),(1678,4990042279903893563866238705385620),(1679,486445391383273513),(1680,4612194981816908029993),(1681,69827377856572),(1682,33249297426094274868748325),(1683,309522188201359284755134529580),(1684,1035941177416278159),(1685,9003074083391570214949),(1686,77380661420846272550281435),(1687,103907406004244),(1688,9482617333776198566028),(1689,980482667327186425950868291625),(1690,572024229798355023),(1691,8302003224201131188381),(1692,17614380569785721819540063253036343300),(1693,8302034753246343725201),(1694,17613609726801645310645872814238875652),(1695,68726725271643),(1696,68726724976693),(1697,4169432575154531385361),(1698,2150158270771006118243477641109550),(1699,572025879736934494),(1700,9408852910117402279988),(1701,103913848496181),(1702,990909025943101573),(1703,139104060448925),(1704,68726724984883),(1705,1135026966690889852),(1706,1035947774888738918),(1707,141304357847136),(1708,119860593524788),(1709,73753367372096930460311716),(1710,119860593524776),(1711,59243416400319521383055493),(1712,563000534983155748),(1713,5192928284126082183797983338430668),(1714,32040297805993102333558828),(1715,1008892638194090080),(1716,633902378359595182179548192902),(1717,981897982155915292),(1718,8191075032088662097983),(1719,572024230469156911),(1720,4685981960860726591535),(1721,77380144641767090962055328),(1722,16979255381),(1723,87421308928120),(1724,1013431426018943096),(1725,9408852910118408527992),(1726,1013432525396369528),(1727,77380587606848379209236642),(1728,9335178533710396661980),(1729,9335061429123894853728),(1730,4686022496006420889647),(1731,1013431426018943123),(1732,1148557008704381135),(1733,1085493418036633764),(1734,1148541615004549240),(1735,8265145769249046364316),(1736,1139534415615606836),(1737,42374213577184149730500987348122329238),(1738,8302016732800856170616),(1739,1112516666678870180),(1740,9445818456959310471328),(1741,77380144848956864352297136),(1742,66499000473372251483439244),(1743,9076870068535265902691),(1744,1139534415615606904),(1745,720658413684662405),(1746,1026906483659022357),(1747,37480611392548597034950684),(1748,5192923328738667846466245766652052),(1749,37480611401557445557133340),(1750,3984965149814423986217),(1751,77380144830928721678827695),(1752,1148557008569884834),(1753,633902378470293669817414828194),(1754,1148557009576755357),(1755,1004424226764587060),(1756,77078356034835737501859868),(1757,1085494517682479270),(1758,77380587606848380014993628),(1759,123705862979614),(1760,12684927108),(1761,77380661434358721370972322),(1762,9445818460256972906672),(1763,110510717608056),(1764,74357498236005667501695111),(1765,72544035359256776951611433),(1766,954878033323925636),(1767,8855464099249048592480),(1768,125352446599220),(1769,131949516365876),(1770,1080990362527146086),(1771,141304223629352),(1772,65974724632596),(1773,540478688555606045),(1774,981897982156275784),(1775,5192923329041194570895913798467746),(1776,860244157368016937),(1777,1085495618804056136),(1778,9335151509363181977757),(1779,9445872513899338244253),(1780,571997517418150878573080027223),(1781,633901773527669425848631042248),(1782,270245118056177705),(1783,657605269384102008),(1784,77380661434356521273827534),(1785,1013429776953188485),(1786,67103463518288104782012566),(1787,572023129212624927),(1788,711638568166678581),(1789,9445881507353221210272),(1790,1148541615004549172),(1791,544753163818933820264635596944),(1792,126459139006569),(1793,1035951067718557792),(1794,131949516365927),(1795,1080987063992262752),(1796,8412255762555746009129),(1797,1035953269560516713),(1798,1153060608063275196),(1799,1080989265834221673),(1800,1080990362527146036),(1801,77077876451020516003250288),(1803,4169450604947008987156),(1804,633901773675297423283573186764),(1805,9445872510601273245915),(1806,1139532216055480360),(1807,9408979022453518598306),(1808,990909029164556421),(1809,9445818437715709255840),(1810,4464598510126361813012),(1811,67103020796430335752716433),(1812,9335065932723455115348),(1813,1040457422299799716),(1814,1139532216055480440),(1815,1139534415614607388),(1816,9003078582042522960077),(1817,14905446626656480772125),(1818,1026935627428962436),(1819,32989308690452),(1820,74357461319990176701268134),(1821,1031444175731146949),(1822,7268485594932174037033),(1823,17614035657403322253988199937570127876),(1824,860235361274994719),(1825,75566055071188231870718099),(1826,1139532216055480372),(1827,5829743150421430951989),(1828,557140422819708244483805470773),(1829,1076480171736342663),(1831,1008916275814727767),(1832,262463237855265752723526688774),(1833,65894242622850078675615876),(1834,9335137998565105508516),(1835,454896551404675113),(1836,5192923331761572848961158559473868),(1837,1703910595355922367403968960954374),(1838,139102919499972),(1839,8855396504023824629872),(1840,77380144857966263838302384),(1841,633901772789443812001715757097),(1842,75566940622994009411387555),(1843,33853833920188962692194320),(1844,9445872513900345131069),(1845,9445872508951536042203),(1846,77380661434356521475252437),(1847,67704531826330300771115037),(1848,9445872497405590012092),(1849,9445746397716005118153),(1850,633902076238793720267974295765),(1851,9445818456958437687455),(1852,604181237950562666751932416148),(1853,604181237950562666751932489876),(1854,36574064813484140019458089),(1855,626471412212617199475164962973),(1856,936859236700815505),(1857,1044949476249731217),(1858,38387564205356127059632169),(1859,4058752127205888040982),(1861,778600533629688673126187132216795767966245083286635618333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb443b58b770f5d 0x1ab4129825d09de 0x232c2f88447144a 0x1a7c2f386711bd2) (w 0x234440886670d42 0x30404f82ff08da 0xd4466b8d0a83e3 0x14fc1a583310b42)) (q (w 0xc346f0884a84e3 0x94c12e876b0332 0xf2413888cb1d16 0x21a434381f11b06) (w 0x23447038811119a 0x30404f82ff08da 0x17c4743409f8a86 0x11c04f882e8183))) (q (q (w 0x7c4464404788da 0x1704417865d0a2e 0x1e2c2668c6318ce 0x11b47038811008e) (w 0x1974502404785fe 0x3b40c782e3187e 0x219a04fc2cb099a 0x7c60dc8aad1cb6)) (q (w 0x77e0f986fd03bd 0xa72138cb3b11fd 0xa761798bf10476 0x111e1988cd91a15) (w 0x13be355823f0bfd 0x39e228bc5a10705 0x11022e2c0ed031e 0xff46ae45ff81da)))) (q (q (q (w 0x197c2ae461d880e 0x1b860778e5e8d33 0x1c6a37ec6671cfd 0x16cc2dd40fb81f6) (w 0x5ec37e45bb8b62 0x190422685648dfb 0x1906008831c889b 0xbfe3668ae905fd)) (q (w 0x112c38dce6d1ce9 0x21c2390c34b05fe 0x170470d47239656 0xfb4392861f1bba) (w 0x17c40ce8ad30a6e 0x199c23788a11136 0x219e39184bf17f2 0x74433d825b03fd))) (q (q (w 0xbcc5128b45053a 0x219c237889483ff 0x1b3c1a582ff0e42 0x35c3fb429d8696) (w 0x219e07783888e43 0x12fc4968e631065 0x3b42ea487191b2 0x10d41988e5c925b)) (q (w 0x2b4c5208df11aba 0x112c25f86cf033a 0xa74236881105fe 0x33242f889c0886b) (w 0xbfc236804711a2 0x28924b2c46d1192 0x188c27683cb0c7a 0x2624e0c5f11d16))))) (q (q (q (q (w 0x17942f3861f07da 0x1be415686a30b82 0x94c12e82570ed6 0x21a434385f11382) (w 0x10c3c58543119a 0x35c32e80731992 0x30142ff8809105e 0x11b43338cd9182a)) (q (w 0x2661988e5d1082 0xff41bd83e50171 0x9743b5807b0332 0x332441789c104a6) (w 0x11b446688690d0e 0x2642668d830f16 0xa744b285430662 0x234402384351c0a))) (q (q (w 0x1c6a04cc46d05fe 0x179e22580b98d9e 0x188a38dc2ff0132 0x25962f88b451916) (w 0x22163678b2b1109 0x25924e0cad315d5 0xa1c14086431a4a 0xe8c0154a1f8be2)) (q (w 0xf2c4bf88dd0752 0x18fc31e867b018a 0x7fc0eb81eb03de 0x9c474282f3144a) (w 0x187c1f6852d09b2 0x96c2f880a1160e 0x287c67d896504ae 0x17042f287231382)))) (q (q (q (w 0x199c738869b055a 0xcc472e8e0506d2 0x305406b86eb0cba 0x1c6c3678885097e) (w 0xa7417f84350132 0x205436788708057 0xac46582ff1baa 0x2b4c6aa409988da)) (q (w 0x199c367869b0bca 0x1bac32e83311cba 0xac46584bf0132 0x42015c29d08da) (w 0x34ea04cc3fb080a 0x2b7443e40c5832a 0x7be2818e1283af 0x1e2c417846d1cdd))) (q (q (w 0x1b3423688c9013e 0x11b40238cc9008e 0x112c57480b8813f 0x2f4369409f813e) (w 0x324c13788448173 0x1c946ee867f0846 0x1b3c0ce8ad30a6e 0x11bc1a58829097e)) (q (w 0x111c34a804683ff 0x199c198855517b2 0x27c01585a10a7e 0x11ac44e402b83fe) (w 0x3944556404791a6 0xac023409f8fee 0xa764cf8ac283ff 0x7fc57485e703fd)))))) (q (q (q (q (q (w 0xbfe27f845883ff 0x16ea1d4cdad11b5 0x116221ac8f307e2 0x16242b344478842) (w 0x1592235c5b50b66 0x1814547452d8b12 0x181632784588bcf 0x2fd234acba70631)) (q (w 0x8041c684050c32 0x1c8e0e78d3c8e37 0x1ccc5a7849d0da5 0xa7a399c0a10dae) (w 0x12c429741298252 0x219c21f487189f6 0x314c29748678882 0x166c60d48858a0a))) (q (q (w 0x238c43f889e91b7 0xd9243fc8d51166 0x237622e845f0a22 0x25962e1858f0c41) (w 0x15bc2b6805f03c5 0x192432a89c2933f 0x287e2598c829383 0xd9253bc64908b9)) (q (w 0x6bc3314a8f98f6 0xb2435041ad835a 0x35d441642c98bc2 0x35d43a84ac39056) (w 0x543ef8add8056 0x11625a2c019001e 0x13f47394b4f869e 0xc961928b3496ef)))) (q (q (q (w 0x33ca5e4c3e30c6d 0x2d3a5ecc5570452 0xc143504b4f89fa 0x54401a808e860b) (w 0xb7c6b7403582a6 0x2fe627e8bca97eb 0x355418c8b651031 0x5c00d8011172e)) (q (w 0x177c1828ce6980f 0x130c520819f11be 0x16642c48593180e 0x22e2182c5790d9e) (w 0x177e40788c30b26 0x306e5b58d751849 0x116461fc65f0aed 0xb7467e4c538cde))) (q (q (w 0x319e32f845898c7 0xd923f6c66d0fd9 0xa4a645c3d9002e 0x9bc4d481d505ba) (w 0x2bac6ae8d5502f2 0x12cc2618d910022 0x9bc3f9429381ea 0x1ecc58088f08fe7)) (q (w 0x2c9a649c26f0fe6 0x1e7c40a85f105ba 0x2c9e64988211036 0x324e2f8825d12a9) (w 0x213c402876310aa 0x2c9e593885710b6 0x200c41c80c11065 0x162c5938823107e))))) (q (q (q (q (w 0x3d41f682931496 0x14d4645845b0216 0x130c259819d0d9e 0x193c5b186148183) (w 0x246417582f507ba 0x19b456587ed08b2 0x14d464580c10d9e 0x12cc261819d0d9e)) (q (w 0xa4c03e8c608b17 0x13fc00b801b0022 0x130c0ce858b09fa 0x2baa2c5c4b3098e) (w 0x3d44d484ff1602 0xc741378c6108b2 0x440bc807d0636 0x6746c880170036))) (q (q (w 0x19bc25984c70986 0x28243ca49a98b16 0x1d8c6a188549597 0xa42593c845100a) (w 0x20fc3d08b6385ba 0x2732593cb2713da 0x15e45934cc985ba 0x4346298b9f039a)) (q (w 0xf7432f80f50216 0x362429a845908b6 0x26a452584fd06b6 0x674367858b0cde) (w 0x280c0d881f88b17 0x2a1c2cd8cf9114e 0xedc1d9806b115e 0x20343b3882b0812)))) (q (q (q (w 0x2664623888d184a 0x1b3c0ce853109ee 0xecc5018da49353 0x1dec6b58aad076e) (w 0x2a7413f80df0362 0x280e15682cb04de 0x290c593c4751bb9 0x280e36789991406)) (q (w 0x290c15682cb1595 0x311c1378a03110e 0x67429884f71332 0x2112501c9a90d9e) (w 0x26a4501885708ea 0x17dc10f86789407 0x1ac40fc88f50d5e 0x20e4119825d1556))) (q (q (w 0x102416e806b151a 0x1d842ce83a11486 0x20ec4148d590f42 0x20d4411883f1006) (w 0x13dc27f85011406 0x311c298899909b2 0x1b3c0ce80a10b16 0x1f1c6ac840b0b17)) (q (w 0x14c427b8999188e 0x2f8233cc6cf033a 0x27a46aa81cd0cde 0xc7c3d382dd19fa) (w 0x5e4575839f0636 0x2ca400b801b1aba 0x140433c8a030816 0x266426c84f709fe))))))) (q (q (q (q (q (q (w 0x1b3c0ce8c470a62 0x19bc1494679885a 0xc7465484590cda 0x5c00d839f0636) (w 0x130c20085271652 0x2c9c6d042938966 0x1b3c0ce853509fa 0x302501c4b30986)) (q (w 0xf641ee87ed18a6 0xa4c2c581ab073e 0x12cc261842d0a4e 0x30633c8a030cf2) (w 0x1f6c27e8c6d0b15 0x67436784bf1c52 0xc6464e42938182 0x309400b801b073e))) (q (q (w 0x1052293c40b1652 0x149c4d4844f0e4a 0x311c298899909ee 0x67436780c10526) (w 0xa4e27e8c6c8183 0x287a293c6491285 0x1924302458b89ee 0xbfe33682fe8c0b)) (q (w 0x1e9c33cc0f51601 0xa3a3f6c96108be 0x1f4c0ea8e8516ae 0xc1413787ed0cde) (w 0x5e45cb8d5d1ab2 0x2d9417f8aeb110e 0x5c00d839f063a 0x2fe42c58a410022)))) (q (q (q (w 0xc16367819d0182 0x7543d38cc91ab1 0x30446038d5d0a02 0xbfc57583050c36) (w 0x5c0bc831d16ca 0x2fe41cf80110036 0x6742c580c11482 0x194c55f40c18d9e)) (q (w 0x117c244851a82f3 0x170c609430588b6 0xfa405347ed8b96 0x19b427f8398814f) (w 0x1d8403d88288733 0x1a0416181349287 0x277c02f8cf6826b 0x26a625e843e80bf))) (q (q (w 0xadc6f64a039c76 0x269426082a49557 0x12641c542a58a62 0xc6c18e8458934b) (w 0x2b2e26c8914957f 0x2c9e4248d75108d 0x175a594c4fb143d 0x2ac22ebc7090e96)) (q (w 0x19d43b84b578572 0xac4524c138cee 0x34ac1434c6d9aea 0x305460280d70cbe) (w 0x1a4434784950b82 0x15ca602c3310cd2 0xd54664c1ab035e 0x356266bc7df0cde))))) (q (q (q (q (w 0x2d4c673c50f0a12 0xde4644869496a7 0x1a561aa866f0f4a 0x2b0e416802b1585) (w 0x1c0a679c4b5073d 0x1bfa67dc34d0e52 0xd3418a872717ee 0x2cbc10d81f2862b)) (q (w 0x9d437f4727836a 0x1804596874d051e 0x1cb218ac469062a 0xa4414580490186) (w 0x75411c87f11502 0x6bc0d58a688187 0x1cb62ec8e548473 0x6b621086670359))) (q (q (w 0xcfa3f8c4c519e5 0xebc6324a699c76 0x6b633e81ac875f 0x39924a6c94d09e5) (w 0xd5411c4bf78d06 0x110424a869299e7 0x34ae26081569a4b 0x344a69dc4690fb5)) (q (w 0x3492689c1af0352 0x6b22a2c3210a8a 0x24743eb41ad8cda 0x6bc0d485790b0e) (w 0x1424287839e9a4b 0x19f435f8a609a7b 0x19942ec855c9a87 0x312a6b7c1af0352)))) (q (q (q (w 0x2bc1cf4c4b898a 0x8426c4cd3d0cda 0x524079421181b6 0x2941b28c710336) (w 0x5a40b2845b07ca 0x5400780190a02 0xf940b140a58412 0x1f0a079c45b179e)) (q (w 0x3494705419b99fa 0x5040b14d258ac2 0x114c1b2839707ca 0x50610780150032) (w 0x83e2858511073d 0x6bc0d485a51239 0x36961f281689b43 0x368446e836508a6))) (q (q (w 0xd1451b85f10eb2 0x158400a800f0032 0x27f42ae48dd8842 0x142c288820f1c76) (w 0x33f416888dd08b6 0x6bc0d486690e82 0x24dc4008421030a 0x6400788831a4a)) (q (w 0x1f843e1420f802a 0x83e10787e18e86 0x35c6138c9b0039 0x237600a800f0032) (w 0x1f824fec5890f85 0x3c00c87d71996 0x66a3f0cd25002a 0x23743f04dad85ba)))))) (q (q (q (q (q (w 0x27a40ea87c28fc3 0x83a46ec2dd09ce 0x200446e879d1356 0x11cc3a88d25035a) (w 0x2b743c180c10fc6 0x83e00a800f0032 0x11dc3f0c7e10ea1 0x54007801908e6)) (q (w 0x237610787fd04de 0x5400780190fc1 0xb440cd47e184de 0x15843f0842d014a) (w 0x614225800f1356 0x34dc0a040a58f3a 0xd943a883d9141e 0x3c00c836908ea))) (q (q (w 0x294280845b002a 0x3c3ce89ab030a 0x112c10787fd0ac2 0x2966d688dd0fc6) (w 0x111c0a0c3d906c9 0x641b484750ea2 0x1aca3f0c015001e 0x2fe430a839f090a)) (q (w 0xed43f087d71822 0x1b2427f85310a6a 0x1f863368209033a 0x1d5c3f088dd0fc5) (w 0x540078019014a 0xfe41cf40a58ac2 0x14c429a84b1097a 0x237625e8a3e8fc3)))) (q (q (q (w 0x1f8428184f9073e 0x1b444ba4a3f8d92 0x351c1cf8759097a 0x6426c84fb0a0a) (w 0x34960ce8015001e 0x28441d28b0709e9 0x1b443fa85f11a8e 0x1e7462a8d250fc2)) (q (w 0x200451d86730336 0x1f5c4fe819d147e 0x11b423787510fc6 0x1ff405287df08d2) (w 0x540078019041e 0x1f3c3fc87ef0fa2 0x1f1c00a800f0032 0x29423687de8337))) (q (q (w 0x13d623487de841f 0x1aaa3f0c9ab08b5 0x28dc2b383d10c7a 0x1f3c0cd85fb03aa) (w 0x3c44187410b12 0x1f8a4fec0150032 0xd243c18a71041e 0x3d44fe8757068a)) (q (w 0x754413826f051e 0x3c3e787411106 0x83e0cd8019002a 0x36846c484f50fb5) (w 0x15ac2f987591b16 0x2de407a87e7041e 0x66c1e481a9051e 0x220c3a0858903aa))))) (q (q (q (q (w 0x1d5c41387cf04de 0x3c00a801913fa 0x2943c1419b8fae 0x1f3c413888308de) (w 0x66c00c8015001e 0x1b2427f8534814b 0x6bc0d48a168337 0x1f4a107c5570bd6)) (q (w 0x80c1074349814a 0x1572107c1af0352 0x187c30785c11c76 0xe5c1c88bf693fb) (w 0x6a42f789fc942f 0xd224fec669035e 0x29c600a800f0032 0x1fe25aec2d516b9))) (q (q (w 0xf9c58e4bf788ee 0x2fdc3eb834919e6 0x640078add0f06 0x2a744134c55802a) (w 0x17a435187cf055a 0x19fc59c843701ae 0x199c62a839f096e 0x1f5c101861b192e)) (q (w 0x220c56e878317ee 0x80e00a8019001e 0x1b0c5e08da9073d 0xf9c3f04c558c1e) (w 0x3154400861715b2 0x37c1568779031e 0x6e43ea89c501ae 0x1d043a187cf0f8e)))) (q (q (q (w 0xd5467985a10bde 0x1f6c05287eb19ae 0x186c56e87830406 0x220c5fb87d70412) (w 0x80e00a8019001e 0x2ad419084950bfd 0x2aec0dc88630ea2 0x5400787410b32)) (q (w 0x335a3f0c5c30032 0x6a42d08e2b1a76 0xae43f087789577 0x1d0c10187fd104e) (w 0x220c05287eb1576 0x3c00c8bf70fae 0x2ac43e34c55802a 0x1d0455d874318aa))) (q (q (w 0x2fdc3eb80a50fd6 0x5400c800f1106 0x1102101c2030ffa 0x13fc5074bf78982) (w 0x33ce0c58a4898ab 0x383a692c3b50a61 0x14c2107c579041e 0x362627b8d378962)) (q (w 0x2f6a6d4c5c31695 0x19cc24a88010d92 0x1f8c2e18a510d26 0x16643e14bdb8406) (w 0x5400c800f1106 0x19241538cc89b5b 0x15e42c0820f0fd6 0x8240d781ab0c36)))))))) (q (q (q (q (q (q (q (w 0x5400c800f1106 0xcc423787448413 0x1f9c2e086690aba 0x6bc0d48a510d1e) (w 0x1d443fe88010ce6 0x3c4418add08d2 0x1f9a153c0150032 0x11bc3eb87e11c56)) (q (w 0x11a43a881a90fd6 0x209c15382b90ef2 0x544418add0ffa 0x25523f0c00f0032) (w 0x13642748b171872 0x1f842f88d47074a 0xac43bc81970982 0x1d4415382b70572))) (q (q (w 0x2004339820908d2 0x80c3f187ef0fa2 0x220c56e87fd104e 0x82600a8019001e) (w 0x1f9c3348a1713f9 0xe7a153c61f0b86 0x83a3f0c4bd0962 0x14d2107ce0f0cd2)) (q (w 0x1b2417787e10a06 0xf6471c47e7833a 0xa9a4fec1af0356 0x27f41b185770bde) (w 0x1fac33587e707da 0x83c0ce8a3f014a 0x1f8c0d781ab0c36 0x2b743fe844b0406)))) (q (q (q (w 0x5400c800f1106 0x544418d3b0412 0x1fc2104c019001e 0x19b40cd853113fa) (w 0x1de40cb86c909fe 0x1e0c41387fd195e 0x5400c800f0412 0x3041a482030fc6)) (q (w 0x80c3f182090f06 0x1f6c00c800f002a 0x14c44fe87e0841f 0x2940ce819b0fd6) (w 0x19b427f820f0d92 0x8243c182030fc6 0x83e00a8019001e 0x1f3c153c26f1601))) (q (q (w 0x25843d38a0f01ea 0x245c3d343498842 0xd244b084d90ef3 0x14043bc43498842) (w 0x11d43a2477989b2 0xd243ed8abb0fcf 0x543c188010cde 0x33124fec019001e)) (q (w 0x170c5ed8a0d198e 0xd243ed89fd0e86 0x1ff433786730f9e 0x2940ce80c10fd6) (w 0x80c3f187ef0fa2 0x8243c18dad104e 0x3c441820f1002 0x2672101c0150032))))) (q (q (q (q (w 0x15cc3e942098216 0xc6c18f85790b02 0xb743e7420f8406 0x1d021a4c44b1356) (w 0x220c3e985811d0a 0xc6c22f866f0f9e 0x13641a48203063a 0x80c18d834908b6)) (q (w 0x1fbe33484448fa3 0x116a4cec5851d09 0x18fc4d5c28d01ea 0x136418d87cf0d5a) (w 0x1f4c10185f117e2 0x1f4a4fec7d10cde 0x13645f886b11522 0xa340e680f508c6))) (q (q (w 0x209c3e7826f139a 0x80c18e831b063e 0x1d7a358c9fd0fa2 0xfc41fa8ddd1d02) (w 0xc6c18c839b07da 0x1d7e101838f072a 0x13fc62684731105 0xe3c1ca86b10eae)) (q (w 0x1d523e8c2030736 0x17fc333801d094e 0x38924fec495087e 0x2ad43a0869304fa) (w 0x1d5466587430b86 0x5c46b58db9184e 0xa3c0e6820f0a4a 0x1d7c28987a709b2)))) (q (q (q (w 0x117c3e7826f01ea 0x27f4413866d0636 0x1d4444184771bba 0x1d5c27f8c4d0fa2) (w 0xe6c1c783950d62 0x83e1018319063a 0x80c18e831b08b2 0x9f635887570cda)) (q (w 0x7415c8a011809 0x1d4460b80d7184e 0x2ad406b8a528d63 0x1d0c2e181b91c4a) (w 0x166423487510d62 0x9f45b5831d0632 0x80c1cd838f072a 0x1d7e12e86248d63))) (q (q (w 0x220c56e86b10ea9 0xe3c1ca827d16d6 0xe6c6ee82030736 0x1d04101838f072a) (w 0x89c51946b1904e 0x13a23e8c22f0aba 0x15ac37983a50476 0xaec6c2897e93fb)) (q (w 0xace256849d0566 0xe5413e846f16d5 0x220c101839b071e 0x61c65d427d8d62) (w 0x13f463d449d8a0a 0x1ac627b8c7a895b 0x270a4a8c19d12a1 0xdf20fdc37903f6)))))) (q (q (q (q (q (w 0x8ac1db81c50062 0x1a3a115c9c30aaa 0xdf638487710576 0xc7a500c0ef0889) (w 0x117463d81070876 0x285e32f864d0caa 0x273c66382b314a1 0x2ca159c5c30ce6)) (q (w 0x27e4556407180e2 0x27e61ad85e68167 0x38822a8c5510889 0x142c0574a33807e) (w 0x28cc24a8d60947f 0x26a45754a538362 0x108427e84f71c76 0x25dc42d49a98cd2))) (q (q (w 0x2a4606b81b1107e 0x322a55dc8b51996 0x14c429a84b1097a 0xc245ec80b697b7) (w 0x674091853500fa 0x38ec645835d07ca 0x26a4258845b1762 0x154463984431002)) (q (w 0x282c2a9854f1576 0x2a442108445007e 0x22821aec8b50cd2 0x242c55d854f88ee) (w 0x38ea1aec35d11ae 0x2ec422f848107c2 0x11622a8c66f0842 0x154e337856d07ce)))) (q (q (q (w 0x422b6cdc9173d 0x5324d4c4cb0972 0x1e6425c818f178e 0x89c4868d610572) (w 0x20fc0e38667040a 0xfc01d8495088a 0x6c40858a0b1466 0x28aa0e3c1c90842)) (q (w 0x420e4c66f06b6 0x28ae51984bd0962 0x146a548c35d0395 0x117424083e1030a) (w 0x28cc222864908be 0xfc01884210246 0x71c2908a910076 0x29da548c8b506ba))) (q (q (w 0xec515844509fa 0x72a515c1cb0842 0x2a4446b8a2b007e 0xfe1ae88b5038e) (w 0x108427b84b11859 0x72e25e8d98838f 0x1c8a1aec4870285 0xa1c41f4a2b8562)) (q (w 0x92a548c1b101ae 0x11b446b424b82f6 0x2aee01f88c71216 0x271415c8d2b0f31) (w 0x6c40e2822710b6 0x2bc40ce802b121a 0x1e6415c8a52844f 0x24341138a330982))))) (q (q (q (q (w 0x2a42113c8c70056 0x89c07687990572 0xac4868abb107e 0x22d4485803f118e) (w 0x89e27b80ae807f 0x2062519c50b1c75 0x11cc485481986aa 0x28061998a0094a7)) (q (w 0x321c5758481142d 0x247432f843f1b16 0x19a4198803f0b4a 0x242a48eca53116a) (w 0x24744638a9188da 0x2aee0768798923b 0x2e125ecc4b90885 0x168c4af8a0b023e))) (q (q (w 0x316208fc42106aa 0x1fa44784b858642 0x22d454888c7023e 0x216c48e88e514a6) (w 0x242a08fc83f1042 0x47e08f88a108ee 0x357a48ec63d1909 0x3b45fb4a538676)) (q (w 0x2fde260852e9523 0x2c03c851706cd 0x30163628b328a2f 0x117a613c5e31b35) (w 0xe5c26a4c2d820e 0xf6c20b4c85871a 0x32a626c8ca8998b 0x2d965b2834f0021)))) (q (q (q (w 0x12041ed83b51ab1 0x31e619b8c789993 0x3562695c4b11ab1 0x22a69dc40b0802) (w 0x48a045c391098a 0x17dc24d4d5f81d6 0x43408388269b37 0x36e66d88ab89b5b)) (q (w 0x292c6c88d991ab1 0x10246ac4d998b16 0x14dc27b8dc987fe 0x11bc4144de98a62) (w 0xc026f8c40f1bdb 0x9743b043018b86 0xfb425886231a76 0x351c26c85350a62))) (q (q (w 0x11a44158839154a 0x2b0c41e88330b12 0x33fc5224e078896 0x17bc2258ac3107a) (w 0x26844e74cff8c62 0x381c6f88cff0b82 0x2b0c41e8803033a 0xc4a4d0c83b0896)) (q (w 0x15942b386470536 0x17042e585550a72 0xa6c1fb89be8537 0x19a433983690662) (w 0x2a8c51b88228537 0x1ce418088310536 0x351c276844d0e0a 0x200c54a83a5160e))))))) (q (q (q (q (q (q (w 0x2a9470884691056 0x19cc4d086d11072 0x20942258ac3107a 0x20ec2908833106a) (w 0x28dc1a282088537 0x1e844018589105a 0x20cc41d8aa51046 0x25fc5a389be8627)) (q (w 0xb5c27584f10ee2 0xe946a3831305be 0x20d44128673152a 0x20cc40185890536) (w 0xc4e41d8839154a 0x20b418980c11079 0x72c69543138536 0x6741fbcde91496))) (q (q (w 0x2a0239cc6d1089b 0x99430c49a180d6 0x103c60486318c62 0x1a342e084751052) (w 0x264c6f48a4b092a 0x1b4429086a70ce6 0x20b418987391056 0x18ea551c83b0536)) (q (w 0x36441ff860d0e62 0x20f449f86651b7a 0xc4c30d86d11546 0x3562189c7c70a86) (w 0xb5c24d493f96ee 0xf444a6814518ca 0x29144a38233059e 0x17bc30c8479152a)))) (q (q (q (w 0x18ec31983ff1b92 0x1a3c2e085cf0ba2 0x20d441282ad0d22 0x20f433985210d4e) (w 0xc9441442cf9066 0x13643198c110b82 0xb4454a89150bde 0x1624368819d061a)) (q (w 0xc94226882a864b 0x20f43688831059e 0xc4c14d882d0182 0x20ec41988030b12) (w 0x1ac0248cfa859f 0x2a0439383170bfa 0x208c0ea87c516f2 0x9ac5c98761052a))) (q (q (w 0x20d43e382cf04a6 0x20cc40185890536 0x12641d83131062 0x12441c87371045) (w 0x20cc40183131062 0x1e8449088228093 0x144c388429b8216 0xc4e318863a859f)) (q (w 0x20ea192c345146d 0x2dec5a943d188d2 0x14b2226c7c717ba 0xaac41883450a76) (w 0x288c31d85ef0bb6 0x1134419883b085a 0xaae20283d1105a 0x186641789930335))))) (q (q (q (q (w 0x15a45bc80c30629 0x14ec39383270f8a 0xe8415585a51062 0xda430d8835104a) (w 0x20cc2c4882303aa 0xf44416883f089a 0xd145ba40c39076 0x19b43e283170bde)) (q (w 0xc945e042ab83aa 0x31ac3198d590bde 0xaac41885a50bba 0x113441985891046) (w 0x19b46738b711076 0xaae3e383d1105a 0x339c155826916e1 0xf44416866d0f8e))) (q (q (w 0xec46c588308557 0x2a140f985ef0362 0x162415580c304a6 0x1f1c226883303aa) (w 0xf44416883f0cda 0x1d82061c83b1046 0x2f7413588331342 0xaae41d87c704a6)) (q (w 0x30c41484751075 0xc5623a88288187 0x1cc2193c40514c9 0x37fa1d8c265151a) (w 0xb0454884c101da 0x31bc2ed8db6889b 0x209c6cb855918f6 0x3bc0738dad038a)))) (q (q (q (w 0x1084334844510ce 0x20bc4c983f68c63 0x1c4613c80d487ef 0x1c9e3348a031ab1) (w 0x32c22e848b0cc5 0x33c33140cb818e 0x110c22284850aa2 0x19bc33484210196)) (q (w 0x19bc4fc40cb8a7e 0x38ec2ed86a88aa3 0x20a42ce88028e63 0xd5466483789343) (w 0x3bc1cd49f9963a 0x20cc2c488029407 0x2684198843713f2 0x33646d649f98af2))) (q (q (w 0x27e64fc8dd094cb 0x9ea542c00d0195 0x15dc33186170416 0x31ec1b0848b19ce) (w 0xe4433784211912 0x122c21d88268917 0x19a421087c7150a 0x36b422f448b8a7e)) (q (w 0x39c337882706c2 0x10fc1e0855d0076 0x122c6ac8e3b18e6 0xee29f86690842) (w 0xec637843b1b59 0xee33786690842 0x39c0658e3b0889 0xe6a065c6690842)))))) (q (q (q (q (q (w 0x38ec6d680cb172a 0x19bc21087c70676 0x1aa42ee86308197 0x1544065859f0cd2) (w 0x20ba01dc03b0b3e 0x339c49a40cb8e72 0x122e36687348877 0x18c65e0878106c9)) (q (w 0x20e239cc9170f41 0xcfa551c8290b2e 0xecc1bb8b478cd2 0x1e821bbc4410886) (w 0x10845004b539a36 0x116c302882b1b5a 0x33241fc882f08e6 0x36b25bac3d91586))) (q (q (w 0x116c417882b19d6 0x2de6561847708ea 0x20a25bdc0c11585 0x33241ec8b7516f2) (w 0x2de651b880296eb 0x39145cac4731055 0x2dd65ba8d91105e 0x20ac604c473105d)) (q (w 0x33fe3638c3699f7 0xd8e4ef805f06c5 0x374a1e8c3d11059 0x268667d89a1081e) (w 0x277e1fc8af31ab1 0x35646e483f91545 0x6244d083b50962 0x26864d089f9105a)))) (q (q (q (w 0xed46ac83f90311 0x2a8e6648b1d105a 0x20b455184b10311 0x11620c4ccc9163a) (w 0x277c1aa84d10906 0x20ac234882d0cde 0x2dd41da8cc90312 0x12c40e48d588313)) (q (w 0x20b4417882b0842 0x20a4237847708ea 0x20fa0c4c3b50312 0x2d94570845b0536) (w 0xed466487c71ab2 0x116a14dc421107a 0x3bc4e18dad06e2 0xcc46658669142e))) (q (q (w 0x14b24efc3b51992 0xbec40186bd0bde 0x19b45e08bab068a 0x170c29d8afd107e) (w 0xfb441c89df1062 0x26845ba883d1992 0x12141cb81891066 0x17bc296880293bf)) (q (w 0x14b641986c70d66 0x14b441f84e70a49 0x1e8466588310a76 0x115c6d6810b01de) (w 0x280a296c3451066 0x283c324844501ce 0x1f1c1ab836d0a5a 0x624664849507da))))) (q (q (q (q (w 0x1d840ba84850842 0x12e43be89df0826 0x36b214dcb750536 0xa6c22d86051402) (w 0x20b4414882b0842 0x3324236847708e6 0xb745528a948537 0x208c209c7a1107e)) (q (w 0x20b421082090d4a 0xf641fc882908de 0xed42588d591b92 0x20bc0c48b75107a) (w 0x824209452d8536 0x20fa209c8231782 0x115e22b8bab0092 0x20fc4e082b31061))) (q (q (w 0xdc422b8a7f015e 0x120c3be841306da 0x20e46ac8485096a 0x20b44148c1107f2) (w 0x14b4415846908ea 0xa6c41785290a56 0xed46648835104a 0x6244d08b75107a)) (q (w 0xa6e0ea88028313 0x200a209c3030299 0x2d435240c38186 0x120e1ee83d908af) (w 0x20ca294c1891075 0x36b44af8321166a 0x1d844a1807706f6 0x2d4a03bc3690842)))) (q (q (q (w 0x200a295c4d909ce 0x1dc1fa862504ba 0x26d203bc18913f2 0x1f14401452d87ea) (w 0x26860ea89e88f8b 0x270616e89b59006 0x356428589df8f42 0x10fc41f88230656)) (q (w 0x13641ed86490cda 0x257c22d845f1066 0x280e210852914ca 0x36424dac9b51065) (w 0x360453081890c1a 0x1f1c16e86af0ce2 0x208c41e85d91076 0x76e59681da942f))) (q (q (w 0x127a551cdad12bd 0x20ea596c6cd151a 0x39ac6ac4b539ba2 0xc9c31d8daf0a52) (w 0x1f1c36683b1165a 0x374c5a985d90af2 0x14446ac4b539076 0x162c4174b758a16)) (q (w 0xec636683b09993 0x14a470d4cfb8f8e 0xc9c31d8daf1ab2 0x169467d86cd165a) (w 0x2cb633287c70bb2 0x19fc34d86cf1811 0x302267dc5291076 0x10dc4158d5907f2))))))))) (q (q (q (q (q (q (q (q (w 0x34ae41d8ac30a52 0x33ec69584031811 0x14a421b882b0cca 0x2a9267dc83b1586) (w 0x2e526c0c5ef167e 0x332441d8ac3086e 0x14a467d83b71a56 0x24fa664c83b1586)) (q (w 0x2b0c367858b033e 0x19b46dc419f9076 0x20ac0cf8c08927f 0x67e41d8ac3086e) (w 0x3026361866d1b65 0x20ec0cf84b71729 0xcc45b28378833f 0x1f1c0cf8b95192e))) (q (q (w 0x67e664883b1586 0x67c664c0c1105d 0x20ea0cfc83b1586 0x2d541794b7b96f6) (w 0x208c0ea8c4f01ea 0x200c5a9883b1586 0x20e40cf85a11066 0x2b0c5968d81069e)) (q (w 0x1b0c49f419f9076 0x1f1c0cf883f127f 0x2e520cfc83b1586 0x391421b4b2d992e) (w 0x67c5ca883b1586 0x67e41d8b7b105e 0x15925aacb6508b5 0x9242b94c4f868a)))) (q (q (q (w 0x19bc1aa853f0b42 0xdea124c6130c2e 0x1e45f6461380e6 0x2e562108b9497db) (w 0x2b0c664883b1586 0x2dd422d4cfb9076 0x1dc52f4d2b8216 0x1abc2fc85c70ce2)) (q (w 0x209447c8ad9157a 0x20bc30d819f1062 0xb7441d8ac316f6 0x20ac4be8d2b0f42) (w 0x2dec417852b08e6 0x20fc1e487c716ca 0x33ec5618d5915c2 0x396203bc8231076))) (q (q (w 0x11cc33f882b12fa 0x20bc0cf861b00ee 0x2b0c596883b16f6 0x1de41d8b7b105e) (w 0x20cc55287c51045 0x67c4188ac31546 0x1b0c41f8cfb0c36 0xdea03bc83b00ee)) (q (w 0x280c03b80790666 0x20ec239882b1586 0x209a03bcb7b105e 0x391466c8b3901ce) (w 0x20ac03b834f06ae 0x20bc41d8ac308e6 0xe34444407796f6 0x1f163368b1e8b8f))))) (q (q (q (q (w 0x2d4c2b4829b1045 0x67c418853b068a 0x20ec56183551066 0x20fc35f80c2833f) (w 0x30e41580771072 0x20e407c819d1b31 0x20ec561882f00ee 0xeec5f6837a8537)) (q (w 0x2f0422c8d590852 0x2b0c336819f0f8e 0x32d2444c83b0312 0x67c3e388890c0a) (w 0x2b0c3e28b23049a 0x1dc41c86bf0cfa 0x30a444c83b107e 0x20fc4448ce7192e))) (q (q (w 0x208a061c83b1586 0x2a8c3d088331382 0x391460e8d2b0a56 0x20ac4be8421192e) (w 0x30c0cf8ac308e6 0x1f12061c29b1076 0x67c29548898c12 0x30c444883f0536)) (q (w 0x20ec56180771072 0x20ec6958ac28a57 0x25f6061838d033e 0xb7422c866f1369) (w 0x30c444883f033e 0x20ec56180771072 0x208c4be87a10a56 0xb7426c89b4833f)))) (q (q (q (w 0x1e84287883f1046 0x2b0c061819f0a22 0x1a545c6419f9076 0x1f1c0cf866f0b46) (w 0x20ec1b48ac30896 0x1dc41c80c307f6 0x182428787c480ef 0xa6c5ca80768187)) (q (w 0x154203bc83b1586 0x13bc357419f8b3e 0x13be23b88288537 0x332441d852b80ee) (w 0x24a2a8c83b1586 0x14a42984093845a 0x19b45b8422d8a6a 0x22261b08c5a8f8b))) (q (q (w 0xcac41f8b7513bd 0x116c1bd866d09b2 0x434501883308be 0xd5c41180731546) (w 0x25f641484210016 0x20f24dac18f09a9 0x20f24e0c0771596 0xdea4efc077122a)) (q (w 0xccc0c484b116ca 0x2d920c4c7c719b2 0x36b4073845b038e 0x6263e38189104e) (w 0x12f44b18a6514ed 0x277c273882f0312 0x62616e89c10842 0x139c1ba8049105d)))))) (q (q (q (q (q (w 0x200c6d689a108b6 0x2c74419818900f2 0x29720c4c2dd1382 0x8144c9822d0612) (w 0x35422184c1027e 0x564290882701ce 0x27060778a92838f 0x8b44efc2fb02d1)) (q (w 0x27040e387a1030e 0x5041c6839707ca 0x192432c866f06ca 0x71e210845b08ba) (w 0x20c415986d11071 0x20f454887ef0efa 0x45c6758033045a 0x20940e38dad0236))) (q (q (w 0x71e4fc8421106a 0x208a3f7c0ef1a99 0x39c628883d122e 0x1e8425e87ef104e) (w 0x13f427b85011ab2 0x71e21081c709b2 0x13f439385a90091 0x154560888914de)) (q (w 0x12621081c7021a 0x46c0e3c6c90459 0x12441f8a7f09fe 0x11dc41d40498842) (w 0x46e6d680791052 0x30b4695864918e5 0x20c429d8569068a 0x20cc42080e703aa)))) (q (q (q (w 0x1e44af8803104e 0x1e8423b882912fa 0x208c4fc811b0842 0x117c29d8a568e4f) (w 0x21040ea866d1062 0x200c4138833107e 0x25f403c895f0312 0x108439384771052)) (q (w 0x1c9e41189f90236 0x1cc41f81891045 0x1c9c417804914fe 0x32422241898842) (w 0xdbc32480f3104e 0x61c039807b00f2 0x12410489610a02 0x6260c487a10842))) (q (q (w 0x20ec0c48727105d 0x20bc024883a8313 0x6246d6811b00f2 0x7e40da88308093) (w 0x1c8c41982590076 0xa4413a827703aa 0x27e441a8825051a 0x1b1c23b83f68237)) (q (w 0xa240fb825d1072 0x1ac08d82dd107e 0x7c41d89f91006 0x1e8441180f51b5a) (w 0x115435c41898216 0xa26363860314ce 0x20e41f985c30ebd 0x20cc01d88310512))))) (q (q (q (q (w 0x62414781cd03aa 0x46c16882dd107e 0x1e84401801f00d6 0x208c6d680f50216) (w 0x186208dc83b13f2 0x15220c4c3ed07e2 0x187c0f585ef1b3e 0x16b42e181890c4a)) (q (w 0xec14488311072 0xda40e681d51066 0xb4441d89f91006 0x208c16e883f0cda) (w 0x20c2144c10b0f42 0xaf42948a51187a 0x20d4129825b0176 0x20c21fbc081028a))) (q (q (w 0x18940d885c314a6 0x200c0c483f703e6 0xb64169811b0ec2 0xa3c31f82dd107e) (w 0x42c3d0818f0512 0x1246d680ef01ea 0x62641d89f91046 0xb1c2068ce7152d)) (q (w 0x1b1c155830d0176 0x20fc33681891072 0x200c3e382d105ba 0x12408587a1031e) (w 0x46c3b080811046 0x17442a440819b5a 0x20cc01d8831036a 0x9d413b81d50e46)))) (q (q (q (w 0x20414682910c86 0x7c41a88251006 0x36b441d89f91046 0x1744418408181ea) (w 0x20cc15d803b0d1e 0x9d413b81d50e46 0x209414682910c7e 0x264a08dc823106a)) (q (w 0x13fc0e3418988ee 0xa2623b882e84ef 0x46c16e883f04ee 0x2043be81891006) (w 0x1e8441d8823003e 0x20607a8dad0216 0x20441e8ceb0511 0x200a040c83b1b5a))) (q (q (w 0xd54419853b15aa 0x14a4418837b068a 0x20a45328ccb0666 0x208c41d89f90102) (w 0x2060248dad01de 0x33c424a8d271419 0x46e19085450882 0x83c0c4c47712f9)) (q (w 0x29fc41780ef01ce 0x83e0408421126a 0x170c59a811b181d 0x83c6398667107a) (w 0x27e441a88250be6 0x204210843b0742 0x63c3be411b8a76 0x1a3411086ff161e))))))) (q (q (q (q (q (q (w 0x1c1433a84990d22 0x20d441286010e9a 0x12544b88828841f 0x83c1e7852508ee) (w 0x83e1d0812302da 0x3bc0738189104d 0x154441e820f0313 0x251c18b823d0236)) (q (w 0x1a9c21d89f90092 0x24d426c8a7f105e 0x204336845f068a 0xd54277411b8842) (w 0x19b422f811b1066 0x2042108a7f105e 0x38ec0c484448237 0x31bc08d88310cd2))) (q (q (w 0x142453f882f0cda 0x46e0408421126a 0xb7448a852b1079 0x83e08d883f1046) (w 0x327450b8bbb17ad 0x20bc07c8ceb097e 0x19c403b8667041e 0x186c48a86af107a)) (q (w 0x208c08d883f05ba 0x6140c4812281f3 0x3e43d08501105e 0x626040804909b2) (w 0x209c14580591ad9 0x15a407780e70c86 0x200c0c281d50246 0x27e44118049068a)))) (q (q (q (w 0x1174337883308b6 0x16604084210312 0x1e8407c84e70195 0x16608d883f00b2) (w 0x32e3be8989130d 0x3e67428b59146d 0x20c401d8833154a 0x209406588030566)) (q (w 0x204024842d106a 0x20fc41180591072 0x117201dc9f90236 0x2a5426c8aa50cde) (w 0xec3d082dd122e 0x20fc04084211046 0xa2201dc0590236 0x20f403b88290182))) (q (q (w 0x356201dc83b0076 0x8742a64049897a 0x20636881ca80b3 0x32e21f83070925) (w 0x2eaa08dc4b91b39 0x1b1c59e41898d06 0x87635f8bb8841f 0x1adc65a824d1379)) (q (w 0x199c35f824d8cfa 0x12625880488513 0x64400680eb0115 0xe41df833c8557) (w 0x18f40ed87ec860f 0x2a7406c86910d26 0xcf615c826f0b02 0x31bc22f837517bd))))) (q (q (q (q (w 0x1c6203807086eb 0x1d621e3cc8f078d 0x80c3fa427d84fa 0x10ee21389d087ef) (w 0x203a24cc4c90d45 0x1552277c80d1aea 0xf44415452b9c76 0x14ae334852a87a3)) (q (w 0x15364588d751185 0x154607380ef0729 0x15a625884bd1ab9 0xc6413e85a306fd) (w 0x10141c145f38636 0x1aa43ff872c8c03 0x1f844a8463f8bb2 0x1f5c23b87e309fe))) (q (q (w 0x180c11c8b4106b6 0x1fd40d780a50fd6 0x2d043f542398406 0x1f6c23a80a50e8a) (w 0x5400780190472 0x8e610187f5035e 0x80c3fa85a314d9 0x63c26585d48d1b)) (q (w 0xae422e801d1a7a 0x1ff406b80f5055a 0x6b44bb828d138a 0x1f0c3c181b90842) (w 0x19ac346826f1262 0x2943f58c5d0f8e 0x6416886a712de 0x1e741018015001e)))) (q (q (q (w 0x6b648c87cb05da 0x24640d6823909e9 0x17642d2820c835b 0x80c3fa81af0352) (w 0x6be3368c548353 0x80e48a823f1489 0x83625884bd110d 0xfda11ccd6f07ed)) (q (w 0x38146ea44f59b42 0x1aa63638c308d1b 0x360a35fc4bf1c51 0xd2c0234705897e) (w 0x1c9e27c8a1e808f 0x279a3acc2051131 0x19944e5479d831a 0x66e0ce819a8faf))) (q (q (w 0x179a09ac2e50269 0x109c35842e58b3e 0xc9e2d283268bcf 0x120a358c4291859) (w 0x199c24c44838a1e 0x1fb63618dc28933 0x35fa24fc6cd093d 0x16c42eb47f58d9a)) (q (w 0x22e006808a8baf 0xd222a9c35b0aa5 0x143c22b4349821a 0x16ce2d98b6888af) (w 0x301a306c6cd0c19 0x6ac34a439f873e 0xb1636682c48d2b 0x11323fec66910cd)))))) (q (q (q (q (q (w 0x31bc68e444d832e 0xace2c682b28fff 0xa721f7c59b07dd 0x674608429d9642) (w 0x1a0c696458d8da2 0x12044ba48678d8a 0x1b4444cc19d0b1a 0x121e243816492df)) (q (w 0x9f24becbdd1809 0x4bc09589878022 0x16dc56386469313 0x348c10f89c49397) (w 0x12bc4e7421f856e 0xe2c339877106fa 0x31921bec7010e76 0xaee4e78d230576))) (q (q (w 0x67c579832d073d 0x12be30d85611032 0x1cee45485891019 0x27464648c591195) (w 0x279e33a847b0d21 0x28324fccd75114d 0x2c940f94a038ce6 0x287e26c8bb0942f)) (q (w 0x2946083810d1011 0x19bc29f85a112b9 0x1c6043807092bb 0x21e33684ff18f5) (w 0x294e25884bd1bb9 0x29262808d251491 0x295e6ba802b1151 0x29761e783cd1489)))) (q (q (q (w 0x297e40f802b1019 0x8fe11d823f0ad5 0x1434532c17b1be9 0x29b627d8d3694cf) (w 0x29de29883b50a69 0x357a547ca8f0c09 0xeec5d44a9380f2 0x75448f4a9786f2)) (q (w 0x2d92563c5891547 0x12d42494b1f9896 0x12c43754b21825e 0xb743de4b238846) (w 0x2cb62348908964b 0x7d40f9825d00d9 0x1a0c28686b680db 0x2d4e0db82cc967b))) (q (q (w 0x2d664e28e5112ed 0x8aa599c6c71665 0x19a429f8e2b0662 0x24a616e89288457) (w 0x29fe083842914fd 0x2cd25b4c3530701 0x1bbc150457d8afa 0x106c20e838b1692)) (q (w 0xf142f642a18c8a 0x138410143c58462 0x20ac01d882c8407 0x8b220ec47308da) (w 0x17b636281cb1bfa 0x71e4178993038d 0xc52322c6c51851 0x1de41d883d00ee))))) (q (q (q (q (w 0x2b0c03b803b1055 0x1c7203bc83b107a 0x19d448e83158e02 0x2ad450686930376) (w 0xaf2377c5c30b1e 0x1c0658282b311fa 0x11bc414841117ed 0x209441a82b30efa)) (q (w 0x1dc26c882f1056 0x273a38ec25d0ec2 0x14bc41f891d892a 0x2cd64178993038e) (w 0x2cd41f885230ddd 0x170c412883509b2 0x163c03b857507da 0x11a423786ee8a47))) (q (q (w 0x308a377c58f0aea 0xaf454881b50642 0xacc6b888fd0efa 0x125448d883f160a) (w 0x107441789930dde 0x18941e783ed0a46 0x112c23483d112ca 0x170c2c78825106a)) (q (w 0x7e21e7c0771076 0x6d416e838b03be 0xa5c15e87a1198e 0x2c1448a8a130a02) (w 0x186441f852f0ce6 0x12842548d17105e 0x209441a84950956 0x20ac2e186e30b1e)))) (q (q (q (w 0x1dc1e7882d0076 0x20fc20e861883bf 0x1dc41d81df1406 0x77e1f683cf105a) (w 0x14bc24a8a03107d 0x107441789930c32 0x18941f681df09b2 0x170c2c783cf105a)) (q (w 0x287a0efc0771076 0xab43ce88fd1b5a 0xa6458284950936 0x19cc66382b30efa) (w 0x20d43e38277107e 0x1dc41985c3104a 0x1d840cc825b04ae 0x10b41e881df04ba))) (q (q (w 0x20ba14cc58f1076 0x20ec14c82bd883a 0x208c07d828e8533 0x6ec0f5867715ea) (w 0x20d455a8a0d186a 0x77c2e1858f104a 0xa64415803b105a 0x107441d41bb80ee)) (q (w 0x254427c8d3a879f 0x1c0220ec1991236 0x20bc20e883f0e3a 0x20b40dd8495079e) (w 0x66414c882b0076 0x97412b825b0ec2 0x209441a883b03be 0x107415e41bb80ee)))))))) (q (q (q (q (q (q (w 0x20ec180883f092a 0x25920efc0770376 0xdfa12dc5c31cfa 0x20a44a181eb19de) (w 0x33b42ba83230c4a 0x77c50686750cee 0x169c2c788250156 0xc8430d85430ac2)) (q (w 0x170c60781b50afa 0x1dc0dd883b04b6 0x9dc02a8bd2836b 0x71c1bc83831326) (w 0x20bc1f683f31052 0x1d8412e8beb0c4a 0xc04190883f036a 0x150c41d85a70afa))) (q (q (w 0x1dc2e1858f0c36 0x159a02ac1bb0ac2 0x20c20dac5f503a2 0xce422041bb80aa) (w 0x7ae0c08a4c83bf 0x2a3a12dc64b0d65 0xedc2ac42778c9e 0xd5c03d8af88533)) (q (w 0x1b8a191c45b0603 0xce63a5838b0ba6 0x7121e7c66917f9 0x362c44583f38e36) (w 0x3ac6d1441d8b4a 0x15663668d728a47 0x19ec16a8275053d 0x8ae2d0822a84eb)))) (q (q (q (w 0x17b414fc2bd1075 0x20b427f822c857b 0x20ec15e882b08d2 0x366215ec29f0d8a) (w 0xa7c41d8ac30d96 0x20b451d892a8acf 0x8b4411803b0102 0x20fc2b3883d0da2)) (q (w 0xa7c2908993057a 0x174e28087388aeb 0x15d44158469105a 0x1b4411684d91046) (w 0x20fc41d8567107a 0xa7c2908993057a 0xaf61d98440845b 0x1b244a88ad31a91))) (q (q (w 0x37b2294c529053e 0xa7c41685290806 0x14a614f82ef1076 0x14a40248503038d) (w 0x20b4234882b0a42 0x14a641f883b053e 0x14a427f8521038d 0x6220e3c29f107e)) (q (w 0x3d45b14189872e 0x314c22d87a1039a 0x71c14f88230412 0x13642e945298bde) (w 0x71c14f88230a52 0x8ac0dd452980ee 0x1a1c11688391006 0x15440141bb80ee))))) (q (q (q (q (w 0x37b202ac22d1072 0x20b4234882b0376 0x277a0ddc83b0a52 0x374c41d4095812a) (w 0x8241e84529845a 0xb743d08567885a 0x1dc0e3829f152a 0xaea2bac8230376)) (q (w 0x13a458384ed0b96 0xaee415803b105a 0xb5416d8a450aea 0x6ec2948a95074a) (w 0x14844118825106a 0x19cc1168839053e 0xaea0ddc1c700ee 0xa7c2908825106a))) (q (q (w 0xb6c16a8673074a 0x20e47088a45152a 0x208c0e3822d154a 0xb743d085671076) (w 0x208c0dd8aa5152a 0x71c03b822d053e 0x6ee085812280ef 0x209c02a88411061)) (q (w 0xd441ac804919b2 0xec416846f1052 0x1dc14f883b1056 0xf441aa88288077) (w 0x1dc01d842d08ea 0x2de4411403b9076 0x2a944198077068a 0x8b401d8e11038e)))) (q (q (q (w 0x36941b2403b9076 0x34a2024c48f0216 0x73c50b405587ca 0x71e2818a4680ef) (w 0x214a116c60d0d39 0x37ec60d429f8762 0x37c64642bb8e4e 0x362c68a832687a3)) (q (w 0x14fc2cf899e864f 0x2542276c66b0c06 0x159e258852989f2 0xbb434b8e610de9) (w 0x1fb43018bdd19fe 0x25f22bac67d050a 0x2daa2e9c40f0b46 0x27822f6c4b30986))) (q (q (w 0x140c5b543ab8756 0x12b400b460d89f2 0x1a0c35b44ad8bce 0x128c45945e78cd6) (w 0x19de01589f88c33 0xb0234bc4b9140d 0x52e0be814b17d2 0x1fa34ec2e90581)) (q (w 0x8e11081470046 0x289203fc50f1599 0x39c13e4147947a 0x1bbe2108c5119d6) (w 0x77a380c5c310c5 0x434444471b897a 0x231459688b28e3b 0x7bc5e58b968e4f)))))) (q (q (q (q (w 0x14dc27b88368e73 0x6223a5cbf90a62 0x3c449e47618a12 0x19443258a588efb) (w 0xba42ee8c768f43 0x7a2174c2f7128a 0x13ec59045dd848a 0x283c32c8ac48f8f)) (q (w 0x208e08780e90256 0x30ac3248b9b1351 0x2bfc411827d0efa 0x35d4457477d8842) (w 0x10ac4c048238056 0x2c32215c6830a12 0x130429848258562 0x395c46f4827832e))) (q (q (w 0x2ca414cccb1036 0x2ab440d40b3892a 0x6c406b8c6911be 0x11cc45789c50502) (w 0x240c482826f1136 0x1a2c43684409057 0xf245cb468b892a 0x2e2c3dc829b0d2e)) (q (w 0x20b643e88f31242 0x226c23689b71181 0x2c7423688c0905f 0x32dc5cb8151091a) (w 0x173c4168907105e 0x23ac3458ab50d12 0x1c1c38487e50ea6 0x150c5f281b900ee)))) (q (q (q (w 0xab4481826f11e6 0x206c4d882b70562 0xae43c9818f01da 0x20b644d89051056) (w 0x270c09185a11b95 0x305c652865f17da 0x20be1fb86690662 0x206c417882d11bd)) (q (w 0x9bc44d80ed1362 0x20ac15c8793031e 0x11cc457482b920a 0x9f2415c9031056) (w 0x20b63d283550c26 0x9f2150c2a10c8d 0x20be549812300e6 0x3d408589f1125d))) (q (q (w 0x1b843cd827c9063 0x206a3cdc10d020e 0x287446f832118b2 0x1e6c5a888eb1996) (w 0x15f466d8a9c9067 0xc84198843d11be 0x15f606b88eb0cce 0x39741bd83db172d)) (q (w 0xd5c22d81790afa 0x2d4441986e100e6 0x22bc3338c970f36 0x15f641188c108e6) (w 0x20ce3368509015d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,8449622212787215507604),(3,139104395829405),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,1207024627612819469),(21,139102516093015),(22,8117414157133615906949),(26,544755279439118145865691381904),(29,52),(31,139649050722388),(35,15034024023),(36,4665503919204469304586515158130836),(39,67103094448298091678449812),(41,9076843046387410083975),(42,126457260597391),(43,113260906135695),(44,3984965149812410785837),(47,1148550411634647175),(51,3837251556495415623687),(54,2292169798502987674237165998489604),(56,61964864567030738534408327),(59,3837170492802037260324),(63,1148540514956050552),(64,1085491219550281888),(66,626464157218677831915835392145),(67,1148541614467727495),(69,68009641239055924328562821),(70,4462640200925449885942090529144952),(73,918838238302544004),(74,77681674985272013136994439),(75,4442283510990026350577335271522436),(76,1085487370991116421),(79,2150185501824244315472405742198790),(80,67),(82,1335399),(83,1004398385019617423),(86,5841571674518847198156731424276488),(87,1108007568822427798),(89,8154023886062407295017),(90,1153061708313116883),(92,3099179117818564100100),(96,16980386007),(97,1148557009375387855),(98,8302034753246343700625),(101,340322912878049595222002457726033773895814),(104,1466523),(105,116010960257179),(121,549710363109187388973622886534),(124,4361089485184458987609403947409449),(125,14647106643980540108804),(128,391843407506776071),(136,999917328669073543),(137,117658348609669),(141,66196547657539709675143308),(143,139654150996065),(147,1416251145350842234205020179713939033307627524),(148,36874525164759746403885085),(154,1139513522008613011),(158,1085491220020068512),(160,1035942826683719814),(163,4685981958661636603974),(165,470474342650882534234549002381),(170,67405731857672160349945996),(174,1153060606586691772),(181,549711270910478344306795102350),(188,138003139313814),(196,77380661402831324217852123),(205,140202833797328),(207,1085494519158989007),(208,218259904036963),(209,224307217989731),(210,138554573168781),(211,623995532539951397781544075397),(212,139103590490275),(214,140200551743609),(215,1148541614467752086),(218,4169432591651031081001),(221,968361891486400648),(222,17614340000011127101951973209923690502),(223,454892702778236933),(224,10773348923201055662084),(226,11544076420),(227,9445881516150522241184),(228,1040455223410835663),(229,9445818456958840709280),(235,1080933736537448515),(237,3837386691972967055367),(238,633901772974235567993786728488),(239,990909029768396933),(240,5152341178370962201361577613508743),(241,11678310534),(242,15436464295),(243,15436406918),(244,126455515504774),(245,9445746390018416697501),(247,9408920465212465315952),(248,2109620688057955812204622354128902),(253,5111771407403501709985382783303876),(254,1153060607592603709),(255,1139536064346128471),(257,572025878663061551),(259,9408979023553701060770),(260,123709488152735),(262,1013431426489106552),(263,1148550411634589886),(264,14647097636781151133702),(265,102266259734690),(267,563007134804353069),(270,1148557009375371469),(271,572025875844210733),(275,1108009218089869462),(277,76171182113334440891064518),(278,5192923331761572853469155495108770),(279,8744747577974843482260),(284,139103590449315),(287,468430990793498671),(288,77380144857966262831538351),(291,12819161239),(292,76775645059170552631640265),(293,999920074226901139),(294,633902378470275654318923940002),(301,9445881518900643741918),(304,33853833920188962826453008),(305,102266460979345),(310,554003234286264358),(312,17046528094),(314,571990141984759834),(315,74357977846845786440712392),(317,12483715218),(318,131951194325124),(322,1148557009375518910),(324,631425893670518139329705582754),(329,9445746393866841620625),(332,8560320689428623818916),(333,110621398517234025747955790),(334,2576145825548438615441329004773407),(335,9335137994716411928738),(336,11602029736067160643177355063993889164613537595422),(337,1013428127148531847),(338,633893310382781764101198798994),(339,571987392802840598),(340,609140252142313809124835680402),(341,1013422626704695429),(345,314474553374970577862586286109),(349,5192928284427723261816041662652576),(350,990909030037299348),(352,103915527094429),(354,626471413245720451389116907677),(356,1153060609002799277),(358,1842008532686258180),(359,77078097884002593556127901),(369,594282856124500891624589729940),(370,9076883578784258318534),(372,5192925804921125558695575288037535),(375,140202833838288),(376,5172564160201938812958670295548046),(377,4685981958661636603942),(383,1148541614467727558),(384,64987179291709346206105745),(386,628947897159989211547749826710),(387,116561655931021),(389,141297311711368),(391,80273342496835),(392,9003056068993060733060),(393,633902075796053850299794325710),(394,2150158272584468679683760567369732),(395,544992186539229222),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(401,67103315993876210384027793),(402,7342299594476929605673),(403,633898146344278616346611490854),(404,11953868503918762827780),(412,67793163363561775000773786327532978220),(414,20771641885506934479092479140827562013),(415,1026932878649892996),(416,1026937276696404100),(417,1026937276964839556),(420,7932780075512048377919),(421,123158725075031),(422,12027664488512367419398),(430,995397782834733202),(431,609136323133350497794323972231),(433,77077913371533560258347208),(434,1035941177416278150),(435,1035945575865442438),(442,74357535124984168784773257),(443,66498779337650835523969156),(446,1416267480067650652310865052586768851905495086),(452,1044961021792911492),(453,15053020595190753755202),(455,923326993851793540),(457,3800421122591674408991),(458,932334193106534532),(460,1148557008301646014),(461,986377388634980484),(462,1040453574143418518),(463,557138912068617926376648736870),(466,4612235519711716900941),(468,68912756696696125531791401),(469,68727664648261),(471,2211045119104011747347490360803356),(472,1139543212245262498),(482,138554371768461),(483,604186074244249557507080036548),(485,468430992672694351),(487,8892393620049025999012),(488,562996686356914205),(489,1153054010859290829),(503,65799361937179488204363274760380432425),(505,628946386297930151885490397316),(507,1966243),(521,9482347116149087568012),(526,76775681912126304075489481),(527,77380587539282836839481501),(533,5172559208745083154613084496306308),(538,1080922741421121609),(539,1031445275377049801),(541,76473634987712128990503090),(544,120960574849172),(547,1108007568553976006),(548,1130537661654278292),(550,68009936450019195381588112),(551,1139543211977121952),(555,9445881514500583710918),(557,122060220711062),(560,1148536115969646727),(565,544994385696464934),(577,1153061706769506511),(579,67103537435885281555505302),(581,1139543211574468808),(583,999917325514866823),(584,9445872513900143747292),(587,123314344747336099095494722),(588,9335178530960543686844),(589,2535563671855448907461402672087084),(590,1013423726283423879),(591,9335137994714801209506),(598,9076811512392852275335),(599,8892371100951109099721),(628,2576128491667288936085707345477676),(630,1148550411634647214),(631,139102583947304),(634,125908377215139),(651,567041223198826935265332330629),(652,1144037465621446814),(654,1071984270166769830),(657,720662262109577349),(659,1153060609405583580),(660,140202833838299),(661,71335183677961896652873934),(662,4169401061505434361873),(665,77379554490085665703985309),(670,1148550408748392593),(672,15436906723),(674,64380760693730304969900069),(678,139102583947384),(679,1144024264971591777),(680,959380530956247174),(681,8560329705974398599375),(684,76473450277056119081025696),(685,604184865318429932429323190405),(687,21103644531929143198848045331077283846),(691,140202833830101),(692,1013431426489106472),(694,9076843046387410583703),(696,9408924972109419585698),(698,5192928284428313634194192244326562),(701,572019281996062790),(702,626470202843715411614751973429),(709,139103322202327),(710,132506252460233),(712,1080989268317249641),(727,69826371149886),(729,33854018585804027250196524),(731,7181320242),(732,7674750854956036792462),(733,131948576833616),(734,37480611392548597035008028),(735,1382790499314140931340552006288776257144504326),(738,73752592523262044281217174),(739,1144037465621373086),(742,571987392802971689),(745,9408924972110761762978),(746,544758000333995134207485255828),(747,37480722248663321169739820),(750,126456656355462),(751,125358687723606),(755,9445881510652762874046),(756,1080994217999302828),(757,1135039063399170220),(758,9335065932723589333078),(761,69822882403525879189782660),(767,120960574849181),(768,8892375591354986168456),(770,134705074331846),(774,9408852910117939150934),(777,936859236700815495),(778,1080995317645164718),(779,1144046262788145326),(780,9298113844446847803421),(782,981899631221940264),(792,631423777459952433327421112520),(799,626471413245770012429454573768),(800,65894242622850079749456006),(802,9408924968812025708745),(827,1139536058171293783),(828,680113366412705823),(837,4320519713612203513501321710182441),(838,131956831363177),(842,70126220901799928511668391),(843,66196547783641049131622548),(844,9003074083390563582116),(846,860291443549528221),(848,1153060608667254972),(850,1148536116574019782),(852,140203907473567),(856,135254360244371),(860,1153061708313116862),(861,108313439240333),(863,1139534415615606868),(864,9408978976266580131912),(873,3099179116718851145732),(874,67102393472023290916814995),(875,1787965337157812228),(876,631425591254555267487008948396),(877,1751958533056086060),(878,1823994134176776196),(879,3837377660034230853670),(880,1080981018557595760),(881,68726725238869),(883,1008923424519667808),(884,3252501),(885,1031445275242807497),(887,9335133488917090312326),(889,572025879736934462),(890,8265145769249180598430),(892,2150098844208105591414070947512326),(893,252559716987521837668862312452),(894,9335011878529454563485),(895,1769972931565568044),(896,37783101295547711215804457),(897,1783483730447679532),(898,1139532216055480416),(899,1819512527466643500),(900,1842030525603495980),(901,3984965149810598518789),(903,37783101295547713162223652),(904,7748474768760792842387),(905,3350845),(906,9445872500154369015956),(908,8264596261364828643369),(909,1013427027905249413),(910,127008023134343),(911,3252549),(912,671091873372586025),(913,2150098843603716459575852614696964),(914,1153060607123661005),(915,138552828133500),(916,3252551),(917,3318087),(918,1139543212379906212),(919,14942340130748496445506),(920,604187585475324561788092661965),(921,2535563671855190644012429787316228),(922,9445872508950864896200),(923,4685981958111746252841),(924,5192928280498714366078497106165872),(925,1035944470648791124),(927,80273342496875),(928,80273342496808),(929,1026900988382969956),(930,900800198816596040),(931,277331515939669825596911108140),(932,307042076661112988414421516332),(933,633897843965317321797143887984),(935,980486596373007170792585642030),(936,954843394345042004),(938,1134987379439861884),(939,1143994578694602878),(940,95117487751301),(941,711654512695975969),(942,117661166936161),(943,4169450606598088368145),(944,77380661402831324217827543),(946,544994935452770340),(952,309519165997544756919495245870),(955,74357793311820262300000297),(956,4564094347064296982101504237215799),(958,72543740499637508886487197),(960,1108007568822427783),(961,963850593599782998),(968,9335137992517053128864),(973,73753330402038791604985968),(974,990895282651799685),(976,5192903521998868706160415431975069),(978,127008023060627),(979,711649014467035166),(987,9445872513900546457788),(992,1035953266741813289),(994,9408924967162288111778),(995,9224385467181551575197),(996,463926291520102436),(998,609136020754357694537387278470),(999,80273342496822),(1000,4949474988141426546028659145416852),(1001,1035908187637710950),(1002,454893802491289620),(1003,9335097462319832735945),(1004,126457259958377),(1006,5192923328738667914020240177209492),(1008,1013431426489106595),(1010,3911173669917072728105),(1011,7379355228705555161173),(1012,463926290647785513),(1014,9408979022454189777058),(1015,120960574365829),(1016,1013431426018992285),(1017,463901001746030614),(1018,9335151512112028041378),(1019,454892702778335252),(1021,9445746396615218036881),(1022,1044961022397030596),(1023,609136020496080754006671147156),(1028,1008886589873487968),(1036,8892371098751414640836),(1041,1139542655241158743),(1042,68725651234869),(1043,1153045214564884637),(1044,4868310683476009767456503253884981),(1045,76171181577333508002996277),(1046,72544072541028086879649924),(1047,72542965488657643831722130),(1048,72543481956942815827517493),(1049,140202431144086),(1056,125908377215123),(1057,3984965149811403989012),(1065,9335137994716411928752),(1071,69218862368708617372147772),(1073,3984965149812410720297),(1075,1148550411634614491),(1077,1085494518890438791),(1078,7268503610982702424105),(1079,76472860084835697019748486),(1080,8302021238599640678559),(1081,1026930674324283433),(1082,9003096605238333579453),(1083,1139543212245614780),(1084,2150098844208105591415719610859524),(1085,2150098844208105591415721020260358),(1087,623994622598536329341751165000),(1089,80273342496888),(1090,68010194853064910488985750),(1091,119860593524856),(1092,1040449725516660871),(1093,1085493419378811013),(1100,1153054010859282633),(1110,468396903785209861),(1119,468400752277233669),(1127,9408924972109151125670),(1133,4169459609948582707241),(1134,9445746392767196111008),(1140,138546988802140),(1146,69825297080351),(1148,69825297080375),(1152,3837197511650619736100),(1159,116561655308385),(1160,123159664599094),(1161,123159665344633),(1162,69827377741886),(1163,572025878461472799),(1164,140200551743650),(1165,1148541614803255456),(1166,121504558719084),(1167,3837386676579804168214),(1168,572025878662799391),(1169,77380144857964065217847501),(1170,544759509646406076895413289100),(1171,67624126308374),(1172,572008833413799958),(1174,66498779337645890406187165),(1175,34088551882774),(1176,391847256133115935),(1177,9445881522748330311893),(1178,1148539965200285846),(1179,140202162692255),(1180,954846142989500446),(1181,1013428127551529110),(1182,9002970490153102114949),(1183,9408979014206107541666),(1184,8744711522236567945300),(1186,105014904504479),(1187,495453140528439366),(1188,1148557009576755388),(1189,9335043403724027068446),(1190,2150173131189928875084353894891550),(1191,10805313566),(1192,140202833854684),(1193,140202833838239),(1194,4464621033075656753200),(1195,64987179143083960426365063),(1196,141295700902008),(1197,76473561187226685007274180),(1198,1040457422434017446),(1199,1040449725517078678),(1200,1108009217821393055),(1201,9003024534998502449353),(1203,999917328266346631),(1204,9408852905719019782279),(1205,8486529217774857560160),(1206,10805813278),(1207,132506252435657),(1208,990909029768831124),(1209,999917328266281095),(1210,9445818456959310438560),(1211,30240126828564),(1212,9445872508951536042172),(1213,139104663568468),(1215,262470492037476332793191841836),(1216,7933005284632488460420),(1217,9445872513898734330044),(1218,1148541615004549255),(1219,8855419053362740609158),(1220,72543150154257864512987270),(1221,1044947826982305928),(1222,1153060607593439420),(1223,4058752127206357917734),(1224,9076766473647195152519),(1226,116559037857876),(1227,117658549485654),(1228,1153045214430617760),(1229,1031448024156020871),(1230,4685981958111276490793),(1232,4685936917165052977193),(1233,1153061707440586911),(1234,1010196854899879905402200621122),(1235,9445746390018014355616),(1236,995412629462950021),(1237,8191322751502737924146),(1238,1040445326731427912),(1239,563017030140600349),(1240,959379434061930644),(1241,905311496099233937),(1242,9298167940976811278497),(1243,1148536116775346377),(1244,936835043887792261),(1245,563012082607030332),(1246,9445881522749001547998),(1247,4686017992406793510960),(1248,1098995421160743045),(1249,623995533130310267332200071364),(1250,32989040255012),(1251,37783101313563761207377956),(1252,1139531116677685405),(1253,2474706541639984282934696663859250),(1254,34088551882790),(1255,69827377856604),(1256,69521647351997886754103337),(1257,572024229194031135),(1258,1153025970023956541),(1259,1080989263283986486),(1260,633901471333153050184327495884),(1261,905303798645309480),(1262,8855464086055177527368),(1263,9482626340975587541134),(1265,1085491219550249117),(1266,37783101313563761207640132),(1267,68725852823612),(1268,572008833883758630),(1269,9445881522749001547966),(1270,30240126844950),(1271,1098995421160382485),(1272,8855148793948214386743),(1273,1108003719926767639),(1274,66498779238544706425299091),(1275,62871190005867435479146638),(1277,563000534983155732),(1278,95044101807845562051576279652705288964992658234097708),(1279,1031445275242299525),(1280,1098995421161267333),(1281,572025879736918108),(1282,139102516822173),(1284,382838957232504861),(1285,1144032512986611838),(1287,1108007568553975958),(1288,563017031214342189),(1290,8302025743298779676831),(1292,544757996422839463842024857636),(1293,8302025743298712887456),(1294,1098996520874180756),(1296,9445881522747256512685),(1297,9445818464106941358256),(1298,572024230469492830),(1299,69521647356559219467255944),(1300,116558702747783),(1301,170158797070203461017491916287379673071620),(1302,1108009218089869510),(1303,1148549861475606648),(1304,21104030009139818081447655068085469228),(1305,69219231389185426411004063),(1306,4685981958109665878057),(1307,4058752127206894788649),(1308,38387564205356125449019433),(1309,572025877991710751),(1311,1108005919286091926),(1312,9445872500153832251552),(1313,9445872500153832145056),(1314,69827377872990),(1315,9445818456959444705440),(1316,9445746393866707402911),(1317,9445818456958974943392),(1319,9445746396066401747101),(1320,1008924524165496928),(1321,8302030245798761529416),(1322,69827377725500),(1323,1139537157682937943),(1325,1035937873579024425),(1326,69827377635407),(1327,558512880086581288),(1328,9445872513900143747260),(1329,8855473099851636269140),(1330,8191340761509711290518),(1331,9408825870374541697174),(1332,65894316409826377138217092),(1333,47832447107091),(1334,9445746396066267529375),(1335,1013430327111630998),(1336,1884323),(1337,8892371100950437871782),(1338,1080989263015518249),(1339,1153045214564819104),(1340,4685981958661636489264),(1341,77379148612163800453095519),(1342,8560329696077853819015),(1343,140202833797267),(1344,4464575966839121977352),(1345,9408852905719624155286),(1346,69823915677937124003561619),(1347,8855391997672062066729),(1348,572004985123282975),(1349,508963937866604583),(1350,139100905914530),(1352,123709353918621),(1353,905311496569012357),(1354,69827377872958),(1355,70126110248358183530209478),(1356,1080973869852729385),(1357,9261364533069014925476),(1358,32989040254996),(1359,117107988676648),(1360,116561655308375),(1361,3837386676579804192790),(1363,77380661308244735383117984),(1364,42540427933790804778730348264128422098),(1365,562979093835259945),(1367,1153061704957296799),(1368,4612194980714644938793),(1369,6973432271944817221673),(1370,4612172464368527310884),(1371,382836208453361669),(1372,9445881522749001294014),(1373,1144031413340717084),(1374,69825498669118),(1375,74357129229031411410845828),(1376,122060220211335),(1378,7932901679850289528979),(1379,4464575975085928947734),(1380,125351909728297),(1381,122604070346814),(1383,1076422440328495152),(1384,140204712845471),(1385,140752589652175),(1386,3837386691973973729321),(1387,463926291654434857),(1388,572017632325591071),(1389,7674777890300112208007),(1390,9334710100518767632471),(1391,77380661434362020106969276),(1392,1148536116574019785),(1393,9335183021915317543032),(1394,1004420928095117432),(1395,9445818456959310438557),(1396,139104395993301),(1397,1144034165945630846),(1398,1148557009710989502),(1399,9408924948467973095583),(1400,1351821),(1401,1040455223679312073),(1403,62129588469840),(1405,7932996253789706584092),(1406,4685981960860727042128),(1407,999917328266420359),(1408,571987392601514006),(1409,16912310332),(1412,8389484636),(1413,968387732626989206),(1415,68725651234845),(1416,9408965508355497582782),(1417,8154442782410202652792),(1418,7933018794881413316728),(1419,69827176046639),(1420,1148557009576886460),(1421,743151115872550920),(1422,1040453574143418569),(1423,4564091872093458728512109260570781),(1425,1031448024424554697),(1426,9297870651718048931895),(1427,139102583947318),(1428,139103322202271),(1429,1153060607929000143),(1430,138546787311701),(1431,486445391383175204),(1432,105007051849766),(1433,9408924972660920287408),(1435,141295566585910),(1436,1139531666433941652),(1437,8523702366),(1438,9445881518898898518175),(1439,1071983720276877513),(1440,9408924972110828986569),(1441,9003002018100078477460),(1442,139102583545977),(1443,9039863975001919627396),(1445,4612172464368527114300),(1446,108312969494662),(1447,9076811512392852299977),(1448,1040449725718405270),(1449,123615100264526885496700934),(1450,67103426737414140121596054),(1451,4612194980714175078429),(1452,262463237633904823839481896966),(1453,118203875909655),(1454,69826370822199),(1455,1022374296796299300),(1456,623995532539951397781544075412),(1457,571987391796207638),(1458,8043748802220925706402),(1459,68723436593188),(1460,8560226112736668483719),(1461,981902380337037398),(1462,7859249836836194402440),(1463,1139532215585316984),(1464,9408947495606255190178),(1465,170161456337575601869779096912309474443270),(1467,9445746396616157946057),(1470,15089819494550180372486),(1471,86321663099000),(1472,8892371093253386739848),(1473,1085487370991116408),(1474,887265758219247657),(1475,9371954918371362455710),(1476,604183655986723406334272274580),(1477,122408425186410819356295234),(1479,8228216247351033626654),(1480,4612194982366664065072),(1481,132503634845858),(1483,1080983771162443888),(1484,1040453574143320214),(1486,70126110207819738898301060),(1487,9076843046387410583686),(1488,8892375589155761168519),(1489,594281344819589377503037358216),(1490,8560293666731079549064),(1491,1044949476249747589),(1492,70126110207823587592184006),(1493,633902378359595187678180262094),(1494,7674750867053080666247),(1495,7564070402610823307400),(1496,8523395679379461947524),(1497,1026938368556441637),(1498,66498484090639526938181777),(1499,77380661420849022000152751),(1502,7674638256168252850309),(1503,981899631557910648),(1504,140202431144134),(1505,77078097884011393944461510),(1506,1076486768202145926),(1507,981886983952621719),(1508,77380144848943670346965168),(1510,9445746389468392456351),(1511,549707643026093256057979797638),(1512,557139212270719285252192338054),(1514,87421308928040),(1516,9002997513400737833108),(1517,633894821650777291323883446432),(1518,1148550411634221218),(1520,609136323133309965396133789758),(1521,968356942006222888),(1522,131956697145449),(1523,1148557008704086178),(1525,4169450606599229276177),(1526,950370033166598281),(1527,609136020496080754009288392838),(1528,572019281996005438),(1529,1134976931394469928),(1530,572024230469034015),(1532,9445746393866841956512),(1533,86321663098920),(1535,1108003720128938134),(1536,140204712829085),(1537,1098999269787607236),(1540,77078356178959722744570018),(1541,563017029805056029),(1542,572025877857476637),(1544,9445818456959444656288),(1545,37783470270965980770877486),(1546,1031445275242733716),(1547,1031441426750709908),(1548,83017289097266),(1549,9335034403677772824780),(1550,1098999269653364869),(1551,9445881514501254660255),(1552,9445881516150320775343),(1553,4612194982366663966756),(1554,981901280825409620),(1555,77380144830927622167199917),(1556,9445818456959444811977),(1559,1144046262788145329),(1561,9076883578784056991945),(1563,9445881521099398504670),(1564,1013431976714305617),(1565,589329584920792349826102902918),(1567,9076870067984168173734),(1568,8302025743298712903840),(1569,8781695141208057897161),(1570,936859236700815493),(1571,140752589652176),(1572,9445881514501254799550),(1573,8302034745000006516893),(1574,1008926177124515936),(1575,896276805966422114),(1576,1139534415078768788),(1577,8781690632659889864870),(1579,62871706577752443885592712),(1580,463926291520200745),(1583,1139543211977023645),(1584,64078972100322948356833412),(1585,4685936895723972141087),(1587,1108010317802823878),(1589,77380661380308926490812592),(1590,1139533859148005463),(1591,1108003719927685270),(1592,905310946343420049),(1593,1098995421161300116),(1594,1148544913002610895),(1596,1031448024021835924),(1597,1108007568553951367),(1598,1080994217999245484),(1599,122060220711047),(1600,122060220784775),(1601,139103322226908),(1602,1135030266232430748),(1603,8892362086054467592393),(1604,1108003719927357575),(1605,8486484173537817460935),(1606,562980193548083220),(1608,69218862368687170989236274),(1609,38387859393793702119153681),(1610,1098998719897100436),(1611,1139528917520589001),(1612,139102651064477),(1613,562979093835128852),(1614,1139534415213011140),(1615,8560329692229227577479),(1616,1139543212715376797),(1617,7933032307332180639879),(1619,8302025738900263403679),(1620,532376483951850966704941203551),(1621,8560329696078257004680),(1622,140752589668560),(1623,68725181423645),(1624,1153061706366836926),(1625,1013429776953188487),(1628,716158662347915399),(1629,8191286701821508419719),(1630,572025878662783005),(1631,563017029805056045),(1632,563000534513369133),(1633,131957436235919),(1634,8855446084306689687696),(1635,4686022496006420889679),(1637,1031442526463664276),(1638,8301971678658546483336),(1639,238715522013962260),(1640,8560329705974398500998),(1641,1153045213558153375),(1642,117661972889721),(1643,1044962120633180246),(1644,120960574890117),(1646,8117526773515532419205),(1647,74357719596934552016502918),(1648,9261373532570748764310),(1649,1130538761300140182),(1650,11678310551),(1652,103907406004260),(1653,1139534415213011077),(1657,1153045214095081631),(1658,81917307691044),(1659,1148550411634647206),(1660,3837377660034230853640),(1662,463904850171043881),(1663,1148555360108077278),(1664,3800484172986658979881),(1665,633901470742785174533928779980),(1666,9445881521099197178046),(1667,1026932878649893001),(1668,549493036447842323),(1669,9335097462319832662148),(1670,81917643251765),(1671,633902377325937933076073472041),(1672,2150190453584401461496005454520324),(1673,1062977070777933987),(1675,10805313564),(1676,5192920848324896149781944296800412),(1677,122060220711071),(1679,486445391383273513),(1680,4612194981816908029993),(1681,69827377856572),(1687,103907406004244),(1688,9482617333776198566028),(1689,980482667327186425950868291625),(1690,572024229798355023),(1692,17614380569785721819540063253036343300),(1695,68726725271643),(1696,68726724976693),(1697,1148557009375502524),(1698,2150158270771006118243477641109550),(1699,572025879736934494),(1701,103913848496181),(1703,139104060448925),(1704,68726724984883),(1705,1135026966690889852),(1706,1035947774888738918),(1707,141304357847136),(1709,73753367372096930460311716),(1710,119860593524776),(1712,563000534983155748),(1713,5192928284126082183797983338430668),(1714,32040297805993102333558828),(1715,1008892638194090080),(1716,633902378359595182179548192902),(1717,981897982155915292),(1722,16979255381),(1723,87421308928120),(1724,1013431426018943096),(1725,9408852910118408527992),(1726,1013432525396369528),(1730,4686022496006420889647),(1731,1013431426018943123),(1732,9445746396066402181280),(1733,1085493418036633764),(1734,1148541615004549240),(1735,8265145769249046364316),(1737,42374213577184149730500987348122329238),(1738,8302016732800856170616),(1741,172884213875458018691234231915361341915180),(1747,37480611392548597034950684),(1748,4612194982366663966780),(1749,37480611401557445557133340),(1752,1148557008569884834),(1754,1148557009576755357),(1757,1085494517682479270),(1759,123705862979614),(1760,12684927108),(1762,9445818460256972906672),(1763,110510717608056),(1766,954878033323925636),(1767,8855464099249048592480),(1771,141304223629352),(1772,65974724632596),(1773,540478688555606045),(1774,981897982156275784),(1775,5192923329041194570895913798467746),(1776,860244157368016937),(1777,1085495618804056136),(1778,9335151509363181977757),(1779,9445872513899338244253),(1781,633901773527669425848631042248),(1783,657605269384102008),(1785,1013429776953188485),(1786,67103463518288104782012566),(1787,572023129212624927),(1788,711638568166678581),(1792,126459139006569),(1793,1035951067718557792),(1796,8412255762555746009129),(1798,1153060608063275196),(1803,4169450604947008987156),(1804,633901773675297423283573186764),(1806,1139532216055480360),(1807,9408979022453518598306),(1809,9445818437715709255840),(1811,67103020796430335752716433),(1813,1040457422299799716),(1814,1139532216055480440),(1815,1139534415614607388),(1816,9003078582042522960077),(1817,14905446626656480772125),(1818,1026935627428962436),(1819,32989308690452),(1821,1031444175731146949),(1822,7268485594932174037033),(1823,17614035657403322253988199937570127876),(1824,860235361274994719),(1825,75566055071188231870718099),(1827,5829743150421430951989),(1828,557140422819708244483805470773),(1829,1076480171736342663),(1831,1008916275814727767),(1832,262463237855265752723526688774),(1833,65894242622850078675615876),(1835,454896551404675113),(1838,139102919499972),(1840,77380144857966263838302384),(1843,33853833920188962692194320),(1844,9445872513900345131069),(1851,9445818456958437687455),(1852,604181237950562666751932416148),(1853,604181237950562666751932489876),(1857,1044949476249731217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c481857d1055 0x100c3b08b968afb 0x23440cd866d1aae 0x22bc60687929057) (w 0x20d63a584bd098a 0x12d445783d10f25 0x20d45cb88378962 0x1d2e482834f0e96)) (q (w 0xc2c54980e504f9 0x1a340ea891f01ea 0x20d647583451036 0xf4445786e10881) (w 0xdcc1b688350f26 0x67427b88370a5e 0x304482835706aa 0x22bc370882886e7))) (q (q (w 0x1ee2414c2b907a2 0x312c26c8501122e 0xdcc5b288290f26 0x241441589070e96) (w 0x3041aa834f06ae 0xdce468819d07ee 0x329c1b68871172d 0x3b42608a911362)) (q (w 0x20a668684408e97 0xae441b887106da 0x1a421b6c74b0f26 0x20d6653882b892a) (w 0xcac4144837833a 0xdb441b8b97097a 0x1ee43a587930572 0x67448386731476)))) (q (q (q (w 0x208c4828469115e 0x1d2e258895086db 0x355c46e81ef0e72 0x230423488af06da) (w 0x7be468819d06e6 0x35c0768c8d0f25 0x334084827c86db 0xddc32581230926)) (q (w 0x108c1fb836d1cf6 0x18143cd436d99b2 0x28ec4608a6f06e7 0x14bc482836d0f72) (w 0x14a4483819d1906 0x28ec482436d8962 0x1ee446088230f37 0x241c1b684fb09ee))) (q (q (w 0x241a1b6c4b10a52 0x2f043dc80f51602 0x11a4460820914de 0xdb6137836d115e) (w 0x116c414c4d9122d 0x1ee448289071062 0x100c39c48318412 0x3044188d570336)) (q (w 0xdb40ce84691182 0x1ce2418c8d103de 0x1ce64688d5711ba 0x23043dc84bf0f35) (w 0x1e6e5fc8cd31332 0x12542608c0b0f25 0x20de482819d194e 0x230427e83731275))))) (q (q (q (q (w 0x19cc41b87b91476 0x6743cd86cf120a 0x110403986e086e7 0x100c25e832b06f6) (w 0x1ce44838373172e 0x7bc1b68831115e 0x240c2be88d1033a 0x12f44b841ef9136)) (q (w 0x7be0f7803a86db 0x5821b9c83316c1 0x34220b0c16507d2 0x7bc42a427384e6) (w 0x168c1aa8ba683df 0x1b8615c8d228afb 0x231a39cc269184d 0x14da3cdc8c5139e))) (q (q (w 0x22d2418c5350902 0x1e1a41bc8c708d2 0x309241cc78908d2 0x335a41dcb6b08d2) (w 0x35044bf483d8b46 0x17641d8863a907f 0x2d0a31dc6cd0b3e 0xb7c4bf487d8cd2)) (q (w 0x129c3c348fd85ae 0xbc1ca491f8942 0x24ae52b88ba805f 0x2cba4a1cc6d116d) (w 0x259640788b91766 0x19dc3b281b909dd 0x1d9649589650056 0x28c233bc6771171)))) (q (q (q (w 0x1c5c1704965894a 0x1740b449718dfe 0xd5419a81fa92fb 0x14346fa41fb8a7e) (w 0x267e27c85e69327 0x2ad442180d70d15 0xd6c22b468b8372 0x102c29b44578c1e)) (q (w 0x27860dc8a189087 0xf9c28e40b38166 0xca61d583288a3b 0x5321d5c5c3138d) (w 0x12d4008435d86ba 0x133c61249c7898a 0x1bc18e49f98976 0x2792037c1230a46))) (q (q (w 0x26a40ef45238b86 0x284441f41df8022 0x2796086827c907f 0x1c8a503c60f1891) (w 0xd141b54a0d81ee 0x12fc6f5853686d7 0x285e4f28bb09427 0x28403b8101013d)) (q (w 0x28aa04fc1b904de 0x2ec250cc0a1056e 0x2c2a50bca17020e 0x38450c4a1f8216) (w 0x108c5ec40db81b6 0x2d2c2a283aa81c3 0x14c53e43ab8b86 0x271c6c3831a8a8b)))))) (q (q (q (q (q (w 0x28ae6f98ba6938f 0x30bc30b824f016d 0xfe46598640849f 0x14c1bf46178806) (w 0x44729405386b2 0x190600b898686b3 0x261e2628d87096a 0x210a320c01b0c81)) (q (w 0xa4c3204843832a 0x6560ca8843149e 0xa4e633856d08b5 0x26f2421c67f1835) (w 0x2faa518c60f0a1e 0x5c1ac4a3d8b86 0x12ec267864086b3 0x12dc2648640899f))) (q (q (w 0xfdc22b8e1f149b 0x29660c58a4894af 0x307424980c90631 0x100c32040c9887e) (w 0x2a3e158869094fb 0x2a961cb838d1a05 0x2ab63208cb316d1 0x100c55ac4f71ab9)) (q (w 0x2b0e5fc85370a62 0x110a566c66d0311 0x19fc25b86670196 0x260e70e89828197) (w 0x29b40408e771ab9 0x10fa57ac79f1b7e 0xe4470c4af99c76 0x2c1e2418986960b)))) (q (q (q (w 0x192c57084ff1755 0x12dc5824b0b8c9e 0x1a941f189bc960b 0x31f2586c66d0a1e) (w 0x10fc10385091c76 0x260c499824d1442 0x19b42108b0d1c3a 0x19f40158667101e)) (q (w 0x93640e87c30d86 0x2a7c1da83570c25 0xcac2108b61087e 0xdec08689da8c27) (w 0x1d3a4c1cbff0d62 0x149436b81d90796 0x2c3c3498317128e 0x2a7406c80dd03b6))) (q (q (w 0xd5440a8e010a76 0x11dc4058807068a 0x204c15c826f094e 0x76e1da8cd883b3) (w 0x1ac44c1810d0e82 0x184c33481d917fe 0x11dc405832b0076 0x14243cf8d5d02e2)) (q (w 0x51429084d90a26 0x766410866d103e 0x1adc1e5c2d1125d 0xea309c03b0c96) (w 0x249c34843cb8796 0x110c24286b705a2 0x148415c8a9f16c2 0x3d43098c7b028a))))) (q (q (q (q (w 0x129c336842108ba 0x1216126803b103e 0x287419d89bb1025 0xcf440a8a9f142e) (w 0x1f0c403803b0572 0x93440f84a7103a 0x206c336842118f6 0x26ea309c4850d8e)) (q (w 0x19a401d88130572 0x1214363881b0c26 0x207c253881d03b2 0x1af20ecc821049a) (w 0x2d821e5c64b0796 0x3d41f183cb153e 0x143c63786a518f6 0x19b421081d9072e))) (q (q (w 0x208412681450a42 0x936236880e83b3 0xea0ecc81d03b2 0x11cc40643cb995e) (w 0x76640e81d9090b 0x26c2309c3cb103d 0x202c406874f81da 0x2074493c47708e6)) (q (w 0x9ac62b49839aba 0x14244c141938326 0x26a466c49838a1e 0x276e2108ae11377) (w 0x1d044ed84771015 0x3b42478935020e 0x20740c784850842 0x20840ec877b1306)))) (q (q (q (w 0x11120ecc81d049a 0x201249ac64b0cba 0x1b2429a41d983b2 0x20440cb88211307) (w 0x261c48d49db83b2 0x186c41089db0a06 0x276e0ec8811032e 0xecc2348a911019)) (q (w 0x140c27f8d5d101e 0x764408882109f2 0x1b244134a21903a 0x28840ec88111042) (w 0x2c1c2984b0f93b6 0x2c3c4068469101e 0x1b2440e89db1442 0x20440cb861b1042))) (q (q (w 0x66c408419783b2 0x15a24edc82103b2 0x288629a85370a06 0x276c4078469101a) (w 0x76440886c9103a 0x12cc30949db9042 0x1b241da84831aba 0x203c4ed81970ef6)) (q (w 0x20740ec881108d2 0x203c27f85311042 0x2044364881d08d2 0x14a20cbc82103b2) (w 0x100c1fc8d5d0ad2 0x184e0ec88111042 0x13fc24185690a61 0x2c1c237880e960f))))))) (q (q (q (q (q (q (w 0x65c40686131016 0x2044364881d13b6 0x20440ce882103b2 0x13e4298419783b2) (w 0x28841ff85691aba 0x1b240ce86138396 0x206c41081d91022 0x5045e049db832e)) (q (w 0x10246ae88670f02 0x19b40ce819b1496 0x2034234880f09fe 0x2044364881d13b6) (w 0x65c40d882103b2 0x203c234880c8f03 0x6740cd861313b7 0x103c41086c9103a))) (q (q (w 0x20440cb881b0f02 0x28ec57a419783b2 0x203c2348a5f101a 0x207440286d1032e) (w 0x77426c8bf283b3 0x1e7c16e85350a6e 0x764368840f19e6 0x7760ce8805032e)) (q (w 0x7640ee819d1495 0x93440841d98da2 0x2f8a0eec81d03b2 0xd3c640845b174e) (w 0x7762bc83fb03ba 0x1e947008c870909 0x2e9c1c080730e82 0xfec40e81d91022)))) (q (q (q (w 0x9340ee83e10af2 0x77640e81d91022 0x764309c4731021 0x352c01d4781903a) (w 0x203c402869f1672 0x297c3388dd70cce 0x186c48a86af103e 0x28864068197103a)) (q (w 0x288457ac2dd1009 0x20442738495160f 0xc52587c19703b2 0x15242a380290746) (w 0x8b40b885c10a4a 0x375c26686670ef6 0x288440f86710c7a 0x201c48a86af157a))) (q (q (w 0x186c1b487c3102e 0x139c40683fb0792 0x65c0ec881103ba 0x321c4098b0f15ea) (w 0x764408846d101e 0x1e044068197103a 0x7761a78a1e8053 0xa418ac79f049a)) (q (w 0xa640e81d91022 0x2d443d2810d0e81 0x20442738b068747 0x20122a3c19703b2) (w 0x387440f85499242 0x76440880290a8e 0x2044239880d032e 0x1d022a3c81d03b2))))) (q (q (q (q (w 0x1944039812f01aa 0x39e40918d5d0c9e 0x17fc0768bd50656 0x352510c7c319b2) (w 0xb1c0474b078ca2 0xe440bf86970236 0x142c57f80c8811f 0x325c59c8d5d0cfe)) (q (w 0x3874333880f0842 0x20343e1881f14be 0x288465e877a8237 0x46c01d8185032e) (w 0x207401485470f3e 0x1e0440681d91022 0xec65e8196961f 0xa42a3879f0236))) (q (q (w 0x1e040ec8811103a 0x249c25c8d5c8a8f 0x203458785470ef6 0x76440880290f02) (w 0x24843cf4029903a 0x12e45108547900a 0x26c40c781971aba 0x15240cb492781da)) (q (w 0xc5640e8927062a 0xec5a8833d1029 0xa440d88070216 0x129c40e824d103a) (w 0x151c40283150ef6 0x1bcc40a424d832e 0x2db218ac81b032e 0x2d446598d5d00a2)))) (q (q (q (w 0xb7418a8af30392 0x65c15183570f3e 0x201412688110052 0x4cc6ae45478842) (w 0x336462081510e82 0x1b8424a82ad0ef6 0x204c2e189cf1a46 0x2a7c1b68ccb0076)) (q (w 0x206c0cb8547033a 0x4ce12688110052 0x1e7c37087c70ef5 0x110c51d85c30c96) (w 0x3054211803b1026 0x206c0cb85691aba 0x4cc40788050052 0x9344088a9f06da))) (q (q (w 0xae441a879e8a8f 0x65c339803b1476 0x203c402824d1022 0x130465345498266) (w 0x152451d877b0f3e 0x203c40281970a8e 0x934408819d0266 0x28ec653879e8a8f)) (q (w 0xcc44098523092a 0x2ab41bd85790642 0xe341cb83f906a6 0x20140cb80291036) (w 0x20440ce8133101e 0x15262a38073049a 0x200c41ac0d71919 0x2884084877b0246)))))) (q (q (q (q (q (w 0x15242b48a3b0f3e 0x65c0ce854700e6 0x203c402824d1022 0x162c6ae41338266) (w 0x325c25f86cf16ee 0x10b440e8a5f101e 0x2ce2126c133103e 0x207c52f880f153e)) (q (w 0x151e40e8133085a 0x2fc42fc81bd1005 0xb7456c89e9053a 0x23d42a38043100a) (w 0x201c08d879f09ce 0x204c1268811102e 0x4cc52f880f086e 0x65c014881b085a))) (q (q (w 0x169c5d2411b903a 0xd3c1d180731902 0x4cc52f880f0052 0x2a7c0dec42d103a) (w 0x10dc60e8b390236 0x203c210881f0cce 0x10b440e813314be 0x151e087845a8237)) (q (w 0xb741d18bf11029 0x11143cf833309ce 0x206c54f81dd100a 0x108433381970052) (w 0x10b440e8a5f101e 0x46c70e824d1022 0x328a126c133103e 0x6f419883a3869e)))) (q (q (q (w 0x46c70e824d0016 0x4cc52f880f103e 0x15b208dc42d103a 0x2d441aa866f0a7e) (w 0x46c2bc8be50d1a 0x10b40998a5f101e 0xa4a08dc029103a 0xf9c33783550af2)) (q (w 0x2f943468b3f0492 0x65c3538029103a 0x6f65798a2a8267 0x2042126c4731039) (w 0x10b4277824d0182 0xb442d7424d903e 0xa4e0b485f10aca 0x1ff22a4c469101d))) (q (q (w 0x31445f945658662 0x222422e8a9f09b2 0xec137828d01ea 0x19bc4b0879f05ba) (w 0x1b44525456d8842 0x65c0ce82dd062a 0xbec5ed4315903e 0x1e7c0c382090092)) (q (w 0x108462884fd062a 0x13fc48b88208093 0x110c3cf860509b2 0x1241b285690412) (w 0x108454f8c51103e 0x19245658276862b 0x15a4410844305ba 0x108418a8049010e))))) (q (q (q (q (w 0x326c3bd40498f3e 0x35c40180ed04de 0x90435a40498092 0x142431842418c16) (w 0x192c54d4277872e 0x15a63348730862b 0x188a2d7c0ef0e35 0x22aa318c5f9162e)) (q (w 0xb22398c8fb0056 0x334c55042c98d9a 0x1b3422589430d7e 0x199443a47fd9aea) (w 0x223433b8941093e 0x1a1c2ce873b0b26 0x20343ed844b0c36 0x11b43fe48039aea))) (q (q (w 0x1eac1c988a88ffb 0x27c33b87fd0c76 0x250c35f8e2f07fe 0xec137880308da) (w 0x20343ed88ab0896 0x250c4ca89751aea 0xe4e3668d750896 0xea31dc7fb19a9)) (q (w 0x1b2424147fb8572 0x4345a847fd8336 0x249e1378a089007 0x1f7c14f87d50ced) (w 0x7664248cd503b2 0x212214fc4ed1175 0x2506451803b07a2 0x37c4a081d91189)))) (q (q (q (w 0x1eb20ecc8a30076 0x2f344a0c67313a6 0x1c9c3068b6b106e 0x76441c8c5f098a) (w 0x1b444ba889909b2 0x21240ce8cd50b1a 0x140c48b883683b3 0x2f3429a87ad09b2)) (q (w 0x1341a6489987f2 0x17c40ea8a37051e 0x1cac20d86470342 0xac4383870312fe) (w 0x173450185c90d22 0x1b2441b879b0ce6 0x12544c383c91132 0x335423a8865117a))) (q (q (w 0x16643938aab033a 0x212413781d91182 0x106e451803b101e 0xfe43d688290a5d) (w 0x68c150479b994e 0x126c5b58a030742 0x1c243d685f709f6 0x267447c8917148a)) (q (w 0x19cc43288bd09b2 0x1dc42178a8e8347 0x17c42e185c91396 0x97431186250bee) (w 0x19041f6876908f2 0x68c625852f018a 0x219433985cd0f36 0x9bc46085991556)))))))) (q (q (q (q (q (q (q (w 0x14a42018b6a8347 0x20dc364891b154e 0x3354393841b0346 0x2124407803b033a) (w 0x1d7a0d1c1d91146 0x14dc2e0876907da 0x1b3c2638d4f0c76 0x23042cc819d0346)) (q (w 0x1a7a0d1c80f03b2 0x24ba0ecc9991086 0x1eb416e828b141a 0x20dc0ec85ed179a) (w 0x1b3c52086650576 0xab415781b71766 0x249c1418ccf118a 0x68c41c80df195e))) (q (q (w 0xec407884904de 0x219445e8cd5033a 0x95c03341a39146 0x1b8c6c2883e80cf) (w 0x76633985c3198e 0x95e27884eb11f9 0x40c16982d90e0d 0x2600486dd0dda)) (q (w 0x40e24d82d71299 0x1902150c1b3050d 0x351220dc4b90996 0x188469f8297162e) (w 0x291454a8d23198e 0xdf2217c673074a 0x13c44a682d705be 0x343422142d789d6)))) (q (q (q (w 0x26621bec4230076 0x11e629089970606 0xb340e081d300cd 0x304c397838b0dee) (w 0x1a4c06c86750b92 0x19e3c48cc10d22 0x125425f84c1118a 0x31e432083c908f2)) (q (w 0x68c43288bd0a86 0x9fc01280d70c36 0x7064248a9d04de 0xeac46286cf1425) (w 0x186c0d189971172 0x14844248a9d01ae 0xeae3678714859b 0x22f424a84c100cd))) (q (q (w 0x19e012826f10ca 0x16ac13a85611ac9 0x1ccc2ab85cd017e 0x1a442e085c9101e) (w 0x19cc10f8d230c8e 0x1b243c188c70086 0x266420c865f084a 0x217c19d80670886)) (q (w 0x19041e483ab118a 0x150c3348c790382 0x9fc0d88025059a 0x22f41378a9d01ae) (w 0x148442481a3132e 0x19e01d83690c36 0xec1be86690599 0x21240d180670962))))) (q (q (q (q (w 0x2664320406786d2 0x29f205fc6cf1486 0x2bcc56641c187f2 0x13fc29a8c110382) (w 0x293c6ca8536859b 0x2be21becbf91af2 0xbca23cc4210cd2 0x311441642f389c2)) (q (w 0xedc35044fb86aa 0x2f9c3504529876a 0x1a9c3fc890912b2 0x17de2898d1a8bdb) (w 0x183c62982470d79 0x19bc22c865d08b6 0x37042ae424786aa 0x10fc220865f01de))) (q (q (w 0x188607789fe8c1f 0x191231dc6d1188d 0x1b44614464589fe 0x337451681c08ceb) (w 0xe7c30d86408d27 0x19d627b8674873f 0xb7457d877d0f65 0x2b32350c3690dc2)) (q (w 0x24bc35088f10d92 0x23bc33a88eb0b86 0x2bc01d80cb01ea 0x236421084ad145a) (w 0x213c27b87eb086e 0xd5c63f467595e6 0x192432984430192 0x2bcc27b87eb0cea)))) (q (q (q (w 0x45422140c98842 0x24ec6208b4f0c92 0x62c50a41158842 0x19d649782dd0f66) (w 0x136428089170f65 0x213c33a80f5141e 0xec64b88ef0806 0x19d621089630c92)) (q (w 0x23c432286c91615 0x10844b186490cea 0x454064839e8c8b 0x9f208ac6450193) (w 0x1a4c063837b00a2 0x45440c8b5106aa 0xcac1b689630c92 0x14621080c90806))) (q (q (w 0x31e1ab8bad17fd 0x336407380a50635 0x39c052838e8193 0x258c32480c719b2) (w 0x1084201832b06da 0x29bc00b40c780a2 0x289a08ac3571276 0x32418c8bff022e)) (q (w 0x158421b8421095a 0x2940738cd9018e 0x43408a40c980a2 0x324324843f0632) (w 0x108466c80e7014a 0xc62064c0c700a2 0x11041998051014a 0x3242218649095a)))))) (q (q (q (q (q (w 0x124a028c0c70842 0x6c27b80af019a 0x19243258b4f00a2 0x108406380c90886) (w 0x6c083893a80a3 0x2be02884bd0962 0x10f41bd8ac1005d 0x111419989e4805f)) (q (w 0x24ec27e8605005e 0xfdc32081c116ca 0x14425e84b10842 0x4343e940c7815e) (w 0x1fac01784450666 0x31c20780af00a2 0x13f430281c91276 0xe52064c421069e))) (q (q (w 0x1814210802f127a 0x32464080a5069e 0x103c057805109fa 0x1fec348402f818e) (w 0xc6c17f8aeb0ce6 0x1f840088d531ad6 0x1304057802f002e 0x125425f84b1097a)) (q (w 0x2d92017c42100a2 0x33ca028c4b30986 0x2b52052c40f0da2 0xe4a057c28b0c86) (w 0x1902063c8b10a42 0x2a243d58b2919a6 0x290415d88b50076 0x11bc44680c7132a)))) (q (q (q (w 0x1b3c45885211146 0x32615c8d60818f 0xc9c45387e90075 0x15c4454873b03aa) (w 0x309436387db121e 0x13fc284850f114a 0x22d445787db0f8a 0x1a0c28486b2819b)) (q (w 0x7545b141178cda 0xbfe0158b268577 0x57453443938896 0x2a34367858b1332) (w 0xbc25f8ceb0316 0x21243d187cb193a 0xe7e42c884b108e 0xe4e1cf839310b1))) (q (q (w 0x68a1cfcd751659 0xe7c425842d0182 0xb7c16d839310b2 0x47422d42338466) (w 0xb7e1fc8aa4823b 0x55a057c1d5015d 0xb1e10282c706ba 0xd760e980fd051d)) (q (w 0xe341cb84d71331 0x66c1da89508727 0x16942aa443789fe 0x48a21ec32d0bb6) (w 0xe0a256c073021a 0x230226bc5a50132 0x16642c485df053e 0x32343c4429f901e))))) (q (q (q (q (w 0x21222aac0d701da 0x2ecc674458b84de 0x7345ee8cf715de 0x1f7c67e828b1176) (w 0x395c45c45db901e 0x2dac1568a230b3e 0x2f74301850d15de 0xbb436387df041e)) (q (w 0xc9c3ae45df8d52 0x141c28688b716d6 0x6cc004804d1a1e 0x2a7413f88ad017a) (w 0x1b1c43288bd055a 0x27b42c585db0d52 0x16243f488b903aa 0x230c01d85df1176))) (q (q (w 0x1e22322c185101e 0x2f45b58c8d1326 0x6c444780091b16 0x2aac035806900ca) (w 0x94c4628a8103e6 0x14f45778d430ed2 0x1fa407a88b90c8a 0x7542c485db13da)) (q (w 0x219445e85df1176 0xbb440788c30d52 0x21240c2803b0b16 0x22b40d98008817b) (w 0x14f61378a9d04fe 0x1da455580690011 0x94c13588c51502 0x14f4156830d1a86)))) (q (q (q (w 0xd743f480f71172 0x7542c48cfd13da 0x9bc3638865117a 0x2ecc2e0887480d3) (w 0x19c4156827f0d1e 0x341418688c50c96 0x22ec5ee8603050a 0x9bc36387df00d2)) (q (w 0xdac4474069901e 0x14e42d183ed0aee 0x17042a586330c6e 0x9e010870b004e) (w 0x10b416481a30ae9 0x22f450c86d3118a 0x9a1b5c6c70fbe 0x1fdc5ac836b0cd6))) (q (q (w 0x13b445c8bb31cae 0x3dc0e681cf0c06 0xd74146828b1176 0xbdc175829f19fa) (w 0x203c03482d1035a 0x219445e803b04de 0x212405e87ad0d8e 0x2ecc5ac40279186)) (q (w 0xbac14584ed039e 0x203c43288bd05a2 0x26ba034c84904de 0xa1468288c50ce2) (w 0x1b1c137835d00d2 0xec3018849101e 0x1e244cb80bd0f5a 0x22034c027031e))))))) (q (q (q (q (q (q (w 0x3dc5ac81b3036e 0x33f44f6835d05b2 0x22ec0ea803b04de 0x1eb443288bd00d2) (w 0x9c0c78789017a 0x9e4608849101e 0x28e2034c0ed182d 0x1cac1e488bb069a)) (q (w 0x6c47198a4d1c56 0xa0c54e88c50086 0x1e2406b85550f06 0x1a460b86eb1402) (w 0x19a41b4826f117a 0x34ca05ec61b1082 0xd341bd872907da 0x27b42728345009a))) (q (q (w 0x7544ce8b5d0ad6 0x2daa142c3690be2 0xdfc1c183b5135a 0xa1445d85a10aca) (w 0x173405e842317da 0xda440787df117a 0x44a05ec8410662 0x102142c30b05da)) (q (w 0x70e0e1855d0462 0x35a4118c2850d79 0x24ac5518848850b 0x1384228428b8056) (w 0xeac14588c311a6 0x215a145c4210832 0x1e3a14fc8ed146a 0x1dc0e981d516b2)))) (q (q (q (w 0x21621a6c26f13da 0x23a41a6877f0192 0x1040d8803f0516 0x2ef4109812d0122) (w 0x59c184830304a2 0x44c4a2811b030a 0x284216830b01ea 0xdec1a283830af2)) (q (w 0x32fc4fe40418842 0x11442f8867316ce 0x246424884f10b2 0x14cc45d846d1195) (w 0x27b41a681d5031e 0x106405088e90122 0x6744da40918842 0xa7c04880f50246))) (q (q (w 0x17ac2ae81b1007e 0x70c24a8423085a 0x231a048c6690cbe 0xac4a18849017a) (w 0x234c0ea82f2817b 0x230c47688571216 0x7bc048886f017a 0xd142bc83690236)) (q (w 0x108414281e70082 0x197c0e186570cba 0xc6c60a84950cd2 0xf841f283530aa2) (w 0x16841c6837b07c6 0x21045f683830b4a 0x10601d84f50662 0x51c51b8a7b1095))))) (q (q (q (q (w 0x1bd435c803f0be2 0xc2c08d818505f2 0x10e40918421085a 0x1e3c06488ee8123) (w 0x12541b481ef0122 0x71410086150362 0x132425e83c10aba 0xd142d285790996)) (q (w 0x10841b3805d0a2e 0xcc41bd83830b42 0x19a401d84f517da 0x2104211804106b2) (w 0x354442c405d8cbe 0x2162048ca9d0502 0x38fa05ec77f0572 0xabc0a3ca6b047e))) (q (q (w 0x23bc3cb81d5015e 0x2ba0b3c1b7118a 0xae43c781d5028e 0x16dc0b385550562) (w 0x46c1378977036e 0x108406b8419017a 0x17042f280d70122 0x17460a83c70bfe)) (q (w 0xd1402083590076 0xe0c1bd85790b42 0x108c32f83310cd2 0x10642084f517da) (w 0x129c02ec2b913f5 0x242446987950123 0x185c0b3c0d7028f 0x210421184f50082)))) (q (q (q (w 0x9461da84d4847f 0x3052142c4e30a49 0x10430b8251047e 0x8fe27a88410846) (w 0x20bc07a87f310ad 0xb1a145c81d031e 0xa2c476429f85fa 0xd645c183d90456)) (q (w 0x10411f80ed1362 0x4211fc8410846 0x1af4463428b87b2 0x11fc4a284db09ba) (w 0x2a2c34487710226 0x5340f98625024a 0x46c0c7825d105e 0x35840f782ad0142))) (q (q (w 0x1fcc3b1411386d2 0x44c417876f01ea 0x15e45b3811b031e 0x191a089caf10362) (w 0x188c68885630d12 0x35840f982b70c4a 0x2344466876b04ba 0x28408988111196)) (q (w 0x44e0d8801f0af2 0x536462846d11a9 0x70c2f5855d0226 0x2fb420c865d0cae) (w 0x94421c849507da 0xf741e484f50c2e 0x197c4e183db07fa 0xf6411586690662)))))) (q (q (q (q (q (w 0x108c1da835907f6 0x8fc21080411082 0x25fc0d88b668227 0x17242fa84df0aba) (w 0x188c29285c10b96 0x1eb412e81730c4a 0x284236880f1176 0x1da20e1c1ef1612)) (q (w 0x1af20e1c1c308da 0x2bc40e286b3053e 0x17042f8855d007e 0x1dac12e86250c46) (w 0x70c40888cb11a2 0x44c18e8cb9029a 0xf6c4e1822b0af2 0xfec1ee83fd07b2))) (q (q (w 0xed412883590792 0x10b41b484950872 0x197432b83310cd2 0xfb45f684210cbe) (w 0x108c27a80410c2e 0x6d2089c23f1082 0x333c140887b0c86 0x23443c588cd0572)) (q (w 0x21e20e1c8111196 0x6cc0db8643036a 0x1e220dac2870502 0x7ce0da82b908da) (w 0x1e4a115c4a713f5 0x2443c7877b03e6 0x5341f681c30b76 0x15e42d285a10086)))) (q (q (q (w 0x15942ff831d01ae 0xcc40898cd9182a 0x10430b84210142 0x8fc420842309ea) (w 0xe243eb828a8227 0x12620a6c65f06fe 0xd6452683b70c1e 0x7ce211865d0cd2)) (q (w 0x8fe334860f0d45 0x188c36185f1007d 0x203c460876904ba 0xa2e216802b1256) (w 0x1eec14fcc6310ad 0xc2c4ac8d7705e7 0x8c448542f98d0e 0x1dcc12e82f914f2))) (q (q (w 0xa2c40e890311da 0x19a42ae84210cae 0x197411f84390cbe 0x1dcc12e8a788463) (w 0x8fe40e890311da 0x203c4608c930ed1 0xfc11f802b1256 0x10b42ae8231137a)) (q (w 0x108432f86570cd2 0x23043af8768807f 0x1dca118c02b101e 0x8c440e89030ebe) (w 0xff41ed803f0b82 0x16942d081f307ba 0xcc4089814d0af2 0x1041f68bed0842))))) (q (q (q (q (w 0xec420842309ea 0x2c642f888c6807f 0x6d412e82ad0c46 0x203c46087690b82) (w 0x3214015892b0462 0xfb41da85bb082e 0x1e2404888c48083 0x70c46a4113916e)) (q (w 0x536526811308da 0x10c020837b06a6 0x32cc56d86408083 0x1bac1988b23097a) (w 0x2804420827d00e6 0x2b6a0dac669007e 0x284020814d07fa 0x106039804301ae))) (q (q (w 0x9420a6c5a1193d 0x116c1bd8a4d0902 0x1cc08683570746 0x70c34680408387) (w 0x1cc0a68c170076 0x2804420827d036a 0xfc03486eb0cd2 0x29340b340418662)) (q (w 0x6d460b803b07b2 0xfc375804100d2 0x51e526814682cf 0x7ce0f2820b05e1) (w 0x1820bac1750509 0x5d43dd8d7703e6 0xf7c3b9823f1216 0x51c1cb83fd07b6)))) (q (q (q (w 0xdfc2bc88d30f2a 0x35c01d83ed02ce 0x1cc0a68495182e 0x6d40e180411186) (w 0x19a4500884104fa 0xcc401f80690dd6 0xdec1a9814680c3 0x1cc0da804100c2)) (q (w 0xcc401d884104fa 0x35c3348a0100d2 0x10601f86eb182e 0xe0c1bc80730635) (w 0x2804420888280c3 0x37620a3c669007e 0x242415c816781ae 0x5c25b879502eb))) (q (q (w 0x305c034803b028e 0x1841fd86eb076a 0x19a401f8a010b4a 0x10427a83311082) (w 0x44e2368112828f 0x44c43f805d0f15 0x5c1bf84b706ae 0x10b41b4854300e6)) (q (w 0x125460b80d700d2 0xfec20786eb076a 0x19a450085a500c2 0x51c02084f51082) (w 0x176198803f0076 0xe6c18f8d0b09a9 0x1841da840f00ba 0x1bac50080410b4a))))))))) (q (q (q (q (q (q (q (q (w 0x13d4420803f00d2 0xd6201fc3310cd2 0x2eda020c4250846 0xd1451a405d8d8e) (w 0x1a66c6898280c3 0x19bc02a89df17b5 0x2584280810b0412 0x44e210802f030e)) (q (w 0x1240a3c0c1103d 0x65a024c113005e 0x12640280490ada 0x203c08d846f1015) (w 0x139c47a40498092 0x70e0c785d48227 0x202a0f9c3211439 0x12440884770236))) (q (q (w 0x351c1264049903a 0x2ad208dc049101a 0x311c2988a4b0812 0x206c4ed86d1033a) (w 0x46e40e80490236 0x8c640e80490909 0x46e0cb811b1022 0x202a0a3c673028d)) (q (w 0x124406823f88ea 0x25ca142c81d049b 0x9241f58b9f03c2 0x13bc3378b3f06aa) (w 0x20343c085a10a7e 0x7860cb86a70092 0x65c59f85ef1489 0x20744ed81e1103e)))) (q (q (q (w 0x15145cf41e18092 0x14fc57984af0382 0xa2e1aa866f0b42 0xbc63378013173d) (w 0x2640188299082d 0x2e9c1bf861d07ba 0x392c2a24299866a 0xbc414c874100a6)) (q (w 0x2cfc33785a10a7e 0xa12145c28b06aa 0x46e08d881503c2 0x19bc26c842708b1) (w 0x8fc08d828b06aa 0x786024880d103a 0x12440684751039 0xa2e5ae8804847f))) (q (q (w 0x17c43188a8b04d9 0xbc616d88048533 0x35744c4810b17a1 0x1e7c15181811896) (w 0x136406283c909e2 0x31611f880b0236 0x3144a68bf50205 0x17c421786f30b96)) (q (w 0x20443bd80291036 0x1284254847b0956 0x112c08d8807102e 0x124406823f1016) (w 0x31633981e1102a 0x42c19e8a650ef5 0xb8450a81c10076 0x186c26c88071b7e))))) (q (q (q (q (w 0x205c37f871705a2 0xe2a081c79f1022 0x2e2c08184eb09e2 0xa5c17887070e12) (w 0x205c2f883a50de6 0x19cc3488221100e 0xa440d4103939e 0x46c0628103052f)) (q (w 0x78440a823f1016 0x2c5c11a826c818b 0xe1c23984f28207 0x8d637f85d70e7a) (w 0x2044151cdbf1429 0x187c12f83ed07ea 0x1bfc11a870d137e 0x20342f8879f0516))) (q (q (w 0x8d640b844b0092 0xf3430f828b0bad 0x8d62f88235070a 0x11cc40882a30f3d) (w 0x86c4aa825f87da 0x86e024880d0be2 0x203410d825f0c3d 0x1ab210dc5f10092)) (q (w 0x1d24239847d0466 0x40c1e689bf074e 0x17c410d82350532 0x40e024880d100e) (w 0xa5a10dc6cb1851 0x205408d85430206 0x31411f880b03c2 0x51c57a86ac8207)))) (q (q (q (w 0x204410d881b0be2 0x31440f810309ce 0x78440a811b09b2 0x202c099823f1016) (w 0x15240cb881d047e 0x31640e8049101a 0x12440683cb0ef5 0x46e060880e8207)) (q (w 0x12e4e6804b125d 0x12440684691039 0x131425a8d5c8267 0x51e1188811018a) (w 0x41c3a083351889 0x35740f0c3f91276 0x1f0c26184b300a2 0x8c4408899b018a))) (q (q (w 0x1461428133101e 0x1460288103103d 0x12d40a38b6503c1 0x203c4cd8051098a) (w 0xa1411888110266 0xa5a028c7c3018a 0x1e41bd83210a46 0x2a5c08385790e82)) (q (w 0xfe449d84fd1902 0x12d440f8d5d16ca 0x1f0c24a84c7098a 0x31602888130092) (w 0x2b0c081c0391a61 0x7865798a26828f 0x144409857b032d 0x206c0a381e1068a)))))) (q (q (q (q (q (w 0x2bcc2978815081e 0x1e40458d5d09ee 0x14408581070e82 0x2fec0c880c51882) (w 0xd142bd82968117 0x51e40a80511026 0x207c5f887911035 0x136440282dd122a)) (q (w 0x51c104845b0f3e 0x1e9453f88151042 0x6440458a930e82 0x1b3c40f408b818a) (w 0xe84014881b03b2 0x45401d88210af2 0x4340398969173a 0x2b0c045800b06ae))) (q (q (w 0x201c40b8191018a 0x1444098049101a 0x2074024880d0c26 0x14613786788053) (w 0xa640e80290499 0x207202cc22100b1 0xa6024802913b6 0xf2c40f81330235)) (q (w 0x12440680290ef6 0x2074024880d0c26 0x10b46ba81a28053 0x113c58286408093) (w 0x290425f803f15a6 0x230a045c6cf033a 0x31c024cd750092 0xa2045c08b018b)))) (q (q (q (w 0x199c063411b99fa 0x22e06080490116 0x4ce06a82c3027d 0x335209fc6cf1655) (w 0x51e09f808b0182 0x4fc0a380c10a99 0x51e227854c827f 0x3120cbc4f7110d)) (q (w 0x76657480c58182 0x199c34f867f017d 0x764063819d0d9e 0x4fc06080490d7e) (w 0x31440738096817f 0x24c320804104c6 0x14dc3108725082a 0xb2c54680c51426))) (q (q (w 0x12435f80bf0586 0x7641fb80c1033a 0x12604586cf027e 0x215a045c5e50c81) (w 0x6642dc40938092 0x4344b3889c812f 0xe5c1c88414817f 0x31e4f78690818b)) (q (w 0x1e5a09fc12b1589 0x21220ecc91f0c32 0x22d20f0c84708d2 0x22cc42387ab122e) (w 0x8c624a8c0a8437 0x2122119c5950165 0x8fe45b82358092 0xd7468785150f59))))) (q (q (q (q (w 0x228c29e804d149a 0x75467e828f01b2 0x21241378a9d124e 0x186c3618865117a) (w 0x1e2415680270b32 0x1f7c5f3892b0596 0x35c60a875c809b 0xab454e8848849b)) (q (w 0x1704126876484bf 0x97c06f88a31266 0xb2c5f38789009a 0x8d445b86c30fbe) (w 0x93601f875c809b 0x1eb212fc235116e 0x1dc5ac8aaf06ba 0x97c2f48bb3044a))) (q (q (w 0x1e243618865117a 0x9bc58c83c11802 0x13433389491092 0x244c01385990c36) (w 0x60c713404d846a 0x97e04c837a844b 0x19b43e285e70311 0x98e1a183a28313)) (q (w 0xa161de83b706f5 0x1dd43bf89170f31 0x2a1c51e88a68517 0x20f413e42978ece) (w 0x43444142998be6 0x171c13142a3820e 0x33141bd4263860a 0x1af2161c4550b8e)))) (q (q (q (w 0x11a43a842e1978a 0x1e2c0b7876a85e3 0x22420b7c75b0f5e 0xf7c05442f9807e) (w 0x80413387590176 0xf4a0ccc0750332 0x2aa434d4267898a 0x31e0638a9c85fb)) (q (w 0xcc6426803f1089 0xcf64258e571191 0x2352116c6cd0459 0x38c4499434d991a) (w 0x143c3618c4d0e0a 0x12dc00b43539066 0x1e9414c43598992 0xb7446b42998896))) (q (q (w 0x288c6264367929e 0xaf21b5c19f0b3e 0x6b42f18637076a 0x1b9c5c4864b1a0a) (w 0x229462684210e3a 0x234c1b4847508ae 0x1f8c5ee811706d6 0x15da1b5c6030d8e)) (q (w 0xbac32d846319ca 0xd6c1078cff016a 0x1b1c33586030a1e 0x15c41b58890870b) (w 0x1b1c08b8385189a 0xea1b5c7e30c06 0xbb43d782d11262 0xe16425836b116e))))))) (q (q (q (q (q (q (w 0x288c5998cb11899 0x1ad434187e317ba 0x1b1c301866b070a 0xe142d18e4e870b) (w 0xdae469836b116e 0x17bc4258a370051 0x1f8c54686071196 0x2a343038e03068a)) (q (w 0x257444843858fc6 0x16042cb8dcf1196 0x262c626438791a2 0x197c2448bed1866) (w 0x31321c4c5a30fc6 0x2d921d3c5110a16 0xd5c2108c970196 0x38b4571869e8197))) (q (q (w 0xf361ea85b28757 0x2e21e9c5c915f9 0x33ac4484025804a 0x31ec22c8abf0196) (w 0x19f456f40b98842 0xbfe17f884887ab 0xf7e284850f0c81 0x27e218ac3150d45)) (q (w 0x168c66843e1899a 0x5e415687b687cb 0x170407a89c508be 0x35540ea8d1f13da) (w 0x1f3c23a8ddd07ca 0x2b743c1831f04fa 0xe6c1ca831d0636 0xa43a181b9071e)))) (q (q (q (w 0xfae137872087cb 0x1d4433387cf088a 0x1d0c18c831d07ca 0x220c01d83e58052) (w 0x256a211c27d0d9a 0x20f4538442f8cca 0x10e6225831904fa 0x269c6e68627079d)) (q (w 0x6743378a730ade 0xc7c13e8a710da2 0xf3e18c81ab169a 0xf3c227c59f14e1) (w 0x9f21e7c31904fa 0xd0419f84bd0c76 0xd0621c83cf1c6a 0x28ec290894f0279))) (q (q (w 0x1d541d983bb0f9e 0xd043c1832b03fe 0x200209ec33704fa 0xeec1d9813d05de) (w 0x30ec538413d8632 0x6ac18f8d130c4e 0x4f4207833f0632 0x103c19f844f04fa)) (q (w 0x7fe09e831904fa 0xeee18c844f04f9 0x14d44d3851d0fc1 0xeec538819d0a6e) (w 0x9f436883190356 0x27c01d41ab83fe 0xa444185930f9e 0x1d0c19f89e3003a))))) (q (q (q (q (w 0x1e0c39f827d0356 0x1fe209ec13d0682 0x1e0c09e875108d2 0x1d1209ec3190682) (w 0x20f444181ab88ee 0x202418c827d14e2 0x11b444141ff827a 0x4f60ff813d1012)) (q (w 0x2d143e78cf51439 0x1d0c01d81b91106 0xa4333813d0472 0x1f9a0ffc7550fb6) (w 0x9f45388883107a 0xf940ffc1ff073e 0x220c3aa827d0d9a 0x6c44bb42398076))) (q (q (w 0x35c11c85d90aba 0xac3c187cf143a 0xc7c13e803b1106 0x8e63aa8667027a) (w 0x1d5421781ff0845 0x377413e831f027a 0x7fc1ca838f0736 0xd0623a87508633)) (q (w 0xe6c44383190472 0x7fe0ff8395071e 0x70211cc39f0e61 0x9e409a41c1881e) (w 0x9e627f860c826b 0xe9a088c5110221 0x6a424f43198a02 0xd2608383488353)))) (q (q (q (w 0x1d82038c17d00e1 0x3c40ef417d8cda 0x77e1c6856881e3 0x9da1cdc66b1461) (w 0x1fc44e342778cda 0x64e2068192874f 0x172123c50f048d 0x199431f405d85d6)) (q (w 0xeee33e8c0885d7 0x135a1e7c3f7142d 0x16c43a343e5866a 0x6660058198881b) (w 0x6220a5c69d0295 0x16840fd41899232 0x1be0c6806e83f7 0x295a211c17f0f41))) (q (q (w 0x199c17e44398cce 0x26050800885fb 0x2ca228c77903fd 0xb0c28c44558d16) (w 0x9e45b187568587 0xc6c22f8abf01ea 0xe3e225838f063a 0x2d8c48b80f51951)) (q (w 0x11ec336875688f7 0x202410487a7071e 0xe5418d81ff08ee 0x75444185a50e8a) (w 0xa42cf87d30f9e 0x2514211438f84fa 0x220c3348340872b 0xc7c09e838f0622)))))) (q (q (q (q (q (w 0xe3e3358bc28683 0x4f454884771011 0x7fc11982b9003a 0x113c18844238052) (w 0x108c3a186690682 0x1e0c18f813d04fa 0x30cc0858b868683 0x2c745a0895f0cde)) (q (w 0x1fa406b87d30882 0xfc01787430fee 0x4f413e83410e8a 0x9bc2108029063e) (w 0x1d121a0c7830f9e 0x164c2ce8743007e 0x6ae01f81aa8847 0xa0466781b71a71))) (q (q (w 0x111415c80d7050e 0x6ac4048a91003a 0x29c43e9831d068e 0x19a43a283110b3e) (w 0x9f439f830f007e 0x108c0ff831f027a 0x2ca0d5c3410052 0x6ac3a180290846)) (q (w 0x4f4548801d0572 0x9140f1401d83fe 0x7423688088357 0x1f9a00ec03b0682) (w 0x4f413e8a711032 0x7417887830ea2 0x114427f8756827b 0x1d5c15d87d283ff)))) (q (q (q (w 0x116c336866f01ea 0x8243d381ff157e 0x1e0c09e831b0f9e 0x2209ec01d05e2) (w 0x11cc4044045808a 0xa400e8751027a 0x85c733401d9106 0x337a09ec1f903ea)) (q (w 0x85e61b86030cb6 0xe343fc8b551139 0x13f40cb4245872e 0x228c28087aa832f) (w 0xde01b81c484fb 0x227a143c4c11259 0xbc651d82bb88de 0xcfc32385430341))) (q (q (w 0x1c0c1df80390832 0xab415881570baa 0xac1788844861f 0x11a423787a9111a) (w 0xc6e015888c85e3 0x7c15887230df5 0x12c07b83cf16e6 0x87c2fc892f139a)) (q (w 0x245c54a84d909e2 0x19cc44b885d0c36 0xb74379889504de 0xc760e689cc843f) (w 0x223c422821f113d 0x24bc4f98916843f 0xc7e42588d505ba 0xf3c5b9801f1431))))) (q (q (q (q (w 0x12c26c84f101ee 0x9bc16e892f139a 0x22ac423821b0ce6 0xcfe30d86a71166) (w 0x2c409d820b0151 0x192c01c85d50926 0x11041818309018a 0x36242978c1d0fde)) (q (w 0x16bc32084b109ee 0x674210800d01de 0x93c02b856e8153 0x14dc1df8309016e) (w 0xddc220864d0b5a 0x12f46398c7900fa 0x41c07386410246 0x2a41e7801d09ee))) (q (q (w 0x1c7418f81c9033a 0x1a9c014833f0842 0x28423a84770c36 0x15e178821f0cde) (w 0xb5a054c5c308a9 0x19cc3798d47074a 0x22cc45588a914c6 0x214416b40b18c36)) (q (w 0x1bcc6a383a505ba 0x1e3a05bc6730be2 0x2dcc15682b9050e 0x12c48b80f709e2) (w 0x213c13782dd125e 0x2dc47388cb033a 0x28423a84770ce6 0x116a09dc4210b2e)))) (q (q (q (w 0x3d426c863d189e 0xb744978bf10d5a 0x23bc42c824f8be2 0x165c23b80b10276) (w 0x15c10f80a108ea 0x1304187405785e2 0x1e2413785551522 0x2fd403382b91092)) (q (w 0x19cc05b89971422 0x22f44628cd5116e 0x165c23a80a100ae 0x15e178821f08ee) (w 0x15c178875d047d 0x1e1423a87868163 0x4ee060884a816f 0x110c382805118dd))) (q (q (w 0x232c337871d0dce 0x199c210813b049e 0x11d42cb88a50182 0x2c402b80c11122) (w 0x110c073801c80a3 0x31bc09dca4d183a 0x19bc38e892f01ea 0x186c16e824f112a)) (q (w 0x211210fc4210cce 0x154c09d423f88ee 0x1f642c8871d0a7e 0x108411f821f0af2) (w 0x14423b890f0cce 0x14605880570c36 0x7202bc5990051 0x9241ee8545174e)))))))) (q (q (q (q (q (w 0x19bc59f85a10a7e 0xb7442540b186aa 0xd5422d84d90d5e 0x3d4153884a8277) (w 0x152c31e813a843f 0x13ec01483210372 0x87c22d830507b6 0x234405880571192)) (q (w 0xd5433781590d4e 0x164c014413b8f4a 0xfec10f83048493 0x19bc0ac86a70afa) (w 0x2ec2143c13b06aa 0xa1c528895f0712 0x19bc1aa87a50276 0x2684014413b8fc6))) (q (q (w 0x136409d88cb050f 0x46a153c84b05ba 0x4ec465811b85ba 0x12e421542d79096) (w 0xbc64db89bb1782 0x1f8c17889b71899 0xab40c7815085e3 0x23446e78da88613)) (q (w 0x41400e433f9192 0x2a446843418212 0x2a21a3c59306d6 0x1fa442543978b26) (w 0x232401483471196 0xbc44a188d5007e 0xbc601d80ed1362 0x10c410880590e05)))) (q (q (q (w 0x257446487f71cae 0x7540e782d31196 0x21a4147892f06ba 0x1f7202cc26f119a) (w 0xc342678243083e 0x73e16589eb1572 0xa2044c089058d 0xe1c42580f500b2)) (q (w 0xbc448988a50076 0x232c12e8a8080b3 0xa403187a50ed6 0x2344091882f1366) (w 0x42c02c87ae8423 0x244c425818f0422 0x3d44f6405985e2 0x212c0c782110487))) (q (q (w 0x244c01d8059039a 0x7142ae405985e2 0x169c0f2832d0402 0xb1e3fb88c88423) (w 0x212c13782110b42 0x117c32f864f0052 0x5c4c582850cda 0x434419845b0a1e)) (q (w 0x29a1c3c35700e6 0x157420381c50402 0xefe142832d06f6 0x1184425826f058e) (w 0x19b422f865f0c9e 0x20cc22d850f002e 0x434039895706ae 0x3ac01d83870052))))) (q (q (q (q (w 0x244c02c80d71ace 0x4c4388405985e2 0xe408e89248263 0x32041bd88091ace) (w 0xfec3588bed09a2 0x287c57080c30a1e 0x19b43f18c4d16ca 0x232c563884a823b)) (q (w 0x20cc1a2835501ea 0xd1455142c79782 0x15f412f896b1196 0x212c03c832f07ca) (w 0x101416380f514a2 0xc9c18b88c884bf 0x186c6ab81d50b12 0x212c1aa88cb068a))) (q (q (w 0x64e5f68192862f 0x255c0c9805d014d 0x2fb41bd832f003a 0x1ac422f845b02f2) (w 0x101412f83170bee 0x1f8c01482c7023a 0x16417889130cda 0x19b402e81e4814f)) (q (w 0x117c22d81790712 0xa412f866d0d62 0xd5c1aa81e680bb 0x182c588405d80ba) (w 0x32241aa81e90bba 0x109c5e085090d06 0x164053805d023a 0x16617889130cda)))) (q (q (q (w 0x1ae202ec36b04ed 0xa2053c61b1aae 0x161c05382d1015e 0x31d41a288cb1096) (w 0x224428786a50c12 0x29e45288b70842 0x22dc053805d1899 0xd1c0c787fe80bb)) (q (w 0xec64c88d50cda 0xe441c680f114a2 0x108463986691192 0x22dc02e802901da) (w 0xab40e1405d914a 0x19a42208321067e 0x3b42108c730996 0xd2c45b8c9911aa))) (q (w 0x29e4488475114a 0xd1407a8aa31095 0x9dc62686a518de 0x19b445284211196) (w 0x4764488597116e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,8449622212787215507604),(3,139104395829405),(4,2150148362716445149295238034014212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9798992004),(17,1207024627612819469),(18,3099219652964123844614),(19,140202094755926),(20,40),(21,139102516093015),(22,8117414157133615906949),(23,123709488275657),(26,544755279439118145865691381904),(27,11544076429),(29,52),(31,15369674953),(32,117112150016204),(34,2150148362716445149295238034038788),(35,15034024023),(36,16980385847),(37,34088551882759),(38,77078356016770753403199529),(39,67103094448298091678449812),(40,60452120723882431666888735),(41,74357498236005667703390343),(42,126457260597391),(43,8121098345),(44,9408848394419857989728),(46,5172611203737336814579436453806164),(47,1148550411634647175),(48,7342376160618397229097),(51,557137699674391536141433643068),(52,9408852901870930493560),(54,2292169798502987674237165998489604),(55,63776814436899185663033489),(56,7564070381167729320071),(59,3837170492802037260324),(63,1148540514956050552),(64,1085491219550281888),(66,626464157218677831915835392145),(67,1148541614467727495),(68,52291945368091361583186053),(69,9335133495515099644110),(70,4462640200925449885942090529144952),(71,66196547653035009932132484),(72,563003283292266516),(73,16980385912),(74,77681674985272013136994439),(75,936859235224002702),(76,1085487370991116421),(79,262474724126444744934194225181),(80,67),(82,1085491219684466847),(83,72543814241570657672306784),(84,64379912089461370216947753),(86,5841571674518847198156731424276488),(87,3837386676580274069545),(88,76775645023141755612635282),(89,64379912048927321551708201),(90,1153061708313116883),(91,954873082635296796),(92,5132058763326517072273310118314056),(94,1134992872098414645),(95,999917323836915784),(96,16980386007),(97,1148557009375387855),(98,1080984321119551632),(99,604179122219355581139994992693),(100,563000534513254429),(101,76472749413385053704609954),(102,4361243003350225510317978775117865),(104,1466523),(105,116010960257179),(109,2535563669436711720926666868187157),(112,1098998719897116820),(120,981901830580838533),(121,549710363109187388973622886534),(124,4361089485184458987609403947409449),(125,14647106643980540108804),(128,391843407506776071),(129,77681601364929454737096837),(136,118211392823431),(137,69825498406943),(138,8302003219252859027591),(139,1153061708313092311),(141,572013781216305183),(142,347126234108000940268746295906566436192297),(143,139654150996065),(147,1416251145350842234205020179713939033307627524),(148,36874525164759746403885085),(152,7748474770410060284051),(153,42041257451983505357324370221982711955),(154,139100771573907),(157,4685791280568314685722598807347231),(158,20771459326489643627523600256302448648),(159,7932901679850490855571),(160,1035942826683719814),(163,9335137992516650139768),(165,57127722438029772881797261),(166,8523427196882553733255),(170,67405731857672160349945996),(174,1153060606586691772),(176,7637807818416556556438),(179,81921669824565),(181,549711270910478344306795102350),(183,1008893188419747873),(186,1134989027767132189),(188,138003139313814),(190,9445881515601102069975),(196,77380661294733387281825954),(202,77380107905922524633079953),(203,1013432526134935672),(204,779209606685622405),(205,140202833797328),(207,1085494519158989007),(208,218259904036963),(209,1013427578130604118),(210,138554573168781),(211,623995532539951397781544075397),(212,1139543212245459132),(213,12819161222),(214,140200551743609),(215,1148541614467752086),(218,1080989819751538889),(221,968361891486400648),(222,70126220946838673094656133),(223,454892702778236933),(224,123709689569481),(226,11544076420),(227,9445881516150522241184),(228,1040455223410835663),(229,9445818456958840709280),(231,42540468506038256780481579652215971988),(235,1080933736537448515),(236,1135023664799686749),(237,959381633353982085),(238,118211393167519),(239,8892371100950639321293),(240,117661972242486),(241,11678310534),(243,15436406918),(245,9445746390018416697501),(247,16107044936),(248,2109620688057955812204622354128902),(249,1098996520873787461),(253,623995533130305763731834478725),(254,1153060607592603709),(255,68010305569533958764396599),(257,572025878663061551),(259,9408979023553701060770),(260,123709488152735),(262,1013431426489106552),(263,1148550411634589886),(264,40546322234122937482680104716283994244),(265,102266259734690),(267,5192928282312693449867490133131398),(269,9372081013109386100820),(270,1148557009375371469),(271,8264821458391043317791),(274,8191286718314182787217),(275,1108009218089869462),(277,4612122900580148682772),(278,626473226745224938659165888674),(279,8744747577974843482260),(280,995364245313331229),(281,64379912035401129506807849),(282,139103322161238),(284,68177841971287),(287,109959283744822),(288,633902378359595188228338614447),(289,83016819318822),(290,8191322756456446361672),(291,1148544913002586313),(292,8121032805),(293,999920074226901139),(294,1031441976707194977),(295,532352604456918874331065786399),(296,9298167940976811319452),(299,314468810017930061362114166815),(301,9445881518900643741918),(304,33853833920188962826453008),(305,23204081794662244632417481847457617811982487969924),(307,1153054010859167901),(310,554003234286264358),(312,17046528094),(313,549493036447866899),(314,571990141984759834),(315,1148544363515273416),(316,1148541615004549206),(317,12483715218),(318,8302039252440206442526),(322,1067465825119158408),(323,572013783833624631),(324,631425893670518139329705582754),(325,9371657643955873103900),(329,36889322462278272190782289710534156358),(331,39881464787867211366673217355617304617),(332,8523364146483743998084),(333,110621398517234025747955790),(334,2576145825548438615441329004773407),(335,4686013483305916506143),(336,270245117720600596),(337,118207634505848),(338,633893310382781764101198798994),(339,4543811937462674421994418250096671),(340,609140252142313809124835680402),(341,1013422626704695429),(345,314474553374970577862586286109),(349,1135017065582633047),(350,990909030037299348),(352,103915527094429),(353,42207857199140497996365410265264685192),(354,626471413245720451389116907677),(355,631417127962084648146044715049),(356,139104395952301),(358,9445881507353758081184),(359,77078097884002593556127901),(363,554662124778817790783760277535),(367,77380550627781392973029577),(368,5172633493308243056726681073467526),(369,594282856124500891624589729940),(370,9076883578784258318534),(372,5192925804921125558695575288037535),(373,76473450461726246140805320),(375,140202833838288),(377,5829743150422504677417),(380,1031447474265129032),(382,633901773896658352168087757010),(383,139102583201846),(384,64987179291709346206105745),(386,628947897159989211547749826710),(387,116561655931021),(388,990878240020267069),(389,141297311711368),(391,11049004890157140067525744064880060684137241047310402702393388),(392,9003056068993060733060),(393,633902075796053850299794325710),(394,626471413061293559543624073380),(396,1004420928095117408),(397,9334953287748799856712),(398,91813382119477),(399,5111776354327328298126633762988063),(401,67103315993876210384027793),(402,7342299594476929605673),(403,633898146344278616346611490854),(404,97927603624288729399074820),(408,117104699834422),(412,67793163363561775000773786327532978220),(414,8412724156708671627305),(416,10671546500),(417,1026937276964839556),(419,42373828156924154496652633533923631145),(420,968356941871964223),(421,123158725075031),(422,76170591209442464239951892),(425,42374274419456364566806349991994638432),(428,1139532216055480455),(430,247725470047789063),(431,609136323133350497794323972231),(433,77077913371533560258347208),(434,1035941177416278150),(435,9371954884278112215095),(437,1148550411634606176),(438,1013427027905683604),(441,42374254137046760619979012013244465300),(442,74357535124984168784773257),(443,66498779337650835523969156),(446,77379554458553868021375096),(450,626470506477586783470521098336),(453,15053020595190753755202),(455,9408924972110828871878),(457,77380550627775895078961308),(458,633899355712743511612124815517),(459,64379912125495115038236713),(460,1148557008301646014),(461,9445881522747994726607),(462,1040453574143418518),(463,8322211925),(465,968387732828618887),(466,4612235519711716900941),(467,8302030241950000717958),(468,68912756696696125531791401),(469,633901773675175813997730955384),(471,2211045119104011747347490360803356),(472,1139543212245262498),(477,9408979014206577369250),(479,332153643850592037204779021912163778363524),(482,138554371768461),(483,604186074244249557507080036548),(485,8389304349),(486,33854018585813373099032620),(487,1080990919061856388),(488,562996686356914205),(489,38388006967746843095203917),(490,9445881522748867059900),(495,1148549861341847756),(496,1139532215585316948),(501,671091873506828329),(503,65799361937179488204363274760380432425),(505,628946386297930151885490397316),(507,1966243),(518,33853944789819433645621292),(521,9482347116149087568012),(525,1080985420899664029),(526,76775681912126304075489481),(535,9335137994716479037636),(538,1080922741421121609),(539,140202833797325),(540,77380661434356521676497109),(541,76473634987712128990503090),(542,9003096601389707141321),(544,120960574849172),(547,1108007568553976006),(548,1130537661654278292),(550,68009936450019195381588112),(554,64379912066943372080095273),(555,1153061707843297487),(557,122060220711062),(565,544994385696464934),(572,8449599697538193727694),(577,1153061706769506511),(579,67103537435885281555505302),(581,1139543211574468808),(583,999917325514866823),(584,9445872513900143747292),(587,123314344747336099095494722),(588,9335178530960543686844),(589,2535563671855448907461402672087084),(590,1013423726283423879),(598,968384431541878919),(615,1139542661952815261),(628,2576128491667288936085707345477676),(637,8855477605105967636676),(659,1153060609405583580),(660,1153060606855192764),(661,71335183677961896652873934),(662,4169401061505434361873),(672,15436906723),(675,999917328065093779),(678,139102583947384),(679,1144024264971591777),(680,959380530956247174),(682,64685390333463130842521653),(684,76473450277056119081025696),(685,604184865318429932429323190405),(687,21103644531929143198848045331077283846),(691,140202833830101),(696,9408924972109419585698),(701,572019281996062790),(702,8892371093253386739845),(710,132506252460233),(727,123709353992325),(729,33854018585804027250196524),(734,37480611392548597035008028),(735,1382790499314140931340552006288776257144504326),(738,73752592523262044281217174),(739,1144037465621373086),(742,571987392802971689),(745,9408924972110761762978),(746,544758000333995134207485255828),(757,1135039063399170220),(758,9408902454112288735352),(763,140202162569375),(767,120960574849181),(768,8892375591354986168456),(770,134705074331846),(784,125908847075461),(800,131956026753228),(827,1139536064412590180),(842,70126220901799928511668391),(843,66196547783641049131622548),(844,9003074083390563582116),(852,140203907473567),(856,135254360244371),(860,1153061708313116862),(861,108313439240333),(864,9408978976266580131912),(874,67102393472023290916814995),(875,1787965337157812228),(876,631425591254555267487008948396),(877,1751958533056086060),(879,3837377660034230853670),(880,572025879400980509),(883,1008923424519667808),(884,3252501),(887,9335133488917090312326),(889,572025879736934462),(892,2150098844208105591414070947512326),(894,9335011878529454563485),(895,1769972931565568044),(896,37783101295547711215804457),(897,1783483730447679532),(898,1139532216055480416),(899,1819512527466643500),(900,1842030525603495980),(903,37783101295547713162223652),(905,3350845),(908,8264596261364828643369),(909,1013427027905249413),(910,127008023134343),(911,3252549),(912,671091873372586025),(913,2150098843603716459575852614696964),(915,138552828133500),(918,1139543212379906212),(922,9445872508950864896200),(923,4685981958111746252841),(924,9445818460806594502829),(933,1148541614937563349),(935,117111747322013),(942,117661166936161),(952,309519165997544756919495245870),(955,74357793311820262300000297),(974,990895282651799685),(978,127008023060627),(992,1035953266741813289),(994,9408924967162288111778),(995,9224385467181551575197),(996,463926291520102436),(998,609136020754357694537387278470),(1000,4949474988141426546028659145416852),(1002,454893802491289620),(1006,5192923328738667914020240177209492),(1010,3911173669917072728105),(1012,463926290647785513),(1014,9408979022454189777058),(1015,120960574365829),(1017,463901001746030614),(1018,9335151512112028041378),(1019,454892702778335252),(1021,8389107741),(1022,140202833797327),(1023,609136020496080754006671147156),(1025,1040449725718405255),(1028,1008886589873487968),(1041,1139542655241158743),(1042,68725651234869),(1043,1153045214564884637),(1045,121504424476732),(1047,72542965488657643831722130),(1048,1153045214363517088),(1049,140202431144086),(1050,671105067646361629),(1051,1144031967324389497),(1052,963886878959804444),(1053,8043744303019680432249),(1055,170161456479584663999728471862468642512942),(1065,9335137994716411928752),(1073,3984965149812410720297),(1075,1148550411634614491),(1077,1085494518890438791),(1078,7268503610982702424105),(1080,8302021238599640678559),(1081,1026930674324283433),(1083,1139543212245614780),(1085,2150098844208105591415721020260358),(1086,8449599695888791928980),(1089,80273342496888),(1090,68010194853064910488985750),(1091,119860593524856),(1092,1040449725516660871),(1093,1085493419378811013),(1110,468396903785209861),(1119,468400752277233669),(1127,9408924972109151125670),(1133,4169459609948582707241),(1134,9445746392767196111008),(1146,69825297080351),(1148,69825297080375),(1152,3837197511650619736100),(1159,116561655308385),(1160,123159664599094),(1161,123159665344633),(1162,69827377741886),(1163,572025878461472799),(1166,121504558719084),(1168,572025878662799391),(1169,77380144857964065217847501),(1170,544759509646406076895413289100),(1171,382838957366747165),(1172,572008833413799958),(1173,1139537163924217958),(1175,34088551882774),(1176,391847256133115935),(1177,9445881522748330311893),(1178,138003005079700),(1179,140202162692255),(1180,954846142989500446),(1181,1013428127551529110),(1183,9408979014206107541666),(1184,64683361092535831526817847),(1185,1139533865389334624),(1186,105014904504479),(1187,495453140528439366),(1188,1148557009576755388),(1189,9335043403724027068446),(1191,10805313566),(1192,140202833854684),(1193,140202833838239),(1195,64987179143083960426365063),(1196,141295700902008),(1198,1040457422434017446),(1199,1040449725517078678),(1200,1108009217821393055),(1202,2576175538225075449395465035399212),(1205,8486529217774857560160),(1206,10805813278),(1207,132506252435657),(1208,32038858770779428822024222),(1210,9445818456959310438560),(1211,30240126828564),(1212,9445872508951536042172),(1213,139104663568468),(1214,67102725648525156399825031),(1215,262470492037476332793191841836),(1216,7933005284632488460420),(1218,1148541615004549255),(1219,1080987620459790493),(1221,1044947826982305928),(1222,1153060607593439420),(1223,4058752127206357917734),(1224,9076766473647195152519),(1226,116559037857876),(1228,1153045214430617760),(1229,1031448024156020871),(1230,4685981958111276490793),(1231,9445881510652964200638),(1233,1153061707440586911),(1234,1010196854899879905402200621122),(1236,995412629462950021),(1237,8191322751502737924146),(1238,1040445326731427912),(1240,959379434061930644),(1243,1148536116775346377),(1244,936835043887792261),(1245,959379983817744517),(1246,9445881522749001547998),(1248,1098995421160743045),(1250,32989040255012),(1252,1139531116677685405),(1254,34088551882790),(1255,69827377856604),(1256,69521647351997886754103337),(1258,1153025970023956541),(1259,1080989263283986486),(1260,633901471333153050184327495884),(1262,8855464086055177527368),(1264,66498778860209895488528425),(1265,1085491219550249117),(1267,68725852823612),(1269,9445881522749001547966),(1270,30240126844950),(1272,8855148793948214386743),(1274,66498779238544706425299091),(1275,62871190005867435479146638),(1277,563000534983155732),(1280,1098995421161267333),(1281,572025879736918108),(1282,139102516822173),(1283,9445881510652964102334),(1285,1144032512986611838),(1287,1108007568553975958),(1288,563017031214342189),(1290,8302025743298779676831),(1292,2535563662182935433296210846433284),(1293,8302025743298712887456),(1294,1098996520874180756),(1295,118211393142943),(1297,9445818464106941358256),(1298,572024230469492830),(1300,116558702747783),(1301,8560302679977648242821),(1303,1148549861475606648),(1305,69219231389185426411004063),(1306,4685981958109665878057),(1307,4058752127206894788649),(1309,572025877991710751),(1311,1108005919286091926),(1314,69827377872990),(1315,9445818456959444705440),(1316,9445746393866707402911),(1317,9445818456958974943392),(1318,1139542661952872654),(1319,9445746396066401747101),(1320,1008924524165496928),(1321,8302030245798761529416),(1322,69827377725500),(1324,1153045214095057055),(1325,1035937873579024425),(1326,69827377635407),(1328,9445872513900143747260),(1330,8191340761509711290518),(1331,9408825870374541697174),(1334,9445746396066267529375),(1338,1080989263015518249),(1339,1153045214564819104),(1343,140202833797267),(1344,4464575966839121977352),(1345,9408852905719624155286),(1346,69823915677937124003561619),(1347,8855391997672062066729),(1348,572004985123282975),(1352,123709353918621),(1353,905311496569012357),(1354,69827377872958),(1356,1080973869852729385),(1358,32989040254996),(1360,116561655308375),(1365,562979093835259945),(1368,4612194980714644938793),(1369,6973432271944817221673),(1371,382836208453361669),(1373,1144031413340717084),(1374,69825498669118),(1378,7932901679850289528979),(1380,125351909728297),(1383,1076422440328495152),(1384,140204712845471),(1386,3837386691973973729321),(1387,463926291654434857),(1388,572017632325591071),(1394,1004420928095117432),(1395,9445818456959310438557),(1398,1148557009710989502),(1401,1040455223679312073),(1403,62129588469840),(1404,73752924596189917716562126),(1405,7932996253789706584092),(1407,999917328266420359),(1408,571987392601514006),(1409,16912310332),(1411,9039850436711890976915),(1412,8389484636),(1414,9445881522746920943823),(1416,9408965508355497582782),(1417,8154442782410202652792),(1418,7933018794881413316728),(1419,69827176046639),(1420,1148557009576886460),(1421,743151115872550920),(1422,1040453574143418569),(1423,4564091872093458728512109260570781),(1426,9297870651718048931895),(1431,486445391383175204),(1432,105007051849766),(1435,141295566585910),(1436,1139531666433941652),(1437,8523702366),(1438,9445881518898898518175),(1439,1071983720276877513),(1443,9039863975001919627396),(1445,4612172464368527114300),(1448,1040449725718405270),(1449,123615100264526885496700934),(1451,4612194980714175078429),(1452,262463237633904823839481896966),(1453,118203875909655),(1455,1022374296796299300),(1456,623995532539951397781544075412),(1458,8043748802220925706402),(1459,68723436593188),(1461,981902380337037398),(1463,1139532215585316984),(1464,9408947495606255190178),(1465,170161456337575601869779096912309474443270),(1470,15089819494550180372486),(1471,86321663099000),(1472,8892371093253386739848),(1473,1085487370991116408),(1474,887265758219247657),(1475,9371954918371362455710),(1476,604183655986723406334272274580),(1477,122408425186410819356295234),(1479,8228216247351033626654),(1480,4612194982366664065072),(1481,132503634845858),(1484,1040453574143320214),(1486,70126110207819738898301060),(1488,8892375589155761168519),(1489,594281344819589377503037358216),(1491,1044949476249747589),(1492,70126110207823587592184006),(1495,7564070402610823307400),(1496,8523395679379461947524),(1498,66498484090639526938181777),(1503,981899631557910648),(1504,140202431144134),(1507,981886983952621719),(1508,77380144848943670346965168),(1510,9445746389468392456351),(1511,549707643026093256057979797638),(1517,633894821650777291323883446432),(1518,1148550411634221218),(1520,609136323133309965396133789758),(1523,1148557008704086178),(1526,950370033166598281),(1527,609136020496080754009288392838),(1532,9445746393866841956512),(1535,1108003720128938134),(1536,140204712829085),(1537,1098999269787607236),(1542,572025877857476637),(1544,9445818456959444656288),(1548,83017289097266),(1550,1098999269653364869),(1551,9445881514501254660255),(1552,9445881516150320775343),(1553,4612194982366663966756),(1563,9445881521099398504670),(1564,1013431976714305617),(1567,9076870067984168173734),(1569,8781695141208057897161),(1571,140752589652176),(1573,8302034745000006516893),(1574,1008926177124515936),(1577,8781690632659889864870),(1580,463926291520200745),(1584,64078972100322948356833412),(1585,4685936895723972141087),(1589,77380661380308926490812592),(1591,1108003719927685270),(1592,905310946343420049),(1593,1098995421161300116),(1594,1148544913002610895),(1596,1031448024021835924),(1597,1108007568553951367),(1600,122060220784775),(1605,8486484173537817460935),(1606,562980193548083220),(1608,69218862368687170989236274),(1610,1098998719897100436),(1611,1139528917520589001),(1612,139102651064477),(1616,1139543212715376797),(1619,8302025738900263403679),(1621,8560329696078257004680),(1622,140752589668560),(1623,68725181423645),(1629,8191286701821508419719),(1630,572025878662783005),(1633,131957436235919),(1638,8301971678658546483336),(1641,1153045213558153375),(1642,117661972889721),(1644,120960574890117),(1648,9261373532570748764310),(1649,1130538761300140182),(1659,1148550411634647206),(1660,3837377660034230853640),(1662,463904850171043881),(1664,3800484172986658979881),(1667,1026932878649893001),(1671,633902377325937933076073472041),(1675,10805313564),(1676,5192920848324896149781944296800412),(1677,122060220711071),(1679,486445391383273513),(1680,4612194981816908029993),(1681,69827377856572),(1687,103907406004244),(1690,572024229798355023),(1696,68726724976693),(1699,572025879736934494),(1701,103913848496181),(1709,73753367372096930460311716),(1713,5192928284126082183797983338430668),(1715,1008892638194090080),(1723,87421308928120),(1724,1013431426018943096),(1725,9408852910118408527992),(1726,1013432525396369528),(1732,9445746396066402181280),(1733,1085493418036633764),(1734,1148541615004549240),(1735,8265145769249046364316),(1737,42374213577184149730500987348122329238),(1741,172884213875458018691234231915361341915180),(1747,37480611392548597034950684),(1749,37480611401557445557133340),(1752,1148557008569884834),(1754,1148557009576755357),(1757,1085494517682479270),(1762,9445818460256972906672),(1763,110510717608056),(1772,65974724632596),(1773,540478688555606045),(1775,5192923329041194570895913798467746),(1776,860244157368016937),(1777,1085495618804056136),(1778,9335151509363181977757),(1779,9445872513899338244253),(1783,657605269384102008),(1787,572023129212624927),(1788,711638568166678581),(1796,8412255762555746009129),(1798,1153060608063275196),(1803,4169450604947008987156),(1807,9408979022453518598306),(1809,9445818437715709255840),(1814,1139532216055480440),(1819,32989308690452),(1821,1031444175731146949),(1822,7268485594932174037033),(1824,860235361274994719),(1825,75566055071188231870718099),(1827,5829743150421430951989),(1828,557140422819708244483805470773),(1832,262463237855265752723526688774),(1835,454896551404675113),(1838,139102919499972),(1840,77380144857966263838302384),(1844,9445872513900345131069),(1857,1044949476249731217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c33483971191 0x47463a841b0076 0x17446880a70052 0x108464c80ed11aa) (w 0xd2c23a88b7114a 0x16646980591122 0x2d94626850f08b5 0x110202ec8330fc6)) (q (w 0x29420c9c4cb066e 0xeec1a987050c42 0x108433487e3127e 0x235441a8b608387) (w 0x22dc21082770386 0x158402c878b008e 0x212c1b4833d0cd2 0x252458687048387))) (q (q (w 0xae446a86670d86 0x10e20f2c421055a 0x294441941e98d86 0x19a450e8b610676) (w 0x7a446a8ab11192 0x1e2c0f2836b11a2 0x7a6210871d0dce 0x22dc0f281c31196)) (q (w 0x1643c58369008e 0x250c1a388d48387 0xfc46488d303d2 0xde419087c884bf) (w 0xcf2178c8cb1192 0xae40e18891007e 0x250c02c878b11aa 0x2b5c425431791a6)))) (q (q (q (w 0x234420282f1068a 0x313464b88d5072e 0x234c18b89b7058e 0x23240dc825f1196) (w 0x1640e18891007e 0x10fc24a89fa8387 0x3bc5288c6f1c76 0x19a413b8b6101ae)) (q (w 0x19b438c88c9007e 0x1643c581e50842 0x79602c81e911aa 0x1c7438286e70885) (w 0x7a6333842118ea 0x97e4db80c30b55 0x2ffc71d83570b51 0x30743738a511066))) (q (q (w 0x97c3828443087e 0x10840f2866703d2 0xcf20e1c1c30cda 0xd2c46a803f0572) (w 0x1e2c0e188b71286 0x70e01d88d300b2 0x2f9c0ae852909f5 0xf2c46a86c306d6)) (q (w 0x22441638247189a 0x1f8c469891308ea 0x70c45280590f16 0x199469783d483cb) (w 0x23520f4c26f0d86 0x1f5446481e90796 0x1720f4c03b01be 0x224401d81e90486))))) (q (q (q (q (w 0x11d442588cb03aa 0x229402c878b1226 0x2c4202cc1e50386 0x2b542f786431662) (w 0x234a02ec1d5146e 0x2ffa02cc02900b2 0xcec50e41c397de 0xc6448b87ae83cb)) (q (w 0x1443d741e989b2 0x234c01d805911ae 0x1e2c1a6884a80a3 0x10fc06b80ed0992) (w 0x144418c8e3b18e6 0x19a4210803b0a16 0x232c02a829284bf 0x116c22e83450cde))) (q (q (w 0x10842cb805911ae 0x234c4488475114a 0xa4e028810b030a 0x19bc465899d0051) (w 0x16446b829309b2 0x199c3738b88858f 0xacc46588d50e3a 0x29c1a2878b0af6)) (q (w 0x233443482c708be 0x42c210805911ae 0x232418c85110a16 0x2294028829304be) (w 0x234c468889108ea 0x1c8401440519096 0x23244af8bed0246 0x1ebc4a780b10216)))) (q (q (q (w 0x9bc3f1813b0f4a 0x16446b803b00a2 0x3e4014405191a6 0x17c412787af0216) (w 0x235c01d80511196 0x16446988d100ae 0x1fbc5a340519096 0x171c5c384430882)) (q (w 0x29e5a3844080af 0x287c07cc21f0f5d 0x235c337835b18de 0x89210fc03b00b2) (w 0x1ebc03e824f8a22 0xd9c16e8a510246 0x274467e833b05a2 0x3134190821f1196))) (q (q (w 0x1b3439a8c73088a 0xec02c88d70cce 0x1b9c210884b00a2 0x234c4488475114a) (w 0x89403e42938052 0x1ebc33482b39382 0xb7446480f50246 0x1f9414782d106ce)) (q (w 0x7a446581d519fa 0x235c466838d043e 0xec425826f00b2 0x11d445286e70842) (w 0x235444888d30052 0x97c22d421f8526 0xb7446480f50f5e 0x75467e87e5051e)))))) (q (q (q (q (q (w 0x235c46688cb06ca 0xec425826f00b2 0x234c0148475114a 0x2b210fc21f1122) (w 0x29741eb87fb0046 0x4f422a86f10dca 0x16cc11987f70372 0x23e446486ff0db6)) (q (w 0x18c26c825f148a 0x253c085812308ba 0x1584337831f0f5e 0xa4c46a8aab043e) (w 0x1b9c014859d0b9a 0x186c02c88d7119a 0xec425826f00a2 0x224423a88a50842))) (q (q (w 0x1ac130402391a6 0x340468f81f50442 0x2b60ea81b91cae 0x116c09ec05502d1) (w 0x2b4464825f043f 0x173467e82d105aa 0x186c02c88d7119a 0x43401d884b00a2)) (q (w 0x8c38e88cb0b0e 0x224423a88a50842 0xa44a787af11a6 0x32041ac8526815b) (w 0x3982110c42118f6 0x88428d825f87ce 0x2b2110c5d90762 0x8c38e88cb0236)))) (q (q (q (w 0x224423a88a50842 0xec425805911ae 0xfac256402391a6 0x2324153894f0052) (w 0x234c01d805911ae 0x8c1ab845b1096 0x262c18c40ad821a 0x235c16b85a50f5e)) (q (w 0x144469803b00b2 0x8c1ab845b00e6 0x262056c0ad021a 0x745d3810b147e) (w 0xd5433785a30f5e 0x16446b813b0f4a 0x8c02888d30076 0x253c0dd4099815a))) (q (q (w 0xf408d813b8f5e 0x16446b807906fe 0x232c011884b0076 0xb74143403d8132) (w 0x232c425805911ae 0x294422d84d90132 0x2e14464411b807a 0xc64202843d06f2)) (q (w 0x195408d87af0052 0x202422d86b10c92 0xec028803d14a2 0x26446580ad0046) (w 0xfac631813a807b 0x23240dc81f500c6 0x15e401485a503aa 0x212c028805911ae))))) (q (q (q (q (w 0x26446580230076 0xa42c480ae8237 0x26446588d31096 0x2be08d803d068a) (w 0x11740f48b1b1b15 0xc44217864911aa 0x754469858900a2 0xb743d7810b0052)) (q (w 0x232c02c88d7015e 0xdbc031884b0132 0x2024214811b007a 0x6ee056802300f2) (w 0x28fc5b283f31b15 0x1f8c03c81bb0caa 0x46c01e809900a2 0x2bc16e87af0216))) (q (q (w 0x8c425805911ae 0xec41c286328377 0xd3436681a90bb2 0x4ec06b8d670f16) (w 0x14401d87e30376 0xb7408d803d015a 0x212c02c88d7015e 0x4ea011c8d30046)) (q (w 0x6e41f581f500c6 0x16240ea80231192 0x232c05782dd0052 0x16446b884b0132) (w 0x3132011c8d30076 0x1ebc465808f1b76 0x245442582dd0fca 0x7343c584e91362)))) (q (q (q (w 0x7d45b382b90b9e 0x96412a80b308aa 0x1dac37388d103f2 0x1e41cb85930372) (w 0x18c014807b00e6 0x235c01d88cd10d2 0x232402c894311aa 0x22dc1a58913007e)) (q (w 0x26a201ec8d30046 0x23443c588cb1b76 0x27c3f481cd19b2 0xa44f6801d072e) (w 0x48c07a81050212 0xec01f88c9119a 0xd343c5405191a6 0x244c02880d701da))) (q (q (w 0x253c3d7803d0696 0x250c46a88b71476 0x234c02c88d70046 0xfc46482490076) (w 0x8c45b834b1226 0x1802011c84b11a6 0x2c201ec32d0b4a 0x10840e140518f4a)) (q (w 0x2b62c986de8133 0x38da041c0830331 0x2d4c1c540af8562 0x2c63b885c916ce) (w 0x232c4b5858705f1 0x46e1ec8bc88213 0x1b7c0fa806504c1 0xabc5ac80d90e46))))))) (q (q (q (q (q (q (w 0x6e43fb8077056a 0x19613781bf1cae 0xa209dc66d040d 0x19b416741998fe6) (w 0x6dc45689768377 0x33f455581c38012 0x3dc07e826f03aa 0x81e3d7802903d3)) (q (w 0x232c3f188cd0376 0x81a124c44b06d6 0x1e2c1e888a5126e 0xdac46588cd0492) (w 0xdac46581990896 0x66646a884b0076 0x2162103c477113d 0xfc47142498fca))) (q (q (w 0x1fca12cc89f04ab 0xd1456a426181ea 0x90c29d866d08be 0x18e2121c42103aa) (w 0xbaa143c6090906 0x17646ef89790352 0x260d98008851f 0xa3e1d8859f051d)) (q (w 0x2934284808b1265 0x263a045c93f0776 0x6c00e429383aa 0x211a008c011002e) (w 0x21c3e640178092 0x96a00dc66d09fe 0x10dc320425b8c92 0xbb404142a782fa)))) (q (q (q (w 0x190420a899f0312 0x1ff40cd8437079e 0xa9a0c4c4ff07ee 0xf8c00d42a78ffa) (w 0x13fc21084470d72 0x281c4cf86408037 0x1ff413b8010858f 0x2a0a16bc437059f)) (q (w 0xd142f780f5016a 0x75468782930522 0x159c008429189fe 0x2a0a149c19d0396) (w 0x19ac10b857700b6 0x30dc32d8603016a 0x178c31b405b89fe 0x16c1ad80110812))) (q (q (w 0x12f420482ee80b7 0x85e4338a070022 0x6400780150039 0x216463187bc801f) (w 0x1fca00ac90d11de 0x72c008401983d2 0xffc258801083d3 0x67465681cb0a62)) (q (w 0x29b4525801085d7 0x7a2178c18b1492 0x420f4ca4b1b12 0x4217cca6d0a0a) (w 0x6745258a4f04ce 0x14c425881c084cf 0x140c1494317995a 0x140c27c8010863f))))) (q (q (q (q (w 0x4219ec8dd062e 0x2fe441885370782 0xbe41f3851e867f 0x20429a883113b2) (w 0xd2e4878058868f 0xa9a1a6c435112d 0x197422c42a78d92 0xd66239805886a7)) (q (w 0x421b3c1c11429 0x19f449f817d1bce 0x421b5c3f70d86 0x24fc332817d07aa) (w 0x68a0bec3f70d86 0x133c269436f88d2 0xeec70f83d50a12 0xe6c0078be70cca))) (q (q (w 0x45c00843798d86 0xd1467086b6870b 0x1fcc68782d101ea 0x1721c3c66d19fa) (w 0x117422d865d068a 0x338c6c943898cda 0x144c176866d0216 0x3d41c4438b82fe)) (q (w 0xa9c1ac43898fe6 0x2ed2153c35906de 0x133c351418d831a 0x67416681888723) (w 0x32bc3ba41898d92 0xd640c482a68737 0xa9c1b78358854f 0x1a0c0e48010854f)))) (q (q (q (w 0xcbc320436f8cba 0x91c27d83cf1782 0xa9c423432f86aa 0x3d45cc834a8777) (w 0xe1c16888a9125e 0x1664361866d15da 0xa9c01d8029115e 0x1c8445343cb8776)) (q (w 0x63c1f08de70fba 0x221ebc03b0596 0x2a744e280f70042 0xab467e87f31502) (w 0x19941bc83d51152 0xd74361844b1156 0x9bc0148ad10f56 0xf7c1dd82a70076))) (q (q (w 0x1dc5ac40098796 0xed404b402184de 0x1a6c1298a871986 0x36c42f2800913d6) (w 0x6e4453866506f2 0x243c1eb87870042 0xd741e5850f07be 0x22ac007803b04de)) (q (w 0x19b4457859910c2 0x19f445280290776 0xa9c56887ab0d86 0x1de1bc817c8013) (w 0x7ec0088407052d 0x91c1e786051782 0xe24454832f06aa 0x70a04bc8b3115e)))))) (q (q (q (q (q (w 0x33f43f981d501ee 0x78a0bec26f06ba 0x168429f80530c22 0x19b41968b3f12ba) (w 0x218c19084fa80a7 0x229c14b85c3080e 0xf7c0be88a900a6 0x112c455890f012e)) (q (w 0xec1378aab114a 0x22bc2cc80091166 0x70e1dd8029054e 0x70c5c780970695) (w 0x2445286a70076 0xa415388af0b32 0x62445440098776 0x166400484ff0712))) (q (q (w 0xeec01482a7115e 0x5e00b88b28013 0x2401d4097854e 0x25c0e1c9130013) (w 0x445f887a812f 0x406c80028003 0xae4646809f0042 0x70417789870f0e)) (q (w 0x1fcc454899f140e 0x22ac07f82d905a6 0xb44550859910c2 0x9bc55581010d92) (w 0x70c45788a30776 0x2401d8029012e 0xfb45674001854e 0x43d589a3183e)))) (q (q (q (w 0x70c2cc82d10d92 0x61538029115e 0x141c1768a77058d 0x33f449888a90f56) (w 0x44ca86c90076 0x228c01481c30a42 0x61dd82a70012 0x20c41f483c31075)) (q (w 0x333405d82ef0a6a 0x265403d84110d92 0x2a840008253150e 0x2445181c30a42) (w 0x712000c029054e 0x17c0d540098446 0x9bc555405f99ee 0x67416682ce812f))) (q (q (w 0x2ee00086c5086e 0x13fc61b843706dd 0x9c00080bb0d8a 0xd6423480010c36) (w 0x36c0d488ee8177 0x7b44e28977055a 0x239c52d87c1139a 0x219c02d40db8b12)) (q (w 0x1f1410086c50c06 0xd4c35b405b89fe 0xa4468782d1068a 0x1b14014866d09fe) (w 0x2e3c1c341ab8002 0x1b1c455803b02fa 0x33410a844b0b12 0x186c05d80290d4e))))) (q (q (q (q (w 0x356c10940cd8002 0x195401081390362 0x1e1c61081650c92 0x44533850d167a) (w 0x16943d586a9030a 0x229c07a80ff064e 0x33f43f287f305a2 0x2184455800f0076)) (q (w 0x162405d80010d8e 0x211a0d8c02903aa 0x33605d8913019a 0x180c22b85710709) (w 0x244c1a580cd1152 0x405d86c7001e 0x6c41378100819b 0x6ac4518cd50076))) (q (q (w 0xa405d80cd0b12 0x2ee05d88a9108e 0x174c5ee805b19a9 0x3c00080cd0176) (w 0x111c63d82e08003 0x126202dc4210cda 0x35c1de8a9d055a 0x199c2648c73087e)) (q (w 0xf7c06584588177 0xfdc210866d192e 0x33625b80108197 0x19b410e80c30512) (w 0x21643618b0c8357 0x25f41b241b18842 0x33c13d41c380aa 0xb9c1f1866308c6)))) (q (q (q (w 0x1b0c57689bd0a82 0x19b433e893f0cce 0x238a067c00f0842 0x30720e2c8ef128e) (w 0x10841e78c75149a 0x1fcc47741ed8cce 0x117407a80cf0362 0x31ec22383650052)) (q (w 0x33e00084210cda 0x2f1c01c818f0825 0x192c342893516c2 0x3bc49b805b0d72) (w 0x9dc22e8107003a 0x108463d836507c6 0x8fa02dc66d088e 0x3d402d82d1125e))) (q (q (w 0x19b4000842108ba 0x234202dc0cf0d0e 0xd941c6805b023a 0x111c014842d0896) (w 0x4210866d18f6 0x275c02e88d880b7 0x17bc0e2861f0152 0x105c04181ad0d7a)) (q (w 0xe0c0f783ed076a 0xccc03c85a70c96 0x32c01f8cd91402 0x1ddc02d8369136e) (w 0xd1408381e7003a 0x24dc223845d18f6 0xa400084210cda 0x17633481e480b7)))))))) (q (q (q (q (q (q (q (w 0x20e1cb84771125 0x81c04184771135 0xf3c077805d03da 0x402d8b1d0052) (w 0x23441cb88d48107 0x3bc02e80831192 0xa400081ed079e 0x16a4143405b80b6)) (q (w 0x45c5c4408386ca 0x20c3018c7504b6 0x1743638b7104d2 0x31ec083801d01de) (w 0x1084336844708ba 0x20e007805b0002 0x33e42c838911dd 0x24bc42789471099))) (q (q (w 0x96c35b85ef05a2 0x743638a010c96 0x1f0407a8345020e 0xfc5078c7b08b2) (w 0x10843368083163a 0xec000805b0052 0x21640d586ee80b7 0x20e0078421010e)) (q (w 0x33c0c486c9042d 0x20c49782d10732 0x16c0d780f50052 0x1b1441340838002) (w 0x2a41198855017a 0x74077805d109a 0x1a1c210808714fe 0x1674041800100b6)))) (q (q (q (w 0x85c0c440838052 0x24bc16886c90036 0x3d4017866d0106 0xec000805b035e) (w 0xb44107889a8037 0xe244978397112a 0x2e444f81af01ea 0x21cc44985210cda)) (q (w 0x29fc00e80ef00ba 0x6c4228421010e 0xa402d8001005e 0xbf200dc03b001e) (w 0x3b40c6405b8116 0x1324361805a8107 0x3c210867d043a 0x21e077801c80b7))) (q (q (w 0x238a05cce3b10f9 0x2e422082ad1c7a 0x20e00880ed0106 0xef432582410581) (w 0x63c2208c730baa 0xaf400786c701da 0x162067c4cb01da 0x16600d84ff08ee)) (q (w 0x117c1ab822b0f09 0x39c077801d021a 0x4210866d01ae 0x27745a5411d80b2) (w 0x1104190832b1126 0x142400880010172 0x2e602c801b0a1e 0x6ae52d81df10e5))))) (q (q (q (q (w 0x1e9427d81db0039 0x6b619584210e3a 0xa40d6824911dd 0x227c01f88e311f6) (w 0x1424008805b00b2 0x6be000801b0a1e 0x15c4477824310b1 0x227c01f88e3035e)) (q (w 0x4402d802900b2 0x400d850f0a12 0x2443c241af801e 0x19a463980d701da) (w 0x4421083971126 0x400d850f0a12 0x1db2048c05903de 0x2e41288e830a5a))) (q (q (w 0x2ac43c684a7023a 0x1d3c19584ff09b2 0x142400881ad0b4e 0x401f801b0a1e) (w 0xae41cb878c8173 0x24401f874f0172 0x4402d805903de 0x400d850f0a12)) (q (w 0x224c0dc80c88123 0x129c08e8c730cd2 0x19b406787850572 0x143c28480110842) (w 0x24400080590036 0x236400c884c8173 0x3260598b030f62 0x4763c687e90f1d)))) (q (q (q (w 0x15c406482b9017a 0x24405c803f0e9e 0xa4289844b035e 0x143c284801100b6) (w 0x16e00780010036 0x6ac01f85710f81 0x402d859903de 0x6c28785090022)) (q (w 0xec007802900b2 0x2a40cc88d080b7 0x325c46a803f1192 0x4400080591122) (w 0x13fc02d850f0a12 0x77c46840598036 0x164c2cc81091192 0x4427f800100b2))) (q (q (w 0x16c00d850f0a12 0x2a7200dc03b0052 0x216a02cc9771b4e 0xdc18a405b8036) (w 0x55c32d83070fa2 0xafa01bc6650d46 0x24614082830366 0x1904095851102d5)) (q (w 0x25b4085818d02a2 0x2724042820b0136 0x93c2674085801e 0x216165810b010a) (w 0x1564008812d02c1 0x5fc16589c9000e 0x36ac14140b9801e 0x193c35140c98502)))))) (q (q (q (q (q (w 0x1c60388b7e8213 0x19b4144821d00fd 0x1c7400e412d801e 0x1ffa0b0c42101ce) (w 0x42c0bd84430c92 0x720b5c42101da 0x28fc0788651027e 0x42c38e844318de)) (q (w 0x4fe337842101da 0x5ee0cf81df110d 0x1e320b5c13f02d5 0x1444519419981da) (w 0x6b63ea88e08357 0x6be200840b0021 0x109c11386530f8d 0x5fc4a282c48363))) (q (q (w 0x395a0e2c00f0592 0xa820edcd1f03fa 0x1f5447241df856e 0xe540e241e590b6) (w 0x71600782c90596 0xb24003807f0f89 0x52c0a741e7801e 0x5fc074812b13ea)) (q (w 0x13f423c40e9801e 0x17e46cd414b89ee 0x2c546f081c2829f 0x23b40c281110356) (w 0x5fe19b803f10ae 0x318c48589590115 0x1fdc470817f0f76 0x74476885704de)))) (q (q (q (w 0x10fc06b80e702c2 0x25ec2108443183a 0x3c48484951162 0x7b6238889c82ff) (w 0xdc41e341fb82fe 0x1a8c32d81790622 0x774443832d0bca 0xb2c24a802d03f6)) (q (w 0x27240858665031e 0x5fc25187951212 0x2f820fdc8d3103a 0x2420f1c00b03c6) (w 0x78c00e804316fa 0x10a40a1820b052a 0x9bc27384a30142 0x318c476866f05ba))) (q (q (w 0x24638987bb10ae 0xd84182831d06bd 0xb745bf81190242 0x318c476853f0cde) (w 0x19946da890b10ae 0x125448484a30f2a 0x234c0bf81fb0f76 0x2441544143903a)) (q (w 0xf241ad84970d62 0x3442f2843b0022 0xda40a18151006e 0xb2c21688f70142) (w 0x23b429f866f031e 0x36d4485885718c6 0x5fc25187950cca 0x7ec3dd84951212))))) (q (q (q (q (w 0x14444e88d3103a 0x1eec42b8c6311da 0x19946da890b03f6 0x128c3ca8909092a) (w 0xde469881d02fe 0x215c3ea84330f91 0x5e408440918372 0xd544af8bed050a)) (q (w 0x2b94238889d0f4a 0x1254085802d079e 0x128c3ca818f0596 0x11c446940d1801e) (w 0x46413183ce8213 0xd5433780eb16fe 0x37943408bc68233 0x544171882f0d46))) (q (q (w 0x63c1658db50232 0x1b0c16141438f4a 0x1e40ab87dd0072 0x1c741518b7f0f3a) (w 0x50c327860508be 0x344084889d06aa 0x238404888ed0cde 0x1e54165818f006e)) (q (w 0x20740bf842d0946 0xde48488d3092a 0x10fc71d82a318dd 0x1e5425188b1183a) (w 0xb2c293865d0cfe 0x199443b85d90922 0x215a01cc6cd092a 0x110c06b80918faa)))) (q (q (q (w 0x1254458897b0842 0x1174246888681a3 0x5cc3b9410998de 0x3d4151815b0f3a) (w 0x2dfc0a881250212 0x23b4337898d0e3a 0x215c16e84e71a3e 0x7142e0890b0f76)) (q (w 0x1c650818f03ce 0x34425187950596 0x1b34014803911c2 0x234c24a8909006e) (w 0x238456480a8806f 0x33641518b508073 0x165415689e081a3 0x23b4068889d0baa))) (q (q (w 0xc84470881d18b2 0x63c22184410cd2 0x22c43ca842101da 0x234c01b84a1094e) (w 0x3040ba4037892a 0x1b440f440d1806e 0x50e1378e088213 0x34422188570cd2)) (q (w 0x12ac15c88b10842 0x20740608909092a 0x1b4413340d1806e 0x19a41568e0882b7) (w 0x3b401784430baa 0x20740ce84950842 0x3443ca885704de 0x70c3dd4173806e))))))) (q (q (q (q (q (q (w 0xb4416e8c8108b6 0x242c6a38cfd09b2 0x24240ce82d711da 0xa8c5bf88570182) (w 0x1e540ad890301d6 0x5fe40e803701a2 0x136448589170f75 0xd841e781890412)) (q (w 0x2424470899b02fe 0xdc0ad88570182 0x3443ca8b7f01d6 0x9bc40e80d70fee) (w 0x123c0a0417f90ae 0x1eec28082090a5e 0xb5c4858cfd05ba 0x5fc42b819d092a))) (q (q (w 0x50601b881d11da 0x1eec08581b106cd 0x1b244858cfd05ba 0x1254476814106fa) (w 0x1e5442b881d033a 0xb20a0c03701a2 0x42c1e785310606 0x70e0ad819d0a02)) (q (w 0x1f41e3864f0e39 0xf3c0cb818d0772 0x55c01681a5060e 0x14fc0b980c1092a) (w 0x56c0a0818900a2 0x67409180d10f2a 0x2492016c03702fe 0xaac1dc807d0026)))) (q (q (q (w 0x311c0ca8999082a 0x48c113802d0606 0x70c337817f033a 0x5040c48051092a) (w 0xdc068879502b6 0x1eec16e826f1832 0x62448584950386 0x1e5442b815b0282)) (q (w 0x2a52016c03701a2 0x2ac415882b7029e 0x1eec16e802d11c2 0x5040c4890b0386) (w 0x56c48181731162 0x2074068879510ae 0x23dc01b80c11212 0x42016c0a1092a))) (q (q (w 0x4b201bc4cb0972 0x42061c0c31c5a 0x97c22c40d1947e 0x2dbc329865d0236) (w 0x17641d8897914c2 0x238208dc00f0596 0x6c4443412d9566 0x89c00841419276)) (q (w 0x3c109414f9276 0x5fe007894482e7 0x2e4a0c6c00f16e1 0x3c5ee4195801e) (w 0x6960078b64832f 0x1fb20e2c00f1761 0x3c5f341e3801e 0x7ee00787f483cf))))) (q (q (q (q (w 0x1bf20fec00f13ed 0x3c2e24201801e 0x83e007844c8417 0x2fb2109c00f1509) (w 0x3c1d84215801e 0x8760078550842f 0xc02111c00f0ab1 0x3c58f422b801e)) (q (w 0x90600782e88467 0x8b2037c00f00dd 0x3c191422d801e 0x92600789808487) (w 0x6ea045c00f0115 0x3c0e741bb801e 0x4ee007813a839f 0x882127c00f051d))) (q (q (w 0x280c470400f801e 0x6f61aa81bc8443 0x2be2128c5f111b5 0x10846378a3f149a) (w 0x29340d5843e84b7 0x42c2108a1f08b6 0x6ac229813c8357 0x19bc4768cfd05a2)) (q (w 0x25ec085818504b6 0x84c00e413d9162 0x139c0b8852484bf 0xb409e82638f76) (w 0x240c469889d07e2 0x30740b0413d90ae 0x28fc52682679712 0x42c210866f18de)))) (q (q (q (w 0xb439b88ed04c6 0x2384481889d07e2 0x22c44bd813d10ae 0x4f646981ed11a6) (w 0x22c17e8b0d1499 0x22c2045c67d0842 0x256404581ed88e2 0x1a1c40e813d1216)) (q (w 0x22e469889d0f2a 0x26413b81a70545 0xdca09ec66d0842 0x23820b0c2a302c2) (w 0x32f448441a796ae 0x9ee3ca88d304c7 0x1492143ccaf1161 0xb409e8c7b09b2))) (q (q (w 0x1eec0b884210cda 0x4f63ca88d3126e 0x5840b8c0ef00b9 0x69c2108669027a) (w 0x234c48483f10f2a 0xa1c13d890b113a 0x1e540458909103a 0x1cdc42b408b9206)) (q (w 0x242c151895f11da 0xfc0658a0111c2 0x240c458897b0842 0x13641928d1a8197) (w 0x318c3dd85f10b0a 0x1eea09ec857133a 0x42c179416198c6 0x23846978076834f)))))) (q (q (q (q (q (w 0x10b442b826f0faa 0x23b409e890b01be 0x22c40e80cb1206 0x346c3dd413d8f2a) (w 0x238213dc4d909ce 0x1a9c02880918122 0x1e5440e80cb01be 0x17b2065c08b027a)) (q (w 0x57427d83b7076a 0x91c0f38bc1110e 0xd54065890b12b2 0x32e0458687027a) (w 0x2ac4470803f050d 0x240c3ca881d0572 0x22e04580cb1212 0x242a065c50f0489))) (q (q (w 0xb416b813d94aa 0x4f20aec0c11212 0x242415c815d0312 0x22c3ca802d0182) (w 0x57636482cc827b 0x24240ae8c0d1215 0xbc45880c1033a 0x22e3ca808b027a)) (q (w 0x5a447082f514c1 0x117402a86531cae 0x614085842108b6 0x10fc19b88e0827b) (w 0x341a0f3c4c903b6 0xab450e812314c2 0x4f465d821d0ca6 0x42c0c28ae508ba)))) (q (q (q (w 0x221c0b084210116 0x25ec245881d03ce 0x23b442b808b0d9a 0x1e5413188b10842) (w 0x234c44e847111a6 0x19a40b38b60827b 0x242415c82770842 0x50c3ca808b0186)) (q (w 0x30c48482b9103a 0x242c42b808b0f2a 0x234c44e81ed027a 0x10847168266827b) (w 0x3d458087ba8287 0x50c1ad8c6f143e 0x30c39a817b1216 0x22c458897b0842))) (q (q (w 0x1b34238866f04de 0x97a0a1c89d0116 0x108438e817b02e2 0x59e15c8e5682c3) (w 0x22c3ca816111c2 0x50c48482871212 0x1e5442b813d103a 0xae46ed413d91a6)) (q (w 0x1b440f488b10f2a 0x304484819d0116 0x28fc68c413d827a 0x304280810b14b2) (w 0x7743dd4143833a 0x76c67e8e2d05ba 0x215c09e803f11c2 0x6a4156892682c3))))) (q (q (q (q (w 0x22c406f87d511c2 0x22c3ca86cd02c2 0x215c476890b027a 0x234c3ca8263103a) (w 0xd740f841619216 0x347c2bf82b90b9e 0x30c47087bb1212 0x1e54216803f126e)) (q (w 0x9bc09e83690116 0x4ee09d81a88187 0x238409d83d11211 0x30c45880df0faa) (w 0x1e5440e816110ae 0x30e476813d0116 0xf46c5807907e5 0x8545c0413b8b4a))) (q (q (w 0x42c51f895f1706 0x220a0b0c7a50cde 0x200c21086671402 0x37c0d6417b8f4a) (w 0x1b340bd88b1049e 0x215c16e89151212 0x9ec0b087bb0f2a 0x207446983551216)) (q (w 0x5ee045813d0186 0x2f0432f8b830d29 0x5ec0edc38f119e 0x22c06185a306aa) (w 0x107404840c3827a 0x1b4452588870052 0x37c045819d12de 0x4f4061802f1162)))) (q (q (q (w 0x22c207819b0f2a 0x220a048c13d0186 0x2443d2886b0afa 0x22c09e80c3081e) (w 0x24612e82508117 0x1a1c04280d70191 0x9bc0ac814511ee 0x1dcc67e82d10b9a)) (q (w 0x242c04588570122 0x5dc29240859206 0x1bfc38386f11716 0x21448483d31556) (w 0x33f42e6809105aa 0xb40ac885704de 0x22c0a288f71102 0x234c44e83f10b06))) (q (q (w 0x207447689031216 0x242c476881d05e6 0x25646f081ce810b 0x19b435388ed1212) (w 0x6b2048c08b031e 0x2424048836b01ae 0xa8c02e88e08123 0x108448487ff1a42)) (q (w 0x19b44768c0101da 0x20740f6808b031e 0x21444e890311a6 0x322c0fe822480bb) (w 0x287c088807d00aa 0x19244438ae51382 0x48c3ff84b90996 0x24843dd810b02d6))))))))) (q (q (q (q (q (q (q (q (w 0x326407684211212 0x22c0f68857031e 0x2240c64055913a 0x1ffc03f81070546) (w 0x63c0768421019e 0x242c0f681bb0cda 0x17444e808b00aa 0x92c124405591a6)) (q (w 0x2dbc4ce84d904f6 0x63c0d38a931212 0x207463187bb03ba 0x2e2a02ec08b10ae) (w 0x17c41fa8a4507a6 0x1c4572407f8b0a 0x1fc3b9824318e2 0xb6c02e8aab0e0e))) (q (q (w 0x318c67e87bb05aa 0x215c137881d034e 0x242c04588f71102 0x22a02ec8d31206) (w 0x8444ab40718122 0x117c327865f077e 0x92405f8ba3050a 0x19b40728b7f0242)) (q (w 0x22c0c78a930716 0x1740658833110e 0x1fe02a836911da 0x1fc091806303ed) (w 0x240c2c280ab04ba 0x22c42b81d5031e 0x2eba03fc8ed103a 0x1fc3b9807b0456)))) (q (q (q (w 0x32c4198887065a 0x15402e83690116 0x3484470826111da 0x207442b80711206) (w 0x176476805500ba 0x8dc10c82d50b79 0x23846808cfd1cae 0x23dc48486cd0236)) (q (w 0x20740458857028a 0x2c5409d88e080e3 0x35c07282490faa 0x24843dd810b1526) (w 0x242c469805d00e2 0x63c476881d10ae 0x7d203dc0550116 0x10f447081b90afe))) (q (q (w 0x2f3c328866115ca 0x220c031812b158a 0x1ec63884ad0246 0x1eec08581dd1526) (w 0x234c48580711242 0x215c0ea818f00ba 0x23b402a881d0116 0x1f5401e88e080e3)) (q (w 0xf642b80d70242 0x288c39c860b02e5 0x10a40988375032a 0xf425681231106) (w 0x32c4198a93110e 0x19b40c7881d06d2 0x15404580710d8e 0x207442b826100ba))))) (q (q (q (q (w 0x3dc36b403d91da 0x140410f405581fa 0xb4416e87bb0216 0xb5c485885719fa) (w 0x2074045803d0322 0x312c0a0405d91da 0x1c60c8810b0a02 0x20740ae829f1215)) (q (w 0x1c43dd819111da 0xf6045803d00ba 0x42c09f8c6f0835 0x4b202ec4210cde) (w 0x106c22185d50cd2 0x1eec490890b18ea 0x3b4210890900ba 0x215c23888b11932))) (q (q (w 0x227401e808b031e 0x176481881d11a6 0x1c60458c9903d9 0x108409f8c6f1625) (w 0x22c0f6866f147e 0x42c469889d007a 0x33c08b888680f7 0x19bc30186c718ea)) (q (w 0x2484485407f8842 0x22c442b807f010b 0x22c038890908e2 0x174469889d007a) (w 0x35e202ec07b0f76 0x1c610481c306b6 0x9bc1ad84fd1355 0x1054181879c80f7)))) (q (q (q (w 0xf3c298852f0556 0x1ec6bc891709b2 0x242c42b87bb05ba 0x3040c480711212) (w 0x22c02e8191007a 0x176045805d02b6 0x88448482cb0721 0x1443278215050a)) (q (w 0x257c0bc88871216 0x42c0ee8a3f0bee 0xd543d2866f005a 0x1740458903007a) (w 0xb7460c882e80e3 0x1e9448580510232 0x63c42b826f007a 0x1c43dd805d0116))) (q (q (w 0x263438e8b7e80f7 0x1dc36184cf0fba 0x3264165807b048e 0x22c0c7805d007a) (w 0x215c04288d280ef 0x1dc48480710f76 0x22c40dc870e80e3 0x14c3a788e11592)) (q (w 0x1c41238bc1110e 0xd5404580771212 0x2074481803d00ba 0x144110405391a6) (w 0x3040c489091216 0xf40298903005a 0x189c621402d80ba 0x2e0c25d8ca11c1a)))))) (q (q (q (q (q (w 0xb2c003824f1752 0x168c1aa8c990d9a 0xb941fd8ba8800f 0x2422029c5a3071a) (w 0x242c42b8921000e 0xb40b087bb0116 0x1e469805d007a 0x1c62d1835503b5)) (q (w 0x2bcc4358a2b1105 0xb42d18071000e 0xf402e87a506aa 0x52c25e8010800f) (w 0xb4410f402d89fa 0x25fa02ec501007b 0x1140fa4071875a 0x1de3258448808b))) (q (q (w 0x103c01f833d068d 0x1484023407b8da2 0x22c2023c0071186 0x395c42b407f88ca) (w 0x1194458803f11c2 0x207402380071186 0x7ec0bf8e22810b 0x33f447640898592)) (q (w 0x23845648b908117 0x2461fa825d007e 0x240c2c788f7013d 0x207401f88e110ae) (w 0x11c10087951186 0x2fe00389090a9a 0x2741fe89b91aed 0x1a5c3b9888718e2)))) (q (q (q (w 0x22c4076874f0122 0x11c156881d08ca 0x61400388c31206 0x21405f82b90f2a) (w 0x27607f8b008123 0x1eec4618df71215 0x27a048c0070122 0x1e5442b881d1592)) (q (w 0xfc47080911802 0x11c47b89090a9a 0x24600388c31206 0x240c023803f0071) (w 0x230c03f881d0122 0x6147234039800e 0x24600388c31216 0x34043158cab11d9))) (q (q (w 0x1a041298dc7045a 0x2384111830d026a 0x15341d583fb0352 0x371404540bf800e) (w 0xeac05f82d105ee 0x1eea045c0070a9a 0x1b344bd808b013a 0xab40238909073e)) (q (w 0x230c4858039010a 0x24440e826f000e 0x347c476408b90ae 0x22c58c81e30b82) (w 0x25ec0d488e1103a 0x1c4618909073e 0xe40238085055a 0x186c3f4829a8117))))) (q (q (q (q (w 0x238434b88870792 0x63c01f80ed0e9e 0x11c156807f1216 0x138415c87950072) (w 0x80c38487530ce6 0x1c461890b103a 0x22c15888f7056e 0x24843dd4091810a)) (q (w 0x215c485808b0122 0x31ac01b822e8123 0x180c0cb86d90c66 0x23843f488ed1bc6) (w 0xa41b4803f01da 0x1fc0c786c710ae 0x1a1c15c87950122 0x21402380390116))) (q (q (w 0x21a01cc0071186 0x1d46f7404781ce 0x26c09c817280ff 0x8940b48165110e) (w 0x1b2419e40858306 0x14dc4cc8bbe810f 0xecc6c6408b94da 0x312048c5310a6e)) (q (w 0x38ec6be8871012a 0x25610683370116 0xe4469809302e9 0xcc01886988137) (w 0x17ac042807d1382 0x221a018c66902fe 0x59464a80d30566 0x3415240338246)))) (q (q (q (w 0x14d40d7804f00fa 0x81401982fb14da 0x48c33480930062 0x3663c8d7d033a) (w 0x127410680950881 0x2384458809b001a 0x22740a28b5708ce 0x242451d87bb033a)) (q (w 0x207401c88d30126 0x1c46188571206 0x27d403786ba801b 0x22142ea808d02ae) (w 0x3b404582fb0606 0xc60ce84c11522 0xce00384671185 0x13e0a480a302c5))) (q (q (w 0x1e5401880331161 0x28ec3dd889d001a 0xe446980931212 0x242c00388c310ae) (w 0xc620582ee801b 0x24c48482b91bb1 0x2702019c03911a6 0x83433483dd016a)) (q (w 0x1fbc47080691b1a 0x97403e8cf90b5e 0x227440e859b0156 0xe446986c9033a) (w 0xf74106406f80c6 0x6744a885350d72 0x12f401840858d92 0x6bc25883768063))))))) (q (q (q (q (q (q (w 0x1fc212803100d2 0x21203ac19d00ea 0x31e44c2807f9c82 0x9740378cf911c2) (w 0x48c03180750ee6 0x240c2cd803301ae 0x28bc3dd819d113a 0xe4469800d103a)) (q (w 0xce00388c310ae 0x1e5426080911521 0x674364803300df 0x3601c88d3001a) (w 0xce45884671139 0x3600388c3001a 0x2d5c470882b0c41 0x1d6339881d0572))) (q (q (w 0x13045488103104d 0x3bc6be80750f2a 0x24c484819d0b5e 0x22c203ac03911a6) (w 0x35dc03a808588ce 0x1c4618a3b0f76 0x234c049890910ae 0x323448440758072)) (q (w 0x22e01c88d30126 0x238463c8d8d00fd 0x1dcc035825d19f2 0x20742cd80071186) (w 0x28bc3dd808b01ae 0x2274481803911a6 0x36343a581ae80d7 0xc60ce803100d2)))) (q (q (q (w 0x674018806b00dd 0x21401c88d30d92 0x1c46180751216 0x344818857113a) (w 0x20472482ea801b 0x1c461819d0da2 0x215c018c03911a6 0xbaa035c00d00d3)) (q (w 0x1b140ce80811b1a 0x1ac485803911a6 0x1c4618033001a 0xce0278b7e801b) (w 0x22c2027c4bf0a99 0x2d5c60688e1036a 0x3401c88d3103a 0x252c484406b9206))) (q (q (w 0xe4006815900d6 0x2422037c7951216 0x1eec51d80758126 0x242c01c88d300de) (w 0x1be42b80071186 0x1bc027806b1211 0xe446980070f2a 0xbec532404f9216)) (q (w 0x542035c0eb1aee 0x704097806b0606 0x1ae0c885310a5e 0xce0758d770065) (w 0x1be41782fb0da9 0xd141a88a3511d9 0xdec19a822080ff 0x4146bb8dc700fe))))) (q (q (q (q (w 0x334c1fc803300de 0x24240358495130e 0x242c006881d0126 0xe446981911206) (w 0x1d4469403390ae 0x184476406b8072 0x186196814d06f6 0x18447085c31c2d)) (q (w 0x207406b8b7f00e6 0xe4469800d0806 0x4ac3278b0680c3 0x1e46e38d770622) (w 0x342d0853f0706 0x1bc4ce88ec80df 0x34201881d065a 0x1be030803911a6))) (q (q (w 0xc24095815f105d 0x18403788e11562 0xcc26c8d7d098a 0x215c0358a3b0f76) (w 0x230c485800d103a 0x234c0c88903000e 0x22c2019c04f0072 0x1e54018804f87a2)) (q (w 0xcc0c381471212 0x242c003803911a6 0x24c469403190ae 0x1a41c940618072) (w 0x6744b786d10a3e 0x34018858d00c2 0x1c485803911a6 0x163446940318066)))) (q (q (q (w 0x7aa030c00d0072 0x103c0308d7d0da2 0x3401c88d30062 0x230c4858df90066) (w 0xcf40274007800e 0x67404986c91212 0x3401c88d310ae 0x261a018c795000e)) (q (w 0x1b2419e895105be 0x131417740338322 0x1b040198d8d0806 0x341b480310322) (w 0xce003803911a6 0x6445738d7b1821 0x1c01986c50062 0x1e01c88d3001a))) (q (q (w 0x3613f8e510505 0x42018c03f11b1 0x72c53682f9148e 0x228401f88e48067) (w 0x13e23b80228073 0x33f2030c90f000d 0x23ba034c26f0192 0xac3c4406b9256)) (q (w 0x12447d406f8f2e 0x8d4462407590a2 0x126024885a80ff 0x112c41b802b1219) (w 0x1b241768c1e810b 0x24541e68a948117 0x9c463408d92e2 0x448788d6804f)))))) (q (q (q (q (q (w 0x16c4244091800e 0x24e27b801080b7 0x256486801b1189 0x26e2d885b50751) (w 0x27615b85d11a45 0x28e6a083af1049 0x2ae3d6801b0f7d 0x2d645b801b11ad)) (q (w 0x23d44f384f10145 0xbfc42c40a38562 0xa340258024817f 0x30e13782d516ce) (w 0x1a062c5fb0671 0x17bc49140c988de 0x33e23b80068197 0x2b411e823b1529))) (q (q (w 0x2b63398007162e 0x281a066c4c90199 0x17e362836300be 0x235a03fc07f116d) (w 0x25403f801b0092 0x239400d88b88093 0x230400d890681a7 0x39e11c88bc81bf)) (q (w 0x5a075cb85087d 0x250c03f84690056 0x3f618d888e81df 0x228446b802f1169) (w 0x9b435541038036 0xbe2082c5fd03a2 0x228208bc31711ba 0x1e2208cc88f0036)))) (q (q (q (w 0x22d208dc7990036 0x12944d241218002 0x1b240c58116825b 0x40c09088b7118e) (w 0x1f1c00841038232 0xdb465380770082 0x6c411940778982 0x48636882f0822f)) (q (w 0x1b82081c1030155 0xbc423412f8b86 0x95c51241359092 0x1bcc1d28a1103ae) (w 0x1c30d85f10b02 0x60403b41398ce6 0x2cbc55e807080ef 0x2344b88d3518b2))) (q (q (w 0x6e4056809d16ce 0x1dc3c640718ce6 0x151c00e408d8f62 0xccc0d285110222) (w 0x2ce422284b7019a 0x3ca04ec6670842 0x1ea056c12b021e 0x2d6c51b407b929e)) (q (w 0x390a079c99d0fe6 0x674084410f874e 0x4f606088588223 0x3e202ac01f00a9) (w 0x1b4401940f98216 0x941404033833a 0x774068402584fe 0x11d444f40d18216))))) (q (q (q (q (w 0x3b4002413f9166 0x3043cb40058842 0xf6c5c341418f16 0x2c741998cd906f6) (w 0x29c070414786aa 0x11d43d540a781da 0xabc09441498f52 0x8407b855f0cf6)) (q (w 0x9bc16e835d051a 0x296a094c0290142 0x164c21088890062 0x43401480070b12) (w 0x1e43d2801c8297 0x5340de8298829b 0x1704114855682a3 0xab44e78153006a))) (q (q (w 0x2bc0ef887b12ca 0xd601480a1148a 0xd400a82cb0351 0x10c0c784ad01ae) (w 0x4142d28ba104e2 0x116c26c801b0052 0xd60038357021a 0xc2c292849103b1)) (q (w 0x47a0a9ca2902de 0x24846d3411f8036 0x44c54e85cd12ee 0x47c01a87b3109e) (w 0x5140c784ad01ae 0x9c42e3817902a6 0x2e8401f802909b2 0x19543248b8707da)))) (q (q (q (w 0xf6c28d848d060a 0x6c03985a50702 0xd5c086845b000e 0x212c63187ae806b) (w 0xa400380b51196 0x5162398846823f 0x43422d84d9133a 0x7bc003802906ae)) (q (w 0x2adc036415386d2 0x7540be80f70366 0x2ac02d88b50fe6 0x9c4021844b02a6) (w 0xd5c086845b09b2 0x7bc003801b0052 0x35c256406d86d2 0x24843c78059031e))) (q (q (w 0x213c09481130b9a 0xd403687b311e2 0x9c4225811f007e 0xd5c086845b09b2) (w 0xd6003801b0052 0x77c16889d510f5 0x2e1c6508015122a 0xe8c316862f0c52)) (q (w 0x3b45ce834306f6 0x2840c784ad01ae 0x171c03980430016 0x43422d84d904e2) (w 0x1c00d802906ae 0x4a43c6406d806a 0xc8462c884d0f62 0x1a20a9c029143a)))))))) (q (q (q (q (w 0x1a601489210252 0x170400a8b371cd1 0x6e45978cbd0df2 0xa4050884d0efe) (w 0x1ec20abc0070036 0x35c0ab87e900d2 0x47c5ff864902a6 0x9c40bc80430896)) (q (w 0x6c0148105006a 0xd5c086845b09b2 0x149c0ec4043800e 0xfb431483050a4a) (w 0xdec1d1830b02da 0xd0c5148c611b1e 0x4140368043173a 0x4c2258029023e))) (q (q (w 0x171c26c80730016 0x6c1ab810d08b6 0x4e30d8035000e 0x4c06987e900b5) (w 0xd400380290896 0x1734036878e8027 0x1ecc478884f0252 0x116c26c82710026)) (q (w 0x6c0148357021a 0x26744264013800e 0x1e3a021c02918b2 0x1ecc42780698252) (w 0x110c06b81e50086 0x2ffc5c386490416 0x2e741ed83210842 0x7bc2d3838106fe)))) (q (q (q (w 0x136413880350026 0x434039835708b6 0xa400d83690016 0x11cc3d54013800e) (w 0xa467e82dd006b 0x514003406d800e 0x1b601f806d007e 0x33f43f482dd0f61)) (q (w 0x1e41a440738052 0xd3c1fd8c6f06f6 0x5401b8649122a 0x11c50285ff143a) (w 0x1c014801b0842 0x1c3d184e7028a 0x199c0238a1c80f3 0x32f42398015108e))) (q (q (w 0x316419080790efe 0x6c0368073109a 0xa2036c0070052 0x1a03cc5f101e6) (w 0x7cc02140f388e6 0x211c023803f0cce 0x139c09c801501e6 0x7bc03c88510f46)) (q (w 0xa400d836900da 0x24044e24043800e 0x16c0be81d50366 0x112c02188ff0156) (w 0x10e00380290036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,1182075622925584638699248678375628351238979588),(2,1031448024156119197),(3,983093),(4,11879620740),(6,262463237560104336745761579014),(7,348491351847953543707536760620923195998343),(8,14631420108),(9,569520125850178607778068496437),(10,76776087740456886243598377),(11,123709286219860),(12,2535563675180659030211035815813151),(13,17114521721),(14,9798992004),(16,2150192929464553828238399742648326),(17,1835104),(18,25389656059914327735590918),(19,117656200806486),(20,40),(21,139102516093015),(22,8449622218285310992597),(23,123709488275657),(24,1035945025773289572),(25,132506252386463),(26,954849990542106654),(27,121510330744989),(28,1144031411797000264),(29,52),(30,569519521387264297964976390207),(31,15369674953),(32,117112150016204),(33,4665486583811129121328014251794485),(34,1182081067277241019581773539451451132839346180),(35,14295408774),(36,567521730890563670),(37,34088551882759),(38,77078356016770753403199529),(39,15033376841),(40,9372026980363983839433),(41,74357830277391298296619206),(42,14647313809563399217175),(43,42207532678107937508605282399768707209),(44,307041168417064135518071259156),(45,69277353426998),(46,569520428081629008936857419839),(47,77077913371533560996610248),(48,116561655111733),(50,2271892350333113437651434163478557),(51,557137699674391536141433643068),(52,4665340484519447187092179075375135),(53,1035945570361876582),(55,7896165816038547464220),(56,172884213855163228176179921547977982025758),(57,8412426936178581102645),(58,15100510315),(59,8301994210401518330004),(60,64984448786244979776741429),(61,5111763977345156036496301868449822),(63,117656066457686),(64,1085491219550281888),(65,2810193379723573072309813125991004334438391849),(66,1143983582907146327),(67,1148541614333436064),(68,633901773675301922483006079135),(69,140203706294431),(70,564568667850705008541019914268),(71,66196547653035009932132484),(72,1008922878186340405),(73,1013432526134952140),(74,1134976383652405334),(75,562980193548214313),(76,74357424376964631934189702),(77,1026879545892315177),(78,76472491149955874713493652),(79,262474724126444744934194225181),(80,67),(81,21104029996758301588672574264929673244),(82,1085491219684466847),(83,66499000712087773631455364),(84,64379912089461370216947753),(85,711638018477965342),(86,549710363109187390622689001606),(87,68723436593172),(88,1393950400650893811371717242802259910490996742),(89,64379912048927321551708201),(90,1008875593884500054),(91,954873082635296796),(92,76473450389647207464935574),(93,76473782422044333184573493),(94,1134992872098414645),(95,117656066662454),(96,16980386007),(97,314474552009668293987433414677),(98,4549524904714102296482374479184203076480811052),(99,604179122219355581139994992693),(100,5839069237),(101,77380144830940817917583471),(102,139103053717710),(103,6510157877),(104,1108003719524982943),(105,1026889992394014806),(109,4888630203472004089535809576149033),(111,1080933187922559062),(112,1098998719897116820),(115,117656066662507),(116,66498779107938667360051345),(117,604181237950603166709025513513),(119,1139528361791397984),(120,981901830580838533),(124,8265109701963415289909),(125,14647106643980540108804),(126,9335016381576574042184),(128,391843407506776071),(129,38085627862319505580032030),(132,1085491219684565152),(135,5071159541033579993124540886704262),(136,132506252402901),(137,69825498406943),(138,8302003219252859027591),(139,4564091871186247845938433579262102),(140,900789202827526216),(141,702630819223224348),(142,69521647045730571097808924),(143,8486511167090786484277),(144,1085491219684565151),(147,1416251145350842234205020179713939033307627524),(148,38387305950912704095182877),(150,123315045764145496264917058),(151,4686036006804832821277),(152,7748474770410060284051),(153,42041257451983505357324370221982711955),(154,1013420422849003574),(156,38388006967747942606610463),(157,9372031483413855314121),(158,123709487546422),(159,1135023667752697977),(160,968359690113908764),(161,77380329266848660167319708),(162,116556353511478),(163,5152304035333453091117766265602181),(164,954873082769514526),(165,968391026933571637),(166,1040449724912574598),(167,9076811512392449597590),(168,8560329705424642711686),(170,67405731857672160349945996),(173,132506252402845),(179,4612140912229879193629),(184,125908511531141),(190,2150192940648261366820086462357535),(191,12819202207),(201,1031441426414805140),(202,16174760113),(204,1026937823028871196),(207,1085494519158989007),(208,218259904036963),(209,1013427578130604118),(213,626471413208867509385662349471),(223,454892702778236933),(224,123709689569481),(225,8523409192930679971997),(226,1040453574142902404),(227,9445881516150522241184),(228,1040455223410835663),(238,118211393167519),(240,117661972242486),(245,9445746390018416697501),(247,16107044936),(255,68010305569533958764396599),(256,1139527817203277981),(259,1135017065582633057),(260,123709488152735),(263,8301994195558983770256),(265,8523427206779434082451),(266,116011966808201),(267,139104396026033),(269,9372081013109386100820),(271,569519521387264314457717989526),(275,1108009218089869462),(278,76473782561672966144917711),(280,995364245313331229),(287,109959283744822),(288,633902075796035834801705967775),(289,8191322753158381486225),(292,968384434159108228),(294,1031441976707194977),(295,9445872508951670333652),(298,1135024217575620708),(300,1135024212408041544),(301,5132058769976531489444191649652886),(312,17046528094),(313,549493036447866899),(314,571990141984759834),(316,1148541615004549206),(318,8302039252440206442526),(325,9371657643955873103900),(329,9445881516150522290382),(333,110621398517234025747955790),(334,2576145825548438615441329004773407),(341,1013422626704695429),(349,1135017065582633047),(355,77380661375804778315612350),(373,1153054010859307221),(386,628947897159989211547749826710),(391,11049004890157140067525744064880060684137241047310402702393388),(392,9003056068993060733060),(393,633902075796053850299794325710),(396,1004420928095117408),(399,9445881516150522372309),(404,97927603624288729399074820),(408,117104699834422),(415,77379997225455333127299232),(416,10671546500),(417,1026937276964839556),(422,1080973868913197153),(430,247725470047789063),(438,1013427027905683604),(442,74357535124984168784773257),(459,64379912125495115038236713),(461,5829873757559269531678),(462,1040453574143418518),(465,968387732828618887),(482,138554371768461),(487,1080990919061856388),(488,562996686356914205),(503,65799361937179488204363274760380432425),(518,33853944789819433645621292),(554,64379912066943372080095273),(557,122060220711062),(565,544994385696464934),(579,67103537435885281555505302),(589,2535563671855448907461402672087084),(598,968384431541878919),(637,8855477605105967636676),(659,1153060609405583580),(661,71335183677961896652873934),(679,1144024264971591777),(682,64685390333463130842521653),(685,604184865318429932429323190405),(687,21103644531929143198848045331077283846),(702,8892371093253386739845),(710,132506252460233),(727,123709353992325),(734,37480611392548597035008028),(735,1382790499314140931340552006288776257144504326),(739,1144037465621373086),(742,571987392802971689),(746,544758000333995134207485255828),(827,1139536064412590180),(843,66196547783641049131622548),(884,3252501),(889,572025879736934462),(895,1769972931565568044),(896,37783101295547711215804457),(897,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(909,1013427027905249413),(910,127008023134343),(911,3252549),(915,138552828133500),(918,1139543212379906212),(922,9445872508950864896200),(935,117111747322013),(942,117661166936161),(978,127008023060627),(992,1035953266741813289),(1002,454893802491289620),(1012,463926290647785513),(1017,463901001746030614),(1019,454892702778335252),(1025,1040449725718405255),(1041,1139542655241158743),(1043,1153045214564884637),(1050,671105067646361629),(1051,1144031967324389497),(1052,963886878959804444),(1053,8043744303019680432249),(1055,170161456479584663999728471862468642512942),(1065,9335137994716411928752),(1077,1085494518890438791),(1078,7268503610982702424105),(1081,1026930674324283433),(1090,68010194853064910488985750),(1093,1085493419378811013),(1119,468400752277233669),(1159,116561655308385),(1160,123159664599094),(1161,123159665344633),(1163,572025878461472799),(1166,121504558719084),(1168,572025878662799391),(1171,382838957366747165),(1172,572008833413799958),(1175,34088551882774),(1176,391847256133115935),(1180,954846142989500446),(1181,1013428127551529110),(1184,64683361092535831526817847),(1191,10805313566),(1193,140202833838239),(1199,1040449725517078678),(1200,1108009217821393055),(1207,132506252435657),(1210,9445818456959310438560),(1211,30240126828564),(1219,1080987620459790493),(1221,1044947826982305928),(1224,9076766473647195152519),(1226,116559037857876),(1228,1153045214430617760),(1238,1040445326731427912),(1245,959379983817744517),(1250,32989040255012),(1254,34088551882790),(1255,69827377856604),(1258,1153025970023956541),(1259,1080989263283986486),(1265,1085491219550249117),(1270,30240126844950),(1272,8855148793948214386743),(1282,139102516822173),(1285,1144032512986611838),(1292,2535563662182935433296210846433284),(1293,8302025743298712887456),(1294,1098996520874180756),(1295,118211393142943),(1297,9445818464106941358256),(1309,572025877991710751),(1311,1108005919286091926),(1314,69827377872990),(1318,1139542661952872654),(1321,8302030245798761529416),(1324,1153045214095057055),(1325,1035937873579024425),(1328,9445872513900143747260),(1338,1080989263015518249),(1339,1153045214564819104),(1347,8855391997672062066729),(1348,572004985123282975),(1352,123709353918621),(1353,905311496569012357),(1354,69827377872958),(1356,1080973869852729385),(1360,116561655308375),(1373,1144031413340717084),(1388,572017632325591071),(1401,1040455223679312073),(1403,62129588469840),(1405,7932996253789706584092),(1407,999917328266420359),(1412,8389484636),(1426,9297870651718048931895),(1437,8523702366),(1439,1071983720276877513),(1448,1040449725718405270),(1452,262463237633904823839481896966),(1455,1022374296796299300),(1461,981902380337037398),(1465,170161456337575601869779096912309474443270),(1475,9371954918371362455710),(1477,122408425186410819356295234),(1484,1040453574143320214),(1510,9445746389468392456351),(1517,633894821650777291323883446432),(1520,609136323133309965396133789758),(1535,1108003720128938134),(1537,1098999269787607236),(1553,4612194982366663966756),(1564,1013431976714305617),(1567,9076870067984168173734),(1573,8302034745000006516893),(1577,8781690632659889864870),(1580,463926291520200745),(1591,1108003719927685270),(1592,905310946343420049),(1593,1098995421161300116),(1596,1031448024021835924),(1605,8486484173537817460935),(1606,562980193548083220),(1608,69218862368687170989236274),(1611,1139528917520589001),(1612,139102651064477),(1622,140752589668560),(1623,68725181423645),(1630,572025878662783005),(1642,117661972889721),(1662,463904850171043881),(1675,10805313564),(1690,572024229798355023),(1696,68726724976693),(1699,572025879736934494),(1701,103913848496181),(1713,5192928284126082183797983338430668),(1732,9445746396066402181280),(1821,1031444175731146949),(1835,454896551404675113),(1838,139102919499972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x48c10c806303f1 0x744e280e50b7a 0x3dc0c78a930abe 0x24a43c7804b01ea) (w 0x248409482dd0b9a 0x213c47384e70226 0x4c02187b311e2 0x6c22580a1023e)) (q (w 0xd0a009c0070052 0x171c1f383a3167e 0x43440181c5060a 0x2e1aa866f0016) (w 0x1ec42b981b916bd 0x24bc4f682dd039a 0xc14190833501ea 0xa42d1805306fe))) (q (q (w 0x740a383550cde 0x6c005814d0f4a 0x30fc4af4043800e 0x27342f780f5039a) (w 0x139c16e8ad91252 0x1c01a83550cde 0x2e6426c829c806b 0x1ebc07c81b905ba)) (q (w 0x7bc02880351192 0xa41b480a10086 0x5343d2801d028e 0xd6003801b0016) (w 0xd4021c1451095 0x5343d2801d028e 0x1c00d80130016 0x22d423988d6806b)))) (q (q (q (w 0x53400e8147006a 0x6c00987a50016 0x8c41454013800e 0x163436884d912ea) (w 0x674003801b02b6 0x194c08740358026 0x24ec0a781150492 0x3d4625845b1526)) (q (w 0x245c3c7892f09b2 0x1ecc473812905ba 0xd40f7819d00f2 0x1c00d80150ce6) (w 0xda400980c10052 0x1e8c09c884e80a7 0xd40f7805310a2 0x6c00a83690ce6))) (q (q (w 0x4c0608029000e 0x23c400c805a80a7 0x5402988ff0156 0x1c014801b0896) (w 0x7fa00cc0130182 0x1e942c6886b0afa 0x2f82029caf30382 0x2e644af84d90cbe)) (q (w 0x273449781cd01ea 0x1ef2031c3550cde 0x18c16e87b10e02 0x7bc02884fb0642) (w 0xa400d836900a6 0x2bcc0e080c1000e 0x21b2031c0130032 0x14427d884d13ae))))) (q (q (q (q (w 0x18c09e8673006a 0x70400380290036 0xd6009801915e6 0x13ec06983210e01) (w 0x16c02981ef00a2 0x2bcc0e080350092 0xa400985210032 0xda4003801b0896)) (q (w 0xb7406d88a88027 0x213c3d988f10062 0x7bc2c485930036 0x1c01480130b32) (w 0x11cc453401986d2 0xcd401ac8c90063 0x740a6814706fe 0x643d283550016))) (q (q (w 0x4c2c985790036 0x542005c0070052 0x13f419f831310d6 0x6742c686d1081e) (w 0x15e42cc81ef0016 0x1c00d80290026 0x31c4047400b86d2 0x1d3c4dd80ed0022)) (q (w 0x1fdc05d82548027 0x194c28580d70022 0xa44c88aff095a 0x9bc00581dd030a) (w 0x1fa447140198842 0x272028c02911de 0x640238051192e 0x47200cc03f0016)))) (q (q (q (w 0xfc0098019197a 0x2c0ee810b0052 0x59409b801c8027 0x1954285855b15fe) (w 0xb4406880110c92 0x14467e813b0b4a 0x1c00d802911de 0x2c0ee81850216)) (q (w 0x149c28584868033 0x176412080d10022 0x1c00d813b0b4a 0x2c0c281dd0216) (w 0x1fa401840518d9a 0x22a2018c029000e 0x144018805388e6 0xbec1204051800e))) (q (q (w 0x2bfc00e813702ca 0x192432a850b0ab6 0x4ec2d280d10022 0x61408580070036) (w 0x229a031c00b03ba 0x1c01484730fee 0xf040aa406d84de 0x288c31a8303078a)) (q (w 0x441ba85ef080a 0x13642858659148a 0x4c405680d5032a 0x2a4c00e84290256) (w 0x12b4638806303ba 0x2c08581850246 0x23c018878e811f 0x6465e806d01ae)))))) (q (q (q (q (q (w 0x66031801300a2 0x211c72e8c970021 0x2c0ee800708e6 0xc403888588063) (w 0x21344278c590642 0x2c0ac80a10032 0xa4031809b0c36 0x232c3f488c88033)) (q (w 0xa403180191096 0x232c00980528033 0xda40f7800700f2 0x293433380ea8027) (w 0xda401484210662 0x21640a2800b03ba 0x2b400e4031800e 0x13645498aff0486))) (q (q (w 0xc465e8d470efe 0x7bc009884f1096 0x61408583690032 0x11cc45a40138016) (w 0x16c3f480d3007e 0x112c00988d711e2 0x4e003801b0052 0x2d4401487d50069)) (q (w 0x61409180d7000e 0x257c10a898b0b42 0x3441aa87a50216 0x2d44021800b0cde) (w 0x1c005810b0026 0x6628081168027 0x23bc4548caf0f1d 0x40c1e8811a8063)))) (q (q (q (w 0xda422580790092 0xd6003800b02b2 0x1dfc09e8caf0269 0x7bc00c8031006a) (w 0x82401780a506aa 0x112c00985210182 0x2c0c2810b06d2 0x7bc03187c08027)) (q (w 0xda400380290b32 0x34410a898a8033 0x19bc3d2835512be 0x2c08585790032) (w 0x4cc530400b8026 0x26400e86530cb2 0x3d40078171008e 0x6c01487f300e6))) (q (q (w 0x108450280c1000e 0x3e00586cd0e6a 0x3c3d988e700d1 0x182007c421140a) (w 0x47c00780138016 0x6c22580150182 0x13a007c0070052 0x33f4168821f0a02)) (q (w 0xa4003889f11de 0x660c2810b0016 0x6142218d4b0111 0x8b2017c6670d9a) (w 0x87c329817f0bc2 0x287c2888c6f1916 0x1cd401784c9019a 0x108400c86cd0cce))))) (q (q (q (q (w 0x660c2810b0016 0x23bc46a805d19f9 0x42c005802900c2 0x2754493402f830a) (w 0x23244528141042e 0x1fa416880b90026 0x3040c2810b19fa 0xa400c802f0d9a)) (q (w 0xd403088ca806b 0x2c00c802f0182 0x6cc5ac400f801e 0x2ac1ae817d05b2) (w 0x33f464c811b0032 0x124478809500c2 0x112c050800f11fe 0x1c014801b0016))) (q (q (w 0x13c3d4400f84de 0x1c00585211242 0x64088811e8033 0x1eaa017c00f0896) (w 0xc467e82dd0736 0x112c009811f02b6 0xbc00786870052 0x273c1d0840c805f)) (q (w 0x1444285812d0022 0xb4416a821f0e12 0x33f43f48d3508d6 0x25c00580a103aa) (w 0x19cc01485cd000e 0x225201ac1850216 0x2c2908035009e 0x103448e4043800e)))) (q (q (q (w 0x38ec1d08669087e 0x144428583191192 0xb4416a821f0a02 0x25c0058cfd0fd2) (w 0x61408580290b9a 0x232a028c0430842 0x186c02180510242 0x22941d080c48087)) (q (w 0x13642808319148a 0xb4416a821f0e12 0x75467e87e908d6 0x1c04b800b0142) (w 0x61408580290b9a 0x232c0ad803080a7 0x186c021801300a6 0xbe007802f0d0e))) (q (q (w 0x324450e82b91575 0x142c0488e3b0cd2 0x6c10f85010a22 0xc60c2800b000e) (w 0x2ac07a82d101a6 0x5f43f98cfd0fd2 0x25c01788ff11e2 0xa400d844b001e)) (q (w 0x27c2007c26f000e 0xbe0148cfd00f2 0x326401780690f65 0x30408f8013069a) (w 0x6c005844b002a 0x5600780070052 0x18426483371805 0x144428588d10022))))))) (q (q (q (q (q (q (w 0x241410f86650182 0x1fa403c82d111be 0x42c014800b19fa 0x3040274043830a) (w 0x54021889511de 0x5600780070016 0x286c45480a70021 0x125424d83a1003e)) (q (w 0x273c6a0883f1432 0x3dc22d80b116e6 0x136427884eb01ea 0x1e3c4e6892f023e) (w 0x248448b835d1a2e 0x239c475812905ba 0x112c050802f0f66 0x1734007826f0016))) (q (q (w 0x543398029012e 0xd40288052805f 0x14027403580f2 0x19a406382b90f1e) (w 0xa421080a911b2 0x160058895000e 0x23ac00284751151 0x19cc0178035112a)) (q (w 0x3c003800b002a 0x25c23b8048800b 0x228447f844b02fa 0xa400580070036) (w 0x87c229825a802b 0x25403086650356 0x2c003844b0092 0x540558031030a)))) (q (q (q (w 0x1fa407a82d101a6 0x1447887f319fa 0x6c225826f001e 0x13a002c0070052) (w 0x3e4228007027a 0x8fa00ac0050016 0x14017c0070016 0xc4088884a8063)) (q (w 0x216c00a813910aa 0x21443d180070036 0x1dfa01ac005109e 0x4c657884b02b6) (w 0x215401a8043908e 0x216c3d180150272 0x213c42880070036 0x1bcc42a4035800a))) (q (q (w 0x2f6c10f86d105a2 0xc442582090a02 0x1c00d885b0016 0x6140858005109e) (w 0x1bca018c015006a 0x212c42a8501007a 0x5401880130086 0x1c00d885b0016)) (q (w 0x6140858005109e 0x15c0914005806a 0x11c3378c6f073a 0x1dd200ac4210e3a) (w 0x1ec464c803180ca 0xb740b887b50f7a 0x3d4083892f003a 0x1e5a01ac0290142))))) (q (q (q (q (w 0x110c33387bd0252 0x13645c3818f04e2 0x2c637839d002a 0x11c33780070036) (w 0x5600284210e3a 0x32640dc80210ee9 0x5c41a687bd0f62 0x7430d82dd03a6)) (q (w 0x41c01a892f13da 0x2c050801501ea 0x14210871d0052 0x199c10340358a42) (w 0x28fc637801118e6 0x1c00580350216 0x108438e80470cde 0x6c005854f000a))) (q (q (w 0x642a74035800e 0x1c00d80350016 0x74074807c8033 0x2bea01bc0f1006e) (w 0x34a01eccbd019e 0xdc01e811b02ce 0x48c0088c730cd2 0x61451f8c6f17fe)) (q (w 0x112c01a80190216 0x158400380290016 0x108438e80470cde 0x20c0a04019800a) (w 0x1c6c25e812900fa 0x1d400881230f7a 0x5427b819d0182 0xa40058c6f073a)))) (q (q (q (w 0x108438e80470cde 0x112c0038049000a 0x30459240158032 0x5407a80f9125e) (w 0x64003844b0092 0x2041cb87b8802b 0x89c01680110f62 0x136448b894f0f5e)) (q (w 0x1c0148c6f073a 0x6421080050cde 0x1b443dc4035802a 0x1ec400883971b12) (w 0x72416e81710b5e 0x3e4497801d033a 0xa401a80f5020e 0x14210871d000e))) (q (q (w 0x241a01ac0150032 0x440698081072e 0xa41ce8227005a 0x19bc003801b0896) (w 0xb621081c9033a 0xe5c6c486d101bd 0x5c42d780d30022 0x6740e4802d1416)) (q (w 0xa400a8035016a 0x14003801b0896 0x232200ac0190842 0x199c33488d502ce) (w 0x4401b8c730f16 0x28fc4b08c6f0246 0x6400a810b030a 0x2c210871d008e)))))) (q (q (q (q (q (w 0x56002866f0052 0x24bc07b85bf0049 0xd74490811300b2 0x1734137812905ba) (w 0xd6c50f40198052 0x4e00a8012804b 0x1c01180c1027d 0x1b440a1402d8016)) (q (w 0xde4c381c2806b 0xb600980150059 0x22bc094815b016d 0x1c00d88b51156) (w 0x56c0f7403d8016 0xf46578475016e 0x8c00580070292 0xf600a8013005a))) (q (q (w 0x24bc1e7805507dd 0x136427884eb0146 0x1eac10d812905ba 0x28445a88ab111a) (w 0x1a1c00280290016 0x6c00a8013005a 0x12601e861b000e 0x89c15589ad0021)) (q (w 0x3d42f783cf18a6 0x24bc54a84d9039a 0x46416e8917139a 0x112c0a480b708ea) (w 0x8c002866f0016 0xf430d80150026 0x1c0168049195e 0x22bc0ad8034807b)))) (q (q (q (w 0x940084035914a 0x126085866f147e 0x1e4a027c0130045 0x12453b86d1006e) (w 0x32bc0278501004a 0x54002866f006a 0xf40c2802d0026 0x49413a8702806b)) (q (w 0x4bc15c81650342 0x2964323878705f6 0x940248419006e 0x9f42e6867312c2) (w 0xa445a88ab114a 0x1584003801b0896 0x42c0ac826f0cde 0x2da00dc61b030a))) (q (q (w 0x32bc0278025006e 0xf401a861b0036 0x54009802d012e 0x1400380290016) (w 0x3e005800f0027 0x10a00ac013005d 0x67400780130212 0x31e404983ce8037)) (q (w 0x724426804702e2 0xa421080a90e3a 0x6c42a800f000a 0x11d442340058026) (w 0x1c00a884b000a 0x160058013108a 0x176412787350a55 0x3e0cf853f0d9a))))) (q (q (q (q (w 0x7418882131c75 0x15e40a581710cd2 0x2a64439819f0a7e 0xa4003800514b6) (w 0x243c44840138016 0x227c1e8878502b6 0x2a6452d8873001e 0x2c009888d0af2)) (q (w 0x1c01480050b3a 0x2c002859d108a 0x1ef2002c0070052 0x1400387ad0056) (w 0x39c21680188017 0x1a007c007000a 0x134463401388da 0x3c00988c5002b))) (q (q (w 0x3e0038029000a 0x12c0e9804513d9 0x6fc00682b501b2 0x1e240dc8e570faa) (w 0x28401f82010cee 0x9bc00280070052 0x173400988c50eba 0x1c00280e70052)) (q (w 0x2312006c00f0016 0x3e002800708da 0x34007802b0029 0x1c00280bf0052) (w 0x3b403b82ba801b 0x3e003800500de 0x3c04f846f04b1 0x8c0738a890016)))) (q (q (q (w 0xa4002807f01de 0x21c15d400b800e 0x2c0428007033a 0x34011807f01de) (w 0x2e0038005017e 0x14003824d1171 0x1c1cb8028801b 0x144908027001a)) (q (w 0x3e06180ae801b 0x2e2c5b583c90535 0x115415685cf0d2e 0x22e43f48e57072e) (w 0x1554050803f0e9e 0x1d3438387890ce6 0x10b465e800f0dfe 0x25c00288bd0b9a))) (q (q (w 0x1c3ae80070052 0x56002800d0f5a 0xa401f80a91171 0x9c3ae8019800a) (w 0x343d68185002a 0x1ec2006c007000a 0x3200ac7a9007e 0x278c3c4400d8026)) (q (w 0x6445c88c100ca 0x8c01480a1007e 0x4e00288bd001a 0xbac01984d91281) (w 0x1eb200cc0050da2 0x5f407a82d1110a 0xc3c02087f319fa 0x64c54884c10baa)))))))) (q (q (q (q (q (q (w 0xab415c88b90f12 0x6446080670152 0x25c13785cd0ce6 0x22f40068023033a) (w 0x223c00380290aaa 0x209a00cc0050026 0x22e408d819304f2 0x1b2403380a90572)) (q (w 0x223c00c88c7004e 0x1c01485550026 0x4e002800d0046 0x1ea400a89e30061) (w 0xa405081ef0066 0x2a24006802308de 0x23ca00cc0070026 0x8c00c87b50066))) (q (q (w 0x660098a89001a 0x6e01f81990119 0x444cc82fb1109 0x64c19d80e10682) (w 0x3b454884c10cd2 0x67400d87851126 0x374093401b802a 0x284646802101b2)) (q (w 0x76014826f0202 0x2a2400e846f0035 0x8c01480070152 0x125426c8c388037) (w 0x6c5848b3b15ee 0x34011819d0032 0xc7c01c40198026 0x6e0f786d105d6)))) (q (q (q (w 0x8600580c90025 0x83c3c280870f31 0xc34135826904ca 0x1b4472b8065055a) (w 0xb4401081ef0036 0x67401480a11262 0x64009800d0046 0x71c149401b8016)) (q (w 0x1b4401987bf0043 0xf740084025833a 0x1b2425e84b1195a 0x241c4a985070116) (w 0x82008c0250f72 0x6c47f88f30d92 0x34011819d0022 0x64a008c00b0032))) (q (q (w 0x20d43c2401b81da 0x2254163801b18f2 0xe436480871126 0xb443f980c9033a) (w 0x64009893101fe 0xa400880a90c36 0x6e005800d0046 0x21c52983dd1959)) (q (w 0x254c283808b0d92 0x11bc0ce80150072 0x2a400c80130036 0x3401180290022) (w 0x1a006c00b000e 0x46002800d1222 0xcc44f180bd0165 0xa400880c9108a))))) (q (q (q (q (w 0x14424800b0d0e 0xcc2008c00d10aa 0x212400880a908de 0xa4002800b001a) (w 0x14489400b800e 0x1fa006c0070016 0x3bc3934011800a 0x1c005800d0a42)) (q (w 0x68c0064013800a 0x6600280070016 0x136441d80cb1489 0x25bc2c68bcd0b4a) (w 0x1c0008837111a 0x32400dc6d1000a 0x2a243d588af114e 0x78400c8469132a))) (q (q (w 0x14840098001106e 0x1c0058005001a 0x2f340f5883a8027 0x1c550896f081e) (w 0x19441c86d1000a 0x22bc3d589950026 0x642348a891156 0x2840068521106e)) (q (w 0x2c0f080010052 0x682009c007000a 0x8607d82730fe6 0xa405081b70006) (w 0x2a1a001c70304de 0x7c45f893918e2 0x4c23487ab0c36 0x78401480191512)))) (q (q (q (w 0x1c0028001106e 0x38a00fc0d70016 0xc4bb801f0042 0x1c0c37486730142) (w 0x22ac00b8097001e 0x20dc2e6801908d2 0x2c0f08001001a 0xe0038029000a)) (q (w 0x1f54611801f0651 0x1c0c38f80030372 0x25c45585cd001e 0x4c23480170ce6) (w 0x3441b802903c2 0x2a8423780050002 0xe0058019000e 0x441b809f0039))) (q (q (w 0x6423480171156 0x2c0f08013001a 0xc0038029000a 0x3f401f86768007) (w 0xc2c9859d000a 0x2e2168029000e 0x14447803f1171 0x1c00185930b3a)) (q (w 0x1c236800d8052 0x28ec0198014801f 0x2a6452d805f0072 0x16740058259007e) (w 0xa400380030b26 0x140078023001a 0x563628d628027 0x5401c8a3b00f5)))))) (q (q (q (w 0x21ac207804706da 0x4c53a88730f82 0x167400582590af2 0xa400380030b26) (w 0x140078023001a 0xc2c9859d0662 0x244a005c029000e 0x1c002800b0a42)) (q (w 0x1cb40048852801b 0x8c00888231116 0x14393806b001a 0x1c00185890b32) (w 0x1eaa004c00b0052 0x11a451d819d0036 0x78441b81a303de 0x14004800d0046))) (q (w 0xa400185990b3a 0x6003800b0002 0x14003800b19a9 0x229c23488b88013) (w 0xa400185930002 0x2400280070016 0x76 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h92 h96 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),Z2046,Z2830⟩,⟨⟨Z284,(R Z4097 u124 124),Z284,Z284⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,(R u96 (R u92 Z1644 92) 96),Z2415,Z3519⟩,⟨Z807,(R Z1869 u108 108),Z2652,Z3947⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4033 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u121 Z2093 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z343,Z4113,Z343,Z343⟩,(R u85 Z1475 85),Z2341,Z3208⟩,⟨(R u92 (R u76 Z605 76) 92),Z1712,Z2435,Z3637⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2676,(R Z3964 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4051 u91 91),Z87,Z87⟩,(R u85 Z1157 85),(R Z2165 u108 108),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z4129,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1529 96),Z2368,Z3293⟩,⟨(R Z669 u69 69),Z1762,Z2537,Z3769⟩,⟨Z906,(R u101 Z1939 101),Z2753,(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R Z1206 u32 32),(R Z2221 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z479,(R Z4145 u124 124),Z479,Z479⟩,(R Z1574 u32 32),Z2388,Z3328⟩,⟨Z771,Z1811,Z2594,(R Z3901 u90 90)⟩,⟨Z981,(R u101 Z1995 101),Z2794,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4021 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),Z2051,Z2840⟩,⟨⟨Z290,Z4101,Z290,Z290⟩,Z1352,(R u101 Z2313 101),Z3167⟩,⟨⟨(R u76 Z543 76),(R Z4165 u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 (R u92 Z1650 92) 96),Z2420,Z3525⟩,⟨(R u96 Z811 96),(R u37 Z1878 37),Z2656,Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4038 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u121 Z2106 121),Z2897⟩,⟨⟨(R Z352 u69 69),Z4117,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1493 85),Z2346,Z3225⟩,⟨Z621,Z1734,Z2475,Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1909 37),(R (R Z2697 u84 84) u124 124),Z3969⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4055 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R Z2169 u108 108),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1541 96),Z2372,(R u96 Z3300 96)⟩,⟨Z704,Z1782,(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨(R Z932 u84 84),Z1958,Z2767,(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z153,Z4085,Z153,Z153⟩,(R u96 Z1223 96),(R u44 Z2226 44),(R u121 Z2980 121)⟩,⟨⟨Z492,Z4149,Z492,Z492⟩,(R u96 Z1587 96),Z2394,Z3415⟩,⟨Z775,Z1818,(R (R Z2618 u59 59) u179 179),Z3908⟩,⟨(R Z988 u91 91),(R u101 Z1999 101),Z2802,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),Z2055,Z2850⟩,⟨⟨(R Z297 u69 69),Z4105,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2322 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z556,(R u37 (R u1 Z1666 1) 37),Z2426,Z3602⟩,⟨(R u76 Z816 76),(R u101 Z1891 101),Z2661,Z3956⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u44 Z2132 44),Z2906⟩,⟨⟨Z400,(R Z4121 u124 124),Z400,Z400⟩,Z1507,Z2356,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z650,Z1752,(R Z2484 u108 108),Z3663⟩,⟨Z883,(R u37 Z1915 37),(R u37 (R u21 Z2710 21) 37),Z3973⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4059 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R (R Z2196 u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1553,Z2376,(R u96 Z3310 96)⟩,⟨Z720,Z1797,Z2583,Z3823⟩,⟨Z943,(R u37 Z1969 37),Z2771,Z3991⟩⟩,⟨⟨⟨Z174,Z4089,Z174,Z174⟩,(R u57 Z1242 57),(R u44 Z2234 44),Z3105⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,Z1599,Z2402,Z3470⟩,⟨Z781,Z1850,Z2643,Z3913⟩,⟨(R (R Z1010 u28 28) u148 148),Z2028,Z2811,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),Z2064,Z2858⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,(R u21 Z1456 21),Z2332,Z3204⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 (R u65 Z1692 65) 101),Z2431,Z3610⟩,⟨(R u96 (R u76 Z820 76) 96),(R u101 Z1896 101),Z2665,Z3960⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z2150,Z2910⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1519,Z2362,Z3261⟩,⟨Z660,Z1756,Z2488,Z3690⟩,⟨Z898,(R u101 Z1935 101),(R u101 (R u85 Z2736 85) 101),Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4063 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,(R Z2217 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z465,Z4141,Z465,Z465⟩,Z1570,Z2382,Z3322⟩,⟨Z724,Z1801,Z2590,Z3868⟩,⟨Z954,(R u101 Z1985 101),Z2790,Z3995⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4093,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1280 121),Z2276,(R u57 Z3117 57)⟩,⟨⟨Z525,(R Z4157 u124 124),Z525,Z525⟩,(R u96 (R u92 Z1638 92) 96),Z2411,Z3500⟩,⟨(R (R Z800 u12 12) u32 32),(R Z1865 u108 108),Z2647,Z3942⟩,⟨(R (R Z1015 u28 28) u148 148),Z2042,Z2815,(R Z4012 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4017 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1061 85),Z2048,Z2837⟩,⟨⟨Z285,(R Z4098 u124 124),Z285,Z285⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),(R u121 Z3143 121)⟩,⟨⟨(R Z534 u12 12),(R Z4162 u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 (R u92 Z1645 92) 96),Z2416,Z3521⟩,⟨(R u76 Z808 76),(R Z1870 u108 108),Z2653,Z3948⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4034 u90 90) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1103 85),(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z344,Z4114,Z344,Z344⟩,(R u85 Z1481 85),Z2342,Z3209⟩,⟨(R (R u76 Z613 76) u108 108),Z1724,Z2437,Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z2679,(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4052 u91 91),Z88,Z88⟩,(R u85 Z1159 85),(R Z2166 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z420 1),(R Z4130 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1530 96),Z2369,(R u96 Z3294 96)⟩,⟨(R Z670 u69 69),Z1763,Z2541,Z3773⟩,⟨Z928,(R u101 Z1940 101),Z2764,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u96 Z1216 96),Z2222,(R u121 Z2945 121)⟩,⟨⟨(R Z481 u12 12),Z4146,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1577 u32 32),Z2389,Z3351⟩,⟨Z772,Z1813,Z2607,(R Z3902 u91 91)⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1996 101),Z2795,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),Z2052,Z2841⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3178⟩,⟨⟨(R u76 Z545 76),(R Z4166 u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 (R u92 Z1651 92) 96),Z2421,Z3545⟩,⟨(R u96 Z813 96),(R u37 (R Z1888 u5 5) 37),Z2657,Z3952⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4039 u90 90),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1109 85),(R u121 Z2109 121),Z2898⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,Z1496,Z2348,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z645,Z1749,Z2476,Z3649⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R (R Z2698 u84 84) u124 124),Z3970⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4056 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),Z2170,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1542 96),Z2373,Z3304⟩,⟨Z705,Z1785,(R (R Z2565 u58 58) u178 178),Z3817⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1959 37),Z2768,(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,(R u96 Z1228 96),(R u44 Z2228 44),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z496 76),Z4150,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u96 Z1588 96),Z2398,Z3417⟩,⟨Z776,(R Z1841 u164 164),(R (R Z2619 u59 59) u179 179),Z3909⟩,⟨Z990,(R u101 Z2000 101),Z2803,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2056,Z2853⟩,⟨⟨(R Z298 u69 69),Z4106,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1367 u59 59) u155 155),Z2325,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z564 u91 91),(R u37 (R u1 Z1672 1) 37),Z2427,Z3604⟩,⟨(R u96 Z817 96),(R u101 Z1892 101),Z2662,Z3957⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4043 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2135,Z2907⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,Z1510,Z2358,Z3258⟩,⟨Z651,Z1753,Z2485,Z3665⟩,⟨Z894,(R u101 Z1932 101),(R u37 (R u21 Z2716 21) 37),Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4060 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2213,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),(R Z4138 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1565,Z2377,Z3317⟩,⟨Z721,Z1798,Z2586,Z3825⟩,⟨Z944,(R u37 Z1970 37),Z2776,Z3992⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4090,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1245 57),(R u44 Z2235 44),(R u57 Z3106 57)⟩,⟨⟨(R Z510 u90 90),Z4154,(R Z510 u90 90),(R Z510 u90 90)⟩,(R Z1605 u91 91),Z2404,Z3488⟩,⟨Z786,Z1851,Z2644,(R Z3915 u124 124)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2030,Z2812,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4030 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),Z2859⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,(R u21 Z1458 21),Z2335,Z3205⟩,⟨(R u76 Z596 76),(R u101 (R u65 Z1698 65) 101),Z2432,Z3613⟩,⟨(R u76 Z821 76),(R u101 Z1898 101),Z2666,Z3961⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4047 u90 90) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z2160,Z2911⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,Z1520,Z2365,Z3262⟩,⟨(R Z665 u69 69),Z1758,(R u57 Z2490 57),Z3742⟩,⟨Z899,(R u101 Z1936 101),(R u101 (R u85 Z2742 85) 101),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R Z2218 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,Z1571,Z2383,Z3323⟩,⟨(R Z747 u143 143),Z1808,Z2591,Z3896⟩,⟨Z956,(R u101 Z1986 101),Z2791,Z3996⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4094,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1282 u90 90) u91 91),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,(R u96 (R u92 Z1639 92) 96),Z2412,Z3505⟩,⟨(R u76 Z804 76),(R Z1866 u108 108),Z2648,(R Z3943 u84 84)⟩,⟨(R u21 Z1049 21),Z2043,Z2823,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4018 u84 84) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1062 85),Z2049,Z2838⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,(R (R Z1313 u58 58) u154 154),(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z539 76),Z4163,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1646 96),Z2417,Z3522⟩,⟨(R u96 (R u76 Z809 76) 96),(R u37 Z1873 37),Z2654,Z3949⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4036 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),(R u121 Z2100 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z349 u69 69),Z4115,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1487 85),Z2343,Z3210⟩,⟨Z618,Z1726,(R (R Z2459 u64 64) u176 176),Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),Z2685,Z3967⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4053 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R Z2167 u108 108),(R u57 Z2928 57)⟩,⟨⟨(R Z429 u137 137),Z4131,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1536,Z2370,Z3298⟩,⟨Z671,Z1765,Z2560,Z3774⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1941 101),Z2765,(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z147,Z4083,Z147,Z147⟩,(R u96 Z1217 96),(R u44 Z2224 44),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z486 76),Z4147,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 Z1582 96),Z2390,Z3372⟩,⟨Z773,Z1814,(R (R Z2615 u59 59) u179 179),Z3905⟩,⟨(R (R Z984 u84 84) u91 91),(R u101 Z1997 101),Z2796,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4023 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),Z2053,Z2842⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z547 76),Z4167,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1656 96),Z2424,Z3546⟩,⟨(R u76 Z814 76),(R u101 Z1889 101),Z2658,Z3953⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4040 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),Z2117,Z2902⟩,⟨⟨(R Z375 u136 136),Z4119,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1500,Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z647,Z1750,(R Z2482 u108 108),Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R (R Z2699 u84 84) u124 124),Z3971⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4057 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),Z2181,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1546,Z2374,(R u96 Z3305 96)⟩,⟨Z718,Z1787,(R (R Z2567 u58 58) u178 178),Z3820⟩,⟨Z936,(R u37 Z1960 37),Z2769,Z3989⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4087,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1231 u84 84),(R u44 Z2229 44),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z498 76),(R Z4151 u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u96 Z1589 96),Z2399,Z3427⟩,⟨Z777,Z1845,Z2641,Z3910⟩,⟨Z993,Z2011,Z2804,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4027 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2060,Z2855⟩,⟨⟨Z331,Z4107,Z331,Z331⟩,Z1447,Z2329,Z3198⟩,⟨(R u76 Z592 76),(R u37 (R u1 Z1677 1) 37),Z2428,Z3606⟩,⟨Z818,(R u101 Z1894 101),Z2663,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),(R (R Z2142 u58 58) u170 170),Z2908⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,Z1517,Z2359,Z3259⟩,⟨Z656,Z1754,(R Z2486 u108 108),Z3668⟩,⟨Z896,(R u101 Z1933 101),(R u37 (R u21 Z2719 21) 37),Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4061 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,Z2214,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,Z1566,Z2379,Z3318⟩,⟨Z722,Z1799,Z2588,Z3854⟩,⟨Z945,(R u37 Z1972 37),Z2777,Z3993⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4091,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1248 57),(R u44 Z2237 44),(R u57 Z3111 57)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u96 (R u92 Z1633 92) 96),Z2406,Z3491⟩,⟨Z792,Z1854,Z2645,Z3940⟩,⟨(R (R Z1013 u28 28) u148 148),Z2031,Z2813,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4031 u84 84) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R u57 Z2074 57),Z2863⟩,⟨⟨Z335,(R Z4111 u124 124),Z335,Z335⟩,(R u21 Z1462 21),Z2339,Z3206⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 (R u65 Z1703 65) 101),Z2433,Z3632⟩,⟨(R u96 (R u76 Z822 76) 96),(R u101 Z1901 101),Z2667,Z3962⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),Z2161,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1521 u32 32),Z2366,Z3263⟩,⟨(R Z666 u69 69),Z1760,Z2511,Z3752⟩,⟨Z901,(R u101 Z1937 101),(R u101 (R u85 Z2745 85) 101),Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R Z2219 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z476,Z4143,Z476,Z476⟩,Z1572,Z2385,Z3325⟩,⟨Z754,Z1809,Z2592,Z3897⟩,⟨Z959,(R u101 Z1987 101),Z2792,Z3997⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4095,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1305,(R u37 Z2290 37),(R u121 Z3132 121)⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,(R u96 Z1642 96),Z2413,Z3506⟩,⟨Z805,Z1867,Z2649,(R Z3944 u90 90)⟩,⟨(R u21 Z1053 21),Z2044,Z2824,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1064 85),Z2050,Z2839⟩,⟨⟨Z288,Z4100,Z288,Z288⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3158⟩,⟨⟨(R u76 Z542 76),Z4164,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 (R u92 Z1649 92) 96),Z2418,Z3524⟩,⟨(R u76 Z810 76),(R u37 Z1875 37),Z2655,Z3950⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4037 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u121 Z2102 121),Z2888⟩,⟨⟨(R Z350 u69 69),Z4116,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1490 85),Z2345,Z3211⟩,⟨Z619,Z1732,Z2463,Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R (R Z2695 u84 84) u124 124),Z3968⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4054 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),Z2168,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1540 96),Z2371,(R u96 Z3299 96)⟩,⟨Z688,Z1773,(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨(R (R Z931 u84 84) u90 90),Z1957,Z2766,(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,(R u96 Z1222 96),(R u44 Z2225 44),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z489 76),Z4148,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u96 Z1583 96),Z2392,Z3412⟩,⟨Z774,Z1817,(R (R Z2616 u59 59) u179 179),Z3907⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1998 101),Z2797,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),Z2054,Z2849⟩,⟨⟨(R Z296 u69 69),Z4104,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z551,Z1659,Z2425,Z3598⟩,⟨(R u96 (R u76 Z815 76) 96),(R u101 Z1890 101),Z2660,Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u44 Z2118 44),Z2904⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,Z1506,Z2351,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z648,Z1751,(R Z2483 u108 108),Z3661⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),Z2700,Z3972⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),Z2183,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1551 u90 90),Z2375,(R u96 Z3306 96)⟩,⟨Z719,Z1796,Z2577,Z3821⟩,⟨Z941,(R u37 Z1961 37),Z2770,Z3990⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4088,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1239 57),(R u44 Z2231 44),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z500 76),Z4152,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1595,Z2401,Z3430⟩,⟨Z779,Z1848,Z2642,Z3911⟩,⟨Z995,Z2023,Z2806,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),Z2061,Z2856⟩,⟨⟨Z332,Z4108,Z332,Z332⟩,(R u21 Z1449 21),Z2330,Z3201⟩,⟨(R u76 Z593 76),(R u37 (R u1 Z1678 1) 37),Z2430,Z3608⟩,⟨(R u96 Z819 96),(R u101 Z1895 101),Z2664,Z3959⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4045 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),Z2148,Z2909⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1518,Z2361,Z3260⟩,⟨Z657,Z1755,(R Z2487 u108 108),Z3670⟩,⟨Z897,(R u101 Z1934 101),(R u37 (R u21 Z2720 21) 37),Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4062 u91 91) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,Z2216,(R u121 Z2937 121)⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,Z1569,Z2380,Z3321⟩,⟨Z723,Z1800,Z2589,Z3866⟩,⟨Z946,(R u37 Z1974 37),Z2778,Z3994⟩⟩,⟨⟨⟨Z180,Z4092,Z180,Z180⟩,(R u57 Z1251 57),(R u44 Z2240 44),(R u57 Z3112 57)⟩,⟨⟨Z524,(R Z4156 u124 124),Z524,Z524⟩,(R u96 (R u92 Z1637 92) 96),Z2409,Z3495⟩,⟨(R (R Z798 u12 12) u32 32),Z1857,Z2646,Z3941⟩,⟨(R (R Z1014 u28 28) u148 148),Z2033,Z2814,(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4032 u84 84),Z35,Z35⟩,(R u21 Z1083 21),(R u57 Z2080 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z336,Z4112,Z336,Z336⟩,(R Z1470 u157 157),Z2340,Z3207⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 (R u65 Z1704 65) 101),Z2434,Z3635⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z2674,(R Z3963 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4049 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R Z2164 u108 108),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4128,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1524 u32 32),Z2367,Z3292⟩,⟨(R Z668 u69 69),Z1761,(R u121 Z2516 121),Z3756⟩,⟨Z903,(R u101 Z1938 101),(R u101 (R u85 Z2746 85) 101),Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u32 32),(R Z2220 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z478,Z4144,Z478,Z478⟩,Z1573,Z2386,Z3327⟩,⟨Z763,Z1810,Z2593,Z3899⟩,⟨Z962,(R u101 Z1988 101),Z2793,Z3998⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4096,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R u121 Z3137 121)⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,(R u96 (R u92 Z1643 92) 96),Z2414,Z3517⟩,⟨(R u96 Z806 96),(R Z1868 u108 108),Z2651,(R Z3945 u91 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2045,Z2829,Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
