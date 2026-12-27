import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 125359358771296) (lf 100617059377319) (lf 100617059377319)) (lf 99135754491495030974873608) (lf 893035)) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 62127843434569) (lf 8121147479)) (node (node (lf 12147925139) (lf 12080021539) (lf 12147925139) (lf 12147925139)) (lf 93696104730989123407757334) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 51131384569869) (lf 116560447045686) (lf 51131384569869) (lf 51131384569869)) (lf 105015642808479) (lf 15101313232) (lf 3244331))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 15435956326) (lf 26940786647049) (lf 26940786647049)) (lf 876623) (lf 1067481769849749676)) (node (node (lf 112710479126669) (lf 109960827043856) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 6107603027) (lf 8523833403)) (node (node (lf 47832447049751) (lf 15302156388) (lf 47832447049751) (lf 47832447049751)) (lf 8254873627) (lf 123709890978005) (lf 3358995)) (node (node (lf 52228882882575) (lf 14362894422) (lf 52228882882575) (lf 52228882882575)) (lf 811075) (lf 108203214782563847118798886) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (node (lf 1044931881915941000) (lf 139654620758136) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6241787981) (lf 1076488969238724782)) (node (node (lf 927837191354310790) (lf 109961632350236) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702697) (lf 121510330671253) (lf 8523833439)) (node (node (lf 118209782145159) (lf 11274838056) (lf 118209782145159) (lf 118209782145159)) (lf 16980091067) (lf 53332690001999) (lf 3440925)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 125907571875973) (lf 57731273498697) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 6375989319) (lf 811091)) (node (node (lf 3422724115) (lf 10603749406) (lf 3422724115) (lf 3422724115)) (lf 33538661720085) (lf 53332287348821) (lf 8523817057)) (node (node (lf 87421711769747) (lf 13087703092) (lf 87421711769747) (lf 87421711769747)) (lf 34638307647519) (lf 123710025097375) (lf 3260709)) (node (node (lf 88255274414894044026257412) (lf 126458065109076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 127008023060679) (lf 62129453998121) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 127004935774343) (lf 15033303136) (lf 127004935774343) (lf 127004935774343)) (lf 128107132035271) (lf 1941739)) (node (node (lf 11342585993) (lf 3359103) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 62127843385361) (lf 8523800631)) (node (node (lf 14295474325) (lf 1597475) (lf 14295474325) (lf 14295474325)) (lf 12752183462) (lf 122060556427418) (lf 3547567)) (node (node (lf 121506572230805) (lf 126456051843126) (lf 121506572230805) (lf 121506572230805)) (lf 9371806279240076607646) (lf 1876069) (lf 3440941))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 917611) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1695949) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 9664593936) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 6107586579) (lf 8389615725)) (node (node (lf 10671546515) (lf 1335403) (lf 10671546515) (lf 10671546515)) (lf 12819325083) (lf 139103053766813) (lf 3490067)) (node (node (lf 86441664369572614550798350) (lf 15302418532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 46734412161093) (lf 131407277777095) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 483363) (lf 7315628109) (lf 7584211025)) (node (node (lf 82209907429036952849072140) (lf 125354795368476) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879653521) (lf 103367511432038939215151174) (lf 69827243532351)) (node (node (lf 10067542152) (lf 117659019165736) (lf 10067542152) (lf 10067542152)) (lf 12685058205) (lf 52232909938719) (lf 3408159)) (node (node (lf 811043) (lf 123158724870216) (lf 811043) (lf 811043)) (lf 1630279) (lf 62129454243881) (lf 3293509))) (node (node (node (lf 40134925950983) (lf 3449251) (lf 40134925950983) (lf 40134925950983)) (lf 4094009357) (lf 6375989263) (lf 2072825)) (node (node (lf 10403094675) (lf 117658348077086) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 66526963769431) (lf 8389533793)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (lf 11732696719070832476190) (lf 140202699579599) (lf 3227943)) (node (node (lf 8412526040113556504708) (lf 136353669906516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211393151111) (lf 128108608659625) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044949476249747652) (lf 62129722662989)) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 123709085573321) (lf 2039929)) (node (node (lf 117108525670533) (lf 13423108168) (lf 117108525670533) (lf 117108525670533)) (lf 66524279136309) (lf 51133398294557) (lf 3178765)) (node (node (lf 990878240020267148) (lf 136351656640566) (lf 990878240020267148) (lf 990878240020267148)) (lf 1556668) (lf 59930162274341) (lf 3277107))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 16912449643) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1695939) (lf 69826438291535)) (node (node (lf 43432789811215) (lf 86871887822876) (lf 43432789811215) (lf 43432789811215)) (lf 8781505959783715618958) (lf 48933972254741) (lf 68727732019261)) (node (node (lf 12282224791) (lf 16643981347) (lf 12282224791) (lf 12282224791)) (lf 68723570860061) (lf 139103322218701) (lf 3277077)) (node (node (lf 999903581552459926) (lf 1597547) (lf 999903581552459926) (lf 999903581552459926)) (lf 55530236715013) (lf 130857454854342) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 14027432077) (lf 7583965233)) (node (node (lf 114910844559497) (lf 10469900316) (lf 114910844559497) (lf 114910844559497)) (lf 3557187603) (lf 103367511432038939215052822) (lf 17114710238)) (node (node (lf 1212552) (lf 11275165736) (lf 1212552) (lf 1212552)) (lf 16980091037) (lf 105785658228184424664121374) (lf 3522847)) (node (node (lf 29140078370853) (lf 15772221512) (lf 29140078370853) (lf 29140078370853)) (lf 47833655336967) (lf 66528037642341) (lf 3227975))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686309) (lf 14027448463) (lf 2072805)) (node (node (lf 46731190509587) (lf 10604077086) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 66526426865737) (lf 3187075)) (node (node (lf 1286173) (lf 15772057652) (lf 1286173) (lf 1286173)) (lf 12819292335) (lf 6510338141) (lf 3375401)) (node (node (lf 30239321546759) (lf 125358687682646) (lf 30239321546759) (lf 30239321546759)) (lf 8486430125394151096454) (lf 136904835899593) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 136354743648356) (lf 22542605918217) (lf 22542605918217)) (lf 1044949476249731208) (lf 110016382146554406048989228)) (node (node (lf 9887797121271134789636) (lf 98965710602256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449600047) (lf 123709085556881) (lf 8523849851)) (node (node (lf 47830836371475) (lf 14362632278) (lf 47830836371475) (lf 47830836371475)) (lf 4228358203) (lf 68725718556749) (lf 3375377)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 13134568226422339960868) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 16643981424) (lf 792726454291169416) (lf 792726454291169416)) (lf 1925339) (lf 110621361574202983892762670)) (node (node (lf 96217938927759) (lf 98966515908636) (lf 96217938927759) (lf 96217938927759)) (lf 26941055115281) (lf 12544200349672429731860) (lf 68726792364093)) (node (node (lf 14429905047) (lf 17046683683) (lf 14429905047) (lf 14429905047)) (lf 68723570745373) (lf 139103053652125) (lf 3293463)) (node (node (lf 53328528793617) (lf 16643981379) (lf 53328528793617) (lf 53328528793617)) (lf 97926681079912863791333380) (lf 130857387475110) (lf 3244351))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 15906480269) (lf 974899)) (node (node (lf 936845489248256136) (lf 10940039198) (lf 936845489248256136) (lf 936845489248256136)) (lf 1482805) (lf 122060220711062) (lf 8523849849)) (node (node (lf 50029859676187) (lf 138549740404776) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 123710025162959) (lf 3326241)) (node (node (lf 55528088969221) (lf 139651399532616) (lf 55528088969221) (lf 55528088969221)) (lf 56630687883271) (lf 66527500738601) (lf 3408201))) (node (node (node (lf 13490004103) (lf 3342715) (lf 13490004103) (lf 13490004103)) (lf 12684992677) (lf 14966972559) (lf 1876149)) (node (node (lf 46732801187861) (lf 138549069316126) (lf 46732801187861) (lf 46732801187861)) (lf 93694038668630720082395158) (lf 8255152219) (lf 3260675)) (node (node (lf 51131384569883) (lf 139650057355316) (lf 51131384569883) (lf 51131384569883)) (lf 17114325167) (lf 123709958095056) (lf 3506473)) (node (node (lf 56628540137479) (lf 14362214486) (lf 56628540137479) (lf 56628540137479)) (lf 48933166964805) (lf 1117020816129425608) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 126458870415456) (lf 127005338443943) (lf 127005338443943)) (lf 99135754527523827993837576) (lf 909419)) (node (node (lf 11342520453) (lf 3473789) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 62127843418129) (lf 8121147447)) (node (node (lf 14295408787) (lf 12080930868) (lf 14295408787) (lf 14295408787)) (lf 93696104730988573316399126) (lf 14967087323) (lf 3391749)) (node (node (lf 85835946946058649289785356) (lf 117659958689846) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551833775) (lf 15101296848) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 136354877866086) (lf 31339370061833) (lf 31339370061833)) (lf 745539) (lf 1135037413930401964)) (node (node (lf 112711552868493) (lf 116557896908816) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 5704933395) (lf 8255135803)) (node (node (lf 47832446984199) (lf 15435874339) (lf 47832446984199) (lf 47832446984199)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3391763)) (node (node (lf 86440483642843358226989070) (lf 15033172035) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1614019) (lf 108203214755541699262988326) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 385069) (lf 139654889193596) (lf 385069) (lf 385069)) (lf 6241755205) (lf 1144045712696787118)) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 120960574849172) (lf 8523833407)) (node (node (lf 7896026205551422750854) (lf 13087604776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 69825498701911) (lf 3490077)) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (lf 117111747289221) (lf 57731273498665) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 7449731143) (lf 811059)) (node (node (lf 3422740499) (lf 13087522846) (lf 3422740499) (lf 3422740499)) (lf 11363464596172608782372) (lf 48934106603593) (lf 8523751521)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 140202833862815) (lf 3309861)) (node (node (lf 99517413531813) (lf 14227955796) (lf 99517413531813) (lf 99517413531813)) (lf 118210990497927) (lf 66527500509225) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614601) (lf 1958123)) (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (lf 4228259887) (lf 101553901350691461298487368) (lf 7986798679)) (node (node (lf 12147925125) (lf 1335363) (lf 12147925125) (lf 12147925125)) (lf 12752183446) (lf 1810525) (lf 3383707)) (node (node (lf 121506572181645) (lf 12214689846) (lf 121506572181645) (lf 121506572181645)) (lf 12819341489) (lf 59930162520133) (lf 3440943))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 89464347790445215167578120) (lf 1925232) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1679555) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 136349106503696) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 1744981) (lf 8389615709)) (node (node (lf 12282159251) (lf 1925283) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 123709890928845) (lf 3522835)) (node (node (lf 86441664369572614550765582) (lf 15435874371) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55530505183301) (lf 131407277777063) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 14027432133) (lf 7584194641)) (node (node (lf 82209907429036952849072136) (lf 126454307012636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 797232803100295312) (lf 103366625961301253300994070) (lf 69826438225983)) (node (node (lf 1228948) (lf 123156577386536) (lf 1228948) (lf 1228948)) (lf 16980091061) (lf 69825364418639) (lf 3440927)) (node (node (lf 1351843) (lf 125357748158536) (lf 1351843) (lf 1351843)) (lf 47834058006599) (lf 66527500755017) (lf 3342661))) (node (node (node (lf 22541129293829) (lf 3473785) (lf 22541129293829) (lf 22541129293829)) (lf 7315365933) (lf 14027448519) (lf 2040037)) (node (node (lf 10403111059) (lf 123155906297886) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608667668) (lf 66526426882121) (lf 8121098337)) (node (node (lf 981871590655615122) (lf 125356405981236) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325111) (lf 140202699579551) (lf 3260711)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 127007486173319) (lf 136904835915977) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 15301697636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 936859236700815496) (lf 62129722662957)) (node (node (lf 24740957921293) (lf 3342721) (lf 24740957921293) (lf 24740957921293)) (lf 3154436111) (lf 123709085573265) (lf 8121032761)) (node (node (lf 7822230220957683957892) (lf 14227767331) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136297) (lf 53332555767885) (lf 3211535)) (node (node (lf 990895282651873428) (lf 138550679928886) (lf 990895282651873428) (lf 990895282651873428)) (lf 12752224432) (lf 13134568226422340206660) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 16913358972) (lf 128104984289447) (lf 128104984289447)) (lf 1794255) (lf 69826438291503)) (node (node (lf 25840603750407) (lf 10469269532) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 51132995510293) (lf 68727731888189)) (node (node (lf 14429708439) (lf 16644333688) (lf 14429708439) (lf 14429708439)) (lf 33538661785629) (lf 123709890863261) (lf 3293461)) (node (node (lf 999903581552427150) (lf 1925315) (lf 999903581552427150) (lf 999903581552427150)) (lf 55531042086981) (lf 130857454854310) (lf 3244349))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 14832738501) (lf 111225344864161882050265136)) (node (node (lf 792713258540826760) (lf 136349911810076) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959873587) (lf 103367511432038389123694614) (lf 17114710206)) (node (node (lf 1269787) (lf 15771959336) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 123710025195735) (lf 3178785)) (node (node (lf 55528357437477) (lf 13422690376) (lf 55528357437477) (lf 55528357437477)) (lf 56630687948871) (lf 62129454227529) (lf 3260743))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12685025453) (lf 14966972615) (lf 2072789)) (node (node (lf 46732801122323) (lf 15771877406) (lf 46732801122323) (lf 46732801122323)) (lf 31339772698647) (lf 66526963769417) (lf 3195139)) (node (node (lf 33537051025429) (lf 12080513076) (lf 33537051025429) (lf 33537051025429)) (lf 12819292319) (lf 6510321697) (lf 3408169)) (node (node (lf 56628540153895) (lf 126458199326806) (lf 56628540153895) (lf 56628540153895)) (lf 8486466157489704943750) (lf 136904835899561) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 138553766936676) (lf 26940786663433) (lf 26940786663433)) (lf 647245) (lf 110016824881924623630434348)) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 123709085524113) (lf 8389615707)) (node (node (lf 47832446984211) (lf 15033172003) (lf 47832446984211) (lf 47832446984211)) (lf 4094124083) (lf 51132995575837) (lf 3440913)) (node (node (lf 52229017165847) (lf 14227767363) (lf 52229017165847) (lf 52229017165847)) (lf 565315) (lf 1062977070777794724) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 16912449648) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 113810124955783) (lf 100066027552796) (lf 113810124955783) (lf 113810124955783)) (lf 62125695672361) (lf 12544182333624451366932) (lf 14020088513050138345532)) (node (node (lf 118209782145171) (lf 17046986878) (lf 118209782145171) (lf 118209782145171)) (lf 11658900734477227884572) (lf 9298154428528259072156) (lf 3244315)) (node (node (lf 53328528777233) (lf 16644595832) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 1908841) (lf 3277119))) (node (node (node (lf 13355835527) (lf 3424627) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 1695823) (lf 1007715)) (node (node (lf 936845489248239752) (lf 92369580261406) (lf 936845489248239752) (lf 936845489248239752)) (lf 29140480991253) (lf 14899929238) (lf 8523849841)) (node (node (lf 10404368998033204142098) (lf 139649252048936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576148511) (lf 140202833862871) (lf 3178789)) (node (node (lf 55528894341157) (lf 117661971955796) (lf 55528894341157) (lf 55528894341157)) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3457353))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 16040714383) (lf 1745077)) (node (node (lf 46732801122309) (lf 139648580960286) (lf 46732801122309) (lf 46732801122309)) (lf 93696104730989123407855654) (lf 6376087635) (lf 3293443)) (node (node (lf 33537319477269) (lf 12214362166) (lf 33537319477269) (lf 33537319477269)) (lf 17114325151) (lf 123709958095056) (lf 3522857)) (node (node (lf 88858040197222780681601030) (lf 136353804124246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 40136939708425) (lf 1117020816129425576) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 100616656707719) (lf 15033262176) (lf 100616656707719) (lf 100616656707719)) (lf 99135754527527676485877768) (lf 876643)) (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488437388) (lf 62128917192777) (lf 8523800679)) (node (node (lf 10537312389) (lf 12214255651) (lf 10537312389) (lf 10537312389)) (lf 105015642742935) (lf 14832853147) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551833759) (lf 6913040483) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 138553901154406) (lf 57728186064937) (lf 57728186064937)) (lf 876635) (lf 1957999)) (node (node (lf 95118293049477) (lf 126453501706256) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 6107619411) (lf 114248139091603012690067514)) (node (node (lf 10256632915856606773254) (lf 15436374118) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819341499) (lf 123709890977949) (lf 3424531)) (node (node (lf 86441664234464075638292494) (lf 15033983072) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1630403) (lf 108203214782563847118569510) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 7315497029) (lf 7584211053)) (node (node (lf 44533509398537) (lf 117658213859356) (lf 44533509398537) (lf 44533509398537)) (lf 11879686313) (lf 1761367) (lf 8523604031)) (node (node (lf 10134659209) (lf 109962437656616) (lf 10134659209) (lf 10134659209)) (lf 139100906021021) (lf 53332690001951) (lf 3522845)) (node (node (lf 319523) (lf 116561655005256) (lf 319523) (lf 319523)) (lf 8412634141899923931268) (lf 66528037642343) (lf 3227973))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 5302181903) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 109961766567966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608782356) (lf 66526426882133) (lf 8389599345)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672799) (lf 140202699612375) (lf 3326245)) (node (node (lf 125905424130181) (lf 15772319828) (lf 125905424130181) (lf 125905424130181)) (lf 127007083520135) (lf 136904835916005) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 138553498501216) (lf 127005875298439) (lf 127005875298439)) (lf 128106595147913) (lf 1941613)) (node (node (lf 13490266249) (lf 3408255) (lf 13490266249) (lf 13490266249)) (lf 3288719375) (lf 101553310987325458780586000) (lf 7986798647)) (node (node (lf 14295408773) (lf 1597603) (lf 14295408773) (lf 14295408773)) (lf 12282282134) (lf 53332555817045) (lf 3178761)) (node (node (lf 121508719730837) (lf 15772074038) (lf 121508719730837) (lf 121508719730837)) (lf 12752224432) (lf 59930162520101) (lf 3522863))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 16643981419) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1794253) (lf 69826572574799)) (node (node (lf 17043571204103) (lf 138548129792016) (lf 17043571204103) (lf 17043571204103)) (lf 16040583343) (lf 48933972369477) (lf 8389615677)) (node (node (lf 14429642899) (lf 917539) (lf 14429642899) (lf 14429642899)) (lf 33539064504349) (lf 139103322218709) (lf 3178773)) (node (node (lf 855771350710796430) (lf 15436636262) (lf 855771350710796430) (lf 855771350710796430)) (lf 55531042054213) (lf 128108608413863) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 14832771277) (lf 7584194609)) (node (node (lf 82209907429036952849055752) (lf 10469859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691421747) (lf 103367511432038939215151126) (lf 115457101795695841518534718)) (node (node (lf 10067542152) (lf 125355600674856) (lf 10067542152) (lf 10067542152)) (lf 12684992669) (lf 52232641437727) (lf 3473695)) (node (node (lf 1368227) (lf 126457259802696) (lf 1368227) (lf 1368227)) (lf 56630151028807) (lf 66527500754985) (lf 3162439))) (node (node (node (lf 40133315338245) (lf 3506553) (lf 40133315338245) (lf 40133315338245)) (lf 7315234829) (lf 14966989007) (lf 2040021)) (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 53332287332425) (lf 1729451534465237088)) (node (node (lf 981886983818403986) (lf 126455917625396) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325087) (lf 9371950412022486253726) (lf 3309863)) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (lf 127008023044231) (lf 136904835915945) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 15772450916) (lf 1384489) (lf 1384489)) (lf 1044945627757707400) (lf 68726792429645)) (node (node (lf 42333143965709) (lf 10939924496) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 123709085556937) (lf 13872496543862660726840)) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 68725987057749) (lf 3244303)) (node (node (lf 990895282651873420) (lf 139650191573046) (lf 990895282651873420) (lf 990895282651873420)) (lf 1556656) (lf 13134568226422340206628) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 17046683755) (lf 128104447402121) (lf 128104447402121)) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 9961593105864873598982) (lf 10940022812) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941189333009) (lf 12544200349672429731908) (lf 8389501021)) (node (node (lf 12282159239) (lf 16912449571) (lf 12282159239) (lf 12282159239)) (lf 68723570810925) (lf 139103322218653) (lf 3211543)) (node (node (lf 18144022470673) (lf 917571) (lf 18144022470673) (lf 18144022470673)) (lf 55531042021381) (lf 1071984270166769830) (lf 3326269))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 15906480325) (lf 974947)) (node (node (lf 936828446616682632) (lf 138548935098396) (lf 936828446616682632) (lf 936828446616682632)) (lf 3691405331) (lf 122609976533143) (lf 17114579134)) (node (node (lf 17044376608787) (lf 11275206696) (lf 17044376608787) (lf 17044376608787)) (lf 139100905906333) (lf 140202833862875) (lf 3211553)) (node (node (lf 29139809902597) (lf 136352864600136) (lf 29139809902597) (lf 29139809902597)) (lf 47834057990151) (lf 62129454227497) (lf 3342663))) (node (node (node (lf 9731907719) (lf 3277179) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 16040714439) (lf 2072757)) (node (node (lf 29139004465157) (lf 10604118046) (lf 29139004465157) (lf 29139004465157)) (lf 30239992635415) (lf 1794139) (lf 3227907)) (node (node (lf 51129237069845) (lf 136351522422836) (lf 51129237069845) (lf 51129237069845)) (lf 17114325175) (lf 106389051217826615441096736) (lf 3424553)) (node (node (lf 56627600613383) (lf 14362173526) (lf 56627600613383) (lf 56627600613383)) (lf 1646665) (lf 128108474212521) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 139653278580836) (lf 31338833174537) (lf 31338833174537)) (lf 745549) (lf 110016824868412175078228012)) (node (node (lf 95117487743109) (lf 9664225296) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 941365585509941392) (lf 8389615675)) (node (node (lf 30238650327047) (lf 15033720928) (lf 30238650327047) (lf 30238650327047)) (lf 8254890043) (lf 68725718556701) (lf 3457297)) (node (node (lf 17044242358287) (lf 14228676692) (lf 17044242358287) (lf 17044242358287)) (lf 581699) (lf 1892455) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 17046683760) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1679437) (lf 140203773452463)) (node (node (lf 927828394321764486) (lf 10469531676) (lf 927828394321764486) (lf 927828394321764486)) (lf 62125695639569) (lf 12544200348022960848916) (lf 139104060407996)) (node (node (lf 100615985488007) (lf 98967321215016) (lf 100615985488007) (lf 100615985488007)) (lf 12685107381) (lf 1826911) (lf 3277083)) (node (node (lf 1297089471455674396) (lf 16912449603) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 112713432342661) (lf 62129454243941) (lf 3326271))) (node (node (node (lf 11208417415) (lf 3473779) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 5436465223) (lf 1007699)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (lf 33538930286629) (lf 14430027926) (lf 8523849825)) (node (node (lf 10404369013426366930962) (lf 100067638165556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823216705591) (lf 123710025162911) (lf 3195173)) (node (node (lf 55528894275589) (lf 123159530176596) (lf 55528894275589) (lf 55528894275589)) (lf 118211393167559) (lf 66528037642313) (lf 3490121))) (node (node (node (lf 9731907717) (lf 3391869) (lf 9731907717) (lf 9731907717)) (lf 15906218149) (lf 1712209) (lf 8523817079)) (node (node (lf 10182836931262867980292) (lf 11274616867) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 93696104730989123407855638) (lf 8255168603) (lf 3318163)) (node (node (lf 51131384602653) (lf 13087719478) (lf 51131384602653) (lf 51131384602653)) (lf 140200551866551) (lf 15101313244) (lf 3162411)) (node (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729259986953) (lf 1049465172316979368) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 15772418144) (lf 127005875314855) (lf 127005875314855)) (lf 99135754527527676485861384) (lf 1007723)) (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 53331750363153) (lf 8523800663)) (node (node (lf 12147990677) (lf 12215148598) (lf 12147990677) (lf 12147990677)) (lf 104465886920854) (lf 14967070875) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 125356540198966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551768223) (lf 106993846205060452603936802) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 139653412798566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 112710479093893) (lf 15771762704) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 5839151123) (lf 2072701)) (node (node (lf 10256777031044682629126) (lf 1925155) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107355) (lf 121510733455517) (lf 3473683)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1613893) (lf 108203214782563297027211302) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (lf 483375) (lf 5167947789) (lf 62129856946225)) (node (node (lf 82209907356971112272592904) (lf 123155772080156) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686289) (lf 52232641372183) (lf 69827243663455)) (node (node (lf 10067542152) (lf 116559507521576) (lf 10067542152) (lf 10067542152)) (lf 12685058221) (lf 69825364451415) (lf 3359007)) (node (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (lf 8412670172895966150788) (lf 62129454243913) (lf 3260741))) (node (node (node (lf 40133315338247) (lf 3408249) (lf 40133315338247) (lf 40133315338247)) (lf 7315234853) (lf 7449862223) (lf 13651140118577370775602)) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (lf 11363446580124630417428) (lf 53332287348809) (lf 8389599329)) (node (node (lf 120407060603027) (lf 117659824472116) (lf 120407060603027) (lf 120407060603027)) (lf 69823216607263) (lf 122610245099679) (lf 3211559)) (node (node (lf 8412490009117514285188) (lf 14227996756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023109831) (lf 128108608659657) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 139653010145376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 128107132035209) (lf 68727060930661)) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 101553901350691461298487312) (lf 7986667575)) (node (node (lf 14295670933) (lf 13422362659) (lf 14295670933) (lf 14295670933)) (lf 31339772813353) (lf 68725718605909) (lf 3227913)) (node (node (lf 846763051944411276) (lf 12214730806) (lf 846763051944411276) (lf 846763051944411276)) (lf 12752224432) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 78582687194285503361908741) (lf 3424613) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 89464347826477860678582280) (lf 16644923512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1925325) (lf 69826572574767)) (node (node (lf 25840603766799) (lf 139647641436176) (lf 25840603766799) (lf 25840603766799)) (lf 16040452239) (lf 51133264076869) (lf 68727732019293)) (node (node (lf 10671546503) (lf 1335408) (lf 10671546503) (lf 10671546503)) (lf 68723570860085) (lf 123709890928797) (lf 3227925)) (node (node (lf 999886538786652302) (lf 1925187) (lf 999886538786652302) (lf 999886538786652302)) (lf 46734143692805) (lf 131407143297191) (lf 3473723))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 15906513101) (lf 62129722499121)) (node (node (lf 114908697059465) (lf 15771861020) (lf 114908697059465) (lf 114908697059465)) (lf 3959857203) (lf 103367511405016791359471638) (lf 140203773386943)) (node (node (lf 1228936) (lf 126455112319016) (lf 1228936) (lf 1228936)) (lf 16980091053) (lf 69825364418591) (lf 3490079)) (node (node (lf 1351717) (lf 13422649416) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 57731273269289) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (lf 90673421238059478307602444) (lf 16040730831) (lf 2039989)) (node (node (lf 29139004465171) (lf 126454441230366) (lf 29139004465171) (lf 29139004465171)) (lf 103366241058964) (lf 66526963769429) (lf 3162371)) (node (node (lf 981886983952621714) (lf 12080472116) (lf 981886983952621714) (lf 981886983952621714)) (lf 17114325179) (lf 1843297) (lf 3326247)) (node (node (lf 56628003282983) (lf 123159664394326) (lf 56628003282983) (lf 56628003282983)) (lf 7896134315035445444742) (lf 128108608430249) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 15301738596) (lf 26940786663461) (lf 26940786663461)) (lf 1044949476249747592) (lf 68726792429613)) (node (node (lf 24740957888517) (lf 92368640737296) (lf 24740957888517) (lf 24740957888517)) (lf 4228243471) (lf 114912724066449) (lf 2040040)) (node (node (lf 30238650327059) (lf 14362001443) (lf 30238650327059) (lf 30238650327059)) (lf 1531963) (lf 53332555767837) (lf 3326223)) (node (node (lf 990895282651824268) (lf 13422362691) (lf 990895282651824268) (lf 990895282651824268)) (lf 1540272) (lf 13134550210374361710628) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 17047576702) (lf 128104984289417) (lf 128104984289417)) (lf 1794243) (lf 110621361578709332567638062)) (node (node (lf 87420906365063) (lf 92369446043676) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688745) (lf 102762089264516544363790356) (lf 8389369917)) (node (node (lf 14429642887) (lf 16912769148) (lf 14429642887) (lf 14429642887)) (lf 68723570810909) (lf 121510330736797) (lf 3277079)) (node (node (lf 53328528793629) (lf 1597552) (lf 53328528793629) (lf 53328528793629)) (lf 97926090784102505085681668) (lf 127558852591782) (lf 3211583))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 14832738445) (lf 974931)) (node (node (lf 936845489248256140) (lf 139648446742556) (lf 936845489248256140) (lf 936845489248256140)) (lf 92484965266054652776169490) (lf 14899929286) (lf 140203706269886)) (node (node (lf 32437673631771) (lf 136350717116456) (lf 32437673631771) (lf 32437673631771)) (lf 9298010295745849426076) (lf 123710025195679) (lf 3244321)) (node (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 56630151012359) (lf 66527500738633) (lf 3375433))) (node (node (node (lf 11342520455) (lf 3309947) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 16040845519) (lf 1876181)) (node (node (lf 46731190509573) (lf 136350046027806) (lf 46731190509573) (lf 46731190509573)) (lf 34638307581975) (lf 6376104027) (lf 3252619)) (node (node (lf 33537051025421) (lf 138550545711156) (lf 33537051025421) (lf 33537051025421)) (lf 12819226783) (lf 123710025212113) (lf 3457321)) (node (node (lf 56628540203047) (lf 15772336214) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453701) (lf 136904835670185) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061861) (lf 15772467302) (lf 31339370061861) (lf 31339370061861)) (lf 745551) (lf 139104127393965)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 5839167571) (lf 8523833435)) (node (node (lf 47830836371463) (lf 15301640227) (lf 47830836371463) (lf 47830836371463)) (lf 8254906427) (lf 105181121531399715726917660) (lf 3522833)) (node (node (lf 52228882915351) (lf 14362001475) (lf 52228882915351) (lf 52228882915351)) (lf 680003) (lf 108203214782563847118798918) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 138555109113976) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5436448837) (lf 1144045712696983758)) (node (node (lf 927837190414786694) (lf 13087506460) (lf 927837190414786694) (lf 927837190414786694)) (lf 11216124826914795126800) (lf 12544200349672429617172) (lf 2089087)) (node (node (lf 118208171532423) (lf 100066832859176) (lf 118208171532423) (lf 118208171532423)) (lf 12685107357) (lf 53332690034775) (lf 3391773)) (node (node (lf 1297089471455674384) (lf 16913031292) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 117111478853765) (lf 66527500755045) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3506547) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 6376005711) (lf 1007667)) (node (node (lf 1543675923) (lf 100066161770526) (lf 1543675923) (lf 1543675923)) (lf 31339638464533) (lf 122060220711062) (lf 8523817073)) (node (node (lf 10404369013426501148690) (lf 12080144436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705567) (lf 140202833862863) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 125358553464916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127007486189767) (lf 66528037642281) (lf 3539273))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 53331750412361) (lf 8121147495)) (node (node (lf 10537312403) (lf 11275624488) (lf 10537312403) (lf 10537312403)) (lf 93696104703966975552176150) (lf 8255135771) (lf 3326211)) (node (node (lf 33537050976269) (lf 109963377180726) (lf 33537050976269) (lf 33537050976269)) (lf 140200551866527) (lf 123709958095056) (lf 3195179)) (node (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 99135754527527676485877828) (lf 1117020815994978472) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1322352c6070d49 0x1322522c3cf09ce 0x263a523c3d30a82 0x2772524c9890b8a) (w 0x27ba525c9db09d2 0x292e52584ef09ca 0x293603a807d003d 0x96a527c49f0999)) (q (w 0x7a528c36f06f2 0x20b2529c079010a 0x195c2654a5590fe 0x15a426b44cb89a2) (w 0x195e44587fc89a3 0x222c3d04a578fae 0x21f643f887c94b3 0x92c1b181ed05f5))) (q (q (w 0x1bdc3ad878103be 0x2c37786f50de2 0xabc05f4a5b8d12 0x65c193816e94bb) (w 0x19942664a5f8322 0x155421d4a618cb2 0xb3417e4a638abe 0x12e2533c12114cb)) (q (w 0x136a534c49f09c6 0x42c00f4a6b8266 0x222c4444a6d8202 0x4a4097801e9113) (w 0x29c609084ce94df 0x29ce24f868f09c6 0x29d62ac83dd09b1 0x28fa3b5c8490ed5)))) (q (q (q (w 0x29e63378a778cea 0xdb61b6837704b5 0x1cfa1bbc5850b3d 0x19a44bb473f90fe) (w 0x1ff444587f094f7 0x132453fc4bb14fb 0x199a540c49f09ca 0x15f2541c70b10ae)) (q (w 0x21a43cc4a858ac6 0x2a1e1bd86d48f33 0xbec544ca590f29 0x2a362fb86969517) (w 0x2a464c88a8f92fe 0xc2a549c6610b2d 0x21fc3f94a95870a 0x15d425b881b152f))) (q (q (w 0xb9a25bc49f09c2 0x1c2c3ca4a998622 0x207640f881c9537 0x57e27f832102bd) (w 0x1fd227fc3e109b9 0x12f43a08a9d90d2 0x157426d4a9f830e 0x2a063408a809543)) (q (w 0x492551c5bf1401 0xb1412d47358e6a 0x279452889ec954b 0xa4c17d4aa7922a) (w 0xeec2614297852e 0x2aae3d082fa9553 0x24f254cc2cd1531 0x29ea556c947021e))))) (q (q (q (q (w 0x43c4f44a7b8cde 0x1bf439c4aaf92ea 0x1c1e38387428dfb 0x19a439cc67313d1) (w 0x25cc08789e68e87 0x1e1440b87e89563 0x25d2559c24b084e 0x2ade33a8ab58cd2)) (q (w 0x258a55cc2050619 0x7a55dc9d50cde 0x197c1744abd87c6 0x2b061bd8394957f) (w 0x1e1e12587010f0d 0x2a2e1888a8b1531 0x2b0e3cb887f10cd 0x2a2e16686831515))) (q (q (w 0x2b161b98205060d 0xe42563c37b0365 0x198c2cb4ac986ea 0x2b363438a409597) (w 0x105a2b5c56b14d5 0x96a567c4150896 0x21fc3cb4ad184e2 0x24cc4dd801e95a7)) (q (w 0x1fe440f879c95ab 0x12ec56cc2e715af 0x20c442887f695b7 0x2b7e2cb84bb15bb) (w 0x96a570c201060d 0x199425e437d86fa 0x207c3fc4ae385d2 0x2af61d28abc95cb)))) (q (q (q (w 0x2b9e0e581cd0479 0x219a574c60d0d79 0x9dc12d4aeb952e 0x2bbe2ae84d895db) (w 0x92a578c88b106d 0x14cc5314af38f0a 0x2bde2b1858095eb 0x8fa57cc5050af9)) (q (w 0x190257dc5ef0412 0x298c36886d5055a 0x142257ec491092a 0x158c563416782ce) (w 0x4dc096801e958f 0xbf438287a295ff 0x2a6418882cd0f2e 0x41c0a84b018d06))) (q (q (w 0x2364471801e9607 0x4cc09b812d11b3 0x268453788e891c7 0x241a471c8e31232) (w 0x7a582c1cd061a 0x2654583c1350256 0xd441cb4b099386 0x2c363cc88809617)) (q (w 0x2aa2587c8691101 0x22c0a74aa98a6e 0x275c27689ea9623 0x41407f801e9627) (w 0x2c5e43f8772962b 0x4140a847978f2e 0x4ac5838a531633 0x52c07f8a529637)))))) (q (q (q (q (q (w 0x1a5a58dcb1b029e 0x1c244034b1d8b5a 0x200258fc7ab09a6 0x21a43d24b2190d2) (w 0x2c8e43186f48f4b 0x902592c00b0f02 0x9f6311827704fa 0x109c0058b230fc9)) (q (w 0x2c9e16682e29647 0x1322594c8630fc9 0x1f62595c6870a86 0xffc596c7f310fe) (w 0x1fe03f8240965f 0x96a598c2cd05f5 0x165a1a2c34506aa 0x1c0437f435583ae))) (q (q (w 0x1c0633085928dff 0x1c143f9882d096a 0x2cce40f88048e0b 0x75c1144b358f52) (w 0x12e259cc5d5166f 0x165a59dc51701f2 0xe4259ec1d70bb6 0x1a3c2644b3f86d6)) (q (w 0x261c307898e9683 0x2d0624f8b409687 0xbfa533c68f14cd 0x207c3ee4b45966a) (w 0x10143bcc7790fbb 0xd341b64b47845e 0x12d25a4c397072a 0x2a744404b4b875a)))) (q (q (q (w 0x1bdc37a800a953b 0x1c2e3858aaa8def 0x12e2555cb170fe5 0x274a58bc2e70cca) (w 0x25aa5a6c9cb0c1e 0x25fa5a7c963075a 0x1dea5a8c987075a 0x1c243d5477b8e12)) (q (w 0x80e101825a8f57 0x2d4e4e98b3d12a9 0x36a384c7090f3d 0xebc4e54b558592) (w 0x2c941254b57876a 0x1e063c0824a964b 0x109a5acc5db142d 0xcf412d4b5b8fca))) (q (q (w 0xd4c1a1825a96bb 0xd4e428884e8687 0x1dca5afca550fb1 0x21443ed4b6194aa) (w 0x2d8e59684ba8fb7 0x2a5b2c5130969 0x286a377c6f10dde 0x1bc63358a7b03ae)) (q (w 0x133a3bbc8510eed 0xdd43694b67968a 0xc0432c82f896d3 0xc0616682fe85f3) (w 0x19660eb85db0459 0x16625b5c2c701ad 0x3525b6c81f1066 0x222c3b84b6f80fa))))) (q (q (q (q (w 0x2d9a3d0c7a116e3 0x3b40a54b678d1e 0x2dd6032840496e7 0x2fa5bbc0ed0971) (w 0x2340a84b79854e 0xc0c59a84ce96f7 0x1f5c1ff4b358d1e 0x2d761a38b5c96fb)) (q (w 0x2dfe36e86e91479 0x15ea5c0ca8905c9 0x1dec1144b8388d6 0x2e1e445882a970b) (w 0x16525c4c1310615 0x20bc5c5c2e70cc6 0x22043e088690f3e 0xa9c060479f910e))) (q (q (w 0x2e3e13881e6971b 0x2e462cf865b0d99 0xe541c882c316b9 0x2e5628e8a689727) (w 0xe441cb82c714a1 0x2e6628e84b8972f 0x2e6e0ab81591565 0x104a5cec5fb0829)) (q (w 0x17942db4b9f8922 0x2e8e31e825a9743 0xa8c5d2c2730595 0x101a5d3c3950722) (w 0x2c3c4174ba9965a 0x2eae2ac84d6961f 0x13725d6c55309ad 0x2a4c25d413b8276)))) (q (q (q (w 0x9c41774baf875a 0x153c5204bb1872e 0x293c53e84b89767 0xd2c5198b5c976b) (w 0xcfc1a6825a976f 0x2eee2b186d49773 0x63c0cb852502dd 0xc325dec39704ea)) (q (w 0x15e25dfc05f00c2 0x2d7c20145798a76 0x18c43198ab296bf 0x2f0633085a28c67) (w 0x53a5e1c2a50421 0x2efc5e14bc580a6 0x4e426e830d0616 0xa945e282109787))) (q (q (w 0x133a5e3c30d0616 0x138c5348bc994fa 0x2f2e24f868b079e 0x1e6c55fcabf0d75) (w 0x2f3643488511102 0x200c181866509a5 0x197c1814bcf8f4e 0x223c3d386cd17a3)) (q (w 0x20ec41e886910a2 0xcdc28e8ae297a7 0xdc45dc4ae381f2 0x160a5eac395072e) (w 0x2f662988bd7892a 0x14025e9cbd30b41 0x2a7435d450182b2 0x18545edc4bd153b))))))) (q (q (q (q (q (q (w 0x21a44174bdd8766 0xecc0e98ab297bf 0x1fd441784bd0b2a 0x2f8e56e859297c3) (w 0x2f964ca86db131d 0x2f2a5f3c8511079 0x1b6c51b4be98a3a 0x2fb636d892e97d7)) (q (w 0x2fbe4bc86db12e5 0x2c125f8c55d0b01 0x2fd65e18bf38272 0x160a5fbc5590b01) (w 0x14942be4bf98a66 0x1c625fec55317f7 0x69c06587471116 0x92c21381570162))) (q (q (w 0x205c43187850fca 0x7d400586fb0dea 0x20da065c1b503de 0xb3c319471996e2) (w 0x14045c886670c2a 0x223c41f885f0d76 0x21a440f887b1016 0x1ff440088051116)) (q (w 0x1a64345858509a6 0x2a6c42b47858a9e 0x2c168866705d2 0x109c3f288630dea) (w 0x124424a843b09ea 0xf241e983d90826 0x1a6412e8bdd0f0a 0xdac1b88a3d04b6)))) (q (q (q (w 0x26dc497835906ea 0x16144da892d1452 0x147419b849f0d16 0xa74108478581f2) (w 0xfc3c283950612 0x23d4529802102a2 0x4ac583813511a2 0x2c6c4fc81150262)) (q (w 0x75c4c78bc3178e 0x28ec50b85fd061e 0x279c49789b712e6 0x19a42dd82151456) (w 0x1e16337866d0cd6 0x73414e81350421 0xfca402c3090616 0xef4006841309aa))) (q (q (w 0x14ec08984290856 0x54428180e7031a 0x22c2c08583029e 0x21458c48578936) (w 0x26541878978911f 0x29ec18789929537 0xc3c4b54b718cd2 0x1b6c5b84bff930e)) (q (w 0xb2c15186d31536 0xe44139880510ae 0x19b43348215072a 0x14045f04c018cde) (w 0x1334258865f05a6 0x202440085930606 0x21fc434882b0f52 0x1d243a5888b103e))))) (q (q (q (q (w 0x2e6c0d387470e9e 0x7cc2c2862b0c52 0x2e6a258c121093e 0x69c1e98809815e) (w 0x21443a58bcf0356 0x168441d883d10d2 0x48445c81b50962 0x142c4b3843d0a66)) (q (w 0x226429e855b14c6 0x97416385810b06 0x25bc46e8a5115fa 0x25844b8890112be) (w 0xd640f9830f1206 0x2afa5e7c37b0b0a 0x1e6c45d833701f2 0x21a442885331102))) (q (q (w 0x20bc4188a630a16 0x2bf42ca85810b06 0x25744be898d03ae 0x22043468bce9103) (w 0x161430786db1536 0x19bc3358b7117fe 0x147407c8bcc957f 0x235c4178831066e)) (q (w 0x24ec0eb8b1b0b2a 0x183c36d89791386 0x1b6c50e482f8b0a 0x2c925e7c82f179b) (w 0x55c0aa80ad015e 0x2b60da81a70356 0x1c8c0658b9b01c9 0x7bc056874910fe)))) (q (q (q (w 0x1a7c1e9821d0c22 0x2e442d0865f0c96 0x224441f85950d9a 0x1d3c445881f1056) (w 0x22b407c80ad0e8e 0x97416388d50042 0x153c3138115160e 0x2c6c2c2868b093e)) (q (w 0x23e45218bc704b6 0x28c44df8a1b13fa 0x24dc5198935137a 0xdac5e78a7b0de2) (w 0xbc45fa837306ea 0x19a410a829f157e 0x30041ac866f0cd6 0xba432f86cc8197))) (q (q (w 0x222c40f87951122 0x189c05687470e9e 0x8412e80f90a9e 0x235447c8a430d16) (w 0x27f408a8b0706ae 0x2f1c5ea837306ea 0x26fc5b888ad1786 0x28cc49a89bd1462)) (q (w 0x85453d86f1126e 0xcac1ac866f0cd2 0x287210ec397064a 0x1aea325ca9b105e) (w 0x214443d87a717a2 0x168441b883d1116 0x16140da84b10242 0x12c634681f30c1e)))))) (q (q (q (q (q (w 0x10f4258837b11b9 0x156c531850b12ce 0x16042c188b90a7a 0x294457e8bb904ba) (w 0x24044af896f1132 0xc3c481896112e2 0x2ffc2c2860f1102 0x1b6c325837506f2)) (q (w 0xe5c1958857043a 0x19b433586690196 0x32e60083590cde 0x1b6c4c0837513d9) (w 0x32c4b289eb061e 0x19bc3c285fd1802 0x16ec334866b0cda 0x289a065c2150d2e))) (q (q (w 0xc3c4c483750db6 0x12d210ec66f12da 0x192e52784b194fa 0x87451047238a3a) (w 0x25b41878988843b 0x8741ca866f100a 0x19a4512421d842a 0x16e2065c0cb043a)) (q (w 0x7ac312821d8792 0x122411586530802 0x2bd42c1482f80de 0x189436848378b02) (w 0x12643298a63107b 0x1b6c54d883708fa 0x2b8c45d882f1136 0x1f6442687f70f36)))) (q (q (q (w 0x20c443f88510ee6 0x2d445a18599105a 0x263c4bf897d131a 0x2ffc18781d71302) (w 0x101c52b84cc906f 0x127c27181210d1e 0x156c2b1896711ba 0x22642be806f0a7a)) (q (w 0x12d2440c499089a 0x214424f84e30fee 0x194c26b884f12ce 0x1b4428586250b52) (w 0x12c252bc5bb0afa 0x1a3c2c184cd0a16 0x237424f84e30242 0x298c2b189671102))) (q (q (w 0x16ec52b853d0ab6 0x2a6a258c97112c2 0x12c64ae84b10db6 0x138c090868f0c95) (w 0x156c46e8967093e 0x142c36d8a9b15ee 0x11f42c085830a7a 0x2aec5a7860f0962)) (q (w 0x20dc4b2897312ba 0x16ec3488b7117fe 0x19b434b85eb0bca 0x16ac18444b18cde) (w 0x25e2325c3750da6 0x2fbc53d48378db6 0x29a252bc66f1103 0x3b428e88510fee))))) (q (q (q (q (w 0x16640a888d71062 0xeb43078a4d1772 0x270c51b89ff03ae 0x234255fc6db143a) (w 0x127c27186870e46 0x27e451e8bb9075a 0x1c8e55f8a2b142e 0x274c55fc6db13b1)) (q (w 0x27b2391c72315eb 0x2c6e4f38afd8db6 0x3e453f47238e46 0x138c34388d5099a) (w 0x290c5dc83ad093e 0x27ac50d89d713fa 0x23e2391c7231466 0x2f0e4fe8a430a9e))) (q (q (w 0x153c5e7c6db11e9 0x2f8636d89f897a3 0x2db43fc4bd197a2 0x75c1d6860f16db) (w 0x276450e89ff14d2 0x2f0c5e88a3d13da 0x344285815101da 0x1c8c29e85810afa)) (q (w 0x4ac09c82cb14ae 0x9cc0e6820b022a 0xe445c483090616 0x17942dd8215072a) (w 0x192c33686690bd6 0x2f52391c6970962 0x22bc46b8a57858e 0x1fdc3cd882f15c6)))) (q (q (q (w 0x21443b987d9109a 0x1664416883110fe 0x75c1d6860f04b6 0x276450e893b146e) (w 0x96a416ca3d13da 0x1b6c515482f94ae 0x1fdc3cd8ae294af 0x300656b84bc97a3)) (q (w 0x2d4c331866105d2 0x3e45e888511062 0xeb436d88d10a3a 0xc325a9c21503ae) (w 0x4e42d6c4dd0b5a 0x301636d8a169807 0x2d4e468833716a5 0x20be52b86db105e))) (q (q (w 0x20bc603c6db13a5 0x1b6c4f3482f980a 0xc32417c82f1813 0x23a605c1eb022a) (w 0x52c18680530066 0x2d4c4e94c0d829e 0x16e25a9cc090db6 0x26cc21883a50c86)) (q (w 0x96c5dc8bbc9813 0x2d4e5a98c04981f 0x295c5a98b15181d 0x4ac09a83051812) (w 0x20b45f6882f181a 0xdc41b58373042a 0x21a43a580ac905b 0x8440088ad11aa)))))))) (q (q (q (q (q (q (q (w 0x2c1c5278a4d181e 0x5440a581150256 0x26fc51889bd126a 0x28cc12d825d11f2) (w 0x1914366482f926e 0x166459e865b162b 0x21fc40f888d1066 0x3b425d87f30ff2)) (q (w 0x138c343849f105e 0x27f45218bc3075a 0x1bc451d8a1b13ae 0x17942dd882d13d6) (w 0x192c33686690bd6 0xdc41b5837306b2 0x1a5c2588c030e46 0x19bc258864b1102))) (q (q (w 0x214441844b18d2e 0x53c019814a8e47 0x52c0808a4c905b 0x12c4065482f829e) (w 0x12c614e83948197 0x22061a38b5d06da 0xe441cb82c706d9 0xb0c05c82b0911b)) (q (w 0xd1c5ae888106da 0xb1c1cb40b9911a 0x2e4c1bc8a5116ba 0x220613b83968563) (w 0x207c331879d05d1 0x12d441887f9167a 0x2f4428e80f910a2 0xc22526c1d7075a)))) (q (q (q (w 0x2f042674b538416 0x303e32b88649813 0xdac12d4c118996 0x30561ba83089827) (w 0xd6019803505dd 0x28da60bcaeb0971 0x1741074c198db2 0x263a60dc2a5060a)) (q (w 0x1b7c4c74c1d8dca 0x274a610c995183f 0x1ff2611c9f9079e 0x133c2cb8b87970e) (w 0x30962c283cf075a 0x28fc613c6db1471 0x2632615ca411853 0x2b42616ca2f0626))) (q (q (w 0x1542db4ad1853e 0x30c636d8a40985f 0x28fa619c34b1325 0x2b3c1e34c358db6) (w 0x2f2c4ea4b9d973a 0x16e451185fb173a 0x290452883950546 0x26ec1a38b5d184e)) (q (w 0xb540aa80e4986f 0x1f9443186f50016 0xecc056854d084e 0x1d3439384bd076a) (w 0x213c27a88510fee 0x11f424a86530a76 0x189436785810afa 0x2e7227ac359093e))))) (q (q (q (q (w 0x13d627a85b90bf6 0x17fc5e585b71445 0x175427a45fb93aa 0x97451c860f0bf6) (w 0x286461b839114a2 0x26ec51686a7042a 0x234c28e89311372 0x309c52082b11156)) (q (w 0x23dc4fd80ed0cf2 0x2bfc020805d00be 0x43c5578a6d14de 0x2c0c0a881150216) (w 0x26444dd82d9029e 0x13d66138a408563 0x101a37acb8f05dd 0x30b415847278912))) (q (q (w 0xa8c36942b18196 0x29443f2c3950e9b 0x28e436d8a41109f 0x1bd2537c34716ba) (w 0x8545378397006a 0x113c2c146f5828a 0x1bfe37f800a94df 0x6140c380931735)) (q (w 0x19e437a4aff836a 0x1bd615880cb185a 0x1362581c1211795 0x4842fd4b8f8ab6) (w 0x2b1c47b8b8f13f6 0x85451c86db1482 0x2bfa2fdc8d30a3a 0x2c40578b9b0672)))) (q (q (q (w 0x1d043a581ab034e 0x19e42fd4b8f836a 0x294c0298055009e 0x41c0808aaf14da) (w 0xb6437a814b01da 0xac406589911376 0xac60378406809f 0xcac2fdc3590721)) (q (w 0x13c1898c1c8deb 0x29e41898992809f 0xc22027c04f0cea 0x2d745cec3710962) (w 0x52c0a88b07006a 0x20bc5298c0c985b 0x42c0808b07029e 0x28bc61689bb042a))) (q (q (w 0x20be02780cb1376 0xe5c177836b15a1 0x13c5ce8b5d0722 0xbc436c8b08986f) (w 0x14ec2b6857c9873 0xe94215843709ba 0x53c6068a530862 0xdac12d82c71872)) (q (w 0xe441cb837506e6 0x2d74083810b0202 0x19ec3538215186e 0x3036027882f173a) (w 0x30343058b691831 0x285a417c82f009e 0x28f2606c5df0bb2 0x14c1864c198dca)))))) (q (q (q (q (q (w 0x42c5368b07029e 0x19d44df8a33185a 0xc32027c04f105e 0x1b7c521482f841a) (w 0x96c3378a2e94db 0xe5419e834706e2 0x2d72616c2b3072e 0x30de1cb839506e2)) (q (w 0x28ca616cc2d009d 0xdd451b8c398db2 0xe5c1ca8c370696 0x28f415e88ae986f) (w 0x13c1598c369877 0x29446184c2d985a 0xe543378a2f1472 0x13c1598397068e))) (q (q (w 0x263c09088f4986f 0x30de61b8a78987b 0xacc1cb8c1d1865 0x13c6168c370626) (w 0x13240cf8184809f 0x21fc43487ff0e82 0xdf20cfc7f30fea 0x5d40d3437d8706)) (q (w 0x1fc43a584bb096a 0x1ff4400888b10d2 0x127c27183ad099a 0xc2c152830c82eb) (w 0x1ff62c285a08707 0x50a60ec55b09b5 0x100a616c00f001a 0xa9c0d94b6396c6)))) (q (q (q (w 0x168a153c381060e 0x30ce1e783818b0a 0x157c04f8b8d16dd 0x27e18486d514c6) (w 0xc2a5b7c68b1865 0xaf451d4c3386ea 0xaf44524c37915a 0xaf44f348a59442)) (q (w 0xdb41ca4c3f9146 0x310e2718a4e9883 0x2e6241dc8691075 0x2fca622c4e5093e) (w 0x1b6449b4c4785e2 0x305449d86751893 0x19bc4994c4b839a 0x3132625cc4b189b))) (q (q (w 0x13c62589070626 0x312e36f8978809f 0xe5415189730da6 0xd3c1a0825b06e2) (w 0x313e027831512e2 0x31464bb86e512e5 0x313e18a804f189e 0x7a629c53d0af9)) (q (w 0xd0412d4c5580a6 0x1b644bb4c57869e 0xdd4625897298b3 0x313c02783150722) (w 0x53c4168c54989f 0x28c24c8b6a98ab 0x10ec5c683e1011e 0x156412d813b0422))))) (q (q (q (q (w 0xdc462a80530aa6 0xc3426d837306d6 0x4e40a7882d0616 0x28fc5ce8c5696d7) (w 0x2e625c6cc4f145e 0x9541ab4c5581f2 0x309c5c64357849a 0x294c5cf4b8d989e)) (q (w 0x134c4ea83a70792 0x1fc44008a69097a 0x1d1c3a5888b10d2 0x234c21d80f9015a) (w 0x142c29a85310a46 0x26ec5178a2d0d7a 0x30d424f89311372 0x97416382771156))) (q (q (w 0xdac1b88a3904b6 0x2e341cb839106b2 0x25d451786870a9e 0x23dc0958115009e) (w 0x26ec58380210262 0x1d3462b4801989e 0x1b5424c8a628e9b 0x9cc5ce82cb013e)) (q (w 0x29041ba8391072a 0x4c451782151002 0x313c4dd8b07026a 0xe445d28394813f) (w 0x2904400c375173a 0xdc261852d1852 0x27a4086815100fa 0x26ec10a8b07013e)))) (q (q (q (w 0x315c6144037989e 0x313c51780370706 0x294e24f8bb4813f 0x1d2c0c380910159) (w 0x1042531c1b50e82 0x75c1d38a190bce 0x1dd43fa822b097a 0x3342418b9a8eeb)) (q (w 0x69c0d58177015e 0x6d438d874b14c6 0x16ec1d38410815f 0x5de3fa8775097a) (w 0x2545cd862f0535 0x6d40c28187033a 0x120e34f8500833b 0x28641da83b31645))) (q (q (w 0x28b41d384110bce 0x16c2208c9311372 0x21fc3b9822b0b76 0x120c20884bd0fe6) (w 0x2bc08f819d05ba 0x21a43a0878b1016 0x7ac2c0847702ee 0xc345e383df0922)) (q (w 0x5406e845b011e 0x44c469843b093e 0x14d4298852313d2 0x85435e850b0a5a) (w 0x24c44dc89bb145a 0x153c51c83590566 0x9dc12e837311ee 0xdac12d82c71156))))))) (q (q (q (q (q (q (w 0xe5c51783830722 0x52c076882d013e 0x13c4ba814f00ca 0x313c6148037189e) (w 0x27c6198a40813f 0x132201bc037189e 0x2dac4fd409f879e 0x85451789bb006e)) (q (w 0x2fbc4bb4037989e 0xe541ba8669009e 0x2be01b80cb0566 0x30dc61d86db0f09) (w 0x13c2f58857114a 0xe5c34b866d0cd2 0x16620bbc0cb0566 0x1f6441984070c9e))) (q (q (w 0x1fcc3fc887f103e 0xeb446a80f90976 0x28ec4eb8bd509c6 0x127c1598a331436) (w 0x138c52688d0833b 0x28ac4e98a1717aa 0x8ae24f83970656 0x10461ca8375157d)) (q (w 0x235a241ca4d1799 0x2fac5ea45018db6 0x104427184830a02 0x127c0bb819d0456) (w 0x1a5c2dd866b0cd2 0xe541ba821f0446 0x32c15983970656 0x1d42057c0af006e)))) (q (q (q (w 0x2c6c4f541778f82 0xacc1ca8375015e 0xdc334866d0196 0x1a5c6018bf4815f) (w 0x2f844ff419d85e2 0x27f41ca83750447 0x32c0ce82b30cd2 0xde10a8037015e)) (q (w 0x2be4ba831312b9 0x8ae18a830f1321 0xaac62b40af815e 0x22c24d885701b2) (w 0x1a5c1cb83950bd6 0x183c5b684b48823 0x22e45ff8b4f0a3a 0x2a6c528834d0cd6))) (q (q (w 0x138c33489770db6 0x12ac24f841112c6 0xe5c1ca821f12e2 0x25cc15e88990566) (w 0xdc05780cb044a 0x19b44b24483809e 0x13c01b80af0906 0x135c2d486d08907)) (q (w 0x1b6c54d862f8ab6 0xaf444c84110bfa 0x2dc4335866d12e6 0xacc34b848312ce) (w 0x2bc10a89710196 0x314a241c04f006e 0x19b44c0464f8a16 0x2f441a688ba8e37))))) (q (q (q (q (w 0x20c454d885114a2 0x10445a885990db6 0x19b45ff8b431302 0xaf444d8b710cd6) (w 0x8941ca8397131e 0x32c4c682b3043e 0xdc0578483061e 0x2fb449b4037809e)) (q (w 0x87e49d80cb8cd2 0xc3c4998907182a 0xdc0e68903062a 0x1a045664037809e) (w 0x109c59487c4809f 0x177c4e942258772 0x4c454a44118bc6 0x23e409089928907))) (q (q (w 0x96c1bf86d48e83 0x1d463728a6c86ff 0x1dd64eb83ad1435 0xee01d827b03cd) (w 0x29720f3c3790da9 0x1645bc427b88f6 0x1e160e68c1a80b3 0x18fa01dc1cb0075)) (q (w 0xe941f9463f8c16 0x1906305864087e7 0xfba1f8c3a507e1 0xe8c1e343ef874a) (w 0xf161d183c4878f 0x84a107c1cd041d 0x7341084213839a 0x190e30586428423)))) (q (q (q (w 0x188a310c6090c41 0x72c0f446238c12 0x1bc633486f083d3 0x18723c5c1cb15a1) (w 0x180430d461d8c02 0x186630086188c37 0x7fa0fdc1c503f5 0x7140fe41ff838a)) (q (w 0xb5e0e382d683fb 0xf6a1dcc39b0771 0x180c31b43db873a 0xede1cd83b68c6f) (w 0x18d231cc6030c71 0x18142c346358c06 0x77e0e181de8b0f 0x2b120f0c1c303c1))) (q (q (w 0x1ec57d413d827a 0x1fd649d8b088fe7 0x29123fcc5c116dd 0x1a2c523480b8d16) (w 0x9f6304827c9063 0x2e4242bc51917b9 0x180c31948a58d0a 0x26ee1278bbc8c67)) (q (w 0x2fd2522c68d17a5 0x1a2c6124a4785e2 0x296e0e18a5a94bb 0x2a37dc6fb0015) (w 0x1be400546f38de6 0xbe381802e8017 0x39237cc72101c9 0x1ca407247038e4a)))))) (q (q (q (q (q (w 0x39639580e48e43 0x92a392c77d0495 0x1e0c12547298efe 0x9be3c4826e8497) (w 0xb5a14dc78d0535 0x1e4c16b472b8f22 0x1df63d6832285af 0x109a191c7af0645)) (q (w 0x1f8c213477f8fc2 0x1e263f384268f07 0x109a3c6c7e9084d 0x20942c344278fd6) (w 0x1e4e41485868f23 0x161a3d6c8230b0d 0x20842c347af904e 0x1f8642c86668b0f))) (q (q (w 0x199a3f1c85b0ccd 0x217c33347e790c2 0x199e42e86668fd3 0x1a923f5c8750d49) (w 0x21dc352482190f2 0x1d1e44587468d4b 0x1df237cc88b0df1 0x21fc017477d9116)) (q (w 0x1f8643f87e0805f 0x1c0a38ec8510e39 0x21a43f1470390d2 0x1d3e40f874e8fc7) (w 0x1d12390c81f0e41 0x1f0438f47458f82 0x3963e080e48e3f 0x1f3214dc7c10535)))) (q (q (q (w 0x21c439247c190e2 0x1dfe438877e8e4b 0x1d722c3c8710b0d 0x21cc379475d90e6) (w 0x1ca643987288de7 0x1eb23c1c8730f05 0x218c38747ad90e6 0x1cbe431872e8e1f)) (q (w 0x1da23afc8630ebd 0x218c3e2476990c6 0x1f3643187d08f8b 0x1d823c8c8630f21) (w 0x21243e347619092 0x1f4642487d28f8f 0x92a005c8490015 0x21243c4424b9092))) (q (q (w 0x1cce40b87328f13 0x1bea3e4c8170f91 0x205c3c646fb902e 0x1ef63df87bc8f1b) (w 0x1d9238bc7bf0e2d 0x1efc3b747658f7e 0x1ed63df87b48edf 0x7a3acc7bf0eb1)) (q (w 0x10c400f47bf9366 0xe8e1d1801e8863 0x7a3e9c909003d 0xe6400f48179362) (w 0xe961d2801e8733 0x7a215c42b003d 0x250c00f4437886e 0x208e4d4801e903f))))) (q (q (q (q (w 0x7a412c999003d 0x26fc00f4827933a 0x21264e1801e9053 0x7a428c9b7003d) (w 0x25f400f48599342 0x21764d6801e90b7 0x7a42fc9a5003d 0x227c00f486192c2)) (q (w 0x7e45f801e90c7 0x10ea00ec01d0875 0x4c21d4869921a 0x6600c843a8027) (w 0x1efa21dc92b10d1 0x7043e947bf9256 0x205e49488168fa7 0x1e4a1ccc90b0731))) (q (q (w 0x7243d747938392 0x161e0e485868f5f 0x1e423d6c1c90f59 0x23fc40f47918392) (w 0x208e4908822903f 0x209a412c9111049 0x24dc4144827922a 0x212649d88489053)) (q (w 0x2162428c92f10a1 0x241c42d48599232 0x2176492885c90b7 0x218242fc91d10bd) (w 0x225443148619206 0x7e45a801e90c7 0x26ea3a6c38b0e99 0xcdc5264869869a)))) (q (q (q (w 0x21ce2e08a5c90e3 0x166243ac1d71715 0x2b2c171487783ae 0x21e65698a5503ae) (w 0x4c00c801d15a9 0x4ac1d1487f945e 0x4ac56a43a3826a 0x1bc118488b826a)) (q (w 0x225633486f113ae 0xbf244fc2070b6d 0x67c5e548bf8f56 0x127c07c833718aa) (w 0x620cfc51d079e 0x7a2484c5550abe 0x17bc3f9823d04e2 0xdf4185490d8412))) (q (q (w 0x139427589c486fb 0x98c2228ab29257 0x250e2ca85970c02 0x25864b183cf12d9) (w 0x132c25383d10ded 0x15243c6497d899a 0xeb44ec49998a9a 0xe9420a499d943a)) (q (w 0xe8e09581350746 0x26864b985d112d5 0x269650e85d11479 0x26a64c385d1131d) (w 0x26b62e885dd1395 0x26c650d85d11475 0x26ce34084e5149d 0x26de2df85d11441))))))))) (q (q (q (q (q (q (q (q (w 0x1be616881550df1 0x67e271868b033d 0x2c40d388090355 0x2e0453340b18356) (w 0x4ac40f41ab859a 0x4ac4304809826a 0xde41ca49bb826a 0x304a3a6cc570e9a)) (q (w 0xe5c1c882c3058e 0x270e1b88394937f 0x29364df8c570586 0x34a3a6c74d0721) (w 0xeda52ec29f0556 0xec0cb4a638f86 0x12845914a6d85de 0x12142034a958946))) (q (q (w 0xbbc0e785969537 0x12fc25a80ed0cc2 0x2c92562ca9714aa 0x96a565c1ef03ea) (w 0x1682566c2c70586 0x2b462c2862703e6 0x1b4257dc1f30ff9 0x8a2583c6250a7a)) (q (w 0x22aa584c1c50386 0x2c8e4998a2f159a 0xc2a594c2d505f9 0x175450c4b4386e6) (w 0x142c5744b6b8bbe 0x26541bd88de96db 0xdcc1ba88fa96df 0x159443f4b6f96de)))) (q (q (q (w 0x2e2e33282fc9703 0x168a5c6c0650461 0x1a245684b9183e6 0x2e7e1ee84d095a3) (w 0x21225d2c1f105fd 0x2ed651b80130032 0x2ef62c286270b3d 0x70c0e48595123d)) (q (w 0x2f760b7819497a7 0x164a0d3c177034d 0x269c4de8be18c1e 0x1eea5f6c39b0742) (w 0x92e18c83690496 0x1eee1cf839b0969 0x18043bf88430c35 0xafc392878e97df))) (q (q (w 0x1e3e1ae82fa857f 0x1e3a5fac2630c35 0xe1436a478f85a6 0x306e30285949827) (w 0xbe2612c6630b45 0xbea613c28b0512 0xecc3824c3b8516 0x12c2d147058c2a)) (q (w 0xa3c14487fc989f 0x1654391886a98b7 0x317633f85850d2a 0x317e1a5834911a9) (w 0xda2627c049189d 0x16142c94c61863e 0x110c224859898c7 0x319e33a8a3098cb))))) (q (q (q (q (w 0x23e2634c3e10b61 0x19fc1c04c6b870a 0x306e3008c1a8703 0x208a636c0290459) (w 0x31be009801d0032 0x2eda638c7dd10d9 0x21aa5dbc34b126e 0xe92639c69517ce)) (q (w 0x6442c4c75803a 0x31de4fb801d0026 0x2bea63cc4a10969 0x196c35d4c7b8d1a) (w 0x2d841164c7d8b2a 0x31fe2c281f30b2e 0x170c57d84630b45 0x2bee0f9868d0b0a))) (q (q (w 0x1dc2420c7ab1081 0x745da470b8e16 0x2a0c3f84bb5946e 0x2d662f08b589903) (w 0x2e45c982ad16b9 0x1b4451b40b9911a 0xf8c63a4c838c16 0x644284c7587ba)) (q (w 0x1052642ca2b003a 0x83a643cacf078e 0x83e2db85b10552 0x1b44644c2ad0c81) (w 0x125c2094c8b8daa 0xbe2040c081077a 0x18542c944979082 0x1eec4cd46158756)))) (q (q (q (w 0x20cc57284b4991b 0x32461008308991f 0xf5e1eb81f90b45 0xf5a649c56509ad) (w 0x2c742d943d78d1a 0x11d41f84c958b62 0x13541f74c978b52 0x5ba64cc05f08e6)) (q (w 0x1ba44aa4c9b81d6 0x1a5c2078582993b 0x12442c04c9f829e 0x256a651c5611943) (w 0x148c4ac86db150e 0x125400985570afa 0x17ac65183f30826 0x2140a8803f0d2e))) (q (q (w 0x4a40978133103e 0x2fa652c95512a6 0x329e0d881af0556 0x72654c4330aae) (w 0x1b6c4ac4cab9946 0x256c4aa8bd9195b 0x32ac2148ca70ac6 0x22c40f80e91952)) (q (w 0x20b40a5814f00f2 0x1c0a652c953194a 0x19a41ab470382aa 0x1b4c4ad4ca785b2) (w 0xd444ac86db1953 0x255416582a3194e 0x329e1c8839504e6 0x157c655c6410da5)))))) (q (q (q (q (q (w 0x315c4ac86db12b6 0x23fc4a98ca70586 0x17ac1ca839112aa 0x4c0894ca78d2e) (w 0x39c1ab852d0a46 0xb2c0a8814f031a 0x126c2488495081e 0x9cc65385810afa)) (q (w 0x254c1c88697072a 0xacc1ca418d85b2 0x634337893c994f 0xf1c2298582831b) (w 0x15c0604caf8826 0x2aa658c4790556 0x9d401c84570316 0x53c65880d501b2))) (q (q (w 0x22c2c0858302a2 0x11cc1f9418b8936 0xfc20984d51963 0x32ba659c0e7103e) (w 0x3402f84130982 0x32be0a8814f1966 0x1a741e981f71565 0x1f8c26983030d36)) (q (w 0x3e45c78b210f4a 0x7421e8533116e 0x256c528855f04ba 0x256449e82cd0db6) (w 0x23f44a986690cde 0xd6447f89511282 0x140c285853d0b0a 0xe5a659c49f0d1a)))) (q (q (q (w 0x32d612783250596 0x2f1e47f8809178d 0x25244a381211965 0x24fc1c4855b0cda) (w 0x21403c881f178e 0x25542c08583195e 0x25342f5894f11b6 0x32d444b86970be2)) (q (w 0x156c0a1418b8316 0x2f1e1ba86d11212 0x32b64ad86691959 0x5440a780e7178e) (w 0x124424a840f0c82 0x17ac4aa89530316 0x19a44ac418b8d2e 0x62c1bc8cac978f))) (q (q (w 0x62e4aa8ca5031a 0x256c0c6c6df12a9 0xc4449f8375195b 0x62c4ab8675127a) (w 0x32ce03c881e995f 0x32d60a5814f0202 0x52c0a780ff1965 0x542659c88f1012)) (q (w 0x32d465bc0850216 0x32e63728954996b 0x2ec652883471761 0x32bc65dccb912b1) (w 0x32ea657c18b12ae 0x24fc188893d0cea 0x52c0a880851012 0x2d7265ec18b12ae))))) (q (q (q (q (w 0x1b5c1c883950546 0x1b64529895b0a7a 0x4dc341894909ca 0x22dc40f893f0a3a) (w 0x41c0808809022a 0x24f45568cb7196a 0x62c4ab88ff12a6 0x32fe65e80ed195e)) (q (w 0xfc2d785ab0829 0x51440486d3100a 0x23fc4a9837d182a 0x14742728a52828b) (w 0x4344a489470a9e 0x3b408a88090272 0x5144ad830b0cfa 0x22dc1c8839504e6))) (q (q (w 0x32fc188893f1966 0x32bc46d818b12ae 0x1b7c6544145997a 0xe5462b82a312aa) (w 0x32bc0a289590722 0x62c4ab88ff12a6 0x6c423c8b78828b 0x3a41b981ad060e)) (q (w 0x53c03c808b103e 0x6b6098882d0296 0x32d4094812f103d 0x24fc188893d196e) (w 0x62c4ab8145035a 0x62e29e84c8828b 0x53c0898015011d 0x1d320d6c82d0296)))) (q (q (q (w 0x23fc656847986ea 0x16ae334895712a6 0x24f4188866912ad 0x16ae2d5893f0cea) (w 0x1aea2d6c5ad148d 0x196c16e8a4f0c9e 0x22142c985990caa 0x1fdc57286570e46)) (q (w 0x127c27184bb0fe2 0x19845ed42dd875a 0x197435d46558cb6 0x1c8c5728883097a) (w 0x19543a6c5931066 0x41445b83370a3a 0xb744a48137103e 0x39c08a866f127a))) (q (q (w 0x17fc0a8814f01da 0x16ac4ac89550c1e 0x5144a2894d075a 0x2de657284bc9107) (w 0x1aec2c9865d1066 0x1a5c4ab4bdb8caa 0x52a656c6e51953 0x220c6564caf8272)) (q (w 0x220e2d5895912aa 0x24fc188866d12ad 0x53c556810d1012 0x2026441894702a2) (w 0x202433586e512ad 0x20264aa85ab12b2 0x20242dd85dd1951 0x20260a2894512aa))))))) (q (q (q (q (q (q (w 0x16ec34b869312ad 0x220e36c89588d27 0x2564556c6db12a9 0xeb42014ca98b56) (w 0x32d602a83f09967 0x32f626d84dd0ab2 0x1272550c1331541 0x11ac096881f00fa)) (q (w 0x160426d805f089a 0x30ba65fc57d09ae 0x17744aa4c2f80a6 0x19ac65c89569983) (w 0x32b2661c5ab12b2 0x256434889550bfe 0x32b666181450b56 0x1f6416f8a550b31))) (q (q (w 0x1224090840705ba 0x2e5c1bd889711b6 0x138c47f89530722 0x22da662c60f075a) (w 0x4845dc82dd01f2 0x2eec36988db0c7a 0xb72663c8ff12a6 0x236c45b812101f2)) (q (w 0x331c1bc837b1772 0x183c325893f198a 0x23fc4a989550bfa 0x19bc49e894d128a) (w 0x330c65689570d2e 0x1942d58959028a 0x32a44ad86931012 0x16ae23584d685bb)))) (q (q (q (w 0xb744a4855b197d 0x20240a28ca912b6 0x19b46568956828b 0x25520a2c145128e) (w 0x84216ec94d0ba2 0x18603082a90b5e 0x25522d7c07d02a1 0x20264a586938dd6)) (q (w 0x32744ac4ca9828a 0xaa41084c9d8cd2 0xc2c184864b026a 0x255a656cb690d2e) (w 0x5144a58ca9193a 0x32fe09c84dc9953 0x1b4423a85a90c81 0x2ee20f3c4d703ce))) (q (q (w 0x1372427c34d109e 0x11cc1f84cc3881a 0x53a662c4dd09b6 0x332603a8cc7825e) (w 0x332e31483cd0b3d 0x26ca666c69312ad 0x1440a84ccf8242 0x2c1c2cf4cd18296)) (q (w 0xee2669c3cf1016 0xe4266ac6ef0f86 0x2f044054cd786a2 0x33661bd83909783) (w 0x165a66dc6571885 0x2a5c52a84bb05be 0x202c53e8b4a85bf 0x337e3458a4e99bb))))) (q (q (q (q (w 0x3052670c4770c81 0x1741084ce38416 0xcfc5668b4899cb 0x2f862c28be099cf) (w 0x2232674c68714a5 0xa8c5dc4ce799ce 0x2d241bd83910dae 0x33b615186d699d7)) (q (w 0x12fa677cbe30975 0x1652678c4ed075a 0x12e2679c5850b7a 0xbea27dc4f709f6) (w 0x1e2a67ac1c5038e 0x1e2e1cb83910652 0x219267bc6991379 0x141c2be4cf994b2))) (q (q (w 0x79c34b4cfb8a0a 0x79c36e89c083cf 0x33ec4d18669137a 0x20c58c41e78a0e) (w 0x33fe2be89a299fb 0x34062fb85ed07e1 0xe62681c5150f75 0x12144da4d0581d2)) (q (w 0x2382684c3ff1a0f 0x2cac09089c1150e 0x340c3f88657099e 0x26f4336899b09c2) (w 0x141c1cf839d0cd2 0x25ec0f3899f0d1e 0x79e282850719fe 0x2cec685cad705c9)))) (q (q (q (w 0x343e37589b49a1b 0x344636b82af0365 0x33fa682c10d1a09 0x14140f389b91a1e) (w 0xefc26141e78a0e 0xe7453841118222 0x69c40343bf873e 0x29e0538a5e834f)) (q (w 0x26bc1cc816b0026 0x15ec24a801294bf 0x29c6099855d14ea 0x15ee2ac84910af5) (w 0x29c40b5810514bd 0x29c62bd89af0732 0xe7c1ce81a709a5 0x100c2f18940834f))) (q (q (w 0xe6c1ce80650106 0x33fe2af86d694eb 0x13941df8a7d0f75 0x156c2c047bb8d06) (w 0x23843dd899f1a27 0x4c1cc4af795ee 0xca41c84d15803a 0x5b468cc3271a2f)) (q (w 0x62607481891a37 0x32823c5c78b05dd 0x1b944da4d1d8ab2 0x346c29a8d1f937a) (w 0x267c3dd88e09a37 0x3486075814a8f77 0x346a691c0f905c9 0x268a0c4c1891a42)))))) (q (q (q (q (q (w 0x79c0c48d1b9a1e 0xe742f184028313 0x1b644e04d218736 0x349e1a886bc9a4b) (w 0x542694c1150295 0x34b62018d2b80ca 0x542697c08d0299 0x29d2698c399010a)) (q (w 0xe64698899709e2 0x29d60a5815101d6 0x2e461d0839d1721 0x29c42bd8bd70039) (w 0x13bc27889a3132e 0x29c60c481e7135e 0x15642ae80eb14bd 0x343c4d1857d0296))) (q (q (w 0xe7c53884bb01da 0x297e0c481e70736 0x5aa538c6731a3d 0xe64082882d0266) (w 0x1fdc3ed8a7501d2 0x79c538899b14be 0x112c2368d1494bf 0x26bc2c1857d0986)) (q (w 0x29d2682cd051a36 0x14f426488030fb6 0x13941cf839d0afa 0x14f40768a8094eb) (w 0xe6c1ce857d14ea 0x267c682899b1a36 0x25ec34181e714be 0x19d468f41898312)))) (q (q (q (w 0x22fe45f880694bf 0x69e0908545034d 0x29d61d0839b06a9 0x26e2682cb851069) (w 0x1602698c1890cd2 0x1c2441a4d338926 0x137269bc2e71a6b 0x2bb269cc4db08e6)) (q (w 0x242c1c88397053e 0x1a3c2674aed935e 0x2bb269dc39f073a 0x1a3c0d34aed9a2e) (w 0x3e460082e4834f 0x52a600c39b073e 0x20c0a840e981d2 0x34f61f384d09a2f))) (q (q (w 0x34fe34685cf1721 0x1b526a0c2cd1505 0x2fb44da4d438652 0x351e076814c9a8b) (w 0x26d26a4c5c71369 0x34c44de89a30dd2 0x5bc64d80e89a97 0x1ffc52a8d4481d3)) (q (w 0x267c090868f09a6 0x14f42b1855b11c2 0x3a264dc39f073a 0x326c36a8d4306f6) (w 0x3a634b85bb0cd6 0x2fb44af8d411055 0xe841cf866f0cd6 0x353636d89b49a83))))) (q (q (q (q (w 0x25ec0748d4f9382 0x26f40c489b903ce 0x1fa2074cd4b1a62 0x1a241d0839f059a) (w 0x20f42cf41898d32 0x79e1d0839d15e2 0x1fa653a81d71a6d 0x20f626b805f09b5)) (q (w 0x136253ac6db1381 0x5ac00c813f07d2 0x4fe00a85350a62 0x4dc0a7805509b9) (w 0x17426e43e981d2 0x2be40b74d318b6e 0x6405d8ac69a6f 0x26bc0b6857d0a66))) (q (q (w 0x34dc57c8d43002a 0x352e07480151a86 0x141c2b18d1902dd 0x4bc69b4d19802a) (w 0x5468c8d431a96 0x1ba44de4d1981d2 0x18f45dc8b969a6f 0x69c0dc86d1113a)) (q (w 0x2a1c1ac88e102d2 0x26bc4858d430daa 0x3a400a815312f6 0x34644d183e9133e) (w 0x2d0453e8d0282a7 0x19a44cd89bd09c2 0x54c29e839d0cda 0x267c4bd8d191346)))) (q (q (q (w 0x33dc6a0415387d2 0x69e34b85bb0cd2 0x33de4e089b50d1e 0xfa44cf897b02a6) (w 0x346603b814e82a7 0x34ec69f81151282 0x32343f8865715e2 0x6ca6a0c4ab09c6)) (q (w 0x2ee05d8329025e 0x640b5816d0ac2 0x35044cd852b0a5e 0x544d7850b0a0a) (w 0x158c6a74d419346 0xca46554d438afa 0x11b40b7856d04aa 0x542be85830a0e))) (q (q (w 0x26f46a08d431957 0x267c4d589a30cd2 0x32ae65589a29a83 0x6246a1c66f12bd) (w 0x242426989c11666 0x6424885810a7a 0x5ac29a8533137a 0x26bc1ce8cab0a0a)) (q (w 0x268c3478015073e 0x23840908d41132e 0x16ec34b4189933e 0x2f6467d80189957) (w 0x26bc6a689bd1946 0x268c6a089970312 0x25ec07483e902a6 0x158c6518c8a9a97)))))))) (q (q (q (q (q (q (q (w 0x265c0c48d4b1382 0xfa407489a31a82 0x331a0c4c15312f6 0x2e42663c0e900f2) (w 0x134c4018be71956 0x4841ce839f0a8a 0x2a344a04b918d1e 0x267c66388e11722)) (q (w 0x54c4d5897b07d2 0x2bc46694b918312 0x341c6a483ff0fae 0xe7c1ce8b2b1382) (w 0x139c34783a10736 0xe6c1ce8d089657 0x2cac40187db1a92 0x267c5c8899709ce))) (q (q (w 0x54c4d5897b07d2 0xcdc17241538312 0xfa603c814e8313 0x139e0a98d0f1371) (w 0x62595c5e30d29 0x1414298816d0176 0x195c1df88e10afa 0x12ec54087f10a7a)) (q (w 0xe6c1cf89af073a 0x2ee27280150d06 0x3e44af834b0f15 0x22f44d780bb01da) (w 0x26e407486731336 0x139c4d1897b02a6 0x5b60c5857c8177 0x14d41a88aed0d79)))) (q (q (q (w 0x2ee27389a30176 0x62e283855d02d5 0xc9c1dfca6f0d79 0x62c0b780190a6a) (w 0x26bc283855d0ab2 0x4fc2be418b802a 0x267c0c58af9135e 0x139c4d180e90176)) (q (w 0x4fe16687e08177 0x34820c5c2cd05c9 0x141e2f1869518e2 0x141c27584dd133d) (w 0x14403b89410626 0x141e341806500aa 0x267c537c137029d 0x267a540c50709d6))) (q (q (w 0x2bb608a81371a76 0x22f416683110311 0x266c087810912be 0x1ffc3848a970976) (w 0x54457680ed100e 0xe7c2838a81029e 0xc9c1c845078736 0x4bc17e816906b2)) (q (w 0x296400a814f022a 0xc4419b82e50f2a 0x4244af88bd059a 0x1e434180ed021e) (w 0x24220b4c507132e 0xc9e2c1857d092a 0x270467d816b0a5e 0x5a40a4812f0db2))))) (q (q (q (q (w 0x265c03c8015135e 0x124400c41498a0e 0xc9c285853315ee 0x265c69289af19f6) (w 0x5a60a4899b0a0e 0x53c09b812f0f75 0x266c0b488bd0a3a 0x141c4cb80790292)) (q (w 0x142c2978c8c8293 0x2ec0a489bc82d3 0x54c4dc84e71346 0x1a5205dc97b01d2) (w 0x3452074c3130bb2 0xa941ca41498032 0x3a634180e882a7 0x26f20a4c9af0291))) (q (q (w 0x139434a416b8dca 0x139e032814e864f 0x1b7c0ef87610fd5 0x108c00385d10bbe) (w 0x99435689b5000f 0x2a641728695063a 0x2a5c3848a8310ce 0x3b425d87fb0fe2)) (q (w 0x1a0c1d0839b073e 0x266c4af8311059a 0x141e68584ba8847 0x5222ecc39b073e) (w 0x5aa3ddc5530ab2 0x108c05d819306a2 0x108e4da897b14be 0x26d4211853502d5)))) (q (q (q (w 0x2a6400386948847 0xccc3848a8310ce 0x1fc454b8337065a 0x3e425d85d90ff6) (w 0x1a0c1d0839b073e 0x22f2003c311059a 0x266c4da80070846 0x1e52f895f12f6)) (q (w 0x2704211c55f0b01 0x17664de81490db2 0x2a06236846f0dad 0x5aa003ca71000d) (w 0x14ac2ec416b8a5a 0x30022ecc52d0a42 0x2bde45e8aed866e 0x142c2988533137a))) (q (q (w 0x148c5fb814895f3 0x13944cf8af91a3e 0xc4416685d91336 0x13c424889968bb3) (w 0x14b4291899b0292 0x14940a44af9889a 0x2bb44cb88bd0922 0x26f4226850b09e2)) (q (w 0x5ac4da4af995f2 0xb342ec8af91336 0x2ec284416b8622 0x25ec52f895f02d6) (w 0x15ec0a445d9800e 0x297c4af816b0bb2 0x267c278899712f6 0x1c538899b09ca)))))) (q (q (q (q (q (w 0x266c272899f0f76 0x104a2bdc00714e2 0x2f5c2bd45d9810a 0x29c44cd84f1132e) (w 0x297c4af800702d6 0x2a340a2400792f6 0x17cc6a2416b806e 0x1fdc34b87230b76)) (q (w 0x2bb425e8037028a 0xe6c1cf82cd01f2 0x266c45e8d43137a 0x142c29585310a66) (w 0x1c4dc897b0b06 0x270464d81e6828b 0x2bc41ce868d177a 0x138c4cf41e7934e))) (q (q (w 0x16042c187bb02d2 0xdc3f480f9117a 0x17ac2f689971282 0x20cc57281e71356) (w 0x266c5f689a7059a 0x19b4334866b12be 0x1c4dc897b0cde 0x2bda0a2c5bb028a)) (q (w 0x2a0a0b4c50b0a4a 0x51434b41e78d32 0x269a0a2c0071372 0x19a43358bed0b7a) (w 0x1c34b89b88af7 0x1c2bd89b88fd3 0x350a2bdc1451056 0x265c4d38941167a)))) (q (q (q (w 0x26ac2f585e50bda 0x51441587e90af6 0x1c4dc83a10736 0x48458f8a66828b) (w 0x155c4e088e106ca 0x14f41cf839d0aaa 0x5160a289b48af7 0x2fb2140c2810c45)) (q (w 0x34fc0f589ab1742 0x1dec52a8af1045e 0x10043ef87d90fae 0x22742f082bd00de) (w 0x124c23589b5132e 0xe6c1ce81490922 0x1fa6353803708fa 0x257c4cd82cd02d1))) (q (q (w 0x1fa4337866d0a12 0x1c4dc80bb12f6 0x26f205dc037028a 0x1c4dc80bb0cd2) (w 0x1a3c2bd8d428177 0x1eec236899f0292 0x26e44bd80370176 0x267a05dc145000e)) (q (w 0x5a63dd855519ee 0x17b44de8c8b14e9 0x26d421986970cd2 0x25ec00389b902d2) (w 0x27020b4c0bb1282 0x26ac34681a70da2 0x26d4284c6970bda 0x5a40a4846d08de))))) (q (q (q (q (w 0x51400389b912f6 0x270205dc0bb1282 0x26ac64d868d034e 0x19a42dd85ed0be6) (w 0x1c4dc897b0d2e 0x19a45f64149936a 0x10043ec8a550cd6 0x5244a085e100de)) (q (w 0x1c4dc839b073a 0x26d424a899708fa 0x51405d8499113a 0x29543358bec8293) (w 0xe7403784010fb2 0x322c31f41698736 0x26d428486970bda 0x25042f08168834f))) (q (q (w 0x25ec0a48669034e 0x10a423e80071372 0x22744da8495132e 0x1e0a280bb0932) (w 0x1c4d186691a6d 0xf84698820e8177 0x41c0a541458bd6 0x2ee05d89b48293)) (q (w 0x346a0b4c36511c5 0x1e05d89b9000e 0x26f205dc1070325 0x1b7c37289c108f2) (w 0x26d400389af1216 0x142609a83e8834f 0x19ac0d3c1a71371 0x18fe43386948af7)))) (q (q (q (w 0x26f45f68add1a05 0x1eee65584e10cd2 0x15ec3dd866d1335 0x1eec37589b88f77) (w 0x1fa616d87e08f77 0xc1a3ddc7bb1369 0x4e4185489d86ea 0x2a3410848e1800e)) (q (w 0x11cc5df8b1d07e2 0x1c09c84db09ba 0x343c4dc88e1054a 0x4e418687bb133e) (w 0x1eee3dd899f000e 0x2efc34b8d010b59 0x268c26d84dd0ab2 0x16b600381390f76))) (q (q (w 0x142c2718c9f132d 0xe6c1cf84bd0976 0x238e2dd8d4491c3 0x100a470cb7311c1) (w 0x223c032899709c6 0x25061cd839d02a2 0xe7c07c851d0979 0x4144a0497b8736)) (q (w 0x4ac1cc897b117a 0x1f7457288e1026a 0x26f42dd88e31066 0x1c3dd89a30cd2) (w 0x257c2d6899f0af6 0x1a5c336899b0cde 0x81c18641a7834e 0x15ee02a8cbe8733))))))) (q (q (q (q (q (q (w 0x53a2d6c5eb0d2d 0x295431f47bb811a 0x156c368463f862a 0x27f427189ea917b) (w 0x298417f48e193ae 0x4c00e882691c7 0x6424a0c9e50032 0x190a050c5330142)) (q (w 0xb0455241918546 0xfc26083c692f7 0xf3c10c8402878f 0x13dc21344c18ff2) (w 0xd8c55949a78892 0xa540fd49ab86ba 0x332a0fdc59f0b46 0x3ec37f49af8b8e))) (q (q (w 0x125400c4a5f81e6 0x17745104a718922 0x298417e4a758b96 0x28ac0098c84954b) (w 0x15c09880bc95db 0x8e202bc059060e 0x227a019c03d0066 0x2e940ef40598bd2)) (q (w 0x1e0437d875f0246 0x11ec32040bd95e6 0x213c1c842af855e 0x13426745e986ea) (w 0x21943d5865705fe 0xf6a57bc12310de 0x2ccc6214af988ba 0x1a3c53381210f52)))) (q (q (q (w 0x21ce24f8872963f 0x168a5c8c3711921 0x7240e2868b079e 0x2efe30785949743) (w 0x2ae25f6cc03148d 0xeb42cb41418282 0x2fde0e481c31573 0x300649c86df1259)) (q (w 0xc22601c53d0999 0x24b2105c20b06e2 0x1b944964c718bbe 0x321433a8934990b) (w 0x24b2646c66f1262 0x32144984c918dd6 0x327e2bd814e9937 0x24b2663c11509cd))) (q (q (w 0x743e94ccb8ba2 0x1f823e9c0130032 0x334e0e481c7093e 0x2f4a67bc34714a1) (w 0xe5a680c91f0c1e 0x1ddc1138d038566 0x45403282ff0f4e 0x71c0e2814b02a2)) (q (w 0x19b464d42278386 0x11d41f74d079226 0x183c4964d098b66 0x17cc5e9c91f17a6) (w 0x342444f4d0f8b76 0x346e35682e29a2b 0x16ec52a866b1a01 0x331c17f4d1f925a))))) (q (q (q (q (w 0x17b447e830f045a 0x1dcc41c8ba11246 0x70c0e381c51a3e 0x1a5c2dd8c8d1202) (w 0x3b41958226998f 0xc3c38482e705c6 0x17dc68088fd106a 0x71c663890f0be2)) (q (w 0x1a5c49685bb0386 0x89e64d8c8d1202 0x139464dc3110d29 0x24c43358bd2998f) (w 0x29546468901198e 0x89c3d18a5910ca 0x346a5e9ccab1a0e 0x334c5e989310622))) (q (q (w 0x71c11387a315a6 0x341c64689010386 0x248c5788ba0844f 0x17dc2f6882b121e) (w 0x24c434b85bb1a1e 0x1a5c4984ba1990a 0x192c4024bd3990a 0x1b6c49c8375072a)) (q (w 0x24145d08bd3125a 0x1f1c3f54227844e 0x24b42ee86df0772 0x33d2002c249000a) (w 0x22ca124c90506b2 0xb9c15980f91616 0x21bc3bd87091612 0x70c18a8c71064e)))) (q (q (q (w 0x24040e38227126a 0x2cfc4bd4b09991a 0x2cfe49381c11616 0x2e8637a8cf5120a) (w 0xb9c19580f91166 0xc9c437870905c6 0x89c49a81c3038e 0x30025e9cc8d1202)) (q (w 0x241449381c108f2 0x300664689010622 0xd4459f82490721 0x13e466580048493) (w 0x3e425c84bb0886 0x323448082491166 0x30045e989351802 0x89c49a8b0911fa))) (q (q (w 0x71c5418a5909ca 0x22ca002c49f0392 0x142c29a84b901f2 0x18820e4cc8d1202) (w 0x24c2124c4590506 0xca44bd4005800a 0x31c447e8b0b0722 0x324448d81c90326)) (q (w 0x22cc07689270382 0xb8c34a80f90656 0x1e544328c0105ce 0x24d40e181c7000a) (w 0x3234480849f044e 0x23f2002c93109ca 0xcac4598c711742 0xb9c171869501f2)))))) (q (q (w 0x323448081c3038e 0x1eac38488671802 0x139400287fb152e 0x1611389351262) (w 0x7264878bf7123d 0x1411386691269 0x143398912800b 0x160a002c227126a)) (q (w 0x1f82113c57d08da 0x192c34b42838d3e 0x1a3c48286811262 0x1a2c49186871272) (w 0x5800a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712739),(3,1491011),(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,126033025614159698469126149),(25,792726454291046533),(26,103366240837765),(27,15099961385),(29,125355601207437),(39,139654620700759),(43,927845989125062799),(44,1040457421293019305),(48,131404995559591),(63,8560081976655388745861),(64,923348437818286213),(79,846786653983331405525146026057),(80,8301958157414907936913),(83,544759511306613043529272934533),(86,3189150858733221330172583010611119795462086660),(87,1116992775226073129),(88,26125523834744210752942738446213621525698821931025),(92,1053941829479948433),(93,990895284262510746),(94,15567935720982009210482244548329138907371337647330653942988804),(101,16711442559),(114,130869245464505973024653331),(116,13872496534515737878569),(136,990909029500035205),(157,118210789040275),(158,100616656642183),(159,126035018231857714196570165),(160,118209782292615),(162,9187518998432269648040),(164,12147990678),(169,11812593831),(175,1270082716897075218),(179,999920078253432979),(180,5571511255235857735735),(181,136904298799161),(182,846818997065652296494661386310),(186,160630060596891669320068071977207424327702),(187,3547423),(196,93091900048575593386844180),(197,11363464596172743024660),(198,92367500550184),(200,139654017433777),(206,136903627563176),(207,2535556242401824443232662807896093),(211,67),(213,215420307399721715249061290004),(214,64080447947945132453707920),(228,13135108711154384019491),(239,10773348923201055662084),(240,10773348927599370608644),(243,124826276911220015699214386),(244,1026919682631049348),(253,59488916131983744046680402108340305926),(254,10847144907794660253702),(255,10847144912193109417990),(257,70730683680981960566825122),(261,15503646895),(263,8560329690579020873862),(264,1035923583082487942),(265,1035927981531652230),(270,130857387212871),(271,17047691427),(273,139652339048534),(274,2150183033198643116711202311913476),(275,15101296847),(277,1116992766971650089),(292,15906668685),(293,311992928758700115104102629406),(311,126941195826498353548787724),(317,131401304367238),(318,9298226493818341236872),(320,138554371571901),(321,126035202699298451896287282),(331,93696104703966975552249871),(333,130870278536229392593764366),(339,999899734335545494),(343,16040902799),(344,812120101089506725772176728081),(351,277330607474187983474303189008),(363,14905230450026009223186),(366,1026913082138239016),(367,69288118900981029514072215501398286389),(380,11437260579666835849238),(384,93696104703966975753502742),(401,128150638163960843855085594),(403,113643491687322916607402040),(417,8633927506343123763357),(418,9335106447525364908189),(425,3481969),(426,107598235323386771133603881),(427,1135011022027219100),(438,1053947327709200543),(443,108203214782563847118823494),(446,9408893420521534013590),(447,77077655076553892289593503),(448,108203325436006141721624614),(449,12282355862),(460,127005875314838),(465,70125113953013925757911172),(466,896305396087570564),(475,11953868503918762827780),(476,11953940561512800755716),(479,1139534415548489916),(482,1026932878649892996),(483,1026942224767164565),(491,108202698242201285713911815),(493,12027736546106405347334),(500,13490110599),(503,963883583378350214),(504,1035941177416278150),(505,1035945575865442438),(520,109959283810345),(529,140202833739983),(531,15053020595190753755202),(533,923326993851793540),(536,932334193106534532),(539,986377388634980484),(541,119860593524899),(572,1148557008905363618),(577,17114259615),(587,13245041498890371907606),(600,12752117927),(603,1967626492090101650069814245589012),(608,487338849888236706186831970438570788069413),(613,12617996333166656798742),(616,140202162643142),(627,1228809),(634,139654620749944),(637,12544213862120780636180),(639,127008023060630),(640,1144000075648606236),(643,1785062519713513841494781069770772),(644,13490380935),(693,17114521759),(700,623989790068521251448236376220),(701,118209782030471),(707,1751956336851836994),(725,122060220801231),(726,16711999689),(727,9933299845),(748,936859236700815493),(756,1148546560122175645),(765,1540159),(778,107599010100150317097787465),(780,13429734148748914294828),(781,13429788193594314162220),(782,13429788191944442740780),(784,130307430383788),(785,138554371571884),(791,1148546013588103383),(793,2576140873485644109582156943425570),(794,13503521126143398363182),(795,13503584177088541343790),(796,13503584176538181550126),(799,107901094044153428094394409),(800,131407076245678),(801,139654017433774),(805,140203370799287),(807,15100272733),(810,309517654471344368206515503124),(811,3383639),(812,732891031327367257607480066056),(819,15643388478538002350130),(841,92367097700392),(850,14905536733288342437946),(887,14351864145614343290884),(888,136897519493157),(889,14499438098204019703812),(890,516157),(891,14647012050793696116740),(892,1022563257384520706310814203923),(893,14942159955973048942596),(894,3318039),(895,15089733908562725355524),(896,13134568226422340083780),(897,1042370297902406326266942881811),(898,1032479775533247787904971481165),(899,3514653),(900,3547445),(901,89767095817241578590060582),(903,3252489),(907,3350799),(908,2941225),(909,136901412159542),(910,3481873),(911,3547409),(912,129660319644891343849947155),(913,3481957),(914,14352044302795457003554),(915,812122821762932697843544236040),(916,14499618255385133416482),(917,14757656497436332810258),(919,3252501),(921,3318037),(922,14462490564662384541702),(924,139104864895060),(927,3416349),(928,9297978755151536250903),(929,16979525716),(930,3547421),(931,3383583),(934,20771378191898562058808354532296720404),(935,3514655),(936,139654889152625),(940,3350817),(942,3219749),(943,3252517),(944,3285285),(946,3350821),(948,3252519),(949,3285287),(951,3350823),(954,9298185943824139460677),(955,3481897),(956,2695465),(957,3547433),(958,124826092160020613624643610),(959,14352044320389790793794),(960,14610298719827390726178),(961,14499618272979467206722),(962,105014636109975),(963,15089914065743839068194),(964,14794766178158820032578),(965,1053945679045681300),(966,14942340130748496445506),(967,93696437024585678647124006),(968,1787985133870800962),(969,1837524729771876418),(971,2531625),(972,3449141),(975,943342954769967026144683524116),(976,2548009),(978,3449143),(981,3547447),(982,1769970735361318978),(983,1819510331262394434),(986,3350845),(989,13490266262),(990,3350847),(991,129202415255684),(992,3187015),(994,3252549),(995,3285317),(996,3318085),(998,3252551),(1000,3285319),(1001,1053962173398220835),(1005,3481929),(1006,3514697),(1008,15385134061506068627506),(1009,15532708014095745040434),(1010,17114316975),(1011,15938536383717355175986),(1012,1032478869355378394698168442901),(1013,14757962780698666025018),(1017,1040442026653720711),(1018,1143997327339405366),(1020,13208332683068834390054),(1022,108203214782563847118823462),(1024,140200014839952),(1026,1035932380182225064),(1028,123156577591336),(1029,103366958043230825345597513),(1035,80273342496875),(1038,3514721),(1039,756685010740740136),(1040,15053110685878018850874),(1041,1026900988382969956),(1042,900800198816596040),(1043,954843394345042004),(1044,1134987379439861884),(1046,1228933),(1047,127005875159175),(1048,103366958043227526810714191),(1051,1144013269788139572),(1053,3449191),(1054,14899929223),(1056,2941239),(1060,1143994578694602878),(1063,1148546560524828829),(1064,80273342496880),(1067,309521885785468468857410125844),(1068,963850593599782998),(1069,819735405523927094),(1070,1035908187637710950),(1071,1008886589873487968),(1072,810728206269186100),(1073,657604719426961424),(1076,8301814042776789221522),(1080,2535551290943898797158613677056029),(1081,255046176716752422890486661142),(1082,7221300422609028972431230869250068),(1083,107598382910851808959569961),(1084,1032473428561865710277509947433),(1086,3416445),(1087,1117012568181407864),(1088,15906341037),(1089,1134999473597915176),(1092,3383679),(1093,1116993323036344440),(1094,1053945677770645649),(1095,13490167941),(1098,6004209797271324806532175642304529),(1102,140200014823574),(1103,1044962120432017577),(1106,7748766872050519959116362566647870),(1118,140203706294487),(1119,103669742742809814099181590),(1132,711649014467035166),(1136,9298122900031526633561),(1137,56830784658964547859598665067161501718),(1156,9408893443614701092999),(1158,571997214337965579348380541060),(1173,954873080286224471),(1184,981901280825409620),(1185,3969674219586581375372662935562599130225475618),(1200,8486403092793753395252),(1213,1053944579265732770),(1214,540425225560827177691266369660657860788228),(1228,122407650373614628820762655),(1230,9371972920119111884869),(1232,1026919679208005684),(1234,1144039658134380649),(1235,123314455468334038047637570),(1236,1026920778719633462),(1237,21103644591356310488466181658901839906),(1238,1026930674324349033),(1239,108203214796074095909396553),(1240,1135032458745421929),(1241,12618117933655130808342),(1243,126451958227045),(1245,824257697989820468),(1247,1053945679179956369),(1249,12282364079),(1314,21103725755664602793293956060455157782),(1315,126458267099304),(1316,1035927977974374454),(1317,1008923978503233625),(1318,1139539360867434641),(1319,103367511432038939215175702),(1320,1148546560659128482),(1321,292182262422707962826025254932),(1322,3416421),(1323,15771623549),(1324,3383607),(1325,231981141728482844655400983932343267865469223761395716),(1326,860283745827127432),(1327,123615801299355078483943430),(1328,12617996333166656643094),(1329,14315051745353585434628),(1330,93696104730989123407880214),(1331,93694961032856553415680031),(1332,12544200349122673844244),(1333,14899929247),(1334,68916889132202542184505492),(1335,14429520007),(1336,8634089656273023344775),(1337,103366367693365725098336287),(1338,126451958227017),(1339,136351589564536),(1340,12147720312),(1341,16711122996),(1342,2810197),(1343,12654862798066708676628),(1344,140201759989950),(1345,15237560108916392214578),(1346,140202833838239),(1347,17114579103),(1348,2548021),(1349,36572293687334791633207316),(1350,16711753897),(1351,1121496374115369014),(1352,819748048967630902),(1353,13134550210373355077668),(1354,2150145892881844370974053398265860),(1355,3416405),(1356,11363739315200122454036),(1357,812122821762973238486863740936),(1358,12581242475300793319484),(1359,1866192158128120523177374324523020),(1360,15101255839),(1361,8412724170455587283040),(1362,56830784658964547859598668365763633174),(1363,954868135906754644),(1364,959379434061930644),(1365,2793769),(1366,92367500582952),(1367,1116974629257904180),(1368,81921133150260),(1369,2150158270771006118241827568320546),(1370,139100301492276),(1371,16979525684),(1372,107598235323386772274618404),(1373,109959216431156),(1374,7933005284632488460420),(1375,1144024264904417352),(1376,17114202271),(1377,3088693),(1378,8458230324885248585012813404741700),(1379,1148541610709139598),(1380,17114300599),(1381,17614360195764927671581866039235985412),(1382,1053944579265675409),(1383,1044947826982305928),(1384,886403455692537632955302338601),(1385,3416373),(1386,1116972980930379896),(1387,2793781),(1388,12580931688989460824084),(1389,1785062519713513823478733091405844),(1390,2924885),(1391,2109620692289638961272484285153300),(1392,855784546259771542),(1393,841892318614237775160523653149),(1394,3514709),(1395,127554691555464),(1396,139102986403949),(1397,3088725),(1398,119860593524848),(1399,1013428126947205270),(1400,3383655),(1401,14905446625006743552034),(1402,139651399524424),(1403,7646760601025529233889616695017479),(1404,12027736547755672788998),(1405,13208332683068297371689),(1406,1144030861974184020),(1407,25942836127355921462632720756362311845709443399697),(1408,36572293687334791498874900),(1409,255043456596755788029891960852),(1410,10939973686),(1411,17113669727),(1413,16979984541),(1414,3121461),(1415,3121509),(1416,13490110609),(1417,9298113886230101631065),(1418,945824577910340335370110746686),(1419,6896781864114308599321605406228500),(1420,10537205893),(1421,139652204830804),(1422,136904701436071),(1423,1906761930002459846718472539512863),(1424,3449175),(1425,1116994974048518160),(1426,2150098843603384418178676142686212),(1427,11363464596172743024676),(1428,93696104730989123407626259),(1429,113643491687314119574618153),(1430,2793801),(1431,103064763441275221303672900),(1432,93696104730989123407880230),(1433,3514711),(1434,1785067471473744778998824801976342),(1435,732891939054749636707565772838),(1436,732894659137843769623208861734),(1437,102762273731957281459183645),(1438,107598124629397786098835497),(1440,103366625961301253502320695),(1441,12282224790),(1442,103669742715787666243502102),(1443,17281748995341499459412008397556727816),(1444,1053939080700879005),(1445,102762421323925919114084425),(1446,1026930674592751688),(1447,8412616116498780954676),(1448,8412616117598292582454),(1449,127006345191599),(1450,936841640957542536),(1451,1026930671908069381),(1452,125351372595241),(1453,14610298737421724516418),(1454,1053946228801650850),(1455,107900466719729889510457352),(1456,2924841),(1457,2109588501919387212659114977165320),(1458,102762273731957281459380292),(1459,1785067471473744751977227037753366),(1460,17114710199),(1461,1117018059497611305),(1462,139100838273117),(1463,105011816611870),(1464,1121496371095347241),(1465,1228821),(1466,99136972084698533870510150),(1467,12544457057050414456914),(1468,15827720793143261036564),(1469,13490266260),(1470,124523196739434889154707524),(1471,17046675553),(1472,77078171589914098054824056),(1473,1013431976714690759),(1474,130870057148278909912268836),(1475,2924887),(1476,12752183455),(1477,93696104825568014184669206),(1478,89465565527763906139070500),(1479,314292731255246468189317730161955249549109068986220561),(1480,12282355881),(1481,1053946778557366417),(1482,102763306745121808962527252),(1483,1148546560457719953),(1484,102763306749625409193877524),(1485,17613853160286055090968586459025743899),(1486,1499311),(1487,140202162643145),(1489,77077839598069161934553250),(1490,767558489734897463723628347399),(1491,131404391579792),(1492,103064763441275221303656456),(1493,123709488226502),(1494,123709756727494),(1495,7221379649562506678158902086107156),(1496,9408893424920184504468),(1497,9372062948129113825311),(1498,1144034165945630846),(1499,103915996954748),(1500,1053946228331790493),(1501,140202833592479),(1502,886403455877045606638934597702),(1503,107599010140684363213062180),(1504,487341176321185540725606491530273262977062),(1505,9372081014208897974367),(1506,11208409223),(1507,136900472963112),(1508,103065279950113134065795094),(1509,31133234447846165530722324),(1510,1144039658067206244),(1511,86869942444062),(1512,128150748948012475185659933),(1514,1053942929931124893),(1515,123709823754441),(1516,139103322087625),(1517,63140865368410444705342629295335899156),(1518,544759510679549846363074347148),(1519,3449189),(1520,107599010140684363347304516),(1521,12581165904211053658180),(1522,139650191564854),(1523,3481959),(1524,309516142871316460353938964500),(1525,139653748334705),(1526,128107534540968),(1527,307042983687519092713074475052),(1528,123709488234655),(1529,118209782243382),(1530,13429788193594314162225),(1532,123709018448029),(1533,123709958086813),(1534,123709756727453),(1535,8412535051706494820393),(1537,103371385356380809277882390),(1538,125352849416292),(1539,109959686627400),(1540,59489889687644719326815724927050891286),(1541,12281241623),(1542,125352446599209),(1543,3088727),(1544,13909268418326325411862),(1545,140202632208543),(1546,17114259622),(1547,13909259411126936551444),(1548,139646433468537),(1549,1603340298196131876),(1550,140202833797270),(1551,100064081944630),(1552,139650191532086),(1553,963880278937100359),(1554,108203214755541697383784486),(1555,11437233557518913232918),(1556,138555109138552),(1557,139654890193016),(1558,963870386419851397),(1559,127558852092039),(1560,1144050653183541361),(1561,17114259606),(1562,1135043454063018097),(1563,1134986279256465449),(1564,138554236723321),(1565,767558489734897463724165423142),(1566,819742001116930071),(1567,954842291477291049),(1568,1053939081371992223),(1569,103367511432038389325045782),(1570,102763306898245296610058260),(1571,14429905059),(1572,138549404885113),(1573,1144013269519704116),(1574,12148039800),(1575,108203214755541699262603271),(1576,138550545686580),(1577,15101296735),(1578,102763306749625409194074141),(1579,1139539361270186146),(1580,1135006070667681844),(1581,108203214755541699464142895),(1582,299614134341578315137754267684),(1583,103915996545052),(1584,11732696752056516853790),(1585,13134568226422474448964),(1586,13134550210374026240036),(1587,12147720299),(1588,1071984270166909129),(1589,9408974489713611079710),(1590,732891937394475107831146151941),(1591,8634103167071704154212),(1593,13245307245356535971896),(1594,579421832775745762476176982148),(1595,981902380337037398),(1596,12544200351321898524740),(1597,108202919607636520111366185),(1598,7708197100478522779962659396091940),(1599,2109625644955752467122372967956488),(1600,12581228962302216781874),(1601,15772401790),(1602,8389599267),(1603,70126110207819738898301060),(1604,131407076245695),(1605,140203169398990),(1606,1482787),(1607,13171389648178554486852),(1609,140202431144134),(1610,136905171468519),(1611,1076488417469587590),(1612,122608969900183),(1613,113643491687322916674265141),(1614,136900472741928),(1615,118209782136967),(1616,123709957988553),(1617,123708951306399),(1618,9187491969135709249576),(1619,1556529),(1620,11274756136),(1622,1148554806929318056),(1623,14429905044),(1624,1035950524204638342),(1625,812120101569158107083049582600),(1626,1035941177416278153),(1627,13490364549),(1628,92367366332456),(1629,138549740380200),(1630,8486515702033475092617),(1631,14430027959),(1632,756671264898752552),(1633,1049456924167422089),(1634,1035946125218201734),(1635,930967483902549332847837503541),(1636,10671497351),(1638,136350716928040),(1639,103367622112502831582208031),(1640,1212551),(1642,2028429149014349121198275170451460),(1643,16980099229),(1644,17114300575),(1645,124825944730198057176080406),(1646,17115859209289541455071325853751853129),(1647,103366958029716727928627222),(1648,131407076384942),(1649,140203236188335),(1650,1035923583082487959),(1651,1053931383918141585),(1652,314465183129844807774209490964),(1653,9408893441961339642013),(1654,1148539963522293935),(1655,2190757759251544668354817846444052),(1656,102762421346446116274118676),(1657,13134590746619634556964),(1659,9408893424920721531042),(1660,3088695),(1661,15101288603),(1662,11342684293),(1663,1148548761964372158),(1664,13135108669923302113315),(1665,1540145),(1666,107900466575600955592851492),(1668,70126220897290830721892486),(1669,12580949705037439189012),(1670,16118674511411818177634234159637700628),(1672,9408839381174497566870),(1673,140202833797328),(1674,574474001590606476477851811974),(1675,11342610565),(1676,11342626951),(1678,123709488226505),(1681,93090424327065744601137181),(1683,139104060407965),(1684,1212439),(1685,1212425),(1686,99137377913068155010859076),(1687,110512261218452),(1689,123709957988497),(1690,2924853),(1692,14430101654),(1694,140203236450511),(1699,10067443733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec2f985f70391 0x1c8c34b866d1226 0x175468041c98f36 0x19ac334891f126a) (w 0x23f43cd8723125a 0x8dc1cb41c98392 0x3b449c8151109e 0x7040e382e90db6)) (q (w 0xeb457188b3124e 0x2b9448f85f7121e 0x24b43358d011066 0x24d40e181c90b76) (w 0x244c64689010cd2 0xdbc49c44598cda 0xe5c1c8897b0db6 0x249c0e084590656))) (q (q (w 0x7063348935125a 0xb8c114832b1a05 0x23f45f68905061e 0x340441a877b0382) (w 0x714334866b126a 0x1448b81c3038e 0x7246468901125a 0x1f4a0e0c6970b76)) (q (w 0xcac5b641c3924e 0x71e09684fe838b 0x7260e086eb1261 0x148c298846f0385) (w 0x156c2be86d10b02 0x72448d86df1272 0x7044988005122e 0x14c41df4005925a)))) (q (q (q (w 0x1600289348387 0x120e4c32b072d 0x160e08931190a 0x1e420e0c3a10f5d) (w 0xe843c943bf8742 0x161e1d0858688b3 0xf1a1d0c3a10f59 0x16fc1c043c788a6)) (q (w 0xc9e34083268703 0x269a05dc3490175 0x3bc37c47918c02 0x1e4e2e48ad08df3) (w 0x31723d6c5bd1779 0x5466247af8b7e 0x213e27188728fa7 0x294a439c00d1219))) (q (q (w 0x1a3c57b48b38d02 0x24062e18c7e91fb 0x31ea471c68f11c5 0x1a143d649058b86) (w 0x21ce03d88728f5b 0x22ca382c5190e09 0xfc64348b389ca 0x144c213490d882a)) (q (w 0x16141aa490f8a1a 0x19fc2df863f06ab 0x1fa63f484ba8c7f 0xf3c2cf8b070991) (w 0x21da41cc8390ffe 0x295443c8b4b038a 0xc5434a8867152e 0x9240cb49138bae))))) (q (q (q (q (w 0x157c36842498d7a 0x313c59249178c76 0xb8c145831901be 0x2cc417f822905ce) (w 0xb343d5877b0e12 0x246e00281f30d1a 0x246c114826105c5 0x7cc166877b0e12)) (q (w 0xa6438582289237 0x7cc34685c318b6 0x37c37d470b920a 0x165c17f802b189e) (w 0x2b4c52a8a5905ce 0x1c16687730ee2 0x75c346858505e2 0x247e00281f30b86))) (q (q (w 0x1c2448d802305cd 0x246e1788007059a 0xedc34d84a30fcd 0x11143238bf50df6) (w 0x16544a1802507f6 0x11448d88350b2e 0x210c48f822d0452 0x1c57987250f92)) (q (w 0x170c2d18afb05e2 0x1c2c2c2868d03e6 0x241430181d7059a 0x12a43f3470b800a) (w 0x2a543f344a98d46 0x2fbc3e2869d076e 0xede002844516b6 0x1f9c37784a114c5)))) (q (q (q (w 0x1c2c1db86a30952 0xfec222864704c6 0x246c41a85970b2a 0x180c57d82f1000e) (w 0x8b40228229120a 0x1a340f985c30b46 0x2a0a1dbc0050b0a 0x77417344a188b2)) (q (w 0x191e5d484b48953 0x1f1624f84e3075a 0xbfa421c00519a9 0x13042cb491b83e6) (w 0x1fdc57887db0e46 0x138c24f8b4b0fe2 0x115435e44c18b0a 0x296432b88e2923f))) (q (q (w 0xb9c69a859691c7 0xc6418d82fa9247 0x16141e7859e8637 0x28ec36c8a3c924f) (w 0x285463747518ea2 0x24c629a8248925b 0x120c47c493586a2 0x28f2241c9931486)) (q (w 0x81411e49398dd6 0x113c31049a780ee 0x4dc096884894c7 0x54006811295a3) (w 0x1e0c409855095c7 0x2bee4e08a3515ef 0x2c1e34583cf099d 0x19841d586110b25)))))) (q (q (q (q (q (w 0x109c28784b48757 0x1437f88430c23 0x46c16a82fe9613 0x2cfe14a8638964b) (w 0x14377872d01f9 0x2d0422f840496db 0x97c0f04ba18796 0xaec15c848e9753)) (q (w 0x16be08585ae891f 0x2ef609681010295 0x26ce4d98c0f064d 0x28aa5e9c6eb1475) (w 0x2fde5178bef8dd6 0x300633e86831329 0x274a607c6e9147d 0x26b64d68a170bae))) (q (q (w 0x290a5e9c6e717a5 0x260a62ec6e70dc2 0x27ea637c6810d06 0x31c663789910d1e) (w 0x282263dc6d9141d 0x1b7c5044c7f8dca 0x321e3748a38990b 0x2e8e2dc860b1745)) (q (w 0x64009801d10c5 0x48c5b648a7914e 0x157c2bf4c8d8236 0xdec5dd4c918922) (w 0x2f642aa8c769777 0x32ae4e389ef0afa 0x21d2662c2071829 0x15426c4ccb94aa)))) (q (q (q (w 0x184c559405580a2 0x142cb8595088a 0x334e1f08bac89b3 0x32a266ac7d507b5) (w 0x2aca67ac0370f76 0x340600285470a96 0x341e24c84930025 0x2e6a056c0050159)) (q (w 0x145c74b9b800a 0x2bfe0028afe971f 0x2b2a319c0050c65 0x144a14acb800a) (w 0x1bbe00286ee9287 0x1bca005c0050015 0x1454a46f3800a 0x1bfe00286fe952b))) (q (q (w 0x1bea37bc0050ded 0x1457946fb800a 0x2c600280b095e7 0x1e023c3c0050f0d) (w 0x143924781800a 0x1ca600287288e4b 0x2aca4bec00512f9 0x1415f4ab3800a)) (q (w 0x92e002824a857f 0x297a4d5c0051355 0x1405e4a5f800a 0x17b42f98a10800b) (w 0x3fc0828ad4817b 0x1bec3b681fc9a1f 0x347e37d8af29a37 0x1c32690c0890471))))) (q (q (q (q (w 0x1bec3b14d258dde 0x6442f41df83be 0x34c6503801d0026 0xffa69bc6ff084d) (w 0x2ee41cb4d3b8796 0xba42c686549a7f 0x1fec3f887091506 0xc54595458d897a)) (q (w 0x247e229891e9657 0x326a6a0c1d705cd 0x13ac2644c9b8d06 0x80e0e682029a87) (w 0x34a5afcb5f0b25 0x34e03e8acd013a 0x19f42a583cb1a85 0xf4452f84589a87))) (q (q (w 0x1bcc39a4d45879e 0x352606f8b6c8e6b 0x352e2a0853f16b5 0x24ac4e384f113b5) (w 0x320e64180129257 0x8726a6c3a91a6d 0x17c3df421d83d6 0x5440a7810501fe)) (q (w 0x233c0f580650b72 0x1dec5e88b390462 0x281c41a8723006e 0xeb40eb86e910ee) (w 0x28ac4e889530c1e 0x17ac2f68a3313ca 0x19a4336892d0b76 0x19bc4b8866b0d2e)))) (q (q (q (w 0x10d4217860b0566 0x198c59e4d4f8872 0x1fdc384872305ce 0x233c07c84bf0ff6) (w 0x182435e850b0a6a 0x28aa6a8c1d7075a 0x35565198d538dca 0x13c41c583151aa2)) (q (w 0x263410385b89aa3 0x219c1ff8c9b0792 0x12fc3fb8a970fb6 0x28cc29a88cf01f2) (w 0x12242c1850b0dca 0xb24453849d1456 0xeb42eb8d5112a6 0x10bc30583f509e2))) (q (q (w 0x353c5178439086a 0x127c60b8cc69aa3 0x81c4fb8c71131a 0x182c2f785b318d2) (w 0x2a5c58b4c17945e 0x2c5e43788670e12 0x26341ba867d146d 0x75c58b8c9b0d2a)) (q (w 0x28bc60b8953062a 0x305e2e88a2a8cfb 0x22c07580a9031d 0x33440a8814b0f7e) (w 0x3b407c88cf111e 0x2cd26abc42f04a2 0x48416681eb093e 0x26342d983c913ee))))))) (q (q (q (q (q (q (w 0xdd42d8855b11e6 0xb2c51b85ef06f6 0x160c519849b0db2 0x19f428586bd0afa) (w 0x182412b860b04a2 0x353c5178c1706b2 0xe2c6a889d11aae 0xb2c3c28b108b63)) (q (w 0x31a41f085ef0b72 0x27442d884e518ee 0x95c30582511aa2 0x28bc21c8435085e) (w 0x354c51745b19a9e 0x1e165198d4f0cfb 0x16c62d88a150ce2 0x10d46988d4f17ed))) (q (q (w 0x28da59ac439085e 0x28aa5fbc98d06ea 0x16c459a4c178bba 0x279433987848b63) (w 0x305c4e845b18b62 0x2cd62ef8a2a8f0b 0x8c260bc6e51465 0x19d46aa4c6983ae)) (q (w 0x28bc2d889711aa3 0x1f341ed45b19a9e 0x2e144374d4f96b6 0x28ba5c2c0e90626) (w 0x27926a8c66f1aa2 0x233c4fb8109198e 0x28cc0a78337026e 0xb94117867100ca)))) (q (q (q (w 0x2b4c3bb8865142a 0x1e8c3d38a5903ae 0xb340f982fb1516 0xc5466880ed0cfe) (w 0x75c4964a8b8b9a 0x28cc3bd86710462 0x13ac59586d910de 0x53c032857b13ee)) (q (w 0x142409a8a3713a2 0x1734545898d06ea 0x10e421a842f062a 0x28ca2bdc67f06b2) (w 0x331c37289e50ce6 0xb3417e8a5910ca 0x4d44fb898d0622 0x53c2e28115026e))) (q (q (w 0x15ec4a980771456 0x287c33f83590566 0x15ee6a889710b62 0x2d2c25c8d5713a1) (w 0x139424f8867152e 0x2341f84a8b864e 0x31dc096814f09ba 0x142c4f2892d1516)) (q (w 0x10bc35e86730ce2 0x305c3048439086a 0x2a2e50f85c50622 0xdd460bc6df146d) (w 0xe2c5158a8b131a 0x1efc6a889710b62 0x4ac1864a8b8af6 0x53c07381509aa7))))) (q (q (q (q (w 0x1ddc117806501cf 0x26340f98b310f4e 0x84418a85cd1aa6 0x15ec3df8a8b12a6) (w 0xd6412b82b30cfe 0x35444b885b1143e 0x1e863d0822e8af7 0x254c18781f31662)) (q (w 0x16ec1598065046e 0x1e8417e4a8b8d1a 0x1a34166830f03e6 0x6542858bca8f43) (w 0xb242fb80a913a2 0x287c1c5842f04a2 0x2a2417340a98b62 0xc3c0eb819585fa))) (q (q (w 0x44c49680a912a6 0x27dc336866b13ca 0x1efc097813702de 0x544073811501da) (w 0xb343468a8b029e 0x10e421a842f04b2 0x25c42d88a1f06b2 0x15ec51786971aa2)) (q (w 0x4ac09a87be8153 0x14c11b821084a3 0x2634128814f061a 0x15ec51786970152) (w 0x28ca054c5b104ae 0x30e211bc66914ae 0x9464d989e50ce6 0x16ec11b8a2f062a)))) (q (q (q (w 0x94211bc82d022a 0x1a5c51783150b9a 0x8de4168115046e 0x2a34519819f13a1) (w 0x279436f8a2f0cd2 0x233c0a881b5021a 0x33f404188a71456 0x153c11b89530592)) (q (w 0x4e451b88f313ee 0x10d4217837506e6 0x25c42d88a1f0872 0x67e054882d1aa2) (w 0xcdc28e860f0e99 0x9463348a32846f 0x24b41d68585046e 0x10bc54685f313a2))) (q (q (w 0x9662dd8439086a 0x281c51b855b1905 0xc9c2778c770dbe 0xbf452c88650d2a) (w 0x16ec12c8a2f0622 0xf4086823d13ca 0x28ac467815101da 0x10d42178cfd0106)) (q (w 0x20b408a83590872 0x2a400682570426 0x1a346a88971059a 0x16c450f819f131a) (w 0x19c40c48a3284af 0x3b40828a15119e 0x2a2c114815103ae 0x2b4c0f982b30b76)))))) (q (q (q (q (q (w 0xbf43d387770f46 0x45434682cd061e 0xfc2cd4189905a 0x73c0eb8151142a) (w 0x17343d0822900ca 0x1ddc0c48697145e 0xc3c0f982fd0f4e 0xb34346825712a6)) (q (w 0x20b408a819f131a 0xd6430482b30152 0x35444b885b1143e 0x6260f98b308153) (w 0x28aa0cfc6eb1a61 0x171451542578dbe 0x1a343428bf684b3 0x10d62f88696885f))) (q (q (w 0x10e618981f3045d 0xb8c1ae826b0e15 0x2b4c34282cd0312 0x16543b88af114b2) (w 0x16140eb877314aa 0x3394185457b8b86 0x4e418345b18612 0x1d3668285948e17)) (q (w 0x2143d0c10d02a1 0x23ce2bd8228914f 0x2a630580a90da5 0x28ba496ca2b182e) (w 0x24b6519892d0cd2 0x24b252bc3cf07fd 0x2a451b8a2b0db6 0x8c43cb82e28153)))) (q (q (q (w 0x33523cbc1d7059a 0x95c517492d8dfe 0x2a2608d84cc84af 0x52a545c0371951) (w 0x1745e24bf78206 0x305e02f83f2978b 0x30e61c084c705f1 0x320e132826b0b29)) (q (w 0x1efa45ec60b1179 0x75c47947bf807a 0x2b2a479c5c303e6 0x8c266ac2cf05a2) (w 0xf3c5e04ce583aa 0x341669280709783 0x30261ec81231811 0x1eac5788c2505f5))) (q (q (w 0x34963378970984b 0x2f0632b8af11781 0x1ff2260c5cf0981 0x28aa38ccb370e32) (w 0x19a45198d538dd2 0xb345b4898c9aab 0xcac36d82e3146e 0x166441a8709072e)) (q (w 0x28ac0eb83ad0c1e 0x17b42f5895313a2 0x1a5c2dd80a90c16 0x19b44f286691466) (w 0x28da6abc66f12e2 0x138c1e788390f5a 0x2faa3d6c585093e 0x10bc3d689f7117a))))) (q (q (q (q (w 0x164c4158af114aa 0x1eb62c2860f075a 0x2faa6acc0a90729 0x1eac0c4898d06ea) (w 0x254c0eb8cf3106a 0x10bc3d689d10bee 0x28ac3078d5906b2 0x19bc4b88d57143e)) (q (w 0x3554503866d13ca 0x19a451986970b76 0x10bc3358a14885f 0x26341878d24885f) (w 0x354c5034beb86ea 0x10bc34b85ed1516 0x1eb44f24d2584a2 0x349450f85bb0cda))) (q (q (w 0x27442f98a151456 0x281c1ca86970bee 0x1eb612880a91aaa 0x182c51b8beb0da5) (w 0x2a2c50389530dba 0x946128842f0f5a 0x53a217c1090295 0x75c17147ad80ea)) (q (w 0x16140eb8bbe93a3 0x182e3058b68942b 0x31e2515c2cf05c5 0x165a5dfc3ad0a1e) (w 0xe025f5c1d9076a 0x109a0fac1f507b2 0x7c437b4d258a96 0xcac35e4d538f02)))) (q (q (q (w 0x355625c82e50a16 0x355e0fe87290ecd 0x349a6acc32b05dd 0x2a5c6aa4d5b8a6a) (w 0x139443788670e12 0x28bc3048cc7093e 0x95a6aac2cd04a2 0x94433e425784a2)) (q (w 0x279407c8d548cfb 0x18246ad8673119e 0x94451783110d02 0x182433e8a328c13) (w 0x35444b8860b131a 0x182612b8a37140e 0x28dc30488bd13ed 0x28ba12bca0704ae))) (q (q (w 0x182612b8251166a 0x95c1288259145d 0x39c3df824084b3 0x2a40468b7b0fe6) (w 0x96450f82570b76 0x28bc3c2860912a6 0x1bda054c25704a2 0x85c17142578246)) (q (w 0x2fbc05442599662 0x8e2054c251145e 0xeb45494251839e 0x114026822e8c13) (w 0x158c609460b87b6 0x1e1623084ce8cfb 0x31e23dfc8430969 0x1f2c21383b909ee)))))))) (q (q (q (q (q (q (q (w 0xe0423186368fe7 0x2fd43d782170ffa 0xe0662d88471096 0x18463e583b90c21) (w 0x147a45ec4f91505 0x147a467c789101e 0x2efc1ed4953883e 0x12d24b8c7d5084e)) (q (w 0x2796213898d8766 0x180c69b49f7921e 0x180e0f98905164a 0x281e46b8c331175) (w 0x59424d8a7104f5 0x2b1c0d8857f0dae 0x23e250fc0a90ac6 0x7fa517c9931686))) (q (q (w 0x28ce11682310512 0xb5a51bc04d0459 0x16da16bc1e1048a 0x90c0ff4a9383d6) (w 0x28cc5d481e1045e 0x2cd61a5839683c3 0x782352c6a51505 0x1bcc37d87670ec6)) (q (w 0x2fbe33a89929687 0x316e1168ba9045d 0x210a63cc29906d1 0x8ba6a8c02507f6) (w 0x19f44bc4d55852a 0x35764ae88dd12d2 0x357e009801d10c1 0x20a20a4c14911ad)))) (q (q (q (w 0x52c0a7810100f2 0x358633a8775196e 0x35826b1c6751419 0x35862c489b3022a) (w 0x25e448485551abd 0x2f644b982270dbe 0x25a45a789770afa 0x357e05485891ac2)) (q (w 0x29b250fc37b143d 0x22c2536c1070692 0x281c667857d0ac6 0x231a6b0ca6d11ae) (w 0x216a6b0cd6114da 0x4c00e81210bd2 0x24242aa88dd0876 0x160c2be84950ac6))) (q (q (w 0x2d3c45c89791922 0x311436c8d6112d2 0x195c4d981151abe 0x162425c850b10ca) (w 0xc9c4338a970976 0x324605484e5093e 0x357e54182f518b5 0x11643ad876f03c1)) (q (w 0x13e46af476f8b0e 0x8b26afc4590ec6 0xf3c0f98843005a 0xf2c69b4d659aa2) (w 0xe0c4c94d67875e 0x25cc1cb834b176e 0x35ae33a87509ad3 0x1bec6af4d6d8d7e))))) (q (q (q (q (w 0x127c1d78d670dfe 0x12c08d8d651aa2 0x1b7c4b94d5f8886 0x2fba6b8cd6d1adf) (w 0x22744ae4d73861a 0x35726b9cd7312f2 0x4646aec4830cea 0x2ea43ad86ef1aeb)) (q (w 0x69c117822d005a 0x35d46a84d778096 0x69c6b981eb1aee 0x35d60258443022a) (w 0x2cd45218ac111f1 0x25e454288dc9aef 0x8c41598d7712d2 0x357c6a88843005a))) (q (q (w 0x35c46ba8ccf0236 0x142c437877b034e 0x195c264804b0886 0x1a04272832710ca) (w 0x1e2a6b8c9b3093e 0x281c08380bb0692 0x30cc4ae40bb8152 0xe5205dc0bb12f2)) (q (w 0x2a40a4839719ee 0x281e2f385b68293 0x258a67bc6791ac1 0x25e445c88dd143e) (w 0x333c6af8cf712d2 0x4540d386d90176 0x1324285886f0ef6 0x139419388650cae)))) (q (q (q (w 0x35c44d9849f0d02 0x12e425d8d71188a 0x13941938867152e 0x284a50fcc91093e) (w 0x287c67bc96f0cf2 0x7bc5594a1f9922 0xc745414c9187a6 0x274c5038a209abf)) (q (w 0x29b446a4a07942e 0x1bac4b98d618cea 0x145c28a850b0b12 0x35d668182309ae3) (w 0x145428586791ac1 0x19c44b54d798a2e 0x35e46bec9771af7 0x25ba6b8c5151ae2))) (q (q (w 0x35c450f4d7f98ce 0xc9c4338a970972 0x358a50fc4e5093e 0x142c53688c70a3a) (w 0x360636c8d629ae3 0x22cc08a8c33141e 0x283a6b8c5891ae2 0x19e45004d83990a)) (q (w 0x35c64b489851ae2 0x287c01b83130dc2 0x2bc1ba8cd69b0b 0x35844bb89791172) (w 0x142c28a85171b0a 0xdc1898d710d22 0x264a057c589143e 0x25cc33a8a431866)))))) (q (q (q (q (q (w 0x1b9c37086eb022a 0xc4c6b880af1166 0x2322057ca1f006e 0x35e46b84cd794da) (w 0x35e650f80370626 0xdac1b881cd04b5 0x3616054830b061a 0x35c428a8d791af9)) (q (w 0x2bc50f80370626 0x263c6198a3c815f 0x22cc37086eb022a 0xdc1898d71015e) (w 0x146c69b40af943e 0x31b250fc0f70a22 0xa41184c6d8046 0x3240384d718046))) (q (q (w 0x181c3028a8280e3 0x3b469489b29af3 0xb646c3c0af1afb 0x1b3436f86349b13) (w 0x109a6c5c41f0d3e 0xad43c04d8d8752 0x363e0328146856b 0x1b645184d918462)) (q (w 0x362401b8d809b27 0x74413082ea9b03 0x98e13182309b13 0x359c123835d1b15) (w 0x212c4218d6514b6 0x2a6437f81d703a2 0x1dec3d582cd0236 0x12c444886f0e12)))) (q (q (q (w 0x1a0443286570992 0x12e425d84431366 0x219c54b849f09ca 0x9ac19d4d95864e) (w 0x365e52a859910f2 0x359c6a2869f1505 0x3cc24f83ad0752 0xac1d68b429b33)) (q (w 0x36760768d289b37 0x1b340f984630c69 0xd7416986a105f6 0x36046b74635848e) (w 0xbac135861a9b3f 0x36526d0c1d710ea 0x368e54c8d9583aa 0xd9c366828f1aa9))) (q (q (w 0x74454182cf0f02 0x359c519845909f2 0x36844218d51079e 0x21bc384877b0dbe) (w 0x12ec221888914aa 0x1bdc4338a970972 0x1bcc3b386ff108e 0x219432b84c90096)) (q (w 0x127c34084e5064e 0x1b7c514428f9366 0x69c14787349aab 0x219432b84c90096) (w 0x127c34084e5064e 0x19c450b428f9366 0x369e1b983909b4b 0x75c6d4c6df1b49))))) (q (q (q (q (w 0x1c2414782d105ce 0xc9c6aa86a710de 0x36ac1da8da89b57 0x2a5c24f84e50976) (w 0x36526d5c32710ce 0x36ac1668a991af2 0x21940d3849f0d02 0x3656193886f0e12)) (q (w 0x8c43d786df17e9 0xecc0a380651466 0xc9c437877b09ca 0x71443c4bf5908e) (w 0x2fd40e2c4b510ee 0x2a5c272849f03ae 0x1a9c193886714aa 0x3ec37987671b52))) (q (q (w 0x12c0768a5f01e6 0xc9c43286570992 0x45424f868109ca 0xf3c5194bf59366) (w 0x2fd46ca4da987f6 0x3246824bf5834e 0x98413482311b57 0x1a843664269834e)) (q (w 0x1194134833b06ba 0x1ecc57c892d08c6 0x244a6d6c1a70dee 0xb8c6d68daf875a) (w 0xb3435381d7076e 0x74413482e29b63 0xd8c1ae8781016a 0x106c21f892d0312)))) (q (q (q (w 0x297c3e58d990772 0x3cc07d86f70e2a 0x127c1668d79034e 0x18d636f86349b33) (w 0x36ce16681d114b5 0x147c21e86710c41 0x8a417b81f31b16 0x1af412e824304c2)) (q (w 0x36cc171832b0676 0x366425a850b0c6a 0xb340de8d791b62 0x1d5c3d98bf5199e) (w 0x1bdc3ea88111096 0x3e407d80f314be 0x1dec3d581a71b2a 0x2a5c437871f0e12))) (q (q (w 0x12c4448af110ce 0xc9c43286570992 0x26cc24f868109ca 0x36ca17bcd9f0d4e) (w 0x360462c4bf583ae 0x1b641474c5985ee 0x264c6d388f8851f 0x139c1174d8b8db2)) (q (w 0xe3418382b303d6 0x36564c988f906e6 0x464172832b1b15 0x144419d4d8b85a2) (w 0x28cc64886d91b3f 0x1e0439287690f62 0x8c416782891b12 0x9417382eb045a))))))) (q (q (q (q (q (q (w 0x21bc384877b03aa 0x219432b84c90096 0x12ec22189b30d02 0x2a5c24f84e50972) (w 0xa3a6d8c32710ce 0x26cc0d38db11b16 0xc9c6c9886f0e12 0x368a147c9b31b3a)) (q (w 0x362e193886f0e12 0x26c41480b700c5 0x142c0c9819702c2 0xfec03784b5115a) (w 0x1940f581f31b5a 0xcec13082310452 0x1b6447c88d5037a 0x18d45fa82e30656))) (q (q (w 0x1f5442587570f66 0x3e407d8a5f0dee 0xb3408d8d8b01da 0x31646c9828f199e) (w 0x13241e4804b05ee 0x1c7c54b86571112 0x4543d5877b0e12 0x26cc437886710ca)) (q (w 0x139424f8681064e 0xc544b4409b834e 0x26e6c0809b006e 0x1e0464887691465) (w 0x202c11240b7845a 0x1b8404d41619062 0x8bc14a86528137 0x2bcc376828f856e)))) (q (q (q (w 0x143c541861d059e 0x359c1fb81c109f2 0x7446a88843079e 0x219424f868103ae) (w 0x21ac1a9886f0ef6 0x1bec2218315064e 0xbde37f8893108e 0xa440be81790351)) (q (w 0x2ce4579833b0526 0x21d46d08c830c9a 0x198c16786b71086 0xbdc17382eb1b52) (w 0x1bec42387b30ece 0x1cd437f86f70de6 0x1c240bb877b034e 0x12ec2218a5510de))) (q (q (w 0x12c4338a970972 0xc9c43286570992 0x26cc24f868109ca 0x19f447642f7862a) (w 0x19c44c38a01143a 0x75c19586b71b2a 0xb4408c82e705ca 0x367a31ac115062a)) (q (w 0xa2439280b70f62 0x8c416786b71b12 0x9417382eb045a 0x110c0d382f703aa) (w 0x195c26486350096 0x12e425d868110ca 0x127c2728867152e 0xc9c437877b0e12))))) (q (q (q (q (w 0x28d217bc3151366 0x45417b898b1866 0xee217bc3151366 0x203c3bf87c70796) (w 0x18d6221851f101a 0xf2c1e7878d0381 0x1f0c1e985868f8f 0x2a0c3e383b9044a)) (q (w 0x202e22186350d66 0xf2c3e3878d0d49 0x26c17b80ae8d4b 0x282424d8582815f) (w 0x194a17bc8a913a6 0x91c20386390442 0x147c41084490882 0x2a0c35584f90dda))) (q (q (w 0x127c1e583cf1a8a 0x224c425881101f2 0x702407c2db0966 0x1aac3088a8307a6) (w 0x22ea308c49f0a32 0xadc3c04b3986a2 0x112430e42b78576 0x14642878b5a8577)) (q (w 0xad615c82b48893 0x262c51a85e91199 0x1e0262cc0a91252 0x1a8c376861d051e) (w 0xea45ad8a830d36 0xf2c1fd83f71a8a 0xa3e16d81d1093e 0xadc3c0862b0ca5)))) (q (q (q (w 0x187618a8d7c87ef 0x261c49085e91191 0x18740574c838152 0xa24682822c8c3b) (w 0x69c37b8781056a 0x28ae1978a2a999f 0x366a6c0cd051465 0x1aea6c5c3cf07f6)) (q (w 0x2ba198c69d0662 0x31fc50640af9afa 0xdc4b486751afb 0x254a057c61d015e) (w 0xa4c0d4461d8836 0xa2c0d442938522 0x1dec1498229051a 0x36ac117428d82ee))) (q (q (w 0x2b2c66782288527 0x1ae430e4953834e 0x21dc1aa8879125a 0x3ec07c8a550966) (w 0xa4a1aaca5f1022 0x70445e4293834e 0x12ec0eb84431ace 0x35e42728a990972)) (q (w 0xf3c340849f059a 0x2cc410c84068d73 0x8a40f68780917b 0x12ec22188429b2b) (w 0x18743df4d9b8972 0x367e49687bf8836 0x2082407c1d7101d 0x36a627c8da3863a)))))) (q (q (q (q (q (w 0x17fc5128a930635 0x35142c489131b2e 0x203c1718da91506 0x139434884b30892) (w 0x1c243d58867034e 0xd4c43687dd10de 0xb346bc83c910d6 0x127c189832710ca)) (q (w 0xf2c1fa87b30d02 0x1e022ffc0f9079e 0x2a0c0f68261063a 0x704116823105c6) (w 0x12d45a583fb051e 0x13941e786b90bfe 0x2a5c43787090ef6 0x35e4435835310ce))) (q (q (w 0xc4c1938865059a 0x1bec37b8681093e 0x69c37f8893108e 0x2a640eb8d9a851f) (w 0x329c6c784388bff 0x1874496818906b2 0x35e43bd87ab0c22 0x1bec3408865059a)) (q (w 0x3e407686ff1022 0x219c54b828f0bfe 0xc4c193886f0e12 0x75c24f84e5034e) (w 0x2d465382928873 0x35e437683f7048e 0x1c5437f88930d02 0x69c37b8757037a)))) (q (q (q (w 0xa6400243f786b2 0x1aec32d869d0b42 0x24b40f9818907ee 0x106c21f8445088e) (w 0xb8421c84b51086 0x48408a81d703a2 0x21f438f877b0f56 0x35e4435835315e2)) (q (w 0x3e43408865059a 0x219c54b828f0bfe 0xc4c193886f0e12 0x13940d3811b0246) (w 0xadc11443f7893e 0x7cc6cf44398636 0x204437b86ed0872 0x70221cc6ff1126))) (q (q (w 0xcbc19a8a8312a6 0xb346bc84390d5a 0x22c221cc1a70df6 0x235a308c8f90492) (w 0x18441bd8a430492 0x14d445846118726 0x14d446b46ad91f2 0x1ab6356837b1486)) (q (w 0x1ab4507837b11d5 0x194c15983930c22 0xcec18e8a830b16 0x18462c4832b0dda) (w 0x18441978ccf1b29 0x2be4231846504d2 0xd541db84b5125a 0x6f41fb82e30872))))) (q (q (q (q (w 0xa3c2ff80ed01f2 0x1f5444987570f66 0x69c27286ff0dee 0x1eac09181210236) (w 0x21bc38f87090ef6 0xd4c5788867152e 0x21941668d7910d6 0x1a0424f8313064e)) (q (w 0x3ec0ea8a98851f 0x110418f88bc86ab 0x12cc27c851f1042 0x8ba1fbc0f91022) (w 0x140f68b310516 0xfec1d484270d46 0x127c0e883f7096a 0x8c21fbc3cb059a))) (q (q (w 0xcec25a826107f6 0xfdc171831d1b52 0xfde07c82cd093e 0x112434d8d8d0969) (w 0x35e46a28a8307ee 0xf2c3d9849f059a 0x1bfc40887be87ef 0x98418d8cce8873)) (q (w 0x13e614587808637 0x21bc3848355051d 0x25a2147c313064e 0xc7c54145ff9ac6) (w 0xa3c6c346a385f6 0xc9c43286570992 0x26cc24f868109ca 0x2be04d80af0626)))) (q (q (q (w 0x16440f683310f01 0x363c118822f03a6 0x284c3388a30851f 0x1a946af82e48d5b) (w 0x127c3e38d6705a2 0xb34619898a8d4b 0x12ea38aca351af2 0x144c4878a5f0d4a)) (q (w 0x1d5e1e5849f0a1a 0x1d5c3dfcd9d0971 0x1c2408a81a70e2a 0x12c4338a9710de) (w 0x26cc34084e50992 0xc5419388650cae 0x339238ac6e7093e 0x7023abc8431aa2))) (q (q (w 0xc746bc8a8302c2 0x1f240e887b50676 0xee417282e70f96 0x58632b800305a2) (w 0xa2405b830d1315 0xb9c11682cf03d6 0x1d5c0ea83551b12 0x12cc0b088431aa2)) (q (w 0x1c243bd8115034e 0x219c54b8b3b10de 0x219432b84c90096 0x127c34084e5064e) (w 0x143438a83151366 0xa340ff40b78a26 0xb3c16d815d0452 0xc7c0d4415d8ef6))))))))) (q (q (q (q (q (q (q (q (w 0x57454188210642 0x1cec39a857302ee 0x37c37987670dee 0x194c503415d834e) (w 0x91459882bb03d6 0xb345418821063e 0x118c23281c102ba 0x1eac18a883108ba)) (q (w 0x37c42386fb0792 0x1a0432b84c90096 0xad46c0415d834e 0x1d9c37b82cf05b6) (w 0x6a20b0c1a70de6 0x2084190831f0ae6 0x70439a81611506 0x5860d380df0df6))) (q (q (w 0x20846d4831f04b1 0x7040b082cd1506 0x243c418846502ba 0x3ec52f86fb0d5a) (w 0x143405b84bb01be 0x5dc3bd87ab034e 0x21ac1a9886f0e12 0x12c4338a971676)) (q (w 0xc9c43286570992 0x26cc24f868109ca 0x26ca05bc715062a 0x127c4338a970f7e) (w 0x2dc18a832709ca 0x263a05bc09b015e 0x1b9c05b415d861a 0x19d44b940b7815e)))) (q (q (q (w 0x6a633a897882c3 0x25dc0ffc6791435 0x1b9c375816104b3 0xcea05bc0af016e) (w 0xb4416786f70f66 0xbac28a83b504d6 0x12e425d887505ce 0x75c59d8315034e)) (q (w 0x9ac375861a8513 0x144c259887710f2 0xa240d38a5f108e 0x195c26489b30096) (w 0x1c2454b868110ca 0x295424f84e510de 0x9ae18a832710ce 0xa3611883811465))) (q (q (w 0x31459b81eb02b9 0xa3468281b90aea 0x1dec08a83150e6a 0x12c379876703ae) (w 0x14e457640c5834e 0x28ec46882490a52 0xb8c496832b08b6 0x26c06282cd076e)) (q (w 0x21b440e8af10b12 0x69c52f80ed1676 0x12c14480fb01e6 0x219432b84c91366) (w 0x21bc3bd87090d02 0xecc5a581d714aa 0x2a5c057826b096a 0x127c18a832710ce))))) (q (q (q (q (w 0x2bc37580b709ca 0xbba025c0af0dce 0x19d4521409b8696 0x2edc17740b792f2) (w 0x25cc33a8a3a818b 0x1b9c02580af0dd6 0xf44352404b815e 0xea41e88d66815f)) (q (w 0x133c08f8a5e82bb 0x127c1d4815d084e 0x15342a4826b81e6 0xa360228a368513) (w 0x109c52f811f099e 0xaee24f854d0a92 0x71652a8a970389 0xaec4c78c1311e9))) (q (q (w 0x69c24f81c50766 0x29540eb8c1b0a7a 0x1dec43384e50d02 0xc9c432865710de) (w 0x10c11641c5862a 0xa3614684cf0092 0xb6e2138c651319 0x2342190cda51475)) (q (w 0x28f4497898f0bd2 0x15c0d943818152 0x368437b884480af 0xb9c63283b505a2) (w 0x118e0eb84b90976 0x118c51e81c51475 0xc8432b81d7051a 0x1a0402588650ef6)))) (q (q (q (w 0x1c244338a9714aa 0x69c18a832710de 0xb6a0e2c49f09ca 0x297c0e285470a96) (w 0x75c60d828d08c6 0x139424f86810642 0x1c243bd804b034e 0x219c52a8a9710de)) (q (w 0xc5419388650cae 0xb6e1ba86d4838b 0x47c2674321930e 0xb4411286ff015e) (w 0x127c17582e503aa 0xc82231c4270cae 0x19c450e43218ce2 0x264a286c32108cb))) (q (q (w 0xcac2868a431592 0x14f40d3854d08c6 0x293402b44638886 0x23ec57d813108b6) (w 0x2dbc190893b132a 0x23e202bc0a90a7a 0x15c5218a0d1776 0x262a02bc44308c6)) (q (w 0x24a451a8a3108f2 0x13ec02b44638152 0x118c24f84b90976 0x235c29a857c80af) (w 0x3e429e8321141e 0x17a40e683088643 0x290c4c988d506ea 0x320c50e450d8152)))))) (q (q (q (q (q (w 0x15ce2be8a0e8a27 0x15c07c83210a19 0x12c27286810dd6 0x2a5c437870910ca) (w 0x71418a832710ce 0xc86034840480af 0x186e0e8833305d5 0x15e0e286df00ad)) (q (w 0xed43c882d10dfd 0x12e425d887505ce 0x1cd426746a583ae 0xed416884610a9a) (w 0x127c25d82e70d4a 0x254a352c1d7034e 0x13f45418613059e 0x24b421385850f5e))) (q (q (w 0xaec39a84cf08c2 0x3ec60d83ad0766 0x29543528a5f01e6 0x69c3848867152e) (w 0x219432b81d7051a 0xc54193886f0ef6 0xaee340849f09ca 0x319427b8d4b0a3d)) (q (w 0x1bdc40882bb096a 0x3e407d80f314be 0x75c60d828d0d4a 0x127c34081c500ae) (w 0x1dec02581a709ca 0x295454b886f0e12 0xc9c432865710ce 0x46c3774057862a)))) (q (q (q (w 0x147c31a880d099e 0x46c39041c58886 0x119c2d281c08577 0x1ae421381ed1506) (w 0x1bfc5fa80050fd6 0xaec00586fb1b36 0x1eac436832d02f2 0x21946bc835515e2)) (q (w 0xb9427d88fd0d02 0x12e425d8443059a 0x219c54b849f09ca 0x21bc3848a9903a2) (w 0x133a0bcc315064e 0x1bdc05782bb8236 0x15042a18d4b044a 0x13ec2218179038a))) (q (q (w 0x219c54b84b90976 0x21bc38483550cae 0x23f434088651af2 0x127c2728327059a) (w 0x7cc49640af862a 0x133c0e2c2ff02f3 0x127c090854d0512 0x18da31ac0f3059a)) (q (w 0x7cc0c485a50532 0x1fcc5418d450382 0x2bc420f841d09fa 0x212c24f82cd1af2) (w 0x2a0c18f88208d4b 0x2bc459885a508b2 0x368c54146ad859a 0x7cc10c845905c6))))) (q (q (q (q (w 0x119c21c84050d5a 0xb342a8846108be 0x1b5c23244399032 0x119436b8a4288cb) (w 0x6242d283590c4a 0x2a0c6a281c103e6 0x107c20e84fd0fe6 0x3e4578853d0872)) (q (w 0x18d407986fb14be 0x195c24f82cd1af2 0xd74350877c883f 0xb340e882e114b6) (w 0x62436585a488cb 0x2d413446ad83e6 0x2a0c18e833b0486 0xb8c121c6ad08b2))) (q (q (w 0x109c1d4843f08ca 0x36642a3854b02b6 0x195c31a81bd083e 0x127c1668d7915e2) (w 0x1ec43a98a5f01f2 0x1c4c005873d0dde 0xcee0d380f30de6 0x133c17f83f702f1)) (q (w 0x195c24f84390242 0x1bdc52f80f9059a 0x1b24250417981e6 0xfde17f82fd03e6) (w 0xfdc26383ff0485 0x6f40ad846505c6 0x187422081790a9e 0xcec25a84f70a3e)))) (q (q (q (w 0x2a5c38f877b0f56 0x21b43ee8af110ce 0x3e434088651af2 0x1ec43a98a5f1022) (w 0x1c4c005873d0dde 0x12c05780f30de6 0x23f4437870906aa 0x127c2728327059a)) (q (w 0x56e0d38057062a 0x28f20bcc4c70389 0x85c3298c3d150e 0xc7c31c82e31662) (w 0x2a0c4108247063a 0x212c16682f108b2 0xa643758636838b 0x7140f981890b4a))) (q (q (w 0x10fc2228179099e 0x352c48784b50752 0x56c2a085430a7e 0x3cc52f86f71096) (w 0x12c29e81a7015e 0x195c4338a970f56 0xd54435835315e2 0x21946bc886f0e12)) (q (w 0xc9c16688fd0d02 0x15c18a849f09ca 0x1ec41348610815f 0x69c3778753037a) (w 0x123415e8d9082b7 0x2cfc05a86ed02b6 0x75c1db849f03da 0x1bcc3898af1059a))))))) (q (q (q (q (q (q (w 0x4540d383ad0766 0x75c18d8b36838b 0x5e40e284ce842f 0x212c3f78657034e) (w 0x35e41d682171126 0x56a0bcc49f059a 0x5e422f846908ce 0x35e432b83ad0c6a)) (q (w 0x3b40eb849f059a 0x3cc52f889301f2 0x13dc28f415b834e 0x151c692417998ca) (w 0x5e425a83b302b6 0x75c24f82cd1af2 0x69c52f881101f2 0x352c487898c82b7))) (q (q (w 0x297c37b815b0a82 0x75c54c82e301e6 0xd546bc88fd015e 0x127c3408057059a) (w 0x219402581a709ca 0x1c7c384877b0f56 0x219c52a8a9710de 0xc54193886b06a6)) (q (w 0x154431985a480af 0xefc409811903de 0x2d6c3c18ab30dfe 0x86420240af884e) (w 0x1f2c22c83b90b4a 0x21b43ee886515e2 0x5e6372838082b7 0x2a5c2728c550db2)))) (q (q (q (w 0x127c18a832710ce 0x49426741c580ae 0xf440348402842f 0x119c37f815a8487) (w 0x133c057811b08be 0xcbc359880b1506 0xb9428a851903a2 0x12e425d8a9909f6)) (q (w 0x2a5c62a8af10cae 0x21bc384835510ce 0x23f434088651af2 0x127c2728327059a) (w 0x7cc2d240af862a 0x2cc4145829282b7 0x74404c800503da 0x69c3778711059a))) (q (q (w 0x26435982e28133 0x56c22c8a830d3a 0x119c2a683ff037a 0x1124230845f08d2) (w 0x1eac28a84b30a32 0x1f74578871f0ef6 0x219c54b8c5510da 0x297c34088651af2)) (q (w 0x3cc37787530dee 0x139416688fd015e 0x1c241aa81a7093e 0x26618a832710de) (w 0x2a5c3d586e50d49 0x1c241aa80f30df6 0x2bc52f86d910de 0x219416684e511fa))))) (q (q (q (q (w 0xc9c4338681093e 0x1b9c2a84247862a 0x1b5451e42699032 0xa6c1ac86e50533) (w 0x7441108219000a 0x14f40d3868105c6 0xb3438487ab062a 0x8a2110c46708d2)) (q (w 0x2bcc0f68b310516 0x1a7411082e1066a 0x10140ad84591506 0x118422f84670772) (w 0x18d412382690836 0x1f2c36c8099096a 0x2bc0798a5f0df6 0x1dec3d5804b034e))) (q (q (w 0x21b43ee8af10cae 0xd544338a9700ae 0x21946bc886f0e12 0xc9c16688fd0d02) (w 0x71418a849f09ca 0x2cdc1458b308133 0xcd437d8af303da 0x2a6417180f3065e)) (q (w 0x35e447e809903ae 0x15c0e282cd06aa 0x21943d5877b0e12 0x1a0418a832710de) (w 0x15e0d384e5093e 0x133c58383fb03c1 0xee437f80e30133 0x30545f7895c815f)))) (q (q (q (w 0x20a20e2cd730fea 0x26ec09a812b166a 0x264c59a895c83c3 0xacc36f8d6903c2) (w 0x8b40f581c50462 0x2bc010802d004a 0x109c3b1876d0f86 0x69c340878d0efe)) (q (w 0x13ec437877b0cae 0x2a5c25c84bb0886 0x127c272832710ce 0x943b58a32815f) (w 0x49439a8737005a 0x1534267859f01c6 0x1a04057846108ce 0x2bc432b8663034e))) (q (q (w 0x2a5c25d886f0ef6 0x139424f832710ce 0x38e3b182d6815f 0xee4230845f0641) (w 0xa3407187c90f1a 0x110c05780090002 0x1f7425c84bb09f6 0x219c436877b152e)) (q (w 0x127c340832710de 0x2be32b81a709ca 0xa62092c5710095 0x15142a186eb16de) (w 0x15c025853d0bfe 0x4942ff41e1806e 0x17fa092c03700ae 0x2ba110c03700ae)))))) (q (q (q (q (q (w 0x2be02b804b03c2 0x91e51486df08c5 0x219425c8125064d 0x127c12380af0fe2) (w 0x46439040af89ca 0x1f243b1411982aa 0x1242028c5b0772 0x118422f84cf0086)) (q (w 0x12426741258002 0x1d8c1e8806918b6 0x4092878d044a 0x8b40f581c4848f) (w 0x1bfc010802d004a 0x7160d385510232 0x714134c6df02c1 0x109c46787831026))) (q (q (w 0x35e43ee8443048e 0x1a040d388650cae 0x2a5c25d84fb0972 0x21bc3bd84e510ce) (w 0xa6624f832710da 0x23e414dc3731711 0x7142a782991326 0x1e0c21388cf1026)) (q (w 0x13ec25c8443048e 0x1f744338a970976 0x195c0578d7910da 0xc9c437877b10ca) (w 0x13940d3804b00ae 0x3572057c681093e 0x12c057854b0a9a 0x12e2057c22100ae)))) (q (q (q (w 0xc9c4338a970ae2 0x8861a58390838b 0x120c3758b6f12e6 0x12c05785450a86) (w 0x4d441440af80ae 0x15341238d368533 0x1db404c42d78a92 0x89404cc0df0ec6)) (q (w 0xac16b8999048e 0x133a170c5490a9a 0x69c24f87351b16 0xb6c4ae43158056) (w 0xc7633a831b92f2 0xc52190c53d04b2 0xea4123878d0132 0x8940d3849f0056))) (q (q (w 0x287a04cc02b034e 0x4c40a5422581e2 0xd4e4ae88dd0677 0xc842a7867501da) (w 0x264c19d88f886ab 0x3b4190854f06aa 0x2be05780570096 0x25e44ae8c1311b9)) (q (w 0xc862a185450a7a 0x15141908b6f0441 0x15142a184830a86 0xb5c16a81188443) (w 0x1b2454142d78fba 0xd562be89688643 0x139425c850b0a7a 0xc9c4338a97093e))))) (q (q (q (q (w 0x35941ed43738626 0xb5c3e78003075e 0x35fc12388cf0f06 0x1a04090854d099e) (w 0x219432b886f0ef6 0x110c27d886d0fba 0x127c27284b90976 0xc4c1938867152e)) (q (w 0xfde08d8b2885af 0x133a190c2d50642 0x9411683db05ea 0x2a0c37f802d075e) (w 0x195c24f81c10642 0x94116441f8a96 0x10e659286ff005a 0x2eda1b9c67506e5))) (q (q (w 0xdec56383910542 0x118426781151aee 0x195c3408a4315ee 0x283447c8a3110ca) (w 0xae40df818288cb 0x94013823104c2 0x57c37f8d01005a 0x70420f83210d42)) (q (w 0x1cf421c81ed03e6 0x1e2421387550f9e 0x152c467878d0f06 0x28c44bb824708ca) (w 0x13ec22182d706e6 0x127c34084b90976 0x1dec3d581a709ca 0x219c54b886f0e8a)))) (q (q (q (w 0x21b43ee88650cae 0x24b2013c313064e 0xe420afc02b02ba 0x35ea0c1c0a91762) (w 0x316a0dfc2590cea 0x9860f881c1808a 0x48c0f881c1099d 0xf6a0e0c75d0de6)) (q (w 0x98421c87c103e6 0x1fcc1dc87650f86 0x316a15cc41d084a 0x2e8216bc2f51b1e) (w 0x2a452842f59b1e 0x96e054825a86e7 0x2d221b6c0a906d9 0x2a41a2441f8152))) (q (q (w 0xd0e0548342868b 0x2ee2233c0a916b9 0x2a45ea448d8152 0x13ee054888c8943) (w 0x315a2cfc0a91881 0x2a41bf45a58152 0x18460548b9286ff 0x26fa009c0a90025)) (q (w 0x2a45cb461d8152 0x18d60548acc8c67 0x7200cc0a90031 0x2a4484401d8152) (w 0x18e60548bb08c6f 0x11e205cc0a90171 0x2a463a44798152 0x1ab6054878a8d4b)))))))) (q (q (q (q (q (q (w 0x33aa35cc0a919cd 0x2a452646c98152 0x17a605485e88d97 0x29c2376c0a912f5) (w 0x2a468347118152 0x1c860548d3e8e2b 0x80a069c0a901a5 0x2a41be42038152)) (q (w 0xad412f82be8153 0x182c169875f184e 0x57447e828d04c2 0x127c0e087cf02be) (w 0x195c437877b0f56 0x6fa130c02b10ca 0xafe10a86a700ae 0xad21bec2d31505))) (q (q (w 0x1bdc682821b0f1e 0x19d44b7421b834e 0x1a8e16986a28e77 0x25e239ec6711425) (w 0x2a0a3a9c8dd150e 0x31b407e475598c2 0xb4c6af4757964a 0x3843aa83f68ed7)) (q (w 0xac21c86ff03da 0x1b9c12c44398f7a 0x1d5610a82bf00ae 0x1df618986e7015d) (w 0x1e26500867912d1 0xcc4395478b806e 0x211c54180fd0c32 0x1d8412f85870e66)))) (q (q (q (w 0x8bc3ad87630eca 0x1a4267804918b6 0x195c146800907a2 0x161c0718a8280d3) (w 0x1a41dc87c30f92 0x195c14680090056 0x181c27e809880d3 0x127c09286e500d2)) (q (w 0x15c02584e50d02 0x21bc3bd8215015e 0x219432b886710fa 0x12cc193886d0fba) (w 0x2a0c1fd876e80d3 0xc5406f80e1099e 0x15c2728681093e 0x195c437877b042a))) (q (q (w 0x38e015832710ca 0x3843e185871505 0x13f40718b090772 0x1394340849f0132) (w 0x2bc0d380570096 0x2a5c437877b042a 0x1f74432865710ce 0x1a4015832710da)) (q (w 0x69c06f87348133 0x1a404c878501c7 0xac67b86570096 0x85402b832710ca) (w 0x1a624f868109ca 0x133c024804318b5 0xa345d4860b0093 0xc561ed84ce8133))))) (q (q (q (q (w 0x1d743e8809901c6 0x1b642a88813102a 0x1a420d841d0752 0x12c2728681093e) (w 0x1dec10a80af00ae 0xc9c432865710de 0x5ec0d140698056 0x119c177417382e6)) (q (w 0xadc143892f12e6 0x1ccc07e83310e4a 0x1d6c3b1875f04be 0x1140268c5b045e) (w 0xa3408f81cf099e 0x136076878b0012 0xcc468282b50191 0x6846a48b430dee))) (q (q (w 0x66e0d380df0336 0x133c0af80f102f1 0x1114223804d0336 0x1524170843f0752) (w 0x33dc034854f0a9a 0x1a0424f84b30056 0x2bc02581a709ca 0x21f4437871f0ef6)) (q (w 0x1f74432865710ce 0x1d543c5832710da 0x122026c21500ae 0x1cc43bf876108c2) (w 0x407e8cf70e5a 0x632b81a70012 0x353c3e381e715ed 0x2db426780e108c2)))) (q (q (q (w 0x12632b81a701c6 0x1e0c37e8461042d 0xa451987670eda 0x69c02480030046) (w 0x1e2c67b80010cae 0x3843558a828007 0x28ca024c1a716da 0xefc02480230052)) (q (w 0x153462c84490ed2 0x146400080030a9e 0x13425a851d09ee 0x219c432877b152e) (w 0x2bc3c5832710de 0x15c2728681093e 0x1d5410a804b034e 0x133c1e882b88003))) (q (q (w 0x1a0424f8123048e 0x69c02b804b09ca 0x21bc3bd87ab042a 0x219432b8867152e) (w 0xc4c193886d0fba 0x15c08a82d68007 0xc4c193886f0ef6 0x99c1314029842a)) (q (w 0x7b457983390d76 0xa42678d5118b6 0x1d6c27e8a8305a6 0x1bbc37d8459084e) (w 0x21f402580030dfe 0x1dec432865710ce 0x15c189832710de 0x127c2728215034e)))))) (q (w 0x45417a40298d02 0x118409284cf1086 0x1a0424f80f10052 0x12c0d3805709ca) (w 0x21bc3bd80ed042a 0x21b43ee88650cae 0x12cc0008313064e 0x298056)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2454429084401321621242482738405397),(1,11053788213384557195779689090892014872406968557572),(2,1900382778440186671201445867715959339278727740152667586564),(3,1491011),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,1382810916256480792869005062131247155337568276),(20,11419330881029195758642856958970364079608663613461),(23,126033025614159698469126149),(25,792726454291046533),(26,103366240837765),(27,15099961385),(29,125355601207437),(37,50779349004306307181355049),(39,139654620700759),(42,122060220211335),(43,50779349004302458756177961),(44,1040457421293019305),(48,131404995559591),(56,370271081356612996638038617247378606964740),(63,8560081976655388745861),(64,923348437818286213),(76,1152671843508078482009425751008793809112638375335545630299524262060036),(77,139100368961684),(79,846786653983331405525146026057),(80,8301958157414907936913),(83,544759511306613043529272934533),(84,1148518521837469846),(86,389300641935207681905832873525591345864708),(87,3407751859117066822048974518009897),(88,3189150858733424164177580376726053472253952017),(91,139646433460276),(92,99516675252369),(93,8117243001649165139996),(94,1121524411662123108),(98,815247201072742524),(101,16711442559),(105,6862968007225662095493),(114,130869245464505973024653331),(115,1204360),(116,13872496534515737878569),(136,990909029500035205),(140,1062178850868924119162109984787),(157,118210789040275),(158,100616656642183),(159,126035018231857714196570165),(160,118209782292615),(162,9187518998432269648040),(164,6678514077287784103964),(169,11812593831),(173,886400735498763035595321565225),(174,2150158273491421285300415744196626),(176,16979460148),(179,999920078253432979),(180,5571511255235857735735),(181,136904298799161),(182,846818997065652296494661386310),(185,708120443072083948519915954190),(186,160630060596891669320068071977207424327702),(187,3547423),(188,567522280646033436),(193,1148521271220519060),(196,767558491468922935149192454185),(197,11363464596172743024660),(198,92367500550184),(200,139654017433777),(202,2393477854722759352351050097147924),(206,136903627563176),(207,8265123243004034752625),(211,67),(212,139654956302388),(213,215420307399721715249061290004),(214,64080447947945132453707920),(223,8322318388),(224,19737304531459904732581148527558145835599185133197792341278724),(225,139103322087612),(226,20106683047034715207992609949413212180),(227,127008023060627),(228,1441853),(239,247607956756593339174915981316),(240,3407751859117066763501077971517481),(244,1026919682631049348),(250,108203325431501441642864647),(253,59488916131983744046680402108340305926),(254,10847144907794660253702),(255,138550612820068),(257,1040433780048076967),(261,15503646895),(263,8560329690579020873862),(264,1035923583082487942),(265,1035927981531652230),(269,28318010481237241652865143413875305220979046793220),(270,130857386434599),(271,17047691427),(272,4575229431676464971828),(273,139652339048534),(274,262471398990104467994314973190),(275,15101296847),(277,1116992766971650089),(283,20771479603946580317128939724305834004),(289,812120101089538250969568321543),(291,9442694481996107913105720015088432212146638560787966930104669330980806663),(292,9335079442970970398868),(293,38085074311364760144543774),(296,792726454290939941),(299,119989097627488584571437060),(300,138546787418164),(301,102266259734690),(304,5721985612430518918804666358816027885794439693621908051837094110952448085682215362578),(308,139096744730676),(309,255925562459827751795647079214808910571453469908262933),(311,126941195826498353548787724),(317,131401304367238),(318,9298226493818341236872),(320,138554371571901),(321,126035202699298451896287282),(324,31240913386210273125364440671700057763868808830997),(326,465555461777269711263840507267469782843399),(327,19888187912434320179944765343773305535281906459827633412972573),(329,1814678264449886429629721034218077748269536200645098389508),(331,93696104703966975552249871),(332,9297983254904349687932),(333,1499295),(339,999899734335545494),(343,16040902799),(344,812120101089506725772176728081),(347,14610330271413866733609),(349,846786653429897554816791928851),(351,76469022671120475678744617),(365,17114579127),(366,1026913082138239016),(367,69288118900981029514072215501398286389),(368,77354553196512116024162058363604414379798104202458974439901788734716092080149),(379,990853497115705360),(380,11437260579666835849238),(384,93696104703966975753502742),(394,465560446382248952938206755034942945804294),(397,999898081778909236),(398,1139532759971577908),(400,562197980314385210266791221377714966945811),(401,128150638163960843855085594),(403,13872496536164938457144),(408,14020088505352482938909),(413,12282224788),(417,851279847053607069),(418,1139514621251829917),(425,810729300411449374),(426,999920075635687476),(427,1135011022027219100),(438,105014904504479),(441,140200551743650),(443,108203214782563847118823494),(446,124826092412243085021896759),(447,9408839372378203242655),(448,69276749185052),(449,12282355862),(460,127005875314838),(464,216060880781411),(465,70125113953013925757911172),(466,896305396087570564),(469,107598567378292547061915721),(475,487333532955966191557898434356806246760452),(479,218259904036963),(482,1026932878649892996),(483,125359158239381),(491,108202698242201285713911815),(500,13490110599),(503,963883583378350214),(504,1035941177416278150),(505,1035945575865442438),(507,93696104843582412694151187),(520,109959283810345),(527,96767896182941),(529,140202833739983),(531,15053020595190753755202),(533,923326993851793540),(535,14295474326),(536,932334193106534532),(538,16711983305),(539,986377388634980484),(540,1391975515101664745492021868026038911671872689066608445252556009152518),(541,119860593524899),(548,119688268305299409180672066),(556,224307217989731),(561,69277554925622),(562,2311191860947657768876012834179906547465533653418611589150),(563,103915996954786),(572,140204712583330),(577,1134976383651856414),(582,103915527094429),(583,831924723608170158329017245737),(587,13245041498890371907606),(592,100617126428829),(596,93091014604860055328292869),(600,12752117927),(603,1967626492090101650069814245589012),(608,255046176864326375480163336233),(613,12617996333166656798742),(616,140202162643142),(620,3969686470582679748221268326546125840978395172),(627,1228809),(634,139654620749944),(636,14610298722576975142956),(637,103364965949585),(639,127008023060630),(640,1144000075648606236),(643,1785062519713513841494781069770772),(644,13490380935),(646,1134976383651856412),(649,1026889990984351772),(693,17114521759),(697,1144036365907771488),(700,623989790068521251448236376220),(701,735374770530772821302925762601),(710,1393962652311383053320290390642009411860971540),(719,96768567296159),(722,139100905914530),(725,122060220801231),(726,16711999689),(727,12147892357),(728,1035932380182200488),(748,936859236700815493),(756,140200014790813),(765,1540159),(767,123153624596532),(769,2194765594839553207262495396354352888779693438820270784516),(772,107598235323379625314820132),(773,54172044679000361373051270024059551785),(776,104465752670353),(778,107599010100150317097787465),(780,13429734148748914294828),(781,93089354384378223936118804),(782,103366375260305),(784,130307430383788),(785,138554371571884),(791,1148546013588103383),(793,140200350335121),(794,102266460979345),(795,1148541615004549255),(796,1148522920487960724),(799,36573806527533662142373929),(800,131407076245678),(801,139654017433774),(803,2109598406346506581414622848909320),(805,140203370799287),(807,15100272733),(810,309517654471344368206515503124),(811,3383639),(812,732891031327367257607480066056),(819,15643388478538002350130),(830,140202833535135),(841,92367097700392),(849,8377402724799424430658268760039462),(850,65894390187793823386845316),(854,103366240985236),(860,89071113445521),(868,1148539961643098269),(869,139100503163025),(886,102266461036706),(887,1751936540138848260),(888,136897519493157),(889,1769950938648330244),(890,516157),(891,1787965337157812228),(892,124824616379946375282081811),(893,1823994134176776196),(895,1842008532686258180),(896,13134568226422340083780),(897,1042370297902406326266942881811),(898,126035128849273411341033549),(899,3514653),(900,3547445),(901,118210252169382),(903,3252489),(904,1013429776953188487),(906,1013429776952729733),(907,3350799),(908,19608344260406572546786495825784938534),(909,136901412159542),(910,3481873),(911,3547409),(912,96768701513885),(913,3481957),(915,812122821762932697843544236040),(916,1769972931565568044),(919,3252501),(924,139104864895060),(925,16979419188),(926,16979419236),(927,3416349),(928,9297978755151536250903),(929,16979525716),(930,3547421),(931,3383583),(934,2190757759251544524219286053765156),(935,3514655),(936,17047715961),(937,999898081778892830),(938,36573843416523159011762217),(939,28319895109266967875661249366473464143134058577941),(940,3350817),(942,3219749),(948,3252519),(949,124825944748209705295765559),(954,9298185943824139460677),(955,3481897),(956,2695465),(957,3547433),(958,3407744426338748788941762572263465),(959,14352044320389790793794),(960,1783483730447679532),(963,1842030525603495980),(964,123152013983796),(965,450412743120814121),(966,14942340130748496445506),(969,108203546837467422882455593),(971,2109620680803662948188856632287240),(972,3449141),(975,943342954769967026144683524116),(976,14295302277),(978,3449143),(981,3547447),(982,10067517575),(983,36573991003988746660413476),(989,13490266262),(990,3350847),(994,257522056942897136030431387656),(998,3252551),(1000,3285319),(1001,1035946125218201747),(1005,3481929),(1006,3514697),(1008,15385134061506068627506),(1009,15532708014095745040434),(1010,17114316975),(1011,15938536383717355175986),(1012,567647482688692371098211988829132670017573),(1018,1143997327339405366),(1020,13208332683068834390054),(1022,108203214782563847118823462),(1024,140200014839952),(1026,1035932380182225064),(1028,123156577591336),(1029,20740267550940634260273044239608326217690979229291307411406852),(1035,80273342496875),(1039,756685010740740136),(1041,1026900988382969956),(1042,900800198816596040),(1043,954843394345042004),(1044,1134987379439861884),(1046,1228933),(1047,127005875159175),(1051,1144013269788139572),(1052,69125028087449841710086479250392236105),(1053,3449191),(1054,14899929223),(1056,2941239),(1057,247610980104290664207699984388),(1060,1143994578694602878),(1063,31133566489239492302766102),(1064,80273342496880),(1067,309521885785468468857410125844),(1068,963850593599782998),(1069,819735405523927094),(1070,1035908187637710950),(1071,1008886589873487968),(1072,810728206269186100),(1073,657604719426961424),(1076,8301814042776789221522),(1080,2535551290943898797158613677056029),(1081,8523422693281852891271),(1082,7221300422609028972431230869250068),(1083,107598382910851808959569961),(1086,3416445),(1087,1117012568181407864),(1088,15906341037),(1089,1134999473597915176),(1092,3383679),(1093,1116993323036344440),(1095,13490167941),(1098,6004209797271324806532175642304529),(1102,140200014823574),(1103,1044962120432017577),(1106,7748766872050519959116362566647870),(1107,14295834757),(1113,36573474445607390108893204),(1119,103669742742809814099181590),(1127,2515281263158786803703400460992540),(1132,711649014467035166),(1136,9298122900031526633561),(1137,1022566885453503851782761398294),(1145,314467903544836201234215338025),(1150,933433389199311043900706537479),(1152,255046175978743031858834210824),(1154,13208364209366676987945),(1158,70126110207819738898407560),(1159,123314344747336099095494722),(1163,140203236532431),(1165,767558491468895913001336774678),(1167,139101979844796),(1169,2109620692288900960889202582781972),(1171,886400735498763035597402202185),(1173,963886881912594521),(1176,9335079445719749468308),(1178,1139536065151082644),(1180,139646433435745),(1184,981901280825409620),(1185,484579372508127609298420768501293839138852),(1200,8486403092793753395252),(1208,37272083048780572420597276233285205777193980411910),(1214,65969876167093161339265914265216925700),(1228,122407650373614628820762655),(1230,9371972920119111884869),(1232,1026919679208005684),(1234,1144039658134380649),(1235,1044935730206638215),(1236,1026920778719633462),(1237,2576128490155799620174094440783916),(1238,125357748330601),(1239,108203214796074095909396553),(1240,1135032458745421929),(1241,36573843389496063554945046),(1243,126451958227045),(1245,824257697989820468),(1249,12282364079),(1256,93091014622876103306788905),(1266,555397317154977940980453144315886589034562),(1275,555397317154977942491610418834173057417282),(1290,881451091072486304541118472233),(1295,2150165700526935801809428260470790),(1301,11363757331797856657444),(1303,1134989577791389726),(1305,49187399129987718734583325122975825926),(1314,21103725755664602793293956060455157782),(1315,126458267099304),(1316,1035927977974374454),(1317,1008923978503233625),(1319,103367511432038939215175702),(1321,292182262422707962826025254932),(1322,3416421),(1323,812120101642945084477869203524),(1324,3383607),(1325,231981141728482844655400983932343267865469223761395716),(1326,860283745827127432),(1327,15089819494550180372486),(1328,12617996333166656643094),(1329,130307430424748),(1330,93696104730989123407880214),(1331,93694961032856553415680031),(1332,12544200349122673844244),(1333,14899929247),(1334,1026941673467609245),(1335,14429520007),(1337,103366367693365725098336287),(1338,126451958227017),(1339,136351589564536),(1340,12147720312),(1341,16711122996),(1342,2810197),(1343,12654862798066708676628),(1344,140201759989950),(1345,15237560108916392214578),(1346,140202833838239),(1347,17114579103),(1348,846786653651262990050518294547),(1349,15100870713),(1350,16711753897),(1351,1121496374115369014),(1352,819748048967630902),(1354,262468981064678267941168398340),(1355,3416405),(1356,11363739315200122454036),(1357,812122821762973238486863740936),(1358,12581242475300793319484),(1359,1866192158128120523177374324523020),(1360,15101255839),(1361,8412724170455587283040),(1362,56830784658964547859598668365763633174),(1363,954868135906754644),(1364,959379434061930644),(1365,2793769),(1366,92367500582952),(1367,1116974629257904180),(1368,81921133150260),(1369,262470492037476332793191841836),(1370,139100301492276),(1371,16979525684),(1372,107598235323386772274618404),(1373,109959216431156),(1374,7933005284632488460420),(1375,1144024264904417352),(1376,17114202271),(1377,3088693),(1378,8458230324885248585012813404741700),(1379,1148541610709139598),(1381,2150190453584585897409895756611588),(1383,1044947826982305928),(1384,1144032512986611838),(1385,3416373),(1386,1116972980930379896),(1387,2793781),(1388,12580931688989460824084),(1389,1785062519713513823478733091405844),(1390,2924885),(1391,2109620692289638961272484285153300),(1392,855784546259771542),(1393,954862087519248519),(1394,3514709),(1395,127554691555464),(1396,139102986403949),(1397,3088725),(1398,119860593524848),(1399,1013428126947205270),(1400,3383655),(1401,1819512527466643500),(1402,139651399524424),(1403,2555846082366163931527589801771038),(1404,12027736547755672788998),(1405,628911624662493794067850821662),(1406,1144030861974184020),(1407,3166850113202627131669033295454382120826470417),(1408,36572293687334791498874900),(1409,255043456596755788029891960852),(1410,10939973686),(1411,103366958002694580072947734),(1413,16979984541),(1414,3121461),(1415,3121509),(1416,13490110609),(1417,9298113886230101631065),(1418,945824577910340335370110746686),(1419,933434598162037657476048125972),(1420,10537205893),(1421,139652204830804),(1422,136904701436071),(1423,1906761930002459846718472539512863),(1424,3449175),(1425,1116994974048518160),(1426,93696104843579114092019731),(1427,11363464596172743024676),(1429,113643491687314119574593577),(1430,2793801),(1431,103064763441275221303672900),(1432,93696104730989123407880230),(1433,3514711),(1436,1139514621787815964),(1437,102762273731957281459183645),(1438,107598124629397786098835497),(1440,103366625961301253502320695),(1442,103669742715787666243502102),(1443,17281748995341499459412008397556727816),(1445,102762421323925919114084425),(1446,1026930674592751688),(1447,8412616116498780954676),(1448,8412616117598292582454),(1449,127006345191599),(1450,936841640957542536),(1451,1026930671908069381),(1452,125351372595241),(1453,14610298737421724516418),(1455,2190757759251544668348219971371016),(1456,2924841),(1457,2109588501919387212659114977165320),(1458,102762273731957281459380292),(1459,1785067471473744751977227037753366),(1460,17114710199),(1461,1117018059497611305),(1462,19949194611137382822494212),(1463,105011816611870),(1464,1121496371095347241),(1465,1228821),(1466,99136972084698533870510150),(1467,12544457057050414456914),(1468,15827720793143261036564),(1469,13490266260),(1470,124523196739434889154707524),(1471,17046675553),(1472,77078171589914098054824056),(1473,1013431976714690759),(1474,2454429084098647300345526502080548),(1475,2924887),(1477,93696104825568014184669206),(1478,89465565527763906139070500),(1479,38365811920806453636391324482660539411576364630033),(1480,12282355881),(1482,102763306745121808962527252),(1484,102763306749625409193877524),(1485,2150128559605231334346751075393563),(1486,1499311),(1487,140202162643145),(1489,77077544288009656045191330),(1490,767558489734897463723628347399),(1491,131404391579792),(1493,123709488226502),(1494,123709756727494),(1495,7221379649562506678158902086107156),(1497,9372062948129113825311),(1498,1144034165945630846),(1499,103915996954748),(1501,17114603679),(1502,14429888659),(1503,102763306808175503287689289),(1504,8376927351593283010995480424947750),(1505,9372081014208897974367),(1506,1368199),(1507,136900472963112),(1508,103065279950113134065795094),(1509,31133234447846165530722324),(1510,1144039658067206244),(1511,86869942444062),(1512,128150748948012475185659933),(1513,16912425057),(1515,123709823754441),(1516,139103322087625),(1517,63140865368410444705342629295335899156),(1518,544759510679549846363074347148),(1519,3449189),(1520,107599010140684363347304516),(1521,12581165904211053658180),(1522,139650191564854),(1523,3481959),(1524,309516142871316460353938964500),(1525,107598235323386772274356229),(1526,128107534540968),(1528,123709488234655),(1529,118209782243382),(1530,28318010464897041616727438137292993056726893772804),(1531,14295416979),(1532,123709018448029),(1533,123709958086813),(1534,123709756727453),(1535,8412535051706494820393),(1536,139650191532151),(1537,103371385356380809277882390),(1538,125352849416292),(1539,109959686627400),(1540,59489889687644719326815724926044258311),(1541,12281241623),(1542,125352446599209),(1543,1135043453593198689),(1544,13909268418326325411862),(1546,17114259622),(1547,1035945575865442455),(1548,139646433468537),(1549,1603340298196131876),(1550,140202833797270),(1551,100064081944630),(1552,139650191532086),(1553,963880278937100359),(1554,71952842199210164903807937833893027878),(1555,11437233557518913232918),(1556,138555109138552),(1557,139654890193016),(1558,963870386419851397),(1559,127558852092039),(1560,1144050653183541361),(1561,17114259606),(1562,1135043454063018097),(1563,1134986279256465449),(1564,487335859470047153388454588490772243734566),(1565,767558489734897463724165423142),(1566,819742001116930071),(1567,954842291477291049),(1569,103367511432038389325045782),(1570,102763306898245296610058260),(1571,14429905059),(1572,138549404885113),(1573,1144013269519704116),(1574,12148039800),(1575,108203214755541699262603271),(1576,138550545686580),(1577,15101296735),(1578,102763306749625409194074141),(1581,49187358565167906968323662714765377540),(1582,139654889152609),(1583,103915996545052),(1585,13134568226422474448964),(1587,12147720299),(1588,732891939054749636707565772808),(1589,9408974489713611079710),(1590,89464347826474012186419205),(1591,117659958976631),(1592,136353804632183),(1593,13245307245356535971896),(1595,981902380337037398),(1596,11732696745459447185438),(1597,1144037459044016224),(1598,7708197100478522779962659396091940),(1599,123153691910240),(1600,12581228962302216781874),(1602,123153826127968),(1603,136347831435361),(1604,131407076245695),(1605,140203169398990),(1606,215421516141055859897210675204),(1607,13171389648178554486852),(1608,144296839210555928168030771995941166981159),(1609,140202431144134),(1610,136905171468519),(1611,1076488417469587590),(1612,122608969900183),(1613,13872496536165005320245),(1614,136900472741928),(1615,118209782136967),(1616,123709957988553),(1617,123708951306399),(1618,9187491969135709249576),(1620,11274756136),(1621,631425892711165841502454333512),(1622,1148554806929318056),(1623,14429905044),(1624,1035950524204638342),(1625,812120101569158107083049582600),(1626,1035941177416278153),(1627,13490364549),(1628,92367366332456),(1629,138549740380200),(1630,8486515702033475092617),(1631,14430027959),(1632,756671264898752552),(1633,1049456924167422089),(1634,140203236188329),(1635,930967483902549332847837503541),(1636,10671497351),(1637,8458527408431780868292013197697044),(1638,136350716928040),(1639,27038962371686654977385556949101292786752914767876),(1640,1212551),(1641,1040455223679312073),(1642,2150190453584401461496005454520324),(1643,8412706189046654468124),(1644,17114300575),(1645,124825944730198057176080406),(1646,17115859209289541455071325853751853129),(1647,103366958029716727928627222),(1648,131407076384942),(1649,140203236188335),(1652,314465183129844807774209490964),(1654,1148539963522293935),(1655,2190757759251544668354817846444052),(1656,102762421346446116274118676),(1657,13134590746619634556964),(1658,123708548235321),(1659,7181467700),(1660,3088695),(1661,15101288603),(1662,11342684293),(1663,1148548761964372158),(1664,2576128491667288936085707345477676),(1665,1540145),(1666,21763099804354644795244548),(1668,70126220897290830721892486),(1669,12580949705037439189012),(1670,16118674511411818177634234159637700628),(1671,1116979029250982008),(1672,9408839381174497566870),(1673,140202833797328),(1674,574474001590606476477851811974),(1675,11342610565),(1676,11342626951),(1677,252559716987521837668862312452),(1678,123709488226505),(1679,262463237744553761983627837444),(1680,792726454291169425),(1681,93090424327065744601137181),(1683,139104060407965),(1684,1212439),(1685,1212425),(1686,99137377913068155010859076),(1687,110512261218452),(1688,1008926177124515936),(1689,123709957988497),(1690,2924853),(1691,262470492037476332790507159556),(1692,14430101654),(1693,812120101089538254818597478468),(1694,140203236450511),(1696,93091014604860055328464916),(1697,103367843595028905834700873),(1698,2028486098790218399601680219283477),(1699,10067443733),(1701,119687567288493311217205314),(1702,17614096571487847391846150224063021060),(1703,2150187984958800258232302042628102),(1705,17613609726801645310645872814238875652),(1706,8523817067),(1707,262474118076930293647676858374),(1708,99516809379901),(1709,139104060448925),(1710,4649138005708783386654),(1712,8412706189046654664732),(1717,17047134329),(1718,12147744889),(1719,98964570316852),(1720,89464347826477860678443013),(1722,89467447095659424043532296),(1723,815248298034036766),(1724,1860051524471373874),(1726,138553498476640),(1729,139653010104416),(1730,12282331286),(1737,138546988916843),(1741,462800636147486141472262206144633223823364),(1746,16979460196),(1747,12617965727),(1748,15053110685878018875453),(1751,42039289830444384228009018187709849641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6435d86e50c31 0x1ef44228369048a 0x13f45418459077e 0xfdc0f686d915ee) (w 0xc5b680e1164a 0xa464684cf08c2 0x12c2728681093e 0x1d5410a81a700ae)) (q (w 0x219c43e886f0f56 0xc4c19388650cae 0xe01584b30002 0x1aec57d832b0305) (w 0x1084212896f1b26 0xc30089290c0e 0xafc10a80570096 0x219c43e875501da))) (q (q (w 0x12cc0008313064e 0xe4431e8bb68007 0xc82014c37b0dae 0x109c5ad86ff077e) (w 0x290c2a3854b048e 0x25dc51288f90052 0x1a0424f80031462 0x14f40d3805709ca)) (q (w 0x1eac15f82150096 0x219432b886f0ef6 0xc4c193886d0fba 0x10e2001c02b0002) (w 0x1d741d087d10132 0x154440988151032 0x20a2015c02b0cae 0x33440a580498252)))) (q (q (q (w 0x2f0c4bb89d7196e 0xea401586bf0db2 0x1314001841b083a 0x12c2728681093e) (w 0xafc10a81a700ae 0x1eac432875501da 0xc4c193886f0ef6 0xa8c23340038002)) (q (w 0xae36b8183072a 0xac46b83490721 0x1361fb8359125e 0x14f40d3826101e2) (w 0x15342a7886f0f56 0x3b40258cf70a92 0x13940018121099e 0xc4c19388650cae))) (q (q (w 0x15c24f86810002 0x1b940df4003842a 0x25ca034c21500ae 0x85402b80690006) (w 0x23e40148a428007 0x14644bb8029944a 0x13dc29e81a715ee 0x1a436c825880d3)) (q (w 0xafc10a80570096 0x2a5c00184b50eaa 0x4189832710ce 0x522034c4e5093e) (w 0xacc3728973125e 0x15c28e8c8d1ae2 0x12d4437877b034e 0xc2a58867152e))))) (q (q (q (q (w 0x1a423084cf022a 0x195c27282150096 0x4189832710ca 0x25da04cc49f0d02) (w 0x106c2a5809908ca 0xafc0d3805700d2 0xc25a84f70eaa 0xc4c1938867152e)) (q (w 0x12c272849f0002 0x3b40264069842a 0x26634e837c809b 0x8c6b8848f080d) (w 0x1b94026897281c7 0x26457980e301fa 0x1d5c0f881ed1a9e 0x1dfc39783bf0fda))) (q (q (w 0x147428c84491332 0x153c2a681bf099e 0x15c34080690242 0x1eac3aa853d034e) (w 0x219432b886f0ef6 0x12d427b886d0fba 0xc9c4338a970006 0x139424f80010626)) (q (w 0x15c67b82150096 0x8543be4001842a 0x13615982288007 0x1a6177838d039e) (w 0x28ec0dd82bd0191 0xea422380b51a0a 0x109c1438c5b087e 0x2edc389875b096a)))) (q (q (q (w 0x2db43778a1f0dfe 0x302463680690382 0x290c0f9837b164a 0x2bc518897711f2) (w 0x2a5c32b8af10dce 0x21943d5877b0e3e 0xc193886f10ce 0x15142a085430a7e)) (q (w 0x12c2728681093e 0xafc10a81a700ae 0x1e2a001c00101da 0xe001821500ae) (w 0x1a63728679142d 0xe1436b82af0365 0x257446e89790262 0x12c29e805700d2))) (q (q (w 0x1a6000859d042a 0xdd4064cb9d0b61 0x1fd2092c98f01c7 0x4940a589d9196e) (w 0xb841d486e512e6 0x69c02b868100d2 0x167407682150096 0x195c437877b0002)) (q (w 0x12d443687dd10ca 0xc9c4338a970a3a 0x1b64272849f0006 0x49631c802a80d3) (w 0xc6c0a4c6790a25 0x14f402b80690db2 0x316a034c2150096 0x31b4377875b1a56)))))) (q (q (q (q (q (w 0x7cc0afcb251812 0x15c272868100d2 0x40768215034e 0x195c437877b0f56) (w 0xc193886515e2 0xe10a805719ee 0x1dec32b8af102bd 0xc9c43788650f56)) (q (w 0xc057831303e6 0x139434080ed0002 0x610a81a700ae 0x26ea001c6e718fd) (w 0x22e405d85e90022 0x142c0a4895d12f2 0x219c54b84b9188a 0x127c0018a8b064e))) (q (q (w 0x410a805709ca 0x85433c8cd680d3 0x2a5c25c850b188a 0x1a4189832710ce) (w 0x2ee000849f09ca 0xd520a4c01310c1 0x2a5c25c850b0176 0x1a4189832710ce)) (q (w 0x15c272849f0dce 0x410a804b0a7a 0xc4c0e2802680d3 0x139424f8069015e) (w 0x410a80570096 0x2ba05dc6d900d3 0x1a42a180bb004e 0x85402b804b0002)))) (q (q (q (w 0x9e60a885a8003 0x5cc267828b0c15 0x1bdc05981f5023e 0x2d6c57b8ab30f9a) (w 0xb6c4c740698d02 0x12c29e8a3d015f 0x2ce37286d9042a 0x63a05dc0c705ed)) (q (w 0xd24177803b0d5a 0x1aea01dc589020e 0x10e41b4858b0632 0x152427e85470f7a) (w 0x7b40f98d4f12e2 0x1a040048b2507ee 0x1eac4328313034e 0x1c1443e886f0ef6))) (q (q (w 0x2a5c25a8b4b0972 0x405980e910ce 0x12c23084e5093e 0x13e411740c7842a) (w 0x11416982f903a6 0x1cbc47e81f1051a 0x133c06380fd16da 0x12e425a83b5191a)) (q (w 0x69c02b8681093e 0x1dec3d58313042a 0x195c4338a9710de 0x139405980e910ca) (w 0xd6c57b40c78002 0x234207ec9ab1566 0x142c372897314da 0x31c10a80570b12))))) (q (q (q (q (w 0x7b45c240c78002 0x2640afcccf0f02 0x2194189858b0c2e 0x1bdc074886f0ef6) (w 0xc4c0af4173834e 0x1bdc074886f0ef6 0xce435d415f834e 0xcc42ca815f0cb6)) (q (w 0xc4c340828d02e6 0x21f452a886f0ef6 0x3a4432865710ce 0x5ce177897282bf) (w 0x13f435d86e50656 0x73c076805716b6 0x12c382887d0b22 0x3dc0af81a70dee))) (q (q (w 0x2d2c25a8b9901e2 0x14740748867152e 0x127c2728215018e 0xa3a0cdc0b30002) (w 0x1aec32f82fb0516 0x6860f6851d0626 0x5fc14982b702e5 0x4540d0832b02f6)) (q (w 0x118422f8469099e 0x1bdc3c081ed0336 0xc4c02581a700ae 0x21bc38f877b0f56) (w 0x74c0e780ed0cae 0x1a04432858f0132 0x3c407b815f0b22 0x12d410a8b4b1732)))) (q (q (q (w 0x31c28e849f152e 0x2cc074886710fa 0x92a0b9c00109ca 0x1b9c61380690a92) (w 0x118402286bb045e 0x7c426782f90cbe 0x1b640b9812311fa 0x74c2c785910132)) (q (w 0x12d407880f702be 0x31c28e8b991696 0x69c0258681093e 0x1dec3d58313042a) (w 0x21f454b886f02ee 0x2bc432b88670e0a 0x139405980e910ca 0x3b46ac40458002))) (q (q (w 0x233428e8b990d76 0x25bc60d81cf0076 0x127c02286010c0e 0x295454b821500ae) (w 0x2cc074886710fa 0x78201dc00109ca 0x1432022c03b042a 0x1c41184069863a)) (q (w 0x13644a1826d0916 0x324405a81d30f5e 0x1b1c35087fd03de 0x1fb42c281bd0fc2) (w 0x353c38787170eb2 0x151c5ad84270efe 0x118411080690a9e 0x3c407080df099e))))))) (q (q (q (q (q (q (w 0x295432b8af10972 0x21943bd871f152e 0x114193886f10ce 0x1394340849f0012) (w 0x12c29e81a700ae 0xeb41da803b042a 0x26a034c0010766 0x1bdc18d828d039e)) (q (w 0x15142a18d4b0906 0x2892038c53d034e 0x19d4062899319c6 0x7d40e780b70636) (w 0x15245ad86f7051a 0x14f40d38d5d0a9a 0x28ba038c68100e2 0x19d44c98bc30262))) (q (q (w 0x1c435f854f06a6 0x13141da83b300d2 0x410a80570096 0x195c437877b0076) (w 0x12e4076886515e2 0x1141938867152e 0x2a5c25a849f09ca 0x127c022832710ce)) (q (w 0x180c18a404589ca 0x2bca034c0090236 0xbe40e9860b0516 0xa340fa84cf05a6) (w 0x1bdc09188fd03e2 0x352c3c687cd00d2 0xc4c34085410a7e 0x195c437877b0f56)))) (q (q (q (w 0x1a6074886515e2 0x151c3a98c5f0721 0xd642308d4f0a92 0xfdc07884cf03e6) (w 0x127c004811b164a 0x14f40d384e50d02 0x31e461c40098626 0x161448281f30d46)) (q (w 0x1c657883130d02 0x1c43a986750051 0x1eac432853d093e 0xa627280e910de) (w 0xa42a6854916b5 0x1c61d981a70f72 0x1ca42a487b70051 0x1184305828b01fa))) (q (q (w 0x133c16982f903a6 0x23f40f8828d03ea 0x1c43e686f70246 0x2bc43bd83130d02) (w 0x69c1da80690012 0x12e45a584b50766 0x195c24f8867152e 0x3a443787ab10ca)) (q (w 0xec022800109ca 0xa610a804b00ae 0xbe40e983631a01 0x23f40f8828d05a6) (w 0x152c5ad86f70246 0xecc00480290a8e 0x12e45a584b5076a 0x1eac3bd8a970cae))))) (q (q (q (q (w 0x3a4437886710ca 0x1a0424f80450626 0x69c02b804b09ca 0x2601d8001042a) (w 0x150c28b8d610ea5 0x162429e80570a8a 0x12c004850b0076 0x12ea000c001042a)) (q (w 0x314c0254029844a 0x2428580010bfe 0x610a80570076 0x26009801d10b5) (w 0x4c022c01d1051 0x12e24a84910e22 0x28c410a80570e75 0xe42000c03b0002))) (q (q (w 0xb045db403b88ce 0xcf437640578722 0x1c60aa80e480d3 0x49204dc6e71475) (w 0xdec01540b391fe 0x15a015c8f5125e 0x1b9447c8d7706f6 0xae059802b00af)) (q (w 0xdec56080690721 0x15c034c8f5125e 0x2a5c43383271952 0x127c01580ed0972) (w 0xae29e800109ca 0x15e166831111f9 0x24bc07c86c911a1 0x22da05ac97311ea)))) (q (q (q (w 0x236c49e80f90d92 0x2dec4eb40b791fe 0x219c54b8b4b0dca 0x3e4663850c818b) (w 0x2d406286e512ee 0x1394340849f016e 0x3b4015853d0002 0x23d4497837e816f)) (q (w 0x2dbc1ca82c1058a 0x32a43408973198e 0x2b1a062c001064e 0xb24098813d04f6) (w 0xdec56089930dae 0x25dc47c8a0d198e 0xc9c65480c50dca 0x2dc25c8a9710ce))) (q (q (w 0x1a0424f802b17a6 0xae29e800109ca 0x1d4205bc05714bd 0x2a5c5bb402b8056) (w 0x32a419388670166 0x2ce00084e5093e 0xe5c063c34706e5 0xdcc1c840df872a)) (q (w 0xb04162846701c3 0x39649780df81be 0x394372893701bd 0x15c49f40b38166) (w 0x109c45b8a5f0bd2 0x2a5c38284b918aa 0x256449e832710ce 0x139424f8ca911fe)))))) (q (q (q (q (q (w 0xdca074c1a70002 0x3c61ca8397069a 0x3de54b88671935 0x274c07c8b4b0702) (w 0x29f458340fd92e6 0x3de07b8b4a827b 0x127c07e415f904a 0x3b45bd86e509ca)) (q (w 0x25cc66380ae81fb 0x1b9443380af8d02 0x127c07e84b9152e 0x275a07ec53d09ca) (w 0x3e45bd850d01ee 0xb6c4c940f781da 0x2a5c4338cc702e7 0x3f44bb80f70972))) (q (q (w 0x3a42728681093e 0x15342a4853d0166 0x3064521402b8056 0xae01587508167) (w 0x3a600e80190291 0xe441cb82c506e5 0x3f60008cba81ef 0x24820a4c3730da9)) (q (w 0x1b94506417b8cf2 0x3b40bd812482ff 0xa2425a41258a7a 0x21944e98a970cae) (w 0x2d40578b7b10ce 0x1394340849f12e6 0x49407681a70a7a 0x25da05ac02b01fa)))) (q (q (q (w 0x1b2446a417b8dca 0x66e29e86e511f2 0x2a5c32b826b0969 0x326c4eb886710ca) (w 0x1524372850d16f6 0x1a0424f819b0a9a 0x5ec07c81a709ca 0x3b40158125016a)) (q (w 0x1b94414412581fa 0x5ee00d8011002e 0x299a05ac0b5024a 0x2ca092c86f0f56) (w 0x1b940ff40b3816a 0x1b9405740b581ca 0x9a072c0b512ee 0x6c0088017039a))) (q (q (w 0x14f405a80ae804f 0x139425c8a9710ce 0x1b940b940af893e 0x1a040728cc7015e) (w 0x12e454b88670a7a 0x2cc3a8849f09ca 0xe42015c02b01fa 0x2792057cb6f1672)) (q (w 0x15c4338a5f152e 0x2a1c46d40b39936 0x2d62a2853d0002 0x2b0407b83410dd9) (w 0x2ba072c90311ba 0x19d407280f90166 0x69c272849f016a 0x151429e802b05b6))))) (q (q (q (q (w 0x312057c53f0a82 0x219c1938ca900d2 0x2bc25c8a970dd6 0x4272849f0a8a) (w 0x7440f40af8a7a 0x124438880b38026 0x15f45ec85810a46 0x219c54b8b4b128a)) (q (w 0x127c654894b064e 0xe5205ac00109ca 0xd04062c3730dda 0x57a072c0f7069e) (w 0x5c481802716f6 0x19d4072801b0022 0x240c07240fd81da 0x331c01380e482bf))) (q (q (w 0x2a5c433867502be 0x2bc05a80fd0972 0xac2728681093e 0x434940af8a7a) (w 0x23641a88cd8816b 0x6c0088017003e 0x19c44a640fd81ca 0x19c449041738002)) (q (w 0xac057817301ca 0x64c19486ec815f 0xd4429a8b0b0722 0x3b40d480f911ae) (w 0x1bb20b9ca0f1276 0x66e1cb839106d6 0xd042d286ed1385 0x26540d1c19b0343)))) (q (q (q (w 0x219c33a8979198e 0x24e40b984b9152e 0x127c057895b1276 0xac00084e50d02) (w 0x2be2c285948057 0x2de272849f016d 0x1120d4cc4f03f5 0x133a022c0130032)) (q (w 0x16142cb41b387a2 0x6fe1c38d10837b 0x6ca0e0c47d16e9 0x15c401541c58246) (w 0x79e307859883c3 0x3dc19f834d0189 0x3fc082885e818b 0xac28a8c7e83eb))) (q (q (w 0x7fe013847883f7 0x39210bc0fd11a9 0x7844a58a0d123a 0x22ea0fdc00103f6) (w 0x886483893f018a 0x264a08fc11f0365 0x15f20d9c90701ca 0x7ec29e802b0a16)) (q (w 0xb2400b827a83f7 0xdec56080c50dae 0x2762112c8e5158e 0x2cbc25d42458f76) (w 0x7ec0f08572848f 0xae29e802b0a16 0x30ca0f0ccc50c81 0x32a449f89b3022a)))))))) (q (q (q (q (q (q (q (w 0x56421341fb8002 0x11e02383d5034a 0x56601380e517a5 0x32a20d2c4750da1) (w 0x96600089b302b2 0x2a5c12fcb730971 0x127c654832710ce 0x4540ac800109ca)) (q (w 0x11e44ac425984b2 0x564130c8ff127e 0x3fc0a541598002 0x96428a815884c7) (w 0x2f4c33a815e82b3 0x2cea12cc9b30622 0x3f44b98c9b15d6 0x9640908bd300d2))) (q (q (w 0x1a6272849f0dd6 0x1bfc2c78da91505 0xac034815884b3 0x12a412c4069816a) (w 0x2d625d82e705ca 0x4c00e8019003d 0x96601380de82b3 0x7ec0afc15f18a1)) (q (w 0xea0fdc1fb04b2 0x236c2b1837b037e 0x24f44d981150242 0x465488ff1296) (w 0x9663228cf28077 0x37c497867502f5 0xac03481fb0076 0xac0fd803b02be)))) (q (q (q (w 0x11f4203403b80d2 0x7ee14c899282bf 0x105420985f514c5 0x5740144267811a) (w 0x1444272849f0796 0x1c616880708053 0x261463f81ff1419 0x9ae08a89b30622)) (q (w 0x31fc506834f071d 0x24741ba80a9058a 0x9b613580011296 0x143c541858f1015) (w 0x12ec264802d0d66 0x2a641728c550972 0x195c50680ed04f7 0x3940a58709152e))) (q (q (w 0x326c437886710ca 0x9b44c28311059a 0x1394340849f04d6 0x2474000894b1346) (w 0x9b60ed82e284d7 0xec034802b04d5 0xec07c817884d7 0x65c29980188513)) (q (w 0x96c31a8275017e 0x12340b181650726 0x6fc0d886d708f6 0x22dc2b1837b158e) (w 0x8920b1c8ff11b6 0x59646088e50ac6 0x5746a2869b0fc1 0xf2c22484b51696))))) (q (q (q (q (w 0x13240b18d2f02ca 0x1bdc08a81210cae 0x15c4d9886710ca 0xa2418882cd1936) (w 0x42728681093e 0x3cc07681a70056 0x9ac01d80f901f6 0x219c663817882cb)) (q (w 0x3e43408165152e 0x7fc28641658076 0x24dc06241b18442 0x4840b1821701fa) (w 0x6c418889b3022a 0x407680f902ca 0x3f6135803b0056 0x2a41ba82c50729))) (q (q (w 0xc9c6548b05131e 0x2a5c4598867022a 0x5e462a851d0dca 0xac00084e5093e) (w 0x9ea054c0fd0076 0x21943848a970cae 0xb3464d886f10ce 0x1a0424f80a90622)) (q (w 0xec034802b09ca 0x1b4a034c0fd034e 0xd5c054c55f03c2 0x7fc07b837505b6) (w 0x9840b1c1b3004e 0x40d881710002 0x99405a81de82cb 0xb9425c84bb005a)))) (q (q (q (w 0x46c3848a971532 0x26cc437886710ca 0xc441668c9b00ae 0x127c07e806902ca) (w 0xac00084e50d02 0x69c135803b05b2 0x1a600c80b28077 0x96a004c0190011)) (q (w 0xec49c40b386d6 0x25e205ac03b141e 0x290a07ec03b1ad6 0x26540cd8c190342) (w 0x44ad89b30622 0xec60c41659276 0x66c1c185a482f3 0x9941d681de8363))) (q (q (w 0x2a6417284bb005a 0x21bc4338709152e 0xb3464d80570236 0x5cc0d889950622) (w 0x45412281791486 0x3f405a856f02ca 0x256c01584e5093e 0xec49d89c10002)) (q (w 0xee162836c8057 0x167a05ac391072e 0x2d41a783410dda 0x2ce1b880b2816b) (w 0xac6b78d6d0055 0x59614a81fc81fb 0xebc25d80230805 0x5e61d78d4c82e7)))))) (q (q (q (q (q (w 0x1f744338a9702e5 0x1164141417390da 0x6fe36f89d28367 0x77e07980fb1a3d) (w 0x1d420f0cc1f0055 0x1afc497819b0342 0x6860f0802b0dbe 0x6320f0c76916b5)) (q (w 0x63601580010342 0xeb40bc86ff0365 0x110421341a1875e 0x5e40b983ff0dfe) (w 0x210a0b9c86d0fba 0xb9c221802d0b1e 0x5cc5b981798976 0x1c24178800700ae))) (q (q (w 0x1f842a58547152e 0xfdc433849f0d82 0x1b1417e84c7022a 0x1a0416683110056) (w 0x63464d886f0f56 0x45412f80fd09ca 0xc4434086c505fa 0x219c54b849f059a)) (q (w 0x139464d886f0f56 0x5ce015818d01fa 0x59659881650d99 0xe443c0832b04d9) (w 0x11641ac836306ba 0x233c34f87e102ca 0x351c03284070882 0x12cc37b86f30ece)))) (q (q (q (w 0x434080fb016e 0x1f744448709059a 0x350c08a86d910da 0x219c54b8029079e) (w 0x15c43286571682 0x5cc4d9811b093e 0x1b8417880070622 0x139464d886f0f56)) (q (w 0x12ec0c680fd0056 0x1a046a183cf0342 0x1c24f8057059a 0xac4338a9705e2) (w 0x326c43286571682 0x5cc4d9811b09ca 0xa60c680fd0622 0x1cc0be81810175))) (q (q (w 0x7dc14b8af90a3e 0x1f54408870d1662 0x1bbc34f86c30f02 0x1f843b586ff0dee) (w 0x5e4221802d04ca 0x2dcc25d82e705ca 0xbc400382cd093e 0x1a04014850b152e)) (q (w 0x219c24f80570002 0x21bc3d5871f0e12 0xac37086df0db2 0x326c43286571682) (w 0x26cc08d811509ca 0x63407e831102e6 0x5cc4d9811504be 0xc4464d8867152e))))) (q (q (q (q (w 0x139424f80fd031a 0xa436c8c668053 0x37a015c02912de 0x25bc00089511252) (w 0xae014802b146a 0x128402bc2c10919 0x35e443240738336 0x2a7205bc2cd1936)) (q (w 0x2ee62a851d066e 0x180406288cd08c6 0x355451a86071252 0xac24f8681016e) (w 0xa4272800112a2 0xa662689028003 0xae2f68d090b6d 0x4d409586691051))) (q (q (w 0xecc04a8a9e816f 0x4bc56a40fd8a36 0x149443f41658252 0x124c24c887e82e7) (w 0x127c09e8b4a82f3 0x17bc1f2890c827b 0x17b431e8c9482fb 0x20c03b88288303)) (q (w 0x41c1a182ee831b 0x6ce64785968343 0x7f631581f70b41 0x19410bc0ed02a1) (w 0x25842c28b5f19de 0x25ac4b1849f12da 0x17b434b4221969e 0x7a2110c221044b)))) (q (q (q (w 0x8fc138802b001a 0x14cc00e4245847a 0x17cc34b425f8a4a 0x9965f184b484c3) (w 0x127c5a58a7d0389 0x9ae01284ba838b 0x2ccc5f388911149 0x152c31884c91006)) (q (w 0x37c27a426d87a6 0x453b80011266 0x5ce299817284e3 0x9d62aa855f10fd) (w 0x164a13dc6e31471 0x1b6c51042838d6a 0x275a145ca250513 0x1b6c504428f980e))) (q (q (w 0xeb41324293941a 0x9c63378270852b 0x25d214bc6e913a5 0x258c27180010442) (w 0x2a344b589730c1e 0x25dc00089750cd6 0x455a422184e2 0x148c29880e88533)) (q (w 0x9c414c8220855f 0x1ffc54b87e88443 0x138c24f8b07109e 0x122138c585075a) (w 0x11ac1f94049825e 0x208a097c4150832 0x33f40a58cd10256 0xa6607680f91192))))))) (q (q (q (q (q (q (w 0x17d40f283c10b35 0xad624a887e83cb 0x20a2015c2070055 0x17dc4e642b999fa) (w 0x127c66e42bf8bda 0x12141e7824685a3 0x33ba123c49f075a 0x1abc2c942d78c1e)) (q (w 0x16141d68271027a 0x127c58387ff14aa 0xdd405482da84e3 0xd5c36d8a410153) (w 0x24cc16c80730336 0xdfa170ca39147e 0xbd65608563058a 0x22aa17bc38b0da9))) (q (q (w 0x8e403280890e4e 0xe541ac830303d6 0x14f42a4815d05ee 0x484539807114a6) (w 0xba40e782f511ee 0x1eac38486570fb6 0x14743fd87f10fee 0xd5c19580f918aa)) (q (w 0x290406280f711a6 0x264463882cd0db6 0xb6424f84c505c2 0x28fc51c89331372) (w 0x282a18ac0010442 0x28fc51c83150dd2 0xbd40a143158002 0x31407b835715c6)))) (q (q (q (w 0x2dec17080e709ea 0x13142558a0b0f76 0x23451f893305b2 0x28e418a86e913aa) (w 0xb860008a3f0442 0x30aa17ac55510fd 0x2a40a143158002 0x31407b835715c6)) (q (w 0x2dec07383151776 0x282c4ea808d029e 0x24cc17084e109c6 0xb6400084c50956) (w 0x4d441240a98442 0x8d418642e18256 0x28841d682d6862b 0xb5e2f682bf017a))) (q (q (w 0x81c0158c2f0489 0x189c493402b8bda 0x19ac01542458d0e 0x6a430a81e08057) (w 0x1bda0d4c5410a7e 0x6cc08d8d4b03ba 0x161413882d10c2a 0x1c8c34781c5075a)) (q (w 0x127c28a8b4b0fee 0x147432a82648367 0xcac1d6860f01f2 0x66c4e68a211196) (w 0x7164928a8d00e6 0x78634b8315029d 0xb6a18ac271022a 0x1b6c52989d90a7a))))) (q (q (q (q (w 0x54446080ed0a3a 0x454170808319fa 0xb8654681e113a6 0xfd418a802b0389) (w 0xb6424f84c505c2 0x1a2c11281c485c3 0xb5a0e2c49f05c2 0x232c07c851d0caa)) (q (w 0x289c07b80c50656 0x1a5c510860f0516 0x3da145c49f124a 0x195411b42d7891a) (w 0xeb4112828a85c3 0xa2c15f86968517 0x3b40328b628517 0x127c18ac14b029e))) (q (q (w 0x4541e783ad0633 0xc6e145868b04e2 0x195c29e811519bd 0x3b4415857d0296) (w 0x99467785930a16 0x2afa132c585093e 0x20c412801b018a 0x3e40a88cd11182)) (q (w 0x76c559431d81da 0x294c17481fd0a9a 0x1a74090870915e2 0x23943fd87f10d36) (w 0x2eec62a851d0176 0x31407b88c10656 0x1a2c24f828f13b2 0x9941d982cd0b0a)))) (q (q (q (w 0x274c18e8589169a 0x244411080a9151a 0xc6c5468a911392 0x88400081c50516) (w 0x28820e2c1a70152 0x2882132c4c50056 0x1aa42c6428b8bda 0x234407c833717b6)) (q (w 0x1b7451e818105ae 0x263c497868f059a 0x88416c82651442 0x2b9444283f50152) (w 0x1ba41d685151696 0xb420c0c49f038a 0x6cc1e782710352 0x88410a868b0b0a))) (q (q (w 0x1fdc39187f115e2 0x60428a849f1696 0xa5a0c0c1c5034e 0x80467041a9951a) (w 0x6ce60a82db16d2 0x8063698ce10da9 0x99616282c106e6 0x2a40e281810351)) (q (w 0x6a654689ca8303 0x232405e811517d1 0xa64039869703c2 0x71633589210352) (w 0x60434b85f31809 0x9840d441e18152 0x147458188ec8353 0x3144648bbb01f2)))))) (q (q (q (q (q (w 0x261c5008921143a 0x1a5c0e285f3017a 0x2a411081a903c2 0x1ba450b40bd8302) (w 0x2a433580bd0302 0x4545998b06817b 0xf3c1228315107e 0x17cc5128a1b0eea)) (q (w 0x127c34b8a3b0bda 0x2f40548a8d13ae 0x141c16f88388303 0x3e434782cd0b0a) (w 0x23540b18a250656 0x286c3ba85ed01ee 0x127c3358697018a 0x2a344eb893705b2))) (q (q (w 0x3e41238a3a82c7 0xac512807311aa 0x275c49b82d9098a 0xae0b18a0d151a) (w 0x22b429e81bb096d 0x73c12082c905ee 0x145c07c832b05d2 0x289403285ed01ee)) (q (w 0x28ec24282471536 0xeb40158993059a 0x1c2407c8a8d13ae 0x2cec3fb87db0ff6) (w 0x283449b80c511aa 0x23e2015c49f02c6 0x14f42a286d506f6 0x19ac0158a1a82c7)))) (q (q (q (w 0x88405e81811486 0xf4c69b402b8152 0xa3c4ec40bd87b2 0x2a3434b85ed0366) (w 0x7160fc8d1e8303 0x2bc404c830303fa 0x221c43d87ab00e2 0x3744124099859a)) (q (w 0x2bcc04180770df6 0x7ac0fb81f90472 0x46405e85a283c3 0xc0c3d387a917ce) (w 0x1aec198869b03c2 0xdcc12e82790132 0xecc5ab812106b2 0x147411b88e5072a))) (q (q (w 0xcac5dd826501f2 0x276406280f71182 0x60454782cd051e 0x2d344e9868b0b0a) (w 0x24442f685f3057e 0x2a3434b81a91392 0x13840548221093e 0x26601581a709c6)) (q (w 0xac04c8a8d11c1 0xae26284ab0152 0xb9c6cd802d0975 0x293a016cad3152e) (w 0x198c1744099917e 0x14c443f40a995be 0x11bc43f41818a46 0x2f642be85810a46))))) (q (q (q (q (w 0x23da0d4ca0b13aa 0x24cc05a80e51766 0x12ec56b80a883c3 0x91623e83fe8153) (w 0x15f4651852310fd 0xaa123c9d517b2 0x2d9a0f0c00103c2 0x2752138c1f907b2)) (q (w 0x234a147ca0b17b2 0x3b414bc0f9126a 0x356c16282668533 0x50c089805f1616) (w 0x1eec07381a3185a 0xeb44ea808d16f6 0x2a5c14c84bb074e 0x3940278a4f0ffe))) (q (q (w 0x127c26284ab016a 0x24cc015822105b2 0x450581e10b12 0x328c2ab887e83c3) (w 0x23dc090899084cf 0x78408a80b50362 0x6c600089330056 0x29020f0ca5f121d)) (q (w 0xac07282d784f6 0x6c60d880011266 0x99a123c2471415 0x282c4ea8247051e) (w 0x99e3388a18848f 0xae000802b0362 0x29020d8c9330345 0xb7e29e854f05b6)))) (q (q (q (w 0x235a17bca8d1399 0xec1c8431581f2 0x2bc41db403b883e 0x248c3ca83b50637) (w 0x75c2c2857b05ce 0x2fd218ec30f059a 0x2d14266432183aa 0xedc420821a864f)) (q (w 0x75c479857b045a 0xca618781f3059a 0x2b6a138c12304e1 0x12e2198c1d7075a) (w 0x195c57284cd0c9e 0xce624f87950f3a 0x2d9a1a1cae51675 0x2e0a1a4c1f107a2))) (q (q (w 0x2b94135435388e6 0x8a4116879d0436 0x6241ae832105ce 0x69c01687a30ee6) (w 0xb618e81f3059a 0xac210dc06f0e4d 0x1dec18d426b890e 0x75c2ca88351056)) (q (w 0x1b4a18dc2cd0b0a 0x16941aac3730c7a 0xd3c1a888cb116a 0xda61b987e486c7) (w 0x2a61d681d70151 0x1b521b5cadd10ed 0x2cea1bec6d308ee 0x2b7a1bfc0f915b2))))))))) (q (q (q (q (q (q (q (q (w 0xcc619883818cc6 0x28cc1188769056d 0x75c1d68330856f 0x153c1b280988663) (w 0x1c243918874870b 0x21d21c3c7fb0fee 0x1af43848a550c1a 0x133428588070ffe)) (q (w 0xe2e343849f19d2 0xcac403870905d5 0x75c343838b149e 0xe3619c82e68717) (w 0x1b441ac853d0131 0x1b8c520863b06fa 0x14a429c887f1446 0x75c166837f11a6))) (q (q (w 0x2660008669093e 0x9ea1c2c1210709 0x48404c43938cd2 0x28e413b88f71a4e) (w 0xe4c520837306f6 0x234c1a88b0b0722 0x1a3c166830f06fe 0x19a40008933093e)) (q (w 0x7fc520409983ae 0x255c04c899104f6 0x26633480010056 0x404c867512e9) (w 0x24c446940998cd2 0x290407680f906c6 0xb340908385071a 0x2e340a743638d1e)))) (q (q (q (w 0xe2c3fd81150ef6 0x234c28580f90972 0x2cc13b8d5b0d7a 0xdc24f8391072e) (w 0xaf423c8a4103ae 0x24cc51c86cb1156 0x4541c542778002 0x1694469838301f2)) (q (w 0x11e4520827706a2 0x23dc1b1899105be 0xdc2c48933048e 0xd8e0eb80011416) (w 0x25d41b182990661 0x26450580370cea 0xac4ab849f0b12 0xe1204cc6690002))) (q (q (w 0x2641334299859a 0x2daa04cc6690002 0x21ca198c9570ce2 0x68c07381430ce2) (w 0x28e4198808d0f76 0x2642628393048e 0x275416c8a231266 0x3944ab43318cd2)) (q (w 0x29043388a3916d6 0x19a449980990662 0x28e42e982668663 0x28642e98a3886c7) (w 0x2641b1833086ff 0x1742db43318cd2 0xcc61988ab686c7 0xe2e34083110531))))) (q (q (q (q (w 0x251216ecc0d05b9 0x19c416e438d8822 0xe8604c83310727 0xee645b85df11a1) (w 0x23d42e8867111d9 0x16ec0468ae7016a 0xe2c33889a8877f 0x234573819b077e)) (q (w 0xe2c4bf43bf8b76 0x244405a88e50336 0x26419883a1077e 0x2b9c376823e8337) (w 0xf5633889ac877f 0xd0410183bf011a 0x16ec1d0819b069e 0x28820cdc3310132))) (q (q (w 0x26221d0c94f0bbe 0x2d4477838b0346 0x2640cd89250742 0x1744500419b8662) (w 0x3944d2438b9412 0x23457343d98ce2 0xe4c1ec83db9222 0xcc404c819b0b76)) (q (w 0x25cc2ef893c8337 0x66c134833087b3 0x19d4072897884d3 0x66c134839307b6) (w 0x66e19880990b76 0x2640cd83f507a9 0x80c1df40998662 0x28a42e8873c8337)))) (q (q (q (w 0x2643348a2d0002 0x66e046819a8133 0x1ddc5f38beb076d 0x16143d187a714aa) (w 0x622101c2cd03ae 0x1a2c18782030bf6 0x15140d486d684d3 0x6a609083270a7a)) (q (w 0xac4ab826904cd 0x9dc5054269945a 0x28b401589570dc6 0x369c47b82df1472) (w 0x9de13382691322 0x1b4c193c2a30c81 0x29041ba838f06fa 0x1674134899104ee))) (q (q (w 0x172451c4269956e 0x28e42de826684ef 0x9a6334809904d2 0x42e285bf1b49) (w 0xe4e04c82690663 0xb43ca8a591649 0xc3c166827105ca 0xb6345849f03e6)) (q (w 0x169a1eac1310705 0x198c1678acb017a 0x186c172807117ce 0x201c401851b0a22) (w 0x293c67483390042 0x2a2c1c181151116 0x23dc2a786e31416 0x189c016899107aa)))))) (q (q (q (q (q (w 0x1a2c0d3849f1472 0x28b4015895701f2 0x1e741a18246805b 0xb340d482e511ee) (w 0x1a2c24f81f3061e 0x11e44c8407181f2 0xb4520837300e2 0xcac04c802b12ae)) (q (w 0x24cc2d28a2d069e 0xd2c4ba835111a6 0xefa016c6690726 0x255c376808d02a6) (w 0x16ec4ea893304ee 0x16941a08099005a 0xb633483931266 0x2bfa038c3db11fd))) (q (q (w 0xb204ac187012a 0x28e2016c0990662 0x2f64ab802b0b8e 0x127c2e780a904cd) (w 0x234c05e897501f2 0x9a419583510696 0x19a4516802d0132 0x2f62e580008153)) (q (w 0xb604c802d0152 0x2662d2834f06a9 0x7400980191049 0x4fe09f896e8153) (w 0x54e50b85c51421 0x5f20d4c3110315 0x80c0c4407b80f6 0x2be2e180ae82fb)))) (q (q (q (w 0x98a134c5c30639 0x223c28488490fea 0x4c40a74277932a 0x1dcc3ff828c863b) (w 0x1e745728a68851b 0x27e345809e8663 0xd1412d861f0d79 0xd063bc8a9a8673)) (q (w 0xb8a17ac2f50af9 0x1d456a434383a2 0xd260918348868b 0x2c921c9c5d30755) (w 0xe7c54a43ab8d1e 0x100e345892687ef 0x6221cdc39b1085 0x69c68241898d1a))) (q (q (w 0x107618788f28837 0x28520adc68d02b5 0x129c08c44218b7a 0x7fe17881fe8233) (w 0x7f209ec4e30279 0x178410d41fd8d1a 0x66e2f7819a8437 0x34a212c68b1781)) (q (w 0xc3c2bd40d38022 0x10fe1ce8d4e8873 0xb420aec39d02b9 0x1a1413642d189c2) (w 0xe16347838484db 0x80a14cc6870531 0x3e411b4203861e 0x11062e18718846f))))) (q (q (q (q (w 0xeda18dc5c30635 0x6d405843b783ae 0xc8618783208163 0x100a002c68f0009) (w 0xc3c0c444038b82 0x11161d684c08313 0xeda101c5c30405 0xeb425d43b7861e)) (q (w 0x27642f88a1c888f 0x2bc43bb83b688b3 0xbe4420815a876f 0x118654689c888bf) (w 0x118e3fd8c250fe1 0x104a232c8410b45 0x2c521e3c151078e 0x11a617388750cbe))) (q (q (w 0x1dc45698a551112 0x11de0eb85d50ee6 0x184c049879904dd 0x75c15e861b0666) (w 0x2954448846888f3 0x2b43a4874f15a6 0x343c08a88d308f2 0x1940358151029e)) (q (w 0x26e451684770462 0x1ae0eb85d5057a 0x8426980470df5 0x1be407e878715e6) (w 0x45444587470cae 0xe0c3ca81b508f2 0xd442d282eb11a6 0xd7c1b383910656)))) (q (q (q (w 0x127c0eb806b06b2 0x2a2c4ab89b9145a 0x91c47b854f009e 0x27542848a391482) (w 0x24cc36588ab09c6 0x19a401684e11416 0x99a023c66904ce 0x1e8c56982e703ae)) (q (w 0x2644166836514ce 0x23dc5458957008e 0x138c2708a0b048e 0x2adc3348a41005a) (w 0x13e11382f4808f 0x604035c55f1941 0x282c4ea828f009e 0x138c2708047009f))) (q (q (w 0x1882023c669005a 0x44c6ad8b0b058a 0x54407387bb185a 0x12ac262828f0362) (w 0x2754023808d1416 0x138c27082470b12 0x19a41338669005a 0x125c3c940478cea)) (q (w 0x138401640fd83e6 0x8c20d8c6691416 0x3e445d42478682 0x258a17ac95d051f) (w 0x25e21a0c8c101f2 0x3e44644315862a 0xa5c4ba435f92d6 0x19a40d8804701da))))))) (q (q (q (q (q (q (w 0x2552023c6710cea 0xe320d8c5c50b9a 0x263a14bc4111982 0xb21b3c93f0bbe) (w 0x280a016c04709ca 0x26dc0a9438d9546 0x23242e888d082a7 0x11de2aa8aec88d3)) (q (w 0x273223cc08d13a5 0x332a241c9d30b8a 0xdd41be448b95a6 0x35e31a80d6891f) (w 0xb3e15b82cf05cd 0xb3a24bc4a51565 0x2502167c7090ef6 0x96a254c5230a62))) (q (q (w 0x81c68a44c1853e 0x133e1d2889e898f 0x1366196833315e5 0x25f4252839316b5) (w 0x112c1e24393899a 0x75c0e88004878b 0x274c2ea89ca800b 0xb3400244f796b2)) (q (w 0x299a002c2f1000e 0x12644a044f986b2 0x129e2538a8889fb 0x18a283c12b0731) (w 0x18e1f585b908f6 0x1bea1f5c1231749 0x3be26c80ef01ea 0x169223dcad31a81)))) (q (q (q (w 0x13661ca8397054a 0x75c22086450e99 0x1b8449c450d8b0a 0x19411e42d785ae) (w 0xaa4100450f839e 0x147e08188508a27 0x49618881251935 0x151e0908c111935)) (q (w 0x21943d586571549 0x1526340869510de 0xe26126824f0711 0x35022a5c30f1951) (w 0x20d43bd870918da 0x170c0eb831b015e 0x1432057c1f3059a 0xc6e0f980af0c9a))) (q (q (w 0x2d9c17f866108c9 0x143669a82ea88cb 0x1e022a6c1f30ff1 0x302c3fc455182ae) (w 0xf3c32b8af10996 0x101428787ae8ae3 0x1fe4324864503d6 0x29d4241450f8806)) (q (w 0x24bc36f893a8907 0x3f61b280fc8ae7 0xb433986eb13cd 0x161e01687428af7) (w 0xb433989dd0af6 0x162e33a89648af7 0xd643308c030da9 0x18340eb81250b2a))))) (q (q (q (q (w 0x12a433a86bd12ca 0x2eec4738121122e 0x24542a689e10132 0x175c340802d0ce6) (w 0x13241fd82b68a9b 0x96c3308317023e 0x183430f88770b2a 0x278404c863d0d7a)) (q (w 0x18944b2840303ae 0x1b4c47386751282 0x19f4254853d0aaa 0x260424782db06ea) (w 0x279c36f89ed0a9a 0x1dec52a865715e2 0x1a54437886710ca 0x24544f189471516))) (q (q (w 0x131449586810af6 0x27a44ef89c50bae 0x143a08fc673005a 0x21944368af10fba) (w 0x279c2eb83111936 0xf3c339802d13be 0x19d44b2859d0bf2 0x271408f84c51256)) (q (w 0xade016867313d2 0x19841c981dd0b29 0x14f42a384cd0796 0x49430683590daa) (w 0x12a447386bd0242 0x278404c89171776 0x219452a8657056e 0x19d44b28c9b10ce)))) (q (q (q (w 0x1a0448a89e31336 0x279c36f89ed0bae 0x277c2bd84c51256 0x19cc01689e9138a) (w 0xadc0d18980856f 0xb43398915023e 0xade0768248823f 0x47e3388669023d)) (q (w 0xc6a1fdc5551281 0x15f218dc5d50a96 0xfee2548bd907f6 0x47c18d89e1122e) (w 0x27b434789470af6 0xb44f389e90dbe 0xb44ef858b0ce6 0xfea201c6690ce6))) (q (q (w 0x27a436f89ed091e 0x47c20189810cd2 0x19cc01689e70af6 0x27b403583fa8807) (w 0x279c2bd811f0dbe 0x27a21fdc673005a 0xb408f83fb086a 0x279a201c4030ce6)) (q (w 0x151e4f6850f8dbe 0xb41fd8a8d13d1 0x47e201811f0ce6 0xe761ce839f0991) (w 0xe7e31483d306ed 0xe5c1ca82ab0b49 0x366164808901b2 0xe4a155c10d0a3d)))))) (q (q (q (q (q (w 0x348443143938796 0x4400b81cb039a 0x46c12b43fb8036 0x263c2ee897e84af) (w 0x23042ee88d08807 0x15365c58b068a3f 0x132a23bc55f08ed 0x2bc50e43938726)) (q (w 0x1b4017457b944e 0x7741d880f50122 0x3d609c84fe805f 0x2b7a2c5c55b09ad) (w 0x176c1d689230cca 0x7440b458d83ae 0x148c29880190026 0x16461d682368b1f))) (q (q (w 0x1aea2cbc1ed1aa5 0x3e428e82e5161a 0x176c1414599866e 0x30a2141c3ad1696) (w 0x342c62a4047808e 0x158c364459f81f2 0x7541d78ada8b47 0x12c615284b0875f)) (q (w 0xfc22d3c5230af9 0xd3c35e45bf907a 0x17c62a985a68ba3 0xb6a2c3c58713f5) (w 0x1b7c4ff45fb8aaa 0x17fe2f889f90bf6 0x17c42ff866913f5 0xb448a45ff823e)))) (q (q (q (w 0xeb463146019232 0x19c45b58a388c07 0x311c48c460b92ae 0x27fc36f89f88c2b) (w 0x74089461993f6 0x34740a5882d0c37 0xb430c46218272 0x18642a389e88c33)) (q (w 0x18842a3c1ff0cd2 0x14b42ff8bd90a6a 0x32fc63b46198cea 0xe943398941005a) (w 0x89c21d801d0026 0x17fc2848bd90c32 0xe0c09c856c8c33 0x12740e185a507aa))) (q (q (w 0x17fc2be82270b06 0xe0e365861903fe 0xf5663b802d1281 0x18522ffcc470c01) (w 0x151a1c1c383023e 0x6b22a3c3830a5a 0x1b2c33a85470272 0x14b429a85ff0346)) (q (w 0x5420d1c6190706 0x2cc21c1c113011e 0x6fc4ec454799f2 0x16ac2c041bf89e2) (w 0xe0c00985ab8ab2 0x14c40d68137025a 0x326a1c1c5230a6a 0x30844c841bf837e))))) (q (q (q (q (w 0x1e5c33889de8bff 0xcac4f38c3f0bc2 0x25944c081c300de 0x27144a089471146) (w 0x154c1138a8b0346 0x19c41af46018afa 0x6a407c88b713a2 0xd7e1958351059a)) (q (w 0x1c241af81c30939 0x89c54581bf10de 0x1a5c305435f852e 0x1e5c133460b8b76) (w 0x1bc1958a39057a 0x21fc45589d50386 0x2a2c1af860b12ae 0x154c11385830cd2))) (q (q (w 0x17fc300857d0ab6 0x15f42ad86690346 0x25e46b7897486bf 0xe0c2be855b06be) (w 0x3a424c83838cd2 0x15f42a982270b06 0x2bb436f8bb48c17 0x182c1af81790932)) (q (w 0x15f411385530ab6 0xd7e25586690b06 0x7421d83a509ad 0x124c2bb87150032) (w 0x296a2bbc5230a62 0x6a40f88117065a 0x75c0e88b3105fa 0x2c5c3d5870903aa)))) (q (q (q (w 0x3e41b28c9b10de 0x13c446c85e3059a 0x240ac8bb51802 0x6400e801300d2) (w 0x156c0c0858f0152 0x1c2c08bf10ab2 0x142c54586690346 0x56629185350a62)) (q (w 0xd7c25585770705 0x5642ac82ae8303 0x5661af81810b02 0x12a42ac8d330705) (w 0x25020c0c1590a5a 0x18020e8c4990ce6 0x89c2a981d10ce6 0x5640c085830afa))) (q (q (w 0x6062ac8d3282b3 0x2aa0acc67502b1 0x136452e84990066 0x5441a785a501b2) (w 0xe5c1ca83fb1616 0x2ae06182c90112 0x160c29685230c35 0x2c2c0558675093a)) (q (w 0x22a206cc1590582 0x74645588af0dbe 0x219c0df850f154d 0x347a0dfc1a915a6) (w 0x2b45cd811d0646 0xba436681db0c5a 0x5dc384802f1112 0x1f7c3ec87d70fb6)))))))) (q (q (q (q (q (q (w 0x286434483ad0802 0x275452088d31472 0x6fc4f48a2d11ee 0xc8e23e8359059a) (w 0x19d44ba8c4b02c1 0x1e0408e86f682c3 0xbc17481db015a 0x1f7c3ec81770e12)) (q (w 0x286435083ad0802 0x23dc4ea8a4111a6 0xb340df86070e86 0x7442ff81610646) (w 0xf2433885b30b76 0x39c03284dd197a 0x14f408980dd025a 0x160c2be847d0ce6))) (q (q (w 0x3b406c843d0a62 0x19d433481a3000e 0x12c4143824d0156 0x2c2c12980e5016a) (w 0xab41ac83970656 0x2ae0ac82c1072a 0x1e8c07c8ad30351 0x19cc16682fd104e)) (q (w 0x7c43086890622 0x4b4568885b15aa 0x2ac0a58cd1022a 0x39433a86690346) (w 0xe5c1958b0b04a6 0x564160839506b2 0x2ac0198d168157 0x2ae0ac82c10962)))) (q (q (q (w 0x4400985a50385 0x156c2b98932816b 0x14c40e1857d0b4a 0x1b7c57640d98cd2) (w 0x21fc00c80e51092 0x2d406c843b003a 0x5642f886690156 0x1b7c43f40ab8b56)) (q (w 0x2ac68e85f117b2 0x2f645da8aed0cd2 0x162c0558d1d0be2 0x2f64009843b0d4a) (w 0x2ae0558d1d0be2 0x27a05ac5c714ad 0x127c2718603170e 0x2264045896281b3))) (q (q (w 0x58619a834282b3 0x27aa0dfc4f11965 0x192c4f641c3823e 0x1b6c4f541d18d2e) (w 0x7464f381d10cd2 0x27aa143cc331635 0x2012143c2870cd2 0xc1434b83950466)) (q (w 0x2bf20e8c28703a2 0x279c33489eb182a 0x1ba40e141d183a2 0x8ce24683908387) (w 0x8f44d38083099d 0x111a143c507040e 0x259a156c58d0cc2 0x2ac49b4305823e))))) (q (q (q (q (w 0xc8e37086d9123a 0x4400d8bf310b5 0x113421d432d802e 0x214219ac5810afa) (w 0x5c008801b0b8a 0xd7e370893a8687 0x24da1c1c6eb125d 0x1b9c48e43fb8dce)) (q (w 0x133e371892e8953 0x136649b86e9125d 0x141e1fa85f707b5 0x2038c5cd00e1) (w 0x1c9c43143438686 0x4400d80650112 0x19c1fb450f802e 0x12fc393851900da))) (q (q (w 0xb240768863088e 0x2b94287823902a2 0xeb430188330fba 0x16ec49788230c1e) (w 0x141c41286970cd6 0x24dc49481cd0396 0x5c00d80110cd2 0x2bc307885080cf)) (q (w 0x207c2a5866b1046 0x6c334893700ce 0x209a033c0170022 0x4400d80670cda) (w 0x19cc0bd4067802e 0x5c008801b10a2 0x5c00d8011104e 0x440338ad500db)))) (q (q (q (w 0x1eea0e6c0170036 0x62417e88ff022a 0x2ac375891c8a1f 0xd0c42c853582f6) (w 0x440338ad5039a 0x19e49780170036 0x24742778673104d 0x6c08f88590156)) (q (w 0x1c20e6c0170022 0x73462440718b76 0x135c23583f08ae7 0x163e00b83f50aef) (w 0x34742d5c6410da1 0x16042c789110b67 0x212425482530ab6 0x5c008801b0ae6))) (q (q (w 0x163e0e689370b3a 0x148429584910875 0x2f5a2f1c57d0b02 0x155421d85f18a56) (w 0x24ea21dc5e30abe 0x244421d85e38db2 0x13a42758827123a 0x24dc2c789190686)) (q (w 0x5c008801b039a 0x19a449b44e980ce 0x207c18d892e8b1f 0x5c008801b0a0e) (w 0x15dc2c045ff8d1a 0x2164300c55b0aef 0x209427684e3123a 0x19ac48a88230bfe)))))) (q (q (q (w 0x13a4499821f0cda 0x5c008801b00ce 0x9c10f40678b3a 0x24dc01385e2843f) (w 0x216c6238919023e 0x13a6008801b002e 0x2b522f1c11f1891 0x44274c21f09d2)) (q (w 0x13a22ffc0170036 0x5c008801b00ce 0x12a400b860080cf 0x16ca254c93707ea) (w 0x24441fd891d0ab6 0x24dc36c88490952 0xd0c42c859d04a6 0x19c481867b122a))) (w 0x12a600b801b0022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,15033409657),(2,3456759799952352037430425803351889702669139972),(3,1491011),(4,981897982156128310),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,17114095670),(20,10939727924),(21,74959636293042663672438869),(22,16979255381),(23,126034243265919892595023877),(25,792726454291046533),(26,103366240837765),(27,15099961385),(29,846769649551138973),(34,1135026966690889852),(35,1116962534630023253),(36,1134994527406293116),(37,9298172442926567202940),(38,89467041267289802433413156),(39,9408979024645091754056),(42,122060220211335),(43,851277647694807197),(44,1040457421293019305),(48,131404995559591),(49,8523328098446211088519),(51,89617110515765),(52,981897982156013608),(53,140202833731785),(54,10939736148),(56,734153266762145864),(57,100616656666781),(61,69823878752916079658573959),(63,8560081976655388745861),(64,923348437818286213),(74,3166850113202627106908418604445470220431294481),(76,1148557008704086178),(77,138546586189921),(79,103366958029716727928602697),(80,8301958157414907936913),(83,544759511306613043529272934533),(84,981897982156275784),(85,16980386007),(86,389300641935207681905832873525591345864708),(87,32644797613768524266119209),(88,389300641935232441916208542080267184160785),(89,105015642783906),(90,812122821726039217393512292420),(91,1121496922663714940),(92,99516675252369),(93,309521886043736398337828888605),(94,544992185599828041),(98,140199075266717),(99,1148522921024987298),(100,126456589377704),(101,16711442559),(105,837764648178663557),(107,7674683293264038183052),(108,267426484357436314166170918985),(111,140199880630434),(112,140200350417058),(113,140203169079464),(114,140204712468642),(115,1204360),(116,981897982156111924),(119,262463237855265752723526688774),(120,140199545028765),(122,127008023060663),(123,140200350392482),(126,2576145825246206989394837147738134),(136,990909029500035205),(140,129660504112334830194294803),(143,2072663),(146,299612924825390811113144623135),(151,70126184003803232857030790),(157,118210789040275),(158,31133566511758590756855830),(159,1032496398927426845150341120055),(160,118209782292615),(162,9187518998432269648040),(164,140202632118434),(169,126459139006569),(172,810723254305456144),(173,108202919607636518030991401),(174,262470492369558262365773406226),(175,99139628415845147576139784),(176,93091900048575593386975273),(177,9408974452874199949399),(178,1116980128896811128),(179,999920078253432979),(180,5571511255235857735735),(181,136904298799161),(182,846818997065652296494661386310),(185,9150598491985956544632),(186,160630060596891669320068071977207424327702),(187,3547423),(188,9150598490336890331256),(189,138549404835953),(190,19608222563472465505014597166687494185),(191,1135030259520774240),(192,123709488226449),(193,1148521271220519060),(196,11437445230550093045801),(197,11363464596172743024660),(198,1135000024628928636),(200,139654017433777),(202,2393477854722759352351050097147924),(205,1040442027324833961),(206,136903627563176),(207,8265123243004034752625),(208,815247201072857245),(209,16980385975),(210,140202632405191),(211,67),(212,11363739317949035880468),(213,215420307399721715249061290004),(214,64080447947945132453707920),(216,92367097765991),(217,140203169079465),(222,13134550211474074664996),(223,812125239614630480494455209992),(224,99139628564472732379062342),(225,954825249919787092),(226,17614360195764928077432756408097587204),(227,127008023060627),(228,1441853),(230,139099160649817),(232,136903426236500),(239,2150145887743171664255145149112326),(240,2150175606465360032561456377667590),(242,1062975419631083653),(243,107599010140684363212816420),(244,1026919682631049348),(250,1008892638194090080),(253,9297839136966555172918),(254,108203030288100962167349295),(255,17114833079),(256,140203169136814),(257,93997782959226897801060393),(261,15503646895),(263,8560329690579020873862),(264,1035923583082487942),(265,1035927981531652230),(267,1114133),(269,99136086568917154631327761),(270,130857386434599),(271,16711442486),(272,761165517469425716),(273,139652339048534),(274,16711999657),(275,15101296847),(277,1116992766971650089),(281,104465282908317),(283,2535581006341135292618278774939677),(289,812120101089538250969568321543),(290,99139628415845147576156228),(291,153824911779821020458324547491185597644808),(292,9335079442970970398868),(293,38085074311364760144543774),(296,792726454290939941),(299,14647106643980540108804),(300,13134590748268901998628),(301,102266259734690),(303,1013431426018943123),(304,16711983273),(305,10537320595),(306,1148544360696324258),(307,139104864895076),(308,314467903544966805623409025044),(309,812120101421584147895967621137),(310,314468205850222213968555532350),(311,126941195826498353548787724),(312,255042247670922653255986462727),(314,9408956494009484279928),(315,1144024816807821366),(317,136347965653089),(318,9298226493818341236872),(320,138554371571901),(321,59157542141209536726412096308383391785),(323,8560329682331811217570),(324,126452361044070),(325,1121524411662205030),(326,69122249362666984037601406715074740231),(327,6715317451105015078933),(329,138553498525792),(330,2190757759251544686370865824809033),(331,109962438058089),(332,314463369556634417250026561567),(333,1499295),(339,999899734335545494),(341,117107988676720),(342,6896269355729007897765530208378900),(343,9335065932723052249140),(344,812120101089506725772176728081),(346,74961702832839809687953528),(347,9335079442970970398741),(348,9297920207808101400700),(349,846786653429897554816791928851),(351,1121524411662123080),(359,39553148196668282811462275147609847064809806299142),(360,255046177048825345263880806473),(363,17047683169),(365,17114579127),(366,125355600846953),(367,9150409285268820123679),(368,1393950400484699774318308261039289876105895956),(378,6715425576530815139861),(379,1121522762394681416),(380,11437260579666835849238),(384,93696104703966975753502742),(386,139102583685172),(394,9371756723147742289941),(396,371413447103942879702885646404),(397,415983520680994490875766022185),(398,12282224776),(400,421971238626495623837783361260723659489286),(401,118208439771257),(403,131407076245681),(404,11601985134577760847768486208633999871552331497476),(406,14429741110),(408,11400502216552681644052),(410,1013431976580464803),(412,76472675581357917373481117),(413,12282224788),(416,7379508363184359145493),(417,734153266627797077),(418,9150242665829321703544),(420,1785067471473855432441669295087623),(425,123709823770823),(426,1148544910317944994),(427,1135011022027219100),(431,139648916463713),(433,1044962120431755399),(435,819747499279196214),(436,140199478001826),(437,103064911087296949554421801),(438,105014904504479),(441,140200551743650),(443,108203214782563847118823494),(446,17114456254),(447,1117018059967373385),(448,2109620689267213718252972486721556),(449,10939736161),(450,314463369556634417250026536991),(451,844307751627136604152753627156),(452,1144019320927789214),(453,1026943868463816800),(454,8486529217774857560160),(457,32522225018673593348898117115195992547684008509444),(460,127005875314838),(461,30225949719762040749342724),(462,12618104422856315822147),(463,886400735609443500039659511887),(464,1035920281392980070),(465,70125113953013925757911172),(466,896305396087570564),(469,11437373169657520111635),(471,14623232161494616399212299771600601093),(475,8621046651157975999391358970568708),(476,756690507426242588),(479,1044937379474096264),(482,1026935627428962436),(483,8412710707491904209032),(490,9335034403677772824780),(491,108202698242201285713911815),(492,810740300024455220),(493,127554691555400),(500,13490110599),(501,767558490878600102642631122951),(503,963883583378350214),(504,1035941177416278150),(505,1035945575865442438),(507,32039670540121858879045636),(509,138549404835937),(513,900819989153259574),(520,109959283810345),(525,2656412220204165152772),(526,38387195256937462955900969),(527,96767896182941),(528,107599010140683813456879657),(529,140202833739983),(530,1022569908321500267456127115302),(531,15053020595190753755202),(533,923326993851793540),(535,14295474326),(536,932334193106534532),(538,16711983305),(539,986377388634980484),(540,89767428043307229095829545),(541,1148541614333436067),(543,262474119257666047147497807878),(544,2393596711173106243296563449634854),(546,31133566511758590756855849),(547,102762421305909871135760404),(548,119688268305299409180672066),(556,9372067513853228646472),(559,18278994567678179608431527191204118550),(560,1121519463859748936),(561,6916593860130362618856494126784550),(562,160630559239934251580816217814850313961494),(563,103915996954786),(564,1026906485068472348),(571,1148541615004549232),(572,92917927379016),(573,126034243189358700339208212),(577,126457259958377),(581,1032474637598514405937420509204),(582,103915527094429),(583,17114456247),(587,2150150844642001512495154605703212),(592,100617126428829),(595,103367511432038939214929939),(596,1134996724416045134),(600,1433767),(603,1967626492090101650069814245589012),(608,860289795288826018),(611,70126220897290829648175238),(613,12617996333166656798742),(615,10939785313),(616,140202162643142),(620,16912769121),(627,1228809),(634,139654620749944),(635,125357748199465),(636,93698798068213875686678559),(637,103364965949585),(638,68010121088617062234988628),(639,127008023060630),(640,1144000075648606236),(643,136902687924387),(644,13490380935),(646,13171245515396144726036),(647,51511662004599943979798871312221773874),(649,1148549312055591079),(655,900805695502098460),(666,118208439722097),(675,113945612209534162084208678),(676,2454429081983027260142811110367254),(677,92362802389045),(678,465557787926259858986539477640178370535446),(680,119687567058781688916320283),(693,17114521759),(696,1022593784606455670780904267849),(697,89618721480793),(699,8486515705882772832390),(700,623989790068521251448236376220),(701,5152301560659016346569042962063401),(707,139104865665144),(709,140202833797318),(710,2048766032816022954160487756275732),(711,16711442556),(712,2535581006341135292618279110483997),(715,2150098843603716459575852614696964),(716,309521886043722871594081992733),(719,2535519103596072233007514510573597),(721,1148541610910539933),(722,139100905914530),(723,139103322226907),(725,1148544363716526254),(726,16711999689),(727,12147892357),(728,1035932380182200488),(735,8486502191234996043975),(744,139104060407981),(748,936859236700815493),(753,89618721480791),(756,140200014790813),(760,123709353992393),(765,140202833830071),(767,1335350),(769,107598382910852910686052425),(772,107598235323379625314820132),(776,104465752670353),(782,103366375260305),(785,138554371571884),(791,1148546013588103383),(793,140200350335121),(794,102266460979345),(795,1148541615004549255),(796,1148522920487960724),(799,36573806527533662142373929),(800,131407076245678),(801,139654017433774),(803,2109598406346506581414622848909320),(805,140203370799287),(811,3383639),(812,732891031327367257607480066056),(819,15643388478538002350130),(850,65894390187793823386845316),(860,89071113445521),(886,102266461036706),(888,136897519493157),(890,516157),(891,1787965337157812228),(892,124824616379946375282081811),(893,1823994134176776196),(895,1842008532686258180),(896,13134568226422340083780),(897,1042370297902406326266942881811),(899,3514653),(900,3547445),(901,118210252169382),(904,1013429776953188487),(906,1013429776952729733),(909,136901412159542),(910,3481873),(912,96768701513885),(913,3481957),(915,812122821762932697843544236040),(924,139104864895060),(927,3416349),(928,9297978755151536250903),(929,16979525716),(930,3547421),(934,2190757759251544524219286053765156),(935,3514655),(936,17047715961),(954,9298185943824139460677),(955,3481897),(956,2695465),(957,3547433),(964,123152013983796),(971,2109620680803662948188856632287240),(972,3449141),(975,943342954769967026144683524116),(976,14295302277),(978,3449143),(981,3547447),(982,10067517575),(989,13490266262),(994,257522056942897136030431387656),(1001,1035946125218201747),(1005,3481929),(1006,3514697),(1009,15532708014095745040434),(1011,15938536383717355175986),(1018,1143997327339405366),(1020,13208332683068834390054),(1024,140200014839952),(1028,123156577591336),(1039,756685010740740136),(1041,1026900988382969956),(1042,900800198816596040),(1043,954843394345042004),(1044,1134987379439861884),(1046,1228933),(1047,127005875159175),(1051,1144013269788139572),(1053,3449191),(1054,14899929223),(1060,1143994578694602878),(1064,80273342496880),(1067,309521885785468468857410125844),(1068,963850593599782998),(1069,819735405523927094),(1070,1035908187637710950),(1071,1008886589873487968),(1072,810728206269186100),(1076,8301814042776789221522),(1080,2535551290943898797158613677056029),(1083,107598382910851808959569961),(1087,1117012568181407864),(1088,15906341037),(1089,1134999473597915176),(1095,13490167941),(1098,6004209797271324806532175642304529),(1102,140200014823574),(1107,14295834757),(1136,9298122900031526633561),(1137,1022566885453503851782761398294),(1152,255046175978743031858834210824),(1158,70126110207819738898407560),(1163,140203236532431),(1165,767558491468895913001336774678),(1167,139101979844796),(1169,2109620692288900960889202582781972),(1230,9371972920119111884869),(1232,1026919679208005684),(1236,1026920778719633462),(1238,125357748330601),(1239,108203214796074095909396553),(1240,1135032458745421929),(1256,93091014622876103306788905),(1275,555397317154977942491610418834173057417282),(1301,11363757331797856657444),(1314,21103725755664602793293956060455157782),(1315,126458267099304),(1316,1035927977974374454),(1317,1008923978503233625),(1319,103367511432038939215175702),(1321,292182262422707962826025254932),(1322,3416421),(1324,3383607),(1327,15089819494550180372486),(1328,12617996333166656643094),(1330,93696104730989123407880214),(1331,93694961032856553415680031),(1332,12544200349122673844244),(1333,14899929247),(1334,1026941673467609245),(1335,14429520007),(1337,103366367693365725098336287),(1340,12147720312),(1341,16711122996),(1343,12654862798066708676628),(1344,140201759989950),(1345,15237560108916392214578),(1346,140202833838239),(1347,17114579103),(1349,15100870713),(1350,16711753897),(1355,3416405),(1356,11363739315200122454036),(1360,15101255839),(1363,954868135906754644),(1364,959379434061930644),(1365,2793769),(1366,92367500582952),(1367,1116974629257904180),(1368,81921133150260),(1372,107598235323386772274618404),(1373,109959216431156),(1374,7933005284632488460420),(1376,17114202271),(1377,3088693),(1378,8458230324885248585012813404741700),(1383,1044947826982305928),(1384,1144032512986611838),(1385,3416373),(1386,1116972980930379896),(1389,1785062519713513823478733091405844),(1392,855784546259771542),(1393,954862087519248519),(1394,3514709),(1396,139102986403949),(1398,119860593524848),(1399,1013428126947205270),(1400,3383655),(1401,1819512527466643500),(1402,139651399524424),(1407,3166850113202627131669033295454382120826470417),(1408,36572293687334791498874900),(1411,103366958002694580072947734),(1415,3121509),(1416,13490110609),(1417,9298113886230101631065),(1420,10537205893),(1422,136904701436071),(1423,1906761930002459846718472539512863),(1424,3449175),(1425,1116994974048518160),(1427,11363464596172743024676),(1429,113643491687314119574593577),(1430,2793801),(1432,93696104730989123407880230),(1433,3514711),(1437,102762273731957281459183645),(1438,107598124629397786098835497),(1440,103366625961301253502320695),(1443,17281748995341499459412008397556727816),(1445,102762421323925919114084425),(1447,8412616116498780954676),(1448,8412616117598292582454),(1449,127006345191599),(1450,936841640957542536),(1451,1026930671908069381),(1452,125351372595241),(1456,2924841),(1458,102762273731957281459380292),(1460,17114710199),(1461,1117018059497611305),(1464,1121496371095347241),(1465,1228821),(1468,15827720793143261036564),(1469,13490266260),(1470,124523196739434889154707524),(1471,17046675553),(1472,77078171589914098054824056),(1479,38365811920806453636391324482660539411576364630033),(1480,12282355881),(1482,102763306745121808962527252),(1484,102763306749625409193877524),(1486,1499311),(1487,140202162643145),(1489,77077544288009656045191330),(1491,131404391579792),(1493,123709488226502),(1494,123709756727494),(1495,7221379649562506678158902086107156),(1501,17114603679),(1502,14429888659),(1503,102763306808175503287689289),(1505,9372081014208897974367),(1506,1368199),(1507,136900472963112),(1508,103065279950113134065795094),(1509,31133234447846165530722324),(1510,1144039658067206244),(1511,86869942444062),(1512,128150748948012475185659933),(1513,16912425057),(1517,63140865368410444705342629295335899156),(1518,544759510679549846363074347148),(1519,3449189),(1520,107599010140684363347304516),(1522,139650191564854),(1526,128107534540968),(1528,123709488234655),(1531,14295416979),(1532,123709018448029),(1533,123709958086813),(1534,123709756727453),(1535,8412535051706494820393),(1538,125352849416292),(1543,1135043453593198689),(1546,17114259622),(1547,1035945575865442455),(1550,140202833797270),(1553,963880278937100359),(1558,963870386419851397),(1560,1144050653183541361),(1561,17114259606),(1562,1135043454063018097),(1563,1134986279256465449),(1565,767558489734897463724165423142),(1566,819742001116930071),(1569,103367511432038389325045782),(1572,138549404885113),(1574,12148039800),(1576,138550545686580),(1578,102763306749625409194074141),(1582,139654889152609),(1585,13134568226422474448964),(1588,732891939054749636707565772808),(1589,9408974489713611079710),(1591,117659958976631),(1592,136353804632183),(1593,13245307245356535971896),(1595,981902380337037398),(1597,1144037459044016224),(1598,7708197100478522779962659396091940),(1599,123153691910240),(1600,12581228962302216781874),(1602,123153826127968),(1603,136347831435361),(1604,131407076245695),(1605,140203169398990),(1609,140202431144134),(1611,1076488417469587590),(1612,122608969900183),(1613,13872496536165005320245),(1614,136900472741928),(1615,118209782136967),(1616,123709957988553),(1618,9187491969135709249576),(1620,11274756136),(1621,631425892711165841502454333512),(1622,1148554806929318056),(1623,14429905044),(1624,1035950524204638342),(1626,1035941177416278153),(1627,13490364549),(1628,92367366332456),(1631,14430027959),(1633,1049456924167422089),(1636,10671497351),(1638,136350716928040),(1640,1212551),(1641,1040455223679312073),(1642,2150190453584401461496005454520324),(1644,17114300575),(1645,124825944730198057176080406),(1654,1148539963522293935),(1656,102762421346446116274118676),(1657,13134590746619634556964),(1658,123708548235321),(1660,3088695),(1661,15101288603),(1662,11342684293),(1663,1148548761964372158),(1665,1540145),(1670,16118674511411818177634234159637700628),(1671,1116979029250982008),(1673,140202833797328),(1675,11342610565),(1676,11342626951),(1677,252559716987521837668862312452),(1678,123709488226505),(1679,262463237744553761983627837444),(1681,93090424327065744601137181),(1683,139104060407965),(1684,1212439),(1685,1212425),(1686,99137377913068155010859076),(1688,1008926177124515936),(1690,2924853),(1691,262470492037476332790507159556),(1692,14430101654),(1693,812120101089538254818597478468),(1694,140203236450511),(1696,93091014604860055328464916),(1701,119687567288493311217205314),(1707,262474118076930293647676858374),(1722,89467447095659424043532296),(1726,138553498476640),(1729,139653010104416),(1730,12282331286),(1751,42039289830444384228009018187709849641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3132274c6751205 0x19c48184e90952 0x12a62748c4880cf 0x143a1fdc4e907f5) (w 0x804166868d06b2 0x73464d886f0f56 0xfec18886e7126e 0x24442ce825300e2)) (q (w 0x6c2678849004e 0x13620e6c011002e 0x7360e689330cd2 0x1f5c57889af10a1) (w 0x16142e083ad07fe 0x2454276866b1046 0x5c008801b0cda 0x19c0e683cd08fe))) (q (q (w 0x2b52013c0270d1a 0x4400d80270706 0x7361af8027802e 0x73449986dd0b1d) (w 0x2462013c0271276 0x183c29e855b01b2 0x208c48a892f1916 0x32c424866b0cda)) (q (w 0x167400b80110036 0x19a449b806708b6 0x9c48e86970b76 0x2bc33789028197) (w 0x207c54588230c1e 0x24442838435125e 0x19a449b821f0196 0x247400b80110036)))) (q (q (q (w 0x15cc64d40cb804e 0xf4c191885881b3 0x5c008801b02b6 0x5a417e415b8c62) (w 0x24bc08a8823073e 0x23fc1ed87bb0bea 0x21943d58af102b6 0xb3418880d910de)) (q (w 0x19fc03384a90bfe 0x32c56a80711222 0x1c600b801b0022 0xd0c42c855b0b55) (w 0x1c4424843b122a 0x116c2ce82531222 0x2b54013891d00ce 0x5c00d80110196))) (q (q (w 0x156c649833480e3 0x24641a1806c81b3 0x2b54013891d01b2 0xfc400d80110196) (w 0x19c22d807107ea 0x3122033c59d002e 0x24ec2f188590156 0x24740658ad500ce)) (q (w 0x5c008801b004e 0x163a033c85d004f 0x1b637589330dd2 0x5c008801b00cd) (w 0x1c61888a6480cf 0x32e01385ad1249 0xb343ca83b70f35 0x8c4328840681b3))))) (q (q (q (q (w 0xab4076815100ca 0x1f7441a877b03ae 0x183c43b883315ca 0x247401b83ad0ba6) (w 0x165c026415b80da 0xcbc07d80f3072e 0x2c9c17381610656 0x138c42c832d059a)) (q (w 0x20d43bd870902b6 0x19bc43081d710ee 0xdc3368915075a 0x20942e989291216) (w 0x19a449b860f0196 0x6c411806d123a 0x2492026c0170022 0x23fc01386970bda))) (q (q (w 0x14bc261404d809a 0x136335804c80db 0x15f2065c44d0af9 0x47c0bd415b8a42) (w 0x6c008804d15aa 0xd4c1f74169802e 0x13429a8ad482f7 0x6c008816910b2)) (q (w 0x2ba42c9404d802e 0x5a625f86610a16 0x2b520e6c13315dd 0x1b6c414421f8dbe) (w 0x87e10f82538cd2 0x34c433486e91051 0x10dc21883a50b16 0x87c424804d0856)))) (q (q (q (w 0x21242ad819e8647 0x10dc2158431043e 0x135c1918ad5009a 0x111a0cfc04d074a) (w 0x192c572814316e6 0x85443b85fd1066 0x2eec34b85bb0cd6 0xb8210fc3ad07ea)) (q (w 0x7c195851d01f2 0x87c40f80c501ee 0x1a5c2dd84e3075a 0x21843368827093e) (w 0x19ac411860f0cde 0x1b9443f86e91a62 0x47c41486db1092 0x10ac218819f18ee))) (q (q (w 0x216a00fc04d086e 0x2a2c42e80af01c6 0x2a454685eb103e 0x208c430860f003e) (w 0x34c434b866b0cde 0x1b94374884910fe 0x31dc08f88290db6 0x10dc2158431033e)) (q (w 0x156441e401f809a 0x87e2a9883c833f 0x28e2170c11f147d 0x2cb405a43238bc2) (w 0xcb624f84e3096a 0xa5632e865b0529 0xcbe619805d1829 0xcd6095813510b1)))))) (q (q (q (q (q (w 0xd0e5768013003d 0xd4e24a8711003a 0x15f411385830aaa 0xe0e19b859e86bf) (w 0x2a5c52a86090969 0xf3633689ec876f 0xf4e0f985850e99 0x1232180c1f30601)) (q (w 0xf3c23242c38586 0xdb21edc68f03e6 0x13ec164839504f2 0x107c02b803a86db) (w 0x15e1b1820e8077 0xd8e29b85270025 0x136a1f3c3e71755 0x161449143ef8aa6))) (q (q (w 0x5be282816e87f7 0x1d421ffc03d1a2d 0x75c1fd442b823e 0x1b6084806c87f7) (w 0x79420c849504f9 0x10d450d41e58782 0x10c6639837684fb 0x4a21bc12d09b9)) (q (w 0x3a2009c6a507ba 0x10ee281846d089a 0x3a222dc6db12ed 0x29a232c4990926) (w 0x259a053c42d0a66 0x11942c1446d89ae 0x19b4110896488cb 0x48466d87d688ff)))) (q (q (q (w 0x138c4ae84070d1e 0x2d3c23e864b00de 0x160c4b289630bfa 0x24f4335866d06be) (w 0x119444c85bb08fe 0x11964b389790d2e 0x74c3d4874f0161 0x25b40f983d305f2)) (q (w 0x257c0ba89630bd6 0x1a3c0da85bb12de 0x2e9c36941758242 0xdd40ba895c83a7) (w 0x183c15e81d306b2 0x854335896b12e6 0x10f445c80c3006e 0x1aec195863282eb))) (q (q (w 0xa54572888507a7 0x127c48184e31696 0x16c1f9447f8c1e 0x5642f5841301aa) (w 0x22644b9847f12c6 0x19ac4b585bb02ea 0x8820acc69712ce 0x56449e86970b76)) (q (w 0x114c22b897712ca 0xabc21d852b0a66 0x3a44b384650a16 0x15542ad855f11ba) (w 0x1b6c29e89790ac6 0x15f4074ca7b12e6 0x32242f5849c82b3 0x1a5c36886d508de))))) (q (q (q (q (w 0x25cc2c0844d106e 0x11b20bac15901d2 0x322c368847f0b52 0x16ec4b2866b12d6) (w 0x126c4b184930d2e 0x564285858102ea 0x25e2074c0e912e6 0x25cc4bb80e908b6)) (q (w 0x3a64b4866d0cd2 0x5662ac819f0aed 0x1fa0bac44d0939 0x1ba453d407f8592) (w 0x1b4c193838e833f 0xb4e1698596864f 0x25d21c7ca810b01 0x25d44b9819f01d2))) (q (q (w 0x1284161861c81d3 0x258c2ee8972833f 0x1b8436889788587 0x1196055830488b7) (w 0x11bc232845b12d1 0x1bac4b9443b8876 0x10ec157896908b7 0x11ac26842af98a2)) (q (w 0xabe15780e88877 0x30ca232c0790825 0xea45b2446d8272 0x116e22d80e88753) (w 0xabe2c082af0af9 0x29bc182c30518a1 0x16d223fc07701d2 0xfb426e44a98c86)))) (q (q (q (w 0x16402f830c899f 0x3c08280a689b3 0x183c3808446814f 0x13a652a8a97075a) (w 0x1302282c133029d 0x1f4a192c32504e6 0x103465a44c19986 0xe6a283cd3909ba)) (q (w 0xe6e25d84b90886 0x2142026c04d125d 0x4d44174443803e 0x251c01689488a1f) (w 0x14de24f83828a6b 0x279c51d88d113f2 0x83402f889c8ab3 0x255c19189d4841b))) (q (q (w 0xb44fd4297852e 0x14ac034432393d2 0x187c2e845738a42 0x162e02683728aef) (w 0x5041cc83f109b9 0x1484295887e8283 0x167e33485868b1f 0xcd20d8c1b10741)) (q (w 0x15542d343358272 0x159e2b38a6a8743 0x34a2d3c37115c1 0xc3c05740d3849e) (w 0x129e34784a6815f 0xfaa19cc5390671 0x1a2c1cf43eb8d1e 0x6fe2eb81be873f))))))) (q (q (q (q (q (q (w 0x327a1b6c1cb06d9 0x13b41d445a9826a 0x118e34684628753 0xc6a2d5c30f0f2d) (w 0xc3c2bd431b842a 0xede1d683b68af7 0x5f21fdc5c307f5 0x173c1ed417d8d1a)) (q (w 0x16ce2788dae87b7 0xeba2a6c68d0a99 0x21c0f243af81f6 0x2560da8094810f) (w 0xe4a002c30f0009 0x1a3419441e5873a 0x35415080c08653 0x23420b42a181b6))) (q (q (w 0xa1c18889a88727 0xe9465b83ff1342 0x54c073807b121a 0x16ec026808d16f6) (w 0x131a143c9ad1516 0xc44201820709b2 0x2a2c2dd84830586 0xe761438679050e)) (q (w 0x292412a84910951 0x17c18883bf0726 0x110c062847f178a 0x19e407383a30226) (w 0x2345bd8cf5010e 0x2a2c0268287073a 0x16ec01684ab098a 0x3143a842558002)))) (q (q (q (w 0x13401684ab0226 0xf245e48c54850f 0x26c44d0890d08d2 0x4541438087020a) (w 0x2340a780e702a2 0x127c01684ab0d02 0x21e00085bb09ca 0x125431182811101)) (q (w 0xfc01e84190b36 0x54400085bb005a 0x2f1402f85b6807f 0x53c073803f0886) (w 0x21c0d882dd0b76 0x4ac107403f8002 0x17e00081b10b76 0x83e4ac85df1475))) (q (q (w 0xb343a88c3306cd 0x52c07f83b90706 0x97c1dc4281841e 0x102c16683830b06) (w 0x4ac02f836707be 0x21403c84430502 0x954272849f007e 0x21c10783d90362)) (q (w 0xb7201fc001005a 0x110a02fc0010cf2 0x19e4073815300f6 0x32dc02f808d16f6) (w 0xfe00084ab007e 0x181c302813f1315 0x1ee214853a80bf 0x16602c820d098d))))) (q (q (q (q (w 0x15641c185dd13ad 0x28ea043c4ab0a3e 0x21a09fc9d70bba 0x19e416182cd018a) (w 0x13412a84e5093e 0x120c02c8403005a 0x16ec3488297135a 0x21e000803f098a)) (q (w 0x21e043802d0ea1 0x6c61d28cbf10b5 0x217a106cc3b0451 0x1a52107c12d026e) (w 0x1264054425589e2 0x8c49140a98926 0x2c9c11680d9004a 0x161416681f30872))) (q (q (w 0x32c5f8402383ae 0x5f451042818aba 0xa1e4c78a1712aa 0xb3417e86f505c9) (w 0x14440ae816c8587 0x238453484bb0a16 0x127c2628a3113ae 0x155c0ad415d93d6)) (q (w 0x1a5c2048c9682db 0x1145d6883d0da2 0x15f42c0844d0876 0x11342c042dd8ab6) (w 0x29fc58343678afa 0xf3c18c4393893e 0x275c2dd89fd11c2 0x27ac33585f70eea)))) (q (q (q (w 0xc662f68a250cda 0x17b418c8507029d 0x1bec25187028633 0xe760568af30e96) (w 0xccc3018bdf04dd 0xe7430981db0126 0x1bb41648317115a 0x7e40fb80330566)) (q (w 0x135c29e8a4503d6 0x33f41f880ed11aa 0xd94010815902a2 0x264c1298627059a) (w 0x4dc52188f9031a 0xb74550812d0272 0x29ec49b89bd1462 0x275c2dd866d13d6))) (q (q (w 0x28942c28a3b0bee 0x4543358a1b0bda 0x1f6c69641598632 0xe4c58380ed1006) (w 0x27f447083cf093e 0x289418c811502b2 0x17dc2f689d70eea 0x19b44f5866b0b76)) (q (w 0x135a0acc9590d2e 0x138c22342538b7e 0x19b44f5426f893e 0xcce2ed8c688633) (w 0x192c5ce82111829 0x246c5124393826a 0x23843ca85ad14b2 0x1a3c1668a531a82)))))) (q (q (q (q (q (w 0x235407c83931326 0x8542c1850b0a66 0xb744fe8159006e 0x11429e8a7b022a) (w 0x286c34b855f0aaa 0x22521c9c9eb0cd6 0x30dc45682b10ef2 0x12644eb88e10eea)) (q (w 0x16ec1c9847d0096 0x1554022866b0d2e 0xb740ac80370abe 0x198c56d42b193d6) (w 0x235407c83938b1a 0x2fec4eb88e10eea 0x113464480450bd6 0xdc2c0857d08de))) (q (q (w 0x27f424f84ab14f6 0x564378869705ba 0x1b54368866b1436 0xc6425582b1073b) (w 0xd6404581d28563 0x195c5728a6702ba 0xb9c3ca879d14b2 0x30cc4c9868f059a)) (q (w 0x85446a811301ba 0xb6416e89fd006e 0x20b40a78a7b0cda 0x52c07681590de2) (w 0x2aac199415d8562 0x12644eb8c3704de 0x5742998583081e 0x1942af8555008a)))) (q (q (q (w 0x53c1ce8a1b01da 0xdc33586970296 0xb744fe8a7b02b2 0x57633689eb0562) (w 0x57447c85630739 0x1120aec66d13d6 0x159c1408bf108d6 0xb3456d41cd839a)) (q (w 0x19ac53d86f10eea 0x22543bc87268503 0x1784037866b0eea 0x126451d8c37115a) (w 0x27ac4708159006e 0xac60e689d70cda 0x1f1416ec66b1435 0x89c456850b00de))) (q (q (w 0xac42dd80450926 0x275c336869713d6 0x7344fe81590096 0xcc4172404b88fa) (w 0x25dc19582cd01f2 0x275c24e80b909f6 0x27f40ac8037126e 0x23542168433039a)) (q (w 0x142c0b689eb17f6 0x2e602585570afa 0x286c512841d14f5 0x126c21a85ad186e) (w 0x57452181590172 0x2b8c06780be8173 0xcec18e82a7035e 0x2e44c981310cde))))) (q (q (q (q (w 0x155c5fd8cfb02da 0x2892025c04b0866 0x10d42d68a1b04d2 0x2e60ae8a4302b2) (w 0x238452981150359 0x8544bb80f90172 0x7344fe868702b2 0x142c29e815d1486)) (q (w 0x14cc46a852b13d6 0x16042ab8561008a 0xa6c4c9804b0b06 0xb3a05cc69114f2) (w 0xf4451d86f10502 0x53c04f84c900ca 0x1fec3f881150cae 0x28c407c8a6914a6))) (q (q (w 0x290c3438159006e 0x2354285853d02ba 0x27f44f5849f0a66 0x23844eb86970b76) (w 0x1584022852b039a 0x12c2c185810aae 0x32c41e340bf94f6 0x2fc21a85ad0116)) (q (w 0x16042c180b91992 0x305a025c1cd0096 0x53c1e384d508e6 0x126c04585810b06) (w 0x1d2205cc5ad086a 0x9740568cd508f6 0x2f0c18483590166 0x264c220813903d6)))) (q (q (q (w 0x223c07e897711aa 0x4540768021196e 0x39c0a781511052 0xdc49b89bd1462) (w 0x10d450d804b11f2 0x290c51d86270d0a 0x22b42d68a2502ba 0x2fe0ac80b9186e)) (q (w 0x53c08a80fd03f5 0xdc05f8015001a 0x12c47c815d1486 0x16b451284351436) (w 0x27f205fc1591476 0x3f408a81210982 0x1ec2b640cf944a 0x1ee2c085830a06))) (q (q (w 0x264c05b813b04c6 0x103403c8829019e 0x28ec05f8085081e 0xdc21a85ad1436) (w 0x23e40ae8a4302b2 0x2fe34b866d0096 0x1bc450d87750725 0x27f4470849f0cd6)) (q (w 0x19b44f58159006e 0x2de2067c0bf13ae 0x142c3ce80fd8cc2 0xb342c18d411246) (w 0x264c50d87750932 0x2fb433586f1008a 0x25dc067818107de 0x23c0a580ed0202)))))))) (q (q (q (q (q (q (q (w 0xdc10a800f002a 0x16ec33689eb02b2 0x20a2022c0bf0d2e 0x141c26e83ed105a) (w 0x29ea022c0450d2e 0x4ee47c89930532 0x11453d8b73019d 0x60661b8230808b)) (q (w 0x2dc3bd807d0de2 0x1a1c621813b100e 0xdc4fe8bc311c2 0x12c0ae8a4302b2) (w 0x1a5c2dd866d13d6 0x45403280bf13ae 0x1ddc0c040b7808a 0xd9416682fd0f4e))) (q (q (w 0x20a44c9807d0d12 0x4b409c8a7b0de2 0x11408a8051016e 0x290c0ac803700ca) (w 0x16ec02588f902ba 0x3b40ca40458d2e 0xb340a78151022a 0x2fb44c9868906ca)) (q (w 0xdc10a8a7b0de2 0x23e40ae8a4302b2 0x12e02286970096 0x12c53d8217019d) (w 0x29545d74045808a 0xe0456d404b952e 0x151463586d4816f 0x21c51f40bf8a7a)))) (q (q (q (w 0x2f4c50640cf808a 0x56651f80cf0277 0x57608581011051 0x5620cac12b1865) (w 0x178451d41ad8cd6 0x28ec2ea82dc835f 0x28320e6c95902b2 0x5620fdc0cf0dc6)) (q (w 0x23e210bc9590de2 0xe441ac837b14ce 0x1eac38482e30656 0x85c2a582cd100e) (w 0xcac66c42639486 0x1942d542699486 0x9a407881470566 0x235408a8a43126e))) (q (q (w 0x602140c0ed01f2 0x10543bb80650116 0xe9c3ba879b0bd6 0x16241408adb05ce) (w 0x6b450d4181859a 0x293c1e487410302 0x127c10b82631682 0x25640678a0d09c2)) (q (w 0x152c34782f1039a 0x27420c0c159144a 0x23e4166854b04d2 0x286c0678a0d0a8a) (w 0x85e4ac8181035a 0x7865a581e10559 0xecc37f843f0575 0x127c52f8adb076a))))) (q (q (q (q (w 0x7844fb82cd0d1e 0x2b4c32b8ae5051a 0x75c10b87950f3a 0x150429f81ad1436) (w 0x26f451881fb0302 0x33c50684e1093e 0x152c34781cd12b2 0xca4140418192ee)) (q (w 0x80c17f8a3101f6 0x3620d6c2cd03e6 0x2b6c17381e1876a 0xeac17f8741035a) (w 0x1a3c17881cd0406 0x152c138895903e6 0x33c50684e1059a 0x941cd41ad893e))) (q (q (w 0x1ddc57283ab045a 0x1e543cd879d14b2 0x9c40f98adb05ce 0x106a012c49f059a) (w 0x7ee1168229057a 0x1dc452c8d2905fd 0x3b407d80f303f6 0x1a3c0e681ad004a)) (q (w 0x604138895903e6 0x13844bb82cd0a96 0x9624f80cf141a 0x2a5c21283a91a95) (w 0x6b624f87730ee2 0x8a40fdc2b31581 0x46c3a086f7035a 0x1b8c1ed83af1486)))) (q (q (q (w 0x7344de8a31004a 0x9c44ac81f305e2 0x25dc166854b0302 0x127c0678a0d09c2) (w 0x7ee0fd8a42804b 0x3b446a832b1a19 0xdec0a386b90722 0x19403788ad126e)) (q (w 0x95c0d681fb045e 0xf6c52181150e82 0x7344de8a310dc6 0x152c4ac81f305e2) (w 0x33c50684e1059a 0x75c13e41ad893e 0x7540d689d702b2 0x25dc0c0802512b2))) (q (q (w 0x1b8c52140259476 0x5643488a788303 0x2fc5304025804a 0x1c2432b86f105d2) (w 0x30cc3fd87f1022a 0x67c46a8b3b01f2 0x25dc1c8832b1002 0x138424f89370cde)) (q (w 0x5644ac80cf141a 0x604012899306ea 0x960678a0d1476 0x145c07c8163096d) (w 0x1b8c52180c511aa 0x121449b866b0eea 0x940ac8a8d13ae 0xcb205fc0cf141a)))))) (q (q (q (q (q (w 0x19ac46a87750a2e 0x24dc3718a43018a 0x56454689d7090a 0x58e0678a0d004a) (w 0x28ea0c0c0e70571 0xb2445640bf817e 0x17447c823f0372 0x23444781810092)) (q (w 0xf403f88ac8093 0x12446a81130376 0x17dc5bd87bb01ce 0x121405a4049811a) (w 0x17cc51d8a250eea 0x33c50684e10bda 0x1764eb802502b2 0xb2402e836d0481))) (q (q (w 0x23e445687db0112 0x2cec0db81bb0fee 0x2fc02484e1093e 0x28340ac802505b2) (w 0x1c82024c4ab019e 0x24dc164823f0962 0x24dc01d405d804a 0x22402e407f804a)) (q (w 0x1fc47c81b9115a 0x2fc0678a0d004a 0x2892024c04911aa 0x1242f68a3b02c6) (w 0x562012c02502b2 0x2a62012c02514f6 0x1261888b2701de 0x17603e80751051)))) (q (q (q (w 0x1d609b812d1051 0x28fa03fc2130471 0x4dc1f440b58cde 0x2fc5de8828817f) (w 0x27ac01289fd196e 0x2a040ba40cf8cf6 0x15f468985af0c72 0x24dc09b807502ba)) (q (w 0x27f43a8813b0ab6 0x19ec4f580cf004a 0x27f43a8813b183a 0x2d433d89eb004a) (w 0x33e3308b4a80eb 0x1682074c69101d1 0x130a077c62b03de 0x116c4b4413b8786))) (q (q (w 0x5762ad82ae82b3 0x25d20b1c44b0985 0x25e40ae80e9060a 0x10cc645415982b2) (w 0x25cc36f815882bb 0x832074c0e912ea 0x5660f687ab0ef6 0x19cc1d0806b07a9)) (q (w 0x10a42988caa82eb 0x5d64f783f502ea 0x27c20c0c0f90351 0x19d4074831b0ce2) (w 0x25240d18c6f1306 0x27f436f89ff01ca 0x1bac4f789190dca 0xeb443b419f93f2))))) (q (q (q (q (w 0x19c4074860d13e2 0x148c0d6c6750d7a 0x27cc04c867313b6 0x14c40d641bb9232) (w 0x219c52a81bb07aa 0x31bc4a48a8b04aa 0x19cc4ed89170346 0x39448c89f30132)) (q (w 0x5d44e385dd033e 0x1b7c4f789fd13fe 0x24644fc86eb0dca 0x5d62aa857c81cb) (w 0x326a0cfc46701d1 0xd2c07441ad8a8e 0x7362b48b808377 0x133a09dc52b0275))) (q (q (w 0xb5416941ef826e 0x8360e189e683f7 0x28f210bc6e913f1 0x30cc5bf42298dba) (w 0x32b210bc2170272 0x724011422d86ea 0x74a011c41d0566 0xbfc1ac81151622)) (q (w 0x1a340f98203050e 0x28844c782cd0a96 0x17ac4aa822d01d2 0x19bc4f38a170b76) (w 0x19b43358697151a 0x8c51041c993a6 0x17ac50b89550a96 0x1a5c21a8a8d0b76)))) (q (q (q (w 0x72451e89d3131e 0x4a609484428047 0x3a2120c7a5171d 0x8e01182638cde) (w 0x842134c6dd1411 0xc2c18683710b5a 0x8c4e985090f76 0x16c41ac8b8e84e3)) (q (w 0x75c1758b9d0f32 0x2e44aa85ad1152 0x282442b816b151a 0x279c36e849f0a3a) (w 0x54419b80ed0556 0x153c447808511a2 0x4ac47a89f90886 0x9c408a81310272))) (q (q (w 0x19ac50b8a29034e 0x28f43348a3b0d32 0x8c4e985090392 0x944f5402384c6) (w 0x3284576413193fa 0x15940ae41c988ee 0x35040f083fa84e3 0x5643f341e1859a)) (q (w 0x4844e8824b0d62 0x185c07d82ff01b2 0x2bc0f0820302fa 0x75c0f985850b86) (w 0x36634782cd093e 0x362125c2a50425 0x59c55e40d98a96 0x2f4c51c41678aca))))))) (q (q (q (q (q (q (w 0x1194221427d8046 0x712140c1c707c2 0x1a0c03882ff0522 0x13420e2c2cd0622) (w 0x4e0268aed0026 0x122146c56509b5 0x11e4162870904a2 0x234443781f703f2)) (q (w 0x84c34a81ad050e 0xdbc1bc81530672 0x1341ac858b0ce2 0x1a0c17889b51452) (w 0x19cc4f384ef0622 0xf8c16b828d0026 0x27e44e983e11442 0x8c51c827d023e))) (q (q (w 0x285c0a984308427 0x1b4c31286711442 0x1a0c1e483e10426 0x19cc4f384ef0622) (w 0x9f408f89f905ae 0x13744e980231472 0x84e13e811f13f2 0xcac46887090301)) (q (w 0x1a5435e8d2710de 0x16ec277844d089e 0xef456789e70826 0x4c18886830ce6) (w 0x21408f89f91926 0xf7426a8c8a8027 0x4b4221801307c2 0x27e416b8213026e)))) (q (q (q (w 0x8c51c827d023e 0x9c4576401393a6 0x1d445048d13092a 0x282405583e107ba) (w 0x11dc0ad81c8810b 0xfc4f3842b0be2 0x216504808513f2 0x47c0c0c6d91475)) (q (w 0x28f40ad855313f2 0x1d42109c52102ea 0xfc4fc80ab1926 0x722109c21313ce) (w 0x2ac3a88d13092a 0x214109803f13f2 0x17c40e442519412 0x14b40c041c99412))) (q (q (w 0x1e41554181844e 0x14ac1dd84130986 0x28f40c08aed092a 0x84c12889e70392) (w 0x28e40098a09010a 0x110a009c9d30046 0x21665b8bbd017e 0x27e401f867b13cd)) (q (w 0x274c00980e9010a 0x282201fc0231472 0x27e408f803f17a6 0x26a0c0c0231472) (w 0x274a04dc9f9023e 0x60400980e9010a 0x227403084dc8027 0x4e416b83750da6))))) (q (q (q (q (w 0x28e45e9811f13f2 0x2824009898f0046 0x19045b482d680c3 0xe642d38a091a72) (w 0x282451c809b0272 0x4c4c7802300c2 0x110c0e38a4680c3 0x4e405f87bb105a)) (q (w 0x1424155814a810b 0x229c09584428137 0x27e404389e70136 0x263c0308509010a) (w 0x8c51c89d30026 0x27fc04389ec8027 0x231404388c28137 0x14c02883068303))) (q (q (w 0x14e08f80e480a3 0x283a0e3c11f13dd 0x174c1b541c98dd2 0x252c137860f075a) (w 0x84e4e489ef1402 0x1b52128c0451419 0xf9c004427d8aaa 0x22141e9889a8013)) (q (w 0x1b6c5728489132a 0x183c5a582950c8e 0x1ba40124287875a 0x1f740af4291805a) (w 0x21dc28588330b06 0x25fc5a884e3050e 0x3a40a885ad00ca 0x94307849f0baa)))) (q (q (q (w 0x26143358987005a 0x13433780ed0522 0x57e4c78225127e 0xe1c13785ad12fd) (w 0x2a2c0af866f01d2 0x943078291130a 0x89449f85d5005a 0x57e3358987131e)) (q (w 0xbac33286b70979 0x21dc41a87091a82 0x183c2ea81d7070e 0x264c545893f04c6) (w 0x22143c9870cd2 0x4b40d88bfd014e 0x19bc17a814b19a2 0x134550828701da))) (q (q (w 0x260c0a28b51131e 0x26335822502be 0x261437486691325 0x2638d898f0012) (w 0x15144ca8a8711bd 0xb2a0afc53d0a86 0x6c602684a110d2 0x21a40d880b316a5)) (q (w 0x2dc18a81b1809a 0x1fd40eb84e300fa 0x26744ec81510256 0xcec116814b12b6) (w 0x89454580090cd6 0x2da143c0e9093e 0x26744ec81d709c6 0xa1c076822d12b6)))))) (q (q (q (q (q (w 0x19bc34b80e90b76 0x894545866b0db6 0x2433681d1093e 0x1c8c5e842878b5a) (w 0x27fa148c1d710ee 0x1a5c3258bed0db6 0xa1e1128009050e 0x19ac143822d1799)) (q (w 0x112143c2250012 0x6c2143c2870cd2 0x544095844300fa 0x3b419d814b19a2) (w 0x138c43880b711a2 0xeb40ce89f9093e 0x75c54589d309ee 0x19a40228a1701d2))) (q (q (w 0x19b44f385ad12aa 0x89433582870cde 0x8b4114419d8012 0x674504811f1476) (w 0x2ae20d8c2250012 0x1c8c28a84ed019e 0x33e3ce8ae50f36 0x6c433482171475)) (q (w 0x6c6004819d1412 0x241868b1d09b9 0x2da10bc0090272 0x4c205bc58d0cc2) (w 0x19a409842878cda 0xa9437481b0854b 0x52a10bc2170cda 0x231c09c85a903ea)))) (q (q (q (w 0x109c2408d3a854b 0x12d45df8a5f0a32 0x84c24f84e30486 0x1f7457282a513de) (w 0xeb414881e71066 0x175450289a307ea 0x28044a5860f03ae 0x84c2d689c88427)) (q (w 0x2832109c66f01d2 0x134a109c2130cd2 0x19b44ee424387f2 0x240d882130523) (w 0x85c0ce866b044a 0x5be0b7818e8013 0x1c8c3ce80fd1679 0xcdc07c8bd105d6))) (q (q (w 0x2da07ec51d03ae 0x2de1d685db03ae 0x28f20c7c66b1439 0xeb43cd872303ce) (w 0x79c5b08658833b 0x165c0a88a3d00ca 0x28ac07680f301f6 0x75c0ce8d4102c2)) (q (w 0xbc400385db075a 0xc3c16689d9146a 0x290a0c7c18f0012 0x256a0c7c18f0cd2) (w 0x16b4131818f044a 0x34d40f3418f879a 0x31f20cec1d71a82 0x52a0d8c60f066e))))) (q (q (q (q (w 0xf4426541298252 0xa5405d41238246 0x2ee2e9860f0a3a 0x28ac03285970cb1) (w 0x1dec384815102c2 0x20d407680f301f6 0x75c109c877033a 0x19bc07482cd0a96)) (q (w 0x272450483ad0c1e 0x1c5008a051296 0x19ac00482f1028a 0xcac6818332842f) (w 0x1c240a889d100ca 0x67441a80ed0ef6 0x165a0f3c1d703ce 0x584515811701f6))) (q (q (w 0x1c2459882fd1a82 0xb3417880070f56 0x4dc221411783ae 0xf2421b84dd052b) (w 0x1bc08b87df0802 0x63c454868906ca 0x160c2ad847d0932 0x2bb429980a70afa)) (q (w 0x28a446888f517fa 0x2a841d680fd03ce 0x2433780e9059a 0x1b6c01f40a787ce) (w 0x243358c05014e 0x2a2c317818f155a 0x89434b85bb042e 0x1c3078212807f)))) (q (q (q (w 0x75c1d682cd05e2 0x3a44e4854b0bb6 0x282434b866f0bd6 0x28144a5866b1402) (w 0x79a053c2250012 0x28ac0ef40fd875a 0x1c240ac83eb02c2 0x21dc0ce88350f56)) (q (w 0xb3430782f1000e 0x160a08bc68f03ae 0x50c047825f01a2 0x168c48b80f1185a) (w 0x33440a886db031e 0x3b41a080d18296 0xb3407e804d05e2 0x1a5c2dd866f01d2))) (q (q (w 0x5662d680091516 0x239436d8bbb031d 0x15f429e8a4f0242 0x2434784b90a16) (w 0x13e4472419d893e 0x63c19585a30722 0x67425786db0d76 0x165432d85991182)) (q (w 0x1e6c3d187ff0e46 0xe1c6a0879f0916 0x271c4e7811702b2 0x183c54581d701fa) (w 0x1a5c2dd85ad009a 0x2433780e9059a 0x194393889681fb 0xcac0a788db09f6))))))))) (q (q (q (q (q (q (q (q (w 0xb0c17281150242 0x1fec3d187d90e12 0xb34026826f09d2 0x45e271868f075a) (w 0x3420acc6db031d 0xe0c45b811701da 0x25144a4849f09c6 0x13454582f101fa)) (q (w 0xb3434b85bb0b5a 0xfc004866f01d2 0xeda068c225014e 0x1dcc19581970a16) (w 0x23c19985ab0062 0xfd420f86b90566 0x19405b80ed03ae 0x245c5fd8aec8063))) (q (q (w 0xa64050818f08ee 0x50c47a808f01d6 0x33440a88031185a 0x2dc2ac80ed0296) (w 0x27e44aa8b5909c6 0x2417882cd009a 0x89454584ab0d4e 0x98c01183f50b12)) (q (w 0xc6053803f01a2 0xd34246835502b1 0xb341c188c9009a 0x28624f84e30012) (w 0x15f42c085330939 0x23b458f853d01a3 0x63c2d189170c66 0x2841c883590db6)))) (q (q (q (w 0x3a416683831192 0x17ac4e5866f09c6 0x19ac4f88697093e 0x2a2c01f8009009a) (w 0xfe0188225014e 0xfc050c66b142d 0x19b44f340318062 0x18cc36780d0807f)) (q (w 0x29e026848d0722 0x9f40e984fd0b05 0xbf40d883590a16 0x1c2452c8723110e) (w 0x4844e887950f36 0x2eec46188e7066e 0x63c48b863d014e 0x75c1668a8b0db6))) (q (q (w 0x19b44a3866f01d2 0x90a053c0090d1e 0x2ccc2ca81e50cc2 0x299c3d187a914aa) (w 0x239c1ac853d0242 0x278c5dd86d30da2 0x564004868f0762 0x79c0eb860f014e)) (q (w 0x3a41668a8b128e 0x19b44e280090cde 0x276c3178158814f 0x16ec33689df014e) (w 0xa4411285eb0bca 0xc60188697007e 0xc6018866904a1 0x1c17e81fb05f1))))) (q (q (q (q (w 0x18ec67f403f85e2 0x18ec23585b8814f 0x3f614a84da81a3 0x3f607e812d09b5) (w 0x22a208bc6dd0061 0xcac3ec826b0c66 0xeb406782e3076e 0x279c0eb851509da)) (q (w 0x1340118955142e 0x16ec166854b0dd2 0x19b4337869701d2 0x240188117031e) (w 0x30da067c66b044a 0x4b4123815100ba 0x1dd4076814b1a56 0x19b458989eb016e))) (q (q (w 0x75c51d89d7035e 0x2d4074866b1436 0x3a42a586910cd2 0x5140678959016a) (w 0x2417886910cd2 0xa1a004c031044a 0x1842004c0090cd2 0x22018c633018e)) (q (w 0x16bc0944009819e 0x641a1405d9992 0x14cc12f85250033 0x6600e8018816b) (w 0x762c987230ccd 0x31e29485390031 0x2d2067c4570509 0x94a035c35f00d6)))) (q (q (q (w 0x156c08bc4d7034a 0x10a423785788253 0x5160ae8c8b0da2 0x1cfc1cf81fd15fd) (w 0x2b45c787491076 0x2d520acc1210b0a 0x56445080890152 0xd641b9825d04fe)) (q (w 0x14f42aa80f7072a 0x239409489c7028a 0xd044bf83b316ae 0x8dc19b82651776) (w 0x19bc0d98abb0a3a 0x243488669008a 0x274c4e789970b76 0x31446082bf0b0a))) (q (q (w 0x272c33689c5009a 0x2bd434b85f70be6 0x2a63348045151a 0x2434b866b0bf9) (w 0xb45ca802482b3 0x6761fa8158831f 0x6760ce8ca51289 0x696004855502b9)) (q (w 0xcdc07c83590355 0x2e445b81d3035f 0x236c654894900d6 0x3a43368947033a) (w 0x322a0cec1590cde 0x7965cf81b18ab6 0x7940ce822d127d 0x6765e381590012)))))) (q (q (q (q (q (w 0x19b44ac80ab0a69 0x25540ce895b0db6 0x79e2de8be0833b 0x7761da81dd1245) (w 0x6760ce8c9d1295 0x344c4a541fb999a 0x15ca109c95b03f6 0x251c2c085830abe)) (q (w 0x255c1098949010e 0x256c0fd894b033a 0xc601880e88427 0x148c10bc6e512b1) (w 0x84c226843b00d2 0x7ec4a580871292 0x15f44ad819d12ae 0x255c04389490ab6))) (q (q (w 0x256c0fd894b033a 0x251c339821680d3 0x25540ce895700d2 0x7ee08a84fe80d3) (w 0x220a109c19d12ad 0x6744ab80690156 0x32e44ac811f1292 0x84c404819d12ae)) (q (w 0x41e08380e880d3 0x344a09dc10d0275 0x78c074419d8876 0x84e19e80e883c7) (w 0x3a210bc34701d1 0xbbc074410f821e 0x44e16c8112844b 0x3a2080c10101d1)))) (q (q (q (w 0x19d4074410b8216 0x91e33d80e88487 0x3a212fc67901d1 0xb640f4426b85da) (w 0x9be53c80e883d3 0x3a213fc2d917fd 0x18440744035806a 0xa4616c8356850f)) (q (w 0x3a214acac501d1 0x2ef407442998c72 0xa9e16c8ae2854b 0x3a20c1c18301d1) (w 0x37c07442ab94da 0x6860d080e881bf 0x3a202fc2d900bd 0x174074407580ea))) (q (q (w 0x27a400489e080bb 0xab60448b5481d3 0x27ec023c0471481 0xac61668d22855f) (w 0x2bca153c2a719a1 0x1cdc093835b06c2 0x2002005c00b0df6 0x1012093c375050e)) (q (w 0xc8210ec22f043a 0xdd41c742b986ba 0x8d410842bb8abe 0x8460a7830d178a) (w 0x68c4fe81b30445 0x8b411141b38012 0x27f407289fb0366 0xd4a0d1c9ef0346))))) (q (q (q (q (w 0xcdc0d541b38922 0x334c0ae422381f2 0x5762ad85810366 0x5cc5fe82b50b05) (w 0x176414041739a3a 0x113c35e423587c2 0x26435e4281889a 0x135a15ac933147e)) (q (w 0x2c3c5ed42bf87c2 0x14c07442c398c6 0x159436842c98156 0xb3418882fe859f) (w 0x96016802485a7 0x920c0c18111a5 0x17740438a090dce 0x321c01242d58002))) (q (q (w 0x942f484f485b3 0x29841c142dd9266 0x1646c28a8b022a 0x192c1ca839104e6) (w 0x27c511804706ea 0x1fc432b84c507ea 0x282c24f84e318aa 0x9416e88d305b2)) (q (w 0x234a02cc25f05be 0xaae285851d0556 0xac36d81271481 0x138c0128a390ba6) (w 0xae50c8933145a 0x17a446980bb1471 0x286401584f51266 0x138c012849f00b2)))) (q (q (q (w 0x35a015c2d51322 0x21fc04784990146 0x53c69c80c10282 0x93c126893307de) (w 0x51a02cc1391b0a 0xb5c50540a39a1e 0xfd40cc805901af 0xb5a02cc1391866)) (q (w 0x162093ca0b0d7e 0x5bc0cb40598b52 0x20b20a0c24f069a 0x26444fd80590272) (w 0x47417f402b8056 0x14ec113405983e2 0x344a08ec4290866 0x30ca065c55b0196))) (q (q (w 0x8dc4fc416f866a 0x171c2c28590832f 0x1b6c2cf89fc8333 0x65c46241f193f2) (w 0x246405480c5075a 0x16ec00489f30b0a 0x65e33489fd0d2e 0x185c1ad836103bd)) (q (w 0x80c0be805903c2 0x65c4a48a8b015e 0xb344ed8bbb11d2 0x19a4131866d13fa) (w 0x16ec34681f113fe 0x27c40d186971306 0x244f9899f13ea 0x27ec33589fb0ade))))))) (q (q (q (q (q (q (w 0x68e39181bc832f 0x20b20dec6e913f9 0x2a5c67841df985a 0x27bc2cf81bc83e3) (w 0x3940cbc9f9032e 0x22ec19b8992837b 0x8de6438a0a844f 0x93e62e8c7b1419)) (q (w 0x160216ac6e905c1 0x179c02b42d984ea 0x2eb410f83f080af 0x6fa10fc0090866) (w 0x2a620dfc40708ba 0x14a16ecc9b1586 0x2ac2cf42df8156 0xd6c53342e185be))) (q (q (w 0x17040d187f685c7 0x12720d1ccf1075a 0x12fa175c433085a 0x34da176c8d101f2) (w 0x1b6450542ef83f2 0x42c0a842f584c6 0xbd41b48a0e860b 0x6ec10b819f00ea)) (q (w 0xd60088305006a 0x1b5217acc7f1415 0x13d214cc55b0532 0xa6412182630ea2) (w 0x1b644f440118022 0x90c00880748533 0x460de810b006a 0x1d201ac2a50885)))) (q (q (q (w 0x4401a42a598fe 0x113c2094011837a 0x175c3c4403588aa 0xc1e3728074860b) (w 0x282c1c881bb0549 0x1b7c50742a584c6 0x5c07b8d828613 0x2802185c2631416)) (q (w 0x90c12f80750506 0x219c52a8a9709e2 0xbec331866504aa 0x7cc12a886f0f56) (w 0x272418580690626 0x282c3418359017e 0xacc390428384c6 0x51c0e780650462))) (q (q (w 0x4dc00b81070342 0x51c0328d748343 0x1dec0e7826b026e 0x2fc4e4825510de) (w 0x6fa0a3c2631416 0x146c17d83f70432 0x12c14a866503b2 0x97c50083ad088e)) (q (w 0x231c0a3822501da 0x1dec54b87dd0342 0x21bc433886d0f56 0x2814020831304aa) (w 0xc14341835909e2 0x98c50580bf1392 0x642025c9dd054a 0x8e42dc806301ee))))) (q (q (q (q (w 0xc22031c209002e 0x282403181e306e6 0xfb4025806900ee 0x4dc00b82831406) (w 0x2fc4e48305054a 0x12e4ee82631416 0xa94025829f072d 0x5bc121824e8097)) (q (w 0x282c006804b130a 0x6f4123801104c6 0x1d41b98c7a8097 0xa9402581bb042e) (w 0x4400b82631416 0x156c13184f4802f 0x1d409b814f00aa 0x1542ad87510156))) (q (q (w 0x4dc00b80ab029e 0x1b9c008c1bd0022 0x12e1218074802f 0x1b9c03a4017802e) (w 0x20b403b844280ab 0x4b409b8ad480c7 0x28e4374826e81ef 0x4400b8263028f)) (q (w 0x8940e581828023 0x5be16a8a0a802f 0x28f2001c00300e9 0x1b6c0e4418384d2) (w 0x12e02580170306 0x26e26286d90135 0x131404d82af13d1 0x98c04dc2470022)))) (q (q (q (w 0x12c1218075002e 0x12e08f8074802f 0x2a9a08fc37903a5 0x1d410b8299048e) (w 0x21c15741918376 0xc414382470322 0x4426281430036 0x52c6688263002e)) (q (w 0x1b944f3401b80ba 0x6ec03a89e900bb 0x67a0a1c263002e 0x21c49982af023e) (w 0x131413180170286 0x6e00d82470022 0x98c0dd809b00e9 0x13406f409b802e))) (q (q (w 0x24ca00dc01b0136 0x1d406f891d0dce 0x26e00d80170376 0xdcc1ca863503a5) (w 0x5c10982171266 0xa5c000411f8136 0x98c008809b023e 0x5bc0a980008137)) (q (w 0x85c008825f0336 0xfd400982630426 0x442ef816e823f 0x54e000816e8287) (w 0x4c08f80690286 0x26c008826307ea 0x245204dc01b002e 0x1ba44f3411f848e)))))) (q (q (q (q (q (w 0x50e0dd807513ba 0xe00b81bb0005 0x50c33682370036 0x26c00d81bb00ea) (w 0x1ba403a409b802e 0xa4c50741438376 0x26c0dd81430323 0x1d20a1c0170036)) (q (w 0x6c00b81bb0306 0xe3200dc1430136 0x282a04dc00104be 0x67c105809b04c6) (w 0x5c008891d13ba 0x2cc064409b8036 0x6c0cf820b042e 0x67c5c88029002e))) (q (q (w 0xa600d80170052 0xa400b81bb00a9 0x28e202ac66d0136 0x1540a3409b85aa) (w 0xc02a8a0b0006 0x15606f80e28007 0x1d42059c6db00e9 0x47c0cf820b00aa)) (q (w 0xc00d8011010e 0xe00b81bb0052 0x21c170805d00e9 0x5e0088003021e) (w 0xbe200dc263155d 0x7cc21e81210482 0x14f413a88f706b2 0x60451688ab0556)))) (q (q (q (w 0x322c5dd81d31322 0x69c08e826304be 0x43c08380ed098a 0xb401280170b3a) (w 0x40400f832f0022 0x1a401880030216 0x9e01380df1516 0x6c01382631481)) (q (w 0x28e200dc003002e 0x5c00d802784c6 0x9e00b80268037 0x4426283230165) (w 0x9c00d8017021e 0x1b6c02240178006 0x6c01380170cd2 0x5c0a98010802f))) (q (q (w 0x2aba00dc2630b92 0xc131801b0dca 0x6e03480110096 0x6c013c3f50025) (w 0xa62e280008037 0x2862016c2210021 0xa401685bd151a 0x9c00d825f0022)) (q (w 0xa60e189dc8037 0xc08780270036 0x277200dc0170022 0xc0878011041a) (w 0x120c0004027802e 0x6c2ce801113aa 0x321a00dc263004e 0x9400d82630b96))))) (q (q (q (q (w 0x321a016c011004e 0x9c012802d0002 0x282a016c2630022 0x98c00d802d017a) (w 0x5e0088017004e 0x6e1fa825f1359 0x18400886e50049 0x6e00d8011010e)) (q (w 0x2432013c07700d1 0x43c03c83e504be 0x4040858ad50b76 0x5c00d8a230006) (w 0x275412f837e805b 0x11a00dc01b005a 0xb6008801b0002 0x86c1d6825f1431))) (q (q (w 0xb40188a391156 0x138c0c787f70fb6 0x88403480ed13aa 0xc08388d31266) (w 0xb6008801b0002 0x12f2022c3c70b05 0x1eac54b803f076a 0x194c12e8855109a)) (q (w 0x1b54312835906e6 0x11f424a86370da2 0x286415e860f008a 0xc408a80571156) (w 0x127c0768a8b029e 0x28b4499822100d2 0x9408388d30a3a 0x13142878c711322)))) (q (q (q (w 0x2b5401683e500f2 0x288c00181010216 0x5c008801b0002 0x4400d800102de) (w 0x11c01683f50026 0x6008801b0002 0x43c07482c9060d 0xa200bc0170006)) (q (w 0xc08780110002 0x45588001002e 0x1a2000c2630006 0x284443880bb0516) (w 0x2400086970cd6 0x562001c4e3093e 0xc46583f5018a 0x232a001c00900ce))) (q (q (w 0x1ac0e988ef035e 0x1ba450180b91776 0xbdc11689890a96 0x40018023139a) (w 0x25445d40038012 0x226c46f828f044e 0x2e45dd806b0a16 0x262c1cf80ef06be)) (q (w 0x2bc3a28af1130a 0x108430788351056 0x1a9c00081a70b0a 0x2322008c0030d16) (w 0x1ac0e988ed035e 0x280413f80b91776 0x5641168011130e 0x16ec335800100d2)))))))) (q (q (q (q (q (w 0x2a423040118d2e 0x1ba40118011002f 0xdec47a40118046 0x14f436a401b8dd2) (w 0x2e643f88657013e 0x138c001849f01f2 0x282014c0010022 0x6c36a853d05a2)) (q (w 0x1ba428a80110006 0x1a42a583da8037 0x314464402d859a 0x3e401680318cd6) (w 0x151409082d11796 0x400480670036 0x145400884e30006 0x2403380308037))) (q (q (w 0x31416d88ba8063 0x111416880690a7a 0x19ac0048067142e 0x14f416d815e807f) (w 0x2e643f88657013e 0x1ba400d803f01f2 0xc24f80010a2a 0x91200dc01109c6)) (q (w 0x19ac2c085bb16a2 0xfe1fa89850d2e 0xdec33587f911d9 0x484158802905e6) (w 0x27c29e82db007e 0x1c2432b8af10fb6 0x2f2c3fd87f10fee 0xcdc07c851d1732)))) (q (q (q (w 0xc1e7849f0002 0xa600d801109c6 0x23b4062844500d1 0xc4016403f9162) (w 0x401f8121027a 0xfe271800900ce 0x231c09080c50059 0xfa025c00111d6)) (q (w 0x12c335857d0a16 0x2403386d506f6 0x79c468403f89c6 0x1a40628031075a) (w 0x19c00083590312 0x295440387ab0012 0xfc29e809f0ffe 0x127c001801b0052))) (q (q (w 0x562001c01109c6 0x6e004806704ca 0x441fa8003072a 0xe541ba88ba8007) (w 0xa4001801b01e2 0x24033801107ea 0xeb42b88b7c8007 0x19ac23e854f1192)) (q (w 0x138c14d807b1162 0x230445d88d7079e 0x131425580091196 0x2f92008c6970b76) (w 0x1cc0ac40298006 0x2403380110052 0x9da008c0030d4e 0xfd401185010db6))))) (q (q (q (q (w 0x1a9c0c880030022 0xc5bf40118006 0x1432008c0110053 0x5ac034842103ae) (w 0x28740cc89d90152 0x1b6c5078a270cd6 0x3e419b80030012 0x53a018c0010022)) (q (w 0x1a5c2c085bb0382 0x27c08a853d0526 0x138c24f83cf1796 0x195c3ed8a3d1442) (w 0x8c0c787f10fee 0xc35380090062 0x4428e800101f2 0x4400182288023))) (q (q (w 0x2872008c0110dd2 0x27641308a3d0176 0x127c1c1816b0a96 0x283c0008011059a) (w 0x1a2018c0030052 0x289c054845901b2 0x2d1a01fca350012 0x152c244806f03e6)) (q (w 0x28f415988af00d2 0x12e20f86b90076 0x28f450e860f0c05 0xb43ff826114aa) (w 0x12c47d812114e6 0x138c1e7803111ae 0x289c34b85bb007e 0x240338001141e)))) (q (q (q (w 0xe01480110006 0x1ad400e40318db6 0x30f42c2813d075a 0xbc424f8031142e) (w 0x443478001059a 0x1a5c2dd80030d32 0x63c2c28c80803b 0x127c4688a1701f2)) (q (w 0x19c00e803b0db6 0x1a3c00082cd0012 0x17cc00880030d32 0xc00482890d2e) (w 0x62200bc029002e 0x17c52c82e70572 0x8bc3b9877115a6 0x52c0a780ed00ca))) (q (q (w 0x7cc01681150236 0x16ec34782f1034e 0x152c24f83490d2e 0x760348001059a) (w 0x19c20f82b30512 0x5c00880030012 0x118c2248a688053 0xe54076835904da)) (q (w 0x45412b82b30296 0x7cc01683cf003a 0x69c46588cd003b 0x16ec1c180030012) (w 0xb3403483af0d2e 0x127c00880170a96 0x2d8002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(1,1121465584837124181),(2,421967749017621098016838501415330152333316),(3,1491011),(4,2040039),(5,17614015394803177156301048845757890564),(8,1121465032531157046),(9,917576),(11,1121489224337121365),(12,14631420108),(13,140204444287153),(14,839197457584772844514199724249080261211360970731385263285207602372612),(15,80273342496881),(17,16711024712),(18,8322211925),(19,9195020328),(20,616542200158289695892029743177),(21,9150125539249365631007),(22,75261388218160001277665353),(23,126034243265919892595023877),(25,792726454291046533),(26,1067465825119158408),(27,15099961385),(34,8412728721890413691016),(35,1144050652847726677),(36,51177732271744540592822693277680771078),(38,163),(39,9408979024645091754056),(40,104465886683271),(41,16980295801),(44,767558489734897463723628421127),(46,116556622143572),(49,92918800072841),(51,1884323),(52,1376296),(54,123709353918621),(56,93696215663658443332821014),(63,569507430690105025281710424198),(64,923348437818286213),(66,14430052535),(67,123703179010133),(74,386578382959305066761281567924922548912145),(76,1148557008704086178),(77,136347495702615),(80,16711024740),(81,9150292208173934755960),(83,1148544913673674942),(84,136904298537032),(85,16980386007),(86,389300641935207681905832873525591345864708),(87,3984960646211910934569),(88,389300641935232441916208542080267184160785),(90,123709890871453),(91,250090487439953623464771133460),(95,14430052487),(98,140199075266717),(99,139103053660317),(101,140202833797325),(103,71334777741484990446018724),(104,1148544912599933094),(105,95117487751301),(107,139654621560952),(112,140200350417058),(114,14362288214),(115,1204360),(116,116556286443604),(120,140199545028765),(122,127008023060663),(123,1117010915222388856),(126,14899929220),(136,990909029500035205),(137,7822122130718134927413),(139,1148544363716600008),(140,129660504112334830194294803),(142,1135030815384264860),(145,103366625961301252696891399),(146,299612924825390811113144623135),(147,136354475270264),(148,1148544363917926600),(151,70126184003803232857030790),(152,138552828133500),(157,123709353992325),(159,1135017065582633065),(160,6383285104566225485964),(162,77078319195397383754776732),(164,140202632118434),(172,16711745704),(173,123709958086869),(174,140202833797321),(176,93091900048575593386975273),(177,990909030037299348),(178,1116980128896811128),(179,5172559208745083154613084496306308),(180,484618587817152357510885721671666388992020),(182,123709756711071),(185,9150598488687086116984),(186,140202833838299),(187,3547423),(188,9150598490336890331256),(189,8302025742748487311494),(190,2109625644956379683443027552411689),(191,1135030259520774240),(197,11363464596172743024660),(198,1135000024628928636),(202,17114259603),(203,14362280022),(204,309519165776233371479642120221),(206,140202833797327),(209,255046177048816334215395442708),(210,140204444491995),(211,67),(212,11363739317949035880468),(213,215420307399721715249061290004),(214,2454463747326441687233791936340006),(216,1148544363917926606),(217,123709689569481),(226,3456780220052196516919280683034774613589639172),(227,139103255052384),(230,9408956492909435781240),(232,136903426236500),(238,2109620692289528150187708707405829),(239,117659959279749),(240,255046176605932330365764313108),(242,1148544363917926601),(244,1026915284114505781),(247,15503908999),(248,126034243374027727887212564),(250,1008892638194090080),(253,127008023060503),(254,108203030288100962167349295),(255,17114833079),(256,140203169136814),(257,93997782959226897801060393),(262,116554742816852),(263,1008924524165496928),(264,1049465169296867478),(270,3657725146430674955090416678204186735665291272),(271,1121520016971981000),(273,2535516627715255774469068064808989),(277,1116992766971650089),(278,140204444147880),(281,104465282908317),(282,1040449725382860996),(289,2072628),(292,9335079442970970398868),(293,1035932929870848134),(296,138555176222816),(297,1035949974515990728),(300,13134590748268901998628),(301,102266259734690),(306,1148544360696324258),(307,139104864895076),(312,140203169374423),(314,9408956494009484279928),(317,136347965653089),(318,140202833830078),(320,139102248345788),(326,140202431144086),(328,1135011021691519029),(336,62871743390167550533894278),(339,116558702633013),(342,114360551874700),(344,93090424327065744735379485),(346,77078171648469690242531448),(347,9335079442970970398741),(349,140202833731767),(351,127008492937417),(353,20771378191899166632398626289141383188),(359,140203706245335),(361,93696215663654594907783190),(363,17047683169),(364,9408956494008477646968),(365,17114579127),(366,36573843362456871457030164),(367,16980385913),(368,2072801),(369,93694961019345754533568543),(373,120410550632592),(374,841846378953508609530092093493),(375,17614360255192095367082411884791611396),(378,136354475253856),(384,767558491468895913001538101270),(396,138555176222804),(397,35667481106718509660282921),(401,1139547059529613432),(402,105016045478050),(403,1148544362642653372),(418,9150242665829321703544),(433,995412629462950021),(435,15101313229),(443,108203214782563847118823494),(446,17114456254),(447,1117018059967373385),(450,314463369556634417250026536991),(452,1144019320927789214),(453,1026943868463816800),(463,108203030288100962368938063),(471,1785062519713698290919470186962949),(482,1026935627428962436),(491,108202698242201285713911815),(493,2089306092919866334079714331009046),(505,1035945575865442438),(520,109959283810345),(529,140202833739983),(535,14295474326),(545,9798992004),(547,102762421305909871135760404),(556,9372067513853228646472),(559,18278994567678179608431527191204118550),(566,17114521783),(571,1148541615004549232),(577,126457259958377),(582,103915527094429),(583,17114456247),(587,2150150844642001512495154605703212),(595,12617996333166656675859),(613,12617996333166656798742),(627,1228809),(642,14429708424),(643,1049465171444154505),(649,1148549312055591079),(667,309511609399492896150295822365),(676,2454429081983027260142811110367254),(677,92362802389045),(678,56830784621824533255351299632825557014),(680,119687567058781688916320283),(693,17114521759),(699,139102986543277),(701,628943061603883831368224251945),(707,139104865665144),(709,17114325164),(711,9150598491986426708088),(715,2150098843603716459575852614696964),(721,1148541610910539933),(722,139100905914530),(723,100617059377302),(724,14429905031),(725,257522055762161382530610438152),(729,5131749246880417983070683349295145),(756,140200014790813),(760,123709353992393),(765,140202833830071),(772,107598235323379625314820132),(793,140200350335121),(795,1148541615004549255),(799,36573806527533662142373929),(811,3383639),(891,1787965337157812228),(892,124824616379946375282081811),(893,1823994134176776196),(899,3514653),(900,3547445),(901,118210252169382),(906,1013429776952729733),(910,3481873),(912,96768701513885),(913,3481957),(924,139104864895060),(927,3416349),(928,9297978755151536250903),(929,16979525716),(936,17047715961),(955,3481897),(957,3547433),(976,14295302277),(978,3449143),(981,3547447),(982,10067517575),(1001,1035946125218201747),(1005,3481929),(1006,3514697),(1009,15532708014095745040434),(1020,13208332683068834390054),(1046,1228933),(1053,3449191),(1087,1117012568181407864),(1095,13490167941),(1102,140200014823574),(1137,1022566885453503851782761398294),(1152,255046175978743031858834210824),(1167,139101979844796),(1169,2109620692288900960889202582781972),(1238,125357748330601),(1317,1008923978503233625),(1321,292182262422707962826025254932),(1322,3416421),(1324,3383607),(1331,93694961032856553415680031),(1344,140201759989950),(1345,15237560108916392214578),(1346,140202833838239),(1350,16711753897),(1355,3416405),(1356,11363739315200122454036),(1363,954868135906754644),(1364,959379434061930644),(1376,17114202271),(1383,1044947826982305928),(1384,1144032512986611838),(1385,3416373),(1386,1116972980930379896),(1400,3383655),(1401,1819512527466643500),(1408,36572293687334791498874900),(1420,10537205893),(1423,1906761930002459846718472539512863),(1424,3449175),(1425,1116994974048518160),(1429,113643491687314119574593577),(1460,17114710199),(1461,1117018059497611305),(1464,1121496371095347241),(1479,38365811920806453636391324482660539411576364630033),(1487,140202162643145),(1489,77077544288009656045191330),(1501,17114603679),(1506,1368199),(1511,86869942444062),(1513,16912425057),(1518,544759510679549846363074347148),(1531,14295416979),(1532,123709018448029),(1543,1135043453593198689),(1546,17114259622),(1553,963880278937100359),(1560,1144050653183541361),(1562,1135043454063018097),(1563,1134986279256465449),(1566,819742001116930071),(1569,103367511432038389325045782),(1592,136353804632183),(1599,123153691910240),(1602,123153826127968),(1605,140203169398990),(1609,140202431144134),(1612,122608969900183),(1613,13872496536165005320245),(1616,123709957988553),(1623,14429905044),(1654,1148539963522293935),(1656,102762421346446116274118676),(1657,13134590746619634556964),(1660,3088695),(1662,11342684293),(1671,1116979029250982008),(1673,140202833797328),(1675,11342610565),(1676,11342626951),(1677,252559716987521837668862312452),(1679,262463237744553761983627837444),(1688,1008926177124515936),(1694,140203236450511),(1696,93091014604860055328464916),(1707,262474118076930293647676858374),(1726,138553498476640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa447788f10039 0x240d383af005a 0x152c1c28069093e 0xc00082cd002e) (w 0x4634b85bb0022 0x4400bc6db0045 0x138c00b40118006 0x2722001c0030022)) (q (w 0x4654680230dd2 0x2804501860f015d 0x24000866b0dd2 0x4600880690046) (w 0x5e096850701cd 0x1b6c22c860f0af5 0x19ac0ac815d00d2 0x2400886970152))) (q (q (w 0x1a4400181970002 0x2144ca40118046 0x1ba44c2401d93b2 0x20b409c897f03ca) (w 0x12ac00082a7003e 0x1a5c00b80110046 0x243488003032e 0x2fc447801e8053)) (q (w 0x5c01480c502b2 0x65c00480670d2e 0xa601186910006 0x4401486db0039) (w 0x1a4400181970046 0x1f4c416801e8023 0x7600481390b52 0x234440d80f903e1)))) (q (q (q (w 0x285c0dc80c50aea 0x15ac29e88f502b2 0x121c51e866b022e 0x65c00480670002) (w 0x13b41fa86910006 0x22a437485150022 0x314468401f8dd2 0xfd4004806702b2)) (q (w 0x110a011ca3d0022 0x243e9882d0f5a 0x8e37480228053 0x564148826500fd) (w 0xf43748a3d0c66 0x4b4221807d02a2 0x2403380290272 0xa9c00883f50d4e))) (q (q (w 0x7c255802302e2 0x43488003032e 0x36c23880c0803f 0x1f412682c701a6) (w 0x110c5688d188047 0x66400b88d719fa 0x45138a3d143a 0x56433586970012)) (q (w 0xfd43488003032e 0x66450440298022 0x31450188c71402 0x40ac80290252) (w 0x441fa800900ce 0xc0cb801f0cd6 0x8540ac401f8d22 0x7a014c01107ea))))) (q (q (q (q (w 0x1f4c031402d8dba 0xc600481330a0a 0xee004812d0fa5 0xab201fc1371a31) (w 0x15440c2404b8e2a 0x1cfc0fb81f90dee 0x1f8c3a483030946 0x2e3c0da80ad0f4a)) (q (w 0x10f430b804b1152 0x94c00c82c30a7a 0x3b401c83370a3a 0x345c08a88d1023a) (w 0x110c010882d19fa 0x87c2c285c1007e 0x69c5048a211452 0x1a6435384ab0012))) (q (q (w 0x416683ad0076 0xb45e783650d12 0xfd401480690062 0x1a4400181970022) (w 0x1b6c00f4011803e 0x7c36d8010805b 0x169c10886968023 0x44016898f0272)) (q (w 0x65c004802900d2 0x1b6c05086910006 0x1b8c1284003803e 0x782008c0030cd2) (w 0x1a4116899316e2 0x286c0048a250002 0x7e00186690cd6 0xe540a8824b0065)))) (q (q (q (w 0xfc132818d0886 0x5c033801d02b2 0x19a40088a430d2e 0x1a440018025032e) (w 0x3e446a401d8012 0x2a34221801f111e 0x1a5c00b801d017e 0x2400080111486)) (q (w 0xc01281970cd2 0xc3348a3b0d22 0xc33483188007 0x5e00189e68023) (w 0x1fe41cf84a505dd 0xbc590883b09a6 0x228c05887490e96 0x10f406e80e70112))) (q (q (w 0x14f4090844304ba 0x77c1ac8aa70032 0xa9c08e814511ce 0x69456083951186) (w 0x1b6c4f6801b018a 0x2403381a713ba 0x16f434689e30d4e 0x2a344e283cf098a)) (q (w 0x5c30780af00d2 0x40e889810022 0x1a44074866b13be 0x6e001820d0006) (w 0x7600886e9002d 0x277436d812913d9 0x2a3400d8197003a 0x183c05780690012)))))) (q (q (q (q (q (w 0x7444c08011002e 0x3a433589df0002 0xe33686910006 0x34c2008c23d00d1) (w 0x5b41c44017959e 0x1c200dc52102ea 0x15a415f401d8d06 0xa634182d2803f)) (q (w 0x782016c68d0635 0x340114031861e 0x8e187817c801b 0x772019c6830359) (w 0x88c012403981f6 0x160ea80048077 0x1a2005c1a70015 0xb04034403f858a))) (q (q (w 0x1562fa80688097 0x1a202bc5ef00d1 0x234034405f8112 0x18e041806880c3) (w 0x1a2032c20700d1 0x8ec0344067840a 0x1c611c806880d7 0xb2a034c23f00d1)) (q (w 0x8540474073842a 0x2e021800a80eb 0x1e82021c0651829 0x4d4221406580c6) (w 0x2fda03bc0e7029e 0x14422140798256 0x9c221405180ee 0x3fc221407780ee)))) (q (q (q (w 0x4e4657882d0b52 0x1fe1b1811080f7 0x1fc649852702cd 0x2e7c698407f973e) (w 0x35f203fc91d00fe 0x2aa403f8083838e 0x19c4124407f8212 0x2261a8837d018e)) (q (w 0x2242c580a50281 0x4b410786e5141a 0x4cc03f8a4b1412 0x23603f8a4b0296) (w 0x7d200bcc93002d 0x1fc525808d017e 0x18941ac845e80ff 0xc4c0f982cf0daa))) (q (q (w 0x4e450189850b9a 0x15941e483e1022a 0x35f2046cc93051a 0x13c44ee808f8ce6) (w 0x282a03fc07f1392 0x1fe03f809f8006 0x282a050c67302fd 0x282a052c003011e)) (q (w 0xbd2041c0030106 0xa0411a40a98012 0x2a45068099123e 0x2724046801f1a62) (w 0x245058a4b09e2 0x2605289dd123a 0xc450086711af9 0x236501800101f2))))) (q (q (q (q (w 0x292c046846d1309 0x2944ee807f118e 0x2272004c09f0012 0x2772033c13500ce) (w 0x1844e484f10142 0x28240018a0b0012 0x15c1f08016811b 0x23c4ee84f11392)) (q (w 0xc50580091a7a 0x282a00bc08d0106 0x712047c00302fe 0x1be45418b01063e) (w 0x33cc25681150c26 0x29643918923029a 0x1e6c2c28021007a 0x6a450081e90f2a))) (q (q (w 0x73c02a8311059a 0x1c2c0388069130a 0xc9c02582a90656 0x268c2c582010da6) (w 0x19fc28288eb140a 0x446380f90b8a 0x277427889c9173e 0x5c50180031416)) (q (w 0x240418a09011a 0x9641bb403d80fe 0x1e543cd8af10e46 0x73c4c283c91532) (w 0x280414283750826 0x8042298457089a 0x15dc1a786710c3e 0x34c401e824d007e)))) (q (q (q (w 0x27245cf808f04e2 0x231c4ee80f909e2 0x20c000800900fe 0x280c2e2867f011a) (w 0xc5058a09002e 0xc5058a090142 0x5e030814e8013 0x283c0018c851415)) (q (w 0x3b401840098012 0x3604e800c807b 0x31fc50686710715 0x7467c8c9a80d3) (w 0x137c1ac8985022a 0x71c00486d505b6 0x3b404488c680ff 0x1640eb8d410092))) (q (q (w 0xd840f585b700ae 0x268c17e802906b2 0x28042b588eb140a 0x1a0c0e383e10ce2) (w 0x1c240fd82cd0622 0x2464d886f0f56 0x2612014c1c70486 0x71c034802901ea)) (q (w 0x1b9450686df141e 0x31c12440299412 0x12607680f9118e 0xeb40248169088d) (w 0x277202cca010012 0x34f402c80838ce6 0x2954338891d0132 0x2464d8867152e))))))) (q (q (q (q (q (q (w 0x40ff8985038e 0x283c03480291392 0x28243728a0d0dbe 0x1b4423a807e8053) (w 0x283c0e380010ad2 0x28243728a0d0dbe 0xfc067405980d2 0xc9c2c585770c3e)) (q (w 0x12401682dd039e 0x19cc33889dd1402 0x1a450180010012 0xa413880591a62) (w 0x283c3728a0d038e 0x20a024ca090dbe 0xd4417288c701f2 0x21bc38480490656))) (q (q (w 0x2418882cd1936 0x28243728a0d0002 0x144c385400980d2 0x244c2837516d2) (w 0x283c3728a0d038e 0x260148a090dbe 0x1c2014c1eb0065 0x18242d94033839e)) (q (w 0xfc1cb404983ae 0x219c52a804900b3 0x5244c786831936 0x9c42b2809905b6) (w 0xfd44d68a170002 0x1c8428582ec80d3 0x41268577007e 0x1fc2c5839080ff)))) (q (q (q (w 0x219c54b8a550092 0x427986831936 0x11b44c74049875a 0x73c03540498092) (w 0x3e415482a30346 0x2344369863f0a2e 0xd441bc8a210bf2 0x6402485a50132)) (q (w 0x285c4d683ad00d2 0x427983f50d22 0x14c009804d0ce2 0x1bac3708a3d17a6) (w 0xd3c02c40498012 0x285c4c7802300b3 0x288424183590b16 0x34f41be8671091e))) (q (q (w 0x4c1fa80010092 0x1b8451e8bd300a6 0x279a024c0090dd6 0x1bac5e980490ce6) (w 0x12616f80098012 0x12400986e513ad 0x4c4043805c80a7 0x176024800901ca)) (q (w 0x9f40a4837b0019 0x32c07e8019093a 0x156c026819d1a26 0x1d44004805d001b) (w 0x6740d840698092 0x4541ac854c80d7 0x101400c84e71502 0x15f41b3847d0a42))))) (q (q (q (q (w 0x132a03fc3cf0b02 0x1fc29e85630e82 0x21b43d586570fba 0xc4464d886f10ca) (w 0x13ac5128993079e 0x1243a8806b01ca 0x30f426540838012 0x1f7403f853d0ac6)) (q (w 0x219443687ab0cae 0x308c1888c9b10de 0x20c3728a21131e 0x2403580e509d6) (w 0x1a402980490ea2 0x6203fc0010906 0x65415d80510276 0x1fc028c5fb06ea))) (q (q (w 0x1a402487510012 0x124006875080ff 0x3b40b140838012 0xcac29582e50b06) (w 0x29c13e83910032 0xdec3a0801c810f 0x236024899306b2 0x21bc3d58709010e)) (q (w 0x264c64d8311059a 0x1243a88009027e 0x394275807f00d2 0x332047c0530106) (w 0x346c6ab83fd012e 0x48c2658695036a 0xb8c1b088d1094e 0x195c38e8867003a)))) (q (q (q (w 0x22a403688e314b2 0x2b4c61e88f50566 0x112c29e87950f36 0x2a141ca847d0932) (w 0x16742c1857d010e 0xc4451484eb000e 0x64295898f059a 0x1243a880a704fa)) (q (w 0x31c403f80690012 0x14c04180e50d22 0x26b200ec08f0dca 0xdec47a81250cee) (w 0x1b944c7801d06b2 0x1a40248751011e 0x14c04180e509d6 0x14118401d8002))) (q (q (w 0x22b4171836100de 0x23e42a484a7186e 0x2a1429e84990e82 0xdc3a8857d0b06) (w 0x1244c98a3109d6 0x9f400c80090a56 0x1243a8808d014e 0x21bc3bd87ab0012)) (q (w 0x31c459588650cae 0x21e07284eb0d22 0xb8c1b083cb092d 0x23d42a484cb099a) (w 0x15f4542853d187a 0x13ac00380490ea2 0x14ac21e898f1452 0xd6401440078012)))))) (q (q (q (q (q (w 0x148400c80a701a2 0x1c23b857d0b02 0x1b944c782cd02c2 0x1eac3848657010e) (w 0x13ac595886f10ca 0x1a4404180e518e2 0x1d4403f806900a6 0x104400480370092)) (q (w 0x9f400c4007803a 0x1c000401d814e 0x1243a8806900a2 0xcdc15840078012) (w 0x1e403280768053 0x24028805c80a7 0x1c0ae805c80d3 0x14840d9405d8012))) (q (q (w 0x18dc03bc5810afa 0x18403280e70886 0x17400380090be2 0x264c372801280cb) (w 0x57403483f50092 0x6203cc0070012 0x162c00d81b30846 0x286c0168a25003a)) (q (w 0x2400986770dca 0x1e400383f50092 0x1a4032805d0be2 0x1e003800902ba) (w 0x1dc2af85550031 0x1c3a840098be2 0x110a003c0010092 0x4ba009c02700c6)))) (q (q (q (w 0x19c04284430782 0x6e02a8061032a 0x761ca804b0465 0x19c022811d07e5) (w 0x1342f4806100d6 0x62013c5fb0366 0x184649801f159e 0x44a016c3e100ae)) (q (w 0x116073815103be 0x110a006c15d0019 0x126400c4049821a 0x1f6c10e40198926) (w 0x19c451f40558eee 0x3c401f80e080af 0xd4413d805d9482 0x28fc3a1851711a6))) (q (q (w 0x172031c04d1416 0x1760268a3f06a2 0x2402032c743147d 0x3cc25986130016) (w 0x80c34680390602 0xb340188023015e 0x161403d89910456 0x145c4698a2d098a)) (q (w 0xadc05b400b83ae 0x7bc68782488073 0x2dac0058a2300cf 0x234c1a880571432) (w 0x28e403180650a2e 0x1ba451f8a0b0a16 0x2862005ca391416 0x4a461840578cee))))) (q (q (q (q (w 0x18e51c80ab147e 0x28e4006c00d1861 0x2c032c0ab147e 0x13412d400b8006) (w 0x1ae026848c80d3 0x18ca03bc04d0b49 0x1345d14079809a 0x20e026809880ff)) (q (w 0x3c2042c04d0b45 0x1341924087809a 0x76026801c811b 0x162a026c04d0465) (w 0x15d429e86d500b2 0x29042b588f7036e 0x33c454b881b04f6 0x3e427686711432))) (q (q (w 0x1214469800b0e86 0x1665058a3913aa 0xac18780b704cd 0x19cc4f480f909da) (w 0x49c520856b11ee 0x282c4ea88d300b2 0x1665058a39181e 0xca047cb9f1915)) (q (w 0x1b4c174804b0552 0x1af42c5832b00ee 0xd4209844d0aee 0x18407b84d5077a) (w 0xf5c68f4033839a 0x2540aa81570126 0x7f41958185030e 0x113457887070d7a)))) (q (q (q (w 0x104c3ca879d1156 0x8404083bd006a 0x5c07b84d50066 0x7342368991059a) (w 0x28642de8585011e 0x29040168a230ce2 0x6dc3a180f90dc6 0x2c030850511ee)) (q (w 0x28e446989b9145a 0x99a005c0591416 0x290423689910062 0x3e451c8a230dc6) (w 0x234c505800b0e72 0x113c22682b48017 0x324c43f891f046a 0x49c520801f0106))) (q (q (w 0x164353800b07c2 0x2e5058a39181e 0x28fa00bc05313d1 0x2a006c0ab001a) (w 0x2442cb400b80ca 0x1ba402e40218126 0x52c07f8012805b 0x4c58c4031829e)) (q (w 0xc6018812d01ee 0x22450c83590045 0x2c5118a3f0ce2 0xc6018800a8047) (w 0x27a450c803d0045 0x172451f86730ce2 0x26443748a391446 0xc451c800b00f6)))))))) (q (q (q (q (q (q (w 0x18c011ca0b01ae 0x8e005802302e6 0x2c06b86bf0059 0xe2016ca391416) (w 0x19c469e8a19018e 0x27a400580230106 0x19cc6074031981e 0xd65058a390067)) (q (w 0x28e4505803105ad 0x1ec11589d5006a 0x27a2016c02d0016 0x275401684ed0066) (w 0x28e40068a391416 0x19c40638066801b 0x8c1a880d7003e 0x28e4607800b001a))) (q (q (w 0x5cc005401f9416 0x2e001800d003e 0x36005809b13f5 0x8c411781ed0009) (w 0x162f0806f057a 0xd1200fc1030091 0x2f14038402380fa 0xb6081801f0026)) (q (w 0xe5c01682790b15 0xfc2c5402d872a 0x2c200ec087003a 0x1bec0ed8af306c2) (w 0x1c24017811905d2 0x2154426885302ee 0x17e42dc86250ca6 0x1a464c8011062e)))) (q (q (q (w 0x12c01f814f03d2 0x4c0208bc50566 0x3b4081801f005a 0x9d445584c3087a) (w 0x11f40bc83c50a7a 0x26e42c181750afa 0x23dc09082cd145a 0xcdc00589fb1776)) (q (w 0x286430789d506fe 0x3450582e1147e 0x11bc36840119472 0x163c295855f05b2) (w 0x77c4c886770022 0x1b6c5208bbb0016 0x282c1708a39147e 0x12742c04011801a))) (q (q (w 0x39c29e805f06ce 0x14742718ad514a6 0x27a4153811d01f2 0x31c44ea81df0022) (w 0x29045dd88f70242 0xb8451c8a3f0db6 0x27ec4c8800d1416 0x112008c8d30016)) (q (w 0x2c00880610012 0x28fc36d8a411776 0x3450582e11472 0x28e436d8a41003a) (w 0x3450582e1147e 0x160c22582748023 0x5c00840138afa 0x23dc5dd8c30802f))))) (q (q (q (q (w 0xbc40068a0b0056 0x944ea8a390022 0x5e00589fb002e 0x27a200ec0530021) (w 0x2c4fd801d008e 0x10c00d8026803f 0x440068a0b003e 0x2c00e8323002e)) (q (w 0x282c1708c348023 0x290451c8017801a 0x14ac24c85828037 0x14bc009806c803b) (w 0x464002401391a6 0x1e744558a590eee 0x8c1ad87950f36 0x40c19b81ab0316))) (q (q (w 0x28fc47b88d301da 0x2eec217814f0296 0x2c4fd8a2d05c2 0x28e41668011006e) (w 0x264400d800d1416 0x1e9c533400593aa 0x29c31d835900aa 0x33b4026401f806e)) (q (w 0xdbc0468bdc8047 0xbac24e84510046 0x8e05a80850afe 0x200c02682a300a9) (w 0x14f458f8c4306b2 0x1bc244801f0046 0x138c2f080370186 0x1e2011c1210566)))) (q (q (q (w 0x9e4558b23067e 0x3c00a80750145 0x288c01380c30046 0x21c47b812107b6) (w 0x28e400d8c71010a 0x2754271853711a6 0x26441668011006e 0x27ec00289e9004a)) (q (w 0x160068a0b0016 0x1bc15e85ab00ad 0xcdc00885e11156 0x3450582e1147e) (w 0x62007c9d51472 0x7416c827502b6 0x6400780128033 0x23da007c00d1416))) (q (q (w 0x3fc0b280870046 0x14dc4698c71020a 0xb3427183db1446 0x27a400589fb006e) (w 0x45400b8a41001e 0x28fc4c889d5000a 0x28e40068a0b05c2 0xa7403f40138022)) (q (w 0x64c19f806b069a 0x8c00a80eb02f6 0x4c00f80b5010e 0x22ac03782bd0912) (w 0xf6c51185e118e2 0x14dc469808511ee 0xb34008803709c6 0x3c4f4800b13f6)))))) (q (q (q (q (w 0xb8451f8991022a 0x275451c80171482 0x160068a0b000a 0x140618027010d) (w 0x27a4271853711a6 0x28fc00b8a41001e 0xdc00589fb05c2 0x27540068a0b0022)) (q (w 0x1651c8991059a 0x282c4f480510035 0x11c007c005001a 0x23da009c00b13f6) (w 0x34505802b1776 0x3c00282f113aa 0x2eec50540058026 0x61a007c01b001a))) (q (q (w 0x1be438382ff0042 0x1e543ce835b14b2 0x3e428e80290076 0x2419b89e9093e) (w 0xb3409082e1147e 0x28b44dc899118e2 0x4401b800b13f6 0x6c002800d1416)) (q (w 0x9cc0394009836a 0xdd41ca83910522 0x3c47b80090b0e 0x6c008800b1156) (w 0x16c209400991a6 0x115c22982a101aa 0x642c182d9023a 0x13c007808b0936)))) (q (q (w 0xfd40068a0b0012 0x2d2004c01b000a 0x2fe2005c57d1942 0x240058275092a) (w 0x6c0068a0b000a 0x80070006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  intro h64 h76 h80 h92 h96 h108 h120 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z4133,Z967,Z967⟩,Z1841,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,(R u85 Z1111 85),Z2017,(R u57 Z3002 57)⟩,⟨⟨(R u76 Z488 76),Z3983,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1366,Z2299,Z3328⟩,⟨⟨Z691,Z4054,Z691,Z691⟩,Z1596,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3521⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨Z1001,(R Z4150 u120 120),Z1001,Z1001⟩,(R u37 Z1880 37),(R Z2802 u120 120)⟩,⟨⟨Z288,Z3906,Z288,Z288⟩,(R u85 Z1158 85),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨Z531,Z4002,Z531,Z531⟩,(R u21 Z1467 21),Z2356,Z3401⟩,⟨⟨Z742,Z4084,Z742,Z742⟩,(R u37 (R u1 Z1678 1) 37),Z2616,Z3572⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,⟨(R Z1041 u92 92),Z4166,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1907 37),(R Z2855 u120 120)⟩,⟨⟨(R Z352 u69 69),Z3949,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1213 96),Z2161,(R u64 Z3214 64)⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,(R u96 Z1530 96),Z2387,Z3454⟩,⟨⟨Z830,Z4101,Z830,Z830⟩,Z1754,Z2650,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z3967,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1305,Z2224,(R u64 Z3270 64)⟩,⟨⟨Z645,Z4037,Z645,Z645⟩,Z1570,Z2417,Z3493⟩,⟨⟨Z908,Z4117,Z908,Z908⟩,Z1799,Z2666,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,(R Z4137 u120 120),Z972,Z972⟩,Z1850,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z184 76),Z3880,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1130 21),Z2030,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z498 76),Z3990,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2325 u105 105) u125 125),Z3339⟩,⟨⟨Z704,Z4058,Z704,Z704⟩,Z1605,Z2541,Z3530⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,(R Z4154 u120 120),Z1011,Z1011⟩,(R u101 Z1889 101),Z2812⟩,⟨⟨(R Z296 u69 69),(R Z3914 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u57 Z2083 57),(R u64 Z3160 64)⟩,⟨⟨(R u76 Z539 76),Z4007,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1487 85),Z2365,Z3408⟩,⟨⟨Z748,Z4088,Z748,Z748⟩,Z1723,Z2626,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1053 21),(R u37 Z1913 37),(R u64 Z2867 64)⟩,⟨⟨Z377,Z3953,Z377,Z377⟩,(R u96 Z1225 96),Z2191,Z3227⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4024,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u96 Z1538 96),Z2395,Z3462⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4105,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1765,Z2654,Z3639⟩⟩,⟨⟨⟨Z151,Z3861,Z151,Z151⟩,(R u21 Z1084 21),(R u37 Z1973 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u65 Z437 65),Z3971,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1313 u58 58),Z2229,(R u64 Z3278 64)⟩,⟨⟨(R Z665 u69 69),Z4041,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1577 u32 32),Z2425,Z3501⟩,⟨⟨Z934,Z4121,Z934,Z934⟩,Z1809,Z2677,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4141,Z985,Z985⟩,(R Z1865 u108 108),Z2765⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,(R u21 Z1140 21),Z2042,Z3052⟩,⟨⟨Z503,Z3994,Z503,Z503⟩,Z1398,Z2336,Z3372⟩,⟨⟨(R Z719 u80 80),Z4062,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2560,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1015,Z4158,Z1015,Z1015⟩,(R u101 Z1894 101),Z2823⟩,⟨⟨Z309,Z3940,Z309,Z309⟩,Z1180,Z2132,Z3167⟩,⟨⟨(R u76 Z544 76),Z4011,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1510,Z2369,Z3417⟩,⟨⟨(R Z773 u80 80),Z4093,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1728,(R (R Z2641 u113 113) u123 123),Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R u64 Z2879 64)⟩,⟨⟨Z398,(R Z3957 u120 120),Z398,Z398⟩,(R u57 Z1245 57),Z2195,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4028,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1542 96),Z2406,Z3467⟩,⟨⟨Z894,Z4109,Z894,Z894⟩,Z1774,Z2658,Z3645⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z466,Z3975,Z466,Z466⟩,Z1341,Z2237,Z3318⟩,⟨⟨Z671,Z4045,Z671,Z671⟩,(R u96 Z1584 96),(R u64 Z2438 64),Z3508⟩,⟨⟨Z944,Z4125,Z944,Z944⟩,Z1814,Z2687,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z4145,Z992,Z992⟩,(R Z1870 u108 108),Z2776⟩,⟨⟨(R Z272 u5 5),Z3901,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1144 21),Z2052,(R u57 Z3106 57)⟩,⟨⟨Z525,Z3998,Z525,Z525⟩,(R u21 Z1449 21),Z2346,Z3392⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,Z1659,(R Z2567 u58 58),Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u92 92),(R Z4162 u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1901 101),Z2832⟩,⟨⟨Z334,Z3944,Z334,Z334⟩,Z1194,(R Z2140 u58 58),Z3178⟩,⟨⟨(R u76 Z548 76),Z4015,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1520,Z2375,Z3428⟩,⟨⟨Z786,Z4097,Z786,Z786⟩,Z1735,(R (R Z2646 u113 113) u123 123),Z3609⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R u57 Z2922 57)⟩,⟨⟨(R Z404 u80 80),Z3962,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1288,(R (R Z2218 u105 105) u108 108),(R u64 Z3265 64)⟩,⟨⟨Z622,Z4032,Z622,Z622⟩,Z1553,Z2413,Z3475⟩,⟨⟨Z899,Z4113,Z899,Z899⟩,Z1785,Z2662,Z3653⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3872,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z478,Z3979,Z478,Z478⟩,Z1362,(R u37 Z2284 37),Z3323⟩,⟨⟨Z681,Z4049,Z681,Z681⟩,(R u96 Z1588 96),(R (R Z2482 u108 108) u128 128),Z3514⟩,⟨⟨Z956,(R Z4129 u120 120),Z956,Z956⟩,Z1820,(R Z2694 u120 120),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z4134,Z969,Z969⟩,Z1842,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z181 76),Z3877,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1112 85),Z2027,(R u57 Z3003 57)⟩,⟨⟨(R u76 Z489 76),Z3984,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1367,(R u101 Z2304 101),Z3330⟩,⟨⟨Z692,Z4055,Z692,Z692⟩,Z1597,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z4151,Z1006,Z1006⟩,(R u37 Z1882 37),(R Z2803 u120 120)⟩,⟨⟨Z289,Z3907,Z289,Z289⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨⟨Z532,Z4003,Z532,Z532⟩,Z1470,Z2358,Z3403⟩,⟨⟨Z745,Z4085,Z745,Z745⟩,(R u101 (R u65 Z1692 65) 101),Z2618,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z4167,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1910 37),(R Z2856 u120 120)⟩,⟨⟨Z353,Z3950,Z353,Z353⟩,(R u96 Z1216 96),(R (R Z2165 u105 105) u108 108),(R u64 Z3215 64)⟩,⟨⟨Z564,Z4021,Z564,Z564⟩,Z1532,Z2388,Z3456⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4102,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1756,Z2651,Z3632⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z420 1),Z3968,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1310 u58 58),Z2225,(R u64 Z3272 64)⟩,⟨⟨Z647,Z4038,Z647,Z647⟩,Z1571,Z2418,Z3495⟩,⟨⟨Z920,Z4118,Z920,Z920⟩,Z1800,Z2667,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3737,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z980,Z4138,Z980,Z980⟩,Z1851,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z185 76),Z3881,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1131 21),Z2032,(R u57 Z3013 57)⟩,⟨⟨(R u76 Z499 76),Z3991,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2329,Z3341⟩,⟨⟨Z715,Z4059,Z715,Z715⟩,(R u96 Z1634 96),Z2547,Z3539⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1012,(R Z4155 u120 120),Z1012,Z1012⟩,(R u101 Z1890 101),Z2813⟩,⟨⟨(R Z298 u69 69),Z3915,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),Z2117,(R u64 Z3161 64)⟩,⟨⟨(R u76 Z541 76),Z4008,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1500,Z2366,Z3410⟩,⟨⟨Z749,Z4089,Z749,Z749⟩,Z1724,Z2627,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u64 Z2873 64)⟩,⟨⟨Z378,Z3954,Z378,Z378⟩,(R Z1231 u120 120),Z2192,Z3231⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4025,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1539 96),Z2399,Z3463⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4106,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1770,Z2655,Z3641⟩⟩,⟨⟨⟨Z153,Z3862,Z153,Z153⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u65 Z443 65),Z3972,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1314 u58 58),Z2231,(R u64 Z3281 64)⟩,⟨⟨(R Z666 u69 69),Z4042,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1580 96),Z2427,Z3503⟩,⟨⟨Z936,Z4122,Z936,Z936⟩,Z1810,Z2681,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z4142,Z988,Z988⟩,(R Z1866 u108 108),Z2766⟩,⟨⟨Z261,Z3892,Z261,Z261⟩,(R u21 Z1141 21),Z2046,(R u64 Z3070 64)⟩,⟨⟨Z510,Z3995,Z510,Z510⟩,Z1403,Z2340,Z3384⟩,⟨⟨(R Z720 u80 80),Z4063,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2562 u58 58),Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,Z4159,Z1022,Z1022⟩,(R u101 Z1895 101),Z2824⟩,⟨⟨Z317,Z3941,Z317,Z317⟩,Z1182,Z2135,Z3168⟩,⟨⟨(R u76 Z545 76),Z4012,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1517,Z2370,Z3418⟩,⟨⟨(R Z775 u80 80),Z4094,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1729,(R (R Z2642 u113 113) u123 123),Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u101 Z1936 101),Z2882⟩,⟨⟨(R Z400 u80 80),Z3958,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1248 57),Z2196,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1543,Z2409,Z3469⟩,⟨⟨Z896,(R Z4110 u120 120),Z896,Z896⟩,Z1782,Z2659,Z3647⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3868,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,Z1349,Z2240,Z3319⟩,⟨⟨Z677,(R Z4046 u120 120),Z677,Z677⟩,(R u96 Z1585 96),(R u64 Z2451 64),Z3509⟩,⟨⟨Z945,Z4126,Z945,Z945⟩,Z1817,Z2688,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4146,Z995,Z995⟩,(R u37 Z1873 37),Z2777⟩,⟨⟨Z284,Z3902,Z284,Z284⟩,Z1154,Z2055,(R u57 Z3111 57)⟩,⟨⟨Z528,Z3999,Z528,Z528⟩,(R u21 Z1452 21),Z2347,Z3394⟩,⟨⟨Z731,Z4081,Z731,Z731⟩,(R u37 (R u1 Z1666 1) 37),(R Z2590 u113 113),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u92 92),(R Z4163 u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨Z344,Z3945,Z344,Z344⟩,Z1195,(R Z2141 u58 58),(R Z3183 u58 58)⟩,⟨⟨Z554,Z4016,Z554,Z554⟩,(R Z1524 u32 32),Z2380,Z3445⟩,⟨⟨Z792,Z4098,Z792,Z792⟩,Z1749,Z2647,Z3610⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R Z405 u80 80),Z3963,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1296,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u64 Z3266 64)⟩,⟨⟨(R Z640 u5 5),Z4033,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1565,Z2414,Z3488⟩,⟨⟨Z901,Z4114,Z901,Z901⟩,Z1788,Z2663,Z3656⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z479,Z3980,Z479,Z479⟩,Z1363,(R u37 Z2287 37),Z3325⟩,⟨⟨Z683,Z4051,Z683,Z683⟩,(R u96 Z1589 96),(R (R Z2483 u80 80) u108 108),Z3515⟩,⟨⟨Z957,Z4130,Z957,Z957⟩,Z1822,(R Z2695 u120 120),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,Z4135,Z970,Z970⟩,Z1843,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z182 76),Z3878,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1128,Z2028,(R u57 Z3010 57)⟩,⟨⟨(R u76 Z496 76),Z3985,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1384,(R u101 Z2311 101),Z3331⟩,⟨⟨Z694,Z4056,Z694,Z694⟩,Z1598,(R u57 Z2490 57),Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,Z4152,Z1007,Z1007⟩,(R u37 Z1885 37),Z2806⟩,⟨⟨Z290,Z3911,Z290,Z290⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z3129⟩,⟨⟨(R Z533 u12 12),Z4004,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1475 85),Z2359,Z3405⟩,⟨⟨Z746,Z4086,Z746,Z746⟩,(R u101 (R u65 Z1698 65) 101),Z2619,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u64 Z2861 64)⟩,⟨⟨Z372,Z3951,Z372,Z372⟩,(R u96 Z1219 96),Z2170,(R u64 Z3221 64)⟩,⟨⟨(R u76 Z593 76),Z4022,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1536,Z2389,Z3458⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4103,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1761,Z2652,Z3635⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R u21 Z1081 21),(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨⟨Z429,Z3969,Z429,Z429⟩,(R Z1311 u58 58),Z2226,(R u64 Z3275 64)⟩,⟨⟨Z648,Z4039,Z648,Z648⟩,Z1572,Z2420,Z3496⟩,⟨⟨Z925,Z4119,Z925,Z925⟩,Z1801,Z2675,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z4139,Z982,Z982⟩,Z1854,Z2753⟩,⟨⟨(R u76 Z187 76),Z3882,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1132 21),Z2033,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z500 76),Z3992,(R u76 Z500 76),(R u76 Z500 76)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2330,Z3351⟩,⟨⟨Z716,Z4060,Z716,Z716⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2548,Z3543⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1013,Z4156,Z1013,Z1013⟩,(R u101 Z1891 101),Z2814⟩,⟨⟨Z305,Z3916,Z305,Z305⟩,(R u85 Z1170 85),Z2119,(R u64 Z3162 64)⟩,⟨⟨(R u76 Z542 76),(R Z4009 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1506,Z2367,Z3412⟩,⟨⟨(R Z771 u80 80),Z4090,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1726,Z2630,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u64 Z2874 64)⟩,⟨⟨Z379,Z3955,Z379,Z379⟩,(R u57 Z1239 57),Z2193,Z3237⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4026,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u96 Z1540 96),Z2400,Z3464⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4107,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1771,Z2656,Z3642⟩⟩,⟨⟨⟨Z154,Z3863,Z154,Z154⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R u122 Z1334 122),Z2234,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R Z669 u69 69),Z4043,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1582 96),Z2434,Z3505⟩,⟨⟨Z941,Z4123,Z941,Z941⟩,Z1811,Z2682,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z4143,Z989,Z989⟩,(R Z1868 u108 108),Z2770⟩,⟨⟨Z262,Z3899,Z262,Z262⟩,(R u21 Z1142 21),Z2048,(R Z3076 u58 58)⟩,⟨⟨Z512,Z3996,Z512,Z512⟩,Z1409,Z2341,Z3385⟩,⟨⟨(R Z721 u80 80),Z4064,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z2563 u58 58),Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z4160,Z1025,Z1025⟩,(R u101 Z1896 101),Z2829⟩,⟨⟨(R Z326 u5 5),Z3942,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1188,(R Z2138 u58 58),(R u64 Z3172 64)⟩,⟨⟨(R u76 Z546 76),Z4013,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1518,Z2371,Z3424⟩,⟨⟨Z779,(R Z4095 u120 120),Z779,Z779⟩,Z1732,(R Z2643 u113 113),Z3604⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨⟨(R Z401 u80 80),Z3959,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1251 57),Z2214,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z619,(R Z4030 u120 120),Z619,Z619⟩,Z1546,Z2411,Z3470⟩,⟨⟨Z897,Z4111,Z897,Z897⟩,Z1783,Z2660,Z3651⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3870,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z476,(R Z3977 u120 120),Z476,Z476⟩,Z1355,Z2276,Z3321⟩,⟨⟨Z678,Z4047,Z678,Z678⟩,(R u96 Z1586 96),Z2457,Z3510⟩,⟨⟨Z946,Z4127,Z946,Z946⟩,Z1818,Z2689,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z4147,Z997,Z997⟩,(R u37 Z1875 37),Z2778⟩,⟨⟨Z285,Z3904,Z285,Z285⟩,(R u85 Z1156 85),(R Z2060 u120 120),(R u57 Z3112 57)⟩,⟨⟨Z529,Z4000,Z529,Z529⟩,(R u21 Z1456 21),Z2348,Z3395⟩,⟨⟨Z735,Z4082,Z735,Z735⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u92 92),(R Z4164 u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1905,Z2850⟩,⟨⟨(R Z348 u69 69),Z3947,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1201,(R Z2142 u58 58),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z555,Z4017,Z555,Z555⟩,(R u96 Z1527 96),Z2382,Z3446⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4099,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1751,Z2648,Z3612⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3839,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,Z1299,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u64 Z3267 64)⟩,⟨⟨(R Z643 u5 5),Z4034,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1566,Z2415,Z3489⟩,⟨⟨Z903,Z4115,Z903,Z903⟩,Z1796,Z2664,Z3658⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3874,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1109 85),Z2011,(R u57 Z3000 57)⟩,⟨⟨(R Z480 u12 12),Z3981,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1364,(R u37 Z2290 37),Z3326⟩,⟨⟨Z687,Z4052,Z687,Z687⟩,Z1592,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3517⟩,⟨⟨Z959,Z4131,Z959,Z959⟩,Z1828,(R Z2696 u120 120),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,Z4136,Z971,Z971⟩,Z1844,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z183,Z3879,Z183,Z183⟩,Z1129,Z2029,(R u57 Z3011 57)⟩,⟨⟨(R u76 Z497 76),Z3986,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2317 101),Z3337⟩,⟨⟨Z697,Z4057,Z697,Z697⟩,Z1599,Z2511,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1010,Z4153,Z1010,Z1010⟩,(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨Z291,Z3913,Z291,Z291⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3158⟩,⟨⟨(R Z534 u12 12),Z4006,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1481 85),Z2362,Z3407⟩,⟨⟨Z747,Z4087,Z747,Z747⟩,Z1712,Z2620,Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1050 21),(R u37 Z1912 37),Z2863⟩,⟨⟨Z375,Z3952,Z375,Z375⟩,(R u96 Z1222 96),Z2188,Z3225⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4023,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1537 96),Z2394,Z3460⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4104,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1763,Z2653,Z3637⟩⟩,⟨⟨⟨Z148,Z3859,Z148,Z148⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z434 65),Z3970,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1312 u58 58),Z2228,(R u64 Z3276 64)⟩,⟨⟨Z651,Z4040,Z651,Z651⟩,Z1573,Z2421,Z3500⟩,⟨⟨Z932,(R Z4120 u120 120),Z932,Z932⟩,Z1808,Z2676,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z4140,Z983,Z983⟩,Z1863,Z2764⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,(R u21 Z1133 21),Z2035,(R u57 Z3015 57)⟩,⟨⟨(R u76 Z501 76),Z3993,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1396,Z2335,Z3353⟩,⟨⟨(R Z718 u80 80),(R Z4061 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2551,Z3545⟩⟩,⟨⟨⟨Z61,Z3778,Z61,Z61⟩,⟨Z1014,Z4157,Z1014,Z1014⟩,(R u101 Z1892 101),Z2815⟩,⟨⟨Z308,Z3917,Z308,Z308⟩,(R u85 Z1171 85),Z2128,Z3166⟩,⟨⟨(R u76 Z543 76),(R Z4010 u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1507,Z2368,Z3415⟩,⟨⟨(R Z772 u80 80),Z4092,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1727,Z2639,Z3594⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),Z2875⟩,⟨⟨Z386,Z3956,Z386,Z386⟩,(R u57 Z1242 57),Z2194,Z3257⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4027,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1541 96),Z2401,Z3465⟩,⟨⟨Z883,Z4108,Z883,Z883⟩,Z1773,Z2657,Z3644⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,Z1102,(R u101 Z1987 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z465,Z3974,Z465,Z465⟩,(R (R Z1335 u89 89) u92 92),Z2235,Z3317⟩,⟨⟨(R Z670 u69 69),Z4044,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1583 96),Z2435,Z3506⟩,⟨⟨Z943,Z4124,Z943,Z943⟩,Z1813,Z2683,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z4144 u120 120),Z990,Z990⟩,(R Z1869 u108 108),Z2771⟩,⟨⟨Z264,Z3900,Z264,Z264⟩,(R u21 Z1143 21),Z2050,(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨Z524,Z3997,Z524,Z524⟩,Z1447,Z2342,Z3390⟩,⟨⟨(R Z723 u80 80),Z4079,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R Z2565 u58 58),Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,Z4161,Z1034,Z1034⟩,(R u101 Z1898 101),Z2830⟩,⟨⟨Z331,Z3943,Z331,Z331⟩,Z1189,Z2139,(R u64 Z3174 64)⟩,⟨⟨(R u76 Z547 76),Z4014,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1519,Z2373,Z3427⟩,⟨⟨Z781,(R Z4096 u120 120),Z781,Z781⟩,Z1734,(R (R Z2644 u113 113) u123 123),Z3608⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R u101 Z1940 101),(R u57 Z2921 57)⟩,⟨⟨(R Z403 u80 80),Z3960,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1256,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z621,Z4031,Z621,Z621⟩,Z1551,Z2412,Z3471⟩,⟨⟨Z898,Z4112,Z898,Z898⟩,Z1784,Z2661,Z3652⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3871,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,Z1358,(R u37 Z2278 37),Z3322⟩,⟨⟨Z679,Z4048,Z679,Z679⟩,(R u96 Z1587 96),Z2463,Z3512⟩,⟨⟨Z954,Z4128,Z954,Z954⟩,Z1819,Z2693,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4149,Z1000,Z1000⟩,(R u37 Z1879 37),Z2799⟩,⟨⟨Z286,Z3905,Z286,Z286⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨Z530,Z4001,Z530,Z530⟩,(R u21 Z1462 21),Z2353,Z3399⟩,⟨⟨Z737,Z4083,Z737,Z737⟩,(R u37 (R u1 Z1677 1) 37),Z2615,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u92 92),Z4165,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1906 37),(R Z2853 u120 120)⟩,⟨⟨(R Z349 u69 69),Z3948,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1206 u32 32),(R Z2143 u58 58),Z3211⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,(R u96 Z1529 96),Z2383,Z3452⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4100,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1753,Z2649,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3840,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z3965,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1302,(R (R Z2222 u105 105) u123 123),(R u64 Z3269 64)⟩,⟨⟨(R Z644 u5 5),Z4036,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1569,Z2416,Z3491⟩,⟨⟨Z906,Z4116,Z906,Z906⟩,Z1797,Z2665,Z3660⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,(R u85 Z1110 85),Z2016,(R u57 Z3001 57)⟩,⟨⟨(R u76 Z486 76),Z3982,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1365,(R u37 Z2296 37),Z3327⟩,⟨⟨Z688,Z4053,Z688,Z688⟩,Z1595,(R (R Z2485 u80 80) u128 128),Z3519⟩,⟨⟨Z962,Z4132,Z962,Z962⟩,Z1839,(R Z2699 u120 120),Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
