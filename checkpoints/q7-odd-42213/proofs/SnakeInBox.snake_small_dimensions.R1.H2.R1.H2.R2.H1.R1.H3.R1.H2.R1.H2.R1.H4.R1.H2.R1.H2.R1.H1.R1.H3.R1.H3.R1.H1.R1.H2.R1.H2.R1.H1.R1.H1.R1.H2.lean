import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335350) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 48934106488855) (lf 8523833403)) (node (node (lf 112711552868493) (lf 14362001462) (lf 112711552868493) (lf 112711552868493)) (lf 1387137825643986964) (lf 16980287693) (lf 3490077)) (node (node (lf 1220745) (lf 15033262176) (lf 1220745) (lf 1220745)) (lf 1728707) (lf 13208337187768711561254) (lf 3195211)) (node (lf 15100813469) (lf 1679555) (lf 62129856897103) (lf 3416479))) (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 9076798002144061472918) (lf 8523833407)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959840795) (lf 69825364418639) (lf 3457321)) (node (node (lf 981871590655615122) (lf 15436021862) (lf 981871590655615122) (lf 981871590655615122)) (lf 117111478853765) (lf 66527500755017) (lf 3359067)) (node (lf 55528357437477) (lf 1679501) (lf 111225344864161882050265136) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 1597480) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 14564384981) (lf 8523751521)) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (lf 16980091037) (lf 1144036915530088606) (lf 3424565)) (node (node (lf 52229017165847) (lf 139654889193596) (lf 52229017165847) (lf 52229017165847)) (lf 98531217785703672605851654) (lf 131957033582820) (lf 3457381)) (node (lf 56628540203047) (lf 101553901283135817486237712) (lf 811091) (lf 117658213859356))) (node (node (node (lf 9740061023700435124228) (lf 13422362676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16174686381) (lf 2056411) (lf 3514795)) (node (node (lf 30238650327047) (lf 15772319828) (lf 30238650327047) (lf 30238650327047)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3350935)) (node (lf 53328528793617) (lf 114912455614661) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 10920940892388331913224) (lf 5839151123) (lf 1859795) (lf 109961766567966)))) (node (node (node (node (lf 286739) (lf 1597603) (lf 286739) (lf 286739)) (lf 7315267629) (lf 12617996333166656897046) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 876598) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307581975) (lf 1135030266031145164) (lf 3211553)) (node (node (lf 972865490509791368) (lf 138553498501216) (lf 972865490509791368) (lf 972865490509791368)) (lf 55531042054213) (lf 9076870068535266394278) (lf 3342667)) (node (lf 1843361) (lf 1925339) (lf 110621361578709332567638062) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 48934106603593) (lf 140203773386943)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33539064504349) (lf 123710025195735) (lf 3244331)) (node (node (lf 33537051025429) (lf 16108052592) (lf 33537051025429) (lf 33537051025429)) (lf 7822338331541218279556) (lf 62129454227497) (lf 3277151)) (node (lf 55528894341157) (lf 7449747535) (lf 132507191877809) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 15033172008) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 123709622493385) (lf 8121098337)) (node (node (lf 46732801122309) (lf 126457259802696) (lf 46732801122309) (lf 46732801122309)) (lf 34638576148511) (lf 12986944728738332016672) (lf 3359031)) (node (lf 52231030431767) (lf 127008023044231) (lf 893035) (lf 3457383)) (node (lf 95668720124038) (lf 123709085556881) (lf 2023669) (lf 10469859356))) (node (node (node (lf 13490004103) (lf 15301640244) (lf 13490004103) (lf 13490004103)) (lf 3959857203) (lf 15101288661) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 139652204838996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1564849) (lf 9003074085041039229124) (lf 3260741)) (node (lf 1297089471455674384) (lf 7969930299079227113608) (lf 132507057823949) (lf 3408249)) (node (lf 483375) (lf 14295916691) (lf 16980549845) (lf 125354929586206)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 4094009357) (lf 135804653084887) (lf 2072701)) (node (node (lf 95667176464518) (lf 16912449590) (lf 95667176464518) (lf 95667176464518)) (lf 1396149973036613654) (lf 1826911) (lf 3227941)) (node (node (lf 50029859676187) (lf 15772450916) (lf 50029859676187) (lf 50029859676187)) (lf 55531042021381) (lf 9076870067985174806694) (lf 3473749)) (node (lf 417827) (lf 7315497029) (lf 140203907735727) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 1335416) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 66526426882121) (lf 1148555359906676926)) (node (node (lf 82814444134824463330082835) (lf 16107044931) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570810925) (lf 123710025162911) (lf 3522861)) (node (node (lf 10478020867438799912972) (lf 16913358972) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 47834058006599) (lf 66528037642313) (lf 3490145)) (node (lf 94569074278532) (lf 7449862223) (lf 1085498367919587504) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 1925160) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 1008925627905638600) (lf 3195139)) (node (node (lf 14295408787) (lf 13422755912) (lf 14295408787) (lf 14295408787)) (lf 69823216672799) (lf 1859683) (lf 3522871)) (node (lf 8191075032088930599054) (lf 1646665) (lf 1941739) (lf 3244397)) (node (lf 26940786663461) (lf 132505178546321) (lf 2007219) (lf 138548935098396))) (node (node (node (lf 900799099506311300) (lf 16107044916) (lf 900799099506311300) (lf 900799099506311300)) (lf 92484965266054652776169490) (lf 14698586269) (lf 3522833)) (node (node (lf 10671546503) (lf 14362173526) (lf 10671546503) (lf 10671546503)) (lf 104466222547104) (lf 9003074083391570215076) (lf 3211591)) (node (lf 10805829789) (lf 8560262142083443753096) (lf 132507057627309) (lf 3539321)) (node (lf 1433773) (lf 1531272257522516036) (lf 16577781975) (lf 10604183582)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 9076798002144061571270) (lf 1711436586065690684)) (node (node (lf 44531361898505) (lf 14227767363) (lf 44531361898505) (lf 44531361898505)) (lf 4094124083) (lf 69825498701911) (lf 3211559)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 117111747322053) (lf 57731273498697) (lf 3473751)) (node (lf 1466531) (lf 15906513101) (lf 1974385) (lf 9664102416))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 66526963769417) (lf 8523849841)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16980091067) (lf 140202699612319) (lf 3277107)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 56629748359175) (lf 132506789404901) (lf 3309923)) (node (lf 56628003282983) (lf 53331750395977) (lf 1085497268139327664) (lf 10469531676))) (node (node (node (lf 22541129293831) (lf 17046683688) (lf 22541129293831) (lf 22541129293831)) (lf 11879702673) (lf 6376087579) (lf 3293443)) (node (node (lf 954848892909928580) (lf 123159530176596) (lf 954848892909928580) (lf 954848892909928580)) (lf 17114325179) (lf 1876069) (lf 3326269)) (node (lf 8191210140077751713934) (lf 99135754527527676485877828) (lf 1941613) (lf 3342703)) (node (lf 26940786647049) (lf 5839167571) (lf 2023603) (lf 10603528222))) (node (node (node (lf 95117487743109) (lf 548918) (lf 95117487743109) (lf 95117487743109)) (lf 29140480991253) (lf 15101239453) (lf 3211543)) (node (node (lf 963857191810515078) (lf 138552827412566) (lf 963857191810515078) (lf 963857191810515078)) (lf 680003) (lf 56631493189671) (lf 3408201)) (node (lf 10805829777) (lf 745551) (lf 9298240007368015970476) (lf 3309947)) (node (lf 1433763) (lf 1531272257522401300) (lf 8523849851) (lf 1335336))))) (node (node (node (node (node (lf 286725) (lf 548899) (lf 286725) (lf 286725)) (lf 1417261) (lf 47834326425623) (lf 8255135803)) (node (node (lf 95118293049477) (lf 15033172022) (lf 95118293049477) (lf 95118293049477)) (lf 11363464594523139899412) (lf 14295867549) (lf 3522845)) (node (node (lf 1777813) (lf 15772418144) (lf 1777813) (lf 1777813)) (lf 1859779) (lf 13208364209916567142438) (lf 3244363)) (node (lf 10805813393) (lf 1794253) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 1409359877) (lf 876579) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 9076798001593970114710) (lf 8523735103)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 94905178124558541550665754) (lf 52232641437727) (lf 3522857)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 125907571875973) (lf 66527500754985) (lf 3391835)) (node (lf 29139809902597) (lf 15906480269) (lf 132507192107217) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 13422362664) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 123709622509769) (lf 8389599345)) (node (node (lf 29139004465157) (lf 117661166649416) (lf 29139004465157) (lf 29139004465157)) (lf 139100905906333) (lf 1843297) (lf 3473717)) (node (lf 52231030448159) (lf 127008023060679) (lf 128108541542600) (lf 3539301)) (node (lf 56628540137479) (lf 123709085556937) (lf 811059) (lf 123155772080156))) (node (node (node (lf 9740205138888510980100) (lf 14227767348) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686353) (lf 1794203) (lf 3547567)) (node (node (lf 47830836371463) (lf 131955623329876) (lf 47830836371463) (lf 47830836371463)) (lf 140200551768223) (lf 13134568226422340206628) (lf 3547567)) (node (lf 53328528777233) (lf 128106595147913) (lf 110016824881924623630434348) (lf 3539315)) (node (lf 385069) (lf 6107586579) (lf 1859763) (lf 116558836432926)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362659) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 12617969311018801217558) (lf 16980598971)) (node (node (lf 9961593105863934074886) (lf 1925174) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1396149973036711974) (lf 1008926177527169180) (lf 3244321)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 46734143692805) (lf 8781695141208057757862) (lf 3342673)) (node (lf 1335331) (lf 128657491853506) (lf 110621361574202983892762670) (lf 3506559))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 66526426882133) (lf 1148555360443678942)) (node (node (lf 1204243) (lf 1925187) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 140202833862875) (lf 3260715)) (node (node (lf 10478020867438799962132) (lf 983147) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8412634141899923931268) (lf 66527500738633) (lf 3318163)) (node (lf 55528894275589) (lf 6375989319) (lf 132507057856689) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 15301640232) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 15101272277) (lf 1729451534465237088)) (node (node (lf 10182836931262867980292) (lf 13422649416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 69823216705591) (lf 15101321425) (lf 3408183)) (node (lf 52231030431759) (lf 963880284776317062) (lf 909419) (lf 3506535)) (node (lf 126455515504802) (lf 132505178579089) (lf 2056437) (lf 15771861020))) (node (node (node (lf 9731907717) (lf 15435874356) (lf 9731907717) (lf 9731907717)) (lf 3557187603) (lf 16980386011) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 123159664394326) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1564833) (lf 9003074085041039229092) (lf 3293509)) (node (lf 1297089471455658000) (lf 8560226109437932765320) (lf 132507057823917) (lf 3449251)) (node (lf 483363) (lf 14698602707) (lf 16443547861) (lf 126454441230366)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 122610110881943) (lf 8389615725)) (node (node (lf 95668115996815) (lf 17046683702) (lf 95668115996815) (lf 95668115996815)) (lf 11437260579116744491030) (lf 53332690034775) (lf 3260709)) (node (node (lf 10404368998033204142098) (lf 131956697071716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 97926090784102505085681668) (lf 1908841) (lf 3490133)) (node (lf 811043) (lf 5167947789) (lf 140203773452463) (lf 86871082516496))) (node (node (node (lf 11074117765) (lf 16912449571) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 53332287332425) (lf 1148553160883421374)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 140202833862815) (lf 3522863)) (node (node (lf 10537361557) (lf 17046683755) (lf 10537361557) (lf 10537361557)) (lf 56630151028807) (lf 66528037642281) (lf 3514795)) (node (lf 125355399856260) (lf 6375989263) (lf 8892402629997261095088) (lf 10469310492))) (node (node (node (lf 13356032135) (lf 16107044904) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 1794139) (lf 3227907)) (node (node (lf 10537312389) (lf 138551887888456) (lf 10537312389) (lf 10537312389)) (lf 11732696719070832541742) (lf 6913040483) (lf 3359035)) (node (lf 8191210140627843104918) (lf 44535120453701) (lf 1958123) (lf 3342701)) (node (lf 22542605918217) (lf 132506252353681) (lf 2056439) (lf 139648446742556))) (node (node (node (lf 15944059559941) (lf 983092) (lf 15944059559941) (lf 15944059559941)) (lf 12550824083) (lf 16980336797) (lf 3358995)) (node (node (lf 14429708439) (lf 15772336214) (lf 14429708439) (lf 14429708439)) (lf 1597507) (lf 9003074085041038983332) (lf 3227975)) (node (lf 10805829777) (lf 647245) (lf 139104127590605) (lf 3187075)) (node (lf 1417379) (lf 1531272257522515988) (lf 8121032793) (lf 138549069316126)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 8191327264458147414166) (lf 16980484285)) (node (node (lf 26940249612297) (lf 14228676692) (lf 26940249612297) (lf 26940249612297)) (lf 8254890043) (lf 53332690001951) (lf 3326247)) (node (node (lf 102814874558611) (lf 15435915366) (lf 102814874558611) (lf 102814874558611)) (lf 125907840344261) (lf 57731273498665) (lf 3490135)) (node (lf 1859747) (lf 1679557) (lf 7584211053) (lf 9664118800))) (node (node (node (lf 1105927) (lf 426024) (lf 1105927) (lf 1105927)) (lf 91277957943850287122137102) (lf 12691792317210438565960) (lf 8523849825)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 139100906021021) (lf 140202699579551) (lf 3309875)) (node (node (lf 18144022454295) (lf 139654083887216) (lf 18144022454295) (lf 18144022454295)) (lf 56630687948871) (lf 128108608659657) (lf 3342691)) (node (lf 30239321546759) (lf 62128917192777) (lf 1007715) (lf 13087506460))) (node (node (node (lf 40134925950983) (lf 442420) (lf 40134925950983) (lf 40134925950983)) (lf 16174686383) (lf 12765696389844703002650) (lf 3326211)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 12819226783) (lf 59930162520133) (lf 3211583)) (node (lf 1318945) (lf 99135754527523827993837576) (lf 62129722662957) (lf 3457393)) (node (lf 10920940892388331929636) (lf 6107603027) (lf 2056419) (lf 10603626526))) (node (node (node (lf 112709673787525) (lf 1597494) (lf 112709673787525) (lf 112709673787525)) (lf 33538661720085) (lf 16980385997) (lf 3277079)) (node (node (lf 1319063) (lf 139652339056726) (lf 1319063) (lf 1319063)) (lf 811075) (lf 61029808136231) (lf 3457353)) (node (lf 15100813471) (lf 745539) (lf 9298226494919463764140) (lf 3342715)) (node (lf 1925295) (lf 14295916693) (lf 8389615707) (lf 426019))))) (node (node (node (node (node (lf 548869) (lf 1597475) (lf 548869) (lf 548869)) (lf 3288703013) (lf 52232641372183) (lf 114248139091603012690067514)) (node (node (lf 918820095555379332) (lf 15301640246) (lf 918820095555379332) (lf 918820095555379332)) (lf 1387141674136010772) (lf 16980287645) (lf 3522847)) (node (node (lf 1777825) (lf 131956428636256) (lf 1777825) (lf 1777825)) (lf 1613893) (lf 13208364209366475784230) (lf 3260747)) (node (lf 1319057) (lf 1925325) (lf 69826438291535) (lf 3539325))) (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 1777753) (lf 69826438225983)) (node (node (lf 7674638256168252850316) (lf 15301640259) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9224227824150620029082) (lf 69825364418591) (lf 3162411)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 125908377247941) (lf 57731273269289) (lf 3490139)) (node (lf 55528894308389) (lf 5436465223) (lf 132507192107185) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 14227767336) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 15101272279) (lf 8389599329)) (node (node (lf 46731190509573) (lf 123158724870216) (lf 46731190509573) (lf 46731190509573)) (lf 1135011022429847708) (lf 6510338129) (lf 3506485)) (node (lf 34636696870935) (lf 118210990497927) (lf 131957033582792) (lf 3359079)) (node (lf 88859811120685952352403462) (lf 132505178579145) (lf 679987) (lf 125354795368476))) (node (node (node (lf 9731907719) (lf 14362001460) (lf 9731907719) (lf 9731907719)) (lf 1080961229026328720) (lf 14967070931) (lf 3383707)) (node (node (lf 47832447049751) (lf 14228062292) (lf 47832447049751) (lf 47832447049751)) (lf 1144019321196232862) (lf 13134550210374361710628) (lf 3178821)) (node (lf 1297054836638056464) (lf 119311039013061) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 483373) (lf 14430150867) (lf 9224480056518695862450) (lf 117658348077086)))) (node (node (node (node (lf 1106053) (lf 13423108168) (lf 1106053) (lf 1106053)) (lf 3020201997) (lf 12617996333166656798742) (lf 17114816731)) (node (node (lf 9961593105864873598982) (lf 16107044918) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1396149973036711958) (lf 1135030266031079580) (lf 3178789)) (node (node (lf 17044376608787) (lf 126459138850916) (lf 17044376608787) (lf 17044376608787)) (lf 55530236715013) (lf 9076843046387410583718) (lf 3375445)) (node (lf 303139) (lf 1679437) (lf 140203907735783) (lf 3178881))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 53332287348809) (lf 1148555360443678910)) (node (node (lf 1543675923) (lf 1597547) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 123710025195679) (lf 3309867)) (node (node (lf 10478020867438799962124) (lf 1925240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 8412670172895966150788) (lf 66527500738601) (lf 3342687)) (node (lf 88255274378863047984037892) (lf 7449731143) (lf 132506789224625) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 15435874344) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 14564368585) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 15772221512) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638307647519) (lf 15101272273) (lf 3473719)) (node (lf 86441664369572614550798350) (lf 1035937878814244998) (lf 876643) (lf 3539303)) (node (lf 126455045701766) (lf 132506252353737) (lf 2007267) (lf 131951865233436))) (node (node (node (lf 13490004101) (lf 876596) (lf 13490004101) (lf 13490004101)) (lf 3959873587) (lf 15101288605) (lf 3211535)) (node (node (lf 10671546515) (lf 125358687682646) (lf 10671546515) (lf 10671546515)) (lf 1548465) (lf 8707908163813707907236) (lf 3342661)) (node (lf 10805829789) (lf 8560262138234951729288) (lf 139104396091597) (lf 3473785)) (node (lf 876603) (lf 14430134419) (lf 17114783975) (lf 15771877406)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 122609976631495) (lf 8389615677)) (node (node (lf 95668115988614) (lf 13422362691) (lf 95668115988614) (lf 95668115988614)) (lf 1531963) (lf 53332690034719) (lf 3309861)) (node (node (lf 10404369013426366930962) (lf 15301804132) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 97926681079912863791333380) (lf 62129454243941) (lf 3539285)) (node (lf 1351843) (lf 14027432133) (lf 1080995317913796782) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 66526963769429) (lf 9408965512754617893054)) (node (node (lf 12013707411) (lf 983107) (lf 12013707411) (lf 12013707411)) (lf 11658900734477227884572) (lf 140202699612375) (lf 3178801)) (node (node (lf 103914386186381) (lf 17047576702) (lf 103914386186381) (lf 103914386186381)) (lf 56630687899719) (lf 62129453998121) (lf 3539297)) (node (lf 1368103) (lf 1712209) (lf 1085498367919390896) (lf 10469408796))) (node (node (node (lf 7305658333200028598407) (lf 983080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695639569) (lf 6376087635) (lf 3252619)) (node (node (lf 14295474325) (lf 139651399532616) (lf 14295474325) (lf 14295474325)) (lf 11732696719070832476190) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 8191210140627843104910) (lf 48933166964805) (lf 1925347) (lf 3211631)) (node (lf 57727112241189) (lf 1080978823225868432) (lf 2023651) (lf 10603487262))) (node (node (node (lf 24740957921293) (lf 16912449588) (lf 24740957921293) (lf 24740957921293)) (lf 33538661834789) (lf 15101239501) (lf 3178773)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (lf 565315) (lf 1892455) (lf 3342663)) (node (lf 1319071) (lf 745549) (lf 139104127590573) (lf 3219847)) (node (lf 1532077) (lf 12544182333624451366932) (lf 206716307046488) (lf 139648580960286)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 9076798002144061571222) (lf 1139548161054703804)) (node (node (lf 82209907429028706310520840) (lf 14362001475) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228341787) (lf 69825364451415) (lf 3375401)) (node (node (lf 102815008776339) (lf 15772467302) (lf 102815008776339) (lf 102815008776339)) (lf 112713432342661) (lf 66528037642343) (lf 3539287)) (node (lf 1351717) (lf 13758931085) (lf 62129856946225) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 442408) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 123709622509781) (lf 8523817073)) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (lf 12684992669) (lf 1008928926708973726) (lf 3375413)) (node (node (lf 34636831121435) (lf 16912449656) (lf 34636831121435) (lf 34636831121435)) (lf 56630687883271) (lf 132506789404873) (lf 3375461)) (node (lf 56628540153895) (lf 53331750363153) (lf 1007699) (lf 109961632350236))) (node (node (node (lf 40134925950981) (lf 548916) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849681) (lf 1827035) (lf 3350935)) (node (node (lf 30238650327059) (lf 126458065109076) (lf 30238650327059) (lf 30238650327059)) (lf 17114325167) (lf 57731139018789) (lf 3244351)) (node (lf 18144022470673) (lf 99135754527527676485877768) (lf 68726792429645) (lf 3482023)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 2056403) (lf 10603642910))) (node (node (node (lf 95118293082253) (lf 13422362678) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 15101173917) (lf 3244315)) (node (node (lf 1237129) (lf 125359358771296) (lf 1237129) (lf 1237129)) (lf 1614019) (lf 13208364209916567371846) (lf 3490121)) (node (lf 10805813393) (lf 876635) (lf 1957999) (lf 3375485)) (node (lf 1532067) (lf 9002984002601856041108) (lf 8389615675) (lf 1335348))))) (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 4094042157) (lf 12617996333166656897094) (lf 17114833147)) (node (node (lf 918828891648401540) (lf 15435874358) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239992635415) (lf 16980222109) (lf 3178785)) (node (node (lf 1777801) (lf 15033368672) (lf 1777801) (lf 1777801)) (lf 46734412161093) (lf 9076870068535266394310) (lf 3293515)) (node (lf 15100813457) (lf 1794243) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1335403) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 53332287348821) (lf 14093884496544365527102)) (node (node (lf 7674638256168252850312) (lf 15302418532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548349) (lf 105785658228184424664121374) (lf 3195179)) (node (node (lf 1286173) (lf 16107044971) (lf 1286173) (lf 1286173)) (lf 125908377182341) (lf 66528037642341) (lf 3211615)) (node (lf 55528088969221) (lf 6376005711) (lf 132507192074417) (lf 9664659472))) (node (node (node (lf 10134560903) (lf 14362001448) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 14564384969) (lf 8389533793)) (node (node (lf 46732801187861) (lf 125357748158536) (lf 46732801187861) (lf 46732801187861)) (lf 1564735) (lf 6510338081) (lf 3522869)) (node (lf 52228882882575) (lf 127007083520135) (lf 1925227) (lf 3408231)) (node (lf 127005338427527) (lf 132506252353741) (lf 1666398938913718322) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 15033172020) (lf 110510650499207) (lf 110510650499207)) (lf 3691421747) (lf 16846151899) (lf 3178761)) (node (node (lf 47832446984199) (lf 138552693194836) (lf 47832446984199) (lf 47832446984199)) (lf 1564861) (lf 13134568226422339960868) (lf 3227973)) (node (lf 1297089471455674396) (lf 8560262142083443769540) (lf 139104396091621) (lf 3375481)) (node (lf 385059) (lf 14698586323) (lf 16980549861) (lf 123155906297886)))) (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 122610110881991) (lf 17114816699)) (node (node (lf 96217938927759) (lf 983094) (lf 96217938927759) (lf 96217938927759)) (lf 1396146124410372118) (lf 1135026967093543068) (lf 3195173)) (node (node (lf 32437673631771) (lf 15301697636) (lf 32437673631771) (lf 32437673631771)) (lf 55531042086981) (lf 9076870068535266164902) (lf 3391829)) (node (lf 319523) (lf 5436448837) (lf 132507192058031) (lf 3342721))) (node (node (node (lf 11074084997) (lf 983075) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 66526963769431) (lf 1148555360443547838)) (node (node (lf 3422740499) (lf 1925315) (lf 3422740499) (lf 3422740499)) (lf 33538661785629) (lf 140202833862871) (lf 3326251)) (node (node (lf 10478020865789331144716) (lf 16912449643) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1630279) (lf 57731139051561) (lf 3408225)) (node (lf 88255274414894044026257412) (lf 5302181903) (lf 1085498367919587536) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 876584) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 15101272265) (lf 3187075)) (node (node (lf 10537312403) (lf 131954818023496) (lf 10537312403) (lf 10537312403)) (lf 69823216672815) (lf 1013431976446263456) (lf 3506487)) (node (lf 7010483411371519295630) (lf 1035945575395639430) (lf 1007723) (lf 3178861)) (node (lf 1035923583015338118) (lf 123709085524113) (lf 2007251) (lf 10469965852))) (node (node (node (lf 13490069641) (lf 1925172) (lf 13490069641) (lf 13490069641)) (lf 3691405331) (lf 16980336853) (lf 3244303)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (lf 1450145) (lf 9003056068993060733092) (lf 3162439)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 139104396091565) (lf 3506553)) (node (lf 10994736881380318609442) (lf 1744981) (lf 17114783959) (lf 131951999451166)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 122609976533143) (lf 68727732019261)) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (lf 4228358203) (lf 53332690001999) (lf 3326245)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 97926681115943859833552900) (lf 66527500755045) (lf 3359063)) (node (lf 1368227) (lf 1712333) (lf 1144045712696983726) (lf 9664004112))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 66526426865737) (lf 8523849849)) (node (node (lf 12013723795) (lf 1597560) (lf 12013723795) (lf 12013723795)) (lf 12685107357) (lf 122610245099679) (lf 3211569)) (node (node (lf 6936696433977169445004) (lf 16107110512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 47833655336967) (lf 66527500509225) (lf 3162467)) (node (lf 30239724216359) (lf 53331750412361) (lf 1085498367650955440) (lf 10469425180))) (node (node (node (lf 1122313) (lf 16912449576) (lf 1122313) (lf 1122313)) (lf 11216124826914795126800) (lf 8255168603) (lf 3260675)) (node (node (lf 14295408773) (lf 117661971955796) (lf 14295408773) (lf 14295408773)) (lf 12819325087) (lf 15504023779) (lf 3244349)) (node (lf 8191210140627843072142) (lf 40136939708425) (lf 2056427) (lf 3285391)) (node (lf 26940786663433) (lf 1728595) (lf 2023635) (lf 10940039198))) (node (node (node (lf 9887797121270329483268) (lf 17046683700) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834773) (lf 16980386005) (lf 3277077)) (node (node (lf 118208171532423) (lf 14362280022) (lf 118208171532423) (lf 118208171532423)) (lf 581699) (lf 57731273252903) (lf 3375433)) (node (lf 15100813471) (lf 876621) (lf 139104127393965) (lf 3277179)) (node (lf 1925293) (lf 1531270608053633044) (lf 2056315) (lf 327715)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 9076770979996205891734) (lf 2089087)) (node (node (lf 82209907429036952849072140) (lf 14362894422) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8254906427) (lf 52232909938719) (lf 3408169)) (node (node (lf 120409073901723) (lf 131956831289446) (lf 120409073901723) (lf 120409073901723)) (lf 125908377215173) (lf 62129454243881) (lf 3178841)) (node (lf 29140078370853) (lf 1941709) (lf 7584194609) (lf 123154966773776))) (node (node (node (lf 4764803079) (lf 548904) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 119311441764553) (lf 8523817057)) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (lf 16980091053) (lf 1144037465621479582) (lf 3391797)) (node (node (lf 34636831121431) (lf 17046683768) (lf 34636831121431) (lf 34636831121431)) (lf 98530627489893313900199942) (lf 132506789388489) (lf 3391845)) (node (lf 56627600613383) (lf 101553310987325458780586000) (lf 1007667) (lf 116558702215196))) (node (node (node (lf 40134926016521) (lf 1597492) (lf 40134926016521) (lf 40134926016521)) (lf 11879686289) (lf 1794259) (lf 3416479)) (node (node (lf 47832446984211) (lf 14227955796) (lf 47832446984211) (lf 47832446984211)) (lf 17114325151) (lf 59930162274341) (lf 3277119)) (node (lf 53328528793629) (lf 99135754527527676485861384) (lf 68726792429613) (lf 3359091)) (node (lf 10920940892388331929608) (lf 6107619411) (lf 2056371) (lf 13087522846))) (node (node (node (lf 112710479126669) (lf 14227767350) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125460) (lf 16980385949) (lf 3277083)) (node (node (lf 1319061) (lf 126458870415456) (lf 1319061) (lf 1319061)) (lf 1630403) (lf 13208364209916567371814) (lf 3162443)) (node (lf 1319069) (lf 12175328519692063703106) (lf 69826572574823) (lf 3391869)) (node (lf 1925307) (lf 1761367) (lf 8523833435) (lf 442403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302302c54f0c09 0x101a4a1c439086a 0x101a4a2c335085a 0x23624a3c33b092e) (w 0x23aa4a4c8d7085e 0x25264a484350856 0x4da4a5c3d90811 0x80210fc21d043e)) (q (w 0x1cfa16cc2d905ba 0x1e2438b494d8f02 0x25463c486c8929f 0x13ca3bfc7810efd) (w 0xa2a276c4ed0b9a 0x6b40f782cf036e 0x193c32a868d0d52 0x13ce005864d0ca6))) (q (q (w 0x254e2eb85dd0c55 0xa324aac5c50811 0x2566072895784ce 0x256e1ec842907e5) (w 0x257607985ef0839 0x7a3c3c7890f0d 0x1082076c0ed01e2 0x21a2078c41b0bae)) (q (w 0x106e43888750ace 0x238c473856711b5 0xb5c16d82008843 0x257e26984fc85af) (w 0x1c5e38b87890e19 0x25860c481750fcd 0x171a4b1c2df029d 0x1b023afc6650ebe)))) (q (q (q (w 0x111c47546c18ed6 0x113c461476b918a 0x1523b5c76b088a 0xb7c3174055868a) (w 0x259e4a886bc92cb 0x170427249698516 0x25b63c0870e92d7 0x159c274496f8e5e)) (q (w 0x25ce1a1850c92e3 0x107a398c7330e61 0x12c420e49758686 0x258e0ba896292ef) (w 0x242a4b7c96f0991 0x18724bcc8d5089e 0x113443f497b8c0e 0x145c47e497d90fa))) (q (q (w 0x19e633c80e892ff 0x23a24c0c16d029d 0x260e40888e105b2 0x1f0a4c2c6c90515) (w 0xa024c3c7bd089e 0x177c30e498984ce 0x198434045df8ba2 0x1a062f488628cc3)) (q (w 0xdfc356872b0e0d 0xd1400f498b83de 0x263e2c885b0931b 0x1abe0f7865d0d5d) (w 0x1da24b4c9691311 0x25a24c8c6bf0f02 0xb7c0ab496984ce 0x26562e184e49327))))) (q (q (q (q (w 0xdba4aec4bb12b9 0x1afa4cbc36d072a 0x22dc00f46bf8f02 0x1ccc36248b79062) (w 0x266e14089998e26 0x1d74388499d87ea 0x267e27283f50e82 0x268614185c507ed)) (q (w 0x219a389c7330e25 0xbfc4c649a38312 0x26960c488ea931b 0x1d124d3c4b101e1) (w 0x140439e89a98f12 0x1ab635681ee9357 0x26b60bb84b3099d 0x264e0bd84b31325))) (q (q (w 0x1f7e3eb87df003d 0x26be07980f501de 0x205444f80ed0fc9 0x1b043c140ed935e) (w 0x1e0e03781088d83 0x9fa4d8c31f09dd 0x181c31549b38b8a 0x26de3b28652936b)) (q (w 0x15e24dcc00b0d52 0x15e627484ef0442 0xdfc00589b70e05 0x26ee133827c936f) (w 0x101a4dec7650e05 0x15cc27449bf8932 0x270e133828a9383 0xaee15d82c30401)))) (q (q (q (w 0x1382161c65d0cb5 0x1c3c39f83f10b82 0x1ccc38d465b8cbe 0x76a32fc6cf0cbb) (w 0x31c1f9470f834a 0x69429784e48e37 0x27161ec84068e7f 0x86e2db821b0b5d)) (q (w 0x80211ec23d0391 0x197c14749c78c1e 0x1bf639986fc8cbf 0x2a4e4c30907e1) (w 0x2612329c6550ca6 0x1c5c4df46558cca 0xfca4c2c3d907e6 0x15ea4e5c2810b8a))) (q (q (w 0x15ee2d885b70732 0x21a24e6c11702a5 0x21f24e7c8610612 0x1a8a4e8c8850612) (w 0x198c36846a38cc6 0x198e33186c68da3 0x7ba363c9b903dd 0x170c14546a98d52)) (q (w 0x1c0e381837e9373 0x1a7a3adc75d0eb5 0x1d7437d49d3929a 0x193c326800a8df7) (w 0x193e3ae86a08c9b 0x271a350c65f0815 0xc141f849c78aae 0x275e303862c93ab)))))) (q (q (q (q (q (w 0xa3a11ec1970479 0x14bc0ee49d984ce 0x1b2414749db834a 0x31c4c246658cca) (w 0x26163c4869c8d93 0x9fa149c6d10525 0x1a8c0ed49dd92ce 0x27861f283fc93bf)) (q (w 0xe662db83990b61 0x278e27e85bb0c4d 0x8024f2c3cd0b69 0x12a420c49e78b26) (w 0xfb420f49e987d6 0x252c38b83f293d7 0xadc15e82008e2f 0x27b6259862e856f))) (q (q (w 0x14024f7c30509e1 0xacc4d049f18b82 0x156430e49a1818e 0x1d263ae874893e7) (w 0x1d124fac4b1099d 0x1b0c4d04745930a 0x26641fb49858e22 0x1d063ae87409343)) (q (w 0x1d9a3aec9f10815 0x27e620689f7929e 0x24d24fdc1170549 0x148c46449fd8c6e) (w 0x13c0e449ff8a6e 0x159c30e4a018486 0x281630e89309407 0x281e47a8335119d)))) (q (q (q (w 0x234a504c63711cd 0x18dc4494a0b8c6e 0x1432507c891141b 0x18e449f4a118096) (w 0x18e631c893c9427 0x18b2506c2d91419 0x28562f685110bb6 0x16da50bc5f10a21)) (q (w 0x2a50cc53f079a 0x17b428442c38586 0x287625780f09437 0xd7a50fc5f10a19) (w 0x14b44894a2180be 0x18f44a04a238a66 0x289e31b8930944b 0x3943f74a29926a))) (q (q (w 0x134c27f4a2b911a 0x28be2698500945b 0x271c3164a31866a 0x1ea412a89389467) (w 0xf3429e836e946b 0x28e6214894a946f 0x10ac51dc3d907e5 0x28fe31b8834947b)) (q (w 0x21da520c64310e1 0xae41004a438c6e 0x18dc43a4a45857e 0x4fc0a2812a948f) (w 0x1c5e1ec8716827f 0x1a12524c30506cd 0xd1c51b46858dc6 0x18bc2c889c6946f))))) (q (q (q (q (w 0x26f43734a4b8c66 0x233a4dec31506fe 0x2242526c5370a66 0x13c2527c7f301ca) (w 0xb843174a518bb6 0x2892529c9c70402 0x174c3194a258c86 0x39444346318c62)) (q (w 0xc2448b46338fd6 0x65c5004a5591a6 0x7360cb81cc9403 0x165a0e5c1970395) (w 0xbfc1a745978aa6 0x16562a98594869f 0xd2a1a6c2ff0699 0xbf4196434b85fe))) (q (q (w 0xca617e8328865b 0x722195c2fd0655 0x65c0e741c9832e 0x6c60ca81b0839f) (w 0x15920d9c1950365 0x15242b145658a92 0x15862a485608ac7 0x9c20e2c18f0389)) (q (w 0xbd418b42718322 0xc5617a8314862f 0xd0219fc2f7067d 0x152c2c442f785ee) (w 0xc4e17a83128683 0x161a2c4c54b0b15 0x153426a45878a96 0x6b60c681ac89ab)))) (q (q (q (w 0x26c20d7c18d035d 0x1464518458b8bd6 0x26c64458a0c8a33 0x2a279c18d09e5) (w 0x194400546598cb2 0x2e32b800a8ca3 0x7ba058c6730161 0x1a9c0f746578d4a)) (q (w 0x7be35581ee8ce7 0x8ea10bc6b1042d 0x1ae4138423b8d66 0x9c635d82708d4b) (w 0xdfa151c6d30545 0x1c041bf46a78dfe 0x1ac6382837e8d57 0xdfa359c70706fd))) (q (q (w 0x1c8422d437f8e12 0x1aee391845a8d73 0x135222dc72508b5 0x1ce426a46d38e76) (w 0x135639b84d48dff 0x171a380c7610b8d 0x1ddc30245c78ec6 0x1c1e3bd86048e0b)) (q (w 0x2c2302c7790c09 0x1e2415140b18f12 0x1ae63c486b88547 0x1c0235dc7810d75) (w 0x1ccc22d47018f02 0x1a0e371868288b7 0x85a338c6e30ce1 0x1b8c11d42178dc6))))))) (q (q (q (q (q (q (w 0x1b8e3b986ee8477 0x1a9a32bc7730cad 0x1dcc26a46a78ee6 0x1a3e3ba868e89ab) (w 0x19ca328c7750ca1 0x1dd435546738eea 0x1a463b286908d57 0x1bca373c7650dcd)) (q (w 0x1d5c34946ef8eca 0x1ba63ab86e88d27 0x7ba005c7570015 0x1d5c35841ef8eae) (w 0x1bae39586ea8d63 0x1aca32cc72b0cb1 0x1b8434b46b38e56 0x1a6e370869a8d2f))) (q (q (w 0x7a36cc6e10db1 0xc0400f46e1915e 0xbf617e801e8603 0x7a379c805003d) (w 0xbcc00f4709915a 0xbfe17f801e85e7 0x7a181c303003d 0xe1c00f43818702)) (q (w 0x1c86420801e870f 0x7a391c8a7003d 0x226c00f4725912e 0x1cce45d801e8e57) (w 0x7a39bc8bf003d 0x227c00f47399166 0x1d5e43d801e8e77 0x7a3b0c8a9003d)))) (q (q (q (w 0x217c00f47639146 0x1dce3ce801e8ecb 0xe2a00fc7bb003d 0x20241c5401d803a) (w 0x4e009838a8eeb 0x1dd200cc0190715 0x20a4370438b9052 0x1bce0c586f28dc3)) (q (w 0xbca384c8270e11 0x66c18142f3900e 0x1b4e0c986d28607 0x135237fc1930dfd) (w 0x1fe439044d58326 0x1c8e40e87228e43 0x1caa392c80d0e49 0x20d4399472b9022))) (q (q (w 0x1cde41c87368e67 0x1cea39cc82d0e71 0x20043ab473b902a 0x1d8641087608eaf) (w 0x1d923b1c8190ec5 0x1e543b947658ffa 0x7e3d8801e8ee7 0x26c2364c4270d91)) (q (w 0x67c36347759002 0xb240dd80bd0052 0xa3c13f827d059a 0x1b44072826712b2) (w 0x265413e47778cc6 0x1a451b4779834a 0x14dc29688c68ef7 0x14fc18f83708f03))))) (q (q (q (q (w 0x25343bc4789879a 0x7445b47798d7e 0x1e5649680130032 0x14fc1e6832306e1) (w 0x1eee368828c8f3b 0x20162b483c70b5d 0x2302404c4ab0031 0x262a420c42b0862)) (q (w 0x13942a482090722 0xcd4435485f89c6 0x14c4463487b90c2 0x14ac46048978a4e) (w 0x10ac4a5489b91b6 0x145c293891e913f 0x245c29588d29147 0x9ac08680b0914f))) (q (q (w 0x99c4ee89588163 0x22b637283129153 0x22be1ee83db136d 0x1b1a459c63b127d) (w 0x18ba0dcc1b9037e 0x96410048bb8c0e 0x177420f425984be 0x22fe0de8a2c84bf)) (q (w 0x26560c7818d03b5 0x1e863f481790f41 0x26c63cd81830f6d 0xa324dbc3430a21) (w 0x193c3b649dd84de 0x14cc2948914941b 0x28de2f788ba9463 0x1f7644982df0fb9)))) (q (q (q (w 0x28da52bc4b50f29 0x22252cc4bb05be 0x6f42804089873a 0x296e0dd828e873b) (w 0x24d400980190e6d 0x297e16f82f094bb 0x6340c984e31035 0xb540f786de94c3)) (q (w 0x17bc31a41ef852e 0x29962b7897a94c7 0x5c452f4a6785b2 0x1a9c3a7856294d3) (w 0x195c35a4a6b8a92 0xac27346b584ae 0x29be165828a94db 0x29c62f883430831))) (q (q (w 0x29ba539c2090ac5 0xb0c3764a6f84da 0x29d617a802b0626 0x29de1f2843f0839) (w 0xa4253cc54d09c5 0xa2a53dc22b0452 0x6340ee4a7d8456 0xc3c32d4a7f831e)) (q (w 0x5e452f4a818aba 0x2a0e021850082f3 0x2a1611682291459 0x17d427187410ed9) (w 0x1045414a8789a6 0x250425d87f29507 0x2a2e163828a9513 0x249429e8343143d)))))) (q (q (q (q (q (w 0x16da50fc93b11aa 0x134c2704a8d8b1a 0x29b60d38a6c951f 0x152453986af0ea5) (w 0x2a462c686308d5f 0x14f4549c3430a0d 0x13442714a958b1a 0x29e62a48a78952f)) (q (w 0x77254cc03905f9 0x643914a9b8052 0x25d254ec013003a 0x143a54fc3e5087e) (w 0x2a62550c5ef0b1a 0x2a244b24a99832a 0x24ea4b2c9410fe6 0x12323d5c7ab04c6))) (q (q (w 0x1db2551c3fd0736 0xbfa552c5f50e92 0x9841784aa7803a 0x5c616f81711496) (w 0x1cea554c0130e45 0x23cc00e80130032 0x108c2f085069557 0x2ab629e83430b1a)) (q (w 0x141c50085db0c69 0x17c42c68aa1155a 0xf942114a018686 0x4a609486b89543) (w 0x1e52556c3db07e1 0x292a557c48708e6 0x1d140ef4ab185b2 0x138c2dd86189567)))) (q (q (q (w 0x25341048205040e 0xb645194ab58efe 0xd6a519c26104b6 0x274c0ee4ab7861a) (w 0x274e26981bd09ca 0x1062500c53d1401 0x18243ca4ab992a6 0x22fc1d685009577)) (q (w 0x2af60de84d30a36 0x2afe29e858d0731 0x252560c58d1466 0xd0c1b74ac3802a) (w 0xf143ca4ac58a7a 0x2b26305861c958f 0xcaa54cc0191531 0x2b2e1fe839b0026))) (q (q (w 0x1d32566c5db0a11 0x2b461458acf8da2 0x297232ac6550d39 0x2aa252ec935003a) (w 0x1402554c9110032 0x146c26981bd1566 0x98412d82009567 0x2a9e1a28aa695a7)) (q (w 0x24a400e80190e71 0x13861c784e095ab 0x2b5e4cb832d06d9 0x143428382450391) (w 0x2b661258ab2848b 0xc61b7803106cd 0x165256dc32d06cd 0xe7c4bd4add848e))))) (q (q (q (q (w 0x3c406d829095bf 0x27ce15389f295c3 0xda2571c3ed0601 0x1644316432d865a) (w 0x97404780a495cb 0x1644171862c814b 0x2b9e0e1828e84bb 0x13f61d483a509f9)) (q (w 0x141a574c4b50831 0x2a52575c58d0a7a 0x190c4294a958bde 0x2bbe38983f695db) (w 0x2bc62f6858d1465 0xd32579c30906b5 0x3cc4bb4af58096 0x1245084977888a))) (q (q (w 0x28462b485b88093 0x214a57bc64510ad 0x53a57cc84b0a4e 0x1a4180408f811e) (w 0x2bee072889e829f 0x2bf642185211099 0xc5257fc64510a9 0x18ba580c64d0dca)) (q (w 0x27c44a24b038922 0x2c16298885293e3 0x107a583c4d709d5 0x1bdc1ae4b0987ca) (w 0x2c361e685b89617 0x2c3e219830907f1 0x1456269851509c5 0x110c588c3cd099d)))) (q (q (q (w 0x115622a83f29627 0x2c560c781910515 0x9fa58bc9510ecd 0x2c6638d89999332) (w 0x2c7621a8b1b818e 0x55a58fc5910c61 0x1392590c6310492 0x16343154b238a5a)) (q (w 0x11044ae4b258bda 0x17c45494b2787ca 0x7400982f29527 0x2cae2f8841e9653) (w 0xbec17a81a51645 0xd0c26b82449647 0x8840d84b2d8be2 0x2294591883e965f))) (q (q (w 0x25d62f889749647 0x18c2598c31f07f9 0xc456d4b338966 0x2cd615f861c95b7) (w 0xa3259bc5e70c0e 0x15d459b4b39858e 0x1c763dd871c966f 0x1d7a3ddc9df0e85)) (q (w 0x2cee17d82f90bee 0x1e0a59ec6630e85 0x1af413f478382e6 0x268413f4b3f8ebe) (w 0x268617a82f9018e 0x10725a0c39b07f9 0x13aa5a1c41900a2 0x13c20f4b458ace)))))))) (q (q (q (q (q (q (q (w 0x18ac56e862e809f 0x2cc62f58b3095bb 0x1ee25a3c2b304fd 0xa9c1608267163a) (w 0x17d25a4c2f910ba 0x6140534b4b8a6e 0x2d3e1a3836c969b 0x4225a8c26704fd)) (q (w 0x12bc5894b5381b2 0x190c31b88b1117a 0x2d5e29685f496ab 0x2b22594c0191651) (w 0x22ac5944ac98ace 0x1e76036879c9653 0x22e25acc0bb0211 0x10ac2fa4b5b8c86))) (q (q (w 0xfa61f48b3096bb 0x2c8c501c5e71405 0x6b434987049647 0x1429385330c7a) (w 0x1d04591400586f6 0xbd417c83f50e22 0x11fc3dc437b9132 0x2cec1bd4693818e)) (q (w 0xbe434983f50e1a 0x226442e826705ea 0x26641fa437b90f2 0x1c1617a82f90d27) (w 0x1c1406382c10f71 0x21e4133837b054e 0x2ca21bdc89910ba 0x31c3dc847d08da)))) (q (q (q (w 0x1c3430a875e8e23 0x22e438883f50e0a 0xbec17a82f906f6 0x226442e887904ce) (w 0x22c423f8b5a86f7 0x142fa471186f6 0x198c3af87691312 0x25b415982a9055e)) (q (w 0xfd438287150e1a 0xbec17a82f9018e 0x1c443dc400584ce 0x22641bd88b1000a) (w 0x133a002c85d10f2 0x11d4594437b8312 0x16002870588d2 0x22e43dc82b31341))) (q (q (w 0x22e2388c47b08fa 0x227421b889516aa 0x1c1444c81890856 0x1ee42358b288f73) (w 0x99c38288990e22 0x1c46168828c8e0b 0x143a3dcc06d06d1 0x1244ac5f10686)) (q (w 0x1643c885d0e0a 0x22d2382c3eb1685 0xfb44ba4005800a 0x268603f80a89333) (w 0x11bc5944b238796 0x1a40844b298902 0x191459488b89677 0x2ca645a80051142))))) (q (q (q (q (w 0x280c4528b57107d 0x10d41f8896d0ed2 0xbd417c8b291132 0x22f430386491162) (w 0x228432288b90c7e 0x22e45a488b5000a 0x1445088790c8a 0x165948899116a)) (q (w 0x13a241fc3eb0839 0x2cbc27448798bc2 0xf341b8489989de 0xfa606883e8914b) (w 0x2534458c7690be9 0x2ca62be89d6917b 0x2912597c4af0c55 0x159c50185b104b6))) (q (q (w 0x2d564aa828e9693 0x64009801d0e55 0xd245714b5b91c2 0x2b8e2f880f1083a) (w 0x2d7e06780d30e55 0xd9c1b8804b069d 0x2d8e2f6850696c3 0x142428585f10695)) (q (w 0x2a7e2f88a9e96cb 0x2d9e2c685ed0a1d 0x2da616582cf1315 0xb0a5b5c0390361) (w 0x625b6c0c10192 0x14c448f4b6f8786 0x25541464b718a42 0x24a40098ad496e7)))) (q (q (q (w 0x17bc1f58ae895ab 0x176c160861c95d3 0x296c0d64b758b9a 0x1aa432c869101ce) (w 0x9242ca41ad8d5a 0xa3c022840a96ef 0x1dc43b386d1129e 0xe9417b4b7981ce)) (q (w 0x1b3c32e8a3896f7 0x103251cc95901ca 0xcd42804b7d865e 0x20ba5bfc193031e) (w 0xc242724b818c6e 0x2e160c9818d1707 0x29825c3c63f106d 0x18fc40b4a618ab2))) (q (q (w 0x2e2e24886309713 0x207a5c6c3cd0b65 0x63c1978343145e 0x2e462f88244971f) (w 0x202c40f8b2d1035 0x1fdc29b85230a5a 0x2c5c1474b2d8a26 0x6440c785f51727)) (q (w 0x6400e86f2972b 0x10fc5984b978026 0x17b44eb4b9987ca 0x2e2a5cec58d1737) (w 0xf643804b9f8afa 0x18ba5d0c1930322 0x36c2114ba38bda 0x2e9e321882a974b)))))) (q (q (q (q (q (w 0x17d25d4c58d0af5 0xacc3d74bab941a 0x64405d80d50506 0xc4a141c7fb031a) (w 0xc27284e30aba 0x20ba5d6c193031a 0x2eb43fb8baf8a5a 0xa0406686770dd2)) (q (w 0x2400181910566 0x1afc4a687fb031a 0x1134598881b04fa 0x1fec0c681911016) (w 0xe40786bf0506 0x26163824b05e1 0x1b443518b15132a 0x10c429b85f50ee2))) (q (q (w 0x1ffc0bf882f0fee 0x9f415382b30f5e 0xf5c35f818d0006 0x6440c987fb0e02) (w 0xa0e29b87f68007 0x64433bc61504f9 0x1afc00187fb031a 0x1ba61e689ac8007)) (q (w 0x10c441b88171016 0x17d431b8645084a 0x35c01781088e03 0x162c274856b0362) (w 0x113426b85eb063e 0x14b4405881f1036 0x1c0428985370a46 0x1fdc41786431056)))) (q (q (q (w 0x39406d87d502ea 0x6440c787ff051e 0xc3b486cb101e 0x1c0614787fe8007) (w 0x205c5d6c44f0dd1 0x2e9c31b8645106e 0x20bc14780e50faa 0x202a5d8c191031e)) (q (w 0x2c0c20342838506 0x1b7c18386b10662 0xb5440f83f10bda 0x17e42fd8b7f106e) (w 0x2e844a789a90bee 0x17d43b4876712da 0x3945d8880b0506 0x10ac58a828f058e))) (q (q (w 0x79c0c8818f105e 0xf64411880303d6 0x19dc5d041e78006 0x6440f386cb0d7e) (w 0x1ffc00187fb031a 0x135c4ea84e88007 0x20ac40f85e70ace 0x14b429985231036)) (q (w 0xb1c58a41e78a26 0x1ebc0bf82f10ffe 0xa0412582a7018e 0x1a8c331899504fa) (w 0x6340f38b5d0ee2 0x254421580031066 0x1fdc1ec87fb0322 0x79c3fb41eb905e))))) (q (q (q (q (w 0x20cc0f587670bea 0x20bc21583d90006 0x20ac501881a83cf 0xa9c3fb85330a5a) (w 0x6340c8827d0bea 0x1da42fb81eb8ff6 0x1c344b686630ebe 0x20bc21581e70e2a)) (q (w 0xc41981930322 0x11fc3d741e787b2 0x6340c88281018e 0x198c3a642838ff6) (w 0x10bc23b88168cef 0x193c3b686b18bea 0x79c40780031066 0x1da43584803905e))) (q (q (w 0xbc4153827d0d7e 0x20cc0c6819102ea 0x20bc0f3880f0006 0x1ac612582c70ff6) (w 0x200c35889950fed 0xa3c07287d5162a 0x2912358c191031e 0x2d2450188038b22)) (q (w 0x192441b882b0c0e 0x208e412818b0c7e 0x11dc40b86b10a26 0xc41981e7101e) (w 0x2ebc4ca46b1905e 0xa9c17887f70496 0x644351866304fa 0x27560ba87fb031a)))) (q (q (q (w 0x20ac40f8b9d106d 0x17d429385170c7e 0x1ac440d89d50ee2 0x20cc23b8817085e) (w 0x20bc0f3880f0006 0x3943ea8b15058e 0x1ac60c8818f051e 0x145c16c8b9d103d)) (q (w 0x208c4bd881b0ade 0x192428988371056 0x205c21785f50c7e 0x1d9c13e82a708ee) (w 0x1ac436589510d7e 0x634412818b0322 0x20cc0f3880f0bd2 0x1ffc3fd882f0006))) (q (q (w 0x29fc5068b568007 0x15c02587f7165a 0xc409841f0212 0x2cb45ca404b905e) (w 0x12c06d80f50ffe 0x12e41780031026 0x12c21a847f102d 0x2ec06387af02fe)) (q (w 0x20bc0c681910502 0x206c2e785c90ff6 0x12e2f4880f0bce 0x2e120f3c825172d) (w 0x20ba358c82f0a56 0x2a545c349d58bea 0x149c28b882b103e 0xc409843513aa))))))) (q (q (q (q (q (q (w 0x36c38049d5905e 0x6440c789750e03 0x2c0e2e780031026 0x145c2728b8f1491) (w 0x6341e68b03103e 0x20bc00188130326 0x12a41e181e69493 0x2e3c182841906ce)) (q (w 0x2924415852709ca 0x1ac440589d5102e 0x25444d487410ed2 0x12c35e86c30d7e) (w 0xc4098193031a 0x173c2e685c9105e 0x17a440785e71036 0xc8c036836c8b9b))) (q (q (w 0x2666077899893ab 0x25d44cb83eb0031 0x266437980f50092 0x17c426b834313aa) (w 0x1260018813104a 0x1bce0c8818f0e01 0x79a380c649105d 0x292623589d588f6)) (q (w 0x203a380c701102e 0x20aa141c4770506 0x12440547018e02 0x20bc29685371036) (w 0x20dc1758b9c8093 0x205c02b863f0212 0x1afc327828303ba 0x6340c786cb0d9a)))) (q (q (q (w 0xa0c5c4482b905e 0x15c53f869f0d7e 0xb443ea81750212 0x2c541638b9d106e) (w 0x25da415c82f1056 0x205c3af87d507ae 0x20dc31f862105a2 0x25a435e82c7173a)) (q (w 0x12441580bb0502 0x64c0c68191031e 0x20bc3ff87010ff6 0x1fdc00188130be2) (w 0x20dc2f789d68093 0x26a427f857d0c46 0xa044b486bd058e 0x64c0c68191031e))) (q (q (w 0x18863fd80031026 0x79c415c56d12f5 0x28dc2c884b5148a 0x204c412818b13ae) (w 0x188c27f4b038006 0x15c53f869d1352 0xb443ea81750212 0x20bc2918193031e)) (q (w 0x20dc2f78b028fab 0xc40982c70faa 0x20bc29186210176 0x208c53085b08c43) (w 0x13fc40b824b0afa 0x193c3a48283132a 0x1b2c36686bf129a 0x1fdc29186211386))))) (q (q (q (q (w 0x63c3ff8049103e 0x17343fd882f0326 0x299c58140498e02 0x62c31f88370bde) (w 0x20bc0018813104a 0x63c1418816831f 0x1b2c35f827d054e 0x173438080490de6)) (q (w 0x1263fd818d0322 0x2534331876903d5 0x181c40d86b10e86 0x20bc31f88371046) (w 0x203c2228817084a 0x124223880b0882 0xca2024c0031026 0x5fc17840398072))) (q (q (w 0x7ae22389748327 0x17745018a610c39 0x9f4025841d054e 0x1b44331894d0de6) (w 0x6340c887710ed2 0x144c3fd80031026 0x63a025c7010092 0x20dc2f48ab1057e)) (q (w 0x17d421a863f101e 0x20bc412818b0096 0x12e38080490a26 0x204c02585ef170d) (w 0x12e40b882f0006 0x2b240bf8ad305e1 0xa9c40d87af0bce 0x9f435882c7018e)))) (q (q (q (w 0x198c4a68b150502 0x17d43b887690da2 0x634412818b0322 0x12428987fb105e) (w 0x110440784250e02 0x204c02584471016 0x1afc458404b8006 0x64406382810507)) (q (w 0x6363fd882f031a 0x133a025c04b0ffd 0x12a0c8c18707a6 0x16444eb404b9492) (w 0x62c15f8a4505b2 0x204c2f78701104a 0x10d40c6418b8006 0x62c0c785e9101e))) (q (q (w 0x12d40f384870f5e 0xc409863f106e 0x1c040248513105e 0x2752024c8330096) (w 0x12c02488170952 0x12600188131066 0x16341a6404b9702 0x183457487050c56)) (q (w 0x2c4c26783c703ce 0x205c2578189088a 0x17bc024882f0c8a 0xc409804b106e) (w 0xe4178049174e 0x1b4a024c2fb0dfd 0xbec26a404b85f6 0x63622683e88317)))))) (q (q (q (q (q (w 0x1e220c7c4471331 0x113c3bd41e78892 0xf4e28b8a2e85f7 0x5e21f4c5171459) (w 0x179c564417984c6 0x1736227879c89ab 0x2a1a058c0bd0161 0x17b456046218a2e)) (q (w 0x1b4e28d89d28d63 0x142e28585d50a1d 0x1ac2287c51b117d 0x14b448646b1870a) (w 0x2cc4f546f38a46 0x16c45783f08dff 0xd641ad83b9076e 0x13921dcc0030192))) (q (q (w 0x2a62380c4d3034a 0x27fc57e477b803a 0x145c45e87008f13 0x1da44b689c88f3b) (w 0x1b1a3d7c52b0bea 0x8ac14b80ad1506 0xa3c0ed828104fa 0x1b4435186631386)) (q (w 0x1b1e00181bd04ce 0x1b1c0ed820704f9 0x6f413386a30cc6 0x8dc32a81da8d8f) (w 0x143c0de851b150a 0x2a0c05686588cab 0xa04272828f0056 0x1a7435f894d12a2)))) (q (q (q (w 0x134c00282670d3e 0xc0de851b034a 0x1b1c01182808fab 0x1b1e00282670cc6) (w 0xc4c2fd83dd0b8d 0xe442ce8a730cb2 0x138c42f802506ae 0xfc363874309ca)) (q (w 0x1d3c3ea81dd03b6 0x1435686570dd6 0x6f428d8501157a 0x694133865509a6) (w 0x1956001850f0a96 0xf8e30183e30b8d 0x17f418988af0b8d 0xe443818a6b0dce))) (q (q (w 0xf6c45643138006 0x180c1f185c70c9a 0x167410486550626 0x139427183570722) (w 0x2af400286c70e86 0xfc0ed850f0a96 0x6f428d850103ba 0xa02189c00309a6)) (q (w 0xc58043e38356 0x25444a78b548b3b 0x1f561cd80388dcf 0x1fde1408b3d09c9) (w 0xa6614b82990515 0x8ac3fdc9b909fd 0x18dc49d47ff845a 0x2462405ca251272))))) (q (q (q (q (w 0x2e8a407c8fd0c7e 0x244454e48138c0e 0x245c23f88fc902f 0x216240dc6430c92) (w 0x192449d481f8a5a 0x5400680d89047 0x20be39384a6904b 0xcd420548338d56)) (q (w 0x17bc1f58422906f 0x37c137828e90bf 0x22b6119858884df 0xc32686750195) (w 0x27141d3835c8197 0x8140d748bd8662 0x26563738766917f 0x266644f89f716b9))) (q (q (w 0x24b24dcc63714b9 0x24e24e2c93113fa 0x192449449d38c92 0x27ae323893c93ab) (w 0x225c489852b119d 0x274e32289d2912f 0x19144fbc63f1281 0x28be0b187a6944b)) (q (w 0x28162a886451409 0x2412524c6371215 0x18f44824a618c86 0x29ae31b890894cf) (w 0x29fe3c981630f59 0x29fc0af81610f21 0x14442a989e68f23 0x10e446149e78bda)))) (q (q (q (w 0x743b94a7f885e 0x1e963d280190026 0x2a1e06f80e70195 0x2aaa4f6c2df13d9) (w 0xd0c4f44a998956 0x19c19649e98be2 0x1bd417b4067801a 0x1274250898a865b)) (q (w 0xf240094a9d8006 0x1dde00187768793 0x19320dcc0030371 0xc005464d8006) (w 0x194600186508017 0xb0a457c003115d 0xc32942c38006 0x196600186588ca7))) (q (q (w 0x1aa2356c0030d59 0xc32b46a98006 0x19ce00186728caf 0x1ad24c5c0031315) (w 0xc53a46b58006 0x1abe00186ae94eb 0x2da20f7c00303dd 0xc5b64ac18006)) (q (w 0xe00181ac9593 0x23da0d6c45d0979 0x34c45b4afd8882 0x117425f4b01819e) (w 0x22e045814c9607 0x2c5647681a5108d 0x1c0427183910ac5 0x16ca596c1a509a6))))))))) (q (q (q (q (q (q (q (q (w 0x199a10cc2210432 0x643b142218c9a 0x2cf6481801d0026 0x13fa5a4c2c306fd) (w 0x1b444d4828f0b86 0x16e25b4c7710ece 0x122a5b6c3cd0ace 0xa025bfc61d0c12)) (q (w 0x200c4eb4b81834a 0x2e1621884069007 0x2e1e571834d01e1 0x1ac12c80790141) (w 0xcdc564804a80f3 0x194433c40a1866a 0x2e2605680ca8cf3 0x2e3e24b84930e05))) (q (q (w 0x2104461843711ad 0x2e5621b88cc9083 0x2fc5cbc3071691 0x10c451e83f1018a) (w 0x31619b833107b2 0x178e2ed85e30549 0x1da4331896d1395 0x14ec54949cb8ee2)) (q (w 0x10dc21588cd1556 0x15541c483850aa6 0x154c1e685ae9527 0x179c30e4ba18aa2) (w 0x2aaa5d1c5510aae 0xe42754ba7895e 0x6d4288403989d2 0x2e9e5d38934975f)))) (q (q (q (w 0x18725d8c53710a1 0x2ece2a885570bd2 0x14225dac6431261 0x6940f04bb78a72) (w 0x142402985069773 0x1c0c37782f69777 0x2d5c4ef8770977b 0x17d450681de93bf)) (q (w 0x2efe5d98930941b 0x2cf25e0c1bd1385 0x148c4284bc38c92 0x205c0d289ca978b) (w 0x2f1e1c483851746 0x7841af819d13dd 0x1dc43b786a30dfa 0x10e42aa85511696))) (q (q (w 0x27be496805f077a 0x13aa5e4c31f119a 0x15440fb8bcb96d6 0x6f44454bcd8aaa) (w 0x1dc435181df179f 0x17c21b8bd18bea 0x21445e6853f119a 0x23841c283890f4a)) (q (w 0x10dc5d581e0979b 0x14fc0ce88cd00be 0x23845e684e909e2 0x1e9442885550aa2) (w 0x133a5d5c3850712 0x10942188637174e 0x193c3b685f5174f 0x17c4f781e11206))))) (q (q (q (q (w 0x16b429f819d119a 0x154412584e909e2 0xe2413187a50aaa 0x2e9a4f7c92d070a) (w 0x2f2a5d3c389070a 0x17c5e88ba70b5a 0x2f2418f8903119a 0x2e8c4988bab13de)) (q (w 0x7dc12582ef05da 0x1e9442885550aa2 0x2f141c2838904c6 0x18b44fe42ef925a) (w 0x179c49885530aae 0xba449682ef0b92 0xbb45d18bb485df 0x24b448882ef1252))) (q (q (w 0x277c0d2886e85df 0x22405145ad8496 0x11e41a7804d0642 0xf3c037836f06e2) (w 0x7dc1328541030a 0xacc3bb408983f6 0xcbc1e9874d10de 0x15060de88ab0a8e)) (q (w 0x1b403480d10dc1 0x1d0a370c36907fa 0x21bc15987010eee 0x24c42a086e1060a) (w 0xf3423c87cb08ee 0x240c25987ed0112 0x10ac21788cd11c2 0x6f42d684250862)))) (q (q (q (w 0x175c2f788f31116 0x151c31686310b92 0x146c26c84f51156 0x154c174892d10a2) (w 0x77a044c2ef0aae 0x18fc49a4541837a 0xb2c10986548b5b 0x1afc1338bc104fa)) (q (w 0x138c34e89a912a2 0x134c0d2869f129a 0x1eec27145d78a36 0x1dde2eb81da8dc3) (w 0x76a3ddc5d71115 0x92c0d287bb179e 0x22449a88510a36 0x18b2044c86f05de))) (q (q (w 0xcbc28542ef8bda 0x14f4132450b836a 0xcb6161832c84cb 0x18fc4948ba11205) (w 0x2ec449a88cd0c7a 0x155c2fa82ef0a26 0x22448e82e90aa6 0x17c5dc47bb925a)) (q (w 0x14f429c88cd102e 0x27be1c483850a26 0x17c0ef850b06b9 0x2e841da88cd1762) (w 0x214443789ef0b5e 0x24a448182630f4a 0x24d4496863d0c7e 0x154c2ab824b05de)))))) (q (q (q (q (q (w 0xba42a88389070a 0x1dc43518089123a 0xe263dd876f0dfa 0x142e2758b6b09d1) (w 0x28a23d2c0df0811 0x154c2ab82ef08ee 0x24b4044891d05d2 0x240c217892c8f77)) (q (w 0x24b23ddc8f30f76 0x23cc3dd88e10856 0x2ecc4e247bb8712 0x154c2ab82ed05de) (w 0x2716044891d05d2 0x271447084371259 0x1eec1a188cd0712 0x23ca3ddc089123a))) (q (q (w 0x27be2f8892d0856 0x9941e780670391 0x10d454988cd1206 0x1444283892d086e) (w 0x23841c4842513de 0x22448e87bb138a 0xe140fd855303ee 0x9ec1fc40678aaa)) (q (w 0xf4c20282908113 0x82c10984e284cb 0x155c2f78b2e870b 0x6943bb43898aa6) (w 0x1bd23bbc51b037a 0x1c023ddc33f0586 0xcd44f849c58612 0x886110806293df)))) (q (q (q (w 0x1d7619e80e70eb9 0x23cc44581bd13dd 0x18b431885ef0922 0x2d624f8c5530aae) (w 0xf6444f83f301b6 0x27f607980f0913f 0x28a620f8af50211 0x2a4e466853f1221)) (q (w 0x27ba027c053009d 0x28b24f7c94f1352 0x9f23a2c70f0e8a 0x69413e4b2f92ce) (w 0x2e86026834c96b3 0x9fa597c1a5165d 0x9a413e4ba7854e 0x2ec60dc85009757))) (q (q (w 0x2ed60d3831109c9 0x6fe0df833d07a5 0x194a5dcc4a106fd 0x2d525e2c6a90376) (w 0x17bc3164b55837a 0xfca5e4c5530aae 0x10ac5e5c76912da 0x24b45e6cb5d07b2)) (q (w 0x16d41e68b94979f 0x18f43b489290bea 0x15442a9827f0d7e 0x21bc133892d00ce) (w 0x17242e78976972b 0xa9c178861d05ca 0x31c5e788f3172a 0x2384445847f0f96))))) (q (q (q (q (w 0x7fc0fd855708ee 0x21bc30f80670aa2 0x24b44818a270312 0xb7c4ac87ec83f7) (w 0x31c5e742e5858e 0x11fc23b87cb11c2 0x6f4072828e8f97 0xbbc259891d0fda)) (q (w 0x154c2ab82e50c62 0x23324bbc88b04ce 0x190c218892913ca 0x25dc4a887670bea) (w 0x24b403385510aa6 0x21bc42887cb1262 0x1f2e0fd89351206 0x24d43e5838911e5))) (q (q (w 0x23320fdc90303f6 0x14cc29b8929171a 0x24b403385510aa6 0x21440fd85131206) (w 0xe262d8892883f7 0x24b23e5c5bb09fd 0x279a2d6c1fb0b5a 0x7dc0da828916fa)) (q (w 0x10bc2aa81ff1052 0x29a0fbc92d03f6 0x7dc48e41ff80de 0x1b9c4aa828d037a) (w 0x7ec217849b01ca 0x253c3b886d1125a 0x39c32941f78ece 0x24b44ea81fa8513)))) (q (q (q (w 0x27c40d28a929053 0x16c4153891d04fa 0xb940ba8a5f05de 0x19c2a885530aae) (w 0x1dc433186d104ce 0x1fb43b389a9129e 0x21bc2fa885103ee 0x222c49681fb085e)) (q (w 0x18720fbc8290b5a 0x70c3ae42e58b92 0x8bc11b84fe8b5b 0x18fc5e48934845f) (w 0x9f23f6c1fb125a 0x23840d284350506 0x7ec5d18bb31222 0x222c1738267125a))) (q (q (w 0x7ec32287ed1262 0x24b443781f711e6 0x17c44db428390a2 0x154c0da81bd123a) (w 0xcbc1dc48298aaa 0x247446685110612 0x2f0448881b51052 0x17242f38bc71386)) (q (w 0x1fb45028931058e 0x1b444b686fd0c8a 0x17d43b887690ede 0x154c2ab84351116) (w 0x7ec45585550a8e 0xa0c15381f711e6 0x7720fbc92d10de 0xee60d284d30d8e))))))) (q (q (q (q (q (q (w 0x7dc4708645177d 0xa0c15381fb125a 0xc244b541f790a2 0xa0e026815083f7) (w 0xe222a3c0c90ca5 0x19c2a885530a66 0x214449681f70a26 0xfc02281de80cf)) (q (w 0x10c5c441f785ee 0x10ac1ec8999080e 0x145ae8767129e 0x15462ce83f08713) (w 0x1bb41bf83151559 0xa8615086b88aa7 0x1d7a2aac30f07e1 0x7b62a781ed0d4a))) (q (q (w 0x28b41e983ad0681 0x1d64539862103a2 0x26d22abca850ea6 0x7b2352c58d0bda) (w 0x1ca425341ed8a9a 0x9bc2a58b488d8f 0x9c2394c1bd0a1e 0x712138c5bf0542)) (q (w 0xa860ee81e10452 0x204a022c04503b9 0x78c0e247ed85be 0xa8445f81af03be) (w 0x1816302875e9027 0x196434c86951025 0x22fc0ee48138ca2 0xcb434a81bd0a82)))) (q (q (q (w 0x22fc0ef48298cb2 0x8dc16a485183ba 0x941ab859c90df 0x22ae00e87649117) (w 0x5c60b882bd1495 0x233600980191155 0x22ae5b780131155 0x238629e83cd06cd)) (q (w 0x1a439948f3889e 0x159c29f85b89207 0x167401681dc9223 0x222e4458335037a) (w 0x247618583311691 0x1d7a494c44f0f05 0x2f2c5ae492d8536 0x24d60118a9a9263))) (q (q (w 0x15362a7854d0ebd 0x1aa22a7c53d16cd 0x18dc497424d849a 0x2842ff875e92ab) (w 0xf641848307123a 0xc24409496b8182 0xeb42c348138056 0x18041458627037a)) (q (w 0x161e0f482cb04da 0x219c23d846b1199 0x14fc43d48cd80ce 0x25de27884ed09ae) (w 0x113c1e6853f06cd 0x42422789d0936f 0x18f453949d18312 0x15c15081e10c42))))) (q (q (q (q (w 0x1a8c215830f13a2 0x13643a98b5d0ee2 0x10ac1ec81a507e2 0x18445ae876912da) (w 0x1ef44db87cc93ab 0x279631e888508fe 0x31c197830512d6 0x281616087b693e3)) (q (w 0x25b413c89f107e1 0x1a6444489d50ed2 0x2b2406080c90ca2 0x253c20380430176) (w 0xf642158b5d0ece 0xa824f8c99901b6 0x2794513c357066a 0xcbc3b886a3060a))) (q (q (w 0x194434c89d5018e 0x2ec56480c10192 0x1d9c4a784070086 0x36c1ec842b16ba) (w 0x25b44f883f11332 0xf642158b5d0ed2 0x8824eac005179a 0x8440f089e5813e)) (q (w 0x189a108c005040e 0x84415a82cb0c02 0x2dec19683ad075e 0x27c600286530dae) (w 0x694189827d0f5e 0x9f2525c2670c22 0x1aa4046819f0422 0xcb45e082cf0596)))) (q (q (q (w 0x25ac18a8373071e 0x194c3378ac90dda 0x153400280c10192 0x161a4b5c3d904ce) (w 0x67c27945878c7a 0x25ac1f84a7384ce 0x275457d81671496 0x2b2432986f50d16)) (q (w 0x2f3406380c90182 0x198c35186d1000a 0x1da44b687710ce2 0x101c02187871352) (w 0x10ac5ae8767129e 0x2756466899907b2 0x1142525c1a514e5 0x6f408489f106a2))) (q (q (w 0x81c0f081db00ae 0x59c525827d056a 0x220c57d82670b0e 0x1d640bf868b0dae) (w 0x2b243e186530dea 0x2ec06380c90182 0x23344ea8901179a 0x141ff83ef0c22)) (q (w 0x198c35186d101b6 0x10c3c387710ce2 0x2d743b3894f080e 0x27564cc83d90856) (w 0x18dc4484a73948e 0x2a6e1ab83f09527 0x7840ed81bd13e2 0x18dc0b382b5040e)))))) (q (q (q (q (q (w 0x1b5c2c38a4b04fa 0x194c37a87590d16 0x2f3406380c91592 0x2a4c57d826701be) (w 0x10c4ea8a7312aa 0x25b44a78787080e 0x1b4435186630ce2 0x26643b887690ece)) (q (w 0x1421583d916ba 0x8cc2d045878c7e 0x2d8a119c24f03be 0x255629c858d09ae) (w 0xcc419a86b30091 0x2754359860493ab 0x14e45b346058662 0x206c3e249d59246))) (q (q (w 0x94c12786a89037 0x936128824c93e3 0x29ce47e847f0f89 0x66c26b82bb0f8d) (w 0x179c2b38a0309e2 0x14fc27642bb80ce 0x8cc3544a938ace 0x17ec301864b0aca)) (q (w 0x28418387030ebe 0xf64198835706a6 0x23f2119c279033e 0x26dc4414b6393a2) (w 0x1d9c4a78407065e 0x1da44b683f1060a 0x21f4446842b07b2 0x8b40ef805716c6)))) (q (q (q (w 0x16ec35481b909fe 0x36c32586190bfa 0x26a43bf87710d46 0xcb41c888890ca6) (w 0x25b41f8859d06e6 0x144cc80430ed2 0x2d743b3894f080e 0x1682116c3d90856)) (q (w 0x2d8e4f886a90b06 0x2244441847f0f6d 0x8b45bec64316cf 0x2ec0cf827b0466) (w 0x1db43ad87710d46 0x1d4c06480c10ca6 0x140218ac90f1e 0x1d9c4a7840707e2))) (q (q (w 0x2d743b4896d1332 0x31c444842b07b2 0x8b415581b89713 0x16741b9832d1112) (w 0x10c3b4896d07e2 0x253c20380051332 0xf642158b5d0ece 0xac410b4b8d8c96)) (q (w 0xe4c1c881db171a 0x194434c8a270b3a 0x101c02187710d46 0x144cc8767129e) (w 0x2d743b4896d07e2 0x85e325842b07b2 0xaac0ee824d0441 0x2224329822d171a))))) (q (q (q (q (w 0x143288699144e 0x10c3b4896d07e2 0x1d9c4a784071332 0x1dc435183d90856) (w 0x8b610b864b16ba 0x454169816b0115 0x8b40f281e304a2 0x1b7433c8685042e)) (q (w 0x194c345867d0cde 0x289c2ce837506e6 0x1dc435186510d32 0x1d9c4a784070086) (w 0x1da44b683f11332 0x1421583d916ba 0x1e3c05d8b8916fa 0x30406480431592))) (q (q (w 0x1d9c4a78407000a 0x10ac1ec8b5d1332 0x2744441408b818e 0x1dc435181e100ae) (w 0x22c08ac1a509b2 0x36c3b4896d07e2 0xf642158b5d0176 0x5ae2c38bcd1332)) (q (w 0x934114822103b9 0x85e00286530d52 0x85c114c2ab1755 0x324325816b156a) (w 0x1dc433186a30182 0x140218ac90f1e 0x22c18481a51112 0x1d9c4a7840707e2)))) (q (q (q (w 0x25b42c38bcd1332 0x10ac1ec8b5d0ed2 0x25b408a83f082d7 0x10ac1ec8b5d0ed2) (w 0x2f3405d899901b6 0x145411082a0822b 0x5ac08a859f04aa 0xfc404581a50612)) (q (w 0x101c02186510d32 0x1a8c4b6894d129e 0x26643b887690ece 0xf6406480c116ba) (w 0x2f342c380050856 0xcd41ab88128117 0x17f41568618822b 0x22e045885a82d7))) (q (q (w 0x21c44e788f310d5 0x77a116c30510ce 0x85c0ed425193ca 0x942156c0050372) (w 0x5740a64251800a 0x28b411082370472 0x44419681b903be 0x1432986a906f2)) (q (w 0xdfc34d81c48473 0x1aa20e2c331066a 0x154228ac1db036e 0x19f6196855186e6) (w 0x1aa234dc29b0e0d 0x1d7c0db82070536 0x1240ee81e104fa 0xfc44e483570466)))))))) (q (q (q (q (q (q (q (w 0x1a8c2158335147a 0x1da44b687710cc6 0x99c2a6876d0eb6 0x194c1ec8b5d0ece) (w 0xb0c3c787530cb2 0x6240844233800a 0x234a409c90b12f2 0xbc422789870582)) (q (w 0xbc2479c1890212 0x24243e181750582 0x186c27849798fce 0x1e0c51a49878bce) (w 0x41c4c38a4f11a6 0x25e40c488f305e2 0x1d7c12884d10496 0x2d8c0f4829f011a))) (q (q (w 0x36c32585991036 0x19bc161878f0a9a 0x14329868b02ce 0x8dc0014783858e) (w 0x18642dd85fd09fe 0xcb40de8bc10f06 0xdcc1c783910726 0x9ec1f883050b3a)) (q (w 0x3940ce81a5033e 0x1dfc33886a30da2 0x15343b6875b1352 0x31c05d876704ce) (w 0x1da44b6823307e6 0x37c0738b5d0ee2 0x1e0e1ec842b000a 0x206e14c89f103b5)))) (q (q (q (w 0x192c40d81bd0cf9 0x19f6161878f0ca6 0xac43af82ad0091 0x153433e86150556) (w 0x1856002865904ce 0x19f63f9847f0f59 0xb7c4a0847f0fa5 0xb7c3f3481b8cfa)) (q (w 0x2584178881b1216 0x1d7c26d85a10496 0xa9c32582b50536 0xaac10b85149037) (w 0xeb41d782111036 0xc4c1f8832d16f6 0x59c3c1827d0c2a 0x1b5c11983f3018e))) (q (q (w 0x194c37a878f0d16 0x37c002842b0586 0x1a8c36880e701ca 0x25b43b886710cc6) (w 0x1db43ad89a90ed2 0x2d743b382670a9a 0x68c4c4423387b2 0x8d404643af8192)) (q (w 0x81c14c8216846b 0x198c1d78232840f 0x25da119cb5d0ee2 0xcbc4ea85e70ace) (w 0x18562d0864a8a2b 0x83c2c483f106a6 0xf640d788bf03c6 0x1d6c3b4896d0856))))) (q (q (q (q (w 0x1e3c3ac8b5d0eda 0x196419886950586 0x1b5e19a80e701be 0xdfa3c1ca9b03c1) (w 0x9b4183875f0c06 0x93c43686a907e2 0xb0c3c786530c96 0x1e0c19a86590092)) (q (w 0x161c11983310dae 0x1da44b6894f080e 0x37c07387710d46 0x22c4cc8b5d0ece) (w 0x93e1ec842b000a 0x1e0c12782530c95 0x25b43b886a30dae 0x1e3c2c382330ed2))) (q (q (w 0x37c00280e70586 0x1d9c4a784071332 0xf64215808b16ba 0x1d7c2fd80c4849f) (w 0xd5c42882870a9a 0x1a8c024824f07e2 0xe243b4896d0ee2 0x1a542c38233179a)) (q (w 0x39c00280df0cb2 0x253c20383351332 0x10ac0458b5d0ece 0x1da44b689c907b2) (w 0x3161ec842b16ba 0xdcc1d685650c29 0x76c0de832d16f6 0x1e3c3a986f5035e)))) (q (q (q (w 0x37c32c86950586 0x113c43d424f81ce 0x9440ad889f10ce 0x15c1f8859d071e) (w 0x20a404684f5037a 0x19c435180e5065a 0x101c3b4896d0ee2 0x10ac5ae8767129e)) (q (w 0x37c329866f07b2 0x94e002899901ce 0x94c1d283ad0b41 0x1e3c107820d0c96) (w 0x78c06f80e70586 0xf644a78407049e 0x1dc4351876d0eb6 0x144cc8b5d0ece))) (q (q (w 0x1c1c3af42538856 0xa1c196804906f2 0x79412981db037a 0x1d6c3b886a3049e) (w 0x1d9c4a784070eda 0xb0c1ec842b16ba 0x39c00280df0cb2 0x954325424f9332)) (q (w 0x21ac2f689ec84a7 0x17dc43b88670fb6 0x6f414380490ebe 0x93c129822110a2) (w 0x8cc3b886a301ca 0x2d743b3894f080e 0x1e3c2c383d90856 0x37c32c86950586)))))) (q (q (q (q (q (w 0x22c4cc80e7000a 0xd043e5424f818a 0x6bc10581e30c32 0x6f4110824d03b6) (w 0xe44196882902d6 0xfc42ce837306ee 0x1dc4351824f0c86 0x26a43b4877f12da)) (q (w 0x101c1198bcd0712 0x10ac5ae8767129e 0x1d64329858707b2 0x37c32c86950586) (w 0x22c4cc80e7000a 0x233443a416b818a 0x1d9c4a784070466 0x22c5ae85871332))) (q (q (w 0x143a127c42b07b2 0xb0c3ac832d0682 0xa2c14f875e84a7 0x137c09486188663) (w 0x6f439489df0bf6 0x253c20389a9065a 0x8b619d822c8253 0x1dfc3b886d10252)) (q (w 0x1d9c4a78407065e 0x144cc80e701be 0xe241f88a8109b2 0xf645ae876912da) (w 0x2a1412941298856 0xfc4094822d065a 0x5ac26c824f0c86 0x26a43b4896d018a)))) (q (q (q (w 0x101c1198bcd065e 0x10ac5ae8767129e 0x39c06f858707b2 0x22e002808b1332) (w 0xa64145829d0259 0x88404d824d04da 0xe4c1968829037a 0x14329859d06e6)) (q (w 0x22c01583f0818b 0x2d743b4896d179a 0x1812045c42b07b2 0x24740e2826b03d2) (w 0x14444830707b2 0x37c2a6891c8253 0x141ec812904ce 0x2232094c3070086))) (q (q (w 0x5ae44288910576 0x180c3548227036e 0x1924329875f0bee 0xfcc05680a104f2) (w 0x6740cf812906fa 0xc2c1ab81df03c2 0x1dc43518005060a 0x10c3b4896d0e36)) (q (w 0x25144cc842b080e 0xf645ae8767129e 0x2d743b4896d07e2 0x2222094c3d90856) (w 0x5aa0e2c54d04ce 0x1d7c12b85f7044e 0x6740cf827902c2 0x1adc34c82a10cf2))))) (q (q (q (q (w 0x5ae00280ad0ca2 0x1d7c0b286030499 0x19240b5826701ca 0x194432984c90d12) (w 0xd5c1a98307123a 0x2b406480a1060a 0x4a40e283f307e2 0x1cc43b886a3000a)) (q (w 0x1da44b6871b0ede 0x266421584070086 0x2d743b3894f128a 0x1ef2094c64507b2) (w 0x5ae5498a030582 0x17dc5278885111a 0x13e40ce82790ebe 0x58411081df03c2))) (q (q (w 0x1d9c00286790272 0x25b438d87710d46 0xf642158b5d0ed2 0x192406480ad0086) (w 0x9cc2398aa8838b 0xbc45698117054a 0x1f143f486070582 0x19c48c881d1226)) (q (w 0x1f342398ad4845b 0x24ea119c60702d6 0x8b411988d51526 0x7400c87328467) (w 0x168c31884b90026 0x245c29f84ed06d6 0x250452788d31272 0x76c163819d0466)))) (q (q (q (w 0x15040de8bc100ae 0x1a8c36881c501ca 0xc14197871b0ee2 0x19241b9832d071a) (w 0x16741c784c902b6 0x253c20380430192 0xfcc05681290ece 0x25b41f880051332)) (q (w 0x1cc421583d90ed2 0x161c0458b5d0ede 0x281450141c580ce 0x224c4428607111a) (w 0x1c6c33c8139149e 0x10ac5ae876912da 0x93e324800507b2 0x18bc10084b90715))) (q (q (w 0x13bc2e485cb04ba 0x245c178853f057a 0x293c46989390fa2 0x13440ce82331282) (w 0x26c27f829503ba 0x594163834105aa 0x3940de8bc10ffe 0x56c0e2824b049e)) (q (w 0xe3c19684c90c92 0x1b743458373071a 0xc14329859d0eb2 0xfc405680c91592) (w 0x1a8c368800507e6 0x1dbc39889a90ee2 0x10c3b4896d0e36 0x2d743b3894f080e))))))) (q (q (q (q (q (w 0x4a44cc83d90856 0x191403385870116 0xe3c264409b8116 0x45433c859d02be) (w 0x10c01580ad000a 0x21a428a8870822b 0xbe01781b08253 0x36c05d81290212)) (q (w 0x180c354820310ee 0x56c2a6875f123a 0x13240da81b7050e 0xc1c228804b10a2) (w 0xd444a2835706a6 0x130c2c383ff07de 0x1a5432982c3060a 0x10c00280ad0cb2))) (q (q (w 0x101c0158389022a 0x25b41f88767129e 0x1dbc39883d90ed2 0x26645ae87710d46) (w 0x10ac045809b179a 0x13240b182208253 0x16741b9838f1052 0x191409441c5800a)) (q (w 0xe2408a81c50c92 0xfc4203802b0086 0x1a8c4b6894f0e62 0x1da43b3876f015a) (w 0xf645ae89990ee2 0x26c5e6808b0856 0x7842ab82a08137 0x121c0098086822b)))) (q (q (q (w 0x1edc502817f026e 0x534085889100ce 0x80c0f281e305a6 0x2641bf8b2d08a6) (w 0x58426483a516f6 0x19e408a8221012e 0x69453c86850d46 0x194c36e87530dea)) (q (w 0x1402186510d32 0x24400680868133 0x80408b8981026e 0x121c130825b1042) (w 0x1fac3e382df14d2 0x2b52043c0670a9e 0x4563e68473090e 0x1f84094c2df1739))) (q (q (w 0xa64126414d9192 0x21c0a641c593be 0x121c2398a5c810f 0x21e08a80870fa6) (w 0x24e452a854f1245 0x7140da80871282 0x13240ad8165012e 0xc4c13e8b7b054e)) (q (w 0x161c04c826701ca 0x26a436880db09b2 0xcbc38d876f0e62 0x1a2c56486f50176) (w 0x32406080050ca6 0x101c4cc804307e6 0x1a8c3318767129e 0x6944a68a790ee2))))) (q (q (q (q (w 0x22c1f8830f1392 0xf645ae876912da 0x22c324809b0856 0x4b2043c08b0c8a) (w 0x180c11c8075070a 0x155c13881110ebe 0x2dec1bf83c109a6 0x7b40af84c9074a)) (q (w 0x2c32c89a90cf2 0x10c161870b0dea 0x4a43ed4099800a 0x21d4088c86b10e2) (w 0xe2404c80e510ee 0x27241f88311061e 0x1cc44a7840712da 0x1a0c3b4894d0ede))) (q (q (w 0x2b43b886a30d0a 0x21c5ae8767179a 0x10ac2c3808b0136 0x20aa08ac99907b2) (w 0x172400b8019148a 0xb7c4b189d70122 0x19c43a88710fb6 0x16fc35c810b10ee)) (q (w 0x89c110828b012e 0x1504229857d046e 0x1ca428781bd04a6 0x39408a89470aae) (w 0x1b4406d85870132 0x1dc434186850d46 0x1dbc39889a9129a 0xe24187808b1392)))) (q (w 0x25b41f883110586 0x101c021809b0ed2 0x10ac5ae8767129e 0x2664056800507b2) (w 0x22c3248087179a 0x43c08b0c8a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(2,67),(4,103364830945329),(5,1805979735667294212),(9,128657491853445),(12,128657491853447),(14,128657491853459),(15,702641815212294172),(23,11544076425),(24,8560262142083443769477),(28,604186074354943536047022768328),(34,89464347894028006462652423),(36,222108194734179),(37,224307217989731),(39,9076770979996205637767),(42,64987179143083960426365063),(51,235),(60,579412159819473169523215024261),(67,4464580491881843695657),(68,102761941677043808547020837),(71,57430433512784046031290513),(80,2028486098790218399601680219283477),(82,72845455265533977341075596),(88,124824616379946375282081811),(98,127541469110297126468445618579723263912576349190877269193780150276),(101,19949194611137382822494212),(118,83021986971678),(120,999917878962077846),(136,9408978949877092745246),(159,85836057752624980826447892),(167,7785431311700773118084),(181,626473226634490409028193681436),(184,631423777865780787002555490461),(188,1148550408748392593),(197,213861857525859),(198,125908377215123),(199,127008023060627),(200,1085491220154351761),(201,104466222547101),(214,123160269340830),(215,10773348927599370608644),(216,11544076420),(217,15302172804),(220,2150190453584585897409895756611588),(223,108203325431501441642864647),(228,11678310534),(229,15436464295),(230,15436406918),(231,126455515504774),(243,8892362091552025682056),(245,1040449725517078678),(247,38085074311364760144543774),(251,6612798422729536300421297610293289),(253,107598235323379625314820132),(255,7674750854956036792462),(259,231996578839532597832327086958608307919112416952107012),(264,221518342828355277054510710555201892733420410266238980),(267,3300654586387531125167019565098061517612433412),(268,8892402627796626940069),(269,1085498367650955437),(271,6383316631413488566420),(272,21763099804354644795244548),(276,1387177408666705956),(278,42041460261224562969832024018767822876),(279,13208337187768711503919),(282,9961593115210722435078),(285,130870278536229392593764366),(286,11879637126),(290,9076843046387410583686),(294,14610298719827592028177),(296,221518342828355277054247029325927264733150741308424196),(300,1053944579265675409),(303,9261373529272213880982),(306,59489240657964740403864085509127462950),(311,1396163716931960851),(321,67102725513416617487417479),(324,119989097627488584571437060),(329,15975159621249294188566),(332,1396149423549374502),(336,6004321182859828938078344638955526),(337,124826092160020613624643610),(342,3300654586388159914529773949965984495220867076),(347,1053946228331790493),(353,1842008532686258180),(363,1053947327709200543),(364,1148546560659128482),(370,1139548161256030396),(375,1148555359906750654),(377,80273342496835),(379,12027736546106405347334),(381,1085494518890438791),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(393,59488956659663841706005026728650768388),(394,11953940561512800755716),(395,11953940565911115702276),(404,954875284611965060),(405,1026932878649892996),(406,252563344724350999821138575364),(408,1022632167816675406883517251622),(415,12027664488512367419398),(416,13503584177088541343790),(421,117661167575174),(422,126457260597382),(423,126458200121478),(445,123709958062288),(447,15053020595190753755202),(448,923326993851793540),(451,986377388634980484),(453,14631403683),(460,1085498367650930864),(462,108202698242201285109932073),(471,11363577185613537157125),(476,589428548463732511108972005697780283940902),(484,8634089656273022886021),(489,13208413748962578186278),(497,11363649242107861958661),(500,13208413752811003355174),(525,1067421288924741684),(528,8744711522236567945300),(554,12544213862120780636180),(557,15827855906080488570906),(618,1139543212245352635),(624,107598382910851810973065293),(630,1062977070777794724),(633,28318010464902690997973752619012672195767316824068),(638,13208337187768711651407),(645,9003074085041039229100),(647,13208364209366676987945),(652,13208332683068834390054),(672,89464348038150891925479432),(675,119989023840511190087385094),(678,227056332455986),(679,9408924972109151125670),(680,462800636147486141472520487608551689207812),(681,555397317154975463891264241459025773346820),(682,12544240882069076066381),(688,13429734148748914294828),(689,13429788193594314162220),(700,5111771407403575510474127448834244),(701,623994626362167588914137006252),(708,13503584176538181550126),(709,8560320698775009566884),(714,131957436235950),(715,139654017630382),(718,247610980104290664207699984388),(726,886468435123296014099766763527),(739,1945622115810689074),(742,1085493419378811013),(747,89767428043307229095829545),(751,139104060145843),(753,1022421581635739802),(784,4464598511229095051300),(792,140203706269886),(793,1035914782559625239),(796,138546988908657),(806,1751936540138848260),(807,3481897),(808,1769950938648330244),(809,1787965337157812228),(810,886396201694690895436865437737),(811,1751958533056086060),(812,1823994134176776196),(813,126034501659974905216278596),(814,3514711),(815,1544764912113598486),(816,3514653),(817,3547445),(818,1860016886029533206),(824,3547409),(825,1769972931565568044),(827,2941237),(828,19949268407121976427069444),(830,1013396785898700828),(832,139104663273524),(833,3547421),(839,3219749),(840,3252517),(841,217903139613466045104142041108),(843,3350821),(845,15053110685878018850877),(848,217903744076384856869003640854),(849,3547433),(850,1148557009375518942),(851,14352044320389790793794),(852,1783483730447679532),(853,14499618272979467206722),(854,1819512527466643500),(855,307042983687456031321362907180),(856,9408924972109419585698),(857,14942340130748496445506),(858,33853833920188962826453008),(861,15385134048311459332122),(863,3416373),(864,3121461),(867,120897230973367289347948574),(868,38386973832974677473402909),(872,3547447),(873,31133566403654604560826376),(876,3350845),(880,267426484283635801780595769380),(881,3187015),(883,124825059259460919339827222),(884,9408924968811622899871),(885,3318085),(887,3252551),(889,1035953266741813289),(893,3481929),(894,3514697),(895,9076770979995400183955),(896,107598235332395619655786537),(897,14610298737421724516418),(898,9076798003793396162695),(899,15053110685878018850874),(900,80273342496875),(903,89464348029142593159110694),(904,11437553313092523515926),(905,3514709),(907,3468384250459064549396),(909,12544182333624451244061),(910,1544768760739938326),(912,80273342496808),(913,1026900988382969956),(914,900800198816596040),(916,32704555890997843541900107150508521062232009785348),(917,954843394345042004),(920,3514721),(921,1134987379439861884),(923,1143994578694602878),(924,1080944183911415920),(925,963850593599782998),(927,107598124629397786098835497),(928,3481957),(930,272378244514577812723161440294),(932,3481959),(939,80273342496822),(941,3481969),(942,7261949420530040947505289327067143),(943,1860053722890649650),(944,1035908187637710950),(945,1008886589873487968),(946,80273342496820),(949,119303454769224),(953,657604719426961424),(954,860282095217352758),(955,38387195256937462955900969),(956,126034354072493372836585513),(957,1053962173263945893),(959,3416445),(960,1026930674324283433),(963,3383679),(964,126457259958377),(968,711654512695975969),(970,14631403640),(974,36573806527533662142373929),(976,1026909232437641232),(978,103366625961301253300871187),(981,1144011620587798544),(983,4464566977784292458569),(988,7969930299079227113605),(989,212949263467218831024366600196),(1002,116561655931045),(1006,105011816611870),(1007,711649014467035166),(1014,1148557008704356511),(1019,257522057164172478927826354196),(1021,886458763938104537795170590758),(1023,886458763716739078921877053478),(1025,631425893670518145924761886882),(1026,8892402627798036652237),(1028,9408893443614701092999),(1029,139654890127481),(1031,1144039664711049316),(1033,76772324235358585557352520),(1035,125358956970084),(1037,1391965233610879292817495675021526675787022667042817473903744164020252),(1039,1143983582705688677),(1041,1144046255204147297),(1042,116558702747783),(1047,118479379334138030998536222),(1049,2555846082366163931527589801771038),(1051,103366958002694580072947734),(1055,9076798003793396162710),(1056,963886881912594521),(1064,6004316231099598000573751083728900),(1071,9408839397120100843670),(1079,11732696745459447185438),(1084,9003074085041039106244),(1085,1035937871297044532),(1093,27038940069584979865303311522569000223425096204294),(1098,8781695141207319584934),(1099,1080989268317249641),(1100,9003056068993060733060),(1101,8412670170691841892436),(1105,1080990362527146085),(1106,72846340934460285912645768),(1107,9298185943824139755625),(1108,26296424243129542303277076),(1109,70730462464188607442264116),(1110,13503584176538181550119),(1111,262468981064678267941168398340),(1112,228706539602008),(1113,139646366318689),(1115,80273342496888),(1117,1148557009710989502),(1118,6937396204549960823247527316365320),(1136,72846304040972138493558980),(1153,9298064316948259307644),(1160,9335137994715271078064),(1166,144294679154210597108698960016868626284550),(1172,8301940144115641647249),(1174,15237452002731642806322),(1176,36573843362474465790935060),(1178,10920940888539839766533),(1185,954873080286290009),(1187,103366958043227526810714191),(1188,1008923978503233625),(1189,12617996333166656921622),(1190,3416421),(1191,3383639),(1192,3383607),(1193,140203706269907),(1194,1148550411634647238),(1195,1396149973036736534),(1196,11437373172956055117855),(1197,1531271707766628372),(1198,1148536666665402527),(1199,13208364209916567396422),(1200,10805313566),(1201,1148505326489878670),(1202,76171551115762207072157726),(1203,2548021),(1204,2287643992259098345492),(1205,11402729789550080222226711582726339132826497685977203781028743831500267526),(1206,3416405),(1207,12581116359116721881120),(1208,76473561187228334476247236),(1209,74357498236005668642955430),(1210,8523368657784919367830),(1213,1148557009576886460),(1214,119302649348150),(1215,8412724170455587283040),(1217,954868135906754644),(1218,128150748948012475185659933),(1219,9335083949869669785764),(1220,1387138925356941332),(1221,262470492037476332793191841836),(1222,7933005284632488460420),(1223,9408924974860010389679),(1224,3088693),(1225,1148541610709139598),(1226,113944726882929256767471638),(1227,8560262140434176327816),(1228,4464580491881843695638),(1229,1535756613347213332),(1230,217903139613466041255649902612),(1231,2109620692289638961272484285153300),(1232,62871706577752443885592712),(1233,10805313588),(1234,117658549485654),(1235,8302007728899599098006),(1236,3383655),(1237,13171443699621292458022),(1238,1148541614534819999),(1239,118207634505758),(1240,88514310144016),(1241,1387154318989631508),(1242,1148557009711120606),(1243,8892362091551220351172),(1244,1144034165810765945),(1245,1387141674270367780),(1246,2150183033198643116711202311913476),(1247,103367843486943064869191750),(1248,76473561146694288360972484),(1249,1396149973036736550),(1250,881444743842984925567394422825),(1251,1148555905367113890),(1252,12544240882069076066377),(1253,13909241395077011767316),(1254,67102393593621030745907350),(1255,1026930671908069428),(1257,138554572218465),(1259,1148557009711120574),(1260,1396146124611698710),(1261,89464237222577360865640456),(1262,1396149973036482579),(1264,9002984003701568995476),(1265,7748766872050519959116362566647870),(1267,631419243840446821342454792354),(1268,8523409192380991725769),(1269,138546519089249),(1270,1148555360443572383),(1271,1022569908321500267456127115302),(1272,14610330271413866733609),(1273,1139548161053663293),(1274,8302007728900270194847),(1275,1144052852139696225),(1276,13909268418326325411862),(1277,75564874335441879278280861),(1278,999917878962077855),(1279,1035937873579024425),(1280,9408924972110560551113),(1281,1139548160853319868),(1282,139100904931356),(1283,8855401035659521876039),(1284,1135023662853726292),(1285,1135017065783959624),(1286,36573843362453022361042952),(1287,139654889152566),(1288,8892375604549595537584),(1289,139646366318705),(1290,9408911461310067622054),(1291,8781690634858913120422),(1292,8892402626148500578480),(1293,9408911461862038323366),(1294,9408852906269715513494),(1295,628941852198629024707126280264),(1296,812120101089506725772176728081),(1297,1080989263015518249),(1298,139654889152609),(1299,402943173672822258811090086770538495377414),(1300,4990042280206309504225031604060308),(1301,1080950779504418839),(1303,648584323548848157),(1304,125351909728297),(1305,77078097884015242771832994),(1307,1148557008100319422),(1308,232759024658503399257558917151),(1309,1531272257656758292),(1311,138549404885113),(1312,131949784932404),(1313,139646366326836),(1314,1139539361270186146),(1315,138546988916788),(1316,1144037459044016224),(1317,3456788386828252150479121295447848218536230916),(1318,1080973869852729385),(1319,1134993975838171159),(1320,9261364533069014925476),(1321,631423777607526361175199858847),(1322,9298185943824139460677),(1323,1148540514956050552),(1324,140204712845471),(1325,11437229051169969717255),(1326,139652608131198),(1327,1148521270884958367),(1328,1080987064260829280),(1329,9408965508355497582782),(1330,9408979022454189424813),(1331,1080987064395047008),(1332,1148521270884950173),(1333,1135030259923492960),(1334,107598382910851807147368453),(1335,1396185707433091110),(1336,8523395679932775022793),(1337,1139536056761974812),(1338,25390246441303524251942918),(1339,9076798001594171465878),(1340,1603340298196131876),(1341,1396146124343336982),(1342,11437229051170506792998),(1343,963880279541031001),(1344,126035128849273411341033549),(1345,13208337187768711176199),(1347,215421516141055859897210675204),(1348,9298163434072474353694),(1349,1396220891536703526),(1350,9408924972660920287408),(1351,13134568226422474448964),(1352,1148550411634589886),(1354,9408924972110828986569),(1355,13135104156977221902372),(1356,9408852910117939150934),(1358,2576128491667288936085707345477676),(1359,1040449725718405270),(1360,9076798001594171441302),(1361,5111771402567281864138860839272596),(1362,197370458210392),(1363,579421832775745762476176982148),(1365,119861130395734),(1366,1531273906991308868),(1367,16979828856),(1368,77078097884013042943230114),(1369,31133566412661804285370376),(1371,812120101569158100485777981445),(1372,77078097870495646589051078),(1373,139105066909816),(1374,13208332683068297371689),(1375,9408924972109419585712),(1376,2576128490155799620174094440783916),(1377,95668116021391),(1378,72846304000439192561197192),(1379,1085487370991116408),(1380,15089819494550180372486),(1381,4949487368146208612756414021566612),(1382,9261373541367982907558),(1383,2941239),(1384,1616826354777866278),(1385,1085496165540438178),(1386,131956026736752),(1387,574473094970082794893887996036),(1388,53498768002128574111096840),(1389,574473094970082798742581878982),(1390,9408965512754752176350),(1391,1148557009576632508),(1392,767589927709886204974876516390),(1393,69823657410009289765077124),(1394,9408965512754818957487),(1395,11437445226701466550279),(1396,1148538315999994054),(1397,77078097884011393944461510),(1398,131949784932392),(1399,1932090974889607188),(1400,9408924973760431661218),(1401,812120101569158107083049582600),(1402,126457260597385),(1403,138546586066984),(1404,1080989263015518248),(1405,103367622112502831582208031),(1406,119311306784854),(1407,8389402664),(1408,86321663099000),(1409,139653010940062),(1410,1080930438069428264),(1411,9003074085041173471396),(1412,9076770979996407218326),(1413,124523196739434889154707464),(1414,8892393620598513279152),(1415,12544240887016878317588),(1416,8892344075504450085024),(1417,8892344075504382976160),(1418,1026938368556441637),(1419,3088695),(1420,217903139613430012458630881300),(1421,26599504347342530817703965),(1422,299610809094503501972048855069),(1423,1148550411030347951),(1424,77077212210581484134981782),(1425,72845344589573134576918664),(1426,1148555360108077278),(1427,140202162692255),(1428,1148557009710727279),(1429,8523368657784919343254),(1431,11474329710398611537961),(1432,8449581680390569533588),(1433,1148548761964232863),(1434,1139548161054703789),(1435,140204712960173),(1436,1396220891536703510),(1437,7969898751338625532039),(1438,123159933714528),(1439,36875853429412795251048468),(1440,9002984002601856114836),(1441,9076798002144061571207),(1442,76473561187228334476247204),(1443,11363757328498918924308),(1444,262470492037476332790507159556),(1445,1693419986250965033),(1446,936845489248256136),(1447,70126220906298579530875015),(1448,1387141674270367764),(1449,534854175943384601704778498180),(1450,6937351638406536460087555696959510),(1451,1693419987123503145),(1452,11363649245956354228265),(1453,119860996178004),(1454,1693419987324821589),(1455,954849442665644116),(1456,70126184012817579743191236),(1458,71939646596776409286623366),(1459,68176163815452),(1460,113945317250806005604073494),(1461,13221855397),(1462,76473450466229846036521136),(1463,8634089656273023344775),(1464,1080990362527146057),(1465,846844682090604492249562013718),(1466,139104060465309),(1467,131957436235919),(1468,113944505517494023846510599),(1471,626471413061271037147977580700),(1472,11363649242107862130708),(1473,107598235323386772274618404),(1474,103367622112502831381028934),(1475,549710667369968792721735860356),(1477,140203706007647),(1479,119687567288493311217205314),(1480,8560329705974398500998),(1481,1697887299444195350),(1483,17614096571487847391846150224063021060),(1484,1031442526463664276),(1485,1148557009174192318),(1486,1148557009375518910),(1487,140200484135007),(1488,126457260597391),(1490,9076798001593970114583),(1491,1387212592636117012),(1492,5172638443557390542735124527972524),(1494,1148550411231764639),(1495,9076870067985174806567),(1496,3991977687542609296293890848450006720660520964),(1498,107598235323386772274356229),(1499,74357830308926942525276326),(1500,1010197459362780703868869771330),(1501,9076870068535266394247),(1502,2150187984958800258232302042628102),(1504,11437445230550093045801),(1505,1008926176989618289),(1506,17613609726801645310645872814238875652),(1510,544992735355641876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e480847f0f91 0x25e18383371239 0xdfc20580e31591 0x3041ec8307012e) (w 0x26e2278b108133 0x266251849f0131 0x26c23f81770f59 0x11208ac87d1106)) (q (w 0x38c2058045807e 0x128c24f837f1592 0xc3c08a80e387b2 0x69424880050612) (w 0x25b41f84129818e 0x534094888c829b 0x25340d28a7907b2 0x6fc35288868253))) (q (q (w 0x5341878b8f0ca6 0x26a4248842b07b2 0x25340d28a790ece 0x4a44468b5d0ed2) (w 0x1a8c3b480050856 0x2d743b3894f0ee2 0x772094c0c10192 0x1142058041007a)) (q (w 0x4561838114808b 0x25ea0a6c55506fd 0x224c2f38567140a 0x223444880c7110a) (w 0x2a0c3e341659476 0x13c426884d716ea 0x2b242058045033a 0x159c1bf89bd012e)))) (q (q (q (w 0xf64539808b0bce 0x30406480c7000a 0xf641f88115060a 0xfcc448888d018e) (w 0x1264252849d0942 0x253c24883d902ca 0x4a4448408b9352 0x1a8c04583f31126)) (q (w 0x1da44b680870ece 0xf642158b5d0ee2 0x1274250814c822b 0x1141f98ac9022a) (w 0xf6404581a514f2 0x1a8c04380050856 0x1da44a6896d0ee2 0x22e5ae8767129e))) (q (q (w 0x192451d80c716cd 0x2d743b4896d0856 0xabc142408b8116 0x9a41564115833e) (w 0x53606f840a8253 0x59614781bd0659 0x39425180990816 0x5de060826707b2)) (q (w 0x2f0428182370681 0x1d7c0508049037a 0xde41ba84570aa6 0xf64133854d1352) (w 0xa7c38341c58eb2 0x270c281804b0ebe 0x1d7a0f2c2671352 0x74c025827d0d36))))) (q (q (q (q (w 0x15441ae81e5037a 0x129c1d583a70762 0x13ba0f2c72d04ce 0x7b631889190bce) (w 0x6740f686311281 0x160c16a829904fa 0x151428182c70afa 0x12427a81bd1782)) (q (w 0x16641a880a109a2 0x115c0e285530ebe 0x12440f2837906ea 0x1b7c32c8ac91352) (w 0x5dc18280c10016 0x253c1ec82670a9a 0xb2c30082a28093 0x99c0cf827b09e6))) (q (q (w 0x2f04312850283cb 0x23410841ed837a 0x1d7c14d82b503c6 0x79413e81ed0096) (w 0x44c1bf8307071e 0x1244b5849d0942 0x26a44a7817702ce 0x31c1ec82670a9a)) (q (w 0x193436a86871592 0x1944336800b0cfe 0x1b441f880050182 0x1da44b686710d46) (w 0x2f343b3876f0dfa 0x1dc433183af010e 0x10ac5ae826716f2 0x592024c08b07b2)))) (q (q (q (w 0xb7c1164113880a 0x5963f489190f42 0x28ac49d87ed123d 0xbba0b2c16502d6) (w 0x248c16f816b8b1a 0x5944a08939149e 0x74c0e8809d0b42 0x23413e89c3033a)) (q (w 0x7a414d829f0b12 0x12c3af85f70e0e 0xd0204ec75904ce 0x2f0428182370c92) (w 0x44c205809d037a 0xc1c1c783910726 0x2e3c1c683f1060a 0x126c24b84990926))) (q (q (w 0x194c3ac866d0092 0x31c0608ac90ca2 0x21c2488005179a 0x1da44b686710da2) (w 0x1db43ad89a9129e 0x15343b88663075e 0x2d741338b790ece 0x12604583d90856)) (q (w 0x59c36a82111035 0x276002864d0d0e 0x59616f867d0fcd 0x17b43e3847f11fd) (w 0x26b20b3c6070c5e 0x242452a8a4f089e 0x15c409816502ce 0xed41df825503c2)))))) (q (q (q (q (q (w 0x22b4046864b013a 0xc4c26c83d9036e 0x19b44d48267034a 0x14184830f0ca2) (w 0x81c387408d81b6 0x2342054165834a 0x253c24880050226 0x5943c787590e16)) (q (w 0xf64133854d0612 0xecc1d8809c811b 0xc240bb808d074e 0xf64133854d129e) (w 0x1e3c06380bb034a 0x23600280c11592 0xc3c046849d1771 0xf64133854d07e2))) (q (q (w 0x2e3a046c0051592 0x304329808d0aaa 0x1240d2898904fa 0x99c1d7854d16f2) (w 0x1421583d90116 0x1a8c3688767010e 0x25b43b886710cc6 0x2d743b6875b0ed2)) (q (w 0x19e4513840a8093 0x15241c880e30b3a 0x1a6413b85bf0c32 0xf6413c80450ca2) (w 0xfc400280c10192 0x253c3bf87710d46 0x1da44b6842b0ece 0x22e5e683d916ba)))) (q (q (q (w 0x25c05084570ebd 0x1404c86790816 0x153406080c9129e 0x15ac278408d87b2) (w 0x18ac3ba85c90baa 0x6e427f857d0c62 0x26a04ec005065a 0x16345db40a182fe)) (q (w 0x221c089c5ed09ae 0x59600281b50372 0x220c43e89b10135 0x51c0b28251049a) (w 0x223404e840b0282 0x17dc2dd85fd1126 0x67c13d86190c86 0x143298491033a))) (q (q (w 0x50404f409d910a 0x76c031840b0462 0xab410b82a105ee 0x9f415582b10d5a) (w 0x199c32c84a7013a 0x1432886990c9a 0xe3c1c883930c8a 0x23418a837306ea)) (q (w 0x1bb437a872d0c6e 0x198c35180051592 0x253c3bf87710ce2 0x25b4215871b1352) (w 0x153406080c90ed2 0xf645ae87670116 0x18ba031cbcd060a 0x13c42e485cb0fba))))) (q (q (q (q (w 0x186426885591126 0xf6424f84570ebe 0x264417408d8922 0x27606489bd0d56) (w 0x1f7431785ed110d 0x1b940c5875f0bee 0xd7428183151126 0x128c205803d0082)) (q (w 0x2741d583a70762 0x3244d48491000a 0x2761ec894f0a9a 0x1edc44180a110f9) (w 0x2741838643111a 0x1dfc2488885011a 0x25b438d876f0dfa 0x18dc0ce83050ed2))) (q (q (w 0x1a8c4a7804504f6 0x22c031842b0ee2 0x2f341ec8b5d0ece 0x12432280870092) (w 0x128c074840a80c7 0x2c1bf867b0756 0x32400283d91592 0x18c1f8408b8182)) (q (w 0x2d743b4896d0856 0x157c094406387b2 0xcb426986210ebe 0x27241bc84570816) (w 0x304071808b0cf2 0x29e40228a3b0192 0xf6403181a51502 0x1a8c04380050856)))) (q (q (q (w 0x1da44a6896d0ee2 0x1245ae8767129e 0x22e0de850280c7 0x25b436886430389) (w 0x198c1d780c10cb2 0x2f3456486370ee2 0x1d9c133842b16f2 0x2365ae876907b2)) (q (w 0x2763968645094d 0x247c3d182b702f1 0x17b43e386331042 0xbc204fc0670c5e) (w 0x1f4c3d58961056e 0x19c321809f1072 0xc11d8227058e 0x9f40cf81d903a6))) (q (q (w 0x198c3688491000a 0xec41d9849704ce 0x270c11581da813f 0x9ec15886ad036e) (w 0x1d7c2fb85fd013e 0xd74045805f0096 0xe9c1d883150816 0x23404e83730756)) (q (w 0x1bb431b83f102ee 0x2f340608ac90cb2 0x1a8c3688087000a 0x1dbc37e89a9129e) (w 0x1da44b680490e36 0x15343b88663075e 0x2d741338b790ece 0x23603183d90856))))))) (q (q (q (q (q (q (w 0x6dc387822b1385 0xaac15886590d5a 0x6944c4827d0182 0xebc2a68b79011a) (w 0x198c024806304ce 0x1dc43b386d10d46 0x1421583d916ba 0x21b2031c85b0093)) (q (w 0x83c0f0408d8092 0xc543758694813b 0xf4020835d10a2 0x41d583a70816) (w 0x2144020840a807b 0x26f434a833700b6 0x2d24000803d0d66 0x22a000c49f0946))) (q (q (w 0x18c4435887b0afa 0x181c4f682df0bda 0x28629c84e8813f 0x772071c0df13b9) (w 0x9bc161802d004a 0x21ac0898870805b 0xcb2074c86910ee 0x133a094c02b012e)) (q (w 0x25c430844f1156 0x11fc23587b5017e 0xfc4033886d08f6 0x141ec88671346) (w 0x253c1ec80e50816 0x2d743b4896d0ece 0x12445e6849f0856 0xfc42840bf90ea)))) (q (q (q (w 0x102a0a3c1bb0283 0x194407381bb0282 0x15d40d841418d1e 0x1b8c0de82f682cb) (w 0x1a5c3728147005a 0xdd41be8553062a 0x170c545863082cf 0x6f404585010afa)) (q (w 0x1e7c0b9810882ef 0x16820b9c7e708a2 0x1aa407489f1013a 0x9b40da81b7115a) (w 0x12c346875f10a2 0xd5c16186530c9a 0x115c0b3833706a6 0x1c9c3aa84a706fa))) (q (q (w 0x253c00283d90282 0x22ec2f6886a813b 0x124404e80e3058e 0x1b1a04ec8770056) (w 0x20dc137800b02ce 0x101404e81bd067a 0xac4a7800507b2 0x834105812c813b)) (q (w 0x4444f881db035e 0xa1c428805f02d2 0x11642ce875f04da 0x129c1be837508ae) (w 0x1a24393804b0d1a 0x50416186530c9a 0x5dc05680e7150e 0x141ec809d0816))))) (q (q (q (q (w 0xac4d4894f0922 0x27c3ed409d90ee 0x22f402b805f02e6 0x36c056859d06a2) (w 0xdcc1d5803d0816 0xffc1f78877013a 0x253c248800507b2 0xf601580bb1352)) (q (w 0x179c04ec4d70141 0x21a4435841b10e2 0x28603382d8813f 0xb5a071c0670401) (w 0x19c2bd411180ce 0x5ce033857882d3 0x29120c5c067056d 0x19c52941af80ce))) (q (q (w 0x4e0338012838b 0x620e8c06704b1 0x19c00e401980ce 0x7660338808803b) (w 0x2b2a0f1c0671465 0x19c55841e580ce 0x8060338ad283d3 0x2a9a101c06715e1)) (q (w 0x19c5b7420780ce 0x83e03383c8841b 0x2ea2108c0670ef5 0x19c03c421780ce) (w 0x19e033880280f3 0x29ec12682050d69 0x51c0fb826d0d22 0x4a404b8b79008a)))) (q (q (q (w 0x1b441ec81410de2 0x1d9c4a787710d46 0xc1404f41298056 0xf41f8409f8c7a) (w 0x1a8c368842b07b2 0x1da44b687710d06 0x1d6c3b786fd0ece 0x2f3405f8b5d0eda)) (q (w 0x21c024861100c6 0x10ac1ec83f0807b 0x51e5ae876912da 0x8840eb8a6f0499) (w 0x51a0ebc0050ca6 0xf43088049013e 0x51e04d8870813f 0xdfc18388610c7a))) (q (q (w 0xb4433886d1346 0x1243518491000a 0x21c01e84a1093a 0x6f43ae87710da2) (w 0x1d9c4a789a9013e 0xfc4215806316ba 0x1da44b6842b07b2 0x9b4198403d96ba)) (q (w 0x21dc3f6886a813f 0x124402482278fb6 0x21c01e84990936 0x170c11b828a8463) (w 0x6f404585010682 0xa4411a82508467 0x19241198405018a 0xc1c1c9822102c6)))))) (q (q (q (q (q (w 0x19c4341837f071e 0x124c24c84970936 0x1d640658087007a 0xf640a0866d005a) (w 0x1d74326868d10a2 0x10ac3b3894f1352 0x12400286d104de 0x1dc4351802b037a)) (q (w 0x22a016c06316ba 0xb41bb854b1116 0x8c40de826f0eba 0x1a8c36880050856) (w 0x1d9c4d4894f0ee2 0xf641f8806316ba 0x2d743b4896d0856 0x25b421583d907e6))) (q (q (w 0x24b2016cb5d0ed2 0x191443a403d84da 0x886016804902c7 0x2082118c2f70815) (w 0x207441c882d0226 0xb7c5484233832e 0x21dc4358871046b 0x124402486430fb6)) (q (w 0x12443a8637010e 0x190c05f4237805a 0x18c0438221046e 0x6d407440bf8092) (w 0x21b405f812904de 0x1294251849f0816 0x10ac1ec823701ca 0x1b440028049010e)))) (q (q (q (w 0x2d743b3894f0ee2 0x1da44b683f100c6 0x2fe21583d916ba 0x4a60ce824b03b5) (w 0x8de0bf81890f85 0x129a0bbc49102ed 0x5dc1d5833502ce 0x18dc0a087270442)) (q (w 0x1a8c49a83f1010e 0x253c4d48049000a 0x2fc0de826f0ece 0x25b403187710da2) (w 0x10ac1ec8b5d0ed2 0x52c06282508283 0x102c1c783930286 0x3940008291106e))) (q (q (w 0x19c4341808707b2 0x24d4065876f0dfa 0x1d7402480050d46 0x10ac3b3894f1352) (w 0x1dc436881bd04de 0x50443b400196ba 0x18c31b83f10002 0x2fc024842b07b2)) (q (w 0x21b45ae876912da 0xb402488750092 0xb600987648003 0x51a000c0011799) (w 0x25b41f889cf1346 0x190c4338b5d0ed2 0x12421583d90c8a 0x426c80870922))))) (q (q (q (q (w 0x262c1648832817f 0x1ca411840c59582 0x1ab2065c00701be 0xa440d081f70456) (w 0x1140df840b04da 0x194c0738b790376 0x2e3c35986ef0196 0x1a8c36884970926)) (q (w 0x1d9c4d4894f0ee2 0x89c43a40cb96ae 0x2ef424f849d0283 0x9bc20581bd0756) (w 0x10ac1ec800701be 0x992003c491000a 0x143c0de809f10de 0xf640a089a909a6))) (q (q (w 0x1dc436887670922 0x1c0a0a0c42b16ae 0x1b740a084a3093e 0x5020a1c30f000a) (w 0x314339849f0db6 0x6841d581f70456 0x6fc205826d0522 0x39c5bc81bb008a)) (q (w 0x1a8c0a186ef0ca6 0xc4406580071352 0x27241f8830f000a 0x253c1ec876912da) (w 0x2d5c3b886d10ece 0x2fc03180010856 0x2a72062c0870092 0x9b414881a1059e)))) (q (q (q (w 0x39c5bc81bb008a 0x127425087030ca6 0xc441878007018a 0x25b44a789c907e2) (w 0x1da43b386d10d46 0xf640318b570ee2 0x1402480870856 0x1d5a000c0bf0002)) (q (w 0x1cca003c013003a 0x643b04045803a 0x2024c013003a 0x99c5bc4001811a) (w 0x21e0008af680c7 0x190c421809b10a5 0x21243b4896d1392 0x10ac1ec8b5d10ae))) (q (q (w 0x21c4b084910002 0x2b24031883c810f 0x25b454083f306fe 0x215c41d8b5d0ed2) (w 0x14000842b07b2 0x18e043849f0946 0x21e00e80190059 0x297c2d285a709d1)) (q (w 0x17242ea85910316 0x23616f81710c62 0x264424809b1085 0x124404687d90936) (w 0x5fc18287f9000a 0x2bb4046c0c70f66 0x253c1f983f11076 0x2d743b4876712da)))))))) (q (q (q (q (q (q (q (w 0xf6442c88571096 0x18e03180010856 0x21d204cc6431211 0x190c39940bf8c86) (w 0x31600d8011002e 0x32e3b886d112b1 0x6c00880170ead 0xdfc564883a8283)) (q (w 0x21344af830f067a 0x26a42f6857d07e2 0x1d9c45d863112da 0x1f645ae82df0ed2) (w 0x1244000842b07b2 0x124c24b849b000a 0x10ac1ec893100c6 0x4c00e87208287))) (q (q (w 0x133c235820d028f 0x2724421844f08f6 0x2d740c4876912da 0x421583d91092) (w 0x50e24880630286 0x2340a5c64910a5 0x253c1f983f11076 0x2d743b4876712da)) (q (w 0x421583d91096 0x11fc3d9408d8286 0x25b41f9883b018e 0xf644248b5d0ed2) (w 0x18c04680010856 0x2c7a031c00110b2 0x134c271408d85c6 0x4c00c80448287)))) (q (q (q (w 0x18c45bb8156808b 0x71407185ed05c2 0x5de1718b2082cf 0x59a0fbc57d0c61) (w 0x4c390416782ee 0x441d42218032 0x8c60008848844f 0x27ea11cc0011079)) (q (w 0x12f445d423b8ba2 0x114c00c8090849b 0xc3c08b870312c6 0x280c116825b0402) (w 0xb04243817905e2 0x213438d89470f66 0x214c3038b9d1076 0x194c322864910ae))) (q (q (w 0xf641f983f10056 0x253c3fc80050856 0x25b43ec817505be 0x36c07280df01ce) (w 0x2d744cc87690ece 0x8b603182390002 0x4c00e8019003d 0x9462fd86ba849f)) (q (w 0x62116c22d0461 0xbc40e8809108fa 0x54c0c581170232 0x12cc16f899302ee) (w 0x3943fc87d90f66 0x411c899901b6 0x89c063818900c6 0x51a031cbcd045a))))) (q (q (q (q (w 0x6400341478032 0x18c0008858800f 0x7462278b3a80c7 0x2122116c30b172d) (w 0x1ecc42b823188fe 0xf6400083f3018e 0x10ac2fa876912da 0x18c31f8637044e)) (q (w 0x89e10082f080c7 0x6000884f00c5 0x18e1e1831d06d1 0x1e520aacb7702a9) (w 0x11f43ca423988da 0x12e43ca42538956 0x11b423e801c84ab 0x966028828284af))) (q (q (w 0x19743a4878b13c5 0x12842c284070e32 0x11f411c425d8676 0x15a418d84ec8473) (w 0x9c6255879484cb 0x5a213bc45d0915 0x9e60c582bd0b22 0x9ee235847b010d)) (q (w 0xa0e0ab8b770c69 0xa1e2e485d509dd 0x25ba14cc2e11399 0x1f3c3d3871b077a) (w 0x56e0ad817f030a 0x16e20aac5ed02a9 0x5544f6429b878a 0xe5c3ca860d08c6)))) (q (q (q (w 0x12cc318817b099e 0x1c744a5415585be 0x11ac23d8794853f 0x1a82151c9070543) (w 0x1e52156c1c3067a 0x190449b42b7895a 0xb4e161804a8577 0x1a4c59f830b0612)) (q (w 0xb5e25c800685ab 0xc4a16cc0c70fa5 0x1af418882e19352 0x134c2eb82810fee) (w 0x292a171c267034a 0x197c20442f78346 0xc4c56781d6861f 0x6943bb85d703ba))) (q (q (w 0xab20ebc1bd04ce 0x7b420342ad81ce 0x7b64a8894f1352 0xc560d283091339) (w 0xf64362871307e5 0x253c04b89be865b 0x1a4c16a86bd0bfe 0xbda04bc3d904fe)) (q (w 0x1c5438686d1007a 0xb0c02583f3007b 0x25c19682810346 0x99c18a80df01ce) (w 0x12e24c871707b2 0xa040d182d30079 0x99c38a866304fe 0x25e1de8a20807b)))))) (q (q (q (q (q (w 0x1d0c39e86a305c1 0x99c26981a509c6 0xb5659b80a085a7 0x169c0f142e18c5e) (w 0xcb64a8809e862b 0xcc6063899b0e35 0x8b219ec5c3133d 0xb4414f422d85ea)) (q (w 0xbdc140429f894a 0xdae2b780a086a7 0x25ea1bac21d0361 0x1f3a1bbcb9d06d6) (w 0xf641bcc331155e 0x21cc0d2888f04ce 0xde21bec00110aa 0x2aec59a437984ce))) (q (q (w 0x13a4275831b16d6 0x14ec26b85e70ace 0x245446882bb070b 0xe26000892106fa) (w 0x1c5c02180df0079 0xe96063871b0d92 0x25ec1cf845d0f29 0x22ec5cd8593035e)) (q (w 0x179c4188b370142 0x14e42438038874f 0xaec26b85e70ace 0xd4402580c70f9e) (w 0xfbc1d3893f0712 0x21cc42a8921000a 0x41be8915111e 0x12e1ec83a48073)))) (q (q (q (w 0x13aa14fc0e5053d 0x159c29c84e90faa 0xa8a1c4c4d70bce 0xde201cc0010072) (w 0xaea1bcc3d9034a 0x12c3e782c11406 0x174c42a80050932 0x248401c85ed127e)) (q (w 0xdf448a888f10e6 0xe600082a30002 0xa7a025c5ed074d 0xde448a429f84ce) (w 0x23444478855070a 0x13ba1bcc2bb1242 0x5962f384e902ca 0xa8a1bec29f111d))) (q (q (w 0xdac2d8437986f2 0xdae101858d173a 0xdac49b8a3110a9 0x144c1bc893f0096) (w 0x12e49088310072 0x14d448a8389126d 0xfbc1a888550a5e 0x21cc49080390096)) (q (w 0xde62be85b08097 0x29cc29682310f65 0x270c16780028463 0x14b40ea81a304de) (w 0x11ac0a3438584ce 0x82c1c28849074b 0x1b44331898904fe 0x8c406383f30e2a))))) (q (q (q (q (w 0xa54305861d0ada 0x8c613383d90402 0xe16088856f1619 0x21221d3c7e911fa) (w 0xe9c29687d9070a 0x205a1c2c51305e2 0x1fa447e811f08f6 0x47c23d8220874f)) (q (w 0x14b43ec8849023a 0x182c2e882a5074e 0xe1417482010462 0xc6c108411d853e) (w 0x47e27584e90c12 0x179c26b85671406 0xe2a08ec513023a 0x47440c847b08d6))) (q (q (w 0x476002829f12c2 0x220c23d846b000d 0xe243c0411d823a 0x18fc08e42119086) (w 0xfbc01c804b0422 0x212429688fc823b 0x16c41e685670443 0x2c32118c5130b6e)) (q (w 0x163c0d788190c36 0x474176863f0462 0xe402582110a26 0x179c5a2411d87de) (w 0x66c3fc852d103a 0x2be2118c513032a 0x11ac56a429f9446 0xe92174c90508f6)))) (q (q (q (w 0x14cc424838588f6 0x293442142e985d2 0x47431f82e8874b 0x1f3208ec0390096) (w 0x47a174c7b30a66 0x159c2f38a030bb6 0x2c3431f88fe823f 0x159c08f82b90402)) (q (w 0x21343798533123e 0x47446488210a26 0x246208ec04b0072 0x47c1b583a7903e) (w 0x84628982110462 0xeae42c85331275 0xeb63fc85330465 0x7400982fd02c9))) (q (q (w 0xb5445d845d0032 0x17b44bd839f075a 0x13642f384d70756 0x8462898211053e) (w 0x14b42d885671231 0xdac0d788590b1e 0xae428982310402 0xefe2c98b9a8767)) (q (w 0x13641d682d5035e 0x8441d9829f0756 0x241429388fc8423 0x22ec22e824c8757) (w 0x8421d6c5ed05aa 0x8044c7421187de 0x159c50182b9035e 0x144c3798533123e))))))) (q (q (q (q (q (q (w 0x249442686071042 0xe408e82110767 0x14b4434411d8096 0x47c43042119076) (w 0x12c01c85130422 0x14cc41d43c1823a 0xe41e083c990e2 0x16c21e0c11d0096)) (q (w 0x106e2b382010b1e 0x1ff410883c9035e 0xe428983c10572 0x474435811d0096) (w 0x214c1c4884a823b 0x14dc298852b0f12 0xe41f7811d06a2 0x14cc48f40398096))) (q (q (w 0x47c493404b909a 0x144c2968533121e 0x232c4958001109e 0x106c493411d8072) (w 0x213c2968533121e 0x209c08e82b9035e 0x24ac00085131236 0x14dc427411d8072)) (q (w 0xe44958001023a 0x24d406081d68073 0x99c0de82e3055a 0xf64439888f0bae) (w 0x245408ec92b10aa 0x8020ebc8d1023e 0x1fc452f82550532 0xa6641880db01ca)))) (q (q (q (w 0x193c3a48bb50625 0x134c36586cd129a 0xa621e0c267034a 0x5d419887cf090e) (w 0xf0414780e50fe2 0x223c0d28267037a 0x245442a83d910e6 0x75c49f88d1023e)) (q (w 0x25ec2e4862c83af 0x5d452f85ab0b4e 0xa3c16380e50fe2 0xf040de86071782) (w 0x21cc447893f04ce 0x14fc48a8855023a 0xa8a08ec8d103ae 0x27c32a41d78c82))) (q (q (w 0x1b8434e855b1352 0x5d4178824b0e1e 0xa3c16380e50fe2 0x134c0d283c11782) (w 0x6f4439826707b2 0x126c151409f911e 0x165214cc0e5061e 0x95417886310482)) (q (w 0x15cc14c87f102ea 0x24542f382d512f6 0x6f40eb893f013e 0xf64439888f04ce) (w 0x24dc42a883109ea 0x47c48a411d823a 0x144c28f851b126e 0x234401c811d10aa))))) (q (q (q (q (w 0x214c08f884a823b 0x145c00085131086 0x47400085230a3a 0x99c58c411d8072) (w 0xa9c06383d9111e 0x47443982c10f9e 0x212c5b6884883af 0x99c58e88531086)) (q (w 0xf64176883d0f66 0x144c08e82c1054e 0x428b851d0a46 0x148c41d803903ae) (w 0x47601c81d70002 0x2f0406382cb06a5 0x1d3423f86d10f9e 0x15fc3208503120e))) (q (q (w 0x1a8406f82ad1256 0x7b435e8267037a 0x14941ec8335111e 0x127408586ba83af) (w 0x13c41bf86cb043e 0xc1c12e89c30f9e 0x2ec0638ac9060a 0x256c1f882c70222)) (q (w 0x8042ed85f705e2 0x24dc2b384d51406 0x271448a85e703ae 0x5d4156870d0e7a) (w 0x1fc40de826703da 0xcd41ec837d111e 0x44629288311256 0x24543d3805f1565)))) (q (q (q (w 0x75e3038a0302f2 0x25ec0b3839f04a9 0x27c48a85e7166e 0xbc412581d7126e) (w 0x3943f8817505be 0x6f413386a101b6 0x20c419a83d9111e 0x126c0ad409f8a4a)) (q (w 0x6240ba89070fe2 0x27c49f415b87b2 0xe400288550222 0x5da04fc873023a) (w 0x7b4203893f0922 0x39435e87f1129e 0x99c350827f01b6 0xf64292888f037a))) (q (q (w 0x21cc0ad80c7066a 0xb040d787cf10aa 0x47401c809f054e 0x1484000409f9062) (w 0xe601c811d013e 0xefa04fc53d06d5 0x4460d782bf0142 0x47a08ec5e71229)) (q (w 0xf34488411f8a7e 0x59e08f88fc82b7 0x75e29982311059 0x7400980190e49) (w 0x244c28e890c83db 0x16c42c781ae843f 0x90626a82008463 0x234212ec31b1381)))))) (q (q (q (q (q (w 0xf045e042998a7a 0x50e28d8142855b 0x170c13582691761 0xcc629c8b0684d3) (w 0x275a171c51b05c5 0x12e40f643538b2a 0xefe0cf827c86fb 0x27a220dc0d516bd)) (q (w 0x12d442f44538886 0x99629f826488af 0x22ba22cc51b0e01 0x824357449d85f2) (w 0xbd617a859c893f 0x2712250c5230a81 0x4403c44a38a5e 0x12960e087fe80f3))) (q (q (w 0x5c2253c51b0e89 0x146c169417185be 0xc4e0d2831285a7 0xf0203cc18500f1) (w 0xb0413c43c18a36 0x12b619484ec84f3 0x2f0226fc2c71781 0x193c18944e392ce)) (q (w 0x1afc5d344eb9352 0xa44567808a89df 0x147e29f89708a2b 0x1402293c3c30025) (w 0x4640a94541959e 0xe421382a28233 0x15262be850e8547 0x1f1a035c06b0211)))) (q (q (q (w 0x74016454b818e 0x2132016c4ab03b2 0x766379884b0a2e 0x1536424852311fd) (w 0x154628e852310a5 0x154e42485331209 0x155642c85231249 0xe965268b050749)) (q (w 0xca20ebc1d70ff1 0x2232194c361072a 0xe22abc83d0a66 0x142a01cc2a30856) (w 0x87626b8331043a 0x2082151c97f11fd 0x23222adc81d0a2e 0x24322b2c52b0a2e))) (q (q (w 0x15962b288c70a42 0x66c41c858d1435 0x4c1814575832e 0x87a2bcc019003a) (w 0x1474464421f9146 0x12040a3457b919e 0x11ec5ad458388de 0x14ec2c5458788d6)) (q (w 0x12043ca458989ae 0xabc356459388de 0x7417e459d8552 0xc9c192838b0032) (w 0xe0cf8002864b 0x16862378481010d 0x1432686750199 0x16de1f087a48b4f))))) (q (q (q (q (w 0xb3e16781b71385 0x34606880d70ec5 0x19622dfc0e714b5 0x16762ce80bd0186) (w 0x2d62198c5e70661 0x2cbc4ac45d184ce 0x10bc2c945fd922a 0x14fc43c8b308bff)) (q (w 0x18062f48567063e 0x1b821f1c0c307c5 0x134c0d284a70b36 0xa141358a748b37) (w 0x25ec153827d04d7 0x18840df85590722 0x198c01c879d034a 0x17d43b389a90ee2))) (q (q (w 0x28ac5aa41bf8a46 0x2b52301c49b111a 0x1924302c46f0902 0x190449f46098b26) (w 0x18fc411460b926e 0x2e7c4f7460b8c16 0x6f437346158116 0x2e0406183128c37)) (q (w 0x1b3435f864f0e92 0xdda312c2670d96 0x13dc2fa43778222 0x253c3738769081a) (w 0x17d227bc6bd0d7e 0x148c31ac1bd132a 0x212c270898a8cbf 0xcec27c83df109e)))) (q (q (q (w 0x10240de81c10992 0x253c3738731081a 0x1da43b3876f129a 0x25ec0ec85590bea) (w 0xa9c15782a91406 0x212a1efc0050c0e 0x1ab442181a90c02 0xb2432c8335109e)) (q (w 0x16b420681bd0382 0x253c4d486e712b2 0x17d43b887670da2 0x7620d4c0e5000a) (w 0x30c0d487890c02 0x2d4413e80bb017a 0x57c07284f707be 0x6a613385e90936))) (q (q (w 0xaa450186550fd1 0x27ba0e0c2a7055e 0x6bc3f085911716 0x1fa405d8a030c02) (w 0xb1c0e08b5916a2 0x1b4433189a91782 0x6f42fa87710ece 0x181c0d487d90a46)) (q (w 0x2e0448641a984ce 0x246c153859d1406 0x9f406180028383 0xb240e08b5916a2) (w 0x25642df85b7036e 0x1b44331894f0dce 0xecc2fa87710ece 0x18cc3f5849b109a))))))))) (q (q (q (q (q (q (q (q (w 0x181c30f81a91236 0x1eca001c00504ce 0x1eb424d80e50cbe 0xe24280030f8e) (w 0x3943fc81d70c69 0xc41087d70936 0x280c23788168007 0x205a061c4810c0e)) (q (w 0x2ec25c837d0c02 0xa9c0d78b5102ee 0x12042f481bf0186 0x1b4414780db0cc6) (w 0x6f429185f50ee2 0xcd430a417784ce 0x17d43b389a902ee 0x5de16f8523037a))) (q (q (w 0x160c0bb846f0091 0xe00181750902 0xc0bbc46f0715 0x11bc25e40038902) (w 0x69431041a98c62 0xb5c04641bf8ab2 0x11bc00341c1835e 0xd2a001c0030902)) (q (w 0x66c2ba85110a7a 0xddc0ebc017032e 0x187c13ec5ed0b1a 0x164c13e800285af) (w 0x17fc2f483ff0c3e 0x14e410e40038c12 0x32c2fa421d8ace 0x9f6072861a8197)))) (q (q (q (w 0xdde237848114b9 0xc2c983b38c7e 0x2842c881a88007 0x130c1ff82bf035e) (w 0x28408282f08353 0x210a1efc97b0ade 0x394206827d066a 0xef446444e1929e)) (q (w 0xef43f044f78f46 0xef44be44f98f26 0x13dc27c84e10f36 0x1e4431884910992) (w 0x2841ef82630b4a 0xe40d4897b0ade 0x1cc43b384850bd2 0x11343c485f50ede))) (q (q (w 0x247c30188528353 0x13821efc94f0fde 0x20843eb81410936 0x1d9c36883df0352) (w 0x11343c485f50ee2 0x32c22688968353 0xeb412682c7111a 0xb5c41687ef08de)) (q (w 0x17a41ff81a90bda 0x6f44f741a98986 0x12e41be8049049b 0x6bc0e0808d0922) (w 0x6940a18048811b 0x25ec061846f0ab2 0x1da43b3894d011a 0x12042f487890bea))))) (q (q (q (q (w 0x12040bb844d0b06 0x1d9c4d48614811b 0x281c44685f5037a 0x11344298551119e) (w 0xb7c1ff808d123e 0x23416b8604811b 0xffc2c986490352 0xe00185ff0bd2)) (q (w 0x23607289f90be9 0xe2c980030765 0x1d9c368894f16e5 0x30e29685f50ee2) (w 0x16820d4cb690be9 0x28403340038006 0x24d45c041c1857e 0x50c3a186a30cc6))) (q (q (w 0x99c28d81a505a6 0x27cc5ac42bf837a 0x166a169c267057e 0xdf60de82bf0b3e) (w 0x1a8414785c10a81 0x11dc2378b3c875b 0xe00183b38902 0x2c921efc4311189)) (q (w 0x6f428c44e18956 0x13e607280c289ef 0x14bc0d3830d09c9 0x14665b8857a89cb) (w 0x21fa2a0c38b0601 0x2d2c3b8866305a6 0x237443188450c0e 0xc01c83ff05ae)))) (q (q (q (w 0x13de27b887e8af7 0xb7c43f89590fc5 0x13dc46e8b9d058e 0x1dc43b386d11352) (w 0x21142bd86811696 0x23a447180030072 0xe4001863f0c92 0x230446c88e5085a)) (q (w 0x13de01c800311b6 0x13dc01c80030b0d 0x1d9c24889ee89ef 0x21fc5a58631037a) (w 0x280c46e81af0b22 0x238c30382d505ae 0x18fc324853711d2 0x13dc2f3881107fe))) (q (q (w 0xe400188c1085a 0xc46c884511ca 0xc01c85870072 0x1a8c0de83b885af) (w 0x1d9c4d488630773 0x14b446f8b570ee2 0x27c46e884511b6 0xc01c881105ae)) (q (w 0x192447488e310fe 0xc46c842f0c7e 0x14a41be409f8072 0xe404f88e486fb) (w 0x1754033409f8006 0xb5429f811f0a16 0x23a44718421166e 0x2044308863f0c92)))))) (q (q (q (q (q (w 0x19e2f384d911b2 0x19c01c800311c9 0xc01c82d7013e 0xe00180390b0e) (w 0x47c0ad825b035d 0x27e27182d280cf 0xee20adc42f07bd 0x2f02169c1a514f2)) (q (w 0x5d417842d7962e 0xc0c4c343df85be 0x640098325003a 0xda2210c48108de) (w 0x6f40d444e380de 0x142e2268b3089ef 0x6945ac826b0ef1 0x14a629d837084d7))) (q (q (w 0x532144c0df0511 0x184334865107c2 0x16b41ac835d004a 0x2352030c005066a) (w 0x4a0a6c9250a42 0x2b42d3457b878a 0x241c21688d08b37 0x2e042ce8b58885b)) (q (w 0x133423184888b3f 0x12260548137072e 0x169625784430831 0xc243fb85c5133d) (w 0x1c222d6c1a50a5e 0x17fe00c8013003a 0x10f61f2843d0831 0x17fa300c5cf0831)))) (q (q (q (w 0xbf22ffc46b08f6 0x26cc1f946038062 0xf142cb82188c0b 0x6dc5e2421983e2) (w 0x245c0f388d28c13 0x107a0f3c90911ce 0x172c11d4615869a 0x141c02981c88477)) (q (w 0x17644fd461b8a12 0x1b0430c45d98ba6 0x18ce15980c704fe 0x18d60d1830b1339) (w 0x197e2e485d502e5 0x6660cc819b0bc9 0x2382333c309151d 0x2b5402482fd040e))) (q (q (w 0x110c00c801d0026 0x23dc29688ec8cd3 0xe45ad466d908e 0x2c5c4e1466f9556) (w 0x19e62f789b48ce3 0xd3233ec1a50da5 0xb44149467f8032 0x99c4d781bd0ee2)) (q (w 0x12400384371696 0x7b40098a5d028e 0x11ac23d82a104f6 0x19fc078829381b6) (w 0x1a06222847b08d6 0xb9c2e78a650b29 0x19e420c80a105ba 0x161a173c5ef146e))))) (q (q (q (q (w 0x111433f82e70d02 0x2d4a173c46b08f6 0x74009829300e2 0xb9c25785870032) (w 0x11fc23d84450312 0x1c4452e42e788d6 0x36c4d784af0da2 0x17d45a984190ee2)) (q (w 0xbfc180853704ce 0x51c003843700e2 0x7b400c801d0026 0x6242c382a104f6) (w 0x11ac23f847b088a 0xa4a038c2e70be2 0x2e1c20c85ef0be2 0x741c582ff0602))) (q (q (w 0x1114265820f0032 0x13ca107c46b08f6 0x2d440dd80dd0552 0x6940cf89c3051a) (w 0x272c36886630346 0x31c16885f50ee2 0x10dc3ef853704ce 0x51c003824f14ba)) (q (w 0x7b400c801d0026 0x27d425782a10bfe 0x11140c48005099e 0xa4e235847f08f6) (w 0xfbc107838b00e1 0x9ea038c46b08f6 0x161a038c0710526 0x1802038c07108ee)))) (q (q (q (w 0x18f43ca420f8b92 0x297456a846b08f6 0x1692149c46b08f6 0x81c14982e78bde) (w 0x6400e838b0602 0x1c4235847b0026 0x189416889c28527 0x205c0de87df010e)) (q (w 0x19a412781470962 0x166423f809b136e 0xbf41738a5d0526 0x640038301040e) (w 0x11ec1c58013003a 0x1e0c4846b00e2 0x24f2038c5d304bd 0x97e001824f8c76))) (q (q (w 0x3c420f8465097d 0x255402981128527 0xefe15883be897f 0x132e17f83010831) (w 0x1432279c43715e5 0x17c41a181970336 0x12d4043450d902a 0x180a2d2ca010b0f)) (q (w 0x63c2238367009e 0x19ca2ffc3430be2 0xcfc24e86f1065a 0x20640038834865b) (w 0x76a300c63f0c6e 0x1a8c0d081430412 0x50e3b4894d0ee2 0x1d54147826d0ce5))))))) (q (q (q (q (q (q (w 0x419683411506 0x6863b886d10ece 0xa2c01f80af0f75 0x129411784a10522) (w 0xfe35186d1037a 0x2be0cd8197142d 0x662104c5670661 0x133a0ccc3e50bd2)) (q (w 0x181c0cc432d888a 0xcc619983588333 0x20321a0c5ef0331 0x65428985210b16) (w 0x15cc27846038336 0x179c0cd81950636 0x19e625a838a8ce7 0x13c2340c6071405))) (q (q (w 0x66c0ca85e70ace 0x203413287388d0b 0x6c290851d0ab6 0x13d40ca80170022) (w 0x115c223834c8d0f 0x17bc00b838b107e 0x3042a346898cf2 0x70c19c85028a8f)) (q (w 0x1a3e1ee83f28d17 0x13d4344863f1071 0xf6c117898a8d27 0xfcc41388070b82) (w 0x2d4414082970416 0x25b43b8866304ce 0x17d43b389a90ed2 0xa063228834845f)))) (q (q (q (w 0x8bc06387b1090e 0x3b4349838d0d0e 0x5c00d80110e76 0x24a409980d8852f) (w 0x54c0788091069a 0x6c22284b102ae 0x2460fc80170022 0x24440c82971061)) (q (w 0x1f5c0ba84f5058e 0x3b400b801b0e76 0x1fe2048c3ef0022 0x24604880d99782) (w 0x20c4099c5230be9 0x2444a887670e42 0x24600880170036 0x55e27a86030ab5))) (q (q (w 0x162a14bc4b70715 0x156e0cd81950a7e 0x22c2bf8739069a 0x5c008801b065e) (w 0xe7c278457f89ea 0x3c425b8297064a 0x6542f587210afe 0x2c9c41c84410336)) (q (w 0x6c00888b702ae 0xb4c3fc4297802e 0x26a414b857f8e46 0x1dc43b48767129a) (w 0x4445b81570bea 0x24439580170036 0x4400d873b01da 0x7a048c7d7002e))))) (q (q (q (q (w 0x191440c40ed968e 0x2ec20d80ec852f 0x3b600b80110036 0x15c5e080090941) (w 0x206422581090e42 0x6c0f982c50c8a 0x5d40fe80170022 0x198c07686a30da2)) (q (w 0x20d40ab85f50ee2 0xa5a004c26707de 0xc41a800908f2 0x2e4a004c8310fae) (w 0x1c840ab85f5037a 0x5c008801b116e 0x99c00480db03fb 0x148c3fc40098122))) (q (q (w 0x204441882c58002 0x7f2004c0910012 0x1cac133881501ca 0x24600b801b0022) (w 0x6c4068b990afd 0x25340ab80170022 0x106e1a6843c83fb 0x5c14b85ef095e)) (q (w 0x17bc0cc883509ea 0x1d9c4d481fd06a2 0x55c2fa87710ed2 0x17bc0cc883501da) (w 0x17d43b8866304ce 0x44395809102ae 0x20e2076c0170036 0x24407681578c02)))) (q (q (q (w 0x6c00888b70012 0xd4c0624091802e 0xb1c16887370bde 0x1cec00484f503f2) (w 0x4445b8091058a 0x36441680170036 0x14742fa87710da2 0x6c00888b7105a)) (q (w 0x99434440ed802e 0xb4406d881d0e6e 0x26a45e0828f05a6 0x1da43b386d1129a) (w 0x6f409985230ee2 0x13d40ca80ed0e42 0xb1439d800904ce 0x6c00888b70122))) (q (q (w 0xd3421140ed802e 0x6662f7862f0bba 0xdfc24382511069 0x32456487b1093a) (w 0x19e41c6822f018e 0x3840a281490332 0x13d4413880701b6 0x1c9429085f50ed2)) (q (w 0x6c1688737058e 0x1fe20ccc011002e 0x99c0cc828f037a 0x244162873b0012) (w 0x14842fa87710da2 0x4445b80ed0e4a 0x1b4406c80170036 0x1c9429085f50ee2)))))) (q (q (q (q (q (w 0x6c00888b701da 0x192440c4009802e 0x55a048c0c5000e 0x206421a872b0682) (w 0x6c001873b000e 0x28fc06cc0170022 0x10dc20d872a81db 0x5c008801b06a2)) (q (w 0xe2c230862a82af 0x55c4068b130b2a 0x62425784cf072e 0xa5c2f7842503f2) (w 0x4400d80ed0e6e 0x36441a84f5002e 0x11a423a838a81b3 0x1cac0ccc81902af))) (q (q (w 0x36440a82c5085e 0x5c008801b03f3 0x1ff40a088310012 0x50616288148013) (w 0x1cea076c0ed0be9 0x6c045833b0c02 0x26a42c280170022 0x1d5c00480ed0ece)) (q (w 0x4445b87210a46 0xa02076c0170036 0x287434488190ce6 0xcbc19d873b088e) (w 0x2034076873709ea 0x1dc4368828f01b6 0x22dc0de876504ce 0x1d9c4d48abd103a)))) (q (q (q (w 0x5c00887570e42 0x20420fec0090036 0x9942ad86890282 0x7f428185810e72) (w 0xa3c55e80db103a 0x1dc43b386d11352 0x6f400484f5032a 0x99c45b87210a46)) (q (w 0x3b439b87650eae 0x203400880170036 0x5040fc85f48283 0x6c45b87210a46) (w 0x1cea0a0c011002e 0x4445b843101b2 0x3660a0801b002e 0x98c1e585690b69))) (q (q (w 0x17c39d87730d12 0x170439c835d170a 0x15f42c083a90762 0x140c28080db103a) (w 0x26a437e828f157a 0x1d9c3b786d1129e 0xccc06c81330ee2 0x99c07687370282)) (q (w 0x1d943ab81bd0a46 0x13d400488b70e42 0x2600b80110036 0x1d8206cc4af0659) (w 0x5c008801b0012 0x1af427586c281db 0x5ec4fa414184ce 0x22dc00180c483f3))))) (q (q (q (q (w 0x31600b801b0022 0x31439d8091116d 0x24600b801b0022 0x31622280f3134d) (w 0x2f0a0fec63d116d 0xe040fe8737095e 0x8be45b8091070e 0x106432484451679)) (q (w 0x1cdc2f788b7045e 0xe0417f838703fa 0x1e520fec0910602 0x2aac00187330c86) (w 0x2441c3838103fa 0x8be2548b4283fb 0x24da128c0031279 0x35c1fe42818a6a))) (q (q (w 0x2b5400981fc852f 0xf0c106801d058b 0xcee1598b1a865b 0x25b44a681fb07e1) (w 0xea60de89d886a7 0xeb21d8c4b7107d 0x216220dc1bd066a 0x250221ec8d50a6e)) (q (w 0x29721bbc64506ee 0x242a275c47508d2 0x23a449f84eb06ee 0x2b8c22e832486ef) (w 0x14765e0892489d7 0x14d624184710025 0x1fda2bfc3950b69 0x118c092458189a6)))) (q (q (q (w 0xaae1558608824b 0x16021c7c38f062d 0x12a441f4581834a 0x16161a188e08953) (w 0x24fa09fc13f051d 0xc8414b458b886a 0x162e2c58376852f 0x134c22c81bd1355)) (q (w 0xc340a046018a36 0xc361338b590c02 0x340368529069d 0xa6e2b8829a8a53) (w 0x107a300caa512bd 0x4c103460381de 0x11741cb8086840f 0x1a1e06981088ce7))) (q (q (w 0x1a2607a80ef0ec9 0x21a052c3cb0149 0xcbc0624693878e 0x17c25046958116) (w 0x16bc12d85968d2f 0x1a6e25d81708d33 0xde234cc6990b71 0x14c11e43798ab2)) (q (w 0xbc2029c5070a12 0x18dc43945079672 0x18b2350c03910ea 0x21c352c2dd0c1a) (w 0x12fc55f858d0392 0x21dc07485ed0406 0x148c430886b0d42 0x429682110a6e)))))))) (q (q (q (q (q (w 0x3a62cc88730ffa 0x1ff41018abf0b49 0x169632288668423 0x7a42b684af10ea) (w 0x17bc3fe829b0b72 0xf14074886510e6 0x219c4d180d88d43 0x2af401f81a08d57)) (q (w 0x26a45da850f0a02 0x1da43b38143129a 0x1aac21a85f50ee2 0x1a8429f886909a6) (w 0x21b442e838d078a 0x216c0de83510b32 0x21dc108886b0a46 0xfe43980e910ca))) (q (q (w 0xf4c2be832f1571 0x50e0de85ef0a1e 0x50c4348b3702c5 0x10d42fa87671352) (w 0x844435852310b6 0x17bc2c381e910e6 0x50e3fe80e910ca 0x68643383cd0d55)) (q (w 0x6741f4826510d1 0x92c0f181db0afa 0x1a8c4d48143007e 0x10d42fa87710ece) (w 0x21ac0de85230342 0x17bc3fe84470422 0x216c074886510ee 0x1a5c3cc403f90e6)))) (q (q (q (w 0x92c101826310d6 0x2b0a0a1c8730ffa 0x16d45a984bb0b22 0x2041d1868903d2) (w 0x2a4053807f00f6 0x17c3cc81850796 0x17bc1f787fd00ae 0x18ba03dc0e910ca)) (q (w 0x1f6c4ae84bb0bba 0x9b414582c70592 0xc2c428407f8bde 0x1ad434880970612) (w 0x1294102807f0d52 0x21b40de84a103ba 0x26a43b886a30da2 0x17d43b786fd0ece))) (q (q (w 0x1fe4398537086e 0xed42da85590cb5 0x14e443489cf06be 0x1fc435858d0732) (w 0x1da407488650b32 0x50c03d876f0dfa 0x10dc2fa87710d46 0x1ee43088730a6e)) (q (w 0x1fe43383c70d55 0xa7422d80ad08a9 0x81432b86a70c9a 0x12840ee868d094a) (w 0x2174185835710a2 0x1a8c368876f10da 0x26a43b4896d0ee2 0x14dc21b85f50ece))))) (q (q (q (q (w 0x194a040c333037a 0xfd43818935015a 0xccc1458081155a 0x1a2c2e185bb0b82) (w 0x6f427f81a90a06 0x16d42be858d10d6 0x21b442e88690ad2 0x25b43b886a30da2)) (q (w 0x17d43b389a90ed2 0x2061c68537086e 0x16d42dc858d0a85 0x61408380a90746) (w 0x136418480970f32 0x1fc03d83970102 0x1dbc37e80e910ca 0x17d43b886a30286))) (q (q (w 0x21844398537086e 0x1ee43b885b007e 0x150c28783790ccd 0x1fe26c886110d6) (w 0x1fc2c689b502c5 0x16c2040c8610a6e 0xa42053c58d0a72 0xb1c306867f174a)) (q (w 0x17bc318862b12a6 0x36c1978456815b 0x15f40d48503010e 0x29c43581bd015a) (w 0x161c43085370ad6 0x1aac3068692810f 0x1fc0408b2510ce 0x161c0f4808710d2)))) (q (q (q (w 0x25344d4814300f6 0x1da43b386d10d46 0x14dc21b85f50ee2 0x1ff442d803f10c2) (w 0x219443b85ef10e6 0xf14508403f81d2 0x96c0d7824080f7 0x20613980b880ff)) (q (w 0x2d420e84670bc9 0x2dc2f240878166 0x21c1fe846109d6 0x135c2f885eb07ca) (w 0x29e2b4809c810f 0x3c04340ad864a 0x2ba4382834c810f 0x21c401f883a8167))) (q (q (w 0x168443186490c7e 0x58c01fc27b10ce 0xd2a05bc867016b 0x20ea05cc955097e) (w 0xf22074c8610a6e 0x2de05b80e9079a 0x2fe438803f017d 0x17141ee8609051d)) (q (w 0x11845928a4281d3 0xfc43a86730d26 0xfc43a85a5017e 0x11a43498a40817f) (w 0x2d4433803f10ea 0x29041e685a48287 0xb1c03f10ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,2072663),(2,67),(3,16980386007),(4,1335399),(5,1805979735667294212),(9,14631403653),(12,14631403655),(14,14631403667),(15,702641815212294172),(22,1148541615004549172),(23,11544076425),(24,8560262142083443769477),(28,16979255381),(30,31149669887231648398653689182141701081080587763718),(31,16979533876),(34,138553096503420),(36,126458468597862),(37,1080990362527146086),(39,9076770979996205637767),(41,9076870068535266394289),(42,64987179143083960426365063),(48,3992298951315386838975489700960858756692115472),(49,68010047270111171421732997),(51,9335137994716411928738),(53,7969714098256210960517),(56,1130522268155822230),(60,837764648178663557),(61,8892375604549394178224),(63,1139543212245262498),(64,7748474768760792842387),(67,571997517233665424539738456211),(68,102761941677043808547020837),(69,108202919607636518030991401),(70,299612925046756257342188609567),(71,57430433512784046031290513),(72,1335409),(75,812120101421584147895967621137),(76,1135030259520774240),(77,1085491220154228896),(78,9003096605238333579460),(79,5132068673491790788065318878486569),(80,140200551743650),(82,72845344585069535083765900),(83,9003096602489420095684),(86,73753367367593330296398029),(87,1071983719337214115),(88,124824616379946375282081811),(89,631423777459952433327488295112),(90,8120967220),(91,114907086135348),(92,9408924972111030304968),(95,127007619751988),(97,2454421654342791547861161648398358),(98,123709488152735),(101,299612924825390811113144623135),(104,1008923424519667808),(108,1148541614467711136),(113,102266259734690),(116,421967748977118179136229941496194114174980),(118,1884323),(120,999917878962077846),(136,1148557008704086178),(137,1148550411634647206),(138,11363433064927097757716),(140,67103463518288104782012566),(142,139104663568484),(143,1139543212245459132),(146,102265185853586),(148,10921269719486788083750),(153,1693419987257720873),(159,51513345196991508016042107662359568404),(160,93393320049403090404974596),(161,117112015102004),(163,14631403560),(165,131949516300328),(166,9371981927318366920809),(167,7785431311700773118084),(170,9408920465211995185272),(171,15101239459),(173,1008916275814670423),(177,114912454975540),(178,9335097462319832662148),(179,76473450430185653370912864),(180,76171219038349435975631020),(181,1148555360108077246),(184,77078097884006441846825117),(185,623995533130310267332200071364),(187,139102516773027),(188,1148550408748392593),(197,103915527094429),(198,125908377215123),(199,127008023060627),(200,1085491220154351761),(201,104466222547101),(204,14295523424),(214,123160269340830),(215,139100905914530),(216,11544076420),(217,15302172804),(220,2150190453584585897409895756611588),(223,71633319388158909175210025),(224,9408979023553701060770),(226,77078097798411661318832287),(228,11678310534),(229,15436464295),(230,15436406918),(231,126455515504774),(232,8301940144665397461127),(235,74357830308926941518127230),(236,126459139006569),(241,9408947495607328972962),(242,604183655986736918782690263188),(243,623994622598536329341751165000),(244,9408947495606255190178),(245,1040449725517078678),(246,119860459274312),(247,38085074311364760144543774),(251,140202632265839),(252,1013428677844271263),(253,107598235323379625314820132),(254,80273342496881),(255,7674750854956036792462),(256,132503634845858),(257,1148550411634221218),(259,8043748802220925706402),(260,1139543212379906212),(262,1013429776953188487),(263,1103503968993730758),(267,631425591254555267487008948396),(268,628946386297930151885490462885),(269,1085498367650955437),(270,9335151512112766689469),(271,1080990369707925609),(272,1026943868463816800),(275,8892186430823780860064),(276,1387177408666705956),(278,262470492295739760873408970758),(279,74357239927539943622721671),(280,626470506366942365417469247650),(281,734156016010969188),(282,1148550411634589855),(283,10805313564),(284,15100780664),(285,9039760383413524357277),(286,11879637126),(290,9076843046387410583686),(294,8376892688969730191000593328693289),(295,138546988908641),(296,8322482263),(297,1148541615004164216),(298,1148540514217484408),(299,15100780691),(300,8191250673024489439367),(302,76473561146694288360972489),(303,69827042222167),(306,1085493418036633764),(308,487301963811353665401371977905545115148292),(309,567642165411583764375971453972632524103686),(311,1396163716931960851),(312,1148541615004549240),(315,1008928926306238620),(316,631422266376491896438263136413),(317,16980385844),(318,1022569605757963434224976732191),(320,1080929888313614377),(321,42374213577184149730500987348122329238),(323,1112516666678870180),(324,14647106643980540108804),(329,628947897159993720095179522198),(331,9002984002601856082053),(332,1085495618804056136),(333,8892375591354986004653),(335,131956697145449),(336,16980385912),(337,8486529217774857560160),(341,170158797070203461017491916287379673071620),(342,257522661737839316826474324009),(347,1013432525396369528),(349,131949919141985),(351,3984960646211910934569),(353,1842008532686258180),(354,1080983771027751046),(359,11437553313092724973609),(361,8783169831047536958241606363160617),(362,1148557008569884834),(363,13909308936427172962345),(364,9371648620261259255829),(368,77078356178969069063225506),(369,314467903544966805623409025044),(370,1139548161256030396),(371,9408852905719624179910),(372,1080949680596918300),(375,1148555359906750654),(377,80273342496835),(378,30225949719762040749342724),(379,421971238626495623837783361260723659489286),(381,1085494518890438791),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(390,255046176163273525740431646761),(391,232759326963785807757710770198),(393,7261835529744121302002566739337220),(394,9408947495606993428642),(395,11953940565911115702276),(402,125908712857797),(404,954878033323925636),(405,1026932878649892996),(406,1080987620258488521),(408,812120101642945080629511397444),(413,37782178872765186451062813),(414,2109620689267213718252972486721556),(415,12027664488512367419398),(416,1148557007630540963),(421,117661167575174),(422,126457260597382),(423,126458200121478),(425,1032473428561955796015093678116),(437,9408979020804318355618),(442,12684927108),(443,17046683732),(445,123709958062288),(446,4169428086949006450729),(447,15053020595190753755202),(448,923326993851793540),(450,16980385832),(451,986377388634980484),(452,9335137995816192082120),(453,14631403683),(455,11953940565911451246596),(460,1085498367650930864),(462,108202698242201285109932073),(466,131954818097257),(467,1144039658134380649),(468,11437445226701668032534),(469,8855464099249048592480),(470,2109625641027444592700024500305942),(471,11363577185613537157125),(472,9076784491345179041942),(473,16980287584),(476,8783169755489673232327282944024617),(479,11363757328498919055401),(480,93997782959226897801060393),(484,131949516365876),(489,13208413748962578186278),(495,140200350449823),(497,11363649242107862032389),(525,2109625641027444606210823382442006),(528,1139536614101852324),(534,1008916275747561559),(542,1144024264971591785),(553,1040455223679312073),(555,1148538315932745878),(556,13134545706772720951337),(580,343040685466027991641699281211697637982344),(590,32039670540121858879045636),(591,37480832969660160073408558),(593,107598198429891477224464425),(595,33249260523574189116170278),(596,9076811514592278274198),(598,584377824689800799288105926788),(607,1148550411634647175),(613,609133602681357510002217107588),(618,1139543212245352635),(623,11437841569857290018857),(624,9408965510005369086171),(625,7969930299079227113617),(626,13134536697924534214661),(630,1062977070777794724),(631,1878104952019501076),(633,812125239614630480494455209992),(635,299614738804488115303301324822),(636,2454421654342791547861161648398367),(638,13208337187768711651407),(643,93698687788626974869962774),(645,1031441426750709908),(646,1044962120633180246),(647,13208364209366676987945),(650,2231322579062277784231813463719958),(652,1080990367828877417),(654,767599599632551060938045169705),(655,76473561187226685007274180),(659,1013429776953188485),(660,567041827883106678663689044101),(666,14295474309),(672,8043730787818724704388),(675,14647097636781151133702),(676,13208945173718607781929),(677,8486204891529061244949),(678,1035951067718557792),(679,9408924972109151125670),(680,131949516365927),(681,1080987063992262752),(682,1144040757646008425),(683,131949516365878),(685,1085493418573504675),(688,13429734148748914294828),(689,13429788193594314162220),(690,1035953272043544681),(698,1085495069048594558),(700,15235498188),(701,1085487370991116421),(703,8892402629995449065648),(704,257522661737762750684671057940),(705,16980287528),(706,72846304040972139433107652),(708,1040457422299799716),(709,139646433239129),(713,16980287608),(714,131957436235950),(715,139654017630382),(717,3099179117818564100100),(718,262463237855265752723526688774),(719,51177428023221085351112044226535464966),(723,3099179116718851145732),(726,250093509865237177021342490644),(731,12617996333166656675859),(735,11437373169107428777991),(739,1945622115810689074),(742,1085493419378811013),(744,11363649245956488470569),(747,89767428043307229095829545),(748,9113547359708362563741),(751,139104060145843),(753,1022421581635739802),(766,37885431984442847977926585437865189407),(767,574474001627545014367587459234),(768,36574064795469741510295622),(769,9076770979996205891731),(770,102770058257956385413570580),(772,2150098843603716459575852614696964),(773,17047617633),(778,609136020532996765652469596294),(781,9076870068535266394286),(784,4464598511229095051300),(786,93997782959210404992327709),(792,140203706269886),(793,37783433354946639397535773),(794,1785062519713698277407021433257989),(796,138546988908657),(806,1751936540138848260),(807,3481897),(808,1769950938648330244),(809,1787965337157812228),(810,886396201694690895436865437737),(811,1751958533056086060),(812,1823994134176776196),(814,3514711),(815,76171440408285519812329668),(816,3514653),(817,3547445),(818,1860016886029533206),(820,557138912068608917525509308518),(822,125358687723606),(823,1139530566855196876),(824,1697891148070559782),(827,2941237),(828,1148540514956050595),(830,31133566403654605366173704),(832,1148557009375502524),(833,3547421),(834,1139543212245418147),(835,7969714102104635801733),(839,1531272257522008083),(841,1085491219885858868),(842,7261659776110605797251718872227881),(844,9372031486712591728848),(845,77078097884002593556127901),(849,3547433),(850,1148553160883396783),(852,1783483730447679532),(854,1819512527466643500),(856,9408924972109419585698),(858,33853833920188962826453008),(863,3416373),(872,3547447),(873,31133566403654604560826376),(876,3350845),(881,3187015),(883,124825059259460919339827222),(884,9408924968811622899871),(889,1035953266741813289),(893,3481929),(894,3514697),(895,9076770979995400183955),(897,14610298737421724516418),(898,9076798003793396162695),(900,80273342496875),(903,89464348029142593159110694),(905,3514709),(907,3468384250459064549396),(909,12544182333624451244061),(913,1026900988382969956),(914,900800198816596040),(917,954843394345042004),(920,3514721),(921,1134987379439861884),(923,1143994578694602878),(924,1080944183911415920),(925,963850593599782998),(927,107598124629397786098835497),(928,3481957),(932,3481959),(939,80273342496822),(943,1860053722890649650),(944,1035908187637710950),(945,1008886589873487968),(949,119303454769224),(953,657604719426961424),(956,126034354072493372836585513),(963,3383679),(964,126457259958377),(970,14631403640),(983,4464566977784292458569),(988,7969930299079227113605),(1002,116561655931045),(1007,711649014467035166),(1019,257522057164172478927826354196),(1021,886458763938104537795170590758),(1026,8892402627798036652237),(1029,139654890127481),(1031,1144039664711049316),(1035,125358956970084),(1042,116558702747783),(1055,9076798003793396162710),(1056,963886881912594521),(1098,8781695141207319584934),(1099,1080989268317249641),(1100,9003056068993060733060),(1101,8412670170691841892436),(1106,72846340934460285912645768),(1107,9298185943824139755625),(1108,26296424243129542303277076),(1112,228706539602008),(1113,139646366318689),(1115,80273342496888),(1153,9298064316948259307644),(1178,10920940888539839766533),(1185,954873080286290009),(1188,1008923978503233625),(1190,3416421),(1191,3383639),(1192,3383607),(1194,1148550411634647238),(1195,1396149973036736534),(1196,11437373172956055117855),(1198,1148536666665402527),(1199,13208364209916567396422),(1200,10805313566),(1201,1148505326489878670),(1202,76171551115762207072157726),(1204,2287643992259098345492),(1206,3416405),(1209,74357498236005668642955430),(1210,8523368657784919367830),(1213,1148557009576886460),(1217,954868135906754644),(1218,128150748948012475185659933),(1219,9335083949869669785764),(1220,1387138925356941332),(1222,7933005284632488460420),(1224,3088693),(1227,8560262140434176327816),(1230,217903139613466041255649902612),(1232,62871706577752443885592712),(1233,10805313588),(1234,117658549485654),(1236,3383655),(1238,1148541614534819999),(1241,1387154318989631508),(1242,1148557009711120606),(1244,1144034165810765945),(1245,1387141674270367780),(1249,1396149973036736550),(1251,1148555905367113890),(1252,12544240882069076066377),(1253,13909241395077011767316),(1257,138554572218465),(1259,1148557009711120574),(1260,1396146124611698710),(1261,89464237222577360865640456),(1264,9002984003701568995476),(1267,631419243840446821342454792354),(1269,138546519089249),(1270,1148555360443572383),(1274,8302007728900270194847),(1275,1144052852139696225),(1278,999917878962077855),(1279,1035937873579024425),(1281,1139548160853319868),(1283,8855401035659521876039),(1284,1135023662853726292),(1285,1135017065783959624),(1286,36573843362453022361042952),(1287,139654889152566),(1289,139646366318705),(1290,9408911461310067622054),(1292,8892402626148500578480),(1295,628941852198629024707126280264),(1298,139654889152609),(1300,4990042280206309504225031604060308),(1301,1080950779504418839),(1303,648584323548848157),(1307,1148557008100319422),(1308,232759024658503399257558917151),(1312,131949784932404),(1315,138546988916788),(1316,1144037459044016224),(1319,1134993975838171159),(1320,9261364533069014925476),(1322,9298185943824139460677),(1323,1148540514956050552),(1324,140204712845471),(1326,139652608131198),(1327,1148521270884958367),(1328,1080987064260829280),(1329,9408965508355497582782),(1330,9408979022454189424813),(1331,1080987064395047008),(1332,1148521270884950173),(1333,1135030259923492960),(1334,107598382910851807147368453),(1336,8523395679932775022793),(1339,9076798001594171465878),(1342,11437229051170506792998),(1343,963880279541031001),(1345,13208337187768711176199),(1348,9298163434072474353694),(1350,9408924972660920287408),(1352,1148550411634589886),(1354,9408924972110828986569),(1355,13135104156977221902372),(1356,9408852910117939150934),(1359,1040449725718405270),(1360,9076798001594171441302),(1361,5111771402567281864138860839272596),(1365,119861130395734),(1367,16979828856),(1371,812120101569158100485777981445),(1374,13208332683068297371689),(1378,72846304000439192561197192),(1379,1085487370991116408),(1382,9261373541367982907558),(1383,2941239),(1384,1616826354777866278),(1386,131956026736752),(1387,574473094970082794893887996036),(1388,53498768002128574111096840),(1389,574473094970082798742581878982),(1390,9408965512754752176350),(1391,1148557009576632508),(1392,767589927709886204974876516390),(1393,69823657410009289765077124),(1394,9408965512754818957487),(1395,11437445226701466550279),(1396,1148538315999994054),(1397,77078097884011393944461510),(1399,1932090974889607188),(1402,126457260597385),(1403,138546586066984),(1405,103367622112502831582208031),(1406,119311306784854),(1407,8389402664),(1408,86321663099000),(1409,139653010940062),(1412,9076770979996407218326),(1413,124523196739434889154707464),(1415,12544240887016878317588),(1417,8892344075504382976160),(1418,1026938368556441637),(1422,299610809094503501972048855069),(1425,72845344589573134576918664),(1426,1148555360108077278),(1427,140202162692255),(1428,1148557009710727279),(1429,8523368657784919343254),(1432,8449581680390569533588),(1433,1148548761964232863),(1435,140204712960173),(1438,123159933714528),(1439,36875853429412795251048468),(1440,9002984002601856114836),(1445,1693419986250965033),(1446,936845489248256136),(1447,70126220906298579530875015),(1448,1387141674270367764),(1451,1693419987123503145),(1452,11363649245956354228265),(1453,119860996178004),(1456,70126184012817579743191236),(1458,71939646596776409286623366),(1471,626471413061271037147977580700),(1472,11363649242107862130708),(1473,107598235323386772274618404),(1480,8560329705974398500998),(1486,1148557009375518910),(1488,126457260597391),(1494,1148550411231764639),(1495,9076870067985174806567),(1501,9076870068535266394247),(1504,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba422f822f0699 0x21dc26686930bde 0x21d4322863710ce 0x29040b180bf007e) (w 0x218a01fc03f10ea 0xfc43280010286 0x2b9a01fc873016e 0x17bc17040b79506)) (q (w 0x50e0348368817f 0x58e20a839b06d1 0xda40a7c06d029d 0x6a631485b48343) (w 0x7a201fc03f099d 0x70453242058bde 0x2caa108c5ef040a 0x82c273422f8692))) (q (q (w 0x9063068adc8417 0x198c06389b30e35 0x9b6397896d0e6a 0x9ce20f836315e9) (w 0x65404882091059 0x22da170c835053b 0x7f439c43578c6e 0xd8e048882c86bf)) (q (w 0x211a1bcc60f13cd 0xcea1d1c8450072 0xa0446843e987b2 0x23da140c3a510aa) (w 0x51a1d2c8e50072 0xdc21fac46908ea 0x1f541044455878a 0x66204ec567013a)))) (q (q (q (w 0x208454a880d0872 0x244416819b0012 0x1c9454a88208413 0x82440884370012) (w 0x66c00b80110036 0x2d32104c091105a 0x17c1da877304c6 0x1bf4279835900ae)) (q (w 0x2541848b570ede 0x144c197880d0ff2 0x15d42c680af152a 0x187c00488210466) (w 0x66c00b80110036 0xb7c16e8091105a 0x14f42ba40af8412 0x19e20cdc091105a))) (q (q (w 0xacc20e801f0906 0xa344dd883501b6 0x198c1f283410882 0x1dc439d81a50da2) (w 0x144c2fa80cb0ff2 0x1ff42f6857504ce 0x260c00488210466 0x4400d82c70c3e)) (q (w 0x1f5c048882d002e 0x26050880105be 0x4289857501d9 0x187c00480af102a) (w 0x260508091105a 0x10ac21781991305 0x2840048209102a 0x148411940098c3e))))) (q (q (q (q (w 0x1e52048c0910a56 0xd8a057c46908ea 0x156c1b141998d0a 0x12e2a8804a8413) (w 0x1e2119c15b0859 0x179c12e407983ea 0x3660c480d884bb 0x180a03dc53f00f5)) (q (w 0x110c2c2434187da 0x75e0eb8362885b 0xde210ec5e70439 0x99c18943798bb6) (w 0x116e1c586688627 0xd4a22fc1970bfd 0x146c2c043538612 0x106e292841a88c3))) (q (q (w 0xb4a233c4370f5d 0x146c1dc42d38a36 0x128606486348773 0x3a2135c6bf04d5) (w 0x8fc04a40e985f2 0x248a054c0a90146 0x24e211fc8d30a42 0xd7a17cc8570a66)) (q (w 0xba4025834704ae 0xf642ab82670676 0x10ac1e4803905f2 0x17b440544a58002) (w 0x135c2898015048a 0x401c804b053e 0xdbc236820c848b 0x1294122835f00d2)))) (q (q (q (w 0xcec174844f0a26 0xbe41ec855704ce 0x421583c90072 0x172c4f6880a841b) (w 0x3e41e181730cbe 0x34c191810906e2 0x834007800d00da 0x155c133833b05d2)) (q (w 0x12c1e484d705f2 0xf6401c83ff053e 0x113c00085130856 0x62404d404b8312) (w 0xf40ea826e81f3 0x1b442df86631312 0x1cca01ec2670e2a 0x173417d87d104ae))) (q (q (w 0x401e8173818e 0x13d426c804b07b2 0x22444978857000a 0xf631b803910ea) (w 0xf41f9817310e9 0x10ac1ec80390c6e 0xc6c053403d8096 0x4c17f8954814f)) (q (w 0x5ce52e801d0032 0x75601e819b0096 0xcea029c0530b65 0x224c43b87d304ce) (w 0x11f4029858d1282 0x7542b480a70b92 0x144c21583d90072 0x135c02583cd0002)))))) (q (q (q (q (q (w 0x1834270403d807a 0x75622e80f880a7 0x201ec04b007a 0x148c491420d8aaa) (w 0xe4000863710ae 0x83601e820d007a 0x83402584ab01f1 0x91618d8b60841b)) (q (w 0x144c1ff8523028e 0xf402583cd0002 0x122137c44f041a 0x834227826f048a) (w 0x428983ff007a 0xbc201ec04b079a 0x764000420d84f2 0x14b442b4245807a))) (q (q (w 0x80c546426f922e 0x66c28983a704f3 0x18dc137429f879a 0x12c0008039053e) (w 0x205a01ec245007a 0xf1c0f681730a56 0x144c2c680530436 0x5ce3c481f30c3e)) (q (w 0x2048c0911019 0x5a20f9c03d0f12 0x7cc2c680b90406 0x244289803907fe) (w 0x401e81730c3e 0x24601e80010502 0x5a6469853710ad 0x401c803d0c6e)))) (q (q (q (w 0x24401e8001087a 0x114c18d845a8123 0x5ce2cc84f5085a 0x7ce47e845911fd) (w 0x1d8a10dca7d03b5 0x25ca122c0ef01ea 0xa062f884d70a76 0x179c2b38a511405)) (q (w 0xba621b85f4853f 0x50401280230fed 0x6f42eb89bb03ba 0x8e0d284d304ce) (w 0x247a012c39713e9 0x22344898853055a 0xd741c7835a874f 0x12e40b6811886b7))) (q (q (w 0x239c04888f88233 0x133a0b6c44b088a 0x1704577438f872e 0x10ae03686868793) (w 0x267221ec7490625 0x6f4253433d867a 0x1296048893c88b7 0x129448489f71279)) (q (w 0x129e4e98908894b 0x1ac40e486a50089 0x44c2c685ed106a 0x5a42918923097e) (w 0x129442b82f904de 0x502252c93d0002 0x1b448143118622 0x183425c862e899b))))) (q (q (q (q (w 0x138629e834e8973 0x13ae4dd859d1311 0x1ccc1f380351661 0x13341b68347008a) (w 0xc7c2c4844d031a 0x129447385eb014e 0x5a442b85231246 0xd628982f904de)) (q (w 0x242426b8a9513ed 0x9bc01a88f902e6 0xbe442b85231246 0x3bc399403582d2) (w 0xf7411640a781ea 0x5a61fc83f307b6 0xfa0b9c5c11391 0x1392016c475005a))) (q (q (w 0x2ebc0ee426f8b82 0x14bc27281a709a2 0xbe602e8ab6834f 0xbe402e832f034d) (w 0x173410c81b080bb 0x1aa0d3c53f04ca 0x2d4439406b81a6 0x112c01640b590ce)) (q (w 0x111401f402d816a 0x218c0488865095e 0xb605a8873005a 0x21da01fc27b0169) (w 0x268c016803f148e 0xb605a84c310e6 0x269201fc0f30211 0x1a8c10d40b58c8a)))) (q (q (q (w 0x2aaa0dbc1b70da2 0x23d210cc47b08d6 0x18dc32188fb0dd2 0x2aaa10dc21911f2) (w 0xbe6234827b88ea 0xd1e53f884111d6 0xf6e240846f1555 0xbe4475864511f2)) (q (w 0x198409f828a87e7 0x2d4435e86c512a2 0xacc44081bd04ce 0x23bc3e0802d018e) (w 0x11ec358847d11f2 0x211c0ea88151556 0x235c04d81d50982 0xfcc4a4821b0fca))) (q (q (w 0x19ba09fc425068e 0x23e423d821b88d6 0x252409f88f50c86 0x11dc10d413f87e6) (w 0x31c5a8421b88f6 0x190c10c88f8868f 0x86647a864911d6 0x9ee46b846b04f5)) (q (w 0x31c1f9c2b316a1 0x11f42368aaa88f7 0x31c4e585f4899b 0x133626687c109cb) (w 0x133417cc2f911ad 0xb409f866d162a 0x994094807a899b 0x46423e8aaa8253))))))) (q (q (q (q (q (q (w 0x1aa41d7865289e7 0xb2416680dd01c2 0x36c3e084f30fca 0x2f04147847b077e) (w 0x6f43b886d10cc6 0x99c44e88f10266 0x28641a543af805a 0x16341018955097e)) (q (w 0xd2e40a83af11de 0x163426b85390c35 0xb5c09943af8bda 0xb1c16e83af11de) (w 0x2204423802d0696 0x86c47c84cd05f2 0x230a10dc13f0432 0x23bc1a9836b0a7a))) (q (q (w 0x2c545ab82ad0ed2 0x17a446b88470cda 0xb4476856f0c3a 0xb5405081af1102) (w 0x181c40a82c705ba 0xbe633885f485af 0x261c22e832511ad 0x17540ce8631018e)) (q (w 0x26ec5a885910f82 0xa9c0d782c10382 0x26a416988ed1406 0x1da43b38663129a) (w 0x205401685f50ee2 0x2e7447785230c0e 0xb5c42388810697 0x86c475864511f2)))) (q (q (q (w 0x9ea10dc219027e 0x27fa13dc7c1018e 0x19b4423821d00ce 0x2d4435f87690bea) (w 0x205415382c104f6 0x6f417c421d9102 0xb1c29b88ef05af 0x11dc17888c3013a)) (q (w 0x20542f3807f00ce 0x9ea033c21d1102 0x1dc43318b8108fe 0x211c03388ed16ae) (w 0x23e4016888104ce 0x23ec31f863711d6 0x19e09f82190436 0xb7c0d6409d8312))) (q (q (w 0x4fe3038b9d164a 0x211a10cc0c7161d 0x1d9c4a689a905a6 0xb42fa87710ed2) (w 0x4fc47785171292 0x274475863f11f6 0xb541a58846827f 0x20544a4813f11da)) (q (w 0x274475863f11f6 0x269204ec88107b6 0x19c04e88f50c92 0xf3429e8278813b) (w 0x27405a88f8827f 0x1834317406780ce 0x23c0c540b58bda 0x62a047c16f026a))))) (q (q (q (q (w 0x3d4117413585b6 0x23e425288e682df 0x87625a82408437 0x99c5c0831108c1) (w 0x9b613684c8845f 0x7bc30b81b70b8d 0xa3c0a080e516b2 0xf04156855f0192)) (q (w 0x134c28d82bf045e 0x99c1ec81a5037a 0x9e612181ce83df 0x2b5213dc5970b61) (w 0x274c49b42d3896a 0xd0c0a1835e85b7 0x29da0a1c447031e 0xb4e2f7848105a6))) (q (q (w 0xc462f784b5107d 0xb1c16a821f074d 0x182c16988e306c6 0xc47a88cf0686) (w 0x180216ac93705b6 0x87e48f8913043e 0xfe40e1802705e9 0x198438985050262)) (q (w 0x1b142e083dd1352 0x57c13f8b1d0d7a 0x25ec3e682a7018e 0x13642f38573090e) (w 0xb544eb857d043e 0x99c1978343123e 0x10d452c87ef0bde 0x2b541c682d311c6)))) (q (q (q (w 0x23d4223860b0622 0x233c49b82db0006 0xe5c0b180f08387 0x70c20f8341029e) (w 0x111c1b1831115aa 0x23d4467860b0bde 0xd1a0b1c2db0006 0xe5c1b441c38cc6)) (q (w 0x111c5748ad5063a 0x87e036800311ea 0x87c1a1841715b9 0x58c07a80ef06be) (w 0x23d430585ef0c0e 0x58e46782db0006 0x17bc1e1821d15a9 0xd0c405890501b2))) (q (q (w 0x2b5210fc905000e 0x238c23a82d388d2 0x241410f88f50096 0x1c574880a8097) (w 0x11a4471803d11ea 0xf0c56a421f889e 0x23d4003880b01b2 0x2414025821f007a)) (q (w 0x238c23a8ad4807b 0x2414025821f007a 0xb4467893702c6 0x244e382a4807b) (w 0xf4446404b81c6 0x14f41a18030807b 0x87e130829a82c7 0x1b445284e100c5)))))) (q (q (q (q (q (w 0x18e18e800d089e 0x23a214dc45d099d 0x1efa16ac8fb0122 0x2d6a16dc7c10122) (w 0xe2a1a5caab0122 0x14f428643a78536 0x23bc04888dc8787 0x11fe31b88d487b7)) (q (w 0x14e42b3807f0b71 0x276001809c899b 0x2d2270c00311d5 0x5cc5c144f38956) (w 0x1c4c36187410866 0x170419e41738d8a 0x49409b433d8b5a 0x1b141e4873e824b))) (q (q (w 0x31c4c282850e82 0xcf21e4c1a50566 0xcf6184852f034a 0x42403580650601) (w 0x39c19b840c80cb 0x2b8c07a835e80d7 0x6dc2df859e866f 0x99c00286d10cc6)) (q (w 0xac41554505834a 0x3bc57142ab800a 0xd4c37c42b1866e 0x3241554337812e) (w 0xc2442240c18182 0x149c018450d9086 0x149e00985408a43 0x11b4162c0190589)))) (q (q (q (w 0xb1212bc47d04ae 0xcbc50a42c5803a 0x149e00c85268a67 0x150623984870589) (w 0x154623784810589 0x902012c17b0049 0x9641a7417b8bde 0x21542c18af684b3)) (q (w 0x155e32284a48aab 0x18022adc8550072 0x83c42681d9065e 0x26d41088b250afa) (w 0x181c501884b10aa 0x83e2f787f90382 0x213427e80b70939 0x170426e850d0d62))) (q (q (w 0x6ac38d83f90992 0x1b444b689a90e62 0x1da43b3876f1396 0x10d43fc884f0ee2) (w 0x2114063826710aa 0xdac0ec41ab871a 0x6ac2fa85130423 0x83c24884b5028e)) (q (w 0x214c0e08a031096 0x1f640af802d0c92 0x2bfc42b860714b2 0x10d42ad88470bde) (w 0x21643fc8555108a 0x70408f420f90aa 0xe8c3c481d90822 0x1914429885706d6))))) (q (q (q (q (w 0x1fe42fa85130c92 0xdae42a83ef084a 0xe8e42383a30aad 0x21541f78789088e) (w 0x98c2a185b889bb 0x7042b687971406 0x215c1da83bd0c0e 0x210c0af86450992)) (q (w 0x12d422387d9028e 0x442384110976 0x124421287f909ba 0x21541b5876f0e62) (w 0x57c0d5802c8823 0x25543ec81471096 0xfbc20784bb096a 0x6ae208836b0922))) (q (q (w 0x1f640a382df0971 0x211c2288afb0d62 0x1fe420885ed0356 0x253c24883ef0986) (w 0x52c42a836b0ece 0xe8c42a414b90aa 0x86401641ab87de 0x191442b8b371096)) (q (w 0x21543248853040a 0x25b40a581ab0ff2 0x111c42142198ed2 0x84210cc1ab0432) (w 0x144c3228857166e 0x214c10282190bea 0x1fe40a581ab0c92 0x21120a5c42510aa)))) (q (q (q (w 0x2164107814b0aaa 0x121c23981468297 0x60c13189a08357 0x1ecc0d58af68307) (w 0x29a20a5c8550296 0x52c41e41ab8402 0x52c06c88488297 0xfd4422420f90b2)) (q (w 0x215410788470122 0x8460a58849041f 0x51c235864310ad 0x52c4248211072e) (w 0xfd4424421190aa 0x14c05942198296 0x111406c83c7028e 0x24442384af0bde))) (q (q (w 0x212442a8219108a 0x84442988590296 0x51c1e6820e828f 0x52c424821110a6) (w 0x52e29e8894828f 0x51a107c0db03d5 0x18dc0a342118c7e 0x51c1c28856828f)) (q (w 0x844424414790aa 0x2ca0a3c855028e 0x172c52840b3896a 0x2b62f580ac8423) (w 0x2ca10cc0f5153d 0xb34356436b888a 0x196433d80eb0592 0xb2c17b400b8016)))))))) (q (q (q (q (q (q (q (w 0x16e41ca84ec81d7 0x2b4428742cb8ad2 0xacc4544385837a 0x114c0bd4395818e) (w 0x12bc2678b13065a 0xe8e2f78aa082f7 0x50e1a187b90285 0xe721fac4bb13f9)) (q (w 0x11a400e440f867e 0xb9c4dc441188ea 0x55c009804505fe 0x11d420880af0032) (w 0x55e1f2847708d2 0x7e622183cd03f1 0x26a414585c30739 0xb9e3b887670da2))) (q (q (w 0xafc1158295093d 0x116c07186251782 0x15f42c8802d11b6 0x275c50188dd0f7e) (w 0x181c5ce81c1090e 0xe34471881111ce 0x12d446c8b5b0c8a 0x20441028983095e)) (q (w 0x8ae47485ef11c6 0x17bc30684b50c55 0x23140b389088823 0xe601c84a482cf) (w 0x114619784fb15c1 0xa3c14580b70015 0xb9a22dc5c507ba 0x7dc04542e7837a)))) (q (q (q (w 0x1d9c17389a9058e 0xb6e16d87ce83ef 0xd4a235c25f127d 0xaf409244a58a5e) (w 0x25b4302412583ea 0x5144e141f58d7e 0x43c30480e9028b 0x4c40958215004e)) (q (w 0xd1c3628661018e 0x4f4146402787ba 0x38414740e98276 0x194c335413b8376) (w 0x4bc09d821500ee 0xc2c183815d01d2 0xf7430c83f9004e 0x7d4365833b0b7a))) (q (q (w 0x1c4c3308267018e 0xd1c33187850d8a 0x99c0a2828e804f 0x3a61cb80d880ef) (w 0xc6c2b4853f09d1 0x111c07a8108825f 0x33c1c0413d80d2 0x1b643a940cf81a6)) (q (w 0x23da0a2c563056a 0x15ec1b8421580ce 0xac18942b58a7e 0xae1338b8108b2) (w 0x23da19dc0d50a15 0x18f431c43dd8006 0xbac0d6863106ee 0x4241f283ef02ea))))) (q (q (q (q (w 0xd4401e844d07f6 0x13c40d881f10b2a 0x14fc2408475073e 0xf941a780510a52) (w 0xc7c1b483710a76 0x17ac104814f089a 0x17840c683e70a4e 0xbae5a8888e835b)) (q (w 0x29821a7c3970919 0x149a1fdc4a70c8a 0x6b40c683e7072e 0x11a423a82c4835b) (w 0x116629d8b4e87cf 0xda42a8845d069d 0x113407a834501e2 0xc1fd44a780d2))) (q (q (w 0xd7c1f384a700ce 0x17ac2268297031a 0xfee18f81ad0676 0x24dc483855113d5) (w 0xbfa1f3c3e707f6 0xfee1b8836700d2 0x6b414b818d116d 0x1992253c5eb089a)) (q (w 0x1af413381bd01ca 0x9643f882eb111e 0x23dc49080bb01fe 0x21543e7893d0566) (w 0x1174231846f068a 0x1a400c845906da 0x2cc419d802d094e 0xa5c29f83fb072e)))) (q (q (q (w 0x63422685eb035a 0x3fe1f38209063e 0x250409981f71121 0x19142178923006a) (w 0xcbc03381470c7e 0x1af44a889d8806b 0x1f9c0de8b5101ca 0x18dc48589631106)) (q (w 0x79c47f87c30566 0x13401a88eb1092 0x118c237834500a2 0x6422c836d08ba) (w 0xfbc1a884d900d2 0xe5c59880bb0676 0xa5c29f83fb079a 0xf9c104818d0bd6))) (q (q (w 0x11340d6802d01fe 0x5942464035863e 0xf3401a83870606 0xf9c29f83fb072e) (w 0x11340d6833b052e 0xc7c2f58209031a 0x28945248908806b 0x636323825081ff)) (q (w 0x255a0d6c271099d 0x5a2020c9c30082 0x84c10541698a8e 0x25b4044835283cf) (w 0x158c2a387508113 0xaa406e82f68413 0xd1c4c489570082 0x26444c4404185a2)))))) (q (q (q (q (q (w 0x17c0a3420b8bea 0x966003809c84a3 0x11dc1d242a18542 0xc7e0ce829e85ef) (w 0x9da0c2c18503fd 0x241430580bf0a82 0xcee079815283ff 0x220c43f80911101)) (q (w 0x5060a089ba874b 0x31c1f3c1f50ed1 0x11662bd836887f7 0x902253c6370e6d) (w 0x2d62f78205016a 0x90625d84b50241 0x22da26ecacf0739 0xcda274c0ef01ea))) (q (q (w 0xcde29784330612 0x20d4c3150351 0x13ee391872b0a5a 0x238a27ec63705a9) (w 0x66c076450b8c86 0x236401a88c48337 0x143e4aa80fe8a1b 0x4aa293c6450ec5)) (q (w 0xcda03bc66100ee 0xacc0134337834a 0x7c404a8078804f 0x3244d4831280f3) (w 0x128c17185d70e7a 0x220c18688fc8947 0x1b144a880768a53 0x127c38740778d7a)))) (q (q (q (w 0xb24166864f093f 0x25a430883910d86 0x35424684611702 0x145c13389e10176) (w 0xe460de82bf034a 0xcbc19a850f11fd 0x11860d288fd0c22 0x242c54881f711fd)) (q (w 0x74c17c82c701d6 0x37c32686e506b6 0x1184203840b0922 0x240400281a3034a) (w 0x1bf43b3894f0a6e 0x1dc436885bf0ede 0x101e13384311696 0x6f420d89350511))) (q (q (w 0x32c3f34289800a 0x80c1788a69058e 0xa2447f80ff1032 0xa9c35487c302fe) (w 0x6dc4dd822909d6 0x184448080051312 0x1b442df86a30a6e 0x2d2c3b88663077e)) (q (w 0x242a144c2670862 0x74c17c80eb0172 0x1b941ce835b11fe 0x17041f0864d08c2) (w 0x68c0d2840711fa 0x26a437e85bf0512 0x1dc43b3876f0da2 0xffc21880011696))))) (q (q (q (q (w 0xd441338901000a 0xe6459e40eb8a6e 0x141a144c53903a7 0x3343f3823701ba) (w 0x195c3e1867514d2 0x240411483530566 0xa9c1338b81034a 0xe5c2da40cd8ba2)) (q (w 0x2459e85770453 0x80c48385ef13ae 0xd6e2c684111032 0x1740db83bf0199) (w 0x1a8c331894d0dfa 0x1dc43b4876f0da2 0x241c29b82671696 0x15c4114405d834a))) (q (q (w 0x172c1778009019b 0xf940b780d103ca 0x109421b88d9167a 0x1044144890706a2) (w 0x7962c688190406 0x17b4441805d0059 0x23f41ad8909028e 0x23140f282030512)) (q (w 0x16342088b3d0d62 0x32c016405d9032 0xb1c48384310a56 0x17447582df0fce) (w 0x69454b40cb9106 0x25340a382210c36 0x156401689570d96 0x32c462853d0b62)))) (q (q (q (w 0x80c2f6858d09b2 0xb7448382c71032 0x23ac16f87e701ca 0x23f2065c88300ba) (w 0x32e16e80cb075e 0x183440c820303a5 0x16342f680cb0c5a 0x220c075802c8197)) (q (w 0x23142708909028e 0x17447580cb0a7a 0x70c286405d920e 0x8c04588fd0e9a) (w 0x8e441890b028e 0xb2c2b384210959 0x341ba81470a52 0xa9c0118351069a))) (q (q (w 0x1f0c15c8201005a 0x163c47f857d0582 0x15341978819035e 0x8e40c81af0b1e) (w 0xc243b480890ef1 0x51c296843705d2 0x53c4cb8b3c8113 0x32e29e881908ca)) (q (w 0x6be2698abd081d 0x17bc37181c102ce 0xb44325890b0f1a 0x20642cc802d1782) (w 0x1d1c36584e10c22 0x107a0e1c00301c2 0xcbc1cb83410342 0x2cf42be831b0116))))))) (q (q (q (q (q (q (w 0x23f42f7831113ae 0xb1c168837d1216 0x138440c802d1782 0x70c48287470d96) (w 0x231400180db0ed6 0x13fc2f78b288343 0xb1c16885c31216 0x13840d08291051e)) (q (w 0x6863a386cb037a 0x81a0e1c4b71679 0x8920e9c48108de 0x28417841e584c2) (w 0xa6014859a840f 0x2e42110c4b50589 0x22439242258a7a 0xc39d84470513))) (q (q (w 0xa9c17242918e46 0x36c0a0841f00e2 0x8bc4ec85590192 0x1240de83c1057e) (w 0x1d5c04481ed044a 0x1cec181835f0522 0xe1c18082ff0006 0x51c39181a50702)) (q (w 0xe4452c87de8113 0x89431f80490b16 0x2ec105843903da 0x11dc3ab83fd0ec6) (w 0x22439585e90882 0xc0c0fe835f034a 0xc0417f80030e76 0x14b41c0838705fa)))) (q (q (q (w 0x138a024c1470e46 0x179c28f408987a2 0xe2c02980ec8193 0x5061af839b05fa) (w 0x1ccc0a083570e6d 0xe6c19541418542 0xbf41af80ed0786 0xc322873283db)) (q (w 0x7b40a08763116e 0x7b417080ec83db 0x5043b1864505fa 0x12040bb4141916e) (w 0xa220bbc7331022 0xb407688b70786 0xd7c0a081990e46 0x5de39981770072))) (q (q (w 0xb445b87330092 0x144c21c820a8333 0x13c40b28725033a 0x2ec0cc80c90ace) (w 0x1cec220875713c2 0x1d8c01688b70006 0x504181835f0542 0x1220b2c7330bd2)) (q (w 0x1cdc2f781c10d02 0x594337835f0c7e 0x5dc1c08733070e 0x12415087628093) (w 0xe041c387950e66 0xf34196404982ee 0x5de00d817682cb 0x2a620ccc63f04bd))))) (q (q (q (q (w 0x19240c641ed895e 0x70e25881c2831b 0x13320fec5ef0439 0x17bc059421d853a) (w 0x60e1e581828167 0x5ea112c44d052d 0xb74572417b8886 0x2fe30380be84bf)) (q (w 0xac2144c5ef06d5 0xc8c15a429186c6 0x50e2238142852f 0x93203cc00d00f1) (w 0x4d4047424d8a4a 0x4d61ca8038811f 0x2d20a2c2130289 0x5f403240b58142))) (q (q (w 0x2e002800a80cb 0xb2109c6370091 0x276401640498092 0xac63228048853b) (w 0xad631b85ef0e6d 0x106215cc6370091 0xffc2f781ed088a 0x12432288b685c3)) (q (w 0xae4170873685cb 0x1d8c1c0830105fe 0x26ea15cc8b705ca 0x2baa170c7710cc6) (w 0xe2c26542e58bda 0x1104074846903da 0x124293873b0bde 0x1c920f6c049094e)))) (q (q (q (w 0x14b429b8723006a 0x4540d1826885d3 0xacc05d828504fe 0x11e4225801f07fa) (w 0x198c4d482b10ec6 0x1dc43b38301066a 0x14e42fa80ed0ec2 0x17ac39288990862)) (q (w 0xd7c38482f3006a 0xba402483030282 0x1d5a08ac1ed028e 0x10c42fa87710a0a) (w 0x7b40a382e90e12 0x11e400f81150e46 0x1d8407283a884d3 0x66c4d6813f0fbe))) (q (q (w 0x5943ab86370e6e 0x112c134872503aa 0x51c0f6835f0092 0x90c0e4419b92a2) (w 0x1240cd852683db 0x7c15989ba8337 0x19143b184790eae 0x1c8c0d2819b0d7a)) (q (w 0xb40248147022a 0x15a42d183a6803f 0x14e40c484ed16ca 0x6540cb80ed0502) (w 0x24439d82b9088a 0xd7c39182b10ec6 0x7c39583030282 0x2d2c1a98768822b)))))) (q (q (q (q (q (w 0x3b42168725086e 0x14b4395814106be 0x13ec39d802d034a 0x3b600f811509b2) (w 0x50610984af0e6d 0x3b40a082b50995 0x1cec0168049088a 0x7c08a84d909f6)) (q (w 0x22dc0a380490a4e 0x6c42d584f0803f 0x1062024c2611132 0x58c2bd83eb1606) (w 0x17c422381390c3e 0x2b8a076ca670686 0x3b412281eb0196 0x20641a1818f14ce))) (q (q (w 0x111c14940ed888e 0x27c0a34115848a 0x27e47e86371212 0x91403880ed11fe) (w 0x220c16885c9088e 0x45630f8139022a 0xa9c16083470f85 0x1afc07f863702ce)) (q (w 0xb440a38bc10d96 0x3b447f83510c3e 0x220c01a88d909b2 0x23ac2f780fe8283) (w 0x1bfc023801e82cf 0xe5c1b481671612 0xf941fe845d167a 0x2cf2023c8c511d6)))) (q (q (q (w 0x174482416788e2 0x120c0b341958c86 0x1d0c36889d882cf 0x65e47f81f3037a) (w 0x2422041c0830249 0x49648286430a82 0x1452040c11b0101 0x1044317857d058e)) (q (w 0x23fc4418523037a 0x1834197834301b6 0x17bc5748311096a 0x1d34368829c8237) (w 0xcbc26981bd073a 0x116447e82a311fe 0x1b418e829702c6 0x46c06d82451106))) (q (q (w 0xf4c47e419b878a 0x148c32787490252 0xb2c10641f3837a 0x87c04081b10402) (w 0x4242158273003e 0xd0c2f782c702fe 0x105440c8345019e 0x8345e0802c841b)) (q (w 0x422106c34311fe 0x10741f6814f046e 0x66c2f78127041a 0x1b3440c8345019e) (w 0xd0c47f832f03e6 0x53c0c140cf9106 0x49c12f8092824f 0xda418e801f00aa))))) (q (q (q (q (w 0xd0420f8071029e 0xf140cd80cf07ea 0x20640a3811b167a 0x59c4a485ef084a) (w 0x97c0e540cf824a 0x3c403880cb0bde 0x66c2f78341083e 0xd0c0e640cb828e)) (q (w 0x298a065c0cb068a 0xd0c0e782790b22 0x2ba425a860d009e 0x33c0658b3d07d6) (w 0x59c4a485ef024a 0x5fc51440cb884a 0x121448485ef032a 0x3541f28535048a))) (q (q (w 0x231421b88d911d6 0x241c065815b084a 0xa3c200839c8197 0x33e0de89511352) (w 0xc941ce84d11131 0x35c1f986bd1352 0xecc4848aa30176 0x8cc47583e50166)) (q (w 0x13d406587c3084a 0x8cc47541258bd6 0x49429441278bde 0x2a8a092c52506a2) (w 0x65c06885eb0766 0xd5458480db01ea 0x2cc1f28125065e 0x32c093823311d6)))) (q (q (q (w 0x220c212835109ea 0xacc1d98908824b 0x24142a88098824f 0x49447f809980ba) (w 0x32c3e18907024e 0x59e04c8906824b 0x60e27081951211 0xc1402b86d31105)) (q (w 0x23fc47e836706de 0x174406786bc832f 0x33e28d84d304ce 0xd447e819b9106) (w 0x23140b388ff11d6 0x1f0c48482b3024a 0x16e20e6c4e10196 0x15c1cf888315b2))) (q (q (w 0xf140cb8371065e 0xc644848643120a 0x73408d8b3d0902 0x6940b388ff120e) (w 0x494462803511fa 0x26a40d74125884a 0x1744312813b0d7a 0x1c7c371888304ce)) (q (w 0x13642a183510876 0x23fc1ff851307de 0x2d4433b808a82cf 0xc542da88830afa) (w 0xcbc59e8569072e 0x2ec06b82451612 0x17ac2a280b31546 0x23fc0b388fd006a))))))))) (q (q (q (q (q (q (q (q (w 0x17bc09285131032 0x32c3e1812707ca 0x26459387e7084a 0x66c47f40998766) (w 0xd415988fd032a 0x23ac270815b1212 0x241c06587c30132 0xe5c0a14099805a)) (q (w 0x2cf402e81258736 0x252421b88c50236 0x26446c8425120e 0x6842778ade824f) (w 0x50e13385230bce 0x1b0c482864f0251 0x50c484847b0c86 0x23f40de88c50a46))) (q (q (w 0x50e01680c7045e 0x173c2f0812f0505 0x12ec07982df0bba 0x50c3f3896112ba) (w 0x31c11788fd167a 0x231408d85ef005a 0x252421b888311fe 0x236406587c3084a)) (q (w 0xf2204cc1270132 0x26448340cb8612 0xd345844099828e 0x49e19389e08237) (w 0x50e2da8549028d 0x241a023c319008d 0x56e04c890b14ce 0x236404c83b301fd)))) (q (q (q (w 0x59e4628907086e 0x1f9c0e18481008d 0xd458481150b92 0xb41ff80991216) (w 0x3c40068351120e 0x109407a8167068a 0x4f405d822e808f 0x23f408a8961028e)) (q (w 0x241c01680991216 0x59c1a2800d1106 0x70a08ac04711b2 0x50429f87e7132e) (w 0x241c01680991216 0xd14078806902b6 0x65e21280f502ce 0x2b5c08a853d11fd))) (q (q (w 0x1a41a28047032e 0x59c0ad8425001a 0x3cc1d8857a808f 0x14f43f3801f0062) (w 0x3b40c783430be2 0x241c04c890b084a 0xc6023816702b6 0xfe3f38961007d)) (q (w 0xfc16882ad028d 0xdc46c88fd0546 0x1b41b683210646 0xb404c890b084a) (w 0x23fc0b38883120e 0x50404f40378062 0x56c04c890b05a2 0x59c483802d1106))))) (q (q (q (q (w 0x914038803111fe 0xdc3b183410b92 0x19f2038c425008e 0xd9c02b88fd060a) (w 0x70c1e28997025e 0x175403887e7028e 0x1d8c07883410b92 0x56c2128037048a)) (q (w 0x11c0b3802d1106 0x236201bc03111fe 0x1c605d80d105c6 0x25a436689350879) (w 0x1c401f82d11782 0x6942eb81dd00ae 0x51c29f81bd11fa 0x26448584250a26))) (q (q (w 0x59c016888302b6 0x27e01888ff008e 0x51c068c4dd1781 0x3b6016851709a6) (w 0xc8c19480230b5d 0x3fc064811f0ace 0x51c29180d109a2 0x26407688fd006a)) (q (w 0x241c016888302b6 0xcbc01888ff02ce 0x16c2076c09f006e 0x47c2b3807f0046) (w 0xdc0ad881901fe 0x241c0b38099013e 0x77402b803e8047 0x23f40d285d700e2)))) (q (q (q (w 0x51c29181bd0046 0xc447f80ed05a2 0x242c2128883008e 0x8e483802d0132) (w 0x241c01184e101fd 0x14fc22a40238132 0x138453540318636 0x60a01bc90707fe)) (q (w 0x241c01b890b07fe 0x23140758a60806f 0x220c01588fd006a 0x1a8c291800111b2) (w 0x1da44a687710cc6 0xb409987671352 0x242401b88ff0046 0x51c48383ff09c2))) (q (q (w 0x15b41cb85ae8003 0x2c942c684b5167a 0x117459e402b8c0e 0x135c462825d017e) (w 0xac48283ab0a62 0x20640ca890909c2 0x148c0a3402b8a26 0xfe015854c806f)) (q (w 0x3fa000c00111d5 0x23fc47e802b043a 0x11e0a385230a5a 0xac07f84d70191) (w 0x148c29688ff11fa 0x1174538402b828e 0xf1459e84e107d6 0x914078407181fe)))))) (q (q (q (q (q (w 0x1c4151832308ba 0xf1459e80ff09c2 0x11c015836506c2 0x14dc0a3402b807e) (w 0xae2a9802b118a 0x2fc56f84b51679 0xfe40c81110bce 0x1384001876b15d1)) (q (w 0x1c62a087c2808f 0x51c09d81a509d6 0x2404450828d059a 0xfc47e8a590fce) (w 0x198c107826709c2 0x8c2fa87710da2 0x2cf456f85cf005a 0x13841a88343008e))) (q (q (w 0xac44188190222 0x190c484863d1216 0x31c0384047920a 0x23f4011830907f2) (w 0x1c42a888d880e3 0x17d43b4896d007e 0x231401684e10046 0x18f4485802b008e)) (q (w 0xfe48286431212 0x179c47e837d028d 0x2cf447f802d15be 0x2424270803f03fa) (w 0x241431e890b0c86 0x11e1d988d8807f 0xb0413f87c3018e 0x1dc4331803f054e)))) (q (q (q (w 0xb401182670bea 0xac48286431212 0xe6c18f403f9106 0x23645bf80c71396) (w 0x1f0c2f385670046 0x89c26f814680e3 0xe2403888ff02fe 0x206426a811f0766)) (q (w 0x1dc43688883005a 0x121c2398b3c80e3 0x77402c86b48133 0x13ac05e86090e1e) (w 0x2e040db82af0552 0xf8c35185d1034a 0x51c02cc2670cc6 0x1c447e80990f86))) (q (q (w 0x228444185f50ee2 0x166401580231202 0x702038c02d007e 0xd1c02340998bde) (w 0x8c2fa87710cc6 0xb043e182a7005a 0x11e01580711106 0x2a038c3a9028d)) (q (w 0x1a6a04fcbc10276 0x24d410540bd8bde 0x2f041df800b0346 0x1a8c3688267037a) (w 0x3842fa87710cc6 0x1f9c0a380c981ba 0x206448080bd01c3 0xffc02e88ff0046))))) (q (q (q (q (w 0x236459380e081d7 0x240407587c308f6 0x198c1ff805d11fe 0x1c401185f50ee2) (w 0x8c2fa87710da2 0x220c016805d11fe 0x11c07f80011212 0x1742000c03f0056)) (q (w 0xf9c09940239322 0xfe04c86808057 0x11e008801702ed 0x1761a680ef08ad) (w 0x10d40d2852d09c9 0x1edc0a2802280e3 0xa543e386210266 0x79400480e3173a))) (q (q (w 0x1f1402381b3034a 0xe34303825f028e 0x15b41d0802d090e 0x27c27b4023886a) (w 0x221436881a304ea 0x4cc15787711396 0x243c3f4890d0056 0x10d401180c700e2)) (q (w 0x1bcc4eb857d0156 0x6cc0f28009173a 0x7c2b683a1005a 0x8c115887e8047) (w 0xe840a381b303ca 0x26401f84810ada 0x8e52c85ef008e 0x79404283d10309)))) (q (q (q (w 0x11cc02e82610366 0x12d459282050ade 0x26404a8023003a 0x181c00f8a5904be) (w 0x8e023803f0bde 0x25443b381d90be9 0x36c51b82c712ae 0xc74036845880bb)) (q (w 0x105c2098013010b 0x89a02ec05d096a 0x177c12082a501f6 0x28dc3038099090e) (w 0x28dc25a80130ada 0x1dc4368828d058e 0x11c02e85650bea 0x3e06d8267001e))) (q (q (w 0x4c24080851285 0x17621284b5082e 0x15ec10282610285 0x15b44a188dd11b6) (w 0x21621a80130902 0x74c46e895f11b5 0x2140598ae9065e 0x15f44ab86cd0e92)) (q (w 0x17bc51b89b5058e 0x17cc02e8435084a 0x191402380db001e 0x2b7a007c00300ce) (w 0x107400985cf0132 0x119a02ec5ef107e 0x2374464890d07ae 0xbe41a681bd0846))))))) (q (q (q (q (q (q (w 0x1742128441088e 0x51c51b82c70bde 0x1efa02ec04703b2 0x237c46d848700b2) (w 0x26a43b385f5086a 0x1c43e340858e9a 0x22c46e890d090e 0x6a44eb857d010a)) (q (w 0x11641b886f3065e 0x111c2bd831d028e 0x15b424085ef00da 0xcf2042c4b50026) (w 0x232448684870a96 0x374005409591ba 0x13dc0ed8043033e 0x16e42be824b0116))) (q (q (w 0x1d9c4d486a30b5e 0x1dc43688bc1037a 0x1fa41cb80438bea 0x150c04a8313121e) (w 0x1dc4351856d0902 0x15942fa87671352 0x12040428943028e 0x17425a84bb0026)) (q (w 0x84023803f001e 0x191400180670046 0x14000863f0c92 0x21fc03887b6801f) (w 0x12042438021828e 0x11cc237802080bb 0x3c442805d0026 0x19c0118047007e)))) (q (q (q (w 0x18fc32486450006 0x8a2007c02d0002 0x4c010c56d0406 0x8c007858d0822) (w 0xc03386490c7e 0x3e0008645008e 0x163420880210031 0x12c0d981e48043)) (q (w 0x121c2ef81210742 0x296401f83830ada 0x2642f7860704be 0x23242a58b0e8047) (w 0x115c197898d12be 0x25b44d4828d01b6 0x1dc43b487670da2 0x1592025c2670bea))) (q (q (w 0x12e212804b088e 0x1bcc48682d71109 0x1c402587b680bb 0x237413383848097) (w 0x51c02e804b10fe 0xb4212847308de 0x28dc382857d058e 0x8c00c84b50822)) (q (w 0x8400680150bde 0xc033803f001e 0xe0008645008e 0x1dc43b389a90771) (w 0x72c0348054801f 0x6f416382f88043 0x5fc0a3889105e2 0x8e3228923086a))))) (q (q (q (q (w 0x144c2c6803f805a 0xfa025c5b90b6a 0x156322803f847e 0x25c37e876f16ad) (w 0x245c4538a55028e 0x234c3d48055097e 0x10d402583c50796 0x104400c404b8c8a)) (q (w 0x1742c6803e80bb 0xc1f7821b0096 0x1c1422380010c8a 0x17bc0258019096a) (w 0x191400183ef0436 0x1ac402e403f8002 0xdc011404b8b1a 0x11c0258923005a))) (q (q (w 0x8e32283ef0436 0x15c400489c705dd 0x1542c684110032 0xfbc10d80470046) (w 0xd241bc40378c8a 0x7c412f805d838e 0xfc011803700aa 0xfbc10d85ef008e)) (q (w 0x8e00086450006 0x17c50681bd1121 0xde4918523086a 0xdc46980f50041) (w 0x80c13187a90126 0x8c125814704b6 0x11c1f7821b017a 0x8600180010c8a)))) (q (q (q (w 0x248c48b81bf0b69 0x12c03d83c5028e 0x8e2088019008e 0xde2b4857f09e1) (w 0x1741cc81b10a86 0x172c2ed80190046 0x96c2c8825f0822 0x840c5802d057a)) (q (w 0x17bc21a800d008e 0x191400183ef0436 0x1c401640218002 0x182422d4023922e) (w 0x1c6c34788910b82 0x1b444b689a90346 0x1d9c4e582af0552 0x2d2c01587710ed2))) (q (q (w 0x12fc491802d018e 0x234c0a385370046 0xe421a892f1172 0xdcc19f403f8fa2) (w 0x6e417a86f10a02 0xfe434786510b82 0x25b44d481a30e36 0xaa43b487671396)) (q (w 0x31c0158133055e 0x248c0168523086a 0x22e401184d9097e 0xd4401c803b125e) (w 0x843e8803f028e 0x8600080030c8a 0xe8c091804d02b1 0x2f425c80f70c1e)))))) (q (q (q (q (q (w 0x1fcc4b28a8905be 0x8e2f78015008e 0x12d410a842f09f1 0xb7c24887f30af2) (w 0x22443168b25058e 0x16345dd83990bb6 0x245c02382030bda 0x293c061402b897e)) (q (w 0x12f201dc2c71122 0xec1778a910c1a 0x245c2c682150936 0x14f44698439097e) (w 0x13a01fc1390056 0x15e2025c3e50882 0x144450a8009019a 0xfc1a484110096))) (q (q (w 0x11c10185ed0b1a 0xf7c15385d0807f 0x1dc4331804b805a 0xfc3f9889116ae) (w 0xac29e88d30872 0x11c25f8203122e 0x3c016402b91ce 0xfe448892f16ae)) (q (w 0x1d9c0fb84910499 0x234c19a88910bea 0x13e01f8917006a 0x18fc0118215085e) (w 0x51c291864511ce 0x148c04688908047 0x85419a849b0872 0xd3c02485b480ab)))) (q (q (q (w 0x2d04268857d01aa 0xcbc1ce808b0ad2 0x26a44488019064a 0x3d43b380b3083e) (w 0x17bc1f28b4b0882 0xd4469843900aa 0x239c00689170bd6 0x12601589230a46)) (q (w 0x3c46984390265 0x3d420f8891131a 0x24bc023802d0882 0x17bc1f2800d002a) (w 0x10bc01f401591ce 0x8c0248015042a 0x840a3802b1246 0x5600080030c8a))) (q (q (w 0x862178523009d 0x2c941ef84910075 0x16c430682230c5a 0x14f448b8045042e) (w 0x17b42c680350d62 0xbc2011c0470406 0xa9c0bf849b0076 0x12c5ac87d10fe6)) (q (w 0x10bc49782670a0a 0x1dc44488663005a 0x2e429b8b4b122e 0x248c101802311a6) (w 0x10bc47380470042 0x43228003042a 0x1ac420880448043 0x2242011c0470b1a))))) (q (q (q (q (w 0x248c0168133001e 0x234c01a89170046 0xea2015c8e7125e 0x224408d86d101b6) (w 0xb45a584410ee2 0xee2f7892306a2 0xfe3f98a890469 0x245c02c84830fa1)) (q (w 0x17d43b88045015a 0x224449788b9005a 0x14dc01d858d0822 0x127a015c8e70056) (w 0x1d3416482cd0d46 0xcbc1c6839d01a2 0x17bc188841f008a 0xee15f81bd09a6))) (q (q (w 0x276429a86250fa1 0x6f401d80db014e 0x224459387f307ca 0xd448b80231246) (w 0x10e42f9802d11a6 0x239c010802b084a 0x400186450c92 0x4ec1044021802a)) (q (w 0xcf4273877903ce 0x2954368894d034a 0x14e43b88769122e 0xe341cc85371696) (w 0x176c54a804511a6 0x80c13388b905de 0x86c2c68411008e 0x12943b4402387de)))) (q (q (q (w 0x245c46981a516ae 0xb740e481130296 0xb42c6803f0046 0x8e1f7821b1122) (w 0xf2c0ee805f0f51 0xdc46985b5033a 0x176c022807b0ad2 0x78c208862d0b96)) (q (w 0x10a015c5ef008e 0x234c18a85a90942 0x4a42b487f305e2 0x11405e817f0316) (w 0xcbc38d84570fa2 0x164427f85030b82 0xea406d802b0afa 0x25b44d48917058e))) (q (q (w 0x3c17c86d10d46 0x6f43b887690ece 0x8c49185230266 0x11c016889104ce) (w 0x17bc01c8435125e 0x18fc01083ef0436 0x400186450c92 0xb842fa4003802a)) (q (w 0xe0018146802b 0x8c4010c11f0711 0xc1414f40238ace 0x2c3c1fc82a71232) (w 0x6743b4896d03ea 0x53446a820b0bea 0xd1c3e9402b8b16 0xb6201bc2a70582)))))))) (q (q (q (q (q (w 0x2f0401582c70326 0x1fc010811f124a 0x198c01b86d107de 0x7ec2334021805a) (w 0x17840f5402b834a 0x255c0da80db143e 0x17d43b886d105f2 0x52a01dc8d5124a)) (q (w 0xb1c178823d0b52 0xd0c09e803b15b6 0xac46a84470a7a 0x249405d848702fe) (w 0x1c40078b810fa6 0x253401b8021101e 0x17d43b887690cc6 0xb444982671266))) (q (q (w 0x2740a3837707de 0x11c001858b01fe 0x431f86490c8a 0x246403f8022801f) (w 0x144c291852d124a 0x51c1bb83ef001e 0x1914023800301fe 0x8a001c0010c7e)) (q (w 0x7fa007c07f0a72 0x44430385e715be 0x253401581468043 0xb421c85f50ed2) (w 0x8e1a88913112e 0x1f3415383fb0be9 0x1464162848715be 0x179c05f8021096a)))) (q (q (q (w 0xd4432280470046 0x274c04e803d0872 0xb41f7863f1276 0x8600086490006) (w 0x274c010855111c5 0x600086490006 0x1dc436881bd0ff5 0x7a001c7671352)) (q (w 0x4e0098019003a 0xa00cc2590001 0x1b4416882e708a2 0x14e440240038ee2) (w 0xf432188d2803b 0x3a416240218032 0x244285402383fa 0x6400080670436))) (q (q (w 0xac01180008057 0x1e201bc0191016 0xf5427980b505be 0x3640748291058a) (w 0xee2578363088a 0x202c000802b006e 0x9441ae40378032 0x112c26783b500c2)) (q (w 0x103201ec3350312 0xf424884b3149e 0x1dbc4a789a90dfa 0x224419a85f50ece) (w 0x8c03384311246 0xfe00080191016 0x12442598a2b0819 0x253c4d486fd007a))))) (q (q (q (q (w 0x281c2fa87670ede 0xfc321891f111a 0x401180670862 0xdc01080191016) (w 0x8c405403d8a32 0x293a011c0010032 0xcd41d481f70966 0x1dc436889231122)) (q (w 0x7dc2598a2a807f 0x247c4468a070752 0x1dc4368803f0c86 0x8c03384311696) (w 0x146401080191016 0x8e0168001007a 0x400c880b0076 0xb7c5278956807b))) (q (q (w 0xfe00c8891058e 0xb14021c4750001 0x64405803f09e6 0x2d2c3b886d10002) (w 0xb4a01fc0670862 0xf401f86430086 0x401180370042 0x4a010c02d028e)) (q (w 0x3a400080238512 0x3a401140378002 0x39425987e28047 0x230419a841b03ee) (w 0xe9404885f504ce 0xdc03383db1082 0x4261814713fe 0x11a40094037805a)))) (q (q (w 0x401b803d88ea 0x29b42db82aa806f 0x82c4a6894f0dce 0x1d9c2ac80e5002a) (w 0x237c3f181a50ed2 0x226c46d85f50b6a 0x75c10083c70122 0x86c42080b9074a)) (q (w 0x12bc307801300ce 0x2a440b58b330922 0x1634029861f0986 0x8401b81470bda) (w 0x1fc0190002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835129),(1,62644372531151252601456014792071651359),(2,67),(3,16980386007),(4,140200551743609),(5,2150148362716445149295238034014212),(7,9335137995816192082082),(9,1786060),(10,36573843362459620370456612),(12,2072697),(14,8892402627248280838349),(15,9798992004),(16,16107765881),(17,1148544363917926600),(18,1013428677844246687),(19,170158797516475898860360217025355199012893),(20,3099219652964123844614),(21,131955758366841),(22,52),(23,11544076425),(24,8892362086603686486152),(26,15369674953),(27,140203169218681),(28,8322211925),(29,9408920468511134507208),(30,1843413),(31,9408794350676788322357),(32,3457034754751937762098305753108577007054331924),(41,1148550411634614491),(49,8892344071105665376389),(50,534853873785721177942084698257),(51,14362288214),(53,103366625961301252696891399),(59,6267413136957765952360033013702676),(60,95118360191109),(61,1085493418036633776),(63,1139543212245262498),(64,7748474770410060284051),(65,52291945368091361583186053),(67,571997517233665424539738456211),(68,8892303531561723658385),(69,108202919607636518030991401),(71,57127722438029772881797261),(72,123703179010133),(75,812120101421584147895967621137),(76,9408979020803177160866),(77,1085491220154228896),(80,140200551743650),(82,72845344585069535083765900),(84,62870046289712769255145606),(86,8892371100950639321293),(87,15101239416),(88,124824616379946375282081811),(89,9408875425917187055816),(91,886458763716739102561779728391),(92,9408924972111030304968),(94,9408924963310440538269),(95,9408979014206577369250),(96,2535563669436711720926666868187157),(98,123709488152735),(100,1393961289188134250353461388957619901207666711),(101,37782658488106155097006109),(102,1085498365838753965),(103,255046176753645897292802596905),(108,140202833797328),(113,102266259734690),(124,132506252460233),(136,1148557008704086178),(137,1148550411634647206),(140,9408825870374541697174),(142,139104663568484),(143,1139543212245459132),(146,1080990918592012489),(147,73752924578173869939130501),(148,732933349487109038338541428774),(151,9003096601389707141321),(154,26297272802364132197392413),(157,11437229051169969790983),(158,968384431541878919),(159,9408924972110761762978),(163,40),(167,950370033166598281),(170,9408920465211995185272),(171,123709488275657),(177,72846304000439192561197189),(178,123709689569481),(180,65969835572561579593625520990469922822),(181,1148555360108077246),(182,1135030815719129209),(183,1040450275608510599),(184,77078097884006441846825117),(185,93393356942914329716006948),(188,1148550408748392593),(189,1148541614467653792),(197,103915527094429),(198,7584096343),(199,127008023060627),(200,1085491220154351761),(204,8523620439),(211,76775681912126304075489481),(213,77077913177855133291372701),(214,77077323008157661598580856),(216,11544076420),(226,77078097798411661318832287),(232,8301940144665397461127),(233,9335020892328396644514),(234,132506252435657),(244,9408947495606255190178),(246,12819161222),(247,20937876497287303352027812375535460393),(250,15384980920974245797908),(252,1085491219684466847),(254,1148549861811642583),(256,132503634845858),(257,1148550411634221218),(259,9408686251090384273568),(264,1130533264211607716),(268,1040449725718405255),(269,138552828133500),(271,1085495067304075437),(272,1148549861341847756),(274,1098995421161267333),(278,262470492295739760873408970758),(279,31133566480215799031472148),(281,123158724812887),(282,1148550411634589855),(284,15100780664),(285,9039760383413524357277),(294,1022569605868670920266206339113),(295,138546988908641),(297,1148541615004164216),(298,1148540514217484408),(299,16107970717),(306,1085493418036633764),(309,69288118900976797830923147639467089926),(310,1967626490881102020949895972913181),(311,13134536689678197006341),(312,1148541615004549240),(313,609136927743874817037295599753),(315,1008928926306238620),(317,76775681939149551442460846),(318,1022569605757963434224976732191),(323,1112516666678870180),(329,628947897159993720095179522198),(331,72846230222470646263251077),(332,1085495618804056136),(333,1013430327178821792),(336,2072801),(347,1013432525396369528),(349,131949919141985),(351,3984960646211910934569),(353,1842008532686258180),(357,8892375604549393973412),(359,11437553313092724973609),(362,9371959417022582866041),(364,9371648620261259255829),(365,1013427578130890780),(369,314467903544966805623409025044),(370,9408924972110828871878),(373,1387174659954745364),(379,139103322161272),(381,1085494518890438791),(390,255046176163273525740431646761),(391,232759326963785807757710770198),(392,1148538315999994006),(395,11953940565911115702276),(408,812120101642945080629511397444),(411,30528955996465790372356113),(413,8191322747111268933786),(414,30528623955072463600427028),(419,11363577188362450542621),(421,8302016735550037917817),(425,126034354072504369630748708),(433,1966243),(445,123709958062288),(447,15053020595190753755202),(455,1013431976446238880),(460,1085498367650930864),(462,108202698242201285109932073),(466,963886876610789430),(468,11437445226701668032534),(470,2109625641027444592700024500305942),(472,9076784491345179041942),(479,11363757328498919055401),(480,93997782959226897801060393),(493,8486515701484524347494),(494,16980295800),(500,37782178881774034973245469),(520,140203706245335),(525,255042247670882120309248696342),(533,7969898751339095310469),(534,8892371098751414640836),(553,1040455223679312073),(559,70126220901799928511668391),(565,139646030585943),(573,11363757346091440709661),(575,1144024264904482888),(580,343040685466027991641699281211697637982344),(590,32039670540121858879045636),(593,314467903544966815519147991081),(596,9076811514592278274198),(604,1148553159608090783),(607,1148550411634647175),(628,118207634505848),(638,9371959417022582857849),(654,767599599632551060938045169705),(656,70125999554385140944257157),(665,9408911461309530554439),(672,16980508829),(675,14647097636781151133702),(679,9408924972109151125670),(680,16980508885),(688,13429734148748914294828),(713,16980287608),(715,139654017630382),(723,3099179116718851145732),(731,12617996333166656675859),(744,11363649245956488470569),(748,9113547359708362563741),(753,1022421581635739802),(766,37885431984442847977926585437865189407),(772,2150098843603716459575852614696964),(773,17047617633),(778,609136020532996765652469596294),(786,93997782959210404992327709),(792,140203706269886),(793,37783433354946639397535773),(796,138546988908657),(806,1751936540138848260),(807,3481897),(809,1787965337157812228),(810,886396201694690895436865437737),(814,3514711),(816,3514653),(817,3547445),(832,1148557009375502524),(833,3547421),(839,1531272257522008083),(842,7261659776110605797251718872227881),(844,9372031486712591728848),(849,3547433),(852,1783483730447679532),(856,9408924972109419585698),(863,3416373),(872,3547447),(883,124825059259460919339827222),(893,3481929),(894,3514697),(897,14610298737421724516418),(905,3514709),(907,3468384250459064549396),(909,12544182333624451244061),(920,3514721),(943,1860053722890649650),(963,3383679),(964,126457259958377),(970,14631403640),(1029,139654890127481),(1042,116558702747783),(1112,228706539602008),(1113,139646366318689),(1115,80273342496888),(1178,10920940888539839766533),(1190,3416421),(1191,3383639),(1192,3383607),(1195,1396149973036736534),(1196,11437373172956055117855),(1206,3416405),(1210,8523368657784919367830),(1236,3383655),(1245,1387141674270367780),(1260,1396146124611698710),(1261,89464237222577360865640456),(1269,138546519089249),(1281,1139548160853319868),(1284,1135023662853726292),(1285,1135017065783959624),(1287,139654889152566),(1289,139646366318705),(1300,4990042280206309504225031604060308),(1303,648584323548848157),(1308,232759024658503399257558917151),(1323,1148540514956050552),(1324,140204712845471),(1327,1148521270884958367),(1352,1148550411634589886),(1361,5111771402567281864138860839272596),(1367,16979828856),(1378,72846304000439192561197192),(1379,1085487370991116408),(1382,9261373541367982907558),(1391,1148557009576632508),(1396,1148538315999994054),(1406,119311306784854),(1408,86321663099000),(1412,9076770979996407218326),(1413,124523196739434889154707464),(1425,72845344589573134576918664),(1427,140202162692255),(1439,36875853429412795251048468),(1445,1693419986250965033),(1452,11363649245956354228265),(1471,626471413061271037147977580700),(1472,11363649242107862130708),(1488,126457260597391),(1494,1148550411231764639),(1504,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4c1e385710b69 0x14c01f800904c2 0x8401b858d0002 0x11d40094009805a) (w 0x112c1bd403f80a6 0xdc01f80088087 0x7a004c0210002 0x4600d8011002e)) (q (w 0x422284fd02d9 0xc3f940178032 0xe4a089231122 0x23a43e980270fe9) (w 0xc31b89331126 0x6e2fa80050032 0x17d400c800308fe 0x62419d80090f12))) (q (q (w 0xe00480170002 0x416a86370435 0x282447440278032 0x282c46a40378032) (w 0xa01fc0090032 0xe3c009846d08c6 0x40c48147002e 0x2401b8437004e)) (q (w 0xb445e04003807e 0x250449188910fe6 0x1fd406483a8808b 0x18dc4998893124a) (w 0x2d2c3b886d1008a 0x400184b1028e 0x9c1ff87890032 0xfc0048037086e)))) (q (q (q (w 0x3cc5d081508007 0x11b4231801b018a 0x62400b838f0026 0xdc21b80270f12) (w 0x40a3803f0012 0x18dc28e8892802f 0x2d2c3b886d1008a 0xb1c00b84b1028e)) (q (w 0x9c01b84370006 0x2401f80190002 0x5e00c8a0e8007 0xc00dc03d0001) (w 0xb2c0094003805a 0x67448b846d0a72 0xd1c00a85d10fa2 0x8400182f1054e))) (q (q (w 0x1dc433185370002 0x6401f84371696 0x18242a3868e802b 0x67c0d181bb0d52) (w 0xa5402f81e103be 0x92c13182010f52 0x24bc0028011002a 0x1da44b686a30a6e)) (q (w 0x1dc43688017059e 0xfc01b84371696 0x8400c81471282 0x5600480010312) (w 0x11f43e880c70081 0x12a400980250fe6 0x54163895701b6 0x17c44978005002e))))) (q (q (q (q (w 0x1dc433186d10006 0x5b401381471696 0xfc01b84370002 0xf400480191282) (w 0x11f400940038002 0x7d4458400588da 0x143e982d90566 0xdc21b81470a6e)) (q (w 0x18dc0008009007e 0xb4000803d0006 0x10c23481648007 0x193c09488da8013) (w 0x276416d86cd0c4a 0x6f429180e508fa 0x7541ed87e30696 0xac1d2813f175a))) (q (q (w 0x19c04880110986 0x40a3800302f6 0x12ac00940158036 0x4a004c4750012) (w 0x6e221829b073e 0x11449183c1122d 0x246411789248043 0x14fc010863705b2)) (q (w 0x11f41cd842d0d32 0x7e400d829b0026 0xf3401380370886 0x400c80171016) (w 0x5e00a81470006 0x112423a829b0025 0x5440583cd002e 0x62400180190002)))) (q (q (q (w 0x4a000c02d0002 0x2b7c00940038232 0x122a00ac5e703fa 0x2fc56f84b50a82) (w 0x5e00881110bce 0xe642c684110025 0x12540b487028033 0x6240bd803a8037)) (q (w 0x5600b80148043 0x14ca00bc5fb0e05 0x16c1164027836a 0x44c25f81ec8057) (w 0xee13383be806f 0x4a01fc07d0911 0x762c68053003a 0x120411081d30831))) (q (q (w 0x10fc1b183e50bde 0x10e2f581268083 0xd72022c17d1645 0xd4a015c3590056) (w 0x2b43ca4047834a 0x24f40118a128093 0x84509404b800e 0x120c23880128043)) (q (w 0x14e00880a0809f 0x62a02ac01101c5 0x440e240598022 0x17600886b080b7) (w 0x802030c01103d1 0x4410140678022 0x1c6008817080d3 0x2fa03ec011010d)))))) (q (q (q (q (q (w 0x440a740858022 0x1fe008807e810f 0x23a032c01100c9 0x440d5408d8022) (w 0x2460088206811f 0x262049c0110179 0x4400740958022 0x4615d8906801f)) (q (w 0x9b200fc07d003d 0x21400a8491054e 0x31c219833d122a 0x1fc40af855111ca) (w 0x2154008893f14b2 0x24dc46883bb0f9e 0x35c021407d920e 0x24dc03e89ea8087))) (q (q (w 0x104305407d920e 0x1dc13f404191ca 0x8bc48a8015054e 0xfbc4478267037a) (w 0x29643f8815f018e 0x2484320893f120e 0x1f442a8041126e 0x2e0200ac7cf120e)) (q (w 0x4943ca404184ce 0xd0c008893f15d2 0x27ac03e8447002a 0x12a008c907126e) (w 0x24dc003893d0042 0x5ec50940158022 0x24dc0038189127a 0x2392008c011002a)))) (q (q (q (w 0x241c12780158b26 0x1404199849c8043 0xc2c18385c1016e 0x1b1438983f90e36) (w 0x7d41a386cb0e8e 0x12e21980c704ce 0x3408280fb0c29 0x7c412381b105e2)) (q (w 0x177410885b50b2e 0x2dfc1cd83970ba6 0x47403f85671406 0x34159893c801b) (w 0x149448a804b054e 0xfbc42a84a3037a 0x1f3c495861f0042 0x223c48388d10022))) (q (q (w 0x1dc175400d9242 0xf942f58aa30176 0xacc1ff8afd0166 0x1fc40af8593127a) (w 0x863e78907164e 0xcbc1d480db1611 0x8448a830d0c4a 0x24f41598855037a)) (q (w 0x1f3c1ff8afd0b26 0x17bc447892111a2 0x24f2010c00d127e 0x12c15382b30d02) (w 0x8bc0de8525122a 0x8447280c710aa 0x24ac490800d127e 0x241c46880110f9e))))) (q (q (q (q (w 0xcf448a400d911e 0xfbc0638433001e 0x234400887cf002a 0x124021801e802b) (w 0xf941ff8afd02de 0x1d40398608803f 0xf2c1cf85b48043 0x17c01089da8087)) (q (w 0x12402187a68093 0x4c4095810d021e 0x1b0c32788b51256 0xacc2e886c50cc2) (w 0x334029404382be 0x2ec55185cb02d6 0x10443f880130086 0x24fc2c68069164e))) (q (q (w 0x2bf400f89150c76 0x443e783ff07ca 0x6200fc93d120e 0x14e400cc58d00d2) (w 0x32c31d8915127e 0x5449e801f11ca 0x1f3c447800d10aa 0x3648388d10022)) (q (w 0xb4431186950fe1 0x1af44a889a91782 0x223c42a8525068e 0x23943e782b311a2) (w 0x8c49f8921007a 0x560068007127a 0x3cc01283b1091d 0xe3a00fc007088a)))) (q (q (q (w 0x15f400986270922 0x6d406d85090952 0x1fc4168828b051a 0x14e449f85f9003e) (w 0x25443c384d7003a 0xd1c06586bd122a 0x5413385f110aa 0xf415988e5111e)) (q (w 0x11140038189127a 0x234400887cf001a 0x361db8330800f 0xb4406d81590fe1) (w 0x118c13b8bc10752 0x91c1a386bd12a2 0x1ec1538ac70492 0x47c2dc85b104f6))) (q (q (w 0x245429f807f0ace 0x164c47280c705c6 0x24fc00380110f9e 0x93c42a888f1242) (w 0x1952009c93f120e 0x4ec13582c90e8e 0xacc2ae855f1782 0x24f415f86250a36)) (q (w 0x2c9c2c989150fe2 0xd443e783ef006a 0x47a00ac267000e 0xbc018401d812a) (w 0xc443ca821f04ca 0x1af44a883a901b6 0x14fc00e893d08f6 0x2394063822f122a))))))) (q (q (q (q (q (q (w 0x2154009888f002a 0x1c22380110f9e 0x21c56240139242 0x3cc1d88975158e) (w 0x560c785f1088e 0xf942f48225116d 0xa4a00ec18f0432 0x1af44a8828d01b6)) (q (w 0x3c06389150082 0x18ec49e801d11ca 0x1f3c447826705a2 0x543f885f1088e) (w 0x21544838343127e 0x3e00880070026 0x2ba42f08ac708bd 0x3c00ac2e50a9e))) (q (q (w 0x44009853d0686 0x223a007c007088e 0x51c0d38915045e 0x31c00881d50f2a) (w 0x1c007815711ca 0xf3406c89210f9e 0x4e003800f0022 0x63c17d8163116d)) (q (w 0x111c00783cd0026 0x24f2003c011000e 0x241c32380070a82 0x2abc49e400f926e) (w 0xfa008c0070c76 0x11452b8061057a 0x2abc2f7817f04c6 0x4e08381030882)))) (q (q (q (w 0xc1c19c83330035 0x1cc404b835d0992 0x1b34367896d0df6 0xef402f85250d96) (w 0x68c005401b82c2 0x1a8c33181dd0076 0x52406e84c90e6a 0x6c5e083a90276)) (q (w 0x149402f83bd02c2 0x1e9a005c267037a 0x1104472800b0026 0x24ac45a83ff084a) (w 0x24f444780930fe2 0x18200dc007155e 0x3bc274801d8106 0xf942418a2914ae))) (q (q (w 0x24c2f7817f01aa 0x28a41f68064803f 0x40402287948047 0x11452b8060804b) (w 0x8c27480fd00f2 0x2c3d38263004a 0x2cc00f88e50866 0x223c557893d0036)) (q (w 0x24fc2f780930fe2 0xffc0bf81470022 0x2484003892b116a 0x2e483800f11a2) (w 0x6e49f8011120d 0x40411780311229 0x7e223888f0176 0xe6410f859100a9))))) (q (q (q (q (w 0xfb4040827300ce 0x7c09e8109116e 0x2484188842b0f2a 0x17bc0bf844710aa) (w 0x1c00d804f11ca 0x7200fc00f0016 0xf0448a8297096a 0x13a41d48b0100da)) (q (w 0x7c06d80ef01ea 0x17bc027809311ca 0x21540bf888f0036 0x2c2238921000e) (w 0x2e0038005001e 0x24fa00ecaaf000d 0x241c00380930022 0x10443ca4011801e))) (q (q (w 0x7e459858d0906 0x7449e80070016 0x422011c907001e 0x276c03c805709d2) (w 0xa9c06080130122 0x26ec34f80bb0f4e 0x11c19e833702e6 0x144c29c8915034a)) (q (w 0x18ec49f80690032 0x24ac01188e5111e 0x24f4003817f0016 0x21540078011003a) (w 0x2392008c8d1120e 0x24f40088433003e 0x23440058007003a 0x1c002800f120e)))) (q (q (q (w 0x3c11c8006800b 0xd0c2238014800f 0x148445b400f8a7a 0x3c00d845305f6) (w 0x63c1a180070a7a 0x160058005088e 0x1e00283dd1279 0x2e13381bd0759)) (q (w 0x1447b818d126d 0x1423588f6801f 0x140cc88f68023 0x245401a88e48027) (w 0x126411a893e802b 0x9c20640198922 0x2d6435e894f0dce 0x2e42c682df122a))) (q (q (w 0x248400c8199127e 0x234444782670836 0x130c00288f70466 0x6d416385328037) (w 0x253c3738959081a 0x24545ac86bd12a2 0x106c49080b90b1a 0x234400288f704ce)) (q (w 0x6c3f8849b08d6 0x1447b8233111e 0x2c447401b8986 0x8cc46883350a4a) (w 0x2e261800511ee 0xfc425c8305050d 0x994472879507b2 0x24540ce80350a7e)))))) (q (q (q (q (q (w 0x1afc4b685d11376 0x23dc44783a90d96 0x248400ec2df000a 0x126c49f87f10032) (w 0x6c00288f70932 0x17412a8a90803f 0xf6400a402385be 0x6f435e830f0ba2)) (q (w 0x99c00288f704fa 0x24fc00e801a802b 0x248400288f70332 0x66449f801b0046) (w 0x17f200ec00511ee 0x18340b582c7006e 0x54490805d0f2a 0x1447b888f04ce))) (q (q (w 0x66449f801d0fe2 0x6c00288f7003e 0x17b4566816a802b 0xb1c31d893f0b1a) (w 0xa64147828d036a 0x33c35e892112a2 0xd4444782670ba2 0x109c4728035122a)) (q (w 0x6c00288f7002a 0x560038855001e 0xcd4292824d1615 0xdfa00dc3bd00be) (w 0xa4161812d0726 0x26ec1ac802b126a 0x198c34186fd05d6 0x22c3a6874b0d46)))) (q (q (q (w 0x42c2be8525037a 0x131c0a986311242 0x125c00c8405098a 0x24ac45a84910926) (w 0x5d407380df01b6 0x1fc40cc893f05be 0x1447b888f01ca 0xf2c51784c88033)) (q (w 0x15643e785b5076a 0x1e144728619009e 0x1b1433181730e62 0x9540d2852f0ba2) (w 0x5ac54889150bee 0x23442c680690172 0x130c00288f70466 0x5c30c401d85be))) (q (q (w 0x3618b8561001a 0x9543ca846302a5 0x22d41f7800d071a 0x234052400d9256) (w 0x31c3e780590006 0x1b943a7800d11ca 0x5e449a864d0ca6 0x1bdc3d382eb0076)) (q (w 0xc343be869d0d7a 0x14940de824d0036 0x6400e8921066a 0x16640cc893f05be) (w 0x22d44688233001e 0x37c42a80db0986 0x3943f8817501ce 0x1447b8015111e))))) (q (q (q (q (w 0x100c1ce4003800e 0x1af430989a90ebe 0x174415f84d30a36 0x34c09b400d84ce) (w 0xbb40d88033022e 0x1ec132821f00ce 0xfa43e781190f2a 0xd429f88e5084e)) (q (w 0xb7c490800d122a 0x3c009893f0046 0x1fc40ba80070006 0x23dc447826701ca) (w 0x215400a80db000a 0x23c2ec80708007 0x124424d87f105be 0x1e9c00d8920801b))) (q (q (w 0x4e52f817900d2 0x1ac204826f0b4d 0x253432e80410b6e 0x28e436586cf0d7e) (w 0xbc448a82c7051a 0x2c49080690172 0x3400987f101ca 0x3c0a3888f04ce)) (q (w 0x1c15987cf02fe 0x23dc46882330022 0xc15384c3000a 0x1c5c060830e8017) (w 0x95409789148027 0x178c490805b03de 0x96c2ec81170476 0x23c16f802304c2)))) (q (q (q (w 0x1447b892b14be 0x5fc44781470c3e 0x1fc40728012802b 0x23941ec8427002a) (w 0x344478267009e 0xacc3e78011028e 0xa9c005800f000e 0x1447b892b0006)) (q (w 0x241c15086388007 0x1e49f89370006 0x2e00180af120d 0x10a41f482390f9d) (w 0x99c001890711a2 0x2c4728039111e 0x642006c00511ee 0x3e225847504e2))) (q (q (w 0x14fc132821f0361 0x1c4c1fb84db122a 0x11ec3198b3f0d8a 0x239403183d9018e) (w 0x99c07c800b056e 0x1f3c15988f7001a 0x1c17b893d0bf2 0x24fc0028003120e)) (q (w 0x754260400b911e 0x34005801181f2 0x1c0028003120e 0xc07c89068017) (w 0x11f415b4013801a 0xc483800b0026 0x241c0038011000e 0x1e002800d0006)))))))) (q (q (q (w 0x241c006844f02a9 0x4c2005c0070006 0x2c4330828f0042 0x1af436282c912a2) (w 0xf64063847b026a 0x24f400482b311ca 0x223c13380e50542 0x1447b892b116a)) (q (w 0x34001890710aa 0x163f8815d000e 0x263e787a70016 0x2a4051804d06d1) (w 0x113c0d683a10736 0x2c0c3806f079e 0x3400189070012 0xc4838257000e))) (q (q (w 0x245d680048013 0xc483800d000e 0x1440e840058f9e 0xe6c0548089104a) (w 0x3c0c882710742 0x143d3806f030e 0x345d683cd089e 0xc48380070012)) (q (w 0x604129809a800b 0x340038009000a 0xb40008003120e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h58 h59 h64 h76 h92 h96 h103 h110
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3986 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2179,(R u57 Z3118 57)⟩,⟨⟨Z289,(R Z4055 u91 91),Z289,Z289⟩,(R (R Z1312 u28 28) u58 58),(R u110 Z2372 110),Z3456⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4135,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2618 u59 59),Z3663⟩,⟨(R u76 Z816 76),(R u101 Z1890 101),Z2812,Z3875⟩⟩,⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R u85 Z1109 85),Z2221,(R u64 Z3215 64)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u21 Z1464 21),Z2399,Z3512⟩,⟨⟨(R Z666 u69 69),(R Z4151 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1753,Z2655,Z3733⟩,⟨Z896,(R u110 (R u101 Z1940 101) 110),Z2882,Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4021 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u76 Z2253 76),(R u64 Z3272 64)⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,(R u96 Z1542 96),(R Z2434 u103 103),Z3566⟩,⟨⟨Z731,Z4167,Z731,Z731⟩,Z1788,(R (R Z2695 u84 84) u124 124),Z3780⟩,⟨Z954,Z2034,(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4038 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u96 Z1223 96),(R u110 (R u101 Z2310 101) 110),Z3337⟩,⟨⟨Z529,Z4119,Z529,Z529⟩,Z1595,(R Z2562 u58 58),Z3613⟩,⟨Z786,Z1845,Z2776,Z3835⟩,⟨(R Z1015 u28 28),(R u57 Z2080 57),(R u121 Z2942 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1080 21),(R Z2193 u59 59),(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),(R Z4059 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1358,(R u110 Z2376 110),Z3470⟩,⟨⟨(R u76 Z613 76),Z4139,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1726,Z2642,Z3670⟩,⟨(R u96 (R u76 Z822 76) 96),(R u101 Z1901 101),Z2830,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),Z2225,Z3257⟩,⟨⟨Z405,Z4090,Z405,Z405⟩,Z1506,Z2409,Z3521⟩,⟨⟨Z677,Z4155,Z677,Z677⟩,Z1760,Z2660,Z3754⟩,⟨Z901,(R u37 Z1961 37),Z2895,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4025 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2260,(R u64 Z3281 64)⟩,⟨⟨Z479,Z4107,Z479,Z479⟩,Z1565,(R Z2457 u46 46),Z3572⟩,⟨Z743,Z1811,(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨(R (R Z983 u84 84) u91 91),Z2052,(R u121 Z2930 121),Z3955⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4042 u90 90),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1242 57),(R u110 Z2356 110),Z3352⟩,⟨⟨(R Z533 u12 12),Z4123,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 (R u92 Z1637 92) 96),Z2588,Z3637⟩,⟨(R (R Z802 u12 12) u32 32),Z1866,Z2791,Z3859⟩,⟨(R u21 Z1050 21),(R u121 Z2100 121),(R u121 Z2978 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1084 21),Z2202,Z3158⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4063 u91 91),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,(R (R Z1366 u28 28) u59 59),Z2382,Z3491⟩,⟨⟨Z622,Z4143,Z622,Z622⟩,Z1732,Z2646,Z3712⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z2841,Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),Z2231,(R Z3261 u128 128)⟩,⟨⟨Z429,Z4095,Z429,Z429⟩,Z1518,Z2415,Z3534⟩,⟨⟨(R Z697 u46 46),Z4159,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1770,Z2664,Z3762⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1972 37),(R Z2907 u128 128),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4029 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,(R Z2270 u124 124),Z3319⟩,⟨⟨(R u76 Z489 76),(R Z4111 u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1572,Z2488,Z3579⟩,⟨Z772,Z1818,(R u101 (R u85 Z2736 85) 101),Z3813⟩,⟨Z990,Z2056,(R u121 Z2934 121),Z3959⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4046 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1256,(R u110 Z2362 110),Z3399⟩,⟨⟨(R u76 Z543 76),Z4127,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R u96 Z1656 96) u128 128),Z2592,Z3644⟩,⟨(R u96 Z806 96),Z1870,Z2795,Z3864⟩,⟨(R u85 Z1060 85),(R (R Z2138 u46 46) u58 58),(R u121 Z3039 121),(R Z3978 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z2217,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z360,Z4081,Z360,Z360⟩,(R u21 Z1452 21),Z2388,Z3500⟩,⟨⟨Z648,Z4147,Z648,Z648⟩,Z1749,Z2650,Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z2859,(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),Z2240,(R u64 Z3266 64)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R u96 Z1530 96),Z2424,Z3559⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,Z1775,Z2674,Z3773⟩,⟨Z943,Z2022,(R Z2911 u128 128),Z3947⟩⟩,⟨⟨⟨Z147,(R Z4033 u84 84),Z147,Z147⟩,(R u96 Z1216 96),(R u37 Z2291 37),Z3325⟩,⟨⟨(R Z510 u90 90),Z4115,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u96 Z1583 96),Z2541,Z3604⟩,⟨Z776,Z1839,Z2753,Z3825⟩,⟨Z1001,(R u57 Z2067 57),(R u121 Z2938 121),(R Z3963 u84 84)⟩⟩,⟨⟨⟨Z285,(R Z4051 u91 91),Z285,Z285⟩,Z1296,(R u110 Z2368 110),Z3424⟩,⟨⟨(R Z564 u91 91),Z4131,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2610,Z3653⟩,⟨(R u96 Z811 96),(R u37 Z1879 37),Z2803,Z3871⟩,⟨(R u85 Z1065 85),(R (R Z2143 u46 46) u58 58),(R u57 Z3106 57),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1076,Z2185,(R u57 Z3124 57)⟩,⟨⟨Z290,(R Z4056 u91 91),Z290,Z290⟩,(R Z1313 u58 58),(R u110 Z2373 110),Z3458⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4136,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2619 u59 59),Z3665⟩,⟨(R u96 Z817 96),(R u101 Z1891 101),Z2813,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),Z2222,(R u64 Z3220 64)⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,Z1470,Z2400,Z3515⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1754,Z2656,Z3735⟩,⟨Z897,(R u101 Z1941 101),Z2888,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4022 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2254,(R u64 Z3275 64)⟩,⟨⟨Z476,Z4104,Z476,Z476⟩,Z1546,Z2435,Z3568⟩,⟨Z734,Z1799,(R (R Z2697 u84 84) u124 124),Z3783⟩,⟨Z956,Z2048,(R u57 Z2927 57),Z3952⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4039 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u96 Z1228 96),(R u110 (R u101 Z2311 101) 110),Z3339⟩,⟨⟨Z530,Z4120,Z530,Z530⟩,Z1599,(R Z2563 u58 58),Z3620⟩,⟨Z792,Z1854,Z2777,Z3841⟩,⟨(R u21 Z1044 21),(R u57 Z2083 57),(R u121 Z2943 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),(R Z2194 u59 59),(R u121 Z3138 121)⟩,⟨⟨(R Z323 u5 5),(R Z4060 u91 91),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1363 u28 28) u59 59),(R u110 Z2377 110),Z3471⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1727,Z2643,Z3696⟩,⟨Z830,(R (R u101 (R Z1904 u69 69) 101) u103 103),Z2832,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),Z2226,(R Z3258 u128 128)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,Z1507,Z2411,Z3522⟩,⟨⟨(R Z694 u46 46),(R Z4156 u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1761,Z2661,Z3756⟩,⟨Z903,(R u37 Z1969 37),Z2898,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u76 Z2262 76),(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R Z480 u12 12),Z4108,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1566,(R u110 Z2463 110),Z3574⟩,⟨Z744,(R Z1813 u103 103),(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨(R (R Z984 u84 84) u91 91),Z2053,(R u121 Z2931 121),Z3956⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4043 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1245 57),(R u110 Z2358 110),Z3375⟩,⟨⟨(R Z534 u12 12),Z4124,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 (R u92 Z1638 92) 96),Z2589,Z3639⟩,⟨(R (R Z803 u12 12) u32 32),Z1867,Z2792,Z3861⟩,⟨(R u21 Z1053 21),(R u121 Z2102 121),(R u121 Z2980 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2203,(R u64 Z3160 64)⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4064 u91 91),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,(R Z1367 u59 59),Z2383,Z3493⟩,⟨⟨(R Z640 u5 5),Z4144,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1734,Z2647,Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1912 37),Z2850,Z3897⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),Z2234,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1519,Z2418,Z3543⟩,⟨⟨(R u110 Z704 110),Z4160,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1771,Z2665,Z3763⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1973 37),Z2908,(R Z3943 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,Z2276,Z3321⟩,⟨⟨(R u76 Z496 76),Z4112,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1575 u32 32),(R u57 Z2490 57),Z3589⟩,⟨Z773,Z1819,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨Z992,Z2057,(R u121 Z2935 121),Z3960⟩⟩,⟨⟨⟨Z258,(R (R Z4047 u90 90) u124 124),Z258,Z258⟩,(R u121 Z1280 121),(R u110 Z2365 110),Z3401⟩,⟨⟨(R u76 Z545 76),Z4128,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1659,Z2593,Z3645⟩,⟨(R u76 Z808 76),(R u37 Z1873 37),Z2796,Z3866⟩,⟨(R u85 Z1061 85),(R (R Z2140 u46 46) u58 58),(R u64 Z3069 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2218,(R u110 Z3204 110)⟩,⟨⟨Z370,Z4082,Z370,Z370⟩,(R u21 Z1456 21),Z2389,Z3506⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,Z1750,Z2651,Z3722⟩,⟨(R u85 (R u65 Z875 65) 85),(R u110 (R u101 Z1936 101) 110),(R u64 Z2861 64),(R Z3902 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4017 u84 84) u90 90),Z88,Z88⟩,Z1154,(R Z2245 u12 12),(R u64 Z3267 64)⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,Z1536,Z2427,Z3560⟩,⟨⟨Z725,Z4164,Z725,Z725⟩,Z1782,Z2676,Z3774⟩,⟨Z944,Z2028,(R u57 Z2923 57),Z3948⟩⟩,⟨⟨⟨Z151,(R (R Z4034 u90 90) u91 91),Z151,Z151⟩,(R u96 Z1217 96),(R Z2299 u46 46),Z3327⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R u96 Z1587 96),Z2547,Z3608⟩,⟨Z777,Z1842,Z2766,Z3829⟩,⟨(R Z1011 u28 28),(R u57 Z2070 57),(R u121 Z2939 121),(R Z3964 u90 90)⟩⟩,⟨⟨⟨Z286,(R Z4052 u91 91),Z286,Z286⟩,Z1305,(R u110 Z2369 110),Z3427⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4132,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u37 (R u1 Z1678 1) 37),Z2613,Z3656⟩,⟨(R u96 Z813 96),(R u37 Z1882 37),Z2804,Z3872⟩,⟨(R u85 Z1068 85),(R u110 Z2150 110),(R u57 Z3111 57),(R Z3983 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1077 21),Z2188,Z3129⟩,⟨⟨(R Z295 u69 69),(R Z4057 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R u110 Z2374 110),Z3467⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4137,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,Z1712,(R Z2620 u59 59),Z3666⟩,⟨(R u96 (R u76 Z820 76) 96),(R u101 Z1892 101),Z2823,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,Z2223,Z3231⟩,⟨⟨Z403,Z4087,Z403,Z403⟩,Z1496,Z2401,Z3517⟩,⟨⟨(R Z670 u69 69),Z4153,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1755,Z2657,Z3739⟩,⟨Z898,(R u37 Z1959 37),Z2889,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4023 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u76 Z2256 76),(R u64 Z3276 64)⟩,⟨⟨Z477,Z4105,Z477,Z477⟩,(R Z1551 u90 90),(R u64 Z2443 64),Z3569⟩,⟨Z736,Z1800,(R (R Z2698 u84 84) u124 124),Z3784⟩,⟨Z962,Z2049,(R u57 Z2928 57),Z3953⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4040 u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1231 u84 84),(R u101 Z2313 101),Z3341⟩,⟨⟨Z531,(R Z4121 u124 124),Z531,Z531⟩,(R Z1605 u91 91),(R Z2565 u58 58),Z3632⟩,⟨(R (R Z798 u12 12) u32 32),Z1855,Z2778,Z3854⟩,⟨(R u21 Z1046 21),(R u121 Z2093 121),(R u121 Z2945 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1082 21),(R Z2195 u59 59),(R u121 Z3143 121)⟩,⟨⟨(R Z326 u5 5),(R Z4061 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1364 u28 28) u59 59),(R u110 Z2379 110),Z3488⟩,⟨⟨Z619,Z4141,Z619,Z619⟩,Z1728,Z2644,Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2837,Z3887⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2228,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1510,Z2412,Z3524⟩,⟨⟨(R Z695 u46 46),(R Z4157 u124 124),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1763,Z2662,Z3757⟩,⟨Z906,(R u37 Z1970 37),Z2904,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4027 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,(R u76 Z2264 76),Z3317⟩,⟨⟨(R Z481 u12 12),Z4109,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1570,(R u110 Z2472 110),Z3577⟩,⟨Z748,(R Z1814 u103 103),(R u37 (R u21 Z2719 21) 37),Z3792⟩,⟨(R (R Z986 u84 84) u91 91),Z2054,(R u121 Z2932 121),Z3957⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4044 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1248 57),(R u110 Z2359 110),Z3384⟩,⟨⟨(R u76 Z539 76),Z4125,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 (R u92 Z1643 92) 96),Z2590,Z3641⟩,⟨(R u76 Z804 76),Z1868,Z2793,Z3862⟩,⟨(R u21 Z1057 21),(R u121 Z2106 121),(R u121 Z3036 121),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1086 21),Z2207,(R u64 Z3162 64)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4079,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1447,Z2386,Z3495⟩,⟨⟨(R Z643 u5 5),(R Z4145 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1735,Z2648,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R Z2855 u103 103),Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),Z2235,Z3263⟩,⟨⟨(R u65 Z440 65),(R Z4097 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1524 u32 32),Z2420,Z3545⟩,⟨⟨Z705,Z4161,Z705,Z705⟩,Z1773,Z2666,Z3764⟩,⟨Z936,Z2011,(R Z2909 u128 128),(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4031 u84 84) u124 124),Z139,Z139⟩,Z1201,(R u37 Z2287 37),Z3322⟩,⟨⟨(R u76 Z498 76),Z4113,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1577 u32 32),Z2511,Z3598⟩,⟨Z774,Z1820,(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨Z993,(R Z2060 u103 103),(R u121 Z2936 121),Z3961⟩⟩,⟨⟨⟨Z261,(R Z4048 u90 90),Z261,Z261⟩,Z1293,(R u110 Z2366 110),Z3412⟩,⟨⟨(R u76 Z547 76),Z4129,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3651⟩,⟨(R u96 (R u76 Z809 76) 96),(R u37 Z1875 37),Z2797,Z3868⟩,⟨(R u85 Z1062 85),(R Z2141 u58 58),(R (R (R Z3076 u28 28) u58 58) u59 59),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2219,(R Z3206 u128 128)⟩,⟨⟨Z376,Z4083,Z376,Z376⟩,(R u21 Z1461 21),Z2394,Z3508⟩,⟨⟨Z656,Z4149,Z656,Z656⟩,Z1751,Z2652,Z3724⟩,⟨Z883,(R u101 Z1938 101),Z2863,Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4018 u84 84) u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),Z2250,(R u64 Z3269 64)⟩,⟨⟨Z465,Z4101,Z465,Z465⟩,(R u96 Z1540 96),(R Z2430 u103 103),Z3563⟩,⟨⟨Z727,(R Z4165 u124 124),Z727,Z727⟩,Z1785,Z2679,Z3775⟩,⟨Z945,Z2029,(R u57 Z2924 57),Z3949⟩⟩,⟨⟨⟨Z157,(R Z4036 u90 90),Z157,Z157⟩,Z1218,(R u110 (R u101 Z2304 101) 110),Z3328⟩,⟨⟨Z524,Z4117,Z524,Z524⟩,(R u96 Z1588 96),Z2557,Z3609⟩,⟨Z779,Z1843,Z2770,Z3830⟩,⟨(R Z1013 u28 28),(R u57 Z2074 57),(R u121 Z2940 121),(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z287,(R Z4053 u91 91),Z287,Z287⟩,(R (R Z1310 u28 28) u58 58),(R u110 Z2370 110),Z3445⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4133,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3658⟩,⟨(R u76 Z814 76),(R u37 Z1885 37),Z2806,Z3873⟩,⟨(R u85 Z1069 85),Z2167,(R u57 Z3112 57),(R Z3984 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R Z2191 u59 59),(R u121 Z3132 121)⟩,⟨⟨(R Z296 u69 69),(R Z4058 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1355,(R u110 Z2375 110),Z3469⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4138 u124 124),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1723,Z2641,Z3668⟩,⟨(R u76 Z821 76),(R u101 Z1898 101),Z2829,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4007,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,Z2224,(R Z3237 u59 59)⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,Z1500,Z2406,Z3519⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,Z1758,Z2658,Z3752⟩,⟨Z899,(R u37 Z1960 37),Z2892,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R u76 Z2258 76),(R u64 Z3278 64)⟩,⟨⟨Z478,Z4106,Z478,Z478⟩,Z1553,(R u64 Z2445 64),Z3570⟩,⟨Z742,Z1801,Z2700,Z3786⟩,⟨Z981,Z2051,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩⟩,⟨⟨⟨Z174,(R Z4041 u90 90),Z174,Z174⟩,(R u57 Z1239 57),(R u101 Z2316 101),Z3351⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,(R u96 (R u92 Z1633 92) 96),(R Z2567 u58 58),Z3635⟩,⟨(R (R Z800 u12 12) u32 32),Z1865,Z2790,Z3858⟩,⟨(R u21 Z1049 21),(R u121 Z2096 121),(R u121 Z2977 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),Z2201,(R u121 Z3144 121)⟩,⟨⟨Z334,(R (R Z4062 u91 91) u124 124),Z334,Z334⟩,(R (R Z1365 u28 28) u59 59),(R u110 Z2380 110),Z3489⟩,⟨⟨Z621,Z4142,Z621,Z621⟩,Z1729,Z2645,Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z2839,Z3892⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2229,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4094,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1517,Z2414,Z3525⟩,⟨⟨(R Z696 u46 46),Z4158,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1765,Z2663,Z3759⟩,⟨Z908,(R u37 Z1971 37),(R Z2906 u128 128),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,(R u76 Z2267 76),Z3318⟩,⟨⟨(R u76 Z486 76),Z4110,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1571,(R Z2486 u128 128),Z3578⟩,⟨Z771,(R Z1817 u103 103),(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨(R Z988 u91 91),Z2055,(R u121 Z2933 121),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4045 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1251 57),(R u110 Z2361 110),Z3385⟩,⟨⟨(R u76 Z542 76),Z4126,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 (R u92 Z1649 92) 96),Z2591,Z3642⟩,⟨Z805,Z1869,Z2794,Z3863⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,(R u121 Z3037 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,Z2214,Z3167⟩,⟨⟨Z353,Z4080,Z353,Z353⟩,(R u21 Z1449 21),Z2387,Z3496⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,Z1737,Z2649,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),(R u110 (R u101 Z1933 101) 110),(R Z2858 u103 103),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z2237,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z446 65),(R Z4098 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1529 96),Z2421,Z3546⟩,⟨⟨Z718,(R Z4162 u124 124),Z718,Z718⟩,Z1774,Z2667,Z3765⟩,⟨Z941,Z2016,(R Z2910 u128 128),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4032 u84 84),Z141,Z141⟩,(R Z1206 u32 32),(R u37 Z2290 37),Z3323⟩,⟨⟨(R u76 Z500 76),Z4114,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 Z1582 96),(R u121 Z2516 121),Z3601⟩,⟨Z775,Z1822,(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨Z995,Z2064,(R u121 Z2937 121),Z3962⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4049 u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1294,(R u110 Z2367 110),Z3417⟩,⟨⟨Z556,(R Z4130 u124 124),Z556,Z556⟩,(R u37 (R u1 Z1672 1) 37),Z2604,Z3652⟩,⟨(R u76 Z810 76),(R u37 Z1876 37),Z2799,Z3870⟩,⟨(R u85 Z1064 85),(R (R Z2142 u46 46) u58 58),Z3105,(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2220,Z3211⟩,⟨⟨Z377,Z4084,Z377,Z377⟩,(R u21 Z1462 21),Z2395,Z3509⟩,⟨⟨Z660,Z4150,Z660,Z660⟩,Z1752,Z2654,Z3725⟩,⟨Z894,(R u110 (R u101 Z1939 101) 110),(R u64 Z2874 64),Z3909⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4020 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),Z2251,(R u64 Z3270 64)⟩,⟨⟨Z466,Z4102,Z466,Z466⟩,(R u96 Z1541 96),(R Z2432 u103 103),Z3564⟩,⟨⟨Z730,(R Z4166 u124 124),Z730,Z730⟩,Z1787,Z2685,Z3776⟩,⟨Z946,Z2033,(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨Z160,(R Z4037 u90 90),Z160,Z160⟩,(R u96 Z1222 96),(R u110 (R u101 Z2307 101) 110),Z3331⟩,⟨⟨Z528,Z4118,Z528,Z528⟩,(R u96 Z1589 96),Z2560,Z3610⟩,⟨Z781,Z1844,Z2771,Z3833⟩,⟨(R Z1014 u28 28),(R u57 Z2076 57),(R u121 Z2941 121),Z3968⟩⟩,⟨⟨⟨Z288,(R Z4054 u91 91),Z288,Z288⟩,(R (R Z1311 u28 28) u58 58),(R u110 Z2371 110),Z3446⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4134,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3661⟩,⟨(R u96 (R u76 Z815 76) 96),(R u37 (R Z1888 u5 5) 37),Z2811,Z3874⟩,⟨(R u85 Z1073 85),Z2170,(R u57 Z3117 57),(R Z3985 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
