import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2599798 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738221977645) (lf 68727060930605) (lf 136350046027806)) (node (lf 84672462880915) (lf 9445602264933327044768) (lf 2072701) (lf 131954818023496)) (node (lf 123708011454609) (lf 114912858284177) (lf 3162411) (lf 123708011454609)) (node (lf 12819226767) (lf 69825364418591) (lf 3359091) (lf 12819226767))) (node (node (lf 2483200005) (lf 106115557138605) (lf 1974385) (lf 16912769148)) (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 1720444884832075838) (lf 131955757547606)) (node (lf 1368103) (lf 102762974726246480931749908) (lf 3424567) (lf 1368103)) (node (lf 106114751766697) (lf 1013431976714698912) (lf 3539325) (lf 106114751766697))) (node (node (lf 13745036271623) (lf 69823350956079) (lf 1007715) (lf 123157516910646)) (node (lf 120407194820755) (lf 1044949476249731208) (lf 141303956119745) (lf 138555109113976)) (node (lf 101716168319113) (lf 6510256153) (lf 3342663) (lf 101716168319113)) (node (lf 11363716799950764785684) (lf 13208364209916567371846) (lf 1335320) (lf 11363716799950764785684))) (node (node (lf 42333143965709) (lf 9371810785588483047582) (lf 2039991) (lf 13423370312)) (node (lf 18144022470681) (lf 8707854109071898083468) (lf 3293463) (lf 18144022470681)) (node (lf 11879686309) (lf 68725718556749) (lf 3318163) (lf 11879686309)) (node (lf 106115288703145) (lf 16175145129) (lf 16912449560) (lf 106115288703145)))) (node (node (node (lf 1204357) (lf 68723839311901) (lf 139104396091597) (lf 1597603)) (node (lf 29139004497941) (lf 680003) (lf 14020088513050138345532) (lf 15033172052)) (node (lf 811043) (lf 132505178579145) (lf 3309867) (lf 811043)) (node (lf 62126769446959) (lf 140202833862875) (lf 3408249) (lf 62126769446959))) (node (node (lf 13221568645) (lf 139101174472877) (lf 13577312605488510795824) (lf 117659019165736)) (node (lf 118208171532423) (lf 118210990497927) (lf 141304359002337) (lf 126458870415456)) (node (lf 56628540153895) (lf 5839052823) (lf 3277117) (lf 56628540153895)) (node (lf 132504104607913) (lf 1153045214430625952) (lf 3441023) (lf 132504104607913))) (node (node (lf 22541666164741) (lf 69823216672815) (lf 811059) (lf 136351656640566)) (node (lf 33537319477275) (lf 1679555) (lf 3187075) (lf 33537319477275)) (node (lf 8560118005452542083208) (lf 8120967193) (lf 3260747) (lf 8560118005452542083208)) (node (lf 103366442524836) (lf 1908841) (lf 12885426200) (lf 103366442524836))) (node (node (lf 96217938927759) (lf 1441187619047702560) (lf 1761463) (lf 14362894422)) (node (lf 35736342749209) (lf 7449862223) (lf 3440925) (lf 35736342749209)) (node (lf 15906349229) (lf 105180088500219139439820828) (lf 3359079) (lf 15906349229)) (node (lf 864792845495992488) (lf 136905372803273) (lf 98966515908636) (lf 864792845495992488)))) (node (node (node (lf 1335431) (lf 68723570745373) (lf 1957999) (lf 14362001443)) (node (lf 46732801187861) (lf 1613893) (lf 139104127525053) (lf 16107044948)) (node (lf 29140078370853) (lf 132506252353737) (lf 3375413) (lf 29140078370853)) (node (lf 62126769446953) (lf 123710025162911) (lf 3506553) (lf 62126769446953))) (node (node (lf 2617434119) (lf 139100905906333) (lf 9445818464107210014928) (lf 117659824472116)) (node (lf 18143619768329) (lf 99135754491495030974873608) (lf 141304224751857) (lf 136354877866086)) (node (lf 8486322024707295297670) (lf 5839167561) (lf 3440961) (lf 8486322024707295297670)) (node (lf 3959857203) (lf 15906414757) (lf 9663873040) (lf 3959857203))) (node (node (lf 110510650499207) (lf 106115691405495) (lf 8121131093) (lf 12885590080)) (node (lf 103914654638235) (lf 1794243) (lf 3318163) (lf 103914654638235)) (node (lf 1417379) (lf 6376087635) (lf 3375445) (lf 1417379)) (node (lf 1499191) (lf 66527500755017) (lf 688152) (lf 1499191))) (node (node (lf 82209907429036952849055752) (lf 106115691389105) (lf 17249018041) (lf 16107724912)) (node (lf 35736342732817) (lf 16040714439) (lf 3227941) (lf 35736342732817)) (node (lf 7449485359) (lf 139103053766813) (lf 3539303) (lf 7449485359)) (node (lf 4228358203) (lf 893035) (lf 136349911810076) (lf 4228358203)))) (node (node (node (lf 873787397950718084) (lf 139101174472891) (lf 69826438291535) (lf 1925283)) (node (lf 1237015) (lf 918844288368394372) (lf 1153060608667254972) (lf 123159664394326)) (node (lf 12148088997) (lf 5839167571) (lf 3506485) (lf 12148088997)) (node (lf 106114751783081) (lf 1843297) (lf 3375485) (lf 106114751783081))) (node (node (lf 11208302727) (lf 69823350956091) (lf 9445818463007429755056) (lf 13087719478)) (node (lf 32437673631771) (lf 128107132035271) (lf 141304224686273) (lf 16108052592)) (node (lf 10920940888539839889416) (lf 8120885321) (lf 3342661) (lf 10920940888539839889416)) (node (lf 1482805) (lf 15570862244) (lf 136349106503696) (lf 1482805))) (node (node (lf 110512261177481) (lf 106115691372703) (lf 7852433461) (lf 15772155968)) (node (lf 88521357615255) (lf 15906513101) (lf 3547567) (lf 88521357615255)) (node (lf 3288703013) (lf 1810525) (lf 3178845) (lf 3288703013)) (node (lf 1396149973036613654) (lf 62129453998121) (lf 876568) (lf 1396149973036613654))) (node (node (lf 7674638256168252833928) (lf 7121298999747529801888) (lf 8389615707) (lf 17047249022)) (node (lf 123705863954577) (lf 62127843434513) (lf 3375401) (lf 123705863954577)) (node (lf 91277957943850287122137102) (lf 139103053652125) (lf 3375473) (lf 91277957943850287122137102)) (node (lf 35738222026805) (lf 1941739) (lf 105563719991326) (lf 35738222026805))))) (node (node (node (node (lf 155653) (lf 35738221977629) (lf 13429734148749316948012) (lf 139648580960286)) (node (lf 1220629) (lf 9445602263833815416992) (lf 14020088513050675347548) (lf 136352864600136)) (node (lf 864779649745649808) (lf 132506252353743) (lf 3195179) (lf 864779649745649808)) (node (lf 1450033) (lf 69825364353055) (lf 3391859) (lf 1450033))) (node (node (lf 4630814725) (lf 106115557138589) (lf 62129856946225) (lf 17046986878)) (node (lf 47832447049751) (lf 98531217821735768159698950) (lf 1720444884831944766) (lf 136353804124246)) (node (lf 30239724216359) (lf 1761367) (lf 3473719) (lf 30239724216359)) (node (lf 132503030833321) (lf 1153045214564941984) (lf 3359103) (lf 132503030833321))) (node (node (lf 22541666164743) (lf 69823350956063) (lf 1007699) (lf 126456051843126)) (node (lf 120409073901723) (lf 745549) (lf 141303419248833) (lf 139654620758136)) (node (lf 101716705222793) (lf 8120868937) (lf 3490121) (lf 101716705222793)) (node (lf 11363716796102272647188) (lf 13208364209916567371814) (lf 11274616856) (lf 11363716796102272647188))) (node (node (lf 86321394720901) (lf 1581121) (lf 2089175) (lf 688195)) (node (lf 18144022470673) (lf 1695823) (lf 3375385) (lf 18144022470673)) (node (lf 15906250925) (lf 51132995575837) (lf 3342687) (lf 15906250925)) (node (lf 136902151184565) (lf 16712016073) (lf 17046683672) (lf 136902151184565)))) (node (node (node (lf 1335429) (lf 33538661785629) (lf 16980484301) (lf 13423108168)) (node (lf 46731190542357) (lf 811075) (lf 114852565098911132447113276) (lf 15435874388)) (node (lf 1351843) (lf 114912724066449) (lf 3326251) (lf 1351843)) (node (lf 62125695672361) (lf 123710025195679) (lf 3424633) (lf 62125695672361))) (node (node (lf 13221666949) (lf 139101174472861) (lf 13577312605488242360368) (lf 123156577386536)) (node (lf 118209782210711) (lf 8486430125394151096454) (lf 141304358969569) (lf 131956428636256)) (node (lf 56628540203047) (lf 12617996332616565440534) (lf 3211583) (lf 56628540203047)) (node (lf 132503030800529) (lf 13060772241828601151522) (lf 3473791) (lf 132503030800529))) (node (node (lf 40134925950981) (lf 69823216672799) (lf 679987) (lf 139650191573046)) (node (lf 33537319477269) (lf 1794253) (lf 3227907) (lf 33537319477269)) (node (lf 8560118009301034107016) (lf 8120770585) (lf 3293515) (lf 8560118009301034107016)) (node (lf 103366442524820) (lf 66528037642343) (lf 548888) (lf 103366442524820))) (node (node (lf 113810124972175) (lf 11806208975238779502624) (lf 2039929) (lf 15033983072)) (node (lf 35736342749201) (lf 6375989263) (lf 3440927) (lf 35736342749201)) (node (lf 1433647) (lf 105181121531399715726917660) (lf 3408231) (lf 1433647)) (node (lf 1116998273120780468) (lf 136905372803241) (lf 10469670940) (lf 1116998273120780468)))) (node (node (node (lf 1597575) (lf 95509714816837451367415836) (lf 69826572574823) (lf 14362632278)) (node (lf 46732801122309) (lf 11953832472922519257092) (lf 140754468831452) (lf 16643981396)) (node (lf 29139809902597) (lf 123709085524113) (lf 3391797) (lf 29139809902597)) (node (lf 62125695639569) (lf 140202833862863) (lf 3539321) (lf 62125695639569))) (node (node (lf 4764917767) (lf 7084401006900703232156) (lf 8892402629997261095088) (lf 126455917625396)) (node (lf 1677910025) (lf 114912455614661) (lf 141304224751841) (lf 138553901154406)) (node (lf 1384489) (lf 8120885333) (lf 3473729) (lf 1384489)) (node (lf 3557187603) (lf 15839592644) (lf 86871082516496) (lf 3557187603))) (node (node (lf 110512261111943) (lf 106115691405471) (lf 8121131061) (lf 117660629778496)) (node (lf 103914654638221) (lf 1053962173398220994) (lf 3326211) (lf 103914654638221)) (node (lf 1433763) (lf 14967087323) (lf 3391829) (lf 1433763)) (node (lf 1396149973036711974) (lf 66527500754985) (lf 14362001432) (lf 1396149973036711974))) (node (node (lf 97317584773257) (lf 106115557171377) (lf 16712016057) (lf 16643981379)) (node (lf 35736342700049) (lf 13893165199) (lf 3309861) (lf 35736342700049)) (node (lf 3154436111) (lf 139103322218701) (lf 3178861) (lf 3154436111)) (node (lf 12685107355) (lf 909419) (lf 10940039198) (lf 12685107355)))) (node (node (node (lf 1089541) (lf 103916399665309) (lf 69826438291503) (lf 16107462768)) (node (lf 30238247673875) (lf 1630279) (lf 2089087) (lf 126458199326806)) (node (lf 11342749829) (lf 5704933395) (lf 3522869) (lf 11342749829)) (node (lf 132503030849705) (lf 123710025212065) (lf 3391869) (lf 132503030849705))) (node (node (lf 13355786375) (lf 35738356211743) (lf 1007733) (lf 109963377180726)) (node (lf 50029859676187) (lf 1044949476249747652) (lf 141304224555201) (lf 16643981419)) (node (lf 10920940892388331929608) (lf 5839069209) (lf 3211591) (lf 10920940892388331929608)) (node (lf 33538661720085) (lf 15839297700) (lf 10469212184) (lf 33538661720085))) (node (node (lf 756683911430455428) (lf 106115691307167) (lf 2089209) (lf 131954281152576)) (node (lf 8191075032088930599054) (lf 14832738501) (lf 3383707) (lf 8191075032088930599054)) (node (lf 4094042157) (lf 68725718605909) (lf 3277149) (lf 4094042157)) (node (lf 11437260579116744491030) (lf 132506789404873) (lf 1925144) (lf 11437260579116744491030))) (node (node (lf 1543675923) (lf 9445602264933595545776) (lf 8389615675) (lf 13422461000)) (node (lf 123708011454623) (lf 62127843418129) (lf 3424553) (lf 123708011454623)) (node (lf 11879702695) (lf 1826911) (lf 3457393) (lf 11879702695)) (node (lf 68723839311931) (lf 1958123) (lf 10603888670) (lf 68723839311931))))) (node (node (node (node (lf 9518817198302440767492) (lf 68723839311925) (lf 16980517101) (lf 12215148598)) (node (lf 29138736029715) (lf 565315) (lf 14020088513050675347516) (lf 139651399532616)) (node (lf 303139) (lf 123709085573265) (lf 3244331) (lf 303139)) (node (lf 62125695688745) (lf 105784551419033653416149022) (lf 3252619) (lf 62125695688745))) (node (node (lf 9463472261) (lf 139101174472885) (lf 13577312605488510992464) (lf 109962437656616)) (node (lf 84023517546408279781031942) (lf 118211393167559) (lf 1720444884026638398) (lf 138552827412566)) (node (lf 56628003282983) (lf 6376054855) (lf 3506487) (lf 56628003282983)) (node (lf 132504104607917) (lf 9445746397716005126304) (lf 3383707) (lf 132504104607917))) (node (node (lf 40134925950983) (lf 69823216705591) (lf 1007667) (lf 12214689846)) (node (lf 837756402579759250) (lf 12175328519692063703106) (lf 9482770506747171700928) (lf 139654889193596)) (node (lf 8560118009301034123428) (lf 5704851481) (lf 3162443) (lf 8560118009301034123428)) (node (lf 11363716799950764670996) (lf 13208337187768711561254) (lf 12080021528) (lf 11363716799950764670996))) (node (node (lf 112710479126669) (lf 11806208975238779502624) (lf 1892567) (lf 1597524)) (node (lf 35736342749213) (lf 6376005711) (lf 3490073) (lf 35736342749213)) (node (lf 12684992677) (lf 68725718556701) (lf 3514795) (lf 12684992677)) (node (lf 136901614280873) (lf 16712016041) (lf 86871887822876) (lf 136901614280873)))) (node (node (node (lf 1597573) (lf 68723570810925) (lf 16980484269) (lf 688163)) (node (lf 29138736029701) (lf 1614019) (lf 14020088509751603462204) (lf 876628)) (node (lf 1368227) (lf 132506252353741) (lf 3457327) (lf 1368227)) (node (lf 62126769446957) (lf 123710025162959) (lf 3449251) (lf 62126769446957))) (node (node (lf 13221798021) (lf 139100905971885) (lf 13577312604388730732592) (lf 136350717116456)) (node (lf 819742003734659206) (lf 8486466157489704943750) (lf 141304358904033) (lf 136354475212896)) (node (lf 56628540137479) (lf 122060220711062) (lf 3375425) (lf 56628540137479)) (node (lf 132504104607889) (lf 15906709701) (lf 3506559) (lf 132504104607889))) (node (node (lf 22541666230281) (lf 69823216607263) (lf 13651140117477859147826) (lf 13087801408)) (node (lf 85837127663781805736280084) (lf 1695939) (lf 3252619) (lf 85837127663781805736280084)) (node (lf 10994736881380318609442) (lf 1794139) (lf 3342667) (lf 10994736881380318609442)) (node (lf 101167217803412) (lf 62129454243913) (lf 1597464) (lf 101167217803412))) (node (node (lf 927837190414786694) (lf 1441187619047604256) (lf 206716307144808) (lf 15436636262)) (node (lf 18143888220177) (lf 14966989007) (lf 3490079) (lf 18143888220177)) (node (lf 3288719399) (lf 139103322218715) (lf 3424615) (lf 3288719399)) (node (lf 1116994424628740264) (lf 132506789159081) (lf 117658213859356) (lf 1116994424628740264)))) (node (node (node (lf 1335443) (lf 106115557187765) (lf 69826572574799) (lf 15033720928)) (node (lf 99516339626131) (lf 13758963909) (lf 140754468831420) (lf 16912449620)) (node (lf 10773096719422698307588) (lf 132506252353681) (lf 3424565) (lf 10773096719422698307588)) (node (lf 62126769446929) (lf 123710025097375) (lf 3187075) (lf 62126769446929))) (node (node (lf 4765048839) (lf 1564735) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 10330320810210796666888) (lf 128106595147973) (lf 141304224751809) (lf 139653412798566)) (node (lf 10920688686960707141640) (lf 5839167513) (lf 3522881) (lf 10920688686960707141640)) (node (lf 3959873587) (lf 15839592612) (lf 9664364560) (lf 3959873587))) (node (node (lf 110510650499205) (lf 140200686117051) (lf 8389566549) (lf 123158187999296)) (node (lf 1302559) (lf 6241787981) (lf 3350935) (lf 1302559)) (node (lf 1532079) (lf 14967070875) (lf 3424599) (lf 1532079)) (node (lf 1396149973036711958) (lf 57731273269289) (lf 15033171992) (lf 1396149973036711958))) (node (node (lf 7674638256168252850316) (lf 106115557171361) (lf 140754200363192) (lf 16644595832)) (node (lf 106113677910173) (lf 16040845519) (lf 3211559) (lf 106113677910173)) (node (lf 7449468967) (lf 123709890863261) (lf 3342701) (lf 7449468967)) (node (lf 104466222637210) (lf 876643) (lf 98966650126366) (lf 104466222637210)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 132507191861423) (lf 16643981347)) (node (lf 30238650343447) (lf 56630687899719) (lf 69826438225983) (lf 14362173526)) (node (lf 12148056197) (lf 102157552558725185994768402) (lf 3359031) (lf 12148056197)) (node (lf 132504104607919) (lf 141302345474257) (lf 3416479) (lf 132504104607919))) (node (node (lf 13356032135) (lf 69823350956087) (lf 958563) (lf 12214501430)) (node (lf 87421711769747) (lf 936859236700815496) (lf 141303956250849) (lf 16644923512)) (node (lf 10920940892388331913224) (lf 8120885273) (lf 3227975) (lf 10920940892388331913224)) (node (lf 11363464594523139899412) (lf 1892455) (lf 10603446296) (lf 11363464594523139899412))) (node (node (lf 900799099506311300) (lf 140200686117039) (lf 2040039) (lf 136352327729216)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 3457297) (lf 8191210140627843104918)) (node (lf 7315267629) (lf 68725718605853) (lf 3211615) (lf 7315267629)) (node (lf 136902151184567) (lf 16712081641) (lf 16107044888) (lf 136902151184567))) (node (node (lf 82814444134824463330082835) (lf 9445602264933595545760) (lf 8523833435) (lf 117661166649416)) (node (lf 123705863938193) (lf 123709085573321) (lf 3457321) (lf 123705863938193)) (node (lf 16040468655) (lf 69825498701855) (lf 3482023) (lf 16040468655)) (node (lf 33539064504349) (lf 1941613) (lf 117658348077086) (lf 33539064504349))))) (node (node (node (node (lf 1106053) (lf 68723839311917) (lf 16175177933) (lf 12886237248)) (node (lf 46732801122323) (lf 581699) (lf 14020088513050675216444) (lf 14362001492)) (node (lf 319523) (lf 123709085556937) (lf 3260715) (lf 319523)) (node (lf 35737416622097) (lf 123710025195735) (lf 3375481) (lf 35737416622097))) (node (node (lf 10000343173) (lf 106115557073053) (lf 13577312605488510992432) (lf 11274977320)) (node (lf 118208171532435) (lf 127008023060679) (lf 14093884496544365527102) (lf 139652339056726)) (node (lf 30239321546759) (lf 6376054807) (lf 3522871) (lf 30239321546759)) (node (lf 106114751733905) (lf 1153045214564843680) (lf 3408255) (lf 106114751733905))) (node (node (lf 13745036271621) (lf 69823216705567) (lf 811091) (lf 131953610063926)) (node (lf 1286173) (lf 1695949) (lf 3162371) (lf 1286173)) (node (lf 8560081976655523119240) (lf 8120868889) (lf 3195211) (lf 8560081976655523119240)) (node (lf 103916265447589) (lf 13208364209916567142438) (lf 12214255640) (lf 103916265447589))) (node (node (lf 918828892453707908) (lf 1441187619047702576) (lf 1892535) (lf 14362001475)) (node (lf 18144022437905) (lf 6375989319) (lf 3522841) (lf 18144022437905)) (node (lf 15906218149) (lf 68725718491165) (lf 3342691) (lf 15906218149)) (node (lf 136902151184553) (lf 15638012073) (lf 10940022812) (lf 136902151184553)))) (node (node (node (lf 1204359) (lf 68723570810909) (lf 9298240007368015970476) (lf 1335380)) (node (lf 46732801155093) (lf 1630403) (lf 141304224522429) (lf 1925204)) (node (lf 1351717) (lf 123709085556881) (lf 3178801) (lf 1351717)) (node (lf 35737416572945) (lf 140202833862871) (lf 3473785) (lf 35737416572945))) (node (node (lf 4764803079) (lf 139100905971869) (lf 132507057856721) (lf 12080283700)) (node (lf 18143619768341) (lf 1646665) (lf 141304358772929) (lf 15435915366)) (node (lf 88858040197222780681601030) (lf 6510272597) (lf 3408193) (lf 88858040197222780681601030)) (node (lf 3691421747) (lf 15906709669) (lf 3539327) (lf 3691421747))) (node (node (lf 40134926082057) (lf 96111964126363120197550110) (lf 8389599349) (lf 109964048269376)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 3293443) (lf 85837127663781805736230924)) (node (lf 1433773) (lf 6376104027) (lf 3227987) (lf 1433773)) (node (lf 103366241058964) (lf 62129454243881) (lf 13422362648) (lf 103366241058964))) (node (node (lf 82209907429036952849072136) (lf 1441187618913386528) (lf 17249018089) (lf 16107044931)) (node (lf 35736342732825) (lf 14966972615) (lf 3178789) (lf 35736342732825)) (node (lf 4228259887) (lf 123709890977949) (lf 3457383) (lf 4228259887)) (node (lf 1116998273120780456) (lf 136904835670185) (lf 126454307012636) (lf 1116998273120780456)))) (node (node (node (lf 1597587) (lf 106115557187741) (lf 69826572574767) (lf 15436374118)) (node (lf 99516339626117) (lf 13490495621) (lf 140754468700348) (lf 17046683732)) (node (lf 10773132750418740527108) (lf 8855378520966094717072) (lf 3473717) (lf 10773132750418740527108)) (node (lf 91882494582086001678942224) (lf 122610245099679) (lf 3219847) (lf 91882494582086001678942224))) (node (node (lf 10134560903) (lf 35738356244535) (lf 9445818464106941382832) (lf 136351522422836)) (node (lf 1269787) (lf 110514274869385) (lf 141304224686305) (lf 16107044971)) (node (lf 10920940892388331929636) (lf 6510272537) (lf 3547567) (lf 10920940892388331929636)) (node (lf 3691405331) (lf 129757942939812) (lf 117657408552976) (lf 3691405331))) (node (node (lf 110512261111941) (lf 106115691372719) (lf 8389566517) (lf 126456722931776)) (node (lf 86441664369572614550798358) (lf 7315628109) (lf 3416479) (lf 86441664369572614550798358)) (node (lf 1053944579064430754) (lf 122060556427418) (lf 3490135) (lf 1053944579064430754)) (node (lf 1396146124410372118) (lf 66528037642281) (lf 15435874328) (lf 1396146124410372118))) (node (node (lf 7674638256168252850312) (lf 106115288670369) (lf 8523849851) (lf 16913031292)) (node (lf 123705863954589) (lf 1712209) (lf 3227943) (lf 123705863954589)) (node (lf 4228243471) (lf 139103322218653) (lf 3285391) (lf 4228243471)) (node (lf 1548349) (lf 1007723) (lf 100066161770526) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 139100906021021) (lf 9372022478413690945710) (lf 16644333688)) (node (lf 30238247673863) (lf 56629748359175) (lf 1720444884832075870) (lf 15772336214)) (node (lf 6641602578041397330052) (lf 6241820693) (lf 3408183) (lf 6641602578041397330052)) (node (lf 132503030849681) (lf 1153045214564942032) (lf 3441021) (lf 132503030849681))) (node (node (lf 1122313) (lf 35738356146207) (lf 958515) (lf 117659958689846)) (node (lf 120407194837147) (lf 1044949476249747592) (lf 141303956250817) (lf 136355548954736)) (node (lf 101716705222821) (lf 8120967253) (lf 3293511) (lf 101716705222821)) (node (lf 11363716799950764785700) (lf 61029808136231) (lf 286744) (lf 11363716799950764785700))) (node (node (lf 24740957921293) (lf 9371810785588751548574) (lf 2040023) (lf 139650862661696)) (node (lf 1318945) (lf 15906611405) (lf 3391763) (lf 1318945)) (node (lf 7315234853) (lf 68725987057693) (lf 3244383) (lf 7315234853)) (node (lf 136901614297257) (lf 16175145161) (lf 16643981336) (lf 136901614297257))) (node (node (lf 10403111059) (lf 9445602264933595480224) (lf 8523833403) (lf 126457259802696)) (node (lf 123708011454621) (lf 132505178595529) (lf 3522857) (lf 123708011454621)) (node (lf 16040452263) (lf 69825364451359) (lf 3539313) (lf 16040452263)) (node (lf 68723570860085) (lf 68727060930637) (lf 126454441230366) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92c363c4770945 0x95412e81568d93 0x1b2e22184a284ab 0x6bc22c808f0381) (w 0x1b3e2d2851c8d9b 0x74a368c59d0b35 0x4540a682490246 0x132426684ef0a0a)) (q (w 0x131e00284c70996 0x752369c4130941 0x6bc0ea46d5888a 0x168a36cc0a30daf) (w 0x1b762cc86db8b4a 0x1b7e1c682a50659 0x1a52370c0890381 0x1b9634886e3880a))) (q (q (w 0x195625a84b30ca9 0x94e129825b02ad 0x1b9e2d185a50b0d 0x1ab430080fb0cb9) (w 0x1bae2ce852e8dd3 0x11322a3c5970a8d 0x14522c0c4db0b02 0x1b3c28845158b1a)) (q (w 0x1bbe1f784748ddb 0x177a2a9c59d0aa5 0xeca378c5cf07c6 0x11942e946f387ce) (w 0x1bde37585128deb 0x170c2e481e70bbd 0x170c0f085c88df3 0x1bf6154832c8df7)))) (q (q (q (w 0x1bba37fc23d0945 0x1694296470183ca 0x1c16367852c8e07 0x11d2383c26d03a6) (w 0x5cc0e9470987d2 0x6bc0e1417382ee 0x71421f81bc82ef 0x71622f86a6837b)) (q (w 0x16942bc470b88b6 0x1c3620284988af3 0x1262268c4d109c1 0x15842a544e18dca) (w 0x152e0a682c50a12 0x125a372c2a90031 0x1354285470f844a 0x16742c4450b829a))) (q (q (w 0x8bc24b47118a26 0x1c562ce85128e27 0x19d630f86750031 0xde438bc4090931) (w 0x1c0e38185a28e33 0xa3c372471b84da 0x14c42c6858a8dcb 0x9b438fc46d0e3b)) (q (w 0x1c8e2d285688e43 0x532392c4050861 0x15e42d145098a12 0x168e1bb87128af3) (w 0x10da389c2f1083d 0xb6c16947278986 0xe9c1d482ef06a6 0x1cae38282688e53))))) (q (q (q (q (w 0x70428ac5150b3d 0x2241af820f090e 0x16342cf435f88ae 0x1cb628a84868b3f) (w 0x1cbe0c180df04dd 0x74a398c23d03a5 0x166a399c23d0e56 0x1cd613486eb8dd6)) (q (w 0x1cde19b832f0ba1 0x4da39cc4d90b41 0x16342aa473b821e 0x1cf6121826c8aab) (w 0x1ce629387390909 0x16a4290c58d0a41 0x1d0625181d30e7f 0x1428285850995))) (q (q (w 0xee40b3840e8e87 0x8b40ab47458766 0x13ee2c684fa8e8f 0x75a3a3c21d0e8d) (w 0x6fa26dc4db0a3a 0x8f43834749835e 0x2fc1b883568e0f 0x1d2e20583b286e3)) (q (w 0x55a3a6c1af03a5 0x134a118c21f0462 0x15942ab44d389aa 0x155e04a81ca89ab) (w 0x121a3a7c23d0e99 0x1cd4243475188ee 0x70437b82688ea7 0x1d5e37584848eab)))) (q (q (q (w 0x1d66102845704de 0x150a3adc4010909 0x108c24245438aca 0x139e26c84e68ebb) (w 0xa0c140822704a5 0x22c2f4475f81ea 0x133426580048bd3 0x13242b984028997)) (q (w 0x13fa264c2c50a8a 0x136429344cd89b2 0x12822b9c1d309ff 0x60c2118279046a) (w 0x1d8e04781768ec3 0x53226cc4d90a35 0x14140a6451b8e86 0x1d0e22481d28a0b))) (q (q (w 0x70a2bdc57d0af5 0x17a23b2c459011e 0x2740ec45e9811e 0x1da622284a28ecf) (w 0x92c3b3476b8e62 0x13f62be84fc8edb 0x1dbe32981dd0c7d 0x1d4a3b8c1af03ad)) (q (w 0x11dc399823d087e 0x70422284868e67 0x135e26b85130b36 0x1474289c5a509f1) (w 0x100410684848a3b 0xb142a3855c8b37 0x157608e81cc8a8f 0x171431783350c61)))))) (q (q (q (q (q (w 0x18c637681c08b4b 0x1d4e136870503b1 0x1dce34c83350d11 0xe823bac3350d2d) (w 0xb741da47778722 0x23c34447798772 0xe0412184a28ef7 0xf64027813a8efb)) (q (w 0x1dfe1f1847487b3 0xebc0e447818982 0x12521d7c475092a 0x104c24f478382c6) (w 0x2e405d854a8f0b 0x127c2bc842a8173 0x15e62c685a88177 0x85e10b822702ad))) (q (q (w 0x1b22113c0ff0505 0x11140ed47878702 0x15f42d48523094e 0x129e2b6856f0b1a) (w 0xa041418257042d 0x1e2e22083c08f13 0x76a3c6c365090d 0xf0c29b84490a4e)) (q (w 0xe043c384a70b5e 0xea20edc24b0146 0xeba253c373060e 0x15e42b643af844a) (w 0x2ee23b80ba8a4f 0x9f414181a504a5 0x15be2be856e8af3 0xe9a3c3c391074d)))) (q (q (q (w 0xe8a3c7c303071a 0x15a23c8c38706de 0x167c2c545138a26 0x10da2c5c4870ad3) (w 0x12522cfc31107be 0x104c3454793880a 0x134c00247958d22 0x33c02f80b889a7)) (q (w 0x76a02fc0e3019a 0xf7423a40b98826 0x38e1ef8438819b 0x1a420edc5370a69) (w 0x1a0a0c9c5b50326 0x94c14045358676 0x16342b6453781f6 0x8a410c81568adb))) (q (q (w 0x1e5e23b84a08b1b 0x17ba3bec4770ef9 0xa0a359c6b30412 0x1b1a110c221034a) (w 0xfec20f42838702 0xab614782ac883f 0xa62155c28f0555 0x4340984299851a)) (q (w 0x4c61fc840e821b 0x1c4a08fc10b023d 0x12f438443f987f6 0x100e1f8840287f7) (w 0xc72083c107025d 0xa14149412f8512 0xa4e14382a0850b 0xeaa150c2870545))))) (q (q (q (q (w 0x41408a42a387ea 0x45e0828116822b 0x1d8a0bbc45302ed 0x8b43c1431d88b2) (w 0xeae1468728845b 0x131a1fac48109c1 0x133c0024105820a 0x1f626f807c800b)) (q (w 0x532207c5010299 0x141c0a644c78a06 0x5e62868178829b 0xb12267c5450589) (w 0x153416244df8a92 0x4be2a7812e858b 0x1132151c5670545 0x167403e444d8b06))) (q (q (w 0x11362ce844c80fb 0x5e226ec57d09b9 0x159427241798afa 0x13b62b284ec89cb) (w 0x133a207c595081d 0x165c26344cf8b2a 0x13c62c284f0898f 0x14f227bc58509ed)) (q (w 0x161409745018b0a 0x5362bb814c825f 0x14fa26fc57709bd 0x158400245038ac2) (w 0xb361668018800b 0x62146c28d0031 0xb2400c428f851e 0xb4616880188593)))) (q (q (q (w 0x62283c6610031 0x193400c450d8cca 0x14fe33b80188a7b 0x622a2c6790031) (w 0x19a400c45498ce2 0x153e31c80188a9b 0x622b0c66d0031 0x19ac00c45658b9a)) (q (w 0x5e00b82d28033 0xb4a2b3c60905a5 0x4c169400d801a 0xb4e30c85668027) (w 0x141a084c1090545 0x183c28642a38c16 0x1436303853c8a0f 0x151229ec6210a7d))) (q (q (w 0x186c2a4453f8c46 0x1526309854c8a8b 0x15822a6c6050a9d 0x17042b2454f8c2e) (w 0x6630a80188ac3 0x1c822b2c71f04dd 0x6c428d45678486 0x6f40e081130366)) (q (w 0x4c00b86748a37 0x7522bbc6bd001a 0x7022bec23b0146 0x160e0d7846d0e22) (w 0x15922c2c71d04d1 0x161423645658406 0xafa2cac2430b0b 0x19ea2cbc31107da))))))) (q (q (q (q (q (q (w 0x192a19cc3330672 0xe7a2cec2430476 0x18c436c45cd8606 0x1a4a302c23b035e) (w 0x104425046098682 0x185604d84ca8c17 0x9ba30bc0950a0d 0xfcc21346198322)) (q (w 0xe5c1b8461b87e2 0x2f4053808086e3 0x11a43244081812a 0x84c0a68528872f) (w 0x84e09483c4829b 0xdf6125837d0949 0x3400980170a19 0x18c02a80788a1b))) (q (q (w 0x18e20983c080ab 0x752294c09f0c29 0x2a437e4615813a 0x188e23d84868c43) (w 0x2a605380a90ce9 0x18e60b781710941 0xf12326c4490789 0x128a019c0310066)) (q (w 0x264196466188fe 0x19a61bd832c8ccb 0x19a2286c6590a19 0x19a604c86598536) (w 0x128211fc23f04d9 0x5c147447f88fe 0x340098548851f 0x1292335c69f002e)))) (q (q (q (w 0x1292336c26d0e06 0x111437f45278a4e 0x19c636786db03aa 0x4e2251c6db0945) (w 0xa6c19646778252 0x1cd43a846798132 0x15c2384c23d0dfb 0x1d5c134471189fe)) (q (w 0x1b3c36d876a8e27 0x1c7e27280b48e3b 0x6960d2819d02ad 0xa3e15282a9051d) (w 0x1ae400b80130a89 0x14b436781d48e43 0xaa402882be8e53 0x19c611e867080a3))) (q (q (w 0xa615f80290575 0x1cea39ac1290ea5 0x2640ec44fb89f6 0x11dc24f473b865a) (w 0x67c03480748eaf 0x1dae04e85fc8ec7 0x75211fc187047d 0xa4a3c1c09d0476)) (q (w 0x4b40eb4799806a 0x142428280050a52 0x27411d81d88f37 0x1e7e10284848f3b) (w 0xfa43d0c4bf08e9 0x1dc01280668f47 0xbf41d3402580ea 0x1b203ac39500cf))))) (q (q (q (q (w 0x1b606e80db0302 0x9820c0c2cf0716 0xab212fc25f02aa 0x101c21c426185de) (w 0x1e9e20984a48f4b 0x124a3d4c183084d 0x25c2ae47ab880a 0x1ebe18884388f5b)) (q (w 0x161a3d8c311074d 0x13041d147b38d9e 0x1ede19a86628f6b 0x199a3dcc23b04d9) (w 0x1d7425047b78f6e 0x14bc2d3859904ce 0x6bc102844d0b02 0x8f423b828b0512))) (q (q (w 0x117c3db85ca8513 0x1ede1a386628ebb 0x1d762e5875d0ce6 0x7023dbc7b70b95) (w 0x8ac24c47bb8122 0x12cc1bb84968933 0x1efe25985a28f7b 0x11d23e0c305074d)) (q (w 0x18523e1c1e707ca 0xd6419047c5835e 0x1f2639482688f8f 0x1bfa3e5c18f04d9) (w 0x92c3e247cd88ee 0x1f4610286cc8f9f 0xa223e9c4050769 0x3dc1d1428988ae)))) (q (q (q (w 0x1f5e0e383b48fab 0xeba3ecc1e30efd 0x13fc39843af83c6 0x115c0e047db8ae2) (w 0x80c0e047dd835e 0x1b4c21d846c8fbf 0xe4431047e1847a 0x1f960d781c08fc7)) (q (w 0x9a23f3c3070741 0x161c23647e981d2 0x1fb61c383568fd7 0x1d6a3f7c23d04cd) (w 0x3dc1d0475b840e 0x8f40ea47f186ea 0x2843fac1af0fe7 0x1fe60b481308fef))) (q (q (w 0xb0203cc06500f1 0x12dc38647fb8622 0xa2c14380628e1b 0x3400b850680c7) (w 0xab2143c68f0026 0xaec16082f10076 0xb5c1a782c48ffb 0x2006016811e8fff)) (q (w 0x41a401c4b10f55 0xf161e083c502ea 0x752402c1df0ddd 0x24c2694807887e) (w 0x5c2b04087810e 0x24e2ed800d0026 0x4a269c36d0fd9 0x1c823f6c2fd060e)))))) (q (q (q (q (q (w 0x184235cc6b9001a 0x144c1e14611866a 0x1c8620983c28a27 0x202627e858f08d9) (w 0x202e2df83470c19 0x1c92406c0e504d1 0x1b3c3f54725896e 0x183422f86108fd7)) (q (w 0x16fe405861d0b7e 0x1282293c5270785 0xb7414c460d8e7e 0x18761eb846c8c23) (w 0xea2405c4b70f55 0x90c13442ed85da 0x1ebc39783a8901f 0xb601682988e5f))) (q (q (w 0x15226dc4db0a21 0x42202ac0fd0626 0xfc43ff41098516 0x8fe075823e8517) (w 0x1f8238ec23d0e39 0x114c2b247e18796 0x160e22985828acb 0x1ffe31680590b71)) (q (w 0x204631680530ce9 0xecc1da82db0059 0xf0a016c4051006 0x5c40b787438e86) (w 0x45e0ac811682df 0x99a176c2ed0745 0x1ca611e81af0e52 0xde01b803b0659)))) (q (q (q (w 0x762373c6e708d9 0x124a409c24b0146 0x16fc02f440d881a 0x146e2df851a80bf) (w 0x12265c5bf0995 0x16fc28440058b7e 0x142e2df850a8a13 0x103a282c5bf0a09)) (q (w 0x16fc263440f8b7e 0x152e2df854a898f 0x14a20a6c5bf0299 0x16fc3cd45298b7e) (w 0x21e2df80868f37 0x17422dfc2430fd1 0x1fa62ef833f867e 0x18a240ac4610c79))) (q (q (w 0x117c2e9481788be 0x206e23085c69033 0x13ca40ec08f0ea9 0x41a279c115000a) (w 0x10c2083c50509ee 0x89a27bc4090612 0xccc2e84227842e 0x75c22483c2903f)) (q (w 0x208e27f88218e46 0x1d32412c81f0ba5 0x4ac20d82490c1a 0xd2c1a28692904f) (w 0x20ae04485ea9053 0x15641b4482d811e 0x842794369899e 0x1092010c1bf0382))))) (q (q (q (q (w 0x1b6c20a849f05ca 0x133e2c7857b0b0e 0x5560a781550465 0x13ce22c82030f75) (w 0xce433e83430d0d 0x6bc05081d48ab3 0x20c6094874c905f 0x1b4a3b3c1290ecd)) (q (w 0x162c236483388ee 0x202409e458b88ee 0x1af41a385da827b 0xbdc1d346bd8d1e) (w 0x20d6200854a9013 0x20de1da88010765 0x74a2b3c0e90acd 0x161c27f86db0ed2))) (q (q (w 0x4fc1da48398b26 0x1bde37b8266827f 0x4b420c80870515 0x1bfc0e084850ea2) (w 0x1c54368874d0942 0x14b429786cf0db6 0x116411e81af04ce 0x1cc2043c20508ee)) (q (w 0x164c27f81290c9a 0x1d02145c5870e46 0x20e4236843f0876 0x117c34f443f86f6) (w 0x176e2ed868f066a 0x1212326c72b105d 0x1ec010468f88ee 0x6bc41881c103aa)))) (q (q (q (w 0x8143a7875b025a 0x136427f847708ae 0x20cc2d386d10b5e 0x14a42824021847a) (w 0x1a7e11c847e80f7 0x1af237fc3130741 0x49c26545db8bb6 0x64413341278a0a)) (q (w 0x11e41a784828d7b 0x11ec0ff84848e57 0x1d060ad854a88f7 0x1b1a41cc4770f09) (w 0x99a41dc44f0dce 0x20fe103883d831a 0x1092420c2d50859 0x1b441ff848305aa))) (q (q (w 0x210e2c7857b0b12 0x8e612082390a11 0x12623c5c78b0da5 0xf0a24cc4bb06ee) (w 0x104c3c288458882 0xba4172842a908f 0x32e06582669093 0xdaa2d1c4b70b45)) (q (w 0x4ea1b5c4df0ab6 0x45c09d44df8322 0xc4415d41178272 0x1014071455b87b6) (w 0x1986122866081c7 0x4160d781110209 0x6160c581850a09 0xd3c1b582d71081)))))))) (q (q (q (q (q (q (q (w 0x82c0de48419092 0x58c13c420b8222 0x213609483c69097 0x952216c1910859) (w 0x176c0ab42558bb6 0xeae2ed83aa82af 0x1d7a129c5db04a5 0x176c118475f8bb6)) (q (w 0x1d162ed87448463 0x1e2210bc5db042d 0x176c2bc47898bb6 0x14de2ed85368af3) (w 0x1d1a2c6c5db0b19 0x176c00647478bb6 0x4e2ed8012801b 0x69200bc5db002d))) (q (q (w 0x176c14741a58bb6 0x1fb62ed87ec851f 0x9e2113c5db044d 0x5c2a642798306) (w 0x4c2a745db801a 0x109a427c00d002e 0x23c2fa48518af6 0x81424645f58b7a)) (q (w 0x7e4100850890a7 0x1774047863490ab 0x16ec04885c48c6b 0xfb43d748578bd2) (w 0x66c0d1815690b3 0x158242dc3ed028e 0x21762dd8095012e 0x217e18883ed086d)))) (q (q (q (w 0x55a2edc0130bb5 0x684129425184a2 0x94612b825090c3 0xe9212bc4170941) (w 0x24a431c4b70606 0x66410b48658716 0x17c404585de90cf 0x21a61b785768117)) (q (w 0x21ae25b83150751 0x602431c39510c5 0x107421a41818182 0x10141f083b4886b) (w 0x21be14d832a90db 0xccc438c3350bbd 0xfac25e847490e7 0x21de0ed857e90eb))) (q (q (w 0xee41da802b0c21 0x1114250402b839a 0xed414a87f8839b 0x72443cc3b90c23) (w 0x21ee08c83ef07f6 0x1bba41ac3ff1069 0x21ee43d887d8966 0x21fe1b78375002d)) (q (w 0x1f520bac1750941 0xdd443447d586ee 0x101c14a83b690d3 0x220e08c81c89103) (w 0x15da442c0b701ad 0x5ec0864887860e 0xd841ad854a82f7 0x222e1ba80929113))))) (q (q (q (q (w 0x1da446c3650b75 0x80408a406b80d6 0x19b203bc1c10386 0xdcc2bb4187830e) (w 0x90c3d3488f86da 0x165c0a0886c9123 0x21b622e85d68283 0x3d43af886104f9)) (q (w 0x224e06f807490c3 0x1ef2082c1130209 0x8940e548958456 0x20020e5c5c503c6) (w 0x1e4c1d983b50452 0x82c28d4897880a 0xf3c44b85dc8a37 0x11ac0f181e70df2))) (q (q (w 0x200244bc4b50792 0xecc1da8229044a 0x12d42ee84050f26 0xa5c08e83b88453) (w 0x1c8c36d88469003 0x33c030805e9133 0x33e18880e280bf 0x5c00680130545)) (q (w 0x1d2e14a874a81c7 0x1da220ec41d0861 0x58421c489b8e06 0x20dc0b283b482c3) (w 0xf7425884050f26 0x20dc0b083b482cb 0xbf41ca839e82c3 0x21560028854906f)))) (q (q (q (w 0x22763bf846103d1 0x1e9a2cec59d0bed 0x8c424b45f78e7e 0x194170489f86ee) (w 0x102c14a83790616 0x6fe08881be8617 0x7021bcc89b0ea9 0x14bc36d87150ed2)) (q (w 0x4ea3b4c2670a5a 0x1bdc0e04045808a 0x220237bc1af047a 0x12f43d8488187be) (w 0x33e25b80ce9137 0x18723f2c4530fc9 0x115c2cd461d889e 0x1e7e22b879e8b37))) (q (q (w 0x602429c45710a5 0xfc441a4181801e 0xb61ee802c906b 0x20720b7c12b02dd) (w 0x186c420481d88b2 0x21060f2887a8c37 0x1f5e20287d70f25 0xed429983fd10a1)) (q (w 0xe2c1b6839e90a3 0x16bc224857290f7 0x149e20987a70a4e 0x7dc0e3885104cd) (w 0x15ce0ef85c6838f 0xcd4428c45b0bc5 0x228e1c088909143 0xee424b82910f8d)))))) (q (q (q (q (q (w 0xcbc19a85d48f8f 0xbb42538864914b 0x21961bb80f70faa 0x1b6636c873f1145) (w 0x1f1a44ec89d0b9d 0x70c0e0810f03ee 0x22723e3c7150aa6 0xcc413188a50966)) (q (w 0xca442648a3866a 0x4a428f856b03ae 0x225c11484130f8e 0x171c0d786f10efe) (w 0x116422e85d708c2 0x16942e185cf0b92 0x228c32a83190646 0x22841988335065e))) (q (q (w 0x764388884c8453 0x104c2938327064a 0x1dfc3eb85dd079e 0x4a442886f1047a) (w 0x175c25984610b8e 0x175419885cf08ba 0x1722192c335065e 0x175425983250fb2)) (q (w 0xcd419885c30b9e 0x992114c229065e 0x217c44d818301be 0x1c5417882ef0a5e) (w 0xdcc10184f30126 0x1ef424b85bb06da 0x21f42b981af0966 0x24c248883684cb)))) (q (q (q (w 0x5541fc84f70862 0x18142de886510f6 0xc440a0826503ee 0x12cc0f3845d08b2) (w 0xfbc22d85e3047a 0x16f20aac87d0ae6 0x24c30287551126 0x16ec1b683730406)) (q (w 0x6bc25987bd092e 0x1fd419384a484cb 0x70428886cf0db6 0x1774209826503ee) (w 0x6bc2f1823d02aa 0x1be42b9845b0bae 0x175422c887d08ba 0xcc419185a50b9e))) (q (q (w 0x8a4099832f066a 0x99611e86d882ab 0xbc62e7887d0ba9 0xcbc114815503ca) (w 0x19a0aac331066a 0xde413442298726 0x5560aa8870864b 0xe92065c0cb04d9)) (q (w 0x13ec0e7432781ee 0x104c06581c70a62 0x1f5c2ee8191079e 0x11743bf85d70252) (w 0x12cc04185cf0de2 0x225444e40cb847a 0xcc419a88570966 0x17220e3c8a502aa))))) (q (q (q (q (w 0x72c2e385bb0196 0x11840dc85c310a2 0xcc40e380830f7e 0x21c44528155066a) (w 0x135443781408107 0x15f413285250c6a 0x17d42f183810146 0x219443681af08b6)) (q (w 0x173c25985730df2 0xcc445285a505e2 0xc8c42b8335065e 0x20c09981550632) (w 0xcbc19882f08197 0x20c06581e5066a 0x6340c4850a8107 0x20e04188708197))) (q (q (w 0x5561b6838b0745 0x1fd20e3c3330105 0x117434941cb8132 0xc141d042f1838e) (w 0x174419e82f08653 0xddc2f542f1838e 0xc96121832486f3 0xb021c9c1b10381)) (q (w 0x56413743a58626 0x14d21fcc201037a 0x5c1464491867a 0x1e0a26ac2d30026) (w 0x48c3a644f3835e 0x78444144f78492 0x16340d2843489f7 0x2243f242198432)))) (q (q (q (w 0x13ee11284fa886b 0x20ba293c2fd073d 0x67c01245318c62 0x4a444c4025829e) (w 0x960348024829f 0x1772034c30100d5 0x2032035c5d70796 0xc24006419f8406)) (q (w 0x3f437f42ff85fe 0x14d6031866e8603 0x65e0cb840f0a1d 0x1a32287c2050e25) (w 0x15a4236456b868e 0x1914234869c8ad3 0x17d636e879e8afb 0x143e07482430a1d))) (q (q (w 0x49a302c1dd0f41 0x108c3cf41278246 0x136436d85a10942 0x6bc0e086f70a22) (w 0xca2318c47708ae 0x14a40eb4329872a 0x6bc042808d024e 0x70428a848a8c6b)) (q (w 0x83c22b809106ca 0x14dc10a81a48c8b 0x31210ac2210af2 0x36403f81f301a2) (w 0x19d2110c49700ff 0x8cc3f182b91002 0x30c1968497081a 0x3dc26982210182))))))) (q (q (q (q (q (q (w 0xdb41cf83a301f6 0x14de4058316881b 0x1a4c0e386a3081a 0x3e41cf82cb059e) (w 0x14da206c36d0746 0xdb42bcc2cb059e 0x19be43b84288cab 0x104c0ca823d04da)) (q (w 0x1a842db869b0c7e 0x117c230870b0ca6 0xff417b845d0622 0xdb432a86d98926) (w 0xb3c37183168cab 0x9aa36ec4810596 0x8f40ca84130cde 0x16d434586910d2e))) (q (q (w 0x116c230863d0ca2 0x20c36e845d0622 0x124c0fb83fd0caa 0xbdc06f840d092e) (w 0xe8c07c80fb073e 0xcf42e8408386da 0x15e2206c1c704d7 0xdb41cf83a301f2)) (q (w 0x1594400862e8af3 0x1a2c19683cb0572 0x65406080d905a2 0x1a4426987e308ca) (w 0x17ac32885b50d0e 0x3e4041840d0c1e 0xe8c06f80f701f6 0xdb41cf85790622)))) (q (q (q (w 0x19be1a385d28af3 0xee4085811d05a1 0x1f8c19682b30572 0x15e4041840d0cde) (w 0x8cc06c80c1073e 0xe8c07d80f70186 0xdb424b849302d2 0x3e416582cf0a6e)) (q (w 0x30e1b6839f0746 0x103406184d30cdd 0x19ba041c5790106 0x1ac23640c3838e) (w 0x6f438a8589068e 0xd1c2e240d988a2 0xee40fb810f01b2 0x215c15982b9092e))) (q (q (w 0x40c110870f065a 0xe7c18983110746 0x5a6068849681b3 0x30c269846501b2) (w 0x3661b680830746 0x314196800f0555 0x1fe24b81f300fe 0xdb41d1816909a5)) (q (w 0xd1c1a185ce818b 0x1fe232807e82d3 0x1fa06cc0d902d1 0x20c1b683a3059e) (w 0x11d203fc0c509a6 0xc54217865504ea 0xdb4249849701be 0x15fc0ed85be818b))))) (q (q (q (q (w 0x1a9c1e68413084a 0x1174329845b0d36 0x31418b86a10202 0x125c24981f707fa) (w 0x1a8c2fe85d30cfa 0xe8c16582cf00fe 0x20c1b6839f05ee 0x1dfa062c0d9038e)) (q (w 0x37c36c849704ea 0x1bb436641f38626 0x40c38786370f9e 0x125c32481f701a2) (w 0x134c23186c308d2 0x7cc2ef86010d46 0xe7c1d180c50626 0x3640e3808306da))) (q (q (w 0x3661018594818b 0xcaa0f9c07f0ab1 0x13b42aa85ad0d96 0x28c14e80d709d6) (w 0x1a2c05b824b0702 0x11741ab86970c7a 0x19ec349845b08c2 0x1fc0f985fb0d0e)) (q (w 0x20c1b683a301be 0x9d4081407f818a 0x125c18986930efe 0x11a431e40a386da) (w 0x160c06bc687016f 0x1a1a0f9c089067a 0xf2c345846505e2 0x1c3c2e8862f03e6)))) (q (q (q (w 0x3442f580a30206 0x1a4404183a306ae 0x1fc18880c50626 0xdb424b81f7073e) (w 0x1a1a041c38700ff 0x174c35180a3868e 0x34605185d2818b 0xcf40f9c4610d25)) (q (w 0xe3429342218ba2 0xa7622f86928467 0x88611084690d0d 0x1a0a155c34b0cf9) (w 0xae61a382b39052 0x1a8a165c8450941 0x71c1a382cf88c2 0x8840e384690ba6))) (q (q (w 0x16340b5805e8443 0x93412b405f83ee 0x19e1c6806682d7 0x213c146828f0ab5) (w 0x4c00b800d0d72 0x19ac0e3828685e3 0xcae2ac8692862f 0x1f02187c30f050d)) (q (w 0xd1c2b04381871a 0x12ec04183cd850e 0x103422f8576881b 0x103625d8083059a) (w 0x17c3e7852109d1 0x22c2f885b90c6e 0x177c32486bb0c02 0x17e112875d0d26)))))) (q (q (q (q (q (w 0x18bc1bc80890b05 0x215c2c14425868e 0xddc21285d10b8a 0x10be1a385c6884b) (w 0x88402f84250c7a 0x8940fb837706b2 0x10961a3869680bf 0x17c36184d38bc6)) (q (w 0xafc1d683c9092a 0x40401b845f057a 0x8cc033838d01be 0x1f8c3f6801305c6) (w 0x12ec041828f081a 0x1b7c07d80ac806f 0xdc00882d300ce 0xde25d80830442))) (q (q (w 0x12ec1b9840b0925 0x5c0068037806e 0x1e00380ac80bf 0x2b6244843b0919) (w 0x1822171c20f0869 0x8340df440d8692 0x18fc0e3863c837f 0x12261998652886b)) (q (w 0x9f2246c4a30a59 0x14c2251c0ff042e 0x1b9c25044e9835e 0xda2275c44f08ee) (w 0x151c1c2436985ae 0x1f9a293c4190a43 0xa7c1e3453186ea 0xbcc06d412d825a)))) (q (q (q (w 0x141a036c32d00da 0xcc428340db865e 0x183c1998612853f 0x14de085877885e7) (w 0x42c0a883b50262 0x151e122847e82a3 0x15562e083410a0d 0x156e1e187990781)) (q (w 0x15220a8c3e302a1 0x5430781c708be 0x1bba2bcc0110016 0x1656260857f83ce) (w 0x179a2d6c0fb0f0d 0x8ec10485f301ee 0x179e06f826d04de 0x170415183450c1d))) (q (q (w 0x2c00a842102a2 0x19d20a8c5790022 0xd1c2834579868e 0x654079826e8be7) (w 0x19d41a385c084df 0x54005801102a2 0xc4c3bb41518c1e 0xf2c20984ea8c13)) (q (w 0x6bc10287c88cab 0x1b2e1ff84828cdf 0x1b6622f85f30ce9 0xb2416682d10126) (w 0x1582371c1510dbb 0x1bbe33a85f38be6 0x211a0a7c3cf029d 0x148c27f856f0b5e))))) (q (q (q (q (w 0x1bbe22f86ee8de3 0xb4416482cd0799 0xf8c3a243cd82a2 0xb4421083cd0aee) (w 0x54416482cd051a 0xc5c29e43cd8902 0xb2416686ef079a 0xb44071815105a2)) (q (w 0x38e0a882c9059a 0xb34377829f0cd5 0x38c0a882d10592 0x54624886a281c7) (w 0x1fa14fc3350d25 0x10543ab42c98952 0x3407142cd9092 0x1fb400b82d18d72))) (q (q (w 0xea41c483cd860e 0xbb625583a305da 0x218229ec1290ee1 0x19da35cc75f10ce) (w 0x10040564677809e 0x12f406640ad8422 0x56c0ac81bc8423 0x3bc044875482b7)) (q (w 0x3ac3e54401835e 0xa3c152800c8ddf 0x1bfe39f8812851f 0x1d0a387c2430df9) (w 0xea2388c4ff0ada 0x3a439e474581fa 0x169622f85a48e7b 0x10c6218819d083d)))) (q (q (q (w 0x166228ec51d0ed9 0x10e23b8c5a11046 0x1c442d444318862 0x332388c4a10b5e) (w 0x16343c940cd897e 0x3d406e419d833a 0x8f425040dd8156 0x1c8c36d878a8b1b)) (q (w 0x113c2c547798826 0x67625c819c8b17 0xf02317c3470c5d 0x1b542c6478b8536) (w 0x1a3e227868e8dab 0x17423ccc23d04d9 0x2242f647bf9052 0x8242f547c18ba6))) (q (q (w 0xd0434c47c78ca2 0x38c2a247cb8d0e 0xae615c85de8a8b 0x21c435147d782d2) (w 0x1a8c19c82aa8fb3 0x137c35042ab8922 0x3a42f243398c52 0x25404b854489bf)) (q (w 0xae615c86928fcf 0x1fb62e881c70ba5 0x202e34981c70d45 0xe02184c3090581) (w 0x1fac39843818202 0x762398c4450876 0x113c125846d0f66 0x2be05782688f67))))))))) (q (q (q (q (q (q (q (q (w 0x81c133815d0909 0x99c375875082bb 0xb22375c23d0412 0x115c23d42c98712) (w 0x11ee07c86088713 0x1e4a010c2890041 0xc1418742898972 0x6fe22b81be860b)) (q (w 0x86206ec25901b9 0x130c10a42198972 0x96616982f0842b 0x177a169c3d50ced) (w 0x115c28742f190a2 0xdbc1c58326861f 0x2fc05e82d0864f 0x1a3c0af874887ab))) (q (q (w 0x164c26c844f041a 0x189a25cc5890da2 0x121a287c68b07a6 0x16fa23cc479069e) (w 0x1942304c77d0e06 0x1b82244c65d0912 0x10ca33bc457041e 0xf241fe86db0c16)) (q (w 0x9a42c287130a5a 0x1a2a2c2c44f08ee 0x124a305c69b038e 0xb66259837705b2) (w 0x23c2ff83250d69 0x37c07b837b071e 0xddc1d4839f0bae 0x195c0fb860b0966)))) (q (q (q (w 0x8bc31984590456 0xd1433f422f8d16 0xb6442782330bae 0x12cc0418377045e) (w 0x8be3de868b0c16 0x175c119c3470d15 0x8be11786b105b3 0x178228cc71f0a31)) (q (w 0x16ac36a460b866a 0x8f42b8856f09fe 0x1a9430586948c67 0x1e62370c45f0d6b) (w 0x1fea381c0f3032a 0x14c4147471f8756 0x2fc1b783568efb 0x1fae1a38694817f))) (q (q (w 0x1f22406c18f0ea5 0x21620dac1fb036a 0xb6c16f87fb0286 0x11541b286ea9047) (w 0x20be44484828dd7 0xb0241bc3650e11 0x18da423c29700ae 0x16962e285a50c5e)) (q (w 0x7e00f80230279 0xf4c145867903b1 0x164c27f823d0252 0x4f601c810c8047) (w 0xa2e25381550cd5 0x33a10cc2190929 0x83c3f2419d833a 0xb9c1e040918122))))) (q (q (q (q (w 0xdb41b9866a8b8b 0x89611285a48c5f 0x8f409487310e21 0xba421184c88c6f) (w 0x1b1c25082670f3e 0x136436d852f0b42 0x85a133c5110e2a 0x1304355425b84b6)) (q (w 0x78c06646ab8efe 0x213e19a86a08e63 0x1aac22f83370d41 0x78c39886810bba) (w 0xcd434846ab8b4a 0x7743bf48598bba 0x117c35048618982 0x19ea433c85910cb))) (q (q (w 0x117c343486f866a 0x21ee1a0833710ef 0x117c2e988a50ba1 0x4d243dc87b0732) (w 0x13f4190848b0376 0x147c29185530da2 0x204c0c1803f0522 0x16f42cf82bf0576)) (q (w 0x24c03a82f505de 0x4a40b083fd080e 0x1b8423b845d0bae 0x17443f684590632) (w 0xd642e183e90372 0x226c18883a906a6 0xb7c21841358ba6 0x19c22e809302c3)))) (q (q (q (w 0x18142e3849b026a 0xc441d4835307d2 0x21442ca889b097e 0x1fea09ac5d50b9e) (w 0xc441d582610076 0x116c3ba870a8077 0xc6622d86848377 0x219c43d81bb0269)) (q (w 0x5842ed43ab8d56 0xfa425f806708ba 0x58644d83530622 0x1dbc245c3350c79) (w 0xc441fd83a902c2 0x126c25f82630c82 0x21ec09a84610756 0x7d20b0c6ab10ce))) (q (q (w 0x16d427680e7110a 0x6b413981a50a4a 0x10dc12587cf04e2 0xa1c03a82f50bf6) (w 0xfec1f483350c1e 0xc441d4835306f6 0x696050889b097e 0x22407685190ced)) (q (w 0x6b419a85b50bd6 0x1b843fd8439007e 0x129c1ba82db05be 0x6bc1f480a1034a) (w 0x3b625f83110752 0xb1c16f845d0861 0x12fc18883a907d2 0x39e07380b4834b)))))) (q (q (q (q (q (w 0xfc29285b709ca 0x23c04e87cf035a 0x1a1c2fe8437057e 0x19ac03a82f505de) (w 0xfa424d80ed034a 0x12fc18883a906a6 0x1dca076c45f1136 0x4d40b080ed08be)) (q (w 0xeac355886710f6 0x21ec09a886f01db 0x19f209ac6ab10ce 0x3b409a816188be) (w 0x4d6437816081db 0x19120b2c1b902c9 0x1ebc2f681a587fa 0x11dc1a0869901fe))) (q (q (w 0x18fc343870b035e 0x6b622f83e9097e 0x224107824b09d1 0x3fc07d85eb0bf6) (w 0xcd4344863d0d2e 0x116c0d6833708ae 0x118413b845f0d6a 0x3b409a81650f46)) (q (w 0x59625f81350afe 0x16ea0d6c7a30b9d 0x229407f87af034a 0x11dc0d783e9097e) (w 0x9dc0ee85c710a2 0x3b40b285cf035a 0x17820d2c1650ba2 0x6b413a81a50512)))) (q (q (q (w 0x59440c816501da 0x3b439885a481db 0x3b4432885901db 0x5963f1854481db) (w 0x2fa0d2c3470d21 0x5bc0bc40bf8716 0x9240b9841b0256 0x3b40d286be82df)) (q (w 0x1f3c39f86c882e7 0x83c1b2872c82f3 0x1772048c4530122 0x15a4347417382e6) (w 0xf6c1538028835b 0x114c10781ac83bb 0x9ce3f585e084e3 0x9d62d285e91055))) (q (q (w 0x28a13bc3330ba5 0xa9e41280a3867a 0xd4c1d442c788d2 0x5a433d42db874e) (w 0xd4e0af81bc82d3 0x152a1d5c20d0d1e 0xcfa123c247049a 0x23c345424d8692)) (q (w 0x10c612685d487b7 0x12fe1a483470d11 0x93a017c02f0525 0x18ea127c4c70a56) (w 0xd0434344ed8676 0x1e7a295c7ed0a33 0xd143434569888a 0x17ea2edc67d0aff))))) (q (q (q (q (w 0x11dc18745e98c12 0x1a1c2f48696861f 0x81c28545e98ba2 0x15a62b481c0840f) (w 0x17b2302c3910fa9 0x1c7a304c5eb038e 0xff439746418622 0x16843a8879f06b2)) (q (w 0xc4438a84d90a5e 0xc92335c20508ee 0x222c1d4432581d2 0x25c30b468f85b6) (w 0xddc3a246178bd6 0x6d611b81b48d57 0x1f2211bc0df0f91 0x8f431846c98476))) (q (q (w 0xa8615082b08e3f 0x4c00b86e3062d 0x1432158c373001a 0x1daa183c30705fa) (w 0xcec32743178142 0x194c10485ec8a1b 0xb4600982d08c9f 0x1b8e1ba887f06de)) (q (w 0x1a1a168c01705a1 0x1cfc2c6472f8676 0x112c22181d50e63 0x105441a4443847a) (w 0x100610184008897 0x1f3a39fc1f90ea9 0x1fd23a2c5af09fe 0x194a398c4770e62)))) (q (q (q (w 0x1dce328876b866a 0x1c7a3cfc84f0d21 0x16840ae47a3840a 0x1c5426c82670a5e) (w 0x1d74366836106b6 0x8f423b820508ae 0x8ee11d866e84cf 0x1fdc39884230e71)) (q (w 0x115c05082050e52 0x3d413f442388ee 0x1f7431a850484ff 0x6fe0d7875d037e) (w 0x1b8a340c33b0d01 0x8a625582ed0452 0x16920f2c1e50b49 0x117c31f42ed9082))) (q (q (w 0x2052394c4610957 0x1ca640d8729066a 0xab2398c5950b91 0xa5415d82c100a6) (w 0xe541c5830705a2 0x1cc43e785f90722 0x16bc27f83ef0e52 0x195c22d865f1072)) (q (w 0xdec370859508ba 0x178a156c2ed10ce 0xe4435343078d9a 0x6bc3c183350c06) (w 0xc1e22d83070dda 0x81423582f10d2e 0x1b8439482ad05da 0xf6c2eb45f988b6))))))) (q (q (q (q (q (q (w 0x17e4010823d0c62 0x117415682ed040a 0xab639488670dc2 0x4d20b0c33502c1) (w 0x4d615685cf055a 0x117c33d81c70cf9 0xe5414542ad826a 0x1f3c2db85fd01f2)) (q (w 0x16bc0ed84ff0e06 0x18fc11e8413094a 0x1a8435385d30d36 0x1fda145c37b0ca6) (w 0x1a5c1edc23d0bee 0x194431e868b0ba2 0x117c14581c70d22 0x165423087010b4a))) (q (q (w 0x117409a84b3055a 0x1eaa09ac37b08b6 0x117c0a0803b0736 0x12f41fd83eb08ba) (w 0xa2e2f486508283 0x1722156c4770eb1 0xc1c2f1439b8ed6 0xe6c15683078c96)) (q (w 0x7d40c181f70516 0xff41d8885b028e 0x1c042d281410dc2 0xfac3fd801108be) (w 0x97c0298597007a 0x3b422d84bd100a 0x10e201ec1350842 0xe2c1aa803d027e)))) (q (q (q (w 0x12f418883fb0026 0x1fec14a813507d6 0xf609a83eb00a6 0x16941028805060d) (w 0x50437084bd0e02 0x127a09fc45b026a 0x17a409f84770bea 0x1c042d2837b040a)) (q (w 0x117c22d81410dc2 0x172209fc135097a 0xe2c09f81418ee6 0xb740a9828d002e) (w 0x1ebc208841f07fa 0xaec014814310be 0x117401e82610b2e 0xc4421080ed08b6))) (q (q (w 0xfac25e845f07f6 0x50c2cf403d826a 0x4fe17782f50b2e 0xaec014882309a9) (w 0x37c01d83a905b6 0xc4422e845f007a 0xfac25e83fb027e 0x8f42ce403b826a)) (q (w 0x173a01ec4770e26 0xec09ac67b02c2 0x4fe19a867c8077 0xbb20a1c45f0fd9) (w 0x206c22e85d70042 0x172409a81430dc2 0x1bf20a9c1350b2a 0x17443708455040a))))) (q (q (q (q (w 0x169411e83590286 0x1c0406f8573073e 0x12f444d88750622 0xec0a985c90bba) (w 0x116c2f181350b2a 0x1a5c0e283350287 0xcd4255415388b6 0x1c7c32141618042)) (q (w 0x814047845d02c2 0x1f74133872c82c3 0x23c0b086b70c8e 0x50c102847708b2) (w 0xcd431f416182a6 0x12f422f866b0d9a 0x1b84102846102c2 0x50c0a9813507de))) (q (q (w 0x7dc11b416188b2 0x1f543de83a3062e 0x6bc200860906ee 0x118422f8435047a) (w 0x54c01d81610966 0x19da0b0c4590286 0x11641b2820f0e5a 0x13fc2d78832838b)) (q (w 0x1daa0fac7cf0496 0x4d40b0859508be 0x58609a82ed0286 0x17ac21d820309d1) (w 0x16bc3ea84a104ea 0x1b8427f85fb0966 0x8f421187f704ca 0x1e5434884610c7a)))) (q (q (q (w 0x117434585950ca2 0x19ba11bc8410b4a 0x80c326425f847a 0x28412f86e106f2) (w 0x37c1cf863d047a 0x12f444d8311100a 0x194442085a5046e 0xec0b088770b2a)) (q (w 0xee0a98143026a 0x4d60d7823d0ea9 0x16920a1c2230b49 0xcc4313415383c6) (w 0x1be43bf4161902e 0x98c22f8629066a 0x13040b0862508d6 0xcbc31341618c4e))) (q (q (w 0x584315845f0c52 0x78e3a2837c82c3 0xb8a111c6fb0b49 0x1b5211bc7c50dda) (w 0x164c2c384ff0db6 0xcd440b4267847a 0x170c31383470c5a 0xa2e22b84d684eb)) (q (w 0xab6077808907f1 0x1c6403287630461 0x12dc4318327050e 0xde407c860f062a) (w 0xc2c1684065818e 0x3e406383790652 0x1a4c2ac838b00ca 0xe4418286ab0966)))))) (q (q (q (q (q (w 0xdc419540658716 0xe8c18983050966 0x3e41bc80650742 0x7242d24065818e) (w 0x73e0e785a48393 0x169204bc0970b49 0x7842d24095812a 0x86e10d85a483c3)) (q (w 0x169210ec21d0b49 0x4742d241198232 0x7b60dc81ec823b 0x7aa0f4c1b903d1) (w 0x6e408f41eb8372 0x8b611685a4823f 0x1692176c7470b49 0x2042d242ef8aba))) (q (q (w 0xbd63d685a48103 0x215a182c5a30b49 0x21742d241b98372 0xc2e2ab85a4860f) (w 0x1692015c02b0b49 0x13ec2d243279002 0xcae1d785a48653 0x169210ac2150b49)) (q (w 0x185c2d2432f8fce 0x1a4c22e868a86ab 0xe2e0d787ba86fb 0x91e1c1837f048d) (w 0x128436382e90a41 0x1b6c16642e988ee 0xb362c7857b0b0e 0x98c0a986cd0edd)))) (q (q (q (w 0x7dc3668686875f 0xec60a982630ede 0x6bc0eb84f700f5 0xc8422383c280f7) (w 0x147c29185530ade 0x44c385841300f6 0xebc22c831d03fa 0x15fc07683cf0d0e)) (q (w 0x4a4333869d0522 0x82c1ac845d0d36 0x98c3b787c10bda 0xebe0f3862902a6) (w 0x132c05a80c900f9 0xf6409681850a52 0xee41f1867d009e 0xf3c20983c3088e))) (q (q (w 0x43c08982890d42 0x4a40d786670d3a 0x79c31482630ede 0x54c0fe845d0d36) (w 0x148c2b784fd0a3e 0x1c82027c52509ca 0x70c076843d079e 0x1a6c094804f05a6)) (q (w 0x98c3b781af08ba 0x13f40f3862902a6 0x4e2027c5230ade 0x1f61e784130a26) (w 0x10f403e82890d41 0x4a408980490386 0x6bc385845d0d36 0x18a40a982630ede))))) (q (q (q (q (w 0x13c03d407d83ce 0x4a4333869d03fa 0x1c2c105845d0d36 0x18a40a982630ede) (w 0x1ea027c07d03ce 0x15bc27f85ab0a8e 0x70421e83c30ae2 0x1a841e78413009e)) (q (w 0xebc385807d0f26 0x17b43e0820b0762 0x54c0d786670d3a 0x18a4131876f0252) (w 0x12d422e869b03ce 0x1f61bb87ca809f 0x125a064c08f0d0d 0x1f611584b500fa))) (q (q (w 0x125a064c0c902a5 0x1c5403e804f096a 0x104c385412d8a3e 0x7dc0e0843d0786) (w 0x200c35083cf025a 0x1f438a856f009e 0x324094851f0a46 0x98c3b78153035e)) (q (w 0x117434d81e70c52 0x1f618e8686809f 0x326131876f02a6 0x3b41e780b30271) (w 0x4b628b84fd05a6 0x6bc02781d70192 0x98c3b7812902a6 0x117434d81e70c52)))) (q (q (q (w 0x1c2c1228104830b 0x26c04f8185020b 0x1a74027874d03ae 0x4a40a981af0cce) (w 0x79c31482630ede 0x75a027c45d0d36 0x6bc28886cf025a 0x79c314812902a6)) (q (w 0x98c3b7845d0d36 0x199c082874c825b 0x26c04f812d0d3a 0x6bc28886cf03ae) (w 0x1a6c0f386290252 0x54c131876f08ba 0x4b62bf80ec820b 0x9fa064c1050191))) (q (q (w 0x1c442fe8163046a 0x104c16e87f90262 0xee41da847703ea 0x43c23884730e16) (w 0x4b421083cf0192 0x1a9408286770bda 0x6bc3148129009e 0x98c0a981e70ede)) (q (w 0x4c2027c45d0d36 0xed416e87f91096 0x60c1ec40c98772 0x11bc1f1875f0cfa) (w 0x1ec29184fd0192 0x17f411a824501ea 0x11dc0fa85ed0e22 0x184c34e84810cee)))))))) (q (q (q (q (q (q (q (w 0x4a40d7804f0cce 0x10840898111021e 0x1a6c3858413079e 0x91403d40c988ba) (w 0x1ee08981110e9a 0x7dc11587c10381 0x4a411a8710820b 0x117434d8413079e)) (q (w 0x4443d4827a8223 0x1104082849507fa 0x15bc2bd83c3087a 0x1a9425a807b0a46) (w 0x1a7438584130192 0x4a40d7804f0cce 0x32622e869b079e 0x13c06480cd0d41))) (q (q (w 0x1ec169407d80fa 0x144428b86cf09fa 0x199c34e812900fa 0x1e82064c45d0d36) (w 0x32431483eb009e 0x33635080ed0e16 0x184c35c84c10f95 0x11dc1af4105809e)) (q (w 0x12d426086a50d32 0x3243e186288223 0x1c2c027877f0cfa 0x62c024879a8193) (w 0x151c09b81390136 0x13f40b7807b03ae 0x145c36787230db6 0x4a403e83cf0a22)))) (q (q (q (w 0x104c0d786670d3a 0x1c2c22e869b019a 0x17b408887c280fb 0x17f403e8629020a) (w 0x33420981af03c6 0x1f6385845d0d36 0x1f434c84c10191 0x4ac0c4870680fb)) (q (w 0x32601d87ca8137 0x1d02066c5470f35 0x109c39581f10c72 0x162436881ad099e) (w 0x1d5c275858f0af6 0x11b442185870db6 0x362082c477089e 0x116c2ef40d988a6))) (q (q (w 0x1864145852e8223 0x4ae17e83cc8227 0x592096c21b039d 0x3fc2f841318102) (w 0x1e4444383a8826f 0x1a4a0b1c06710d2 0x7ec103416586ca 0x49c0228004830b)) (q (w 0x49e0948732808b 0x115c38a86d10ad1 0x180419285de8313 0x1084168418b8d86) (w 0xa2c2c441d784b2 0x78e044820f08da 0x6bc3e786ed0ced 0x5ce0b9865a83e3))))) (q (q (q (q (w 0x17ea103c6e70f4d 0xdcc147420b868e 0x100c395421b86da 0x189a115c3850586) (w 0xf241f6846d0046 0x18f40ee80290d16 0xcb405380ab0a0e 0x1a5434b877d089e)) (q (w 0x12dc256836f0ca2 0x1e1c1d086930986 0xe4430780f71136 0x16b20eec7e30622) (w 0x149a12cc3110986 0x162c275883b06ba 0xa5420386f284f7 0x9fe196860f051e))) (q (q (w 0xd6438480ef0ba1 0x29c13f80c106ae 0x211c2f587c70a0e 0x19ec18887e303ba) (w 0xf2c28783d10d22 0xef413183910792 0xd9c2c540c1889e 0xda20eec20904f6)) (q (w 0x1b442c581ad08f2 0x9ee227846d0b12 0x6142b185750455 0x1b440ae81dd04f6) (w 0x104c20c841b03b6 0x13ac41d85930b12 0x113c23b80c108da 0x3541cc86630d1a)))) (q (q (q (w 0x84a060c23d0646 0x13fc39181d30892 0xdf206ac5930b0e 0x74e343815d84d6) (w 0x74c0eec4650d15 0xfb408c83b483a7 0x14c2cb421387fa 0x4640e783550552)) (q (w 0x3a401e81f70412 0x1a2433d80c10bf6 0x744235840d0696 0x84c051844f0936) (w 0x1eca01ec0a303ba 0x1194345850f0252 0x17ec04e803d0c4e 0x934344403d8146))) (q (q (w 0x28a060c0a30182 0x306060821383ba 0x1a443ca83cb09d5 0xf433d422b877a) (w 0x3a404e823b0696 0x8f4109822b0bf6 0x88431e403d8182 0x182a109c6950183)) (q (w 0x884217422b838e 0x129c03f82d08477 0x8ec139407f80ce 0x1942109c2490426) (w 0x117432e823b868e 0xa6c1df873a849b 0x1154107878c84d7 0x35609480d484f7)))))) (q (q (q (q (q (w 0x9fe3c7888f0751 0xa5420383df0765 0x6bc10187c88513 0x13e02785d28537) (w 0xb02154c5190ba5 0x2112161c3df05fe 0x8f438884450fb6 0x1c442b7884485a3)) (q (w 0x8f438842dd8a46 0xb7441842ff8252 0x116c351431d8252 0x3ec10a40d181a2) (w 0xc962228484842b 0x1ce1d38073086d 0xbb21aac44f0905 0x1f7a176c48f083a))) (q (q (w 0x4ac1cf435788a6 0xd601a810686bf 0x1d220fcc1f90725 0x14ec2ad415982b2) (w 0x11fc25084c70882 0x18e40b6884486cf 0x1d3401886d682db 0x12a4164835e8063)) (q (w 0xdb415842c9871e 0xd7e1b987168563 0x1a5c1a3845f0d85 0x71c34b43a788c6) (w 0xec61d383af8d4e 0xec4051845b1015 0x30c2e843a7874e 0x30e2f184630222)))) (q (q (q (w 0x86c3324111874e 0xdec222839f03aa 0x13fc36d87a70942 0x104c23685930b0e) (w 0x117c2ef845100d6 0x4ac2d685bd0496 0x444157826302e6 0x1fb404185d10b82)) (q (w 0x17040ce83bd0976 0x67423285d6833b 0x20c02f419d8fda 0x24003405f8976) (w 0x1f3c1058600800f 0xfc05a84e30d9e 0xca41f3882d057e 0xaf41d682be8013))) (q (q (w 0x3c22f800900b6 0x37c07f8007006e 0x19c1c085ad0132 0x17c15282fd0dbe) (w 0x126c25d81d10816 0x1852004c19d0222 0x1ba4366824b0dda 0x74a007c1af0d26)) (q (w 0x3c1a385830796 0x20b410c845f02e6 0xdc0fb8225002a 0x19c2d68007092a) (w 0xe640e882fd0dbe 0x126c15784bb04c6 0x2424c819d0222 0x17c1b98492800f))))) (q (q (q (q (w 0x126c25d8009000e 0x28c0ce40078222 0x1d41434009800e 0x17ec3a580fb02aa) (w 0xf3c18e83e30496 0x12ec0e3815d0f2a 0xec0b0845d0222 0x2440580ed0842)) (q (w 0x67403e82af000e 0xcac00380091016 0x1c25d80091016 0x173c1a185d0800f) (w 0x19e41e34009800e 0xde22f85de801f 0x19ea004c0090fda 0xacc004405f8676))) (q (q (w 0x19ea004c45f000e 0xe1c2bb4111868e 0x11ac1a187be82ab 0x17420b0c16902bb) (w 0x220b4c82d0372 0x1a1a004c00702c2 0x1cbc2e8419d80be 0x20a20dcc0070cf6)) (q (w 0x174433d81b908be 0x11428441b9800e 0xd1433e40458eba 0x71c3f6800703a7) (w 0x174a003c0090372 0x1d32004c1c7068a 0x92436786db02ea 0x1b6c42286d282eb)))) (q (q (q (w 0x1bd20dcc4130e46 0x2241ab41d58666 0x6e427c420b835e 0x7a43bf802c8433) (w 0x12cc099826303a2 0x2c60588632805b 0x13e442287990672 0x104c0dc82ff0a5a)) (q (w 0x1a6c35083cf0322 0x4cc11e85d308ba 0xc0c176879283a3 0x1014401862f005a) (w 0x194c1ee84b10c26 0x24343402d800e 0x2601682750076 0x24016c4610c7d))) (q (q (w 0x2429586988013 0x46608c82748013 0x12d4195807d0ba5 0x116c353407d805a) (w 0x4a40e8870a8437 0x9d4004845d0d36 0x118431f807d0ca6 0x1f62bf85d28013)) (q (w 0x15fc2e980c90011 0x31606280098ba6 0x9d2064c24b1075 0x11dc13d414b8296) (w 0x8961f2827483a3 0x95a0a4c14904e9 0x117434d427b8426 0x3bc07285bc850f))))))) (q (q (q (q (q (q (w 0xa9426f85ba854b 0xaf623085de854b 0xbb630080e90bbd 0xbf62f880ef0bbd) (w 0x2022181c3310ba1 0xf7c392432981be 0x12dc1af432b8622 0xa8e19d82a28673)) (q (w 0x179a179c2f30519 0x104444d84370306 0x16bc3e684a106f6 0x76436784ff0a5a) (w 0x116c29f8477047a 0xfa42a786070252 0x187c22e84bd01da 0xa8c157831105e6))) (q (q (w 0x38c2a285490142 0x1702071c28d04ea 0x1532179c28d0db2 0xabc01d846101c6) (w 0x8ac1ee85370532 0xccc30f85c10a8a 0xa3417985490a0e 0x642aa828c8077)) (q (w 0xfb413a403b8076 0xa36115868c81c7 0xe2a095c3110255 0xa5c161429988b2) (w 0x1fe3d8807e8587 0x1322179c0e90f71 0x39406c434387e2 0x3960b8816c81b3)))) (q (q (q (w 0x6220b6c4170895 0xf4c31b4171840a 0x1ce18a80728313 0x9d21afc3eb04e9) (w 0x68c13a41a18342 0x6660cc82748347 0x9d20d3c1a704e9 0xfbc13a41a98352)) (q (w 0xe2e1f082748703 0x9d21cfc3e704e9 0x79c13a41df83be 0x7860f0827483cf) (w 0x9d20d5c1ab04e9 0x16413a419b8336 0x14e029827480b3 0x9d208dc11b04e9))) (q (q (w 0x79413a405780ae 0x5160a2827483cb 0x47a0a3c14704e9 0x4cc0f7411f8266) (w 0x16e099805a83df 0x7a20f6c13303d9 0x115c33541338266 0xee40b3811e83d3)) (q (w 0x117c33a411f8766 0x15e41ee811e82cf 0x47e2b0803b0a8a 0xe2c36e810b0771) (w 0x141c08f803b0a8a 0x42c19a85488217 0x1ca085c5610a0e 0x1ff415d805b04c2))))) (q (q (q (q (w 0xfec18881e50582 0x1174085803b07d2 0x641518545097a 0x19d4191856101b6) (w 0x640b385488033 0xee31c81968033 0x10ca00cc5f30031 0x1174357405b8716)) (q (w 0x66c0ab40738d76 0xcc05a40db8346 0x47e1c681548217 0x55634383910bf5) (w 0xdec220878b0659 0x1b5c10384a10132 0x1c8c2c984ff0496 0x114c23685870db6))) (q (q (w 0x80441e41678826 0x68e11085c6832f 0x81e04281b30385 0xa4a130c183028d) (w 0x1a6204fc09f05ce 0xd1c35688a508be 0x1b6c0e6861484eb 0x92c2c9858709fe)) (q (w 0x10ec3068806839b 0x92c04e81cd08da 0x175413a8688839b 0xa541ef830884eb) (w 0x1e9c32c87788547 0x82441b42bb8db6 0xe9e38d84a08613 0x6441e782190275)))) (q (q (q (w 0x52c0bd81488433 0x5ee0ff83928293 0x164c27f81290e85 0x621c9c5870e46) (w 0x360068013002e 0x1732009c37306da 0x1c0604017871a 0x9ac1c940c18ca2)) (q (w 0x164c27f824b01aa 0xe2c08c87d281ab 0xa66107829884d7 0x321b6c3950019) (w 0x19c16d83a905be 0x32e06582c485bf 0xb1607e80f70b65 0x621b9c3750019))) (q (q (w 0x2e00a800b0022 0x1dda008c1a30bc1 0x118c15340158256 0xafc1b7877c8347) (w 0xc4c02c830101fa 0x48413043758016 0x60c01f814a8243 0xe4e19a869a84c3)) (q (w 0x69e0d380590295 0x3fc14081990945 0xeb623485c68503 0x188a1d8c19105e5) (w 0xb1c31e43b383fe 0x4641c58146877f 0xf360538018828f 0x81a1e8c38b0f49)))))) (q (q (q (q (q (w 0x16342be4207822a 0x10aa1ecc3f707e6 0x8d611a849d04f2 0x1cfa08dc11b076d) (w 0xd042ef42798362 0xce01980a48683 0xede0ed84d907f1 0x117c349845f0681)) (q (w 0xf8622d86968683 0x177a1f2c09d0d91 0x4a43a743e7881a 0x8be11786a887d3) (w 0x8f436781cb0575 0xfae1a082748397 0x1a0a1f6c48d04d1 0x34c1708345052a))) (q (q (w 0x1c64204830d04fe 0x177c04180170aee 0x36c1e840d3896e 0x15dc38c830d043e) (w 0x2c25b8083002e 0xe8409587d6843f 0x9fe1c880f706e2 0x6441e7861b1121)) (q (w 0xb8623286b0852b 0x14cc36d857b052a 0x9fc300873d0a5a 0x12042ef80c70ce6) (w 0xa7406986bf0322 0x117c1ac83410d5a 0xc361a28682852b 0x3dc1b883a10256)))) (q (q (q (w 0x1f5c14e43a18722 0x1e21f7c45f07a3 0x6543ff85b901fa 0x47c336812b0306) (w 0x10a203cc37b070e 0x15ec1b582d505ae 0x19b4299834f0706 0xc042dc81950e7a)) (q (w 0x1aec356835900f2 0x1e612180c70ce6 0xfbc03c841305c1 0x177c1d0860105da) (w 0xa7406986bf0902 0x117c1ac83410d5a 0xc443bb4079852a 0xd6407b830d023f))) (q (q (w 0xa742ef83410d5a 0x57c1a1429588be 0xe0c2978715037a 0x18040c5830f0b7e) (w 0x11643398421052a 0x81424d85df011e 0x1b0414e836106b6 0x1f5a0afc45f00f2)) (q (w 0xd0435680f702c6 0x1e40af84c5053a 0x62e24d826308be 0x14b40b686db0f2d) (w 0x90c18785bf04f2 0x1afc0c5860105da 0x1b04102835b02be 0x23c22c867300f2))))) (q (q (q (q (w 0x1e622f85df053a 0x1e40afc4630d85 0xa5c08d407988be 0x5960b285f08237) (w 0x1a4c22c8135072d 0x177c04482fd0406 0x57c22f80790be2 0x8342a5407988be)) (q (w 0x62e22b87dd02f6 0x1ab213cc38108e9 0x884324429587ce 0x5943604221800e) (w 0xfac03c865d0442 0xb5605f801482cb 0x3fc1ac86010566 0x62a186c0790cba))) (q (q (w 0x13fc38a85af04ae 0x1f3c12583830a3e 0xe5c0c5c47702f2 0x1afc33986bb061a) (w 0x1a4c1b0835b011e 0x197411086c10d86 0xfac2ef816500f2 0x59407f83a284af)) (q (w 0xd6412b838f095e 0x5961f580790cba 0x1a4c1d48365026d 0x88436083590622) (w 0x177c0b282b30986 0x1e61f580790cba 0x4de2f283650bf5 0x2c3c481a104a1)))) (q (q (q (w 0x1e622f807882cb 0xdf434881f50c79 0x22342e842518d2e 0x1e540c980ba84af) (w 0x1f7205dc6970d22 0x14120c9c4570e5a 0x15da159c1ff041a 0xb02186c6df017e)) (q (w 0xe7c16a8297073a 0xc34054805702c6 0x7142f883910a62 0x177c14a8693035e) (w 0x1b2a14bc6c108ee 0xdfc28f818b0da2 0xa5c30081790f9e 0x6bc0e285f101fe))) (q (q (w 0x115c33986bb00f2 0x177c349808f0d7e 0xa5411086c108ee 0xae432e86c3072e) (w 0x2c12a418b88c6 0x55e005815684ab 0x1d7a129c00b04a5 0x2c11842978016)) (q (w 0x85e00582168463 0x89a147c00b051d 0x2c44f42278016 0x96e005825a8583) (w 0x1b9210ac00b0429 0x2c140430f8016 0x2e00580da8503 0x177c0e2847702bd)))))))))) (q (q (q (w 0x6bc14a82210d82 0xb94017813a81b7 0x8d42808761109a 0x13f42b7857b0b5e) (w 0x13fc37882b30906 0x209c18e87710a46 0x104c1e781290a7a 0xb840fb847708ae)) (q (w 0x1e4191830d0132 0x1afc11086c10d76 0x58c25786c3055e 0x7d4170402f81fe) (w 0x7b4298802f0c02 0x12bc36184770326 0x36c2f880ff02c6 0x177c349808f0c92))) (q (q (w 0xa5411086c10d7e 0x5e4300402f80f2 0x1b0c017837b0722 0x17c407f8163095e) (w 0x1b042ef864901b6 0x11a414a86930442 0x14c436f83d4805f 0xe4406e80ab0c42)) (w 0x13407340db81fe 0xae4017818a809b 0x2f8cba 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(3,139103321989175),(4,139104932773974),(5,132503634845736),(6,14631420108),(7,886432171443916293582604255255),(8,8321941528),(9,139103322218702),(10,68010194902618253036880031),(11,9445818456959310553295),(12,9798992004),(15,36574286156379930770087941),(16,38388006967746290789048373),(17,7647018130938571280943393435738153),(18,596749970605233053198351302801),(20,1044949476249747589),(21,1044945077062107188),(22,136903559659574),(23,9150666042676060094517),(24,1396149973036736519),(25,59488591578767462103986574867522838546),(26,262464748901864310168371920935),(27,14429388824),(29,63473212966840620112853604467378290704),(30,38388007003764642447548441),(34,3300654586387551407578436753094382396029157380),(38,84626320145663420233056273),(39,1121513967912951894),(40,8560257638483815964807),(41,110510113611816),(42,8301940153461960220805),(43,110510113595432),(44,110510650499112),(45,8892402629995650220072),(47,109957001936921),(49,13208440776058102145091),(50,9335065898634903167060),(51,9445746393866841956512),(52,62569327548896197049720968),(53,1080990362527146008),(54,549710363109187388973622886534),(57,8053940326),(58,9445746389468392456351),(59,6247705149968904236928393518678020),(60,118205553811509),(61,51510160965148391471071185977613787161),(62,14362001481),(63,77380587521269540593410208),(64,968361341596360756),(65,1153060607929049303),(67,2576175535806559587752570792615984),(69,1116978477548609557),(72,37783433413493434687594525),(73,119860593524760),(74,86321663205428),(75,86321663090740),(77,314470925933212746498435309600),(79,807165620775448065564695797783),(81,14362288153),(84,9150553421901131186296),(86,14020088508101261893661),(87,96716463925156080141918229),(88,888879335660252262284533112841),(91,14429093942),(92,2576175538829575279709225532833823),(93,42207857213971899378533119079414890537),(95,123709756268701),(96,139103321096256),(97,16979574808),(98,16980295766),(100,38388007003775639509983263),(101,2292174755704676234238833057022001),(102,285874654246197664560489668891078569840937376002752516),(103,1139543211977023664),(104,17114513494),(105,5132063720829440823399707673821269),(106,7647018130938571204382199099236383),(107,5772050486),(108,38387859353240412939870237),(109,594279228867341136178019819677),(113,132506789158952),(114,115465624213968196416708655),(118,136902150586440),(130,2576175541247758991868556340953154),(131,262460819745340580137078677510),(132,27381252195),(133,59488632143586669407084212438557589511),(134,1035927981531652230),(136,109959283539993),(137,2535581002713029497046704324870164),(138,1315075283132653572),(139,732948758678933967724783665156),(140,11073388584),(141,1062977068898230312),(142,11074052148),(143,72846082657524706085961887),(144,8560027915310200061991),(147,2576175535806817837663254319800352),(149,123709689569481),(150,842263300809064500),(151,14647120165776485146642),(152,594279228867341117484577095732),(153,864792845494951977),(154,314471831225602389870454767636),(155,711654511420874782),(158,1035927981531652233),(159,963880277124907033),(160,14362869824),(161,106115556941876),(162,8560118009300832780328),(163,8892123368331013423144),(164,574473698252265853157117050920),(165,8560118009300698333224),(166,307041168527758110209454997532),(167,124826276857168573564903465),(168,1117010368754810905),(169,136902151184436),(170,1013432517476909086),(171,12483674284),(172,93091568025197764837515309),(173,1387137825576951828),(174,991305),(175,136353871282296),(176,1638521),(177,633900261816934025358023565432),(178,633883637832396105710568710184),(179,4361032538129263103672664084357151),(180,10469416981),(181,14093884496544566468639),(182,314474553079813667132507963450),(183,8620910540316525224013882622099503),(184,15385147566805177770004),(185,131948912115776),(186,15237582629110666403887),(187,11363739315200122454036),(188,38388006882151508784439321),(189,11363757363134139375636),(192,68010157747890537482051728),(194,15089999660526313381934),(195,314470018906806646047871598609),(196,38387859380282902230523945),(201,37783433282875301598502932),(203,11806425149670294986797),(204,106114751782952),(205,132503030849576),(206,117661166632985),(207,11806208975238309601309),(208,106114751766568),(209,2089081),(210,131949516423193),(211,70125113998062017532010536),(212,132504104607784),(213,132503030603816),(214,38388007003782237519675452),(218,4611978784842451255318),(220,124826276857169123924754470),(221,16711139353),(222,1387141674136010772),(223,422001312795365075836505977658005979996185),(227,16979255381),(228,103366442385460),(229,8377167518912596803964546518016053),(230,38387859380283451315052569),(231,103365100077108),(232,14020097521897116704797),(233,963880277192122393),(234,127001713877016),(235,68010121102126211715899494),(237,3547457),(238,14429241428),(239,136901614297128),(240,106115287646248),(241,309521584107501461300270309401),(242,136901613223976),(243,136902151184424),(244,51346624230808135353569145714945564725),(245,1116998273120780341),(247,1116998273120780329),(248,38388006706510022328950809),(249,12281905236),(250,314474553079777608646191734809),(252,11363716802699946532884),(259,6247705149968461474532729278324740),(261,93091752515156500069720089),(264,136905372737720),(265,572025330517663791),(266,8892344059559383654452),(267,106115557081245),(268,314470925933212750346121953288),(269,136903559987286),(270,139100906020916),(271,5132063720829440823399707673821224),(272,1139547060267655288),(273,833201118925619224),(274,16712015912),(275,77379554359465331444269213),(276,77078208559968936361459869),(277,8322211925),(278,1153060604707446836),(279,1139537160098857056),(280,139100905914525),(281,126451958202393),(283,309521582115032403515944443929),(284,14905541226988472623148),(285,105561236963353),(287,1441187618040832017),(291,314468810017930061362114166815),(294,127006478434329),(295,262462633466165444101101944862),(296,5152326305557118289176746573160473),(297,106115691282591),(298,140200686117036),(299,85770296336408),(300,8892344071655152689311),(301,869299744127836317),(303,38388006751547119590703126),(304,8560118002695910260745),(306,314470925933311831188131192863),(307,13909417049207180025878),(309,139104394575912),(311,11806425149670160539665),(312,38388007003777839204311069),(313,16912449657),(314,1835104),(315,117655865040920),(316,1153058407294894120),(317,115457101804705240534884399),(319,626472621581244269403279958101),(320,77379554359468630515884072),(321,14093884498192089202719),(322,1459208065542299652),(323,136903559790678),(324,16174915785),(325,15385147558008749203476),(326,8322375767),(327,981902929958609095),(329,12027664488512367419398),(330,16644833400),(331,9445602261634255151261),(332,11363757346091440709661),(333,19647332212729982784610326),(334,14429388884),(335,136347495620633),(336,446504633550722663928413208842008329781254),(337,132504910110856),(338,86871888109601),(339,1753209),(340,14362091606),(341,136353804779545),(342,96725429056282854917644313),(344,1139534415615606897),(345,14610384314609596538926),(348,16644636792),(349,1022603457747123634779745738814),(350,12281905176),(352,1153060607928680605),(353,1085487370453713029),(354,1013398437380734992),(355,1499257),(356,77078356133921527313391817),(357,945894393560854487196821340198),(358,113945944534685604750417968),(359,117660026077270),(360,38387453524891682856165414),(361,89464311009554755215458329),(362,68010194889099754821902493),(364,15436030054),(365,1153045214363517088),(366,770037091889031422669910106150),(367,77379997225455333127299232),(368,136353871233126),(369,93091900341310668878880793),(372,519972560685190730473846523740230540312606),(374,1116979577060073505),(375,101165002956852),(376,8456699928),(377,11806208971389683359769),(378,101165606936628),(382,1116978477548445729),(383,314473646274736963220765335593),(384,8302034753246343700625),(385,5839069208),(386,1139543211976663092),(387,671110015247155224),(388,314474553190377013792848740381),(389,846777895552704564),(390,5030594719710582667441961375547512),(391,968384434159108228),(395,963857185367072791),(396,136902620463176),(402,14020088509751603200051),(403,127556838793268),(404,1153045214563803169),(405,1139543212849635529),(407,1080950232232017972),(412,1139543211977056444),(415,8120967192),(417,33853944744784538091667500),(425,11363685274753373151252),(426,14020088513051010891868),(427,93091752515155400356765716),(431,136905372803112),(435,34897343597547565584627032955580259486736526458924),(436,2211045119104011747347490360803356),(438,1013432526336262303),(440,1139531116677685405),(441,1013431426824650909),(442,574472188497092523602652307496),(444,1139534415614607388),(446,8053899348),(452,1711436585125765173),(453,16175145000),(457,1035945568885186585),(459,136353871233078),(461,117660629770304),(463,15638011944),(464,42041865961419186626164075864475213849),(466,8560302670631463428232),(467,38387896273750158727315488),(469,940927521831035346569444827156),(470,14428848152),(471,139654957023358),(472,96718234826095207435722777),(473,14020088509750529450037),(475,15975173130948329078804),(479,8120860726),(482,7261830578286269596025549368918022),(486,968361341193601156),(488,136353871888504),(492,1720444883825246273),(493,2576145825245948874594892160344089),(496,16711139412),(498,19647258425752038678978585),(500,93696436957034982704324649),(502,38387896201692564689485856),(506,9445872497403911602260),(509,1121528813467541688),(518,16643792921),(519,1751958533056086060),(527,1144045712428351662),(530,139646433435673),(534,111225344855152482161532969),(536,15033376792),(538,139102583701558),(543,67402300461503032393654310),(545,4685968436315331944470),(550,15385134060406556999730),(572,14020088509750731038780),(573,8302025743298309906577),(580,136353804714048),(581,100061397041177),(584,136352864329753),(604,113945944534689999508381741),(607,15033376793),(611,1769972931565568044),(613,1787965337157812228),(614,3547433),(616,3318039),(617,17046683769),(620,3547445),(621,1391642524783001622),(622,3481873),(624,77380587498732844651249748),(626,3514649),(627,3547417),(629,4686036011203483729982),(630,900819986871140377),(632,3252517),(633,11437274089915827871769),(639,3547447),(640,3252551),(641,3318087),(642,1783483730447679532),(644,1819512527466643500),(645,1842030525603495980),(646,900825484429361177),(650,3121461),(653,419247152002633912475140212972383449022470),(654,10957937967175269867545),(656,2150173131189928875084353894891550),(664,8302034745000006516893),(666,13208949690512576405571),(670,11437445226701668032534),(673,3514697),(675,1720444884026351671),(681,3416405),(685,7261909808262209505806627541467208),(690,36573843258872980180303901),(691,314473344264642967556124303385),(693,8121049113),(694,3449191),(701,3481969),(702,7181353014),(704,15237560107816880586802),(705,4464580473187998277652),(706,40047212550011432054132979680590397472),(710,14093884496544365289527),(717,14020088513050473570349),(719,9445818464106471563440),(735,11806488200064943775769),(738,108202919607636519910367311),(749,117661166649369),(770,9445872500154502996125),(772,139102583488540),(776,76171182117822646281805988),(782,1693422187489140777),(794,540419908405385789073630399235132445892629),(796,1720444884831576111),(800,633898146455049152787792527496),(802,37783433354946639397535773),(806,215421214167891416914290016281),(807,7896071240446439505981),(810,4686036011203685048382),(816,1720444882952609847),(820,118203875909655),(824,15237582613718174720022),(828,122060219670551),(832,1080973869248602137),(839,77379554427031419408850968),(847,1720444884026400827),(857,9298194926832661831741),(858,16913186940),(862,11806425149670295044137),(871,3383607),(872,3416445),(873,14093884496544566927422),(877,3383679),(879,1013428127551529110),(880,16913473660),(881,1080987620459790493),(885,38388006841624609830600733),(886,2548021),(887,11806208975237504294929),(890,15502852120),(891,314471831225602389870454898708),(895,14130777965446639697951),(897,96718751551107551914565649),(898,2629943),(899,38385793097219529056239648),(900,314474553190408538990576066592),(901,16711139414),(902,1139543211977179324),(903,314474553190408538990575878175),(904,314473646274736963220564008998),(905,309521886338974364513270726688),(906,3416373),(910,15237582613718174720038),(913,3383655),(915,72846562326919316090921136),(922,255035295425001063863829135382),(923,794711),(926,11806488200064138469401),(936,14020097521899197399100),(937,19647332212727234408218646),(939,1720444885033402462),(941,114852565098911132782436397),(942,67),(946,11363577184513824161817),(947,93695551328666361425813529),(948,2576153250165031468994611160416276),(950,11437553313091718209561),(952,115154243070420634778779670),(953,117660629598233),(954,139646433157145),(956,124826276857169123924820030),(957,1008859096646098965),(959,140754200109240),(960,1121520015763841208),(961,11437274089915626545177),(962,14093884496544566927454),(969,140754468872380),(970,1080990362929848404),(971,1720444885033402430),(972,11806488200064608370720),(974,11437274089914821238809),(975,131955757547545),(977,38388006967725399397015572),(979,14093884491596093440062),(983,77380144848956865694474416),(984,9445818456959444656288),(986,9187491980684071280800),(987,991299),(990,1139547610023428253),(992,963856087936049173),(996,19647332235249081641074710),(997,123159664312345),(998,14093884498192558989367),(999,11437553313092724842521),(1000,93091900179186579986096153),(1003,16644636757),(1004,136353804124245),(1006,11363757332347545362452),(1008,945899833727092297571810943031),(1009,1013428127148531847),(1010,11363739317949035880468),(1012,16643792920),(1014,16980295704),(1015,11806488200064943972400),(1016,8302034746649542385821),(1017,11437553318590417354774),(1019,93696436884977388666396697),(1023,9150490359409638965264),(1027,1396180210076278806),(1029,139104865665144),(1030,160950945486629979074735554577),(1031,11806488200064943783967),(1032,74960817064825511073480744),(1034,16710795318),(1038,210469454010749894714980565017),(1039,8120885272),(1040,1022632168259496368033604354070),(1042,14362288152),(1043,4686022490505305563183),(1047,4237311749177358828784596970818876761342066732),(1048,11437445230550093045801),(1049,14093884498193834369086),(1052,14093884498193834369118),(1053,4686036011203080994878),(1055,11806479219254303899693),(1057,933444573054567718107344601165),(1058,13208422760010325221414),(1060,13577312602189103489072),(1062,108202919607636518030991401),(1064,16711139352),(1065,14020088505352482988085),(1066,2150098845719558045365482201071620),(1068,16107044951),(1072,1121520015763841207),(1077,9335137992517052792977),(1078,16710942744),(1080,136347495620693),(1081,16643711061),(1084,9298240004617022185636),(1085,2039905),(1088,132504910110884),(1096,115457101755155197461012511),(1100,124826276857169123925016614),(1101,9187564039927510933664),(1106,15033098325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2599798,get4 s2599798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2599798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6bc36184770c89 0x884360864908c6 0x3fc2f883fd0d26 0x6a407187af05be) (w 0xbc15c83110986 0x37623482950cba 0x27414c86ed0a79 0x180423286b1072e)) (q (w 0x1b0406e869304b2 0xa542ef865d0442 0x3762f882b9005e 0x374073c0ff02c5) (w 0x197401784c30572 0x2074349402f852a 0x80c17e85df047a 0x57c0d7802f0be2))) (q (q (w 0x98206ec4690c92 0x1d9405a873d021e 0x1b3c38a84e50a5a 0x13cc04e851f0a4a) (w 0x98c32481eb035e 0xe7c23485df011e 0x1a4c1d0860105da 0xddc16486c30bbe)) (q (w 0xbc15c829501ba 0xe3c1cf83748277 0x16e407e8163098a 0x814145852f04de) (w 0x1e435f813b0d82 0x1a4c047802f04c6 0x3742ef82950572 0xa541bb821e8277)))) (q (q (q (w 0xe5a09dc13b01ba 0x1b0410284770326 0x1e423186c30276 0x177c349808f005e) (w 0x1b3c3e783968277 0x9fc300873d0a5a 0x1a4c1bb84630d86 0x64406e85df052a)) (q (w 0x62e09d802f0d7e 0x37c0b184630989 0x1e436082050226 0x1a4c047802f04c6) (w 0x4ec2ef82950572 0x44e0c586bf01ba 0x44c349837701a5 0xc32069c29501ba))) (q (q (w 0x18041c887f10156 0x168432481db0b7e 0x81423b87510326 0x118c36180d30d82) (w 0x23c06e81130622 0xbc15c869308b2 0xbe03c85df052a 0x3d40d0825304f9)) (q (w 0x5941404079852e 0x842e340ab81fe 0xbe22f802e81a7 0x3760e885150531) (w 0x3d60f384c104f1 0x52a089c0590749 0xa0209dc145027a 0x1a8a09ec07904b6))))) (q (q (q (q (w 0x177c0178165853e 0x64e19a86a28317 0x141411c841b030d 0x10402384cb000a) (w 0x1e40cc82168083 0xc7c4294047852e 0x1e5a03cc6d102e2 0xbc15441718822)) (q (w 0x66619b85d0830f 0x61e13a8737030d 0x176a0e2c22508e9 0x8ac06041d1805e) (w 0x62c0c386e103a2 0x13040f381c483d7 0xcec33f41c58a1a 0x1444367853d03db))) (q (q (w 0x22427680a10fba 0x83c0c5845d03a2 0x7440c581eb038a 0x11840c541c5830e) (w 0x3020e2c1c503a3 0xbc3708009038e 0xc0c2e741eb8316 0x7160e2802f0ba6)) (q (w 0x18fc37080210435 0x117401780090d36 0x8ac02f42178316 0xc6202fc1c5042e) (w 0x7b419d863b0042 0x62c22e821700be 0x1a04350405f838a 0x17e0e8802f00be)))) (q (q (q (w 0x17c0e2c3030ba5 0x17e02f85cf005e 0x19320f5c1eb030d 0x1fb41d780ef047a) (w 0xbc004845b086a 0x62c37082030316 0x7ae0c5846103d6 0x62c01780f50281)) (q (w 0x194c02787808283 0x136a0f6c18b005e 0x6bc09487dd0142 0x87e19a868a842f) (w 0x22410f82170915 0x214210bc45d041e 0x85c2e885c701ba 0x11840c5814103da))) (q (q (w 0x7ac0c3818b00be 0x18fc3d186a680bf 0x62c22d802f0f82 0x1dd206ec05f03d6) (w 0x87c22d848b0042 0x842f1414188ba 0x50443685c708b6 0x17c0f5818b01ba)) (q (w 0x17c42c86a080bf 0x175a02fc1d1005e 0xcd42dd40dd866a 0x17c01785ed0bd6) (w 0x2600486a480bf 0x2411581990d11 0x9d20a0c02f0316 0x1c0c1624199866e)))))) (q (q (q (q (q (w 0x1b3c1bd852d0746 0x18f43fb83db04ca 0xddc22d83af08c2 0x17c22e8399045e) (w 0x50437080c10966 0x62c004822b0d22 0xbc37087ed005e 0x14c00c41418316)) (q (w 0x79c14041d180ae 0xbc3e541eb8982 0x89a10bc275066e 0x94412a825d0342) (w 0x7ac02380ab0bf6 0x13040a0805f03ce 0x2ea023c1870316 0xea41bd82f70626))) (q (q (w 0x2ee260845d0f6a 0x1d42fd886104a1 0x19ec11480bb0dc6 0x1304023833b079e) (w 0x1a2c2e8865101fe 0x62c22e802f0d0e 0x11e0c3814100be 0x18fc2fe81f50e15)) (q (w 0x13c26080ab027a 0xbc34d85d30ca6 0x50402f818b08ba 0x11c19a804f830e) (w 0x11c198804e8157 0x4f619a85ce8177 0x13e023804f0176 0x13c07a80ab0b91)))) (q (q (q (w 0x74a027c1870316 0x11c19a8047005e 0x2ee19885ce8157 0x11c01780ab0ba6) (w 0x2ac0f681868157 0x3d419a804681eb 0x1a3c05f812a808f 0x178c05c85bd00ea)) (q (w 0x13042e382290252 0x172443683cf01fe 0x2ac07a804708c2 0x50402f818b009e) (w 0x1c2c0c54047830e 0x13c010802c809f 0x62c22e802f0d36 0x2052016c141008e))) (q (q (w 0xf8422e868b0042 0x34c4364021866a 0xb401082f108c2 0x860a080470316) (w 0x1774010802f0f3d 0xbc34340218042 0x194c1a280ec805b 0x62c0108421005e)) (q (w 0xd140164047805a 0x1f440f4821a809f 0x19f41fd81df0c7e 0x11c3e584bd009e) (w 0x62c004802106be 0x4ca016c02d005e 0x13c33e83fb08c2 0xb402382630f96))))) (q (q (q (q (w 0xb6010818b005e 0x3b432840478676 0x62c0108421008e 0x13e32082be808f) (w 0x11e0168335008d 0xa6c0fb87bd0bd5 0xea202fc1af0f92 0x17c06f80ef06f2)) (q (w 0x19ec34b8311047a 0x11c01086e108b6 0xcec05082170316 0x97c1f0405f805a) (w 0x11c02f80a10316 0xe541b9405f805a 0xea416d85eb0bf6 0x37c07780e91136))) (q (q (w 0xcec33d831100be 0x11c01680210316 0x62c230863d042e 0x11c19a802c808f) (w 0x11c25e8198808f 0xb601680210316 0xb42e7813307f5 0x62c010842101da)) (q (w 0x3b2023c18b08c2 0x8421085c90606 0xb40c5802f0ba6 0x1e42d3858c80bf) (w 0x1ebc21b83fd0822 0x11dc2e781830622 0x17441158331010e 0x12f423a81df0b8e)))) (q (q (q (w 0x11742eb85e3030e 0xbc01685d30b96 0x62c010835f00be 0x17e01685d08043) (w 0x17c4528331008d 0x84017802d0ba6 0x702010c18b08b6 0xb60108453015e)) (q (w 0x17ac2fd80650b69 0x18e44248520805f 0xba40b6824f0eae 0x78c0bd83ff06ba) (w 0x84229808904e2 0x30434a404788ee 0xf0401a83c280bf 0x114c19281c080cb))) (q (q (w 0x1c2f040798042 0x9ec03240118022 0x21e20984450892 0x1a9a055c15d0041) (w 0xe1c00640af81a2 0x3060d186c48173 0x114c1c483690765 0xbc34a40d18042)) (q (w 0xc442a802c805f 0x6bc0b7823d0fe6 0x1e2016c085011a 0x7e2018c20d06a6) (w 0x1fba03cc02108a6 0x804010845302b2 0x114c25c846c81a7 0x7f40e040f58042))))))) (q (q (q (q (q (q (w 0x4ae01084530362 0x1a22099c05f0d11 0xd1c099402f805e 0x10920a0c3490267) (w 0x119405141598346 0x841a3868b0042 0x5ee3db802082bb 0x7720c3c4670c79)) (q (w 0xd24010418b868e 0x68619e80208333 0x1a420d8c1a30d4d 0x3f439e886b0322) (w 0x1a242da802f06f2 0x90c377819f0bd6 0x74e146857c833f 0xb2a0efc1330041))) (q (q (w 0xf4c20d81250426 0x10401980b4824b 0xec03284d1093a 0x6cc04380e50472) (w 0x159413484450892 0xab41ab80d90256 0x22410180ef0416 0x164c26c84e703b6)) (q (w 0x161c36d83d90e46 0xce010845308da 0xd9c25284410b89 0xee11e83d90b1a) (w 0x10634884b707e9 0xec209827506f2 0xb43f2816f03ee 0x76c2c781af01a6)))) (q (q (q (w 0x1c8c2c984d909fe 0x161c36d832307b2 0x840ef845308da 0xf1420c8292805b) (w 0x6e4020403b80ca 0x7dc05a80a50486 0x139c0e181c1003a 0x11b42c3859309b2)) (q (w 0xc191802108a6 0x140c01d401d8002 0xee26384f50a12 0x3a4017c0f3005d) (w 0x41c01d8449003a 0x13441bc87230002 0x164c26c80790a12 0x161c36d832307b2))) (q (q (w 0x840ef845308da 0x7dc25b84e0803b 0x45404381bd0d22 0x103c277801d00ee) (w 0x1b6c19183d90e46 0x13640ef80790b0e 0x84229846d0b26 0x159c017401d86f2)) (q (w 0x9d400e815b076e 0x114c236859309b2 0xc8c019802d0042 0x3dc16a401d83be) (w 0xe0c1008366805b 0x1c3434887951122 0x17ec12185bf03ee 0xde433d85eb005a))))) (q (q (q (q (w 0x76c1de801d0ef6 0x1b6c1ec87230b26 0x84229846d0b0e 0x6640ef83230066) (w 0x157a00ec0ab02ba 0xb9c2ad83850a02 0x159c220847d0782 0x39412084a1094a)) (q (w 0x161c36d87230836 0xb6010845308da 0xc8c01683470039 0x574055819903be) (w 0xcf4343401d8042 0x8400e83470042 0x3bc09a80b6803b 0x6640ef84530406))) (q (q (w 0xb02016c0890042 0x19ec2f580cf0336 0x1a2434884b7005a 0x741e580ab0332) (w 0x841a3815d0042 0x7419e80c4803b 0x10c085401d8042 0x3bc1ab851b0892)) (q (w 0x136427380890406 0x11b42c387230b26 0xb6010845307a6 0xbe07b83710029) (w 0xde40cf85fb0bd6 0xb40ed82750cf6 0x164c27f83e903a6 0x161c39186db024a)))) (q (q (q (w 0x5ec22983d308da 0x841a381df0042 0x5ec00e80210146 0x76055815d0332) (w 0x84016c1a30d2d 0x8400e8033868e 0x7601083470d2a 0x35a01dc1a30d09)) (q (w 0x13640184041811e 0xc62c486d10b26 0x11e01082e3008d 0x19632882590bf5) (w 0x19ec03bc3470146 0x19ec1cf83b480f3 0x164c26c8177021e 0x18c209810507fa))) (q (q (w 0x114c23685870e46 0xd1c06b80210796 0x21e01081590042 0x1e2032c0650cf5) (w 0x1e60b98275068e 0x332043c021010e 0x164c27f81af104e 0x166c02085870db6)) (q (w 0x23423b841300c6 0x740cc8087010a 0x1c8c2c486d10156 0x114c1e5846d0b0e) (w 0xb403c802102ba 0x840ae8087011e 0xcf40cc801d0156 0x15ac01040418042)))))) (q (q (q (q (q (w 0xc10340418082 0x424278844d025e 0x5ac068850b0a0a 0x1b442d7859b068e) (w 0x13fc1bf83830e2a 0x1f3c0bc82370a3e 0x8422981af0496 0x61c345400388ee)) (q (w 0x840018063868e 0x5ec0208199003a 0x1e60d487268007 0xc4403c824d0cad) (w 0x9d41e484110cf6 0x16bc1a3846d0f2e 0x1f3c36784ff0b0e 0x18c01084530496))) (q (q (w 0x84055800302e6 0xe0208199003a 0x166c29a82470f09 0x210c36887230db6) (w 0x195423685890b0e 0x114c21084130796 0x82031c4770042 0x1e432840858222)) (q (w 0x16bc1a387970822 0x8412587cf09fe 0xefa043c31101c6 0x9d40428087068e) (w 0x2ac001806302e6 0x1040cc801d0042 0xce01980208007 0x15ac010800302b1)))) (q (q (q (w 0xe010833d0042 0x106010803d01ad 0x104042c3470041 0x7400181a10083) (w 0x840d184d28007 0x15ec02340038006 0x163c01884d90db6 0xf5c30e85930b0e)) (q (w 0x1a1c2fd825902e6 0x8432886630d1a 0xc604480410732 0x21401881f1077d) (w 0x4a40ee40318042 0x8422981c300f6 0xba2023c1af0d1a 0xb5c330824508f2))) (q (q (w 0x114c0d681bf090e 0xaca03dc4770042 0x11c03d81ff0c6a 0x13fc26c86d10db6) (w 0x16242c380f502ea 0xf5c30e863d0b26 0x1942fd817301b6 0x198c34686870bd6)) (q (w 0xe6423b80210ca2 0x841a380310082 0x11e055801d0006 0x1ec2032c3bf0041) (w 0x161c30e81730986 0x1f3c0bc86cf06f6 0x19442f580ff00ca 0xd1c01080410062))))) (q (q (q (q (w 0x8400180ab008e 0x12fc0108161003a 0xcc010833d0042 0x16ec04883ac8007) (w 0x17440d185e308ee 0xf3200ec0210006 0xdbc147832d0052 0x7407b87f1023e)) (q (w 0x173c18883910fc6 0x171a00ec0ab0006 0x842dd8091058e 0xa600185d108ee) (w 0x1c5436883ab0685 0xb5c1ad831f0706 0x1c4c38783ed0a5e 0x8423b8453101e))) (q (q (w 0xe3405c40318486 0x38c02c83750546 0x16c407580308067 0x16f42e885cb0066) (w 0x1774071801d0052 0x68c2f180ab0b9e 0x1a3a00ec0030042 0xc626180ff00ce)) (q (w 0x178c014801d0b92 0x177418880210346 0x7605580030b9e 0x83c2e480310b75) (w 0x173c188801d040a 0x7600185dd0156 0xa62ea833f0041 0xc2e98003003a)))) (q (q (q (w 0x5a437b83ac803b 0x68c2f184530c0a 0x33c0c184b70042 0xc605580030b9e) (w 0x40c3b4837b00fd 0x2ac2e7845302d2 0x178c2e485bd0486 0x10600180210346)) (q (w 0x8c400b83390019 0x5e25b808306ee 0x16ec10180310081 0x60c0cd81ab002e) (w 0x4425b80cf0b92 0xc2f080ab0b9e 0x5c0018028802f 0xc2e985dd003a))) (q (q (w 0x76232806a802f 0x5a400e85830759 0x174c00184210042 0x10c2014c003002e) (w 0x83c10185c90022 0xc2dd80210052 0x2f4053806c8053 0xc408d80188063)) (q (w 0x4141fe839f06ea 0x161c0e585c90022 0x17642e5845308da 0x171c210801d0fc6) (w 0xe4401480f708d2 0x173c23285d70826 0x68c2f180170156 0x10c400180210ba6)))))))) (q (q (q (q (q (q (q (w 0x1bd200ec0210006 0x8fc2d840318006 0x6e41bd80350602 0x1a7c0cb88910ef2) (w 0x17240ed86db0486 0x442c9858706ee 0x18c0b3846d0bc2 0xc42eb806b0826)) (q (w 0x2ac2e785d908a6 0x842e981a30bc6 0x16f401480170842 0x842188003003a) (w 0x207c01040178006 0x16f200bc003002e 0x20c42e4824b04b2 0x11b42c984ff07d2))) (q (q (w 0x114c23285d707a6 0x178c00b80ab0b9e 0x7601080030346 0x53c29e86691099) (w 0x1c8c23285d70826 0x11b42c9858709fe 0x171c00e85dd07ae 0x114c0d185e308d2)) (q (w 0xc2ea8021002e 0xcfc0108003104a 0xaea001c0210006 0x8f42c382670132) (w 0x19e41e040178826 0x16a427f856d100e 0x1e4a00ec43d0b5e 0xbfa010c003043a)))) (q (q (q (w 0x1b3c41040298826 0x4a421f80228063 0xafa011c23d07a6 0xf3c0144035861e) (w 0x4640a181c88053 0x1fa2020c00303c2 0x118c3514047881a 0x11a031c6930456)) (q (w 0x1114383404790f6 0x19609481910052 0x9aa004c22b0011 0xc0a9406d8006) (w 0x1fe00181ce80f7 0x88a041c0030239 0xc11640858006 0x22600182ee810f))) (q (q (w 0x532040c0030101 0xc17a408d8006 0x2460018304811f 0x45a052c0030391) (w 0xc18340ab8006 0xae001802a816f 0xc9a05cc0030615 0xc04a40bd8006)) (q (w 0x3360018142812b 0x25a068c003065d 0xc10a40978006 0x35e001812c81a7) (w 0x79206cc0030261 0xc08c40db8006 0x39600181e081c7 0x1772001c003028d))))) (q (q (q (q (w 0x11b207ac5e100da 0x8e22883d30046 0x4422f85c90bbe 0x178402385d50fda) (w 0x1782008c0f50ba2 0xafa008c0110186 0x2dc04a830f00a6 0xb0a029c0c7012e)) (q (w 0x47c0e8801906de 0x3ac2de80810fc6 0x1fc0fb858501be 0x16c402980d70016) (w 0x178c07180330622 0x175422f85df0346 0xa029c38b008e 0x1f8c02c8025021a))) (q (q (w 0x37c07882a50b62 0x82437587090306 0x220402985bb04ae 0xef411e81610622) (w 0x68c2f180e308aa 0x11c2ea845f0bbe 0x582001c5d10022 0x51409d817f0b3e)) (q (w 0x172404284c30352 0xef422f85df0006 0x11c2ea838b01c6 0x36c3bf802a8007) (w 0x174c19985df097a 0x38c1c585d50006 0x9d2001c5d1008e 0xdec0644053808e)))) (q (q (q (w 0xa0a02cc3d301aa 0x9640b040858dfe 0x68c2f180590b7a 0x177c1e9845508da) (w 0x8c2e485d508be 0x117c2ef81a30bc6 0xc02385d10022 0x3dc03a80928047)) (q (w 0x9420f4093817e 0x37c2cf85b100ea 0x1bac3848183031e 0x24c2dd82570412) (w 0x178c22a83110512 0x8f404285bd0176 0x116c03d85e30b92 0x12f409483bd0422))) (q (q (w 0x8c2e983330bbe 0x174402380030baa 0x21e405240038022 0xe00185dc8023) (w 0x175c22e81d50bbd 0x1d9a001c0030ba2 0x8e11e85bf0e0a 0xd1c012c06d0d29)) (q (w 0x117c03686c10006 0xf61a3803c80db 0x25c04a88110069 0x1b6c0b8805a806b) (w 0x9a4389852d07fa 0x35c03f800b03ee 0xcc2dc80f3006a 0x11dc1c580e30622)))))) (q (q (q (q (q (w 0x1f5c22f869308aa 0x1b401e8693047a 0x2e029845f0006 0xce2f882fd0611) (w 0xf434984550016 0x2e036845f0006 0x2c01ac15902bd 0x9ca005c45f0006)) (q (w 0x62420881610656 0x21c0be815680b7 0x12dc010832b019e 0x1a4c36087d70043) (w 0x62c02dc45f00b6 0x16e22f805b05c2 0x304010834b0075 0x8403186c28043))) (q (q (w 0xf4010c45f00b6 0xee00180530016 0x16e402880550031 0x7dc0c1818f0172) (w 0x27407480230e6a 0x23c00c4023847a 0x8c30087e30102 0xf7c131845f03de)) (q (w 0x115401940198622 0x8c00c87d68047 0x2c010803b0d26 0xb84001805308be) (w 0xa005c45f0076 0x2c0af800b02b2 0x28c001400b88be 0x60c39a40198016)))) (q (q (q (w 0x19ec1f080cf047a 0x3bc012837d0676 0x182440580a1038e 0x8635a8091018a) (w 0x594012c0db07f5 0x38c06d802a8067 0xcc155803b8716 0xc029800b0032)) (q (w 0x37c0c187528067 0xdec208889b086e 0x13fc2d787cd0f2e 0x12f409480a103b2) (w 0x8f4349837d0d0e 0xf7c0c980518622 0x2c00c80210066 0x3202ac00300a6))) (q (q (w 0x17f416280bf00ea 0x13fc1368767031e 0x1f3438e85af0a5a 0x16da006c129047a) (w 0x3dc07e8317101a 0x8f4006837b1136 0x17f2006c129097a 0x3a444d82db06da)) (q (w 0x16e25e831101be 0x193c2f68365024d 0xcd4131805b001a 0x15422e82890726) (w 0x6401083df00a2 0xcc00180530016 0xcd42ed8002801b 0x2c0068003033a))))) (q (q (q (q (w 0x340dd8164801b 0x2e001800b0032 0x1e409d817f0289 0x8ec006c0e50352) (w 0xe2c07184650622 0x14c005800302c2 0x17401380888033 0x3401c8311062a)) (q (w 0x6a41de81450296 0x6432e82e101ca 0x117c00580e30716 0x16403b401980a6) (w 0x8cc22783d308da 0x14c0a0842508ca 0x68c00180190016 0x404027402182c2))) (q (q (w 0x13405a85b9007e 0x39c2f8808b01c2 0x2743b6852509ca 0x96435886010252) (w 0x1a4c23283df0622 0x643eb84c308be 0x1a4c005865d0006 0x57c029845f0042)) (q (w 0xea00cc45f0042 0xc442484021804a 0xe2c010800d0d46 0x3b40b2400d81c6) (w 0xaaa010c0a3055e 0x17f2012c34501da 0x43c06982d30a3a 0x1ec076802b0676)))) (q (q (q (w 0x4a4010815107ba 0x28c1de8773001a 0xc029800b0032 0x195c22e8488801b) (w 0xabc07681928043 0x94051837d0042 0x28c006837d0042 0x36001800b0032)) (q (w 0x86244845b0cbd 0x8419d80ed053d 0x3405780030146 0xba005c0190016) (w 0x2c0d2400d86ee 0x2f406c40198006 0x6422f86be8043 0xc005879f0016))) (q (q (w 0x19241a385c70007 0x2e001863d08be 0x6631f83350b8d 0xe001863d0016) (w 0x175c035801708d9 0x1c00184210b92 0x174422885e100a6 0x9601b84650017)) (q (w 0x414013c3fd0769 0xae2ec80030eba 0xaa017c02706a9 0xe7c071842100d6) (w 0xc2eb8413004a 0x117c2ef8161006e 0x55400e402588ca 0x7341a3846d0fc2))))))) (q (q (q (q (q (q (w 0xc8c20983cb002e 0x14c0998233047a 0x9402380178006 0x7440538180803b) (w 0x1f8c07d8149002a 0x69c0178359026e 0x1b4411d80e50082 0xf2c0e6846d0b12)) (q (w 0x11dc02980030826 0xe7c00e803d089e 0x94119802501c6 0x3e403482b0802b) (w 0x1ffc2dc818308f6 0x3417e87030f32 0xc8200ec0070cba 0x2341b182910116))) (q (q (w 0x634065811306ea 0x14b438182f30b72 0x26c28f86cf0aa6 0xdec1c1878307ca) (w 0x1e9c222843b08fa 0x8f435d85470da6 0x104c04e844301d2 0xae36080070cba)) (q (w 0xbcc3ce87ff0241 0x16bc0ed84ff0e06 0x1b04003865d0056 0xbe4175806e8057) (w 0x18417d8070805f 0x654059802f0a42 0x1b7c009847b0b72 0x111423e87f30132)))) (q (q (q (w 0x1b6c26e86d30f4e 0xbf429685330d9e 0x1804006801d0be2 0x1c32e823d0056) (w 0x3635d83230d82 0x76c07e87030b71 0x131401185af02c6 0x1084131823d0da6)) (q (w 0x4e23b84810936 0x2a419682b70771 0x18043f1814900ae 0x20cc41c824b06f6) (w 0x34009865d01ca 0x1d7402380e3073e 0xc01286930d62 0x7600a805308be))) (q (q (w 0x169c36880270905 0x1042f88365003a 0x11dc22a80130cba 0x5434986b1001a) (w 0xc023875d073e 0x94029845f01c6 0x3415c8161001b 0x2a006c46508be)) (q (w 0xdc005c047002e 0x86405888448027 0x104c1e780650052 0x1ac200ac23d0252) (w 0xc00a801788be 0x4e009800b001a 0x1d9a00ac6e10d81 0x76094824b05ba))))) (q (q (q (q (w 0x54003845f0cb9 0x1194029800b0026 0x19c29881d6800f 0x1314232867f0d66) (w 0xdec001842104c6 0x12c00f82a08017 0x6dc00580450002 0x5b41a683510b02)) (q (w 0xca42a08109085a 0x9b40fd818501be 0x150c2bd86bd107e 0x105c1bd81db099a) (w 0x16442c782cd07e6 0x131441d85930b0e 0xf5c30e844f09d6 0x126c210875d08d6))) (q (q (w 0x98c24080530646 0x340148191047a 0x6001800708ee 0xdfc3ad816d105d) (w 0x48c33886d1082a 0x14b429781b5074e 0x2741d880e90ea6 0x11540c8823d08ee)) (q (w 0x2c01085fe8017 0x19fc2f783e30bae 0x1cc210875d0d62 0xa4000837d0dd6) (w 0xc0c8800708ee 0x2e2328053001a 0x41be83450bad 0xc00384770052)))) (q (q (q (w 0x1f5a009c00b001a 0x2c157801308ba 0x34014800106fa 0x6001800708ee) (w 0xc125865505b1 0x19e4018400b800e 0x1e540aa8129109a 0x4e39183230d16)) (q (w 0x104c1c8800f0061 0x1c8c2eb85bd0252 0x344041807e802b 0x7e3f180cd01b2) (w 0x108400983470029 0x1c30e85870016 0xc029800d07ae 0x27c1e3400b88ca))) (q (q (w 0x104c39188990062 0x2a415a832c8027 0x43c00d83b50776 0xc8200ac1390156) (w 0x12414280050636 0x13e42a880150086 0x14e42a084ef0026 0x142420783fd07fe)) (q (w 0x1d7405684830a16 0x92412284550646 0x1aec23b81290e22 0x17c41b2808b0722) (w 0x104c00e8601003e 0x1a0c0068037079e 0x1c00184210cba 0x14c000800b053a)))))) (q (q (q (q (w 0x1dc4391800e8003 0x18041c880010b32 0xf3c209801d0252 0x14c00580370006) (w 0x5a000c45f001a 0x6005800108ca 0x400582af07a1 0x16153800188be)) (q (w 0xee405284b30c21 0x1a4c1cf80db08ea 0x42003c0e30cf6 0x2e1cf80e301b6) (w 0x174c2e781c70bbe 0x14c00280070002 0x202a006c0030842 0x32004c6b50012))) (q (q (w 0x1400380010326 0x3e001842100a6 0x1204007800b027d 0x14003800d0012) (w 0x402980030842 0x2e168805e800f 0x36260807b08e9 0x2c23b80290ca2)) (q (w 0xf8c0948413079e 0x2e33d869306fa 0x21c4007c2870d45 0x2c00484770052) (w 0x14c0008007000a 0x117406e40118006 0x11dc014800f0022 0x14c003800b0012)))) (q (q (q (w 0x2600080050006 0x1c00287d90015 0x3e00180530002 0x3c1f1800d0735) (w 0x1402980070016 0x2600480030002 0x2c004813d0cf9 0x14c0018007000a)) (q (w 0x40e280038002 0xc000807d0676 0xe01686928003 0xd42ef81a30bc5) (w 0x6c435140058002 0xa002c001000a 0xe002800110e6 0x400181bb10a1))) (q (q (w 0x1922001c5c70003 0x431e845f068e 0x6431e40038006 0x11a4000c0010006) (w 0xc13b82bc8007 0x7ca002c0010ba2 0x1400080030146 0x1c1a38004800f)) (q (w 0x419a82ce8013 0x1400380090006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h76 h106 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599798 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1511,Z2768,Z3978⟩,⟨(R (R Z455 u89 89) u105 105),Z1657,Z3158,Z4110⟩,⟨Z823,Z2044,Z3517,Z823⟩,⟨(R u85 Z1169 85),Z2401,Z3833,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1537,Z2859,Z4014⟩,⟨Z522,Z1787,(R (R Z3233 u59 59) u64 64),Z4129⟩,⟨Z936,Z2142,Z3575,Z936⟩,⟨Z1219,(R Z2483 u108 108),Z3879,Z1219⟩⟩,⟨⟨Z146,Z1562,(R u57 Z2923 57),Z4056⟩,⟨Z657,(R Z1870 u108 108),Z3309,Z4165⟩,⟨Z1029,(R u44 Z2236 44),Z3651,Z1029⟩,⟨(R Z1311 u28 28),(R Z2615 u59 59),(R Z3921 u76 76),(R Z1311 u28 28)⟩⟩,⟨⟨Z262,Z1604,(R u123 (R u121 Z3029 121) 123),Z4080⟩,⟨Z778,Z1957,Z3428,Z778⟩,⟨(R u85 Z1103 85),Z2346,Z3756,(R u85 Z1103 85)⟩,⟨Z1431,(R u114 Z2686 114),(R Z3938 u76 76),Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1516,Z2793,Z3992⟩,⟨Z471,(R u37 (R u1 Z1677 1) 37),(R Z3182 u64 64),(R Z4115 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2049,Z3524,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1191,Z2411,Z3859,Z1191⟩⟩,⟨⟨(R u65 Z65 65),Z1541,(R Z2883 u64 64),Z4024⟩,⟨Z556,Z1800,Z3293,Z4134⟩,⟨Z945,(R u44 Z2179 44),Z3602,Z945⟩,⟨Z1226,(R Z2487 u108 108),Z3883,Z1226⟩⟩,⟨⟨Z155,Z1571,(R u57 Z2927 57),Z4062⟩,⟨Z674,(R u101 Z1890 101),Z3318,Z674⟩,⟨Z1039,(R u44 Z2242 44),Z3666,Z1039⟩,⟨(R (R Z1336 u89 89) u122 122),Z2647,(R Z3925 u76 76),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z334,(R (R Z1629 u28 28) u64 64),(R u123 (R u121 Z3041 121) 123),Z4084⟩,⟨Z783,(R u37 Z1972 37),Z3454,Z783⟩,⟨(R u85 Z1111 85),Z2351,Z3784,(R u85 Z1111 85)⟩,⟨(R Z1441 u76 76),Z2690,Z3944,(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1520,Z2806,Z3997⟩,⟨Z478,Z1712,Z3204,(R Z4120 u106 106)⟩,⟨Z894,Z2054,Z3563,Z894⟩,⟨Z1200,Z2415,Z3863,Z1200⟩⟩,⟨⟨(R u1 Z102 1),Z1546,Z2906,Z4040⟩,⟨Z570,Z1841,Z3301,Z4151⟩,⟨Z988,(R u44 Z2225 44),Z3616,Z988⟩,⟨(R u57 Z1242 57),(R u114 Z2586 114),(R Z3895 u76 76),(R u57 Z1242 57)⟩⟩,⟨⟨Z174,Z1580,(R u57 Z2949 57),(R Z4068 u106 106)⟩,⟨Z700,(R u101 Z1898 101),Z3326,Z700⟩,⟨(R u85 Z1061 85),(R u37 Z2287 37),Z3707,(R u85 Z1061 85)⟩,⟨Z1341,Z2655,(R (R Z3929 u76 76) u106 106),Z1341⟩⟩,⟨⟨Z379,Z1637,(R u123 Z3085 123),Z4096⟩,⟨Z791,(R u101 Z1996 101),Z3491,Z791⟩,⟨(R u21 Z1133 21),Z2365,Z3792,(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),Z3958,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1530,Z2823,Z4008⟩,⟨Z512,(R Z1760 u106 106),(R Z3210 u122 122),Z4124⟩,⟨(R u114 Z924 114),(R u57 Z2067 57),Z3569,(R u114 Z924 114)⟩,⟨Z1213,Z2435,Z3873,Z1213⟩⟩,⟨⟨(R u65 Z117 65),Z1557,Z2911,Z4052⟩,⟨Z621,Z1850,Z3305,Z4155⟩,⟨(R Z1013 u28 28),(R u44 Z2231 44),Z3641,(R Z1013 u28 28)⟩,⟨Z1288,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3915,Z1288⟩⟩,⟨⟨Z186,Z1585,(R u57 Z2956 57),Z4074⟩,⟨Z751,(R u101 Z1934 101),Z3339,Z751⟩,⟨(R u21 Z1077 21),Z2329,Z3742,(R u21 Z1077 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2666,(R Z3934 u76 76),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z405,Z1653,(R u57 Z3111 57),Z4102⟩,⟨Z812,Z2021,Z3508,Z812⟩,⟨Z1154,Z2375,Z3826,Z1154⟩,⟨Z1501,(R u101 (R u85 Z2736 85) 101),Z3966,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1512,(R Z2776 u50 50),Z3980⟩,⟨Z459,Z1658,(R Z3179 u64 64),Z4111⟩,⟨(R Z824 u76 76),Z2045,Z3519,(R Z824 u76 76)⟩,⟨Z1182,Z2402,Z3835,Z1182⟩⟩,⟨⟨(R u1 Z45 1),Z1538,Z2863,Z4016⟩,⟨Z531,Z1791,(R (R Z3234 u59 59) u64 64),Z4130⟩,⟨Z941,Z2170,Z3577,Z941⟩,⟨Z1221,(R Z2484 u108 108),Z3880,Z1221⟩⟩,⟨⟨Z149,Z1563,(R u57 Z2924 57),Z4058⟩,⟨Z660,(R u37 Z1875 37),Z3310,Z4166⟩,⟨Z1032,(R u44 Z2237 44),Z3658,Z1032⟩,⟨(R Z1312 u28 28),(R Z2616 u59 59),(R Z3922 u76 76),(R Z1312 u28 28)⟩⟩,⟨⟨Z284,Z1606,(R u123 (R u121 Z3037 121) 123),(R Z4081 u106 106)⟩,⟨Z779,Z1958,Z3432,Z779⟩,⟨(R u85 Z1106 85),Z2347,Z3757,(R u85 Z1106 85)⟩,⟨Z1433,(R u114 Z2687 114),(R Z3939 u76 76),Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1517,(R u114 Z2796 114),Z3994⟩,⟨Z472,(R u37 (R u1 Z1678 1) 37),Z3183,(R Z4117 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2050,Z3525,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1195,Z2412,Z3860,Z1195⟩⟩,⟨⟨(R u65 Z70 65),Z1542,(R Z2884 u64 64),Z4025⟩,⟨Z557,Z1814,Z3296,Z4137⟩,⟨Z954,(R Z2196 u59 59),Z3608,Z954⟩,⟨Z1227,(R Z2511 u50 50),Z3884,Z1227⟩⟩,⟨⟨Z157,Z1572,(R u57 Z2928 57),Z4064⟩,⟨Z683,(R u101 Z1891 101),Z3321,Z683⟩,⟨Z1041,(R u44 Z2243 44),Z3668,Z1041⟩,⟨(R (R Z1337 u89 89) u122 122),Z2652,(R Z3926 u76 76),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z335,(R Z1630 u64 64),Z3052,Z4086⟩,⟨Z785,(R u37 Z1973 37),Z3463,Z785⟩,⟨Z1129,Z2353,Z3786,Z1129⟩,⟨(R Z1443 u76 76),Z2691,(R Z3950 u106 106),(R Z1443 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1525,Z2811,Z3998⟩,⟨Z479,(R Z1735 u50 50),(R (R Z3205 u122 122) u125 125),(R Z4121 u106 106)⟩,⟨Z897,Z2055,Z3564,Z897⟩,⟨Z1201,Z2416,Z3864,Z1201⟩⟩,⟨⟨(R u1 Z103 1),Z1547,Z2908,Z4043⟩,⟨(R u44 Z574 44),Z1845,Z3302,Z4152⟩,⟨Z989,(R u44 Z2226 44),Z3617,Z989⟩,⟨(R u57 Z1245 57),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3897,(R u57 Z1245 57)⟩⟩,⟨⟨Z177,Z1582,(R u57 Z2950 57),Z4069⟩,⟨Z711,(R u101 (R Z1904 u69 69) 101),Z3327,Z711⟩,⟨(R u85 Z1065 85),(R u101 Z2304 101),Z3708,(R u85 Z1065 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2656,(R Z3930 u76 76),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z396,Z1643,(R u123 Z3087 123),Z4097⟩,⟨Z794,(R u101 Z1997 101),Z3495,Z794⟩,⟨(R u21 Z1141 21),Z2369,Z3810,(R u21 Z1141 21)⟩,⟨(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),Z3962,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨Z35,Z1532,Z2824,Z4010⟩,⟨Z515,Z1765,Z3211,Z4126⟩,⟨(R u114 Z925 114),(R u57 Z2074 57),Z3570,(R u114 Z925 114)⟩,⟨Z1215,Z2465,Z3874,Z1215⟩⟩,⟨⟨(R u65 Z118 65),Z1559,(R u57 Z2915 57),Z4053⟩,⟨Z622,(R Z1865 u108 108),Z3306,Z4156⟩,⟨(R Z1014 u28 28),(R u44 Z2232 44),Z3644,(R Z1014 u28 28)⟩,⟨Z1305,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3918 u76 76),Z1305⟩⟩,⟨⟨(R Z188 u76 76),Z1587,(R u123 (R u121 Z3026 121) 123),Z4075⟩,⟨Z772,(R u101 Z1936 101),Z3341,Z772⟩,⟨(R u21 Z1078 21),Z2335,Z3746,(R u21 Z1078 21)⟩,⟨(R Z1367 u59 59),Z2679,(R Z3935 u76 76),(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1654,(R u57 Z3112 57),(R Z4103 u106 106)⟩,⟨Z813,Z2027,Z3510,Z813⟩,⟨(R u85 Z1156 85),Z2382,Z3829,(R u85 Z1156 85)⟩,⟨Z1504,(R u101 (R u85 Z2742 85) 101),(R Z3970 u106 106),Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1513,(R u114 Z2790 114),Z3986⟩,⟨Z462,(R u37 (R u1 Z1666 1) 37),(R Z3180 u64 64),Z4113⟩,⟨(R u21 (R u1 Z836 1) 21),Z2046,Z3521,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1189,Z2404,Z3854,Z1189⟩⟩,⟨⟨(R u65 Z62 65),Z1539,(R Z2880 u64 64),Z4022⟩,⟨Z538,Z1796,(R (R Z3236 u59 59) u64 64),Z4131⟩,⟨Z943,(R u44 Z2175 44),Z3578,Z943⟩,⟨Z1223,Z2485,Z3881,Z1223⟩⟩,⟨⟨Z151,Z1566,(R u57 Z2925 57),Z4059⟩,⟨(R Z665 u69 69),(R u37 (R Z1888 u5 5) 37),Z3312,Z4167⟩,⟨Z1037,(R u44 Z2238 44),Z3661,Z1037⟩,⟨(R Z1314 u28 28),(R Z2618 u59 59),(R Z3923 u76 76),(R Z1314 u28 28)⟩⟩,⟨⟨Z288,(R Z1627 u28 28),(R u123 (R u121 Z3039 121) 123),(R Z4082 u106 106)⟩,⟨Z780,(R u37 Z1960 37),Z3437,Z780⟩,⟨(R u85 Z1107 85),Z2348,Z3763,(R u85 Z1107 85)⟩,⟨Z1435,(R u114 Z2688 114),Z3940,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1518,(R u114 Z2797 114),(R Z3995 u106 106)⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),(R Z3184 u64 64),(R Z4118 u106 106)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2051,Z3540,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1197,Z2413,Z3861,Z1197⟩⟩,⟨⟨(R u65 Z71 65),Z1544,(R Z2885 u64 64),Z4031⟩,⟨(R Z559 u76 76),Z1817,Z3298,Z4138⟩,⟨Z956,(R (R Z2218 u105 105) u108 108),Z3614,Z956⟩,⟨Z1228,(R u114 Z2579 114),Z3885,Z1228⟩⟩,⟨⟨Z158,Z1573,(R (R u57 Z2929 57) u59 59),Z4066⟩,⟨Z694,(R u101 Z1894 101),Z3322,Z694⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2276,Z3670,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2653,(R Z3927 u76 76),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1631 u28 28) u64 64),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4090⟩,⟨Z788,(R u101 Z1986 101),Z3465,Z788⟩,⟨(R u21 Z1130 21),Z2358,Z3787,(R u21 Z1130 21)⟩,⟨(R Z1444 u76 76),Z2692,Z3951,(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1527,Z2814,Z4000⟩,⟨Z491,(R u114 Z1750 114),(R (R Z3206 u122 122) u125 125),(R Z4122 u106 106)⟩,⟨(R Z906 u50 50),Z2057,Z3566,(R Z906 u50 50)⟩,⟨Z1202,Z2417,Z3866,Z1202⟩⟩,⟨⟨(R u1 Z104 1),Z1553,Z2909,Z4046⟩,⟨(R Z586 u28 28),Z1847,Z3303,Z4153⟩,⟨(R Z1010 u28 28),(R u44 Z2227 44),Z3619,(R Z1010 u28 28)⟩,⟨(R u57 Z1248 57),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R Z3907 u106 106),(R u57 Z1248 57)⟩⟩,⟨⟨Z180,Z1583,(R u57 Z2952 57),Z4070⟩,⟨Z724,(R u37 Z1907 37),Z3328,Z724⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3719,(R u85 Z1066 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2657,(R Z3931 u76 76),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z403,Z1644,(R (R Z3104 u108 108) u122 122),Z4098⟩,⟨Z806,(R u101 Z1998 101),Z3500,Z806⟩,⟨(R u21 Z1142 21),Z2370,Z3817,(R u21 Z1142 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2719 21) 37),Z3964,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,Z2842,Z4011⟩,⟨Z518,Z1773,Z3231,Z4127⟩,⟨(R u114 Z929 114),Z2086,Z3572,(R u114 Z929 114)⟩,⟨Z1217,Z2475,Z3875,Z1217⟩⟩,⟨⟨(R u65 Z130 65),Z1560,(R u57 Z2916 57),(R Z4054 u106 106)⟩,⟨Z645,(R Z1866 u108 108),Z3307,Z4157⟩,⟨(R Z1015 u28 28),(R u44 Z2233 44),Z3645,(R Z1015 u28 28)⟩,⟨(R Z1309 u28 28),Z2594,(R Z3919 u76 76),(R Z1309 u28 28)⟩⟩,⟨⟨(R Z189 u76 76),Z1588,(R u123 (R u121 Z3027 121) 123),Z4076⟩,⟨Z773,(R u101 Z1937 101),Z3395,Z773⟩,⟨(R u21 Z1080 21),Z2339,Z3752,(R u21 Z1080 21)⟩,⟨Z1427,(R u114 Z2684 114),(R Z3936 u76 76),Z1427⟩⟩,⟨⟨Z429,Z1655,(R u57 Z3117 57),Z4104⟩,⟨Z818,Z2042,Z3512,Z818⟩,⟨(R u85 Z1159 85),Z2392,Z3830,(R u85 Z1159 85)⟩,⟨Z1506,Z2753,Z3971,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1515,(R u114 Z2791 114),Z3988⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R Z3181 u64 64),(R Z4114 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2048,Z3522,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1190,Z2409,Z3858,Z1190⟩⟩,⟨⟨(R u65 Z63 65),Z1540,(R Z2881 u64 64),(R Z4023 u106 106)⟩,⟨Z551,Z1799,(R Z3237 u59 59),Z4132⟩,⟨Z944,(R u44 Z2177 44),Z3579,Z944⟩,⟨Z1225,(R Z2486 u108 108),Z3882,Z1225⟩⟩,⟨⟨Z152,Z1569,(R u57 Z2926 57),Z4061⟩,⟨Z671,(R u101 Z1889 101),Z3317,Z671⟩,⟨Z1038,(R u44 Z2239 44),Z3663,Z1038⟩,⟨Z1325,(R Z2619 u59 59),(R Z3924 u76 76),Z1325⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1628 u28 28) u64 64),(R u123 (R u121 Z3040 121) 123),Z4083⟩,⟨Z782,(R u37 Z1969 37),Z3439,Z782⟩,⟨(R u85 Z1109 85),Z2349,Z3774,(R u85 Z1109 85)⟩,⟨Z1438,(R u114 Z2689 114),Z3942,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1519,Z2803,(R Z3996 u106 106)⟩,⟨Z475,(R u101 (R u65 Z1698 65) 101),Z3200,(R Z4119 u106 106)⟩,⟨Z883,Z2052,Z3545,Z883⟩,⟨Z1199,Z2414,Z3862,Z1199⟩⟩,⟨⟨(R u1 Z92 1),Z1545,Z2897,(R Z4039 u106 106)⟩,⟨Z566,Z1818,Z3300,Z4148⟩,⟨Z957,(R u44 Z2224 44),Z3615,Z957⟩,⟨(R u57 Z1239 57),(R u114 Z2580 114),Z3886,(R u57 Z1239 57)⟩⟩,⟨⟨Z161,Z1574,(R u57 Z2947 57),Z4067⟩,⟨Z697,(R u101 Z1895 101),Z3325,Z697⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3701,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2654,(R Z3928 u76 76),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z378,(R (R Z1632 u28 28) u64 64),(R u123 Z3083 123),Z4095⟩,⟨Z789,(R u101 Z1995 101),Z3488,Z789⟩,⟨(R u21 Z1131 21),Z2359,Z3789,(R u21 Z1131 21)⟩,⟨(R Z1445 u76 76),Z2693,Z3954,(R Z1445 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1529,Z2815,Z4004⟩,⟨Z502,(R u114 Z1754 114),(R (R Z3207 u122 122) u125 125),(R Z4123 u106 106)⟩,⟨(R Z908 u50 50),Z2060,Z3568,(R Z908 u50 50)⟩,⟨Z1205,Z2421,Z3868,Z1205⟩⟩,⟨⟨(R u65 Z116 65),Z1554,Z2910,Z4047⟩,⟨Z618,Z1848,Z3304,Z4154⟩,⟨(R Z1011 u28 28),(R u44 Z2230 44),Z3620,(R Z1011 u28 28)⟩,⟨(R u57 Z1251 57),(R u114 (R Z2590 u113 113) 114),Z3908,(R u57 Z1251 57)⟩⟩,⟨⟨Z183,Z1584,(R u57 Z2953 57),Z4072⟩,⟨Z747,(R u37 Z1913 37),Z3331,Z747⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2325 u105 105) u125 125),Z3722,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2665,(R Z3933 u76 76),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z404,Z1649,(R u57 Z3106 57),Z4100⟩,⟨Z807,Z2011,Z3501,Z807⟩,⟨(R u21 Z1143 21),Z2371,Z3823,(R u21 Z1143 21)⟩,⟨Z1500,(R u37 (R u21 Z2720 21) 37),Z3965,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1536,Z2858,Z4012⟩,⟨Z520,Z1775,(R (R Z3232 u59 59) u64 64),Z4128⟩,⟨Z930,(R u44 Z2130 44),Z3574,Z930⟩,⟨Z1218,(R Z2482 u108 108),Z3876,Z1218⟩⟩,⟨⟨Z141,Z1561,(R u57 Z2918 57),Z4055⟩,⟨Z648,(R Z1869 u108 108),Z3308,Z4162⟩,⟨Z1026,(R u44 Z2235 44),Z3649,Z1026⟩,⟨(R Z1310 u28 28),Z2613,(R Z3920 u76 76),(R Z1310 u28 28)⟩⟩,⟨⟨Z261,Z1602,(R u123 (R u121 Z3028 121) 123),Z4078⟩,⟨Z777,(R u101 Z1939 101),Z3403,Z777⟩,⟨(R u21 Z1083 21),Z2345,Z3753,(R u21 Z1083 21)⟩,⟨Z1429,(R u114 Z2685 114),(R Z3937 u76 76),Z1429⟩⟩,⟨⟨(R u65 Z443 65),Z1656,(R u57 Z3118 57),Z4107⟩,⟨Z819,Z2043,Z3515,Z819⟩,⟨(R u85 Z1168 85),Z2398,Z3832,(R u85 Z1168 85)⟩,⟨Z1507,Z2767,Z3974,Z1507⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
