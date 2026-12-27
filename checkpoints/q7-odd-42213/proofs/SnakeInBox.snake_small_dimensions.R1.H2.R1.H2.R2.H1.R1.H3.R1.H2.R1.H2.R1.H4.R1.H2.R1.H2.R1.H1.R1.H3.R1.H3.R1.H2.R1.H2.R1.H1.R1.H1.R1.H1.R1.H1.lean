import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (lf 106113677861009) (lf 106115489988768) (lf 15906709701)) (node (node (lf 7379454317793767399558) (lf 117658213859356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 483375) (lf 7315497029) (lf 111830139851395718072385586)) (node (node (lf 117108525670533) (lf 136353804124246) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 990909030104334484) (lf 991329)) (node (lf 32437673631771) (lf 16845889723) (lf 16846119067) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 11611185285) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 927828394321764486) (lf 100066832859176) (lf 927828394321764486) (lf 927828394321764486)) (lf 11611185293) (lf 5302181903) (lf 8389566517)) (node (lf 47830433718279) (lf 99517749035156) (lf 9076798002144061472918) (lf 3547567)) (node (lf 51129505521685) (lf 106115557187765) (lf 139103053766869) (lf 3244349))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 963883583378350214) (lf 15638257865)) (node (node (lf 82814444134824463330082835) (lf 1474612) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040468655) (lf 123709085556937) (lf 113643491687329514818043960)) (node (lf 118209782161559) (lf 1107986125593821334) (lf 66526426865689) (lf 3408153)) (node (lf 8191210140627843104918) (lf 9298023808194401632412) (lf 52232909938719) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582308) (lf 8560262142083443769540) (lf 7449927759)) (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (lf 3288670225) (lf 981902380739747986) (lf 68727731888189)) (node (lf 84628054144109948558278664) (lf 66524279119913) (lf 136903762026697) (lf 3309861)) (node (lf 87046201075363972919820312) (lf 105015642808479) (lf 6510338081) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 7084274890716363292816) (lf 46734412128261) (lf 129757943185604)) (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12483674284) (lf 14832771277) (lf 2023603)) (node (node (lf 7822122132367603810436) (lf 1835104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 103367511432038939215151174) (lf 3162371)) (node (lf 102815008792731) (lf 1548349) (lf 68725718605909) (lf 3309875))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 56629748359175) (lf 9076870068535266164902)) (node (node (lf 82209907356971112272592904) (lf 126455112319016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906218125) (lf 16040730831) (lf 8121147479)) (node (lf 47830836371463) (lf 30239992635415) (lf 48934106603593) (lf 3178765)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 123709890928797) (lf 3244351))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 1646665) (lf 128108608430249)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 1008921229322158224) (lf 136905708339416)) (node (lf 100615985488007) (lf 31339772813353) (lf 123709622509781) (lf 3522841)) (node (lf 18144022470673) (lf 35738356211743) (lf 123710025195679) (lf 3490121))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 89464347826477860678565896) (lf 8560262142083443753096) (lf 16040706222)) (node (node (lf 83417800140907063963435012) (lf 123158724870216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 102762974726248130400632900) (lf 139105067180221)) (node (lf 84628054252200188107194376) (lf 66524816023577) (lf 123709622395033) (lf 3227943)) (node (lf 123705863954589) (lf 4362575921) (lf 123710025212065) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (lf 1315075283132653572) (lf 14295834821) (lf 1892455)) (node (node (lf 918828892453732493) (lf 105563719991326) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094009381) (lf 13758931085) (lf 1859795)) (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 103367511432038939215052822) (lf 3252619)) (node (lf 837756402579759250) (lf 35738221977645) (lf 53332555767837) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 118211393167559) (lf 7047274569)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 13893165199) (lf 7986667575)) (node (lf 84023517546408279781031942) (lf 93696104703966975552176150) (lf 66526963769431) (lf 3457297)) (node (lf 103914654638229) (lf 106115557073053) (lf 121510330736797) (lf 3522881))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 819750800968704134) (lf 99135754527527676485877828) (lf 136904835670185)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 6107603027) (lf 8255135803)) (node (lf 6715326495144419672198) (lf 35737953558553) (lf 123709622509769) (lf 3440925)) (node (lf 53328528793625) (lf 11732417495893935505438) (lf 122610245099679) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 138548666662936) (lf 110512261111943) (lf 110512261111943)) (lf 128104984289417) (lf 181425459019852) (lf 958547)) (node (node (lf 117110136283283) (lf 1638472) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 102762974726248130400518164) (lf 139104999932092)) (node (lf 119307280490633) (lf 8254890043) (lf 9150562459341049888920) (lf 3375401)) (node (lf 106113677910161) (lf 106115691421873) (lf 1013431976714764496) (lf 3277149)))) (node (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (lf 11611218085) (lf 13758931077) (lf 108203214782563847118798886)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 5436465223) (lf 8389599349)) (node (lf 17044108140551) (lf 99517816152213) (lf 9076798002144061571270) (lf 3350935)) (node (lf 981886983952621714) (lf 68723570810925) (lf 105181121531399715726917660) (lf 3473719))) (node (node (node (lf 1543577607) (lf 3342715) (lf 1543577607) (lf 1543577607)) (lf 10846928735012546469894) (lf 127008023109831) (lf 8121032745)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 6510223433) (lf 16577781975)) (node (lf 87421443301511) (lf 105015642742935) (lf 66526426882073) (lf 3178773)) (node (lf 52231030448159) (lf 139100905971885) (lf 1826911) (lf 3293509))) (node (node (node (lf 22541666164743) (lf 85772107743256) (lf 22541666164743) (lf 22541666164743)) (lf 22542605918217) (lf 114912455614661) (lf 16980484269)) (node (node (lf 46732801122323) (lf 117660629778496) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 14698586323) (lf 138555311210682)) (node (lf 1253401) (lf 35737953542185) (lf 136903762043033) (lf 3244321)) (node (lf 53328528777241) (lf 106115691372719) (lf 1843297) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957384) (lf 14631420108) (lf 1007715)) (node (node (lf 99516071190661) (lf 136353669906516) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 121510330671253) (lf 8389599297)) (node (lf 972861642219094152) (lf 12819341499) (lf 8255168603) (lf 3522857)) (node (lf 123705863938201) (lf 106115624304816) (lf 1013430876934635680) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (lf 123705863905425) (lf 1613893) (lf 15906709669)) (node (node (lf 7379454317793767399556) (lf 123155772080156) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 163831125229612) (lf 5167947789) (lf 2056439)) (node (node (lf 117110136348821) (lf 1753174) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 990910679573102740) (lf 991297)) (node (lf 50029859676187) (lf 12550824091) (lf 9224371956933029675162) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (lf 12148056197) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 927837190414786694) (lf 105564391079976) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 7449862223) (lf 7852433461)) (node (lf 47832447000599) (lf 846776247694688404) (lf 9076798001593970114710) (lf 3383707)) (node (lf 51131384602653) (lf 106115557187741) (lf 139103053766813) (lf 3277117))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 1035941177416278150) (lf 15638257833)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 123709085556881) (lf 136905708339416)) (node (lf 100615985488019) (lf 1107989974220062870) (lf 66526963769417) (lf 3424537)) (node (lf 8191210140627843072142) (lf 1564735) (lf 52232641437727) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 89464347790445215167578120) (lf 7969930299079227113608) (lf 7449927727)) (node (node (lf 46731190509573) (lf 1572928) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783081) (lf 1744981) (lf 8389369917)) (node (lf 84628054252200188107210772) (lf 66524279119897) (lf 119311307448473) (lf 3326245)) (node (lf 87046201075363972919820304) (lf 864796144299262110) (lf 6510321697) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 1459208065542299652) (lf 129757943185572)) (node (node (lf 9887797121271134789636) (lf 1277980) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 15906513101) (lf 2056419)) (node (node (lf 7822230220957885309074) (lf 136354877866086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 33538661720085) (lf 103366625961301253300994070) (lf 3187075)) (node (lf 120407194820755) (lf 35738222026805) (lf 51133398294557) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (lf 25841275035655) (lf 56630687948871) (lf 9076870067985174806694)) (node (node (lf 82209907429028706310520840) (lf 136350717116456) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8707709976289488437388) (lf 14027448463) (lf 8121147447)) (node (lf 47832447049751) (lf 93694038668630720082395158) (lf 66526426882133) (lf 3244301)) (node (lf 85837127663781805736230924) (lf 106115557138605) (lf 139103322218701) (lf 3277119))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 44535120453701) (lf 16712016073)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 1008921229187940496) (lf 16712007896)) (node (lf 118208171532423) (lf 31339772813337) (lf 119311441764553) (lf 3244315)) (node (lf 35736342749213) (lf 34638576148511) (lf 123710025162959) (lf 3539273))) (node (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824421) (lf 647245) (lf 909421)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 102762089264516544363790356) (lf 139104127525053)) (node (lf 84122774184073) (lf 66524279021593) (lf 136904298930329) (lf 3260711)) (node (lf 88521357598865) (lf 4362575905) (lf 123710025179297) (lf 3539287)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (lf 1315079681447600132) (lf 117111478853765) (lf 57731273252903)) (node (node (lf 918828892453707908) (lf 109961766567966) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020201997) (lf 15906611405) (lf 1859763)) (node (node (lf 17044108140563) (lf 2064508) (lf 17044108140563) (lf 17044108140563)) (lf 93091568007182266614972436) (lf 103367511432038389123694614) (lf 3260675)) (node (lf 981871590655615122) (lf 35738221977629) (lf 68725718556749) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 113812943986823) (lf 7047274537)) (node (node (lf 7674566190327676371080) (lf 109963242962996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243495) (lf 16040845519) (lf 16712130791)) (node (lf 87421443301523) (lf 93696104730989123407757334) (lf 53332287348761) (lf 3522833)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487942) (lf 99135754527523827993837576) (lf 1117020816129196200)) (node (node (lf 15944596496403) (lf 1490998) (lf 15944596496403) (lf 15944596496403)) (lf 26941189333009) (lf 5704933395) (lf 1702428837122097210)) (node (lf 7895918115861830975622) (lf 31339772715033) (lf 136904298930391) (lf 3522845)) (node (lf 53328528793617) (lf 11732412989545260630046) (lf 122609976598687) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 1245208) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 1695949) (lf 958515)) (node (node (lf 86321931657349) (lf 117661971955796) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 121510330785941) (lf 139104060407996)) (node (lf 720660063086346376) (lf 4228341787) (lf 6376104027) (lf 3408169)) (node (lf 123705863954577) (lf 106115691421857) (lf 1013431976714764448) (lf 3342685)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 12148088997) (lf 14295801989) (lf 108203214755541699262988326)) (node (node (lf 96217938927759) (lf 136350046027806) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 6376005711) (lf 8121131093)) (node (lf 30238650343447) (lf 103915996881045) (lf 8191327264458147414166) (lf 3416479)) (node (lf 1286173) (lf 68723570810909) (lf 105181121517887267174711324) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 10847144912193109417990) (lf 118211393151111) (lf 7047028777)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 5436416017) (lf 16577781943)) (node (lf 100615985504407) (lf 855784546461073558) (lf 53332287332377) (lf 3211543)) (node (lf 86441664369572614550798350) (lf 139100905971869) (lf 53332690034775) (lf 3342661))) (node (node (node (lf 40133852209159) (lf 86871619387416) (lf 40133852209159) (lf 40133852209159)) (lf 31339370061863) (lf 128107132035271) (lf 15906480301)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 14295916691) (lf 2072701)) (node (lf 18143619768341) (lf 35737953542169) (lf 123709622493385) (lf 3178789)) (node (lf 35736342732817) (lf 106115691372703) (lf 6510338141) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 105563585773596) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915941000) (lf 5436448837) (lf 811091)) (node (node (lf 117108257235077) (lf 138552693194836) (lf 117108257235077) (lf 117108257235077)) (lf 11289668611578937106450) (lf 990910679573217476) (lf 1024097)) (node (lf 972865490711134344) (lf 12685107355) (lf 14967087323) (lf 3162411)) (node (lf 106113677893777) (lf 106115624304800) (lf 1859683) (lf 3375457))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (lf 123708011454617) (lf 46734412161093) (lf 15637979301)) (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 1433773) (lf 7315628109) (lf 2023651)) (node (node (lf 117110136283269) (lf 136354475212896) (lf 117110136283269) (lf 117110136283269)) (lf 12282388627) (lf 1761367) (lf 8120967233)) (node (lf 10404369013426501156891) (lf 16845856923) (lf 1810525) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (lf 810742502202318980) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 26939175837705) (lf 109962437656616) (lf 26939175837705) (lf 26939175837705)) (lf 12684992653) (lf 14027448519) (lf 2023543)) (node (lf 47830836371475) (lf 103366241058964) (lf 1777753) (lf 3178761)) (node (lf 51131384569869) (lf 139101174472891) (lf 123709890928845) (lf 3162431))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 1035945575462789254) (lf 136904835915977)) (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (lf 11745419407) (lf 123709085524113) (lf 16712122600)) (node (lf 118208171532435) (lf 9076653868811560468630) (lf 53332287234073) (lf 3473689)) (node (lf 1318945) (lf 35738356244535) (lf 12913153249393756454942) (lf 3408201))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 89464347826474012186542088) (lf 8560262138234951729288) (lf 1648378493358686254)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783057) (lf 51132995625029) (lf 114852565098911132447113276)) (node (lf 84628054252196339615170568) (lf 35737953443865) (lf 136903762026649) (lf 3162407)) (node (lf 88521357631641) (lf 1581121) (lf 106389051217826615441096736) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 117111747322053) (lf 127558517031076)) (node (node (lf 112711552835717) (lf 98966650126366) (lf 112711552835717) (lf 112711552835717)) (lf 3288703013) (lf 14832738501) (lf 2056403)) (node (node (lf 7822230220957683957892) (lf 1884262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93089501971846011145191444) (lf 103367511432038939215151126) (lf 3195139)) (node (lf 120409073901723) (lf 33539064504349) (lf 53332555767885) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 56630687883271) (lf 1908841)) (node (node (lf 82209907429036952849072140) (lf 1376296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1433647) (lf 14966972615) (lf 7986798679)) (node (lf 47832446984199) (lf 93696104730989123407855654) (lf 48934106603545) (lf 3211535)) (node (lf 88521223397525) (lf 106115557138589) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 40136939708425) (lf 16712016041)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715618958) (lf 1728595) (lf 8389615707)) (node (lf 118209782210711) (lf 66524279136309) (lf 136903762043093) (lf 3326235)) (node (lf 18144022437905) (lf 34638307647519) (lf 123710025162911) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289447) (lf 745549) (lf 13577299093589848621104)) (node (node (lf 117108257235091) (lf 136352864600136) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 102762974726248130400632852) (lf 139105000063196)) (node (lf 119307280507029) (lf 4228358203) (lf 136903761928345) (lf 3309863)) (node (lf 106113677910169) (lf 4362477601) (lf 123709890961617) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 13490495621) (lf 61029808365639)) (node (node (lf 9961593105864873598982) (lf 117658348077086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315234853) (lf 8707854109071898083468) (lf 1728691)) (node (lf 30238247673875) (lf 93091568025198314593222676) (lf 122610110881943) (lf 3293443)) (node (lf 981886983952629915) (lf 68723839311925) (lf 51132995575837) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3277179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 7674638256168252850316) (lf 116560312827956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3154436111) (lf 14966972559) (lf 16712130775)) (node (lf 100615582834835) (lf 93696104730988573316399126) (lf 66526426882121) (lf 3358995)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035927981531652230) (lf 99135754527527676485877768) (lf 1639378441399271468)) (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (lf 3288719401) (lf 5839151123) (lf 16980599003)) (node (lf 7896026205551489900690) (lf 66524279136297) (lf 123709622509721) (lf 3522847)) (node (lf 18143888220177) (lf 106115691405495) (lf 1008928926708908190) (lf 3293515))) (node (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957412) (lf 1794253) (lf 974931)) (node (node (lf 99516339658901) (lf 123159530176596) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 121510599237781) (lf 1024121)) (node (lf 7969714099905612644488) (lf 8254906427) (lf 8255152219) (lf 3457321)) (node (lf 123708011454623) (lf 106115557105825) (lf 1013431976714698912) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 11342749829) (lf 954875284611965060) (lf 108203214782563847118569510)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 6375989319) (lf 8121131061)) (node (lf 47830836387863) (lf 103366241173668) (lf 9076798002144061571222) (lf 3482023)) (node (lf 51129237069845) (lf 95509714830349899919687708) (lf 123709890978005) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 127007486173319) (lf 66527500509225)) (node (node (lf 3422740499) (lf 136351522422836) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 123709085573321) (lf 16577650871)) (node (lf 100615582834823) (lf 1107989974220161190) (lf 66526426865737) (lf 3277079)) (node (lf 88521357615255) (lf 139100905906333) (lf 53332690001999) (lf 3162439))) (node (node (node (lf 40134925950983) (lf 92369177608216) (lf 40134925950983) (lf 40134925950983)) (lf 26940786647049) (lf 114912455614601) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 14698602707) (lf 8389615709)) (node (lf 13745439023113) (lf 66524816023605) (lf 136904298930389) (lf 3227941)) (node (lf 53328528744465) (lf 106115691307167) (lf 53332690051105) (lf 3473749))) (node (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 6241787981) (lf 811059)) (node (node (lf 117110136316053) (lf 1736788) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 990910679573217428) (lf 1024065)) (node (lf 972865490711117960) (lf 16845873339) (lf 16846135515) (lf 3195179)) (node (lf 123705863938193) (lf 869299194305052832) (lf 23757373539) (lf 3490145))))) (node (node (node (node (node (lf 141838207991812) (lf 3309923) (lf 141838207991812) (lf 141838207991812)) (lf 123708011454609) (lf 46734143692805) (lf 15906414757)) (node (node (lf 42333143965709) (lf 136349911810076) (lf 42333143965709) (lf 42333143965709)) (lf 1532079) (lf 14027432133) (lf 2023635)) (node (node (lf 6641530511650192507012) (lf 138553498501216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 52232641372183) (lf 794689)) (node (lf 10404369013426501148690) (lf 9224227824150620029082) (lf 53332555817045) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 47833655336967) (lf 9076843046387410583718)) (node (node (lf 82208726765350394861289480) (lf 116559507521576) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906349229) (lf 14966989007) (lf 8121147495)) (node (lf 47832446984211) (lf 1499191) (lf 53332287348821) (lf 3326217)) (node (lf 85835946946058649289785356) (lf 139100906021045) (lf 139103322218709) (lf 3211583))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 1035945575865442438) (lf 136904835915945)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 941365585509941392) (lf 16712122584)) (node (lf 118209782145171) (lf 35737953558581) (lf 66526426767385) (lf 3490073)) (node (lf 18144022470681) (lf 35738356211759) (lf 123710025195735) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 89464347826477860678582280) (lf 8560262142083443769480) (lf 131407143362735)) (node (node (lf 46732801122309) (lf 117661166649416) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 51132995510293) (lf 139105067180253)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 136904298930377) (lf 3211559)) (node (lf 106113677910173) (lf 35738356260897) (lf 123710025212121) (lf 3473751)))) (node (node (node (node (lf 9798992004) (lf 3457383) (lf 9798992004) (lf 9798992004)) (lf 29139809902597) (lf 13758963909) (lf 129757540286628)) (node (node (lf 918828891648401540) (lf 100066161770526) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 15906480325) (lf 2056371)) (node (node (lf 7822230220957885309060) (lf 138555109113976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 93091568025198314593337380) (lf 103367511405016791359471638) (lf 3227907)) (node (lf 120409073868947) (lf 68723570860085) (lf 68725987057749) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3162491) (lf 11074183301) (lf 11074183301)) (lf 30239321546759) (lf 12027736546106405347334) (lf 8121032807)) (node (node (lf 82209907429036952849055752) (lf 100067638165556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719399) (lf 16040714439) (lf 7986798647)) (node (lf 84022336846697872777953286) (lf 93696104730989123407855638) (lf 53332287348809) (lf 3244303)) (node (lf 103914654638235) (lf 139101174472885) (lf 139103053717709) (lf 3375425))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 44535120453641) (lf 15638012073)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 5839167571) (lf 8389615675)) (node (lf 118209782145159) (lf 35737953558569) (lf 119311441764505) (lf 3391773)) (node (lf 35736342749209) (lf 11732417495893935570990) (lf 123710025097375) (lf 3195211))) (node (node (node (lf 110511187370119) (lf 136349643374616) (lf 110511187370119) (lf 110511187370119)) (lf 128104447385737) (lf 745551) (lf 974965)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 102762974708232082422267924) (lf 139105000063164)) (node (lf 119307817394325) (lf 4094124083) (lf 8265118743802991411352) (lf 3326247)) (node (lf 123705863954585) (lf 96716463925156082222497824) (lf 123709890961569) (lf 3244381)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 14295867589) (lf 108203214782563847118798918)) (node (node (lf 96216999387271) (lf 123155906297886) (lf 96216999387271) (lf 96216999387271)) (lf 90673421238059478307602444) (lf 1695823) (lf 1126035161941164210)) (node (lf 47830433718291) (lf 103915996995749) (lf 119311441649815) (lf 3326211)) (node (lf 981886983818403986) (lf 33538661785629) (lf 68725718556701) (lf 3408183))) (node (node (node (lf 1105927) (lf 3309947) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 118210990497927) (lf 8121032777)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 8781650092566125265038) (lf 16712130743)) (node (lf 118207768879251) (lf 105015642841239) (lf 48934106505241) (lf 3490067)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 9298167940976811278492) (lf 3260741))) (node (node (node (lf 1122313) (lf 1179664) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 99135754527527676485861384) (lf 16980484301)) (node (node (lf 29139004465171) (lf 116561118134336) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605737) (lf 14430150867) (lf 16980598971)) (node (lf 7896026205551422750854) (lf 66524279136281) (lf 136903762043081) (lf 3211553)) (node (lf 35736342732825) (lf 106115691405471) (lf 1004422578034032798) (lf 3342667))) (node (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (lf 1044928033423917192) (lf 1794255) (lf 974899)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 119311307415701) (lf 8389599329)) (node (lf 972865490711134356) (lf 3959840795) (lf 6376087635) (lf 3506473)) (node (lf 106113677893785) (lf 869299194305052832) (lf 1013431976446263456) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 12148121765) (lf 1630279) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 1294366) (lf 96217938911367) (lf 96217938911367)) (lf 12684992677) (lf 7449731143) (lf 8389566549)) (node (lf 30238247673863) (lf 103366241173652) (lf 9076770979996205891734) (lf 3514795)) (node (lf 51131384569883) (lf 95509714830349899919622172) (lf 139103322218715) (lf 3178813))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 127008023044231) (lf 16712016103)) (node (node (lf 5570224147) (lf 138550545711156) (lf 5570224147) (lf 5570224147)) (lf 11879702671) (lf 123709085573265) (lf 2039929)) (node (lf 118207768879239) (lf 1107989974220161174) (lf 48933972287513) (lf 3375385)) (node (lf 7010483411371519295630) (lf 7084401006900703232156) (lf 53332690001951) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 57728186064937) (lf 128106595131529) (lf 138554371571884)) (node (node (lf 46730922074117) (lf 136352327729216) (lf 46730922074117) (lf 46730922074117)) (lf 4362477609) (lf 14430134419) (lf 8389615677)) (node (lf 84626873552489231146975240) (lf 31339638497305) (lf 123709622493337) (lf 3260709)) (node (lf 53330676293657) (lf 105015911309471) (lf 6510338129) (lf 3490133))) (node (node (node (lf 7379454313395251101828) (lf 116558702215196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 483373) (lf 6241755205) (lf 679987)) (node (node (lf 99516339626117) (lf 123159664394326) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 972894631594852500) (lf 8389402689)) (node (lf 17044376608787) (lf 12819325083) (lf 14967070875) (lf 3244331)) (node (lf 123708011454621) (lf 106115624206496) (lf 1892579) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2456212852f0a11 0x245e21585bd0a11 0x3a48cc62f1199 0xd0a48dc06b00e6) (w 0xcfa19dc33b0d12 0x133c286434385fa 0x144433a850a923b 0x1cfc39187e30a17)) (q (w 0x16fc299851182ce 0x2486248808e923f 0x248e2df85330a15 0xbc435180e10621) (w 0x249e1d6831e924b 0xcc2494c8410fc5 0x203c3cd861b0cfa 0x1f9c3f4871d0e3e))) (q (q (w 0x109431a82310a16 0x21043ca471d8d62 0xcbc495c73f0e3f 0x384496c2f102c6) (w 0x20ee41e883a925f 0x24c6091852d02c5 0x3160d680c50321 0x14320d6c9290e7d)) (q (w 0xcba499c6770cfe 0x13b249ac12b05e2 0x3a49bc4cf0a52 0x3a49cc0eb01f2) (w 0x24f6099893b8272 0x1ac4294812b0a1d 0x1a1c290493f899e 0x172c218851b8a36)))) (q (q (q (w 0x250606d83108a43 0x1daa491c11d1245 0x1a0c376476b902e 0x23840fa889c9287) (w 0x7bc0bd4945920e 0xf5c1ee8288928f 0x25260f6817a87af 0x252e2b6856b11d1)) (q (w 0x252c482856911d9 0x21942b3886a9297 0x1d3a4a5c94b10de 0x21043ec474f907a) (w 0x7d446f47e38fc6 0x244a4a6c9051136 0x253e36386830dde 0x254610281ed112d))) (q (q (w 0x1a06391881f0d01 0x1b0a40fc6510d95 0x20743f349538c8a 0x1c7c3c54955901e) (w 0x256641e87da92af 0xc4a4adc64f0c11 0x1ffc3fe495d869a 0x1c6c3c683128ffb)) (q (w 0x103620684fa8e37 0x257e46a856911b5 0x258647885691211 0x4ba4b1c4370a35) (w 0x1c7c3d7473b8e76 0x2596344831e8f5f 0x25724b3c2e70511 0x19cc186495d85e2))))) (q (q (q (q (w 0x1ad4481430d862a 0x230407e88fc862b 0x25ae10d831c92d3 0x11c43c187f70fa9) (w 0x1ad4363496d8506 0x25c635b86c692df 0x25ce0788301063d 0x1bc24bac0f1001d)) (q (w 0x19c42784977875e 0x1c643c244eb89d6 0x20f441244f18506 0x90c19d47858f1a) (w 0xeec378424387b6 0x25ee36b828892f3 0x1e324bec2990511 0x1ffc3c8497f907a))) (q (q (w 0xc4c4c1c7df1303 0x261e1dd831e930b 0x1f7a4c4c23d0675 0x81445847df8ffe) (w 0x81446c498b9172 0x7dc46d48ff91fe 0x12f423c498d83f2 0x26464ac8824931f)) (q (w 0x160a405c8411015 0x19fc27749938daa 0x1e0e3c18282932b 0x261a4cbc5ad12f1) (w 0x4d4007498785fa 0x234c4cdc13d1333 0x7dc1da8400933b 0x25d60828974933f)))) (q (q (q (w 0x18224d0c41109fd 0x20f43b949a38916 0x269e13089a58f1a 0x1832079c0f302f9) (w 0x158436449a98822 0x26b633f83109357 0x1c3a421c0651085 0x26be003877f1042)) (q (w 0x182430682a30cbd 0xe9c1dc82889363 0x26ce178830e874f 0x1f124dac2fd0641) (w 0xcb23edc7db107a 0x87c18e49b785e2 0xea41de82889373 0xef638c87168753))) (q (q (w 0xa2238bc301019d 0xc8418f83df053e 0x1fa238cc2fd0686 0x26f63cd89bb8ffe) (w 0x26fe38587b50815 0x261a4e0c4710f9a 0xc0c14440ef81de 0x2716105860c9387)) (q (w 0x13b24e3c6d50d2d 0x2726351859101ca 0x187c4e5c6b30d89 0x273e2a686c2939b) (w 0xcc249ac6b11269 0xbc428589d1937a 0x47448f49d38246 0x27563ff87c8923f)))))) (q (q (q (q (q (w 0x275e13384550eee 0x1d2237fc6ff11c5 0x27660b487498e42 0x10041ff83b107ad) (w 0x37443b49db83ce 0x1c44387800693bb 0xb0c15d83f88e1f 0xc4c33f84ec8e23)) (q (w 0xb0c15d83fc93bf 0x92c4e1833e93c3 0x279617e831c93c7 0x99c3bcc7210ef1) (w 0x1e76390879c93cf 0x1152120c2410511 0x19c4f4c4b90c76 0xd2c178831293d7))) (q (q (w 0x1c843c949ed81c2 0x1e4e4d782828e43 0xa0a4d7c21f13c9 0x1f44238477f8efe) (w 0x27be1d082888fa3 0x1d0240dc81d1035 0x21f23c6c78d107a 0xbc18f49f181ba)) (q (w 0x27d614f831e93e7 0x27de1ad8351115d 0x27dc461834b1161 0x1a8c070831293ef) (w 0x1f1e40e87c693f3 0x3844ee49fb8e8a 0x27f64fd816893bb 0x21224ffc2ef0645)))) (q (q (q (w 0x27a2424c06700c6 0x182a4fec06713fa 0x25643a04a018cb2 0x1c2c38480069407) (w 0x2816494878a8e17 0x1d14503c81d0ee9 0x1c4df87089413 0x24c40d6850e8e13)) (q (w 0x26fe26786b10246 0x58a505c9d10a1d 0x2282506c4ed1406 0x228a507c8c306ca) (w 0x228e507835106a6 0xcaa48fc1d1123d 0x223a195c3330cee 0x1c1c4714333823a))) (q (q (w 0x28463c68312941f 0x1d6a509c2f10661 0x1ac44e94a159062 0x285e013800e93a7) (w 0x3a50cc41b0c19 0xdf41e04a1b8066 0x1e5419843c1854e 0x260418847238e46)) (q (w 0x19be33787958e8e 0x140a4c0c9fb02cd 0x104427d4a1d8836 0x28862b686c2943f) (w 0x5da505c6b11415 0x135c28e4a2381a2 0xe141c18696944b 0x28e16280a28707))))) (q (q (q (q (w 0x143a1c2c07d02f9 0xcd63588335137a 0xc824f7c3ab13dd 0xd2c4e94a278446) (w 0x28a62b586c893a7 0x18ec1338a0902d1 0x14b44df4a2b80ce 0x18ec0338266937f)) (q (w 0x28be32586ca945b 0xd7c4604a318ace 0x27bc4d782889467 0x28de1ea83d9146b) (w 0x28cc17e833d11c6 0xb944f74a398d6e 0x24da51dc3ff07f6 0x28fe06e8a3d8b2e))) (q (q (w 0x290637786030639 0x1b2c36386830d12 0x25be2a9896e9487 0x1bbc34782990639) (w 0x87c1eb4a45853a 0x234a523c31d07f6 0x279251cc3531472 0x13b24f9c2fd13e6)) (q (w 0x60c4b64a498b2e 0x87c14441838302 0x2442525c3d507b2 0x28e651c8a4d86d6) (w 0x1b1a527ca370679 0x17fc3134a518aba 0x552529c6b30c7e 0x5564da83210602)))) (q (q (q (w 0x293a3edc7db08ad 0x172c28c4a4f85fa 0x22de4b788b694ab 0x37440e874502c1) (w 0x98c4408775038e 0x55418f820b075a 0x56444a81530186 0xaec4f74a578222)) (q (w 0x7d41ff83fb14b3 0x89c027833914ae 0x1b14316852505fa 0x239c033855d11e6) (w 0x25bc35b86c70ace 0x28d61ea8a3494af 0x295c52dc3430586 0x25bc46c4a578d6e))) (q (q (w 0x28e41af88b714ae 0x2976111800e916f 0x924161833f028e 0xbf4190831f13de) (w 0x28543bd4a5f8d7a 0x60414982830426 0x1ddc0d581a904c6 0x1d1c41387ff0ea2)) (q (w 0x18d429f81610e86 0x14620c0c1c700ce 0x11e43a1c4dd0b8e 0x154423184bd0982) (w 0x53444d818111da 0x165c19f890b0222 0x243c15682c30496 0x221c1c483af13de))))))) (q (q (q (q (q (q (w 0x8c01888f913ca 0x44082802f01fe 0x34435e82fd044e 0x296a0c0c8bd14be) (w 0x51c00747518d7a 0x6043a8804f0eef 0x17ac28f4181917a 0x60448045eb8a46)) (q (w 0xdac1af88b711be 0x7d41fd41819472 0x24743f184ec8ea3 0x19c030884e904f) (w 0x23f434f8a3e916f 0x1f7447889131116 0x22dc1318775103a 0x54c06181550416))) (q (q (w 0xebc1d681f5040e 0xb0c38883ff067e 0x141411381590576 0x1574362862d05fa) (w 0x55635b86c70ace 0x95c0aa863f04a5 0xd0a0aac6b70d8a 0x5540278249146a)) (q (w 0x1ffc40841558d6e 0x285631f86c48493 0xec61d183b10511 0x28ca51fc6b71429) (w 0x60452688e302aa 0x9243e441819472 0x1f263598a148493 0x6061a9818111a5)))) (q (q (q (w 0x295a50ac6b7149d 0x28cc4888a1502aa 0x27ec0b0415586d6 0x55446949fb88aa) (w 0x14c1a0415586a6 0x12bc3344a1580a2 0x28e633d861a9467 0x1b1a526ca370675)) (q (w 0x17fc3114a4f8ace 0x1104257863f14af 0x22c417e8a150892 0xdac46f86b706be) (w 0x296e28282571146 0x23524a9c56712a5 0x237c35b895314b6 0x296e12b88a306d6))) (q (q (w 0x236431f85530d91 0x95c45186b714b6 0x1b1252dc36b11be 0x237c35b8a5b0c3e) (w 0x95c0aa88a306d6 0x159c2224a5b8302 0x285452d86c70aa6 0x22c445186b705fa)) (q (w 0xdac0c0815511be 0x5ea0aac25706be 0x1f8c2874181808e 0x1ab42128529126e) (w 0x15ac3634445899e 0x5f401283208fc7 0x7bc49e88a381f2 0x1ffc408861a94b7))))) (q (q (q (q (w 0x21ca3f4c7e90cfa 0xec2408c6cb0ad6 0x297e1ff840107b2 0x1b92530c1110889) (w 0x1fa419a466b8cd6 0x291a19ac6ad0a1e 0x1fa60fa83d70756 0x70c0df85c9032d)) (q (w 0x298e1ff80eb057e 0x16ac532c4c10bf1 0x29a61d78a4294cf 0x29ae27f86050641) (w 0x1094536c64b11e1 0x1ad40aa88111206 0x29c635b88d294df 0x29ce4608a691225))) (q (q (w 0x29ca407c81d101d 0x298c4f74a738ad6 0x1fa40bb83ad0742 0x1fa61028a5b148e) (w 0x13fc3f3893f11f9 0x192c302881d11e2 0x15c10582630eea 0x98e316817d0642)) (q (w 0x1a7c2cb844514d9 0x34407a89691116 0x1fa444f812b04c6 0x1a1c102856b1206) (w 0x230411886b50d12 0x29bc538834914e6 0x238c0aa88731022 0x1dd62e685f684c7)))) (q (q (q (w 0x2302079c07701e5 0x1b1a3f4c8d30692 0x554439856b04c6 0x204630284fe84c7) (w 0x1b2a131c2631219 0x8c0bb4a478c7e 0x3ac48d4a5b82f6 0x80e101817b02ee)) (q (w 0xf5c531c2bb07fd 0xf5a537c3ab13de 0x29c61fd840105d2 0xf5c172809b0599) (w 0x29c41d589ef14de 0x29ce347831e94df 0x208a131c7c904c5 0x32c50d4a759252))) (q (q (w 0x42250dc4fd0a06 0x29de37885a70b5a 0x147253cc3d50511 0x15245124a7b8bde) (w 0x29fe50a800e94fb 0x2a0635d80c30685 0x13b20aac15510e5 0x8141fd49919322)) (q (w 0x81452c83fe9507 0x285c27f4a599506 0x94250bc6950602 0x25f42004a83809e) (w 0xf544f7820513ca 0xb0c488835511a6 0x29741904a5994b2 0xcec09e816d026a)))))) (q (q (q (q (q (w 0x5b652c82fd146e 0xd5452cc6f511a1 0x2640594a859222 0x17b404982ed08f2) (w 0x5c449c86570b3e 0xc7c37786f101f2 0x291414482ff0702 0x23441d78401057a)) (q (w 0x25f20b8c2050dea 0x25f620085ed857a 0x2a1e18f832505fe 0xd540b883ad01ea) (w 0x2a120b8c20504ae 0x5c44884a85875e 0x2a2610283fe82e3 0x2962545c5b90385))) (q (q (w 0x8141fd8a8d875e 0x5b40b8891106aa 0x5c607e84fe82db 0x12c17684bf0165) (w 0x5ac49c84790126 0x16ac2cf82bd053a 0x1bbc20083fb150e 0x8141d789970de2)) (q (w 0x2cc10182ec8167 0xaf452282890702 0xfec543840101f2 0x81446880b3875e) (w 0xd54059890e8407 0x5b410282570406 0xc72059c3e504c6 0x12ec22b42038d26)))) (q (q (q (w 0xf941318910951f 0x2a4e34983209523 0x1a54ac48b0bf1 0x2140c143bd877a) (w 0x2160e481a90356 0x2a420c1c06508ad 0x2932059c0b30dea 0x24e44cd817b008e)) (q (w 0x266a0d4c20501f2 0x8140d481771146 0xf94131816d05fa 0xf6414440b38166) (w 0x6a61d083ab02db 0x8140e4c40107fe 0x215a131c0b3059e 0x246e48d893985c2))) (q (q (w 0x3c03982e110a5 0x2936022813712de 0x14a419ac4250669 0x23f448188f1099e) (w 0x24343258a9191a6 0x244436586c70d66 0xffc52681110786 0xb3c12f825b04c6)) (q (w 0x2936059820502fa 0x24c23c84bf0169 0x214c50d85a50b3a 0xb8416488a30642) (w 0xeb41ff89ef142e 0x11416784010756 0x29aa50bc20502fa 0x1b2c36386870d12))))) (q (q (q (q (w 0x285e0598a4d142e 0x24e454884c5016d 0x1acc4f7890d0592 0x5ac488896f0d8e) (w 0x97c0888a1701fa 0xf0c200826304b6 0x2cc167820507fe 0x5ec075891a82d7)) (q (w 0x2cc102816b02ee 0x15ac542840082d7 0x2cc167820502d6 0x2a34200416b84c6) (w 0x5ac1aa82cf040a 0xf8a059c0b304c6 0xb1c19e416b86f2 0xd0c161834084b7))) (q (q (w 0x1aec1a1425f85fa 0xd0c12f816a84c7 0xf8e4fa832082d7 0x238a48dc6f511c1) (w 0x27d6059891106ce 0x285e005800902ad 0x2cc471834f11a5 0x27d64fa86c70d6e)) (q (w 0x1ec250dc0f9144d 0xb140e147b18f66 0xcea162c3e10676 0x2cc4714a4d8576) (w 0x29ae2b589108167 0xc7c12f871902d5 0xd9c535416b85fa 0x2142059c9f50166)))) (q (q (q (w 0x81c49c436785c2 0xb3c4718a3707fe 0x23b20aac0b302aa 0xb8442747198a6e) (w 0x7d41eb83fe909f 0x21cc1a988d293eb 0xcf20aac0b302aa 0xd944394a6b809e)) (q (w 0x2922059c0b302aa 0x55634c852b099e 0x13f2542c56b12e1 0xd844604a8d8b4e) (w 0xe941444a978166 0x17fc3074a998766 0x1a8c0728a489537 0xf6452683fe953b))) (q (q (w 0x209e2678826949b 0x13fa54bca971221 0x3ec0be8a9f804e 0xf6c19d4aa18d0e) (w 0x2a5e5428a969547 0x2a623aac7b30ea9 0x2a5c3f44aa58592 0x2cc4604a978166)) (q (w 0x217c1b588bc8167 0xd841af886e954f 0xd7c4394aa7954e 0x183a059c0b3152e) (w 0xfea54bc6ed0d16 0x244a543c3af150e 0xc040ab4aa98dea 0xb44904aab85fa)))))))) (q (q (q (q (q (q (q (w 0x13602680a29243 0xd0a051c5510a41 0x1ad44e745218d6e 0x2ab635b86c4939f) (w 0x249a1e0c6e90781 0xd2c49246e981ea 0x249e34e895c924b 0x27b2121c1490485)) (q (w 0x1acc4a9495d8d46 0x2456356891492a7 0x27aa48bc6ad122d 0x1a7c52449eb8a8a) (w 0xee61dc8a4493db 0x29c24f1c6bb13c5 0xd2c4974a4583e2 0x29260f88a6e925f))) (q (q (w 0x1a38ac715000d 0x1c4c003470d8e1a 0x1c4e39a80c0800f 0xa0a060c7370181) (w 0x1df414147358ef6 0xa0e3c082828e6f 0xbea14bc787052d 0x1f3423842fb8f12)) (q (w 0x1df63e784708ef7 0x11c23c0c7d308e1 0x1f5c23847878faa 0x1e2640285fc88e3) (w 0x17f23e6c8090bf9 0x200c2fe47cf900e 0x1f4e41a86d28bfb 0x1b4a3eac8390da5)))) (q (q (q (w 0x20bc36947d7906e 0x1c4e42087128da7 0x1cc214bc83d052d 0x1ffc3a34731903a) (w 0x3063ff80c08e8f 0x1cca3a9c7b30ea5 0x20c43d247338f66 0x1d9641887648f4b)) (q (w 0x1cd23d9c8310f79 0x20c43bd47359062 0x17f641885fc8ef7 0x1c32369c8310da5) (w 0x20cc39b470d9066 0x1df6419877c8e6f 0x1da23aec8210eb9 0x20843e047699042))) (q (q (w 0x1e2641087888f7b 0x1eda3afc8170ebd 0x205c00347b7902e 0xa0e40b8282800f) (w 0x1ee23c0c8170f01 0x1fdc38a47b98fee 0x1e1e3fb87868e2b 0x1d323b1c7ad0ec5)) (q (w 0x1eb43b7474d8f5a 0x1c9e3d687268edf 0xfba3d6c9e30675 0x1ebe1e489350f5e) (w 0x1f0617a82f30f25 0x1fde1868311041e 0x1ffe1e4812b065d 0x914401c6bb0c4d))))) (q (q (q (q (w 0x201e3ce832e900b 0xc82404c7850621 0x1c3a40bc21b0602 0x143428584d5084e) (w 0xf261e488d289ab 0x2076354852b1239 0x1c4e17a817f0e25 0x1ebe1c983470f5d)) (q (w 0xfec17282e914f1 0xf641ff48218802 0x208454c82e5105f 0xaf416480b09063) (w 0x20ce017831c8593 0x20d60b48a0309d5 0x25fc4ac89950621 0x1bc414e897a906f))) (q (q (w 0x153436348398de6 0x8cc3c9483d8d6a 0xb941444841845a 0x1a3428f42e985d2) (w 0x2656174884c92f7 0x4c609880070e79 0x4544f1c2f9065d 0x29be11d8260822b)) (q (w 0x29c646983db113d 0x44e06a811302c5 0x24a53cc20b0645 0x8c430d44918922) (w 0x2ac62198462955f 0xfda559c22f0661 0x19c0b34ab587b6 0x7ec0f38846956f)))) (q (q (q (w 0x2aee08d832e9573 0x1eaa4b1c14b12c5 0x2af61b683d10506 0x1d8255fc3c307f9) (w 0x2b0e1098ac18e2a 0x2b160a2814b001d 0xff23bbc14f0eed 0xbf418f4ac787ae)) (q (w 0x27fe10589fe9593 0x5a2565c0410c35 0x2222566c05f01be 0x2b22567c3af075a) (w 0xfc5654ad1875e 0x2b4e33a86c09597 0x59c56ac7491059 0x7c45634ad78d82))) (q (q (w 0x2792563c857113e 0x34c2cd4ad9875e 0x1e0438787f101aa 0x1a3c37840d38fa2) (w 0xebc56dc3230b37 0x2b7e26b850095bb 0xd12570c06708a9 0x2fc2764ae38496)) (q (w 0x1af41a140bf81aa 0x1d14503826695cb 0x5a4504826895cf 0xb4416b878295d3) (w 0x1af43bb851c85a3 0x2bae26884e885af 0x2bb63a287c708ad 0x1792577c23104c9)))))) (q (q (q (q (q (w 0xf0c1fc4af18b0a 0x2bd6504826495e7 0x204a115c22b04cd 0x24ac19548138f3a) (w 0x153427e492b82ce 0x28240b34af789ae 0xb2c4f74af984ce 0x7c45228a491476)) (q (w 0x2bee21f851e9493 0x2aba57ec43108f1 0xb1c1284aaf8d5e 0x1182128c6270c42) (w 0x13fa163c467004e 0x20cc18f4aff81e2 0x1c1c37d88e09067 0x10dc0a7851a9603))) (q (q (w 0x2c1626f800e9607 0x27b244ac11b1129 0x8d41964b0781ba 0xcf211ac6af078e) (w 0x1a6c4134b09847a 0x18844e68622904f 0x6660648198939b 0x1b1a270c0cb09c1)) (q (w 0x24a2acc6b50ab2 0x2d605a80b70042 0x2c2e11381110675 0x28ba586c4bd0bed) (w 0x285c0864b0f8ad6 0x1dc07c817c942f 0x2c4e2f486f09623 0x5ec086800d00fd)))) (q (q (q (w 0x110a58aca5b02ee 0x147428f85cb0092 0x2c6655086c6962f 0x1bca58dc6590ddd) (w 0x1cc0be4b1d8cb2 0x2c7e037800e80e7 0x110a590c64b0d91 0x147c591c51d095a)) (q (w 0x5ea592c6b509be 0x4e603581eb0272 0x2c9e0bb804502f9 0x1832594ca930c19) (w 0x28e448a4b2b8d0a 0x2cb630385009473 0x294a597c6030ddd 0xb2c12d4b31883e))) (q (q (w 0x2cce26b851e84b7 0xbf435b8a6b0a41 0x2cd6027825294d7 0xe8e1d182e913b5) (w 0x2cde08b81210779 0x13563e8847109aa 0x13ea4aac9550c35 0x155c3644b3989ae)) (q (w 0xe8c52245578c96 0x26e61d589b88747 0x2cee0f882e907ed 0x17b259ec55b143d) (w 0xfec0e48b3f87aa 0x2cfe59f89e48393 0x10025a0c5a70de5 0x81c4184b439072))))) (q (q (q (q (w 0xede1db89ae9063 0x17c24d7c14f1665 0x13b25a2c5cb097a 0x143a2bbc5730aee) (w 0xdfc2f64b478246 0x208a5a4c40107f6 0xc427e4b4b8e3e 0x8142f94b4d89f6)) (q (w 0x2d460fc85f2969f 0x58a5a9c0db02c5 0x9da1a8c35103be 0x18b43624b558c9a) (w 0x2d660f785f296af 0xc425adc56b169d 0x104c2814b5d9306 0x86c19241018202))) (q (q (w 0x2d265a4832496bf 0xc425b0c20502ed 0xa8c1124b6381ca 0x2d9e1da86f296cb) (w 0x2d025b4c3b50de1 0x1faa5b5c5a7165a 0x12fc2fb4807900e 0x2dbe32686ca96db)) (q (w 0x2dc628e84ad0a3d 0x1bca5b9c1c5036d 0x2dde2d58b758cae 0x13fa5bcc5650d8d) (w 0x1b2a5bdc4fd091a 0x16145ac4b7d8ad6 0x1464028851c96b3 0x52c21d851a96ff)))) (q (q (q (w 0x2e06027851e8297 0x1bc25c1c63d0d81 0xecc3784b8586f6 0x2e165c28190970f) (w 0x2e26341868d16fd 0x258a54aca950de5 0xbc418845cd8b9a 0x2e2e207846292c7)) (q (w 0x2e3613a82c307fd 0x2e3e34d852b0d81 0x18325c8c4db1341 0x171c4c94b938bfe) (w 0x2e561028a869327 0x13ec5cbc68d0dd9 0x17da5ccc4870916 0x19343614b9b840a))) (q (q (w 0x2e7e153865e973b 0x5da2abc6b50aad 0x1a1c4d04ba181ea 0x2e9650181649747) (w 0x146c03784a708c5 0x3d40d94ba7827e 0x104459c4ba983ee 0x2eae11382669673)) (q (w 0x18225d6c4dd0a39 0x2d96348860d16ca 0x5ea5c8c0ed1721 0xd1209ec13d00de) (w 0x169c27d4baf8d7a 0x2ece12283409763 0x2de25dac0fd0641 0x1af45124bb78d6e))))))) (q (q (q (q (q (q (w 0x2ee635b86c8944b 0x15a45ddc07d02f5 0x2efe1508224977b 0x23ea27bc4f70c19) (w 0x243a5e0c8d70dfa 0x24c25e1c8df0dfa 0x10fc5824bc581c2 0x2c1635c851b0a3a)) (q (w 0xcc41e280bb0f25 0xc723c9c32d046a 0x259a5e3c21b05fe 0x1aec19e496785c6) (w 0x28863598a209793 0x8925e5c55d0d85 0x17fc4024bcd8066 0x36407383bc979f))) (q (q (w 0x136c078871697a3 0x167c26e89928e2f 0x12f426084789327 0xd8c34e86c097a7) (w 0x2d4e0e38b5297ab 0xcec025813b0141 0x84139404b809a 0x8c13940218056)) (q (w 0x1f04188404d805e 0x1f063218bce8143 0x842206c5a50819 0x1c543ae812d1566) (w 0x143a5e7c7830efe 0x1e7449483310086 0x2f5e096882d1046 0x1b025ecc499085d)))) (q (q (q (w 0x1b125edc16315aa 0x2f7e35b8bdd8c9a 0x2f860338425123d 0x5c65da860502e1) (w 0x295a56acad502d1 0x1840b44a578496 0x2f9634a832097c7 0x1b0a4b5c3af12d5)) (q (w 0x7b41fd4ba39746 0x26825f4c3af17cf 0x10725f5c4d70a96 0x4442914bed891e) (w 0x2fc61d08bc697df 0x26825f9c1d502d1 0x15943654bf58ac6 0x2fe61a686c097ef))) (q (q (w 0x19345be4bfb8a56 0x2ffe1da83fa97fb 0x1bc21c2c5690709 0x1a342804c018b5a) (w 0x1c6e38d87729807 0x2d3c253c4a70bf1 0x1aec52b4c05840a 0x301e03a817c94af)) (q (w 0x2a52604c2cf133d 0x15442e64a958b56 0x2ce62a58b388b9b 0x2e3a5c8c5631721) (w 0x12245cc4b8f8d52 0x26be35e89ae9733 0x28825d4c3ad1751 0x35c3894a218c8a))))) (q (q (q (q (w 0x1c4e35887fe81af 0x2c920e5c1cb0f5d 0x1ac45a347af801a 0x2c961a58bc48fff) (w 0x209a41bc6a3106d 0xb8c5c648278d52 0x2e363588bd6968f 0x20604080090105)) (q (w 0x20e26584730991 0x2e085800b021d 0x42e31286850c51 0x3a087c52b104d) (w 0x85456c407180e2 0x161c2c684708993 0x2b6c3468b2c8997 0xeec2d986f10de6))) (q (q (w 0x210c43246258206 0x20dc4124629916e 0x2022413cbd506c6 0x202634e8bd506c6) (w 0x210e36a85a312f1 0x5c24bcc48f0de5 0x159436386870d12 0x2b6e078881682e3)) (q (w 0x2472596c1ad0ffd 0x11125e2c163035a 0xdbc1964bd78246 0x48c0b24c0b86da) (w 0x3a607c357181b 0xcba608c13f026e 0x1fd42e24b4b9696 0x10942874c138efa)))) (q (q (q (w 0x16242744c158d5a 0xef43848c1788e2 0x49c17c83309833 0x307615b86649837) (w 0x3a6385873901d1 0x2b0a39cc28d0425 0xa3406f80e101aa 0x14fc133826502ca)) (q (w 0x3e40394ac380ce 0x4dc075817680e7 0x29d653a8b8e983f 0x8140be4c21903a) (w 0x16fc4814c238abe 0x1aac4694c25913e 0x1aa435588c8984f 0x233c35889009853))) (q (q (w 0x1bdc4894c299852 0x129e25385f28def 0x146a615c5491761 0x1d0a616c0450092) (w 0x143221ac6b9086a 0x10ba3a1c11d0b82 0x37c617c3bd0f86 0x44c0b38163007a)) (q (w 0x37c20484ee8227 0x10bc3df877d0e1a 0x6e419581150086 0x256449487ff0226) (w 0x208c2e0879d0e92 0x2e3c610882d104a 0xd5c08e869b099e 0x130c25f84788227)))))) (q (q (q (q (q (w 0x30c632c86ec822b 0x30ce08e81cf02cd 0x22b261ac64d1771 0x10a430d4c3786b2) (w 0x30ee32186229873 0xa2261ec5ff048a 0x1a3c36b8341047a 0x1c2c3924c3f8d06)) (q (w 0x2b0656082108e4b 0x2432620caad11a5 0x48c5e24c438d66 0x1c1c4844c458d62) (w 0x31261de8470988f 0x14725c1c3611705 0x312e26f86bd028e 0x2fe2246c48d12f1))) (q (q (w 0x9413a49798d56 0x1a3c3764bf984f2 0x7340ea8874989b 0x2a9e55388ac989f) (w 0x31462a3853f11f1 0x2024353c6a71219 0x38406d887e98a7 0x8142aa85f898ab)) (q (w 0x1a24324862298af 0xa9c0db4c598d26 0x5045124c5b8552 0x3176296891c944b) (w 0x317e58284430a35 0x10942138bd10f99 0x1cee386873a98c3 0x1ae4123843f0c4d)))) (q (q (q (w 0x3a605d80e8848f 0x318e2de85bb0fa1 0xcec19f823d1385 0xe4c5b14c658d6e) (w 0x1c0c48d4c678d46 0x31a62028c489237 0x1074013803102f9 0x2ece35d8bb2804f)) (q (w 0x1ac41a58123065d 0x25644ef4c6b85e2 0x31b641688250e42 0x1ef63e887bd085d) (w 0x5f2637c7890fa1 0x26da638c17b0186 0x46c1954c738462 0x3840b24c758462))) (q (q (w 0x31e63a4816498ef 0x31ee1aa823104cd 0x2cd619e8b35067d 0x31f63c8874716a5) (w 0x1ffa4d2c9a5061d 0x182263fc3310cfe 0x22b2640c60b179a 0x13c0c04c838166)) (q (w 0x60626b8c2a809f 0x30ae2d384d71699 0x1a251cc4251471 0x1a2418e47258e4a) (w 0x2e060298b80990b 0x28e6494880b1471 0xc32029c0530885 0x7444954c878416))))) (q (q (q (q (w 0x3dc0bb492b8236 0x322e10582689913 0xc42646c06b02f5 0x210430d4c8f8712) (w 0x45c06a81649923 0x209e07088269927 0x1c3a64ac06708ad 0x31fa64bc77f045e)) (q (w 0xee091803d0076 0xffa0c2c3730309 0x16b45b3437387b6 0x32260fb8c8898ff) (w 0x326602c812102c9 0xf464dc04304cd 0x1040744c9d885e 0x133c3548c210a12))) (q (q (w 0x2e3c41189290a56 0x73c08e8bda993f 0x1c2427441cf8d52 0x102c2b98aea9943) (w 0x305a575c7bb08e2 0x1a0260bc7bb0816 0x1fc42cc4ca38aea 0x1fcc2cc4ca58f02)) (q (w 0x143c2848b370aee 0x13bc23f88231252 0x20944ac84cf09da 0x32a62378598994f) (w 0xef428780591935 0xb3c5d54c9b966e 0x2b3c55a83db0676 0x79c46888e1113a)))) (q (q (q (w 0x2eae470889d1112 0x29c4486826311a5 0xabc11d4cab91c6 0x422656c26504d2) (w 0x32be5688ad9005e 0x1dea658cac911a5 0x166465387ed093a 0x13b4277847f0aee)) (q (w 0x329e4128959099e 0x16f45ed8b370995 0x1a6c27686a90bba 0x20944ac84cf0a56) (w 0x4446554cb3971e 0x32d624e85c30a1e 0x143c021c04304c9 0xbea65bc12100b2))) (q (q (w 0x1a0465cc21304fe 0x1d9c3b08575195a 0x1f34033842109aa 0x2cdc384870d0e2a) (w 0x142409081170246 0x8ea65dc47f1252 0x1ce4109826704fa 0xf4c1f74cbd995a)) (q (w 0x84c13f827d0522 0x1be448943d38e72 0x330638188e2997f 0xb3c661c3af0801) (w 0x2b3413481c5198b 0x1c24663c017003e 0x20b43bc8749084a 0x14246108121022e))))))))) (q (q (q (q (q (q (q (q (w 0x11fc41189290d52 0x14ac34d84ed09de 0x2e3c4128959099e 0x331c65d4cc986d6) (w 0x1de43a483071992 0x208c3548c21105a 0x14ac34d84ed09de 0x2e3c4128959099e)) (q (w 0x10943844cc786d6 0x142409081171976 0xff265dc47f1252 0x33264458a71075a) (w 0x332e4688aa31139 0xb3c66581551991 0x99413481c5044e 0x32ec00b801f159a))) (q (q (w 0x1a6c27684ef198e 0x20b43bc8749060e 0x48c088882512b2 0x1aa42958c21023a) (w 0xdac5c78823099e 0x29c4ca83fc998f 0x9f417f809507ae 0x84c14983230516)) (q (w 0x1ccc183820b0e72 0x223c0f383af105a 0x331413440a795a2 0x223c43c81e7014e) (w 0x32f4215872d15a2 0x1c343b387150ec2 0x1424183882d0ef2 0x24a426786a90a56)))) (q (q (q (w 0xc92053cb8f1046 0x2ae41fe428b8416 0xabc16780950152 0xeb4145826504d2) (w 0x11ec241888b14e2 0x2eac60c859309d2 0x32f4212842b014e 0x1c5439687670ec2)) (q (w 0x37c0ad815d0e1a 0xf9466380d101ba 0x45c090811d1982 0x308428481110246) (w 0x14ac26786a90d36 0x20b43998779060e 0x208c494882512b2 0x11c2053c36b171e))) (q (q (w 0x2cdc3848ae10936 0x238a4cac507022e 0x1de400f826907da 0x11fc4ca8acd002e) (w 0x275427785771932 0x13b441687491056 0x2564267852b0d36 0x29c1b58b8f104a)) (q (w 0xb3c0e28cc89573 0x2e3c416877904d2 0x27b46618cca9757 0x89c1678ab91756) (w 0x2b341328269038a 0x4744ca8017003e 0x27543bc81110246 0x326405385771056))))) (q (q (q (q (w 0x13bc23f882d0e92 0x133c295869b09da 0xdac5c7882512b2 0x19c02f89c093db) (w 0x27b42878165093a 0x13b4277857708fe 0x14ac26786a90d36 0x20944ac882d0e92)) (q (w 0xdac5c788231252 0x1be447149ed814e 0x2ae616f82688df3 0x1e9c08e88e307a6) (w 0x48438687150ec2 0x238a3d3c3070246 0x1ec43d34bab8e0a 0xdac5c7882d0ef2))) (q (q (w 0x5740ad80d501be 0x7fc44b47a793da 0xa2c1344c1983ce 0xeb460c8cc9059e) (w 0x4740918c631116 0x11b423585c48517 0x1fd43d3828b0e02 0x20b43bc870d0e1e)) (q (w 0x344053836b171e 0x48406a80df01ba 0xa2e4f6815d023a 0x326c1de8739196d) (w 0x15cc2e247a78ec6 0x1a0264dc50f093a 0x1d8465e47d78fae 0x331638687150ece)))) (q (q (q (w 0x10b465b87391939 0x1e7c3d1870b0ebe 0x9923afc7a70f86 0x1d841188c7b0e72) (w 0x32da64ec715185e 0x20b43bc8b8d13fe 0x326a4ffc8231252 0x37c06a87a70ff2)) (q (w 0x20b43bc88231252 0x14ac183836b171e 0x171264dc6a9099e 0x143c24e840b08da) (w 0x24a43d387f90f76 0xc1c41687791046 0x20944ac84e90d52 0x1a6c267836b171e))) (q (q (w 0xa4c0554cb78a56 0xbdc3c182d904d2 0x2542e285790d02 0x1d840f18cbd0452) (w 0x2b0c39687570ece 0x59c3e6870d0e2a 0x19c212844b084e 0x1d2464d84e9196e)) (q (w 0x37441289590e66 0x1e9c3fc850f093a 0x24a406f80d50d36 0x2e3c41687791046) (w 0x133c295830706d6 0x982396c3e50d52 0x1e0c191820b05b6 0xcc41e683cb05de)))))) (q (q (q (q (q (w 0x44c38a823118ea 0x2b3c56488d313fe 0x1e9c3ce84710b26 0x1d0c183882d0ef2) (w 0x2e3c41189290a56 0x27fe26786a906d6 0x3254387847d0fa1 0x275427389ff084e)) (q (w 0x37c06e80d11056 0x14ac3a1850f01aa 0xdac5c788231252 0x32c24ffc4cf0d52) (w 0x1ce41334ac3959e 0x1bd45614c9584ca 0xe7453c82969587 0x1e0c37a82db159e))) (q (q (w 0xcc41e683cb05de 0x10b41188c750e2a 0x12042418ac30226 0x143c3ce840b0ebe) (w 0x208c49487a70f76 0x1aa4183882d0ef2 0x20944ac84e907ca 0x1a6c267836b171e)) (q (w 0x101423841138a56 0x27fc2748113052f 0x20944ac872d0e86 0x143c24e80dd01a2) (w 0x37c06a869b0f4e 0x20b43bc88231252 0x14ac183836b171e 0x330438086a9099e)))) (q (q (q (w 0x22b405389ed0516 0x5c2268708814f 0x5c22689c08227 0xa2e2878165093a) (w 0x32cc2ee801702d1 0x13bc276882d0e92 0x2e3c4128959099e 0xa2a1cec69b0a56)) (q (w 0x13bc23f8c5d0aee 0x1e8a396c4cf09da 0x2302141c39f0506 0xad4055474381c2) (w 0xbcc3c182d304ce 0x22c0f185750d02 0x162c26a408b8b32 0x1f3c656820d0116))) (q (q (w 0x5a4212844b0842 0x1d2465d81130e12 0x48c41687330ef2 0x1fcc38a83e5023a) (w 0x1c343b38757166e 0x142408b870b0e52 0x48441189290d52 0x13b4277847f1842)) (q (w 0x2564267852b0d36 0x1352045cb8f104a 0x22c2c487090842 0x1a6c27684ef08fe) (w 0x48408b882512b2 0x1aa429585091842 0x2e3c4118929099e 0x172423c408b8e86))))) (q (q (q (q (w 0x2d42fa84b50157 0x2a5c4258657098a 0xecc43b822503aa 0x22fc1ed83fd076a) (w 0x22bc44688b91166 0xa3c14140b5838a 0x27e418682f30346 0xb3c2c283e5016a)) (q (w 0x99413482af0dea 0x13bc2018407003e 0x37c02f8acd09da 0x474660808b0022) (w 0x133c34d8c210246 0x1c843bc87490a56 0x2e3c4128959105a 0x1afc0ac80a7154e))) (q (q (w 0x24a44ca828a8117 0x13bc23f85771932 0x1aa434d84cf09da 0x256441687490a56) (w 0x20ac4ea8823104a 0x5640538aa7171e 0x1d0a05ac08b0d7e 0x15c205ac0b5014e)) (q (w 0x17cc32b86d5131e 0x31fc1da86f10bea 0x23020d1c1ff0b5a 0x185c65641e3814e) (w 0x25b439b84a30ece 0xa3c1328269055e 0x27e4186867d05e6 0x7c283826903c6)))) (q (q (q (w 0x15dc607816508fe 0x37c02f84ed09de 0x1a6c04580b50002 0x1d2429584cf0d52) (w 0x256441687210ef2 0x2e3c411880b104a 0x1afc0ac80a7154e 0x20b43bc8cba8117)) (q (w 0x13bc61088230d52 0x133c295869b09da 0x2d65c7882512b2 0x13b405a85e31599) (w 0x256441687490d36 0x2e3c267852b104a 0x179423d8708816b 0x109421584cb09d2))) (q (q (w 0x1c543b38761197a 0x56c0ae8b370e1a 0x1de434d80b501be 0x1ff44128959105a) (w 0x48408b81231056 0x1aa429585091842 0x2e3c4118929099e 0x44c2f18168816b)) (q (w 0x38427684ef0b1a 0x142408b8121016a 0x133c354869b1842 0x256441687490a56) (w 0x2e3c4118929104a 0x78c070839c816b 0x29c553808b016a 0x22b4045c6bf02b2))))))) (q (q (q (q (q (q (w 0x2d654a84c6814f 0x1a0c41c89e10689 0x3a0adc6f107fa 0x22440f78b11027a) (w 0x2e409381251186 0x222c0f78ba08173 0x23c42b4813d913e 0x16643f6870b024a)) (q (w 0x1854340415d8222 0x1d6c3b48cbc83c7 0x32f2145c77b0fa2 0x1d8c3b783bd024e) (w 0x257c05c42b588e2 0x261a05cc70911aa 0xca464a44d581ea 0x1f343b085078d02))) (q (q (w 0x230c09383bd0e2a 0x15d42c5887b09aa 0x109415a88b1099e 0x238405c8421089a) (w 0x2e6020847f1162 0x1f343ad876f1979 0x2e446d42b58bfa 0x27042c5813c8173)) (q (w 0x23c42b4847f0856 0xf4c1408a6e827b 0x57416e81db0da6 0x1f3c23780690d02) (w 0x133c09e842f197a 0x23043dc80bd0222 0x1043848127024a 0x1ed43d987650f4a)))) (q (q (q (w 0x102c3dd87270ec6 0xa2a034c90908fe 0x2f415a86810aea 0x15d4283415d998a) (w 0x11c40edc7cd0ec2 0x57409383bd0e2a 0x1a4210844d084a 0x10423f84cf0172)) (q (w 0x7c55c88e280d3 0x308434d8069002e 0x142441687790f62 0x14ac5c788231252) (w 0x992034c4cf0d52 0x10941188709003e 0x108462440b98226 0x1be4034428b880e))) (q (q (w 0x20944ac84ed09de 0x133c2958b8f0d36 0x76a034c0a710e6 0x101c14583bd0e2a) (w 0x49c05c8113099e 0x25da0edc47f0082 0xbf41a089130d06 0x32aa15ac8c111a6)) (q (w 0x49420588c1084a 0x1d6c3b0870b0f72 0x99c132801f0e72 0x242216ec0410222) (w 0x4944608cab027a 0xb7400b844d0226 0x161408882b5044e 0x4f61f2804108fe))))) (q (q (q (q (w 0x24241028cc31225 0x9a416782dd9182 0x76c0898709003e 0x1de434d813d024e) (w 0x1424020847f105a 0x14ac5c788231252 0x4f661084cf0d52 0x3d45d483ad1691)) (q (w 0x23041f2888b131a 0x25845d0888a87a7 0x13564608909040a 0x4f40aa858507a5) (w 0x13bc053887300d2 0x1a6c412895909da 0x1a6267852b171e 0x4f6215822d12d9))) (q (q (w 0x5720aac3710d01 0x101c210844d03b6 0x11fc49484cf122a 0xbf4374415d8082) (w 0x21120edc88b11a6 0x100405481f70402 0x128413482cf0bc6 0x1ef400f80190932)) (q (w 0x49c05c81130e12 0x1ccc3bc8acf03b6 0x1424020847f105a 0x14ac5c788231252) (w 0x161c61084cf0d52 0x21cc46085910b1e 0x29c34d8bab02ba 0x142441687791842)))) (q (q (q (w 0x14ac5c788231252 0x13bc03484cf0d52 0x2e3c412895909da 0x1a629584cf0d36) (w 0xcfc054c3d502d9 0x5b6380890882bb 0x1a603481db8166 0x38c2c585951891)) (q (w 0x4c00d82688a0f 0x1de464f82df0ae3 0x23ba2c3cb8f105a 0x2cc48445e38ad2) (w 0x21845ca88ca8c2b 0xb4c3bf46d395a2 0x1be61028cc28dd3 0x1c9e10683910619))) (q (q (w 0x1ca6106828f0619 0x331239bcc610d01 0x30242b84757803a 0x13a42838c9f10ee) (w 0x22cc21084250eae 0x5dc0b9856900ae 0x20b43bc81110d36 0x1424020882512b2)) (q (w 0x14ac5c788231252 0x34442f84cf0d52 0x56a3afcc210176 0x1094656459b8b36) (w 0x1c923b7c44d0ecb 0x178c0bd40ad815a 0x89c1338057089a 0xf6c1fb833b059e)))))) (q (q (q (q (q (w 0x21c4468889d128a 0x162c1cf45e387ca 0x15c3b288ee8f47 0x8140bb81730ad2) (w 0x32b23b2c90710e2 0x9943bf813d0ed2 0x99c15b866c827b 0xbcc3c182b785aa)) (q (w 0x15d42c486810caa 0x1094145844b0f9e 0x1a6c10681130e12 0x1de441184cf0d52) (w 0x2e3c414881b105a 0x205438a847f06c2 0x1dbc3844113877a 0x1de438687670226))) (q (q (w 0x13b4277847f105a 0x10434d882512b2 0x2e3c41189290a12 0x308426786a90a56) (w 0x8140ad411386c2 0x21cc48488d314e2 0x1bc4381868f11c6 0x178c38188e08ed3)) (q (w 0xe243718769120e 0xd8417a81250622 0x1e8a2f1c5850222 0xfa439a813d0f3e) (w 0xbcc3718729055e 0xc4c186826504d2 0x11fc089820f002e 0x24a428485e30082)))) (q (q (q (w 0x13b427786a91046 0x133c295882512b2 0x2e3c41687790e42 0x44e34d83611842) (w 0x1dec3db84210815 0x11fc2cc87ed0fe2 0x10842128c6e827b 0x1ed421585fc87d3)) (q (w 0x1a041f4840b1382 0x178e23f813d0dc2 0x10841f487870fad 0x29c08980688bfb) (w 0x199412e866c8227 0x121423e828108ae 0x1b742ba85990faa 0x10842128c610d02))) (q (q (w 0x20643f980e5099e 0x1f3a12ec30909ce 0x1b7460b86810856 0x17e2215c4cf0b26) (w 0x25845b046dd840a 0x1b8643988e31212 0x14ac354869b04ba 0x20ac4ea882301a2)) (q (w 0xd845c788291036 0xb543bf472997a2 0x121432a476985b6 0x8ec60e827d0cda) (w 0x1f4211dc76904c2 0xc3a242c5930b12 0x121411d82f302aa 0x10946308cad089e))))) (q (q (q (q (w 0x205438784cf0842 0x1c343b38bd11032 0x1ba211dc0d901ce 0x8ec37042d985b2) (w 0x344354869b0e52 0x20b439087791046 0xd845c788291036 0x8ee02081110e06)) (q (w 0x113e47485ad10f9 0x1b4432a82b70efd 0x10143e886810d9a 0x1084226844b18c2) (w 0xade184820d099e 0x1da43bf86630cd9 0x34415b86e08613 0x206c41687790222))) (q (q (w 0x39c06c870f1052 0x13a40208bd1102a 0x208c49485090476 0x20944ac8c210d52) (w 0x1a6c2678361171e 0x1b82374c7030a56 0x44406886e90ede 0x1c343b3882d0ef2)) (q (w 0x13a406c80e70082 0x208c49485090476 0x20944ac8c210d52 0x1a6c2678361171e) (w 0x99211dc7030a56 0x1dfc16c82af0e4a 0x29c11d42af8e1e 0x12840dd423b8226)))) (q (q (q (w 0x6760d0819d0a0e 0x686212844d0ead 0x30bc3ea81e30cd9 0x1c24235846d08f6) (w 0x67427486f50342 0x9f414a82fb079e 0x1d84109873904fe 0xef438787150f52)) (q (w 0x1a6c00d80e90e76 0x20b43aa87790176 0x20a440d882512b2 0x208c49485090082) (w 0x133c354852b171e 0xf4c43940e99842 0x1d7a0cec8e30b0a 0x1d9436988b91316))) (q (q (w 0x165c38688730ece 0x344471819d01c6 0x20b43bc80bb0222 0x208c49485090082) (w 0x133c354852b171e 0x1b82074c0e91842 0x13a40d080d10222 0x1a6c412895901d2)) (q (w 0x142441687790082 0x14ac5c788231252 0x308405d84cf0d52 0x1c0c11d8113014e) (w 0x11ac65440418c2a 0x2b605682668177 0x3a642082af04c1 0x11fc14587cf1945)))))))) (q (q (q (q (q (q (q (w 0xbc429584ed09de 0x109434d86a9099e 0x26dc12c84568227 0x984114877e833b) (w 0x13bc23f87088343 0x8c43c941bb89da 0x11ac05d8ca083c7 0x1f52157cc2f0477)) (q (w 0xf3e2ba82d986e2 0x121412e830f0e6e 0x275441687210a56 0xbc4414881b1056) (w 0x133c1aa8b8f1046 0x976210869b0d52 0x8a414783710efd 0x994134830f0d02))) (q (q (w 0x13a422682b70f9e 0x14ac212811304ba 0x256441687210ef2 0xbc4414881b104a) (w 0x133c1aa8b8f1046 0x1c54387869b0d52 0x6ea12ec3bd102a 0x8140ba42b78d36)) (q (w 0x15c439890912c2 0x276c42d43d398f6 0xed41fe44a190b2 0x225c483888303da) (w 0xb3c250c4a11512 0x31cc1e188e307a6 0x1e7421580bb185e 0x1aa441182f10ef2)))) (q (q (q (w 0xef43f987150d36 0xadc07280d10e06 0x20b4412895904ba 0x14ac0538355171e) (w 0x1bac30743d3899e 0xb3c25088e28857 0xc241408095015a 0x1c3c3ac81e10e5e)) (q (w 0xae45e741e18786 0x1b9433c86cf0c32 0x30bc1188c7303c2 0x11ac23d84810906) (w 0xc2c1e984e90e12 0x1e740958111041a 0x202c41d87330ef2 0x208c17888291036))) (q (q (w 0x394381869b0d52 0x20944ac825d056e 0x4b41aa8b8f105a 0x133c29580a7024e) (w 0x302c3b4826083c3 0xa0411882ae8503 0xa061de87f30e1e 0xe6434080e90f9d)) (q (w 0xbc414086df071e 0x16b443a40e98e2a 0x3a41874281913a 0x97415b80e503c2) (w 0x4b409380a70a56 0x20b439087790f3a 0x208c178882512b2 0x1aa42678355171e))))) (q (q (q (q (w 0x83c49340e98d36 0xb440d041e181ce 0xbc418783910716 0x97612c89b68343) (w 0x1f5423e83750339 0x1fcc27385750b32 0xac4133419d81ca 0x1b445e78229136e)) (q (w 0x13a4226840508e2 0xbc4267820d033a 0x1134134419d8842 0xf3c1cf84e9051e) (w 0x133c0ce830f06e2 0x13a20cec0e505e2 0x67424286cd052e 0x133c1788c610d02))) (q (q (w 0x8ea0cec4210f42 0x3a211dc3bd0fe6 0x2e3c416872103c2 0x112c33640e986aa) (w 0xa54332850709d2 0x1a6c109873904fa 0x20944ac852b099e 0xd545c788291036)) (q (w 0x10843b083bd1032 0x109409681270e2a 0x113428384e8851f 0x1b44238429784d2) (w 0x13a417b84050d02 0x1c3c16a85070efe 0x109438a87cf077a 0x327c210828f052e)))) (q (q (q (w 0x24a428480e900d2 0x20b43bc882512b2 0x2e3c4118127025a 0x29c02083551842) (w 0x1a6c35484cf0a56 0x1a6c147829705b6 0x20944ac882d0ef2 0x4b40748069193e)) (q (w 0x10846108127014e 0x2e3c41189290a12 0x1aa4295804106aa 0x1954336428f899e) (w 0x30bc5ec846b093e 0x1f0c10982610462 0x1c543b083bd102a 0x21ca109c12d024e))) (q (q (w 0x11ec05681c502e6 0x8c402b84e90e12 0x30bc64e80950a0e 0x1de409581110d36) (w 0x20944ac882d0e66 0x2e3c41189290a12 0x34426786a90a56 0x49c387872f193e)) (q (w 0x2561aa8c21025a 0x25424c849f0cd9 0x84c13e82950526 0x206c26789290a12) (w 0x208c41687791052 0x14ac1aa8c21171e 0x1f5434040958d52 0xca461787cf08de)))))) (q (q (q (q (q (w 0x9fc04a82610462 0x20b43bc869b0426 0x24a428488291036 0x1aa42958b8f1046) (w 0x49c38a83bd099e 0x2561aa8c21025a 0x1c0c47182dd10e5 0x1a404a82cf015b)) (q (w 0x208c494850901d2 0x133c354852b171e 0x1041aa8c21014e 0x2b204ac6f5051e) (w 0x1de42b882cf014e 0x3a40348095105a 0x1aa441189290a12 0x1041aa8b8f1842))) (q (q (w 0x13c2056c52b099e 0x11c434086cf05b6 0x2b424285890f12 0x2754210845708fa) (w 0x7427485711056 0x8c4114882512b2 0x1de400982650652 0x1a404a801b105a)) (q (w 0x14ac494850901d2 0xd545c788231842 0x1a6c35484cf0082 0x238c26a88728027) (w 0x44405380130b0e 0x3a4034809501c6 0x1aa441189290a12 0x1041aa8b8f1842)))) (q (q (q (w 0xc42009c52b099e 0xa2c17a85fd02aa 0x4a00dc4cf07d2 0x2b4446940138e02) (w 0x106489801d9182 0x2a5a00dc4270035 0x109c1454069990e 0x4a45e84095880a)) (q (w 0x101404a84710a1e 0x170c2e080d9099e 0x10e01e8042812b 0x143c01f803904c9) (w 0x12c0e140438086 0x183c0158bbe8097 0x6c094850e815b 0x83c17a89c1077a))) (q (q (w 0x24a4267830d0622 0x8145a140e388e2 0x244c43988e31212 0xe341cb896d055a) (w 0x170c65280e30712 0x12a071c47f0b0a 0x254409d84971062 0x21cc469889f1826)) (q (w 0x16e4471890914e2 0x15dc23f80e31226 0x12e26784ed09de 0x21cc445820517fd) (w 0x38e471890914e2 0x258410285ad0be5 0x21cc47189091116 0x3942dc80e3012a))))) (q (q (q (q (w 0x20c40c1885681d3 0x234c4848b4f12c2 0x329423e887311c6 0x170c2e084e90b0a) (w 0x39448980e301d2 0x24a42dc84cf0096 0x38e02b82668097 0x1aa434d87010095)) (q (w 0x208c00980a70a56 0x20944ac882d0e42 0xd845c7882b13aa 0x17422a404b8e06) (w 0x8341cb830c81d3 0x143c093870a8253 0x11fc2cc813d0fda 0x55609380c0827b))) (q (q (w 0x1a04251861d0f9d 0x1f4c08984710452 0x1c540dd83bd179e 0xe340cf8155000e) (w 0x784405879d1056 0x15dc5c686a91046 0x13bc23f82f10622 0x133c295869b09da)) (q (w 0x249c106882512b2 0xd845c7882d0e42 0x6c093850e8227 0x16f463189c10e1e) (w 0x15dc23f8113027a 0x20944ac84ed09de 0x20b439081e11252 0x2e3434d86a91046)))) (q (q (q (w 0x133c2958b8f05e2 0x97422a401b86c2 0x127424d823b078a 0x15e43fc85c50faa) (w 0x8340f187cd0d02 0x1de43ce87130342 0x20ac4ea882512b2 0x39434d86a91046)) (q (w 0x364387871517a2 0x14ac1788b8d0036 0x20b439081e1099e 0x30ba089c361171e) (w 0x143c198813d8462 0x133c09585c3012a 0x1f5204ac0d905e2 0x18743e6868106ea))) (q (q (w 0x5ce178880b136e 0x1f3418782d90d01 0x11540b9823104b2 0x127424d84a30476) (w 0x5ce3fc82f10b8a 0xf4460589c5061d 0x31cc329861d0cc6 0x17ec3e786110462)) (q (w 0x2bac340844918c2 0x5cc237846d0af2 0x1c545e880e51016 0x100c06c80070f56) (w 0x24a426782f1012a 0xcc40ce813c800f 0x133c0b9812b0a1e 0x2f4407282f11252))))))) (q (q (q (q (q (w 0x15cc05d80d90e1e 0x1afc089800709d2 0x20944ac87790f3a 0x1aa4411882b13aa) (w 0x2f443f980e50d36 0x1c840f080130036 0x2e3c1788b8d105a 0x12c1b084cf0a56)) (q (w 0x15cc2cc40078e02 0x1e37a80068037 0x32f2025c2310c39 0x2f42878c15089a) (w 0xad204ac40b077a 0x44e4718873133a 0x16142cc81a707da 0x89c13487810fe2))) (q (q (w 0xddc1b785db04ca 0x7c00b801905f6 0x1ed404a80110006 0x1dec23887610eda) (w 0x1de449486a90f0e 0x11fc2bb882d0ea6 0x20944ac84ed09de 0x133c295869b171e)) (q (w 0x5c3b58cac8033 0x4bc39d873d003e 0x170c2878617017a 0x1aa400c849d0946) (w 0x1de440589290cfa 0x20944ac84ef105a 0x1a6c29584cf171e 0x2563b08cb88033)))) (q (q (q (w 0x102c24e849b01d1 0x10c04a87b90f0e 0x11fc00c80050002 0x275427684ef0aee) (w 0x2094415877912b2 0x1aa434d8b8f105a 0x16494852b099e 0x1200cc5db0025)) (q (w 0x1c00980a703b6 0x2e3c00c8614800b 0x143ec882309da 0x1629584cf0d36) (w 0x660bf81250181 0x325420587b90ec1 0x143c01c803f08aa 0xe6000849d0936))) (q (q (w 0x17464a803f0a1d 0x1e1c4e08761084e 0x44a000c0010072 0x7c00b8265044e) (w 0x171400c83bd0022 0x1df42388ca50fea 0x11fc00087030b0a 0x2564277857709da)) (q (w 0x1441589d5104a 0x1de441189290d36 0x4c0038b8f105a 0x1aa4267852b014e) (w 0x187411382b4800b 0x23040888cb511c6 0x1424e84a30a1e 0x202c27685850e06))))) (q (q (q (q (w 0x209441189591252 0x133c354869b171e 0x185400380130a56 0xe60f68c24800b) (w 0x3122002c7010009 0x10e2e085c30002 0x1c0c46086d311c5 0x182204ac0d11226)) (q (w 0x29c04a40bd8d16 0x238a04ac005000e 0x29c45f440c195a2 0x304430888f1186) (w 0x16fc06888c10e0a 0x29c00280951226 0x62002c0070026 0x664ea804305f2))) (q (q (w 0xc20380b9085d 0x32943be80190f7e 0x4ac2e1850f0002 0x24a441687790d52) (w 0x15dc41589d51046 0x1a6c27684ef08fe 0x20944ac84cf0a56 0x278a000c355171e)) (q (w 0x195c2634003824e 0x17d43798a450ad2 0x7bc1d78019969e 0x2424439889f11c6) (w 0x1c0c2dc8c13092e 0x11fc2c285771182 0x14ac34d84ed09de 0x2e3c4128959099e)))) (q (q (w 0x6489800106aa 0x21cc4848b9511c5 0x34438180439182 0x1c36d80050002) (w 0x612b808b0026 0x2002c2f70ed1 0x3a000caa90e02 0x44460a40078266)) (w 0x4053885c8027 0x2561b1839c8117 0x29e070899117a9 0x2e634d88c110e6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,93696104843582412694151187),(2,1783455692431433769),(3,716156463525970052),(5,954862087519273109),(9,103368728957680200691892297),(12,42041399458570662070143789533974749337),(13,105181121531400815439872028),(14,1139516818529370164),(16,792726454290980997),(19,65289816597521516652134553),(28,7896075746796725084255),(29,56830784658962734433836142835762536455),(32,869276100264902708),(33,9334719086822737477656),(37,886400735498763035595321565225),(38,792726454291046533),(39,972869339471618183),(41,1035941177416278183),(52,6247608626919333700388921935306772),(56,905316443633033348),(57,7969808679346279424133),(64,900812294652559497),(65,123159329702032),(66,47189460025189667374672626098035130385),(69,6198790622437203173461),(74,2454429082889979879283459107266580),(80,51177630745803016331848049084952788996),(81,1013428127551529110),(83,20106967047813608054895584762044784665),(84,106115691372716),(85,1013432525530955935),(86,8707881124070914588813),(89,15099961385),(90,5132006768031256964446632226848912),(92,3651210099003603375282947241975890),(93,12839492374438441771036),(94,138004548878532),(95,841834288957424684238159142931),(98,837758051981418645),(105,2515249074903823188992562502352900),(107,124824616379946375282081811),(113,89465565527763906139070502),(119,1139511323186667667),(121,7969898751339095335045),(128,8117540287063193264261),(133,1071984270166769830),(135,36573474445607390108893204),(138,123709689569425),(148,93089354384378223936118804),(152,25993897505195122300600324),(156,972864940955279495),(165,8191327264457945768071),(170,1062178850868946647605405974547),(173,5131994381678839590510824705491094),(174,9076667379610442629270),(181,9076662876011016405140),(182,1835129),(184,1121524414615560345),(192,1139534415213011140),(194,10404369016175280226331),(204,981886983952621719),(209,5132063715993626837453504102244504),(212,869299744128032949),(214,2810137),(221,56494542798276087805665015453133619204),(228,7121289989799294574752),(229,26296534901074886576562205),(231,20106926453279003920856112278397984788),(257,124807187701924),(277,732891937394506637977682247687),(282,93695551342177711003418671),(288,1040433780048076967),(289,869295344739147911),(291,8560329705974398263431),(292,2941257),(296,609136625549358428175966994566),(301,1108016912255041711),(303,1107986125795221654),(305,1040435979809628310),(320,8302030215556687446044),(321,37479061866046405432672284),(354,8191178623676855869590),(355,8560262142083443769477),(356,7047444454062500708488),(363,8191327264458147291268),(372,106115355779217),(390,11363464596172608667668),(394,16712130646),(405,11437260579666835849238),(409,6715326459403781218327),(410,17282053251296826546201529867038933014),(413,104465886920854),(417,1107989974220185750),(424,693275741697858329887904022548),(435,954842291477291049),(441,869295345208918175),(449,1108009767241474203),(450,8301940149613870915732),(462,2454429082889979879283459308593172),(465,106113543676049),(467,139100905971886),(468,139100905914525),(472,106115557081245),(475,100617462063261),(476,139100369068205),(478,224851335888900),(480,1130533811484336284),(484,100059920719903),(491,106115691282591),(497,99517749108884),(518,8302007727800893153481),(533,9335070436322008604836),(538,8523409192380991725769),(546,287233222348656069942127542292),(551,9335047906772287815708),(568,224306412503116),(582,139101979844796),(584,887303695062114436),(595,1013430876934627488),(612,9334921796642577686697),(613,1837521980522930254),(624,981902380739747991),(629,12544200349672429617172),(632,224854020571180),(635,8560307183028324827285),(645,12617996333166656798742),(648,1906764406486890619787100750528520),(653,999917878962077846),(656,1121500773102297238),(683,16711868617),(684,16711868569),(717,626464157919780223451028258966),(742,1013428127148531847),(753,309054070091592628278474998031865328006114039059152900),(757,74357239909522245437104278),(758,105015844151461),(786,139102516584605),(788,900803498021822473),(821,114852565098911132648439868),(823,84931429423264009921380372),(851,15436030071),(878,8302025743848535761049),(891,16912425057),(892,9335065917328211706009),(895,12885925985),(902,216055242866692),(903,218254266122244),(904,106115489980583),(905,93694961046367352297766943),(906,222652312633348),(907,959366236768223379),(908,9150485846462082768921),(909,89767022003242036384530452),(910,2089320948503085798942478038278166),(911,3383607),(912,3547445),(913,124825944559043676800860182),(915,93089686439286747905204244),(918,3813890259493122497546893155188301107986350100),(920,3481873),(922,213858904293420),(929,98961750958101),(931,3514649),(932,3547417),(934,3350811),(935,3416349),(936,1013416031782666399),(937,3547421),(942,3252517),(945,3350821),(954,8302007728900270194847),(955,118209782145156),(956,3547433),(959,217707194990636),(961,222105241501740),(962,3088693),(966,2531609),(970,84931318742799567664070676),(974,3547447),(982,1040435979809554582),(983,75264118746180302954217619),(984,3547457),(990,30830929165428868883472390),(992,127006882062505),(995,3481929),(996,2040039),(1005,103064763441275221303656456),(1007,3514709),(1009,136905708282009),(1012,100067638190121),(1019,51177630745803016331848049086362189830),(1023,103366404595866019574505497),(1025,8560329705973257527462),(1026,8560329705973257527465),(1027,103669742742809814099181590),(1028,2454463747326441678224943078383636),(1029,3383655),(1031,3481959),(1032,8597155632980245651604),(1033,2941239),(1035,99517144924307),(1038,12618117933655130808342),(1039,136903694819497),(1040,869298094457749649),(1043,2454463747326441790823180771172377),(1047,869295345209041056),(1048,1139534413736370321),(1049,103366241173637),(1050,1866199586675050582155596822380552),(1051,1032468592268291441402105470996),(1052,1139531664621707438),(1054,16711868629),(1056,31131979875570177766735876),(1057,139102919237789),(1060,756683907134595081),(1063,900799095143538729),(1098,7895918079571503816727),(1105,7969808689242353901701),(1115,900799093062967305),(1151,7895931627206777421888),(1162,103366958043230825345597513),(1163,103366958043227526810714191),(1164,1035927977974374454),(1165,16913006713),(1166,103367511432038939215175702),(1167,29319661174406345270697992),(1168,108313439240333),(1169,12618009843414641926169),(1170,11363577188362450542617),(1171,11363739315200122454036),(1172,3383639),(1173,1967611627741542745133145605218312),(1174,19607897943394122334570776875350802452),(1175,2393542236369772647757286555721750),(1176,693272719272588296476533399572),(1177,12617996333166656643094),(1178,93694961032856553415680031),(1179,102762974726247580644745236),(1180,9664077865),(1181,716156463526068356),(1182,87421443301508),(1183,103366367693365725098336287),(1184,762606125262424593148619759641),(1185,139104798736604),(1187,8302007698110253547656),(1188,7969862721992052097160),(1189,977347096280104984),(1190,9150310206077084893214),(1191,1121526064084385916),(1193,136904701649097),(1194,103669742931986839857840166),(1195,2548021),(1196,3416405),(1197,1062973770363863209),(1198,11363577185613537116185),(1200,119307280056392),(1201,93091568025198314727579668),(1202,135802303979668),(1203,106115355779241),(1204,84122639433780),(1205,1139516820744978601),(1206,3320765255823988736044),(1207,16711950551),(1208,16711876791),(1209,117110606307475),(1210,117110136283270),(1211,1139548159443738805),(1212,113643491678315717419524149),(1213,9261373529272213880982),(1214,7121303503347291300000),(1215,3416373),(1216,99437395542479395497361416),(1217,2793781),(1218,103065206019002957306298388),(1219,1139511323186667668),(1220,855784546259771542),(1225,1139534415481462938),(1227,1139548159779184797),(1228,824242854582861956),(1229,100615582834820),(1231,1139516820409262233),(1232,972894631594893460),(1233,1044959372391325892),(1234,89767022021258084362895396),(1235,93393356740225405496377380),(1236,1044959372659728548),(1237,1121531562716471497),(1238,93091568128783305247465492),(1239,7969961830873688367239),(1240,1135034664614461636),(1241,93091568025198314727579684),(1242,100617461989524),(1243,93696104730989123407880230),(1244,106115020243117),(1245,3514711),(1246,2810167),(1247,215427259092119380839597547540),(1249,100617327853740),(1251,9335160511064878760114),(1252,102762273731957281459183645),(1253,16712007911),(1254,9187586565073144701154),(1255,136904768676053),(1256,103669742715787666243502102),(1257,232759326963731764562383650841),(1258,3514697),(1259,17281748995341499459412008397556727816),(1260,130869466852459754039705608),(1261,106114684543133),(1262,810733700538114069),(1263,56498437090246746967971529794016018452),(1266,103366375415972),(1267,130870057148278909912268808),(1268,99135496273106796059893768),(1269,12101501001654193168409),(1271,106115557138606),(1272,7379400237759766667285),(1273,103366375415941),(1274,1013416030843011231),(1275,864791196093325337),(1277,17281748995341499459303909360840900616),(1278,1967611631066605262412688665026580),(1280,1139538264241578148),(1281,2793753),(1282,2810165),(1283,3481897),(1284,2433305),(1285,1785067471473744751977227037753366),(1286,19275672138467955724196192034754838548),(1287,1572961),(1288,84931318724783519685705748),(1289,93696104703966975753502742),(1290,1107994922022486151),(1291,4340960596770880803947945057755282),(1292,1044959372659425413),(1293,99517748945029),(1294,990910679572709509),(1295,990910679573217481),(1296,136904701452441),(1297,972865490711134229),(1298,8191327264458348617881),(1299,99517748904069),(1300,1121531562716569753),(1301,1785032801293815209531855538954260),(1302,89463204128345290686382105),(1303,16711876809),(1304,16711950537),(1305,16040648878),(1306,869299743725363374),(1307,106115691372725),(1308,8376927351593283010995480424947750),(1309,869299193835159697),(1310,841837009925958029095454613524),(1311,16711999671),(1312,9335178529309598326962),(1313,1139547609419448501),(1314,106115489849489),(1315,16711999704),(1316,106115020087441),(1317,869299743725363365),(1318,869295345141809302),(1319,136905708282057),(1320,136905708282069),(1321,136904701427878),(1322,74357239914028594649227462),(1323,1071984270166646959),(1324,138550679904310),(1325,972865490711134341),(1326,99516876472454),(1327,869295345208918173),(1328,373892954513397325449948373012),(1329,869299193432563872),(1330,8302025743848334500000),(1331,9335065929974206242976),(1332,1139547609419489461),(1333,1121500773102297223),(1334,16712015944),(1336,106115690315806),(1337,138001327235220),(1338,12655011427300108050488),(1339,626473226044009926894504001668),(1341,609134509597110200597730304150),(1342,9076811516241478590614),(1343,9076694401208206639236),(1344,8523251546600475107475),(1345,819750800968704151),(1346,136904298651801),(1347,1139516820744831124),(1349,7010483411371250794591),(1350,9335065929974743187604),(1351,99135754527523827859202056),(1352,4340960602211120535966548272398358),(1353,124806717800596),(1354,9335065929974206136480),(1355,1139540462862368932),(1356,139101174472878),(1357,129757875830948),(1358,102763306749625409194074141),(1359,7969952822021810364549),(1360,9113664467040757555333),(1361,869295344537821334),(1362,1139516821416157327),(1364,2064505),(1365,7896021713497137275014),(1366,16712007863),(1367,108202698242201285109932073),(1368,65289669037080275546341511),(1369,767558489734897463723628347399),(1370,7121289989798958989471),(1371,693273021061321334668216442902),(1373,767558489956262898957153460249),(1374,2361467001749538963486),(1375,869298093987987519),(1376,1623493642813708484612),(1378,118208171532420),(1379,7121289985950398791696),(1380,103366375415956),(1381,108203214755541699262603271),(1384,1139516820879220884),(1385,113643491678315717419753528),(1386,113944505377854945593819144),(1387,20106967047813607907177487843408920584),(1388,1139516820879220900),(1389,117110136447123),(1390,9335043399330074755220),(1391,990910129817288852),(1392,812120101089506725772310945817),(1393,74357461157846294518423702),(1394,968378385771700374),(1395,84930876002923001273434120),(1396,17281748935912820717339926705188536328),(1398,84930876147055783683063816),(1399,732891939128536614101445804040),(1400,106393626023868793803636768),(1401,106115489988671),(1402,84930876002919152781393928),(1403,1121517267924459668),(1404,17281748935912820717348933904443293704),(1405,74357461274957479163379847),(1406,981902929958609095),(1407,7969952822025031950483),(1408,16913006689),(1409,8191327264457543311495),(1410,8523395679932774531204),(1411,102763306749625409193877529),(1412,9076653868811560542377),(1413,104465885880343),(1414,8302034751047723458720),(1415,136904298799257),(1417,9335178524913900683425),(1418,35893456252259126297394106196317880464),(1419,4990042282926429514369593045598345),(1420,9187451443335595761797),(1421,139104999669933),(1422,139102986404013),(1423,905307647540011140),(1424,136905708208329),(1425,4990042280206309504225034221305990),(1426,84628017489329076144701465),(1427,972865490711117959),(1428,1044942877837525140),(1429,135805256892580),(1430,84930285846742924660236313),(1431,1139548160316113061),(1432,136904701165639),(1433,9076770979996407218326),(1434,74357424264358147099312296),(1435,1842020078028251140),(1436,120960709206217),(1437,7121298999747663880337),(1438,1013430876733325513),(1439,7121303503347090104497),(1440,1139540463198052540),(1442,8302025743849005637833),(1443,8560158541147924627616),(1445,113945612209534162084184086),(1446,990910679573217413),(1448,8302034753247350333593),(1449,693273020434118519865450110998),(1450,1121489227089215624),(1451,16712122473),(1452,8302034751044501839965),(1453,9187491980684071280793),(1454,103065206037019005284663316),(1455,103366241099924),(1457,762606126184779812882075762717),(1458,8560239617486827618436),(1459,1139540462862344349),(1460,1139548159443738781),(1461,76472860084840646567043220),(1462,8302034751047723122833),(1463,16711876777),(1464,9076770979996205965462),(1465,8117414155483744403489),(1466,139102986543292),(1467,139103322087612),(1468,136905708183705),(1469,972894631594926228),(1470,136904768757913),(1471,9076798002144061571207),(1472,9076770979996205637767),(1473,930967483902603376592316440617),(1474,76473782453540939986329746),(1475,1139548159443738797),(1476,1130525566757953671),(1477,7969930301278451712136),(1478,933433389199311043900706537479),(1479,13872496536164938457144),(1480,117111478493331),(1481,127558852575396),(1483,139104060408019),(1484,1139529467276435661),(1485,8302034751047790502041),(1486,136905708208297),(1487,138554371571901),(1489,9187523502582458294420),(1490,103064173001319434529439752),(1491,534855084371945943980223701127),(1494,9076798003793396162710),(1495,7932955736241568268438),(1496,9335065929974743187652),(1497,1040432131183288470),(1498,959366238378950809),(1499,136903493345433),(1500,136904768684215),(1501,7969898756287098986646),(1502,8301940149613870915734),(1504,138552693751892),(1505,138555109671032),(1506,19608019702233996569353263451172159508),(1507,103366643851433),(1508,1040435979809603750),(1509,1121531562716569813),(1510,887308094182588581),(1511,3456776133505964242476671934652583634553421828),(1512,1842018980395655174),(1513,123709689569481),(1514,113643491687322916674248729),(1515,2353014557480190524965911041089556),(1517,20106967047813607907177487843408920596),(1518,16712122537),(1519,16711606441),(1520,255044967753976253774043537433),(1521,693273020434064477219409002513),(1522,116010624778388),(1523,869299194304913561),(1525,118211795820692),(1526,1067469673342738564),(1527,9076798001593970114583),(1528,106115422920873),(1529,693273020434010430175254290440),(1530,959382182840967316),(1531,136904768659609),(1532,1044931881915957381),(1533,7626485628130126933109549048455221),(1534,136904298537113),(1536,1139548159779242141),(1537,1130524467044843668),(1538,8302025743848468652185),(1539,7969754636150751002757),(1542,693273021577830176428195479560),(1544,118207768879236),(1545,3542202753600092471326),(1546,103366958002694580072947734),(1548,869283249305419806),(1549,93696104843579114092019731),(1551,7969961813278951940243),(1552,36573843389496063554945046),(1553,8301994206003069091976),(1554,117658348167263),(1555,12214804599),(1556,136353804632183),(1557,9335065929974877429893),(1558,999917878961578119),(1559,30830486416546749686530052),(1560,139104999932077),(1561,693273021577870709375000322056),(1562,136903694672041),(1563,92363339276341),(1564,886400735277397600362601693191),(1565,9076870067985174569126),(1566,1108016365720494249),(1567,9335183005420361162902),(1568,16712007734),(1569,16712130662),(1570,1906764406487444022121956890583060),(1571,1835073),(1573,999917878961954963),(1574,139104060407987),(1575,711654505246302225),(1576,1117009261793714201),(1577,4665253821764709466716842863304724),(1578,954848886466486293),(1579,8302025743298779947161),(1580,8781690621112601616550),(1581,8744747577974843482260),(1582,103367511432038389324652566),(1583,549710667369995835210221011076),(1585,1783478785128718412),(1586,9187334333253415149718),(1587,93090424349583742737989661),(1588,222854899623056136557652131844),(1589,11437373172956055117849),(1590,7646755650474334818982092440109076),(1592,972865490711109768),(1593,767558491468922935149192454185),(1595,693273021504043199033845661704),(1596,130869466852455905547681800),(1598,765073542712670575809599315990),(1599,1139540463197888669),(1600,8707908162161353261224),(1601,15100870713),(1602,135802303979684),(1604,7969952812676565639318),(1605,89466598545432033873960968),(1606,7969714099905612619911),(1607,93094261502034655320621076),(1608,487303957653347351237809667385279079661572),(1609,693273021577960781367145029640),(1610,6004316231097974687095264643186692),(1611,143617668984422448746939432964),(1612,693273021577830168731614085127),(1618,37480242601799905253621788),(1619,34438015136444261848777492277882973522422371876868),(1623,626461740068109465145184551058),(1631,16912425025),(1632,1572985),(1633,1139516820744962208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306178834d1719 0x7d443a40e997a2 0x222a089cc191106 0x21cc06e8b5f075a) (w 0x4440bb412581a2 0x1b60368254825f 0x1d42099c96707ed 0x277209ec89f14e2)) (q (w 0x38427188b90346 0xd5c4128b8e82e7 0x2b6427688d312b2 0x21cc05c821b024a) (w 0x1aa434d84cf0116 0x259a045caa90a56 0x259c1ff40b9874a 0x6cc1bf8966824b))) (q (q (w 0xed42d6899f07f6 0x34402180e51116 0x10e484820502b2 0x5fe6618bf112cd) (w 0x10041fd83d512cd 0x2a644b3882e8307 0x67e0c1819d874a 0x5fc4608bfb11a6)) (q (w 0x10c2768959104a 0x22b43808909040a 0x1aa434d84cf0116 0x238c55480010a56) (w 0x22bc07088608117 0x14ac26780e88343 0xef401e850e81d3 0x35459b8167007b)))) (q (q (q (w 0x1aa4267836903be 0x193c59441db8a56 0xf461941e18436 0x133c1b480d5023a) (w 0x2e4a01ec52b0d52 0xe443c140d58c86 0xab41d341e38716 0x22e381808a8427)) (q (w 0x217a11dc4270a1d 0x9564ee885901ca 0x34a11dc12d0475 0xee06f81670076) (w 0x22a069c0df03b5 0x86c4f241db8bb6 0x9f61b4839c84bb 0x133c3ff835714e9))) (q (q (w 0xda40e7427f8a56 0x163401d839c839f 0x15cc29586a90bba 0x1e7413f849d0246) (w 0x208c494882d0e92 0x9f201dc357171e 0x37c01e40d381a6 0x1a6c2388c13039e)) (q (w 0xf604585730a56 0x1c3c001818502a9 0x3a418984ef003e 0x133c1a680c105e2) (w 0x20ac29586a90d36 0x256441687210f3a 0x1cb2001c74d104a 0x14ac354869b0246))))) (q (q (q (q (w 0x5a41f5830c81d3 0x61608e8b5282ab 0x11fc3fc8bd109dd 0x9f62b98c130b8a) (w 0x2ec3f980030fdd 0x3042b9869b04fa 0x20944ac84cf0a56 0x7a40ff88908007)) (q (w 0x9fe0fa888e8177 0xd8c08e81c717b5 0xf7c144428b8d52 0xcec1db828f87c2) (w 0x2ecc486861d044e 0x170c287889f0222 0xa5617e849d0946 0x90c44580ef001d))) (q (q (w 0xebc4198c250b22 0x30c65740ef85fa 0x25dc0bf8c3f03fe 0x10426480ef1212) (w 0x244c2c284e31182 0x60a077c8d311c6 0xdca121c1ff076a 0x4f40fa80b98172)) (q (w 0x90c445828b113e 0x3bc07080951212 0x14ac34d850511c6 0x244c00088ad0116) (w 0x25643988d30dea 0x1d242de80d30995 0x2e3c4118929105a 0x11fc27740d386d2)))) (q (q (q (w 0x261c14a80d1194a 0x1aa434d84cf0336 0x22b404585730a56 0x3be37a89130002) (w 0x187411c821304b9 0x2ecc386890d0ece 0x4440908117002e 0x2f6c0b4849d0946)) (q (w 0x3740eb803d09de 0xbf4077888b0b2a 0x14ac354869b099e 0x1bd44898001115a) (w 0x2564416874911a6 0x208c4058929104a 0x2540698369171e 0x552077c08b10e6))) (q (q (w 0x1aa46538017003e 0x20b439087490dea 0x384277808b01a6 0x2e3c4128959099e) (w 0x55634d852b06d2 0xfbc14980a50111 0xd140c383c3034e 0x1aec122872b0e96)) (q (w 0x185c00b890d0e1e 0x19f41798169061a 0x319c0eb839305de 0x444090811702aa) (w 0xf424e84a30a1e 0x3840e784ef08fe 0x202c06980ef1182 0x1c843a989591252)))))) (q (q (q (q (q (w 0x209441187b10e92 0x2541b48b8f105a 0x1aa434d84cf10e6 0x22b404585730a56) (w 0x4ca01ec8d30002 0x222c0e083b50312 0x164453881ed0276 0x16e428285bf184a)) (q (w 0x8140cf408991a6 0x234c47180891212 0x244c00088ad0e06 0xf6045803d0dea) (w 0x37444584e30345 0x24a40748cc110e6 0x2094411874912b2 0xd5c4848b8f105a))) (q (q (w 0x1afc28288730076 0x1bd4489808b0b72 0x814660403b807a 0x76c484803b0113) (w 0x2960bf88e2812b 0x244c00088ad0e06 0xfea069c0950dea 0xf0c4718043191e)) (q (w 0x3be17889350e26 0xc4447183890031 0x9f40728c67092e 0x2564077889f0006) (w 0x20b4412879d0e42 0x25e41a680c105e2 0x242404a80d31182 0x244c01e803b03b6)))) (q (q (q (w 0x22c2c288ad0dea 0x14ac34d84cf0b72 0x1a6c05340038002 0x48c1ab8c208033) (w 0xf61d983f88077 0x2024189801f0bc5 0xb9c01e408b8d52 0x7c1488ac0807b)) (q (w 0x2564493831109de 0x20b441281270e42 0x161461f8976812b 0x34465784ed0186) (w 0x244c02084c90486 0x24743f289590dea 0x1aa434d84cf09c6 0x21cc01d88d30a56))) (q (q (w 0x29e4608001115a 0x27bc18e826b1569 0x227c55181f5047a 0xbf40538111023a) (w 0x21cc01d88d31182 0x1832053c001115a 0xfdc342826d04d6 0x222c17783b1067e)) (q (w 0x176454e85890116 0x24a4284882d0e42 0x13bc2018a711046 0x3845ea882512b2) (w 0x1aa429580190d36 0x2a8c11e81f5099e 0x3084088811d113e 0x234c0b680a706c6))))) (q (q (q (q (w 0x22b400188730076 0x2a6409e40198002 0x2a8c11e80191226 0x3084088811d113e) (w 0x234c0b680a706c6 0x22b400188730076 0x222a00cc8e30002 0x294554403b8b22)) (q (w 0x64460816d040a 0x22e4718001115a 0x60c37a819d1225 0x22b4610834d11a6) (w 0x2a62052c8e30002 0x252053c183149a 0xd3417889790182 0x244c02180a711a6))) (q (q (w 0x81405281110dea 0x64045816d0bb2 0x14ac34d84cf11c6 0x1c0c00088ad0006) (w 0x2ecc34988048003 0xd5c07440038c92 0x10e13f88ca8033 0x22e0fa80b90305)) (q (w 0x100404ac2e707ad 0x259c4fa40a597ce 0x2e62038c68814f 0x1aec3e08a331879) (w 0x34e14882108183 0x297c074c2e30761 0x9bc0be40ef8306 0x221c06e886e822f)))) (q (q (q (w 0x5562b3881e8267 0x61e44580dd10e5 0x316419d82cb1465 0xe12280031766) (w 0x62643a80dd10b5 0xbf41f1815d02d5 0x3be0ff80ee82d7 0x2eea0cdc47f1949)) (q (w 0x191c4e5419d8ada 0x69e10c8a008347 0x24c20e0c4c308f1 0x73e26784ef1406) (w 0x58a0edc9550ffd 0x26ec39642138246 0x1e5c3cd89590e8e 0x90e32c82888473))) (q (q (w 0x2f1c1018a010511 0x9dc13d82bb074e 0x86c03e864f048b 0x9b609380b884d7) (w 0x251a137c48f0cbd 0x16ec136427780ae 0x245448b8c1508a2 0x133c358823b084a)) (q (w 0x91610d82448477 0x29ca136cc790fd5 0x9ba13ec9970776 0xc94306860b054e) (w 0x9be10d864d1526 0x1834305803117d9 0x1a14344832104ff 0x25dc34186c48517))))))) (q (q (q (q (q (q (w 0x182c2078b9e8527 0xa5e14f8400852b 0x2e92157c1f513ea 0x242a00ac4ef002a) (w 0x2bb40b3410b8216 0xad600089108563 0x311c15bca8511a5 0x234c54289088573)) (q (w 0xb563268c4085a3 0x193410d828b0d89 0xad216dc15505b3 0xbee46982dd97be) (w 0xc265af820304fd 0xc2e365856b1211 0x55410d827f04dd 0x138c36286851212))) (q (q (w 0xb6c623426f8c9a 0x15ba194c2b509c6 0x138c16d43558ca2 0x9be13782b485b7) (w 0x207a1b0c4e305b1 0x86c64243698ada 0xd8432886c506e3 0xad416d88db075e)) (q (w 0x244a137c26f0652 0xca613782db8df6 0x311c47183af06e1 0xca416c86510d8a) (w 0x138c15a826f0bb2 0x16ac23c426f9182 0x19641eb43298b3e 0x5921b0c6ef07f6)))) (q (q (q (w 0x8e4635405b80b6 0x1f7c39643718246 0x1e2c3c889290e8e 0x31921bac92506e7) (w 0x2a2c2844377851e 0xe5e091837486ff 0xd1c4e4898318cd 0x89c198439d85e2)) (q (w 0x24a43e3823a873f 0xdd211dc7d90fba 0x521bac0e10d46 0x1cd43ad8211003e) (w 0x7e37d8904802b 0x84609186b106e9 0x233209ac1350681 0x218a1bac6ad0d62))) (q (q (w 0xede15a86fd17fa 0xad41db8bfd10e1 0xe5410888d2876f 0x1a8c1cb43bb84de) (w 0xacc00a439781c2 0xe644ae8c6b0662 0xe5c1b98239071e 0x230c35882f10246)) (q (w 0x133c16e89f70776 0x384351830704ae 0x6a00ac26f076e 0x73c62287f308fe) (w 0xf1c1f384f1141a 0xe441c5823918d6 0x1ac409182110726 0x23841ad8bdf11a2))))) (q (q (q (q (w 0x17641db80e1002a 0xad413786a3099e 0x1bf437d88da802b 0x2af200ac913002a) (w 0xcc415981b90732 0x31ac592892518ba 0x1ac417881230696 0x1f8439087490f3a)) (q (w 0x21ca00dc7d91252 0x252c5b742dd8616 0xb7632682dc8617 0x31aa1c7c6fb056a) (w 0x84411c838915e6 0x38435181230696 0xf0c0e283fa876f 0xcbc4df83890777))) (q (q (w 0xd2c21282110472 0xdd448682f10246 0x19345ef81a31882 0x23c21dec0e10d46) (w 0xef448483cf82aa 0xe3c15a801504de 0x15bc3288c40877b 0x13b400d83d196de)) (q (w 0x3841de85d90b1e 0x1414271838f02b2 0xf9413786a3099e 0x2af200ac2b5002a) (w 0x6e19882b30522 0xc2a00ac0151225 0x14a429382b50002 0x247200ac0150a5a)))) (q (q (q (w 0x4ac2df8713137a 0xef6403891c871f 0xf4e11b842d1415 0xecc1d283d70249) (w 0x20e2052c1ed014a 0x267c1da812585c6 0x103c05e86ec87bf 0x1c8449240bd8cae)) (q (w 0x31741de83e70fd6 0x1ac41ad80e1188a 0x2c921dec12305e2 0xd6c0eb8c670f1a) (w 0xe4449243e185e2 0xf141e3897f09e2 0x24bc50687410996 0xd460ef83510b7a))) (q (q (w 0x2832141c2910505 0x24ea148c59103b2 0x1f4079819d18e2 0x66a079c1e50ada) (w 0x25640b184ef03ae 0x11143f587e50e92 0xd6c35184cf182a 0x38408e85c10b86)) (q (w 0x6760d1890c8337 0x79615a870705b9 0x18341c8c403039d 0x1bc410583e70d16) (w 0xe24326895d18d6 0x16b410883730472 0x222c07083470d46 0xf1e09186b107c2)))))) (q (q (q (q (q (w 0x1ac435184cf06a1 0x48c1de80e1068e 0xd441e3890886a3 0x5413782fb03ca) (w 0x74c2f24015856a 0xbac2c284b910ae 0x2724445899f07be 0x1f9449489590ff6)) (q (w 0x29444f8c25127e 0x1094267850511c6 0x68c48682d504de 0xda447841d390e6) (w 0xb740e9887303cb 0x15c1058b5483a7 0xcc40b2895d044e 0x1fac3ce87490e42))) (q (q (w 0xbc407084cf0a1a 0xfea16ec34b0246 0x79c4ed8095812a 0xda61da8c2505f7) (w 0xa4416e888b11c6 0x133c28281230696 0xef635680e10d46 0x56428284e307a2)) (q (w 0xda444243c78bb2 0x48c1a582dd0522 0x1a8c26785050d62 0xa460d188dd01c2) (w 0xb7655683551869 0x68c1e382911199 0x14140ac85d905ba 0x254200429189c6)))) (q (q (q (w 0xedc1c48124812b 0xf3c5eb82110b0a 0xd2c35880e10d46 0xa4448488e304de) (w 0x2520e9c26f03a6 0x74c486409583ea 0x28ba0e9c2d50346 0x274428642118ada)) (q (w 0xb7609683d28523 0x30021aac2bd1071 0x26ec2844369876a 0xf1e4c284ec876f) (w 0xeda1e7c21111e1 0x1c3c3cd840518c6 0x8ec16e89b709d2 0x133c17882310692))) (q (q (w 0xb7621286ad0d46 0x1f9c03287c713d1 0x16fc410850910ae 0x12e416e8a7111a6) (w 0x18fc48686ad084a 0xf0c15e88390b0a 0xed44cf81f707f6 0x133c456888b1212)) (q (w 0x3941e780d901ce 0x27a206cc7e30d8a 0x74c06c40e780ca 0xf5c095889e81b3) (w 0x1bbc14e83fb1416 0x267c0fb82f10462 0x234c3f48425076a 0x1adc62188ad1116))))) (q (q (q (q (w 0x3941e780d90d06 0x36618381d3099e 0x24a453885bf1229 0x161427687d90476) (w 0x7dc1fd82bd1072 0x215a0fbc4cf133e 0x39c612829d948a 0x1f7449487c7122a)) (q (w 0x7dc44589c90fb2 0x109435184cf0a0a 0xe452640e78972 0x24a44698111122a) (w 0x16443ec823b088a 0xed454c888b1392 0x18fc48684b901ce 0x133c28288ad1212))) (q (q (w 0x1f8c36283cf0d46 0xdfa01cc1d301b2 0x1e2c1ff8929057e 0xecc54c831107ae) (w 0x227c0f683610712 0x8c450581110256 0x234c3f4842505e2 0x1a9435b8c43115a)) (q (w 0x3641e780390d06 0xc1c0e984cf10e6 0x2cba01cc8e30d46 0x15b452140d98d1e) (w 0x22ca073c8c111e2 0x21cc07383af0422 0x36418f40e78072 0x36636288c1064a)))) (q (q (q (w 0x3640fbc3af1181 0x3644b288c081b3 0xbfc52040d983ee 0x8ee1dc82890dae) (w 0xfec20082bd1182 0x1b1c0b781f70d8a 0xdfe0958a9085bb 0x310c469889f0462)) (q (w 0xd841fd83c3115a 0x138c4608a4302de 0x1adc34184490a0a 0x36443981f705ba) (w 0x238c01c81d301ce 0x4740e88bc48073 0x39e0ee8be281b3 0x15ba0b7c35f1159))) (q (q (w 0x1b1c36282dd8c96 0x56428284e3076f 0xdc21e7c5d90072 0x5921b8c0e10d46) (w 0x1fac4ae874904b2 0xbc448e83730522 0x38435184cf0246 0xf4e136891c87a3)) (q (w 0x30521f0c831116d 0xe94174426d84da 0xf6c0f8882107fe 0xfa6033826c87cf) (w 0x81c66182e50475 0x2b9c0b2423b875e 0x23ac0918231109e 0xfae0ac8629118a)))))))) (q (q (q (q (q (q (q (w 0xfb619e87111669 0x2af206cc5bf01b1 0xe5c4ae8229041a 0x8e41b98331065e) (w 0x1ac409182f101b2 0x1fda1f7c0e10d46 0xebc18f43f78252 0x2772210c68f1182)) (q (w 0xc92213c3b5075e 0x1bbc46086c50c06 0x108621380d10842 0x9821f7c35307dd) (w 0x215c49c80e71412 0x34406c889f1492 0xebc642831f0416 0x8c41a983ef1182))) (q (q (w 0x1adc62188ad11a6 0x74c1e786890d4a 0x107c4df40d98072 0x243455e8a530372) (w 0x83411382310452 0xdcc11c895d0662 0xbc41b8839707a2 0x38435186b10246)) (q (w 0xdc60e9803902de 0xecc54c82bb13e9 0x29c409e889f0676 0x24341368111023a) (w 0x28c431f88f107c2 0x4f648488d30d8a 0x133c070816f06e2 0xdc606c803903a6)))) (q (q (q (w 0x22dc1f5826d1219 0x1b1411d8a310c7e 0x48c21089091182 0x36401c84cf064e) (w 0x108409e423b86e2 0x36401c84cf0476 0x320c1db413d86e2 0x74c28284e3027a)) (q (w 0xcc209ec03902b2 0x48c35182f10472 0x28c41f488f08477 0xda4091888b01ba) (w 0x310c48488d31906 0x133c09e86830d6e 0x22b406c803903a6 0x1c84186403983a6))) (q (q (w 0xe601c88e281b3 0xe209ec0e10475 0x159c46241d396ae 0x15b4452423b9196) (w 0x7921b4c63110ba 0x18cc1b488730c62 0xe43168c430d96 0xef446941e583a6)) (q (w 0x18cc62143698d6e 0xfec0e289be86e3 0xcc41c483c30c26 0x8e41b9831118d6) (w 0x1a8c09182f10696 0xda411d43b781c2 0x1a941db88a10c62 0x18b43658c430d6e))))) (q (q (q (q (w 0xe40e981e506e2 0x22b44b588c083cb 0xe41b881e50d12 0xa7c112403983a6) (w 0xe601c88e283a7 0x16b41ef41e5856a 0xda601c8910856b 0xdc620a82230c19)) (q (w 0xfe21dbca9907f9 0x167c37843bd85c6 0x18e445243cf8daa 0xf7e31c88ac87a3) (w 0xad46388183142d 0x25841028385177a 0x23c403e80a51212 0xc1c28284e30e02))) (q (q (w 0x9e403e88f0814b 0xecc1d289670482 0x243431683df014a 0x2961b481e510e6) (w 0x69c4b3824104e9 0x60e2ff8bf10436 0x22ea0d3c62d1182 0xf7c0d388eb04d6)) (q (w 0xda40f280a510e6 0x2961b481e50c6e 0x2941b4862f0001 0x7b409d8a4c814b) (w 0x6ac04380848277 0x1ab4118813c810b 0x4f60888bc4810f 0xff20d3c6390001)))) (q (q (q (w 0x4740214125824a 0xf641de40438246 0x3840d088bb0182 0x71455f41a182b2) (w 0x257406989248357 0x102c3dd87631182 0x43c277801708fe 0x1c844ac874307a6)) (q (w 0x48c40e87eb0fca 0x1a6c35484cf06ae 0x7141b1813c802f 0x23c448681a10006) (w 0x5c469819f1182 0x431786a907be 0x18b40c1890c8007 0x431788ad002f))) (q (q (w 0xe0d3800301a7 0x22b2087c15902e5 0x283209ec369034e 0x230407085db0bc2) (w 0x48c1ab869b099e 0x5ce05283690006 0xe5c4ae801b18d5 0x1a6c35483730472)) (q (w 0x2304178812306ae 0x6e41c880d48037 0x24344ae8c6b0416 0x6c1ab869b1182) (w 0x1a6c35483730472 0x18bc052812306ae 0x42828173021e 0x2941b480030b72)))))) (q (q (q (q (q (w 0x302001c13d0072 0x234c48683f905c6 0xf64060890c8037 0xc31788d30036) (w 0xe09e83690002 0xa00bc62f002d 0xe1b481a701a6 0xc3200dc0d91059)) (q (w 0x1f7c00c40398f1a 0x1e2c3c889290e8e 0x18bc45d4019924a 0x277400c88c08183) (w 0x661c483af076a 0x1aa41b183730619 0x2a44c481110d36 0x8f413a820b1182))) (q (q (w 0x641ef896711a6 0xe24000862d1532 0xed44ee83a50766 0x2941b48003075e) (w 0x6610d83088007 0xda400086370005 0xe1a689628003 0x1bc2000c00111c5)) (q (w 0xf145e740a58b46 0x1e7463982351836 0xf1c3f0820d041e 0xd6435184cf09da) (w 0x3242069c23105e2 0x78a06ac2f505e6 0x1b5c12140d98e2a 0x4f63838000821f)))) (q (q (q (w 0x4f44788a311211 0x60e108887282e7 0x686376868b1901 0x166090805907a5) (w 0x27f20d3c1df1889 0x43c37941b983be 0x2102087c3a90de2 0x28b464987f70716)) (q (w 0x1d2416f806700b2 0x1fac39087270ef2 0x1f944ac84ef080e 0x1a8c21286ad0a12) (w 0x49c06c4059899e 0xbc438e812d0622 0x1644398a8511a6 0x1c844ac84ef080e))) (q (q (w 0x133c28487eb0fca 0x109435686a30002 0x4440f482c480b3 0x66c13688d3113e) (w 0x1b6c2678067010e 0x43c15680590b72 0x243409e89090b5a 0x21e0008c370f92)) (q (w 0x21c439856b16a1 0x43c15680590b72 0x243409e89090b5a 0x21e0008c370f92) (w 0x198c116880f0c39 0x133c28480590fce 0x16621286ad0c76 0x8b43a0897f07ed))))) (q (q (q (q (w 0x9b451581690242 0xe4c16f806703ae 0x34c5ac889e81b3 0x15ac15b86ad0396) (w 0x1642dc80d910e6 0x1a8c26780871116 0x243409e890905be 0x1660008c370f92)) (q (w 0x1fac0ba877901c5 0x16e414885090222 0x234c2f982f10462 0x15ac54281f90b5a) (w 0x38407288731116 0x1ab4212805901a2 0x2434484863b05be 0x4f40008c37099e))) (q (q (w 0x202cc8ad0f92 0x294c4864087988e 0x28ac20f8425044e 0x34e16f81df0372) (w 0x1660b980591181 0xc3a06cc5ad021d 0x17413340e3841a 0xb60168490824f)) (q (w 0x289209ec5510869 0xbf450d41738a9e 0x66e2a48c2a82eb 0x25e20dcc6b11835) (w 0x1a7400141cb8d3a 0x78e1f88b3e8007 0x31ca0f2c69d1705 0x1abc02541f98d5e)))) (q (q (q (w 0x8d62a088268097 0x31b2120c52d1889 0x1ab451c42438d46 0x73e29681ce84d7) (w 0x9b2148c527071d 0x1804365426d8a6e 0x1bb42ae868709f6 0xad652886830b4e)) (q (w 0xa420fcc34903f1 0x5c1ef42918d62 0x19cc20481ce802f 0x6e419887bd185e) (w 0x294c1288227006e 0x16ec39f841f0e3e 0x69c49889bf0b7a 0x242443981df0246))) (q (q (w 0x1ac41a789531442 0x184400088d311e2 0x22b42ff863f0d66 0x69e0338c0c806f) (w 0x294c11382df1459 0x24a450387ff083e 0xd3c0d3873f0e8a 0x21cc5148c46839f)) (q (w 0x133c469863f039e 0x22b401b86b30002 0x30c19f4037947e 0xc7c10f8109051e) (w 0xbf435b89e513e6 0x23c45278c468213 0x4220e7c6b70002 0x97c44f83a701b2))))))) (q (q (q (q (q (q (w 0x24241368111023a 0x21cc1b280d300ce 0x22b40e782b90d6e 0x133c2718327121a) (w 0x34e01b80590002 0x17c40e285b90481 0x16b44218bd30bf2 0x19cc02f81ba8213)) (q (w 0x281c0dc833104ce 0x1d1421689590e3e 0x24c44df87410e7e 0x159c084888b03ae) (w 0x48c31982df188e 0x41a78231099e 0x426478818311e2 0x60e033812304d9))) (q (q (w 0x1de444f827704cd 0x11143f081110256 0x21cc31a8231126e 0xdfa0e7c4cf0306) (w 0x90646985050792 0x129c2f986570155 0xc6c09740ab8dda 0x1074339860f1416)) (q (w 0x161437585ab039e 0x227c0f788a30156 0x1a143448a430482 0x21c3f1856b0d06) (w 0x18d40c1887305be 0xd3c0848449084a 0x243445688d30462 0xdd400084cf09c6)))) (q (q (q (w 0xde02c803701a6 0x52055c6030de5 0x462080d38c5a 0xd444604109806e) (w 0x227a097c9090002 0x222c478887301e6 0x4bc484839d0522 0x23c4178834702aa)) (q (w 0xdc26781091182 0x55462340f38002 0x3cc27182d90002 0x18c40ce40f3806e) (w 0xdc0798001002a 0xde2cf8478802b 0x21aa079ca3110c9 0x21ca084c8e90422))) (q (q (w 0x14b42938109161e 0x14a447880150a52 0x25fc6474015802a 0x5600a89108213) (w 0x1cfa097c8130c35 0x266c0bd41558e46 0x2804307845f082a 0x17b432c86ef0d16)) (q (w 0x10041fd83d50152 0x76c33e8a0a8307 0x21aa0cec1230d62 0x844043852d0a4e) (w 0x149c29488e8839f 0x73e48881cf010e 0x61a0edc9f110c9 0x2732128c0d104fa))))) (q (q (q (q (w 0xcd2136c4790cce 0x5213bc2310c6a 0x94602c81cf04a2 0x7bc494801302ed) (w 0x904130889f0ee2 0x29b4486823105be 0x320c26784e3115a 0x82c15c862d0ad6)) (q (w 0x84452386890642 0x15ac54286c70d96 0x73c00a80d104a2 0x3ca009c0590002) (w 0x14a429688f10422 0x1b2a009c013039e 0x4c488405994da 0x21cc3a180148027))) (q (q (w 0x3cc5fe808681e7 0x14a418540878026 0x3cc0ac80870a4e 0x105403840878026) (w 0x3440f08817048a 0x21c00080d3002a 0xb6200ac8f10026 0x21c27180150892)) (q (w 0x37444240158026 0x14945b7407190da 0x11e2009c013002a 0x4c48840158cba) (w 0x21e31b83d08027 0x4c29587030001 0x4e0a4800e8003 0x23aa069c68b0de1)))) (q (q (q (w 0x16cc5b340f38c5e 0x73e0fd8a5e8293 0x20e20f0c02f0a05 0xa220f7c3fd05ca) (w 0x2740e142418496 0x105c30742458b9e 0x196405442518cae 0xfec1aa840084fb)) (q (w 0xade15e82888523 0xae62ff821d1431 0x1a3426d8b69020d 0x156c2d38b3d0a06) (w 0x19144d542c58822 0x14e438c42d98d66 0xc2620b847885cb 0x7ba185c1ff0521))) (q (q (w 0x6dc62d89210152 0x31fc3788c03076a 0xcd62d983b503fe 0xcca185c3b50615) (w 0xb8413343338246 0x25e04b80b0868f 0x1eb2058c12d1565 0xb0c54c412d8152)) (q (w 0x24421a7c3ff0802 0x149402c43518a62 0xf0c3ce81f880b3 0xd44297805886ab) (w 0x5c60b886ca80b3 0xd462d084d909f5 0x58a1acc7011221 0x48c178823102aa)))))) (q (q (q (q (q (w 0x58c3c6800286d3 0x15fc0cb4373869a 0x3c04f81c3037e 0x27e5a684fd01da) (w 0x143449986710621 0x1d0439f897f1252 0x4841fb419782c6 0x7641b441bf81b6)) (q (w 0x18c476436981b6 0xd24456437f90a6 0x58c33b866e8693 0x24a44914197832e) (w 0x195c23c438b8e7e 0xe4605483ec871f 0x227c4398be111e1 0xe601c8168872f))) (q (q (w 0x21ca1cec5b316d1 0x11521d4c8d30696 0x19c459643bd9302 0xcc433d812e878b) (w 0x13e4215412f9416 0x2a6411283d7013e 0x5dc55083b3074a 0x4ac44f81ed06c2)) (q (w 0x29b4212812f0222 0x18b41ce823105e2 0x1a9462188d30fd2 0x1b2c34186850d0e) (w 0x21cc2b28b7912e2 0x311c471835900b2 0x26aa04fc8ad0bb2 0x109434188f114da)))) (q (q (q (w 0x8c4445812f073a 0xd6402c863306d2 0xd8609182f10d62 0x107c38f839f0c4d) (w 0x7640d383bd0e7e 0x48c17886b101b6 0x1b54136439f80ce 0x524087839d0cae)) (q (w 0x18fc1cf888b0b66 0x23c431d84b90bfe 0xd844868c4305b2 0x311c471835900b2) (w 0x2c2c516426d8bb2 0x1f2c0ee8779077a 0xf9c4f588571272 0x24341cb842507b6))) (q (q (w 0x23c403384b90c7e 0x1b1c36285610c5a 0x5bc13688d30d6e 0x238c456809f02b2) (w 0x1764623835900b2 0x9b62b28b6e813f 0x215a1b0c561103d 0x18c13cc27905d6)) (q (w 0x222c0ec83bd00ae 0x19345ee8683073a 0xbc4091812f044e 0x18c413688730d5a) (w 0xd8447884250972 0xe5e47181a3121a 0x24a41f38c250a15 0x58c031873f10ae))))) (q (q (q (q (w 0xdda1cfc505077a 0x47444f8a71007a 0x73a01ec8d30222 0x36c42b888b05d6) (w 0xf41de839f00c6 0xe5c469819f038a 0x12e4318826d10e6 0x24341b088f1084a)) (q (w 0xea201ec8e30346 0x164136803d17be 0x27c2ec8c4706b2 0x15940b8403d9182) (w 0x1c742ef83bc813f 0xd4c091842500ce 0x67433f812e82e3 0x2b6427a80aa833b))) (q (q (w 0x5c44698041155a 0x23c431d87c9121a 0x238c1d78a690ac2 0x22b44458c4703b2) (w 0x1642ec86db10e6 0xf404f8625060e 0x13d4149404186b2 0xebc5af864d1486)) (q (w 0x16462388e280b3 0xf41ac80410bb2 0x36c19a888a807b 0x32641fb404181a2) (w 0x16641687490e42 0x48c63581ab17b5 0x2f54416879d06c6 0x2022055c6a90a72)))) (q (q (q (w 0x1bc4445838901b6 0x36c0014171873a 0x14e429a88648007 0x676091819c8357) (w 0x67201ec03d1211 0x10940ce41cf8462 0x1ac04b42938462 0x3b41748097801e)) (q (w 0xb41d28a99098e 0x30c459e8b4d09fa 0x13641a886f1073a 0x17e45cc84790daa) (w 0x33042d3855f040a 0x1a7402c8bd4805b 0x222c46082ad01b6 0xe744bb83891532))) (q (q (w 0x14e435485a70de2 0x2d0418d81d280b3 0x140432b8251005e 0x1a3436a830908f2) (w 0xf7c43980590d16 0x169c660802d115a 0x30120e9c03d1906 0x4440ad42518abe)) (q (w 0x56e0b48165038a 0x1bc43468b6b15b9 0x10f431543358b4e 0x592126c667049a) (w 0x20b43a48721037e 0xab406d869d17aa 0xebc54c888b1182 0x14e43548389076a))))))))) (q (q (q (q (q (q (q (q (w 0x31ac1dd8166837f 0x1040ad43518246 0x1d241a888d30152 0x23045ea882d0f3a) (w 0x196434785390d52 0x23c403381bf1682 0x169c02c868d167a 0x10664188ad10e6)) (q (w 0x10940e7839111a5 0x3c4007824d121a 0xa240208335020a 0x19c0df8b410cb2) (w 0x1a3c36b8b3d11e2 0x14e4341868b0d1a 0x22b41ef887300b2 0x320c0e98cc104a2))) (q (q (w 0x106354803d0b4e 0x222a02cc63701e5 0xe241da880901b6 0x227c0c2888a81e7) (w 0x1d24469808b01de 0x1aa41b18bd5105a 0xe3c5a0415b8a72 0xbc40b880f30daa)) (q (w 0x1a3c18e41858b4e 0x6fe1d789770436 0x1aa4460818502b5 0x6fc01688730a72) (w 0x61601e85a70082 0x23c448682b90589 0x74e31686370c5e 0x169c01681bf030a)))) (q (q (q (w 0x222a016c041007a 0x2ac09280db03fe 0x1b5c63589670786 0x20b40b880f30f3a) (w 0x1a745ea815b05e2 0x21cc29c86a91182 0x1040df802d04a2 0x74a055c03d0b4e)) (q (w 0xb412880ab002e 0x3304020803d0b4e 0xb60618106802f 0x69a00bc0171221) (w 0xd4c0e740419422 0x1a345d840ab8d5a 0x4963418bca81e7 0x2d04378860101e5))) (q (q (w 0x2e5c5d840f38b4e 0x56e2d38309071e 0x169c37880f30249 0x18cc47541258aba) (w 0x18c445441718c76 0xf20c2c171114a 0x305200bc017056a 0x1ac4149403d8cfe)) (q (w 0x23f20e7c6350a6e 0x23f200bc001002e 0x1f2447b41d38002 0x84e0ec8212849b) (w 0xa4e208856309f5 0xffa15cc24f1791 0x80405b8401154a 0x11a205bc2eb00f2))))) (q (q (q (q (w 0x10442b1807d0c9e 0xb1632789a880fb 0x23c2009c1430025 0x3ec5b243358c6e) (w 0xae015822486a3 0x2c221bbc403152d 0x1a543438a9907e6 0x4740e381668723)) (q (w 0x88c20d860e872f 0xe7e56a86c0873b 0x58a1ddc9ad09d9 0x325a1e3c53b01c2) (w 0xd4427d42298452 0x6c36043518a06 0x6e34e835d0726 0x1a7c0728b5d1539))) (q (q (w 0xb0e1618a6286bb 0x6421c9c6851361 0x6f4064837b035e 0x3a1e9c6f107a3) (w 0xf7e2e6845b06e2 0xf9e23a8477098d 0xefa1f4c59f167a 0x1a143788c3107be)) (q (w 0x62c0c68bad0a36 0x7a436a899307a6 0x167c2f885f303ea 0xfa626c83e887bf) (w 0xf7c26343eb91f2 0x11dc1f580011202 0x17cc0f985f108ea 0xc5452743df8b3e)))) (q (q (q (w 0x17c41ef801707ce 0xf7e2cf85f303e6 0x116c5d68a5d1655 0xf9e2e6851b08b2) (w 0xf9c1f5c70311b1 0x62c2f883df002e 0x7a40c683bf037a 0x1bb415385f303ea)) (q (w 0x131c36a859f0de2 0x17cc0f9847508ee 0xfaa0c5c59f0be2 0xf7c00b818b1326) (w 0x62e2cf85f303ea 0x1bc41bd80c502f1 0x264c1e9851b08ba 0x17cc2f8818b0daa))) (q (q (w 0x17cc2ec88ff0b3e 0x448141bd8b3e 0x7ce08d8bda83d3 0x2f540b1811b1231) (w 0x1d1c41288730a82 0xefe186879112fe 0x304457854103e5 0x30634d83bf10be)) (q (w 0xefe1b1834d10c1 0xefc42f8357115d 0xe24105889f0182 0x116422d86f10c1a) (w 0x95434286a50d7a 0xf4c4bb851d0a36 0x13142f981c50412 0x6bc37840c18be2)))))) (q (q (q (q (q (w 0x13744c9813d0182 0x1b5438181bd03d2 0x167c000818b0be6 0x146c00684428183) (w 0x1bc41bd83d10322 0x150429e8864827b 0x6f600083ea835f 0x4f435c83d31759)) (q (w 0x7f40de8993027b 0x11dc06084c7040e 0x17cc2f886d508ea 0x4f2060c18b0b3e) (w 0x167c2f986d508ee 0x131a09ec9930316 0x11d423b813d03fa 0x4f62cf85f10be6))) (q (q (w 0x24420dec0011206 0x3040de81fd9462 0x6f600b88d88183 0x312104c01711e5) (w 0x1364546858306f6 0x1bc4104859f0daa 0x167c2f986d5027a 0x23f2062c0c10316)) (q (w 0x31406084c507d2 0x72060c59f0be2 0x1b545c2401d864e 0x2a45718288818b) (w 0x148c2218b87027b 0x34064818f019a 0x11dc0fa81ff018a 0x1b5435e89930b3e)))) (q (q (q (w 0x171c060855109ba 0x33409e8442818b 0x32623b800d031e 0x3240c8837b0b35) (w 0x1af428b8c310152 0x264c06085510daa 0x2e12064c5c70b3e 0x1b540648523028e)) (q (w 0x167c26e86bd1326 0xba41db40c98b8e 0x5340e184c70136 0x11d423b818d07b6) (w 0x26c5b480c88137 0x3042a889930daa 0x3142e3859f0bea 0x57c17787948137))) (q (q (w 0x4b41258111067a 0x3261708a2a818b 0x26e00b809b1205 0x33656c83af0391) (w 0x29da0c5c96707f1 0xcf419d86830186 0x2a41fc82ed0e22 0xbc17e83af043e)) (q (w 0x6364188ad115b2 0xaa0c7c4310a31 0x12543798a970766 0xae260840f0cae) (w 0x66c16b85cb02b5 0x26c48184d70a92 0x2dd20adc01711fa 0x5720c8c4790652))))) (q (q (q (q (w 0xbf42648caf028e 0xf540ca41c98d7a 0x137c0a3833f019e 0x1bca067c6bd060a) (w 0x28c28e85e9002a 0x17bc58e40158aa2 0x17ac02985cb0a3a 0x67c35e809b002a)) (q (w 0x150462888ec802b 0x543468b1a80a7 0xcfc0ae834107e6 0x560cf86bd1766) (w 0xb5e1f989891531 0xb5c5898a7b0de1 0x1af400a868f0d2a 0xcdc0c54015833e))) (q (q (w 0xe1c4b3418b8606 0x64c377827d07f2 0x62c04d808b01de 0x85c01082aa8317) (w 0xce458e86e7001e 0x1b5c4b383f90152 0x3bc067814f0316 0x8600a809b0116)) (q (w 0x11e425884af0599 0x16ac2f485ef0a32 0x129424584788317 0x14a10bc5190be2) (w 0x18c478405389c6 0x172c1c742d790ae 0x3a10bc18b042e 0xc4219bc62d17f2)))) (q (q (q (w 0xdee34d88c106c6 0x162c27280d70171 0x125c4fd80850852 0x195c23c84bb151e) (w 0x214c47687c11216 0xdec45e894d110e 0x1d143a7897f0f8e 0xb5c0b087410e7e)) (q (w 0x14942a88517066e 0xbbc0c58c4d042e 0xe44156823d067a 0xe241f983f51532) (w 0x54088814f0042 0x72400589dd019e 0x22c0cf8831038a 0x26c1f285d901de))) (q (q (w 0x25bc35e815b09c6 0x18dc031839e802b 0x5600a88728043 0x54045c1e902b5) (w 0x7541408290802b 0xf6c36d81c5039a 0x2a2067c3d91532 0x3be1ec8a99163a)) (q (w 0x53e2e58551031d 0x22f410586a313bd 0x1bbc345818d0c1e 0x161441a84030cb2) (w 0x1d044bf895901de 0x25bc06c813302d2 0x54641815b019e 0xf6454c80a90116))))))) (q (q (q (q (q (q (w 0xb4c11540cf80c2 0x23b420280b912da 0x1344188814f071a 0x13b433f84cd09a6) (w 0x25fc4ac8a070252 0x5a441a87410e8a 0xca4443849703aa 0x1a8c03085850b5a)) (q (w 0x1c4419e40d981c2 0x1bc41fc868f1072 0x242c119834681df 0x56c35180c507ee) (w 0x33c045896f0d7a 0x1d14503874112fe 0x5464181d502d2 0x22f2062c2ad00c2))) (q (q (w 0xecc54c80c5075e 0x221c09980ef0712 0x25bc35e815b0616 0x22f2062c0cf0116) (w 0x31406c80cf831a 0x1af400a8c8302b6 0x20c4045896f10a6 0xb844208266818b)) (q (w 0x242c1568085071a 0xe1c32c86410512 0x25fc094874f0dde 0x2a64156808481b3) (w 0x9f406c40858712 0x35c50380850dde 0x1d0439f87450e9e 0x22f4429806102be)))) (q (q (q (w 0x81c4a68011058e 0x3c6578193038a 0x5343468695099a 0x2c0c62585f70222) (w 0x12f40518431029e 0x221c09984970b96 0x17642c285ad0652 0x320c271809b07ca)) (q (w 0x31402985250d7a 0x22c4b780151156 0xc1c015401182b6 0x26c0088b4508f2) (w 0x314292815b00a6 0x22c4b780151156 0x22c4b78015019e 0x2f45a284788023))) (q (q (w 0x22ac31d88ed0aa2 0xb1c00740618c5a 0x12f42188b031896 0x23b2042c5cb0aa2) (w 0xca404280c58c76 0x44316809b00c2 0x25bc00a88ab10de 0x26c23c40118116)) (q (w 0x23a042cc7f0cae 0x6640da81b30052 0x12fc2528523029a 0x1b5c04285cb0bea) (w 0x1bc432b86590d1a 0x26c1da8c7f03fe 0x211a014c08b0d7a 0x2f6c627884516a6))))) (q (q (q (q (w 0x21cc360882d0e92 0x90431540858d4e 0x53404240cf8bfe 0xd45b285230222) (w 0x20dc18684030416 0x1b0441688250e42 0x24406786530d4e 0xa441c483a50766)) (q (w 0x12fc25484a50102 0x1af464185f5010e 0x440d7869b12de 0xa412a84e30016) (w 0x11cc0ad8015031a 0x2292040c08b0b96 0xe7c042c8490c52 0x35e04388730123))) (q (q (w 0xc4427681a5015d 0x1d144bf89590e62 0x18a425d81690e82 0x222c478893910ae) (w 0x19dc33a8873115a 0x2040e2820701ae 0x440d7869b1906 0x540c6802904aa)) (q (w 0x4243a0408182b6 0x18a432b81690de6 0x19dc43988ad08f2 0x20dc1058376815f) (w 0x1bcc3908389061a 0x79432b882d104a 0x6bc42e886508f2 0x100c390806881af)))) (q (q (q (w 0x18b43608235105a 0x1bcc1c483b30342 0x1a606b838f0d36 0x215a06bc255035e) (w 0x2bc439888b03aa 0x9540d7869b01ae 0xecc28a813c815f 0x31342fc85f5074a)) (q (w 0x11e432b84c30de6 0x22c35e809b0d4e 0x2bc03482070022 0x6bc641809b0102) (w 0x63401482550022 0x2c00e815b002a 0x540c684e30052 0x634460400b82b6))) (q (q (w 0x2b4c276401d802a 0x1dcc50389591052 0x91442b40298d36 0x5a40e381d5113e) (w 0x11e43f080670e92 0x19d4276888b11e2 0xba442240698d36 0x4c418181c7039a)) (q (w 0x99c113803f068a 0x1d24193839f02ca 0xfe16786c1105a 0xff401f806711e1) (w 0x19fc26988090712 0x90c4ac820f09da 0x1a6c03486c1104a 0x224a014c1af0052)))))) (q (q (q (q (q (w 0x594033887d038e 0x1b045ed882d0e92 0x222c0e3889e807f 0x53401f8675141a) (w 0x2762034c69b0222 0x227c3f08067038e 0x19d4276888b11e2 0xf841cf40818d36)) (q (w 0x1a401483db0102 0x16ac00e88ad0d7a 0x1a6c641808b0136 0x2c2d682550b0a) (w 0x6bc0008015031a 0x2262057c15b0022 0x2a456586591536 0x35e1ed83270262))) (q (q (w 0x113c23c84970171 0x2bc06b81c70232 0x2fc201867b09a2 0x82c10784eb09da) (w 0x208c12189591016 0x204360803f104a 0x22b4034802907b6 0x1af4641809b0bb2)) (q (w 0x440d7869b0116 0x16b412a85ab0b0a 0x400a818d0016 0x24200ec01d02b6) (w 0x7140fa82070102 0x21c439801d115a 0x2c2c285ad04aa 0x5464181af031a)))) (q (q (q (w 0x2e0ad80110d36 0x283200ec5ab0055 0x53c2c28111099a 0x11e42a88b450146) (w 0x26c0c68255003a 0x22c35e80151906 0x56c2a0800b0d36 0x460ff81c50022)) (q (w 0x562a885cb1619 0x4400eca6708f2 0x22c00585510136 0x54104400b90e6) (w 0x814533809b08f2 0x462d3800b0ad2 0x2a6452681411205 0x2c2b482050306))) (q (q (w 0x11e2008c0110002 0x15a45338011094e 0x4600582050136 0x4ec52681410bad) (w 0x17e42638a951532 0x81404d85f3094e 0xa600588310022 0x1554015c1e90411)) (q (w 0xa201fc00b0052 0xa6005803f0abe 0xfe00582050199 0x22c2aa81411629) (w 0x16b40cf8831007e 0x81400880290b4e 0x1fc0be400b8016 0xb0c5414011821a))))) (q (q (q (q (w 0x1464348862a8053 0x14f4478403f8d72 0x2cac348851880d3 0x194c01780818c1a) (w 0x5f401280808117 0xa401f86530116 0x172c2fb84a50952 0x4fc09b801108f2)) (q (w 0x2c4b78027162a 0x16b42d58555040a 0x129423c40118b3e 0x1a603481ca8053) (w 0x23e4134869d1349 0x18ec54b85590416 0x194178838906ce 0x231c54a848b090e))) (q (q (w 0x11e44538851116a 0x315c641800b11ca 0x15542f985c7094e 0x121c54b408b840a) (w 0xc3c10584790916 0x2d41c482f10d46 0x320c034882d0e42 0x182048c087094e)) (q (w 0x17cc2e3862d16fa 0x322a030c2050aaa 0xc443c78a97140e 0xed444382e101ca) (w 0x122c24380650712 0x11e442988ed152a 0xbc404880611156 0x129c62b85591906)))) (q (q (q (w 0x8142aa85f30b8e 0x2c469808b0d46 0x130c008c0111182 0x171c2538c5708f2) (w 0x138c10285550be6 0x24625f832880c3 0x26e2fb85cb0651 0x18427180910021)) (q (w 0x155410280610136 0x172c5b6801080c3 0x155410285a70652 0x22c5cc84c68023) (w 0x17cc25385c70382 0x814030801118ae 0x10ec02a40118aaa 0x4fc027806b0132))) (q (q (w 0x13e2aa8191001e 0xbb202ac5cb16d9 0xaf42cf80f9009e 0xee41fd8291150e) (w 0x4437c83af183e 0x24a008c555040a 0xd3c16484c3009a 0x5f41d98a99016e)) (q (w 0x1e420083ff133e 0x315a027c20505d6 0x155402784c7006e 0x1a2c61d40378022) (w 0xb8c1ff82cb0586 0x250c58b86ed040a 0x43409b8c7109be 0x16ac62b8b990916)))))))) (q (q (q (q (q (q (w 0x267c2aa817f006e 0xde102801105c6 0x155401b8c1102ed 0x1346034037840a) (w 0x81417182c3006e 0x30201bc0110aaa 0x2a6454a404d8b8e 0xdc23c82050aaa)) (q (w 0x20201bc555009a 0x2d2c034404f8c5a 0x309c46982f1069a 0x146c088804f11fa) (w 0x2c46089110786 0x169c013817f0ab2 0x11cc00883fb094e 0x172c10285f7094a))) (q (q (w 0x301c0178555006e 0x4fc0088a99001e 0x17dc252851b026e 0x155401b85cb040a) (w 0xb8c1618272804f 0x9c03a8c07005e 0x146c09f8137001e 0xdc2e585f7094a)) (q (w 0x462aa82050022 0x15540268a6708f1 0x461028011002a 0x21cc460823511f9) (w 0x1bbc1c483af1222 0x119c20186010c5a 0x30b435286b508c6 0x172c0a785a71712)))) (q (q (q (w 0x3c5e98479168a 0x1544026801115fa 0x23f46138234802b 0xebc48888731182) (w 0x18b432586ef0712 0x118c23384030c02 0x2f4c23c85cb185a 0x5434684d7001e)) (q (w 0x134008800b15fa 0x1145c540158aa2 0x9e21b85510982 0x195c376868312f5) (w 0x15442d58437004e 0x1b0200ac015001e 0x240a840278a82 0xe6c0014015802a))) (q (q (w 0x8dc216819c8007 0x169427d40378d62 0x38a027c4790612 0x2a4c50c40618732) (w 0xe8405340698446 0x1ae64180950756 0x1d634486950a31 0x1e637d801711f5)) (q (w 0x7fc040c3b107f5 0x24632b860e8117 0x2aa04ac5a514c9 0xb7c5744099884a) (w 0x28143ff409b83be 0x2be0fa8774814f 0x31da05ac59d0be5 0x25f41fd40b780ce))))) (q (q (q (q (w 0x3360e883c68183 0x13ea06bc64b1361 0x96c06740d98ac2 0x2de1af80b6819f) (w 0x2dfa071c5cb16fd 0x160423c40e58b8e 0x3be2ff84390d2e 0xe0a084c3c10c1d)) (q (w 0x2f0a086c71709b6 0x268c4d84119802e 0x4c607d84fe8253 0x14b426780a71249) (w 0x310c04c88d2814f 0xc9204cc6b7062a 0xe6c1ae41379022 0x1a5409b86c88277))) (q (q (w 0x230404f88fc826f 0x4f610d88c0813f 0x20420a0c7c91221 0x56e36386cb0d0e) (w 0x289c009415f8aba 0x109405588d302d6 0x27aa0b5c90d0c6a 0x227c49187e70f8e)) (q (w 0x18d4212809902d6 0x240c292856111e2 0x57c484883d02b6 0xc6c18b8141121a) (w 0x50645688731222 0x4c0b0838b113d 0x1cfc0b0415b8222 0x227c612811d04d6)))) (q (q (q (w 0x87c147415f9206 0x56c1a0822702be 0x3c4458a6b03b2 0xc7c4b980d10206) (w 0x2ac46982fd13e6 0x149431a84250132 0x1534481855d1212 0x22b42b088f100ce)) (q (w 0xd4c57a82128157 0x89c12788d302b7 0x4e009834082bf 0x19c1de85df0a21) (w 0x234c598812306a6 0x19c484815f0026 0x272a009c8ad11e2 0x222c00780130c5a))) (q (q (w 0x40c07881050632 0x1584292820b01a2 0x4e2a689030aba 0x5862b0863b11e1) (w 0xf0c49c8b3b11c5 0x281c19782690e0e 0x59c39f87450e3e 0x234c1a981230d62)) (q (w 0xc7c17782ff05fa 0x1494105816100ce 0x1534481855d1212 0x4c456856111e2) (w 0x21cc055890d1886 0x77414e88e28027 0x1574484801303be 0x189416d401390e6)))))) (q (q (w 0x2bc428041619116 0xac43a484031002 0x234c34a8353072e 0x7440338ac9063e) (w 0x5ae25c863b023a 0x3c20f815f14a5 0x5ac068810513f6 0x4740e8806702c2)) (q (w 0x12e4456863b12e6 0x227c612890d1212 0x242448180ab0026 0x15842ae854d11e2) (w 0x4e439820b0a4a 0x55c6050d85 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,93091900341310668878880793),(2,1783455692431433769),(3,716156463525970052),(5,139103321989303),(8,1139534415212847257),(9,616559731648993222179784269976),(10,42041399441233758642840394191246385298),(11,2072663),(12,8560244123286015221929),(13,2454463747326441700742940275744788),(14,76472860107361945051013280),(15,136354475253880),(16,20106967047808771650496707115423531025),(19,930967483902603385389214793753),(20,119860794851527),(21,16980295892),(22,6641530511650326749316),(27,257522661258232974810745610247),(28,1785000614852978234564148115701768),(29,85768417288277),(30,103366958002694579468787734),(31,71939609662750368669941926),(32,1293563015364767521276146543007637156489535508),(33,58337386136381010359820311),(37,108202919607636518030991401),(38,1139534415481471191),(39,8302016736649616703694),(41,1117002664724045849),(42,8302007728900203085969),(44,126457259958377),(45,693273021061321325871452291079),(48,762608847411554062319732760617),(52,1044952223686230149),(53,1013416031178448953),(54,69519950026403262925840521),(56,8486204919017993052181),(57,7969808679346279424133),(58,999917878962077875),(60,116554742816852),(62,959381083329470617),(64,869299193365397661),(65,123159329702032),(66,7379454317793766481929),(67,109962438058089),(68,123705863905401),(69,1013416031782551709),(72,1139534964297597092),(74,8302007727800557576352),(75,435807790236709231395010084996),(76,75264745431005823301394457),(77,17281931556832554584796284406433218568),(79,136899466002484),(80,51177630745803016331848049084952788996),(81,1013428127551529110),(82,1139548159376588957),(83,26297272838395678129823769),(84,106115691372716),(85,1121531561642598565),(86,8707881124070914588813),(87,8302007728900270465183),(88,767558490878600102642631122951),(89,15099961385),(90,8302034752697594978464),(91,693273021504119760228584726550),(92,27203967239142594794635270),(93,1013398437381013534),(94,1139538263839187145),(95,841834288957424684238159142931),(96,869298094659117216),(98,1117002666804584489),(100,1785032801293556941600725718433809),(102,693275741587137331949891428374),(103,609136322100238263422142505132),(105,139103456428220),(106,487303957653347351237809644871129435021316),(107,9298280533715335061700),(108,9187469457737461080260),(113,74357239914028594649227399),(114,74357239927539943622721671),(115,693275741697817789794676277265),(116,869298643810984093),(119,609136322727535659865605554331),(121,9335101963719765827772),(128,8117540287063193264261),(132,75868433991950390195945628),(133,74962182511230070920511590),(134,74357276793990548076806291),(135,139102986289309),(137,869283245211238428),(138,123709689569425),(139,70427898747191049426509972),(140,136352327729239),(146,1139547610023633084),(147,732891938021731965830582026247),(148,1135034664614502596),(150,1040437629076996246),(151,160630559239934251580816217814850313961494),(152,7969952822025031721093),(153,9150287705672744869909),(154,9076622340864584392851),(155,616568496471978486523405688980),(156,972864940955279495),(157,309511609325692409056575504413),(158,11342749748),(160,64382273578982768368615544),(164,1139540462392582301),(165,8191327264457945768071),(167,9076811512392852299977),(170,84931392511760914035556374),(173,1159770794505230386939070649951734719374852104),(174,9076667379610442629270),(182,1835129),(183,92362802372633),(184,126457259827241),(185,999917329071923353),(186,100617461899397),(191,1139516820744904864),(192,1139534415213011140),(194,126457260343401),(195,85772108210197),(196,5829873772402676318229),(203,15620214017937585642841472216059789332),(205,1139534415213011077),(209,16711999657),(211,5679292592766211999118377204523028),(212,869299744128032949),(213,900803496478711895),(214,2810137),(215,900803496478711893),(220,11437373169657520111635),(221,56494542798276087805665015453133619204),(222,139102583783488),(223,1139531664957284521),(229,13872496536165005320245),(231,31133049917339089525612569),(233,16980279383),(237,7379400274594278998037),(240,8117540287062857785477),(241,869299743725363377),(244,16980295765),(247,76472675527316921807798417),(249,164716274055689075975598083999846201761812),(251,139101174472756),(252,11437445230550093045801),(254,15101141112),(257,124807187701924),(260,139102583947348),(264,16711753881),(276,17531453724441157293981700),(284,51676131947700524148601576444282454036),(285,9187455929888497270838),(291,8560329705974398263431),(292,2941257),(294,136903425572948),(296,8302025742199201210521),(298,810733705034899477),(301,1108016912255041711),(302,103366375415977),(303,1107986125795221654),(305,1040435979809628310),(310,136903493230745),(311,761165517469425716),(315,2089306092920198452038083394478102),(316,8560158537849188188176),(319,8560307180278673342613),(321,37479061866046405432614940),(325,9113736524087724253348),(327,105015642783903),(328,1139531664957341856),(329,990909030104375449),(330,76170886942895869164757156),(331,869291496716935328),(343,1013416030842953887),(344,17281748995341499385625023305551626248),(346,139104932864213),(347,105015844151468),(348,1040435979809603719),(353,106114617499808),(354,1017930627264356516),(360,136899466100790),(362,16711491638),(364,136904701550793),(365,2064481),(366,75264229462674642682151064),(370,1117002664724062233),(372,106115355779217),(381,869298093518217373),(388,119861063303365),(390,11363464596172608667668),(394,16712130646),(404,139103322218702),(405,11437260579666835849238),(409,819741999438700567),(410,13422764137),(413,104465886920854),(417,1107989974220185750),(420,92362802389045),(424,574470677118448066485179187353),(426,15975740611989839716393),(428,2031713),(432,136903493492905),(436,160630392964740320843905568956520660705305),(440,1044959371854258309),(441,2454389457624683023001919437324308),(442,126456051982423),(447,9150485859658302169097),(450,8301940149613870915732),(457,1135042911354323140),(462,1062973771169046661),(463,20106967047813607907177487843408904200),(465,106113543676049),(467,139100905971886),(468,100065759141941),(476,139100369068205),(477,56498437090246746967971531993240739860),(482,84931355762405548220669977),(484,100059920719903),(487,139103322202300),(491,106115691282591),(497,99517749108884),(507,51177630745803016331848047436289441798),(518,8302007727800893153481),(582,139101979844796),(595,1013430876934627488),(624,981902380739747991),(629,12544200349672429617172),(635,8560307183028324827285),(653,999917878962077846),(656,1121500773102297238),(683,16711868617),(684,16711868569),(788,900803498021822473),(821,114852565098911132648439868),(851,15436030071),(878,8302025743848535761049),(891,16912425057),(895,12885925985),(903,218254266122244),(904,106115489980583),(907,959366236768223379),(909,89767022003242036384530452),(911,3383607),(912,3547445),(931,3514649),(932,3547417),(942,3252517),(955,118209782145156),(956,3547433),(959,217707194990636),(962,3088693),(966,2531609),(974,3547447),(983,75264118746180302954217619),(990,30830929165428868883472390),(995,3481929),(996,2040039),(1005,103064763441275221303656456),(1007,3514709),(1012,100067638190121),(1023,103366404595866019574505497),(1025,8560329705973257527462),(1028,2454463747326441678224943078383636),(1029,3383655),(1031,3481959),(1032,8597155632980245651604),(1049,103366241173637),(1054,16711868629),(1056,31131979875570177766735876),(1098,7895918079571503816727),(1165,16913006713),(1167,29319661174406345270697992),(1170,11363577188362450542617),(1171,11363739315200122454036),(1172,3383639),(1173,1967611627741542745133145605218312),(1174,19607897943394122334570776875350802452),(1178,93694961032856553415680031),(1180,9664077865),(1182,87421443301508),(1184,762606125262424593148619759641),(1188,7969862721992052097160),(1191,1121526064084385916),(1195,2548021),(1196,3416405),(1197,1062973770363863209),(1198,11363577185613537116185),(1201,93091568025198314727579668),(1202,135802303979668),(1204,84122639433780),(1207,16711950551),(1208,16711876791),(1209,117110606307475),(1210,117110136283270),(1211,1139548159443738805),(1215,3416373),(1228,824242854582861956),(1229,100615582834820),(1232,972894631594893460),(1235,93393356740225405496377380),(1239,7969961830873688367239),(1241,93091568025198314727579684),(1242,100617461989524),(1244,106115020243117),(1249,100617327853740),(1251,9335160511064878760114),(1255,136904768676053),(1257,232759326963731764562383650841),(1258,3514697),(1259,17281748995341499459412008397556727816),(1261,106114684543133),(1266,103366375415972),(1267,130870057148278909912268808),(1269,12101501001654193168409),(1271,106115557138606),(1273,103366375415941),(1274,1013416030843011231),(1277,17281748995341499459303909360840900616),(1283,3481897),(1286,19275672138467955724196192034754838548),(1287,1572961),(1289,93696104703966975753502742),(1290,1107994922022486151),(1292,1044959372659425413),(1294,990910679572709509),(1295,990910679573217481),(1297,972865490711134229),(1299,99517748904069),(1304,16711950537),(1305,16040648878),(1306,869299743725363374),(1307,106115691372725),(1309,869299193835159697),(1310,841837009925958029095454613524),(1314,106115489849489),(1315,16711999704),(1316,106115020087441),(1317,869299743725363365),(1318,869295345141809302),(1319,136905708282057),(1320,136905708282069),(1321,136904701427878),(1322,74357239914028594649227462),(1323,1071984270166646959),(1324,138550679904310),(1325,972865490711134341),(1327,869295345208918173),(1328,373892954513397325449948373012),(1333,1121500773102297223),(1334,16712015944),(1336,106115690315806),(1342,9076811516241478590614),(1343,9076694401208206639236),(1344,8523251546600475107475),(1346,136904298651801),(1347,1139516820744831124),(1350,9335065929974743187604),(1356,139101174472878),(1359,7969952822021810364549),(1360,9113664467040757555333),(1364,2064505),(1365,7896021713497137275014),(1366,16712007863),(1367,108202698242201285109932073),(1368,65289669037080275546341511),(1371,693273021061321334668216442902),(1373,767558489956262898957153460249),(1374,2361467001749538963486),(1378,118208171532420),(1379,7121289985950398791696),(1380,103366375415956),(1381,108203214755541699262603271),(1384,1139516820879220884),(1387,20106967047813607907177487843408920584),(1388,1139516820879220900),(1389,117110136447123),(1390,9335043399330074755220),(1391,990910129817288852),(1392,812120101089506725772310945817),(1394,968378385771700374),(1396,17281748935912820717339926705188536328),(1399,732891939128536614101445804040),(1403,1121517267924459668),(1404,17281748935912820717348933904443293704),(1405,74357461274957479163379847),(1406,981902929958609095),(1407,7969952822025031950483),(1408,16913006689),(1410,8523395679932774531204),(1411,102763306749625409193877529),(1420,9187451443335595761797),(1423,905307647540011140),(1424,136905708208329),(1425,4990042280206309504225034221305990),(1427,972865490711117959),(1429,135805256892580),(1433,9076770979996407218326),(1434,74357424264358147099312296),(1436,120960709206217),(1438,1013430876733325513),(1440,1139540463198052540),(1443,8560158541147924627616),(1446,990910679573217413),(1453,9187491980684071280793),(1457,762606126184779812882075762717),(1458,8560239617486827618436),(1463,16711876777),(1464,9076770979996205965462),(1465,8117414155483744403489),(1466,139102986543292),(1467,139103322087612),(1468,136905708183705),(1469,972894631594926228),(1470,136904768757913),(1472,9076770979996205637767),(1476,1130525566757953671),(1480,117111478493331),(1484,1139529467276435661),(1485,8302034751047790502041),(1486,136905708208297),(1487,138554371571901),(1489,9187523502582458294420),(1491,534855084371945943980223701127),(1495,7932955736241568268438),(1498,959366238378950809),(1499,136903493345433),(1500,136904768684215),(1504,138552693751892),(1505,138555109671032),(1508,1040435979809603750),(1509,1121531562716569813),(1510,887308094182588581),(1513,123709689569481),(1514,113643491687322916674248729),(1515,2353014557480190524965911041089556),(1520,255044967753976253774043537433),(1522,116010624778388),(1525,118211795820692),(1527,9076798001593970114583),(1529,693273020434010430175254290440),(1530,959382182840967316),(1531,136904768659609),(1544,118207768879236),(1546,103366958002694580072947734),(1553,8301994206003069091976),(1554,117658348167263),(1555,12214804599),(1556,136353804632183),(1558,999917878961578119),(1562,136903694672041),(1563,92363339276341),(1564,886400735277397600362601693191),(1569,16712130662),(1571,1835073),(1573,999917878961954963),(1575,711654505246302225),(1576,1117009261793714201),(1577,4665253821764709466716842863304724),(1578,954848886466486293),(1583,549710667369995835210221011076),(1589,11437373172956055117849),(1598,765073542712670575809599315990),(1601,15100870713),(1602,135802303979684),(1604,7969952812676565639318),(1606,7969714099905612619911),(1610,6004316231097974687095264643186692),(1612,693273021577830168731614085127),(1631,16912425025),(1632,1572985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4de4b28137063d 0x6e4130870f0009 0x1c7c503805f0662 0x222c39f874502b6) (w 0x48c068810302c6 0x18cc01b82310d62 0x29b436440058a66 0x23040e7800512ca)) (q (w 0x2432002c8fd1222 0x22b44888005148e 0xde41e8902800b 0x140adc97111a5) (w 0x4c439820b006e 0x230404f813d0282 0x29aa002c8fd1222 0x238c4f9800f1496))) (q (q (w 0x141a9836511a6 0x504456887312e6 0x2444460809f027a 0x40c09b400591fa) (w 0x21cc00281d91116 0x27c09e81410026 0x1647e89111182 0x234c62181cf14d9)) (q (w 0x25bc4b88a511206 0x4c36588ad0166 0x73c469401390e6 0x1b2448186b71886) (w 0x73c6214037939e 0x4c4844137862a 0x27c09e8141000a 0x1647e89111182)))) (q (q (q (w 0x240c0e7863f1219 0x15745e5881109ae 0x4e456816f026e 0x244c13286a10e35) (w 0xa7c4868b410462 0xbc112863f0c06 0x2f2c009862d01a2 0xc1c10582f1026e)) (q (w 0x4e456806702de 0x56a04fc55d12e1 0x23c2009c55d0026 0x4e43980131462) (w 0x5064818a6d139d 0x1abc11883310246 0xb64469890d05e2 0x11240b788ad12e2))) (q (q (w 0x3445368ba282b7 0x1e5c178897f0626 0x1a844b8815b11a6 0x1124439816f0416) (w 0x1abc299836882b7 0x222c469890d0282 0x244c2d9897105b2 0x21cc0b788ad02b6)) (q (w 0x50622480131212 0x24420adc2311425 0x2f84538415f92e2 0x18fc142890d166a) (w 0x1adc19388ad044a 0x5ae00b82da82c3 0x41c016863f0f5d 0x244c40885b3005e))))) (q (q (q (q (w 0x240c26b86fb0d86 0x57c469813702d6 0x22b4183814111e2 0x4c484887302de) (w 0x2ac27d41379222 0xbc402040ab89ae 0xa7c1508b728083 0x222c2018bcd0562)) (q (w 0x10406880db0a06 0x48c00b89130d42 0xc1c10580ab1206 0x12e4033813702de) (w 0x24242a2863b0132 0x21cc45689110026 0x26c0b088e28083 0x13ec068802f0d2a))) (q (q (w 0x19c10586050a06 0x1b0c456863b0a8a 0x18ec04c816f060e 0x22b400989090a8a) (w 0x181401b409990e6 0x26448184d709f6 0x5bc456804111a6 0xde09b891110e6)) (q (w 0x2d92020c03303c1 0x10450f864b0822 0x10401b88f08083 0xde4888307026e) (w 0x48c4d9878d02cd 0x26637d89088083 0x5c009809b9226 0x244401b854d1206)))) (q (q (q (w 0x227c0f684008027 0x8940958299053e 0x14bc21280fb025e 0x29b440882f10462) (w 0x1a9418a88d30c5a 0x2de45db8bf70d0e 0x291c48688ad060e 0xa6414b40378aca)) (q (w 0x8145bc8aa1044a 0x2edc3f440ab8aca 0x2ac48488ad006e 0x1a1c5bc4037860e) (w 0x159407d803309fe 0x26cc16f89a68157 0x18b435083950462 0x2edc365894f11a6))) (q (q (w 0x291c151829f121a 0xc1c10580ab044a 0x238c61b8565115a 0x10940974037806e) (w 0x234a055c6b10462 0x1bf4489412f976e 0x244401b8012826f 0xde488826d0027)) (q (w 0xd2c0b383c50081 0xe8c42b40418246 0x7640ee88e31116 0x1a1c528414183be) (w 0x172423c848709f6 0x7142f985f9094e 0x57e0a089090aba 0x238c42b82eb055d)))))) (q (q (q (q (q (w 0x16a444581d703aa 0x5060a0890902be 0xbac1ff829f07ad 0x2620afc1f1148a) (w 0x234c35b816194a2 0x57c42b80630082 0x14dc00b89130736 0x24344788903084a)) (q (w 0x82c0d18361107a 0x5c09b40418282 0x57e41e89030283 0x106439804111c6) (w 0x3a64ed80e905f5 0x104445815f11c6 0x1401b80131222 0x5c481404191fa))) (q (q (w 0x59e488883d02bf 0x15c031822704f1 0x2424612891f13a6 0x109444f86cb0aba) (w 0x23c429b81a3121a 0xea4326890306c2 0x20f40b086b711a6 0x244c37f816190e6)) (q (w 0x26cc4ab893482d7 0x30d448188d30792 0x5ac484855d107a 0x584471835b072a) (w 0x82c0b389130d42 0xdc43980131222 0x23f40028041113e 0x4e10e800e800b)))) (q (q (q (w 0x31f201bc9c302b9 0x36c1b189270236 0x1af402281508083 0x53c2318ac50186) (w 0x2bf423c8bd30146 0x152c26b840d0b3a 0x17fc12388ac829f 0x23c431680590c7a)) (q (w 0x1a9457d86a682a3 0x172c2e3804e82bb 0x4c456416189ae 0x4e478863d02a2) (w 0x167423c8c110145 0x152c26b840d029e 0x230410d88ac829f 0x59e1b1836b02a3))) (q (q (w 0x2ce4017814f02d9 0x23f40028beb0822 0x7141678400829f 0x1d243bc816904d2) (w 0xfec1eb889e82d7 0x2aea0b7c1c5038e 0x309c44f86c10ce6 0xf0c05483d711a6)) (q (w 0x1cfc167871f07f2 0x20b40b7816915d2 0x4c0338cc102d6 0x3c418d88ad1116) (w 0x23f410d821f0206 0x23c42a380d10416 0x40e0028167029e 0x234c02c82f118a5))))) (q (q (q (q (w 0x244c6258b050736 0x169c4458107005a 0x151c06881610b52 0x13d446088f110e6) (w 0x5ae1ac890880b3 0x5be35f805980b2 0x13ec3038b411551 0x5bc38089090a92)) (q (w 0x317a0b7c02f09ae 0xb4006851b094a 0x17cc2f881b1020e 0x1afc0b5854902c2) (w 0xbc35f816f00b2 0x1447e88730206 0x1bc437b4059829e 0x175434783f30af6))) (q (q (w 0x252450a833b02f6 0x24242a1801b11c6 0x2e040b0843b0092 0x57435e8173135e) (w 0xa200dc4d70a9e 0x17cc2fb859d0b4a 0x24240b0851b0112 0x25fc41281cb0a86)) (q (w 0x222c00d88d3124e 0x25a407b8013001e 0x1642a780ed1822 0x82c47e80d1005e) (w 0x4e0a788f1000a 0x153c0028a8d197d 0x6e47e84d70026 0xa400d8b9b11c5)))) (q (q (q (w 0x13f40b0859d0a36 0x13fc0198c1116f6 0x23f400984d70a9e 0xbe38080048037) (w 0x6e00d80599212 0x147c2bd84ad0611 0x22635c84d7160a 0x40e10d80671159)) (q (w 0x71c34c88c115ae 0x2a3444589130082 0x59c2a3820b0b52 0x234c613816d09fa) (w 0xcc562889f0eee 0x21cc27f83350222 0x53c47880130036 0x10647e800509ae))) (q (q (w 0xc22981031181 0x20b4415872113aa 0x107c34c88d30d82 0x146c44589130d7a) (w 0x5842d48a8d14fa 0x224353802f1212 0x100c01983350082 0x23f426b84ff09fa)) (q (w 0x53c47885470026 0x1400d887302ce 0x4e0338aee8007 0x23f4001854900b1) (w 0x1ae421c8a548007 0xbe00b8aa88037 0xc00280339206 0x1626d8afe8007))))))) (q (q (q (q (q (q (w 0x2ada020c49d0f79 0x104c09840598a8a 0x136c07884fc8113 0x11cc23b85b68207) (w 0x53e0618bea8263 0x1a14206841101ad 0x2408340d78d0e 0x273c30081488013)) (q (w 0x27ac124861c820f 0xbdc11441498c6a 0x10a421180b882bb 0x1de03b8b1e82c3) (w 0xd02049c2a50125 0x59e35e8305028e 0x220b5c0fb153d 0x106c56f4009801a))) (q (q (w 0x5be1658668801b 0x30c0118045001d 0x5ce347833c808b 0x5ee1bc829b056d) (w 0x12520c1cc5110cd 0x2140b240ad815a 0x21a406d8880810b 0x295c16583448317)) (q (w 0x2b220c6c6bb0496 0x32c131418f86f2 0x2b22063c0c7031e 0x1a5c1be83811502) (w 0xbf42ff86bb018e 0x182c15389e4818f 0x17fc1258289043e 0x5bc1a240cb818e)))) (q (q (q (w 0x200c25782fd0186 0x1aec2ff80cb0c46 0x182c153832282df 0x96c144418f843e) (w 0x32c311816f031e 0xbf42ff86bb018e 0xdc413f8a26818f 0x93c00740cb8446)) (q (w 0x1aec0658a7f0c4e 0x32e06382fd0bfe 0x3c1118a19001d 0x17fc311824f02df) (w 0x63e35d80cb018e 0x200c028818d1465 0xbf42ff816f049e 0x31e0c780cb018e))) (q (q (w 0x11d41c086570db1 0x63626e89c68197 0x88c23c84190121 0x2440b3800e8123) (w 0xbf42ff86bb031a 0x10e421f80c70c3e 0x63648d8bc28123 0x31c30f82fd1791)) (q (w 0x31c31f818c831f 0x23415541918122 0x29fc4f7821f0cb6 0xf6405481e302ce) (w 0x1aec0c7819105fa 0x183a046c0c70c3e 0x289c4198031173e 0x1aec0b38a7f0446))))) (q (q (q (q (w 0x31c30f82fd0bfe 0x54a046c091011a 0x2f2450a834107b6 0xf8a048c2fd0d76) (w 0x2f241a080a90186 0x1aec38188d70122 0x266c1a0415385fa 0x1aec47c815302ea)) (q (w 0x31c30f863f05fa 0x4d453f4153811a 0x240209ac2fd02ea 0x1b6400081679982) (w 0xe0417e83e30152 0x20cc0188108831f 0x244007822301fe 0x138434b818f0186))) (q (q (w 0x28541a0844108ee 0x190417e85ff1792 0x31c30f81350c7e 0xc60a9808d0d76) (w 0xd140288143001d 0xbf4111821f051e 0x25cc0d48bc8811b 0x462048c2fd0122)) (q (w 0xc4048863f0e06 0x31c30f86bb026a 0xc4048863f02ce 0x31c30f86bb026a) (w 0x237c0de891a81ff 0x4d431f809101fe 0xc435d80c70c3e 0x15f424984788123)))) (q (q (q (w 0x652006c00d073a 0x140430785b1011a 0x3bc2c084170196 0x51c38b810d175e) (w 0x25d434b800d001e 0x24421f843909ae 0x17fc35d861f0062 0x239a006c0c705fa)) (q (w 0xb9448081ab0a8e 0xe8406789ee8063 0xbf435d8ac907c6 0x96c51a408d801a) (w 0x93c31582fd0572 0x24600685ff0d76 0x4b2065ccc11221 0x88c10f800f0186))) (q (q (w 0x32c5688ad90122 0x28d2065c0c70c7e 0x3be35d826304be 0xe844f783ab019d) (w 0x3bc061800f1066 0xbf435d808d0122 0x32c0c6400d801a 0x3600680c70c7e)) (q (w 0x243a046c6f71211 0x133c09d401f803e 0x21c06288aa8123 0x3b407d800e810f) (w 0x15610380548187 0xc2062c0db17e5 0xd4c0e7403182b2 0x1a60828068818f)))))) (q (q (q (q (q (w 0x2c2065c4dd01c9 0x1a6c01340b18d62 0x1863508060804f 0x69a05bc53f016d) (w 0x158406b40cf86a6 0x4e31a801281af 0x212055c6350155 0x151c010408582b2)) (q (w 0x39629682388043 0xc42077c0011551 0x3fe178834b0d42 0x2502082c0a90679) (w 0xcba084c6a10736 0x1b02086c36f06da 0x10208cc69b0a7a 0x14342c985890462))) (q (q (w 0x13b405883310ffe 0x1cfc4ac871f1252 0x1ac429684cf0e82 0x384178869f0246) (w 0x107c52988ea8083 0xcc43ff82270462 0x1ac4267871f1252 0x2c6296812305e2)) (q (w 0x6ec12c80e50371 0x2c43c587d912ba 0x10464c816500be 0x1ac429684cf01c2) (w 0x4477869f0246 0x146426084428083 0x1a0c23985f11712 0x172405a405f8d1a)))) (q (q (q (w 0x2d62d485f28163 0x133c60a81ad016d 0x13642ce8b3c825b 0x5ac0128be4826b) (w 0x134c05c414381fa 0x51e27584ed09a2 0x54e331822d0c31 0x51c02dc11f00b5)) (q (w 0x18c0e68ad682cf 0x63e1d783fa82d7 0x11e20c8c9ef1181 0xc92065c0cb01c6) (w 0x392071c20309ee 0xd2c3518c6b0246 0x3600688c081cb 0x3120aec2f902b9))) (q (q (w 0x2d2084c1090f1a 0xacc14140b583fe 0x436198832f021a 0x240c0c9c0ef11f9) (w 0x666011800e832b 0x22020cec0171191 0x33a0cfc87f0002 0x153427d40cf8a6e)) (q (w 0x1c0bb41a189ae 0xcbc0ae832a800f 0x235c0008b0082bb 0x1cc00341a391b2) (w 0x2252003c1eb0272 0x16d423c40738246 0x1d1c0b241398b46 0x16bc23c41a58f36))))) (q (q (q (q (w 0xd2c49641a78b42 0x13fc34386c88353 0x6ae208864b0ada 0x6b60008a3d1225) (w 0x2fd20d8c3ad1181 0x1aac0f941b381ee 0x6e62188ba6836b 0x6ee2b1841106a1)) (q (w 0x23020dec6a112c5 0x148446040f581ea 0x72618088c08383 0x23020e7cb7508f1) (w 0xc7446041d7842a 0x78619088c083bf 0x23020f1c31f1181 0xeac46041e58742))) (q (q (w 0x3f607e88c083d7 0x23020f9c3231181 0x3ac4604203864a 0x3c607888c081d7) (w 0x230207cc0f91181 0xbfc460421385fa 0x85e11188c0842b 0x230210dc3070449)) (q (w 0xee4460421d936a 0x88e1d388c0843f 0x2302112c25f1181 0x2a1c46042299476) (w 0x8ce55588c08457 0x230211ac3431181 0x2b64460423795ca 0x90656e88c08473)))) (q (q (q (w 0x2302121ca491181 0x25dc460424594d6 0x92e5da88c0848f 0x2302127cadb1181) (w 0x3214460425992ea 0x5d60ba88c084b7 0x230212ac30704a9 0x5fc460425d84ba)) (q (w 0x97e14588c082ff 0x230200cc0191181 0x1a446041bf837e 0x1ae03588c080d3) (w 0x2302016c3070059 0x1446041038206 0x98651b88c0800b 0x2b20b7c16f1181))) (q (q (w 0xc1c00440ad860e 0x50e0a188c08013 0x23020c7c18f1181 0x1c46040e381c6) (w 0x98e4dc88c0800f 0x23e20ddc3070375 0xbc45b1424d849a 0x206526808084cb)) (q (w 0xcc2031c0630189 0x133c58340c5834a 0x1a444d041a58a5a 0x11a4024825902de) (w 0x266a002c00508c2 0x3ec50e404982ea 0x11e40a780a281f7 0x53e59c85a50b3a)))))))) (q (q (q (q (q (q (q (w 0x26842318c2d0331 0x2bf42e584d70822 0x16742a8847917a6 0x53e0a78b390b4a) (w 0x6c05184df0029 0x244a00ac5510022 0x1a240f040a38002 0x666077891082df)) (q (w 0x1a8c4bf89590775 0x9ec036827484b3 0x5be0b786c680db 0x9a63268b2b0d91) (w 0x1fa060c2150181 0x2c9c0b780250c96 0xd2012c6cb02fa 0xd6110860f0552))) (q (q (w 0x138c32f80030c1d 0x240201ac691006a 0x57c01a4215802e 0x10cc061800f09ae) (w 0x1dc2b1847308c6 0x4c201ac4111722 0x3f40bc40c3802e 0x135c01a844700a2)) (q (w 0x104423184690c82 0x4c65c880770ac6 0x5e62b184f302f1 0x5e2110c3e50319) (w 0x190426b844700a2 0x158c208846308d2 0x1465c8803500ee 0x63437a86dd120d)))) (q (q (q (w 0x2520bcc5630dee 0x158c37d8905040a 0x8840bc88df121e 0x4c402880ad0cae) (w 0x11a4325803508f2 0x1a442b1841100fa 0xd65c8807709b2 0x7a028c4890b6d)) (q (w 0x2f4c02881bb0c96 0x197a03bc4d9006a 0xb144ad82190916 0x1f601a86910822) (w 0x1dc07b81ab003d 0x1f426c803517a6 0x13645e9808c80ef 0x28201ac077006a))) (q (q (w 0x834107867d02a6 0x57a03bc30d0622 0x244201ac03509ae 0xd407e81ab0066) (w 0x2ac423c403389ae 0x104409a85a517a6 0x2e44007806f0526 0xd62b180330112)) (q (w 0x118c0d3857b00a1 0x4fc21b81b90a36 0x232028c06f0ac6 0xd40288903002e) (w 0x158c0448b91001e 0x104401981b30526 0xe4c590801e80fb 0xd422d84a5034e))))) (q (q (q (q (w 0x122403e84110ac6 0x243a00fc0330526 0x25648281a70df6 0x7c232864b0186) (w 0x14403e890300de 0x2245c8800f006a 0xcc0d982930ac6 0x10cc04a401f8822)) (q (w 0x7c23484630c96 0x3c037803500fa 0x158c04484111722 0x232200fc0330526) (w 0x11e2019c33300e6 0x8c4085403589b2 0x89c0aa4051844e 0x98419d406f82c6))) (q (q (w 0x1f63bb823680e7 0xa2044c22d07ed 0x1a3428c85f100be 0x25610b81f280bf) (w 0x167c0a3849708f1 0x148a050c5850b56 0x1a3436a848b0052 0x91c37985f50d06)) (q (w 0x44433f84ed0b0a 0x2c430832b065a 0x18f4093402983ee 0x72c3c28926815b) (w 0x71c3ce810c8187 0x30c0da8809105a 0xbc408d83570396 0x1544026801c8187)))) (q (q (q (w 0x1a6c31781b4803b 0x244207bc3570a82 0x61c0e280f70aae 0x5640a788fd03fe) (w 0x6d431680bc81ef 0xd5c2a0869b0b56 0x1f2400a891108f2 0x7fc0c380f7121a)) (q (w 0x227c47e801d038a 0x15440268bd3015e 0x57c0ac8327029e 0x400f88fc802b) (w 0x5443980111206 0xdcc0cb89008003 0x41c482b50062 0xc9c01981c50696))) (q (q (w 0x2f54028401583ea 0xb3417188ad010e 0x1c7c4158331044e 0x6a439f87470786) (w 0x30a4018828902c6 0x3cc09286590dae 0x5400ecb410de2 0x12d425984ad0066)) (q (w 0x419385b90b96 0x7d40e2834b05e2 0x7200ac5a7094e 0x169c1788001064e) (w 0xc4037401d8696 0x2a6415a82cd1852 0xcc00e83f307ea 0xd2c1788001064e)))))) (q (q (q (q (q (w 0x146a00ec1f5038a 0x740cd8051805a 0x17c425584a9094a 0x129c0ff8251002a) (w 0x244200ac0d10b4e 0x62a00ec1c506e6 0xad4018801d002e 0x135c37880330712)) (q (w 0x7d400a84fd0d1a 0x419384a703fe 0x57a00ac5a704a2 0x14200ac0150a92) (w 0x2d42f884fd094a 0x172c0cd84d70a92 0x94400a801710d2 0x440af40158b4e))) (q (q (w 0x25bc488401d90e6 0x23f2028c15f0063 0x3840504015802a 0x1d244ac805b0522) (w 0x202441688250712 0xd2c1788637004e 0x1442a3869d0d56 0x9e00e801501c2)) (q (w 0x7d4010c021108d 0xd2c01381c5040e 0x384028869d0d56 0x142013c01d002a) (w 0x38401380c30c6e 0xf9436d8547002a 0x14434e86ab003a 0x23c200ac00111e2)))) (q (q (q (w 0x134027401d8002 0x72013c4d70a92 0x25bc488801d8c6e 0x240c2ae81d2809f) (w 0x43e4818516de 0x740278215009e 0x1afc29e8182803b 0x13c0d788e4809f)) (q (w 0x315412a8866809f 0x57c00a802680a3 0xed41328858804f 0x219c5bb805b8712) (w 0x13c360882d0e42 0x743558001004e 0x11e2037c69d069a 0x16c03780a1879e))) (q (q (w 0x20b4390801510ce 0x4013804f0d82 0x7434e86ab069a 0xe2400a80a080b7) (w 0x20b4390805b124a 0x4013804f0d82 0x7434e86ab069a 0x24941c48b770062)) (q (w 0x1b04416872100b6 0xd340008027009e 0xc400e869d0d56 0x7a400ec02711fa) (w 0x76013801d0412 0x7419482050521 0x44015404f802a 0x3b404b405b803a))))) (q (q (q (q (w 0x24c01a82e9151a 0x17e407d8b99098e 0xed454c805b0abe 0x814194804f074a) (w 0x560008015003a 0x7a411580fd0411 0x7600a8011040a 0x3a01ac62d0031)) (q (w 0x152424681030196 0x1a340af81810336 0x23f42d382470d06 0x17a027c01503ee) (w 0x1a3434185cb0036 0x6bc029886e8037 0x6d4010889280a7 0x73a010c3570d56))) (q (q (w 0x6c00a805b83ee 0x6e0268015048e 0x1d240b280d10129 0x1a6c3608873105a) (w 0x17e31480530d56 0x89c118803f1215 0x214c0ea82e115f2 0x3c02f886f110e)) (q (w 0x146c3148111028a 0x1294456808700ea 0x1ac0a5817f0952 0x14c0fb81f5015e) (w 0x74027801512de 0x1542e585ad0002 0x6c2d5804d08f2 0x313c06e8844807f)))) (q (q (q (w 0x20b43a48ad702ca 0x1aac439869b0d82 0x129428d81111222 0x62202fc62900a6) (w 0x21cc56b839f0236 0x18a402986ab0d36 0x17dc0e2891100d7 0x22b4641808700be)) (q (w 0x25bc027801d0002 0x11e402a85cb0b5a 0xfc00d85ab009a 0x27ec20f807480bf) (w 0x6409e862d03be 0xdfc099811b0976 0x21bc44d88ed10a6 0x211200cc05309c6))) (q (q (w 0x76c06e811b02d6 0x1a6c35580210312 0x6401a887306ae 0xfc02f817f038a) (w 0x16ac23c85cb00aa 0x7dc026801b0b5a 0x544b7805309c6 0x66000801d009e)) (q (w 0x540bf85ef037d 0x16b40c3401b8032 0x2b2010c01d009e 0x14c0108147045e) (w 0x1a6c000801d12de 0x20b43bc84970b0a 0x320c08c882512b2 0x6c456863d009e))))))) (q (q (q (q (q (q (w 0xa2010c0310d56 0x14c0b38147045e 0x400e801512de 0x179c2f785850d36) (w 0x20b43a4879d0032 0x320c08c882512b2 0x6c456863d009e 0xf0c0c380310d56)) (q (w 0x17bc01082cf07fa 0x16b424b81f70032 0x23c400e804f002a 0x16ac2cf84790002) (w 0x81c0fa806a8033 0x91c36a805a8043 0x82014c0150032 0x7400081c503fe))) (q (q (w 0x320c456896f009e 0x1c2010c0310036 0x23c3108013036e 0x12fc25484a510e6) (w 0x85c30180210bea 0x344120820b0546 0x7dc06986f3003a 0x5400c82470d06)) (q (w 0x320c08c882d0ef2 0x6c456863d009e 0x172c23980310d56 0x2fbc04240358052) (w 0x17d425f84a510e6 0x744b780530042 0x91c34686830002 0x20b43a480150032)))) (q (q (q (w 0x18f40278c830232 0xc4355801b115a 0x23c401a80290b96 0x7a402740018002) (w 0x97445640018002 0x1dc4208c38802b 0x19f417982f5041e 0x18d4188830d0cee)) (q (w 0x19cc33f8a0c8033 0xba40f883fe8037 0x8613d88ac803b 0xc2014c26100f9) (w 0x240c48480111552 0x46481855906b2 0x4201ac2011919 0x22b200bc913002e))) (q (q (w 0x26400b403f973a 0x1360c98910802f 0x8cc0f1404f8022 0x442828b2702ee) (w 0x13a029c017040a 0x5c029855f0ad6 0x7b406081e2802f 0x243200bc203002e)) (q (w 0x227c09584cf04ee 0x2442027c8d30006 0x5c0fb89130dea 0xe140be807b004a) (w 0x13a029c2050ad2 0xf0c00187c90a52 0x5bc01282430452 0x814008856b11e2))))) (q (q (q (q (w 0x23f2012c8ad00a6 0x8cc0cc80030496 0x2c9c01280110a0a 0x1e003820502ee) (w 0x23e2027c1990021 0x1c2af804f032a 0x1e01280110a0a 0x157c0a18b2700fd)) (q (w 0x13202ac2051846 0x1c02a8011004a 0x45c0b7400780a6 0x961028b7d0ad6) (w 0x132029cb470321 0x442828157049e 0x14c13883ff07ae 0x2c9c0be8177027a))) (q (q (w 0x1c012820503d6 0x157c0264053802e 0x1c012801100a6 0x5c0fb808c800f) (w 0x24240fb82da804b 0x2662003c017000e 0x5d448881c1048a 0x1c00b81eb0152)) (q (w 0x1245264025804a 0x9410280170322 0x3f40c94007800e 0x1f8200bc011000e) (w 0x1a7c0d6806513ce 0x3441708a6d0146 0x8c464180f51116 0x2df4316826f115a)))) (q (q (q (w 0x244454288d30022 0x96003801712d2 0x84401a8a6111e1 0x15ac2cb802510ae) (w 0x34400789111116 0x1a7c07580f501f2 0x1c00b89690146 0x1e447a40178022)) (q (w 0x5c00380fd0022 0x9404c80a2804b 0x93200bc0170022 0x13c00b8011005e) (w 0x2432003c00701fa 0x5c00380118f92 0x22b41a480aa800f 0x1bec168401785e2))) (q (q (w 0x4ec5b78348804b 0x1c01282f1099e 0xbe37d89090ad6 0x12ec032823113ad) (w 0xb3c42b88ad0692 0x1264ed83a301d2 0x227c0958b6f002d 0x1094017888b0092)) (q (w 0x15ac3168a6d0a52 0x1c484890d16fa 0x9637d80250f92 0x94017c5591205) (w 0x94051802e804b 0x244c2ac815e804b 0x13606881bc8093 0x22b2027c02511f9)))))) (q (q (q (q (q (w 0x1340bb40538c9a 0x227c44581ed0736 0xcc4088812b1912 0x1c17883490462) (w 0x1f2448686ad0092 0x1e3c3cc804f0aca 0x4bc027404d915a 0xa14173806c80ab)) (q (w 0x1a1420b860b0cbe 0x1343268b9d04d2 0x1b6c3e48055064e 0x13c2b280030092) (w 0x288c00c4003804a 0x4ac44f8abd03da 0x7e419880610222 0x1a841f2879d0e42))) (q (q (w 0x8c41a482f10d5a 0x203c02a804b0cc6 0x7c47884250c66 0x22b400180070092) (w 0x13c2b287c9121a 0x3c01a89388033 0x5dc02b80ed04ce 0xc503894914b6)) (q (w 0x8c400383490c66 0x15943e4890d00aa 0x960f688ad009e 0x7b40128b191279) (w 0x19aa012c04f0aca 0x2d42c2888b0736 0x14bc2dc890916b6 0x227c09580170a26)))) (q (q (q (w 0x643f5883f004a 0x2abc02586790cf6 0x7c478842500aa 0x12435088ad0c66) (w 0x1f2448686ad000e 0xc407804f0aca 0xbc027856516de 0x4b416a88ac8007)) (q (w 0x1f244668a71023a 0x157443088c9118e 0x14942b585530476 0x67452c40178bb2) (w 0x28a00bc017119e 0xd4c0094019834a 0x7e10981048027 0x102012c5370259))) (q (q (w 0x384072402f86a6 0x10617388ac806b 0x22b2024c1d71159 0x1944456404b85c6) (w 0x13e32788ac809b 0x22b202ac23d1159 0x9d44564057847e 0x17e13988ac80b7)) (q (w 0x86a030c25704a5 0x98411a406584ae 0x1824151806480d7 0xed405240658c1a) (w 0xc46e406d8daa 0x2cca037c7c910da 0x1a1409440719646 0x10443258b21000a))))) (q (q (q (q (w 0x1d60298bb8800b 0x192026c04d0d95 0x135c03840658d22 0x1de02986c480e3) (w 0x36203cc1510439 0x196325841100ca 0x7ac0c88055003d 0xa240248020803f)) (q (w 0x231a010c057008e 0x11e46b80010016 0x3304000800b11a5 0x16a000caa902da) (w 0x173c23c40218042 0x5ec02f40498162 0x3bc48140578672 0xffc025808a80b7))) (q (q (w 0x46c066407b83fe 0xf2c1e6877e80fb 0x17405c407f82ba 0xee01d88fc80bb) (w 0x176228805d08a9 0xb40048b3900e1 0x135c2a68af7169a 0x311a004c6b50f92)) (q (w 0x1c6488802d92de 0x174c0e18517096d 0x11e415f82c10106 0xf7432b83fd03de) (w 0x1b408781e70de6 0x1c440b9406d876a 0xed408783d90de2 0x5340f380808107)))) (q (q (q (w 0x41c004408587b6 0xf0c49540098342 0x7ec17481ef158e 0x322043c3b510ae) (w 0x19c043808b83ba 0x21c118890c810f 0x20c142828711a6 0x155c01d88f1021e)) (q (w 0x38435a87c90b0a 0x238c00488fd0a76 0x1dc038858506be 0x242416d88730d6a) (w 0x10405440839222 0x1ad403b404194be 0xc60188082810f 0x2444001807111c5))) (q (q (w 0x13440b040318062 0x444062407189a6 0x21e04389108107 0x21604283a31099) (w 0x2b82046c7db09d5 0x25643e384ed00e2 0x19c04687410e8a 0x2b2c124805c80e3)) (q (w 0x51c33d84d10852 0x1f8202ec4ed017e 0x27402e81c306aa 0x1abc09c84970ba6) (w 0x4442a9808500da 0x1c40b481c5016e 0xd7c3e481710d46 0xb6c07080670a4a))))))))) (q (q (q (q (q (q (w 0x7440ec889f1116 0x238c073816910ae 0x12e4351870700e2 0x23f4070835f00ce) (w 0x21cc486890911e2 0x1f24018808702e2 0x24442a9854d0a4a 0x244435a803e80bb)) (q (w 0x36c041406d80ba 0x16cc0d3888b16e2 0x2417886af0462 0x283c4b8890d11a6) (w 0x15143e486b509ae 0x51a004c06706be 0x19844ac88fd0d46 0x107c4f581490f8a))) (q (q (w 0x314088811f0a36 0x151417886af0462 0x73a041c06706be 0x17442e983b50272) (w 0x1f40ec889f1116 0x234c038808302d2 0x3845078971121a 0x5c400488fd0d46)) (q (w 0x19c1af85450f92 0x1b443982db0972 0x23c402e89110062 0x7fc020807a8013) (w 0x244b789088063 0x155c48885591222 0x202c06a40099222 0x1cfc33e820f041a)))) (q (q (q (w 0x75403181090072 0xe6c06d863500ce 0x1c84044861a8073 0x9643f0867d101a) (w 0xe6c2cb80190276 0x28c26780e10d46 0x24a401e83108083 0x5943a0873f12fe)) (q (w 0x26c004815e807b 0x18e35b807680bb 0x1b6471800310e5 0x24038c15f1225) (w 0x20e02986ca80fb 0x216488831500ed 0x20a043c0091205 0x6447e80898aba))) (q (q (w 0x36c07f87910fbe 0x23aa00cc8d30736 0x1c7c3a3815b019e 0x48c07f878b0f22) (w 0x17e42d28048811b 0x157405881150bee 0xcc4268041118e 0xf401c80430242)) (q (w 0x230c29b8067084a 0x5c404688c5119a 0x36c2ec80090166 0x24443e4808706ea) (w 0x1f400c839b0d42 0x6602e80871222 0x28c48982b5008d 0xe603189108067))))) (q (q (q (q (w 0xcfc177809111f9 0xf4088811d14e2 0x36c3e48067121a 0xe6c35086b7064e) (w 0x1494478809f0166 0xe4471803312e2 0xda019c911010e 0xde1fd83ff0536)) (q (w 0x6602e80330031 0x64019c06d1221 0xe637e807c8033 0x159c02640198032) (w 0x159c06b8b20807b 0x1740fe80188083 0x9c00588788033 0x10443e400b833e))) (q (q (w 0x27c43c8089018e 0xc42c87c9110a 0x2f5c37180a6804f 0x21e2020c4250d42) (w 0xf443e804100c6 0xc42c87c9110a 0xf6c52680368087 0x47435b88750226)) (q (w 0x31c01288790222 0xc42c87c9110a 0xdc518887c806f 0x9c43f80510086) (w 0x1764001800b1112 0x2e48880091102 0x64005803910f5 0x404032400b80ba)))) (q (q (q (w 0x219400188d48033 0x2444044805c8007 0xde03a88d2804f 0x23c201cc0111221) (w 0x21c01c8043818e 0x10c4864039804e 0x17404f88d28087 0x1b201cc0391222)) (q (w 0x244403e80390dfa 0xe400c80268073 0x1742d489110aba 0x233200cc8fd0016) (w 0xc41e18375006a 0x1f2403788dd00f6 0xe60708040804f 0x230c03d8017006d))) (q (q (w 0x17401380390012 0x6404289110016 0xc4471400980fa 0x2c02e80330012) (w 0xf0c01a88c48013 0xc46a807b0062 0x21401386ad0012 0x6402e800b1222)) (q (w 0xe488805d007a 0x2600180c711a5 0x44004802f1189 0x244400c8003010e) (w 0xc9c53880808013 0x44408e80bb11c6 0x4400488f1004a 0x1740058911010e)))))) (q (q (q (q (q (w 0x244403680030032 0xc0fe805c8007 0x72001c07d0dfa 0x29141d283b307ae) (w 0xe00080028013 0xc11c82170051 0x4600089108017 0x660388017907a)) (q (w 0xc0e480f103c1 0x960418010803b 0x7940c8804b0041 0x5e00b89028043) (w 0x62013c6fd0031 0x158400240298df6 0xc00880190db6 0x660368010800b))) (q (q (w 0x1574007802111b5 0x9400e80e300d2 0xc008815100a6 0x31c00288f0801f) (w 0xa400780170032 0x443e4890d004e 0x27c484400591a6 0x1600880050052)) (q (w 0x3e0b1801b02a9 0x3254146875d00fd 0x37c38f8a070026 0x3c57c873f0e8a) (w 0xd4c357811b00b2 0xc31a823100ce 0x142ac81a28027 0xc3838359000e)))) (q (q (q (w 0x28c481401790e6 0x6e00288fc8033 0x6c2ab86fb0031 0x1da010c359003b) (w 0x544029802104be 0x860018359000a 0x63c4ed821f07ad 0x4a012c00303ce)) (q (w 0x77a009c53b03a2 0x91c379868f0c06 0x28c18a86c51226 0xc0d885850b1e) (w 0x94009889e804f 0x9c47886fb1226 0x4e00e801b11c6 0xc42a82431139))) (q (q (w 0x227c0048856804b 0x5640c34009804a 0x46c0e8800e804b 0x14ec012808b0012) (w 0x1bec002803b06a6 0x8c400988e311e2 0x243400e801b0d5e 0x5c1ac87c90042)) (q (w 0x84a004c8d30e0e 0xc0c8400f8006 0x5e00182228027 0x91200dc0030449) (w 0xc12d401d8006 0x96001825e8043 0x32013c00304c1 0xc131400d8006))))) (q (q (q (q (w 0xbe00180728053 0x1a018c00302a1 0xc03540078006 0x5600180148067) (w 0x7a01ac00300f1 0xa5459540038006 0x9403b401f8042 0x1ad42a9803e8043)) (q (w 0xfc342801e804b 0x842b3804f0062 0x260048908803f 0x24012802b003d) (w 0x14018801100a6 0xb840e68af8803f 0x444b780088043 0x1b40158136804b))) (q (q (w 0xae0128011000a 0x1f244818a310085 0x7c01580250022 0x15a004c8d30012) (w 0x6c19e87770046 0x243c00b801b80aa 0x54018800f0002 0x1bf400486bd006a)) (q (w 0x824000c00900c6 0xf940028bc1000a 0x7c0008018803f 0x3c00d40018dfa) (w 0x18c0c640198d7a 0x1af40018019002e 0x2400a80350062 0x17c022802e8007)))) (q (q (q (w 0x235c009804b00aa 0xd400a8031000a 0x2442000c0010012 0x18c000800300b6) (w 0xb400840018012 0x238c001c1411206 0x4c005809a8027 0x240a005c9030012)) (q (w 0x2e005801112de 0x1455682dd12e1 0x4c00380110012 0x215a002c00b0a0a) (w 0x18a4036889f0042 0x14944fa82c3040e 0x2cc527897102e2 0x89c03082bb000a))) (q (w 0xcc00e833d0222 0x4c00380270052 0x400180110d6e 0x4800f001a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h63 h64 h92 h114 h120 h122 h127
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u56 := (R (R (R Z4164 u63 63) u120 120) u127 127)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,Z820,(R (R Z1658 u92 92) u128 128),(R u114 Z2579 114)⟩,⟨⟨Z192,Z3951,Z192,Z192⟩,(R u21 Z1050 21),(R u37 Z1911 37),(R u57 Z2929 57)⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,(R u121 Z1271 121),(R Z2168 u122 122),(R u64 (R u56 Z3281 56) 64)⟩,⟨Z621,(R u85 Z1488 85),(R u101 Z2322 101),Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z928 114),Z1770,Z2641⟩,⟨⟨(R Z348 u69 69),Z4018,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u57 Z2953 57)⟩,⟨Z521,(R (R Z1338 u92 92) u122 122),Z2221,Z3339⟩,⟨Z684,Z1527,Z2361,Z3601⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R Z1813 u97 97),(R u114 Z2676 114)⟩,⟨⟨Z429,(R (R Z4049 u63 63) u127 127),Z429,Z429⟩,(R u85 Z1159 85),Z2048,Z3076⟩,⟨Z548,(R Z1391 u92 92),Z2239,Z3433⟩,⟨Z773,Z1550,Z2395,Z3645⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z1011,Z1865,(R u56 Z2812 56)⟩,⟨⟨Z475,Z4077,Z475,Z475⟩,(R u56 Z1201 56),(R Z2112 u97 97),Z3168⟩,⟨Z587,Z1409,Z2263,Z3495⟩,⟨Z800,Z1596,(R u64 Z2445 64),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,Z824,Z1730,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1933 101),(R u121 Z2938 121)⟩,⟨⟨Z507,(R (R Z4140 u63 63) u127 127),Z507,Z507⟩,Z1296,Z2191,Z3317⟩,⟨Z647,Z1500,Z2335,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,Z941,Z1775,Z2645⟩,⟨⟨Z375,Z4027,Z375,Z375⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u57 Z3002 57)⟩,⟨Z530,Z1355,Z2225,Z3372⟩,⟨Z694,Z1536,Z2368,Z3609⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,Z1818,Z2683⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),(R Z2062 u120 120),(R (R Z3102 u92 92) u122 122)⟩,⟨Z555,Z1396,Z2250,Z3439⟩,⟨Z779,Z1559,Z2412,Z3658⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,Z1015,Z1870,(R (R (R Z2856 u117 117) u120 120) u127 127)⟩,⟨⟨Z480,Z4105,Z480,Z480⟩,Z1222,Z2138,Z3193⟩,⟨Z591,Z1413,Z2267,Z3501⟩,⟨Z807,(R u64 Z1621 64),Z2465,Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3791,Z35,Z35⟩,(R (R Z906 u17 17) u50 50),(R u114 Z1752 114),Z2594⟩,⟨⟨(R Z297 u69 69),Z3966,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z512,(R (R Z4166 u63 63) u127 127),Z512,Z512⟩,Z1311,Z2195,Z3322⟩,⟨(R Z665 u69 69),Z1511,Z2342,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1796,(R u56 Z2653 56)⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u57 Z3015 57)⟩,⟨Z538,Z1365,Z2229,Z3395⟩,⟨Z709,Z1540,Z2373,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z983 u81 81),Z1839,Z2693⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,Z1187,(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨Z559,Z1400,Z2254,Z3454⟩,⟨Z784,(R Z1577 u63 63),Z2421,Z3665⟩⟩,⟨⟨⟨Z177,Z3938,Z177,Z177⟩,Z1034,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2917 57)⟩,⟨⟨Z495,(R (R Z4113 u63 63) u127 127),Z495,Z495⟩,(R u57 Z1239 57),Z2143,(R (R Z3207 u122 122) u128 128)⟩,⟨Z606,(R u21 Z1456 21),Z2273,Z3508⟩,⟨Z811,Z1634,(R Z2482 u128 128),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z922 114),(R u114 Z1757 114),Z2616⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u57 Z2947 57)⟩,⟨Z517,Z1322,Z2217,Z3328⟩,⟨(R Z670 u69 69),Z1518,Z2353,Z3577⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3872,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z957 u17 17),Z1808,(R u56 Z2665 56)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u21 Z1144 21),(R u56 Z2028 56),(R u121 Z3039 121)⟩,⟨Z543,Z1384,Z2233,Z3412⟩,⟨Z734,Z1544,Z2382,Z3639⟩⟩,⟨⟨⟨Z149,Z3918,Z149,Z149⟩,Z992,Z1845,(R u114 Z2797 114)⟩,⟨⟨Z469,Z4069,Z469,Z469⟩,Z1194,(R u121 Z2096 121),(R (R Z3155 u117 117) u127 127)⟩,⟨Z565,Z1405,Z2259,Z3471⟩,⟨Z790,Z1584,Z2435,Z3707⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,(R Z1040 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57)⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,(R u57 Z1251 57),Z2161,(R u64 Z3277 64)⟩,⟨(R Z615 u92 92),(R u85 Z1475 85),(R u37 Z2290 37),Z3515⟩,⟨Z816,(R (R Z1654 u92 92) u128 128),(R Z2487 u128 128),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,Z821,Z1712,(R u114 Z2580 114)⟩,⟨⟨Z193,Z3952,Z193,Z193⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1912 37),(R u121 Z2935 121)⟩,⟨⟨Z504,(R (R Z4132 u63 63) u127 127),Z504,Z504⟩,(R u121 Z1274 121),(R Z2169 u122 122),(R u64 (R u56 Z3282 56) 64)⟩,⟨Z622,(R u85 Z1490 85),Z2325,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z929 114),Z1771,Z2642⟩,⟨⟨(R Z349 u69 69),Z4019,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u57 Z2956 57)⟩,⟨Z522,(R Z1339 u122 122),Z2222,Z3341⟩,⟨Z687,Z1529,Z2365,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R Z1814 u97 97),(R u114 Z2677 114)⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),Z2052,(R (R Z3099 u122 122) u128 128)⟩,⟨Z550,(R Z1392 u92 92),Z2240,Z3434⟩,⟨Z775,Z1553,Z2400,Z3651⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z1012,Z1866,(R u56 Z2813 56)⟩,⟨⟨Z477,(R (R Z4078 u63 63) u127 127),Z477,Z477⟩,Z1213,Z2117,(R u64 Z3174 64)⟩,⟨Z588,Z1410,Z2264,Z3496⟩,⟨Z801,(R Z1603 u127 127),(R u64 Z2451 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R (R Z1735 u33 33) u50 50),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R Z272 u5 5),(R (R Z3960 u63 63) u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨Z508,Z4151,Z508,Z508⟩,Z1305,Z2192,Z3318⟩,⟨Z657,Z1501,Z2336,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,Z942,Z1782,Z2646⟩,⟨⟨Z376,Z4031,Z376,Z376⟩,Z1128,(R u101 Z1988 101),(R u57 Z3003 57)⟩,⟨Z531,Z1362,Z2226,Z3375⟩,⟨Z697,Z1537,Z2369,Z3610⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,Z980,Z1819,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1170 85),(R Z2063 u120 120),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z556,Z1397,Z2251,Z3445⟩,⟨Z780,Z1565,Z2413,Z3660⟩⟩,⟨⟨⟨Z172,Z3931,Z172,Z172⟩,Z1016,(R u37 Z1873 37),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,Z1225,Z2139,Z3204⟩,⟨Z593,Z1414,Z2268,Z3503⟩,⟨Z808,(R u64 Z1622 64),Z2468,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z908 u17 17) u50 50),Z1753,Z2604⟩,⟨⟨(R Z298 u69 69),Z3969,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1082 21),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨Z513,(R (R Z4167 u63 63) u127 127),Z513,Z513⟩,Z1312,Z2196,Z3323⟩,⟨(R Z666 u69 69),Z1512,Z2346,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1798,(R u56 Z2654 56)⟩,⟨⟨Z401,Z4038,Z401,Z401⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u121 Z3027 121)⟩,⟨Z539,Z1366,Z2230,Z3399⟩,⟨Z720,Z1541,Z2374,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z985 u81 81),Z1842,(R Z2698 u120 120)⟩,⟨⟨Z460,(R (R Z4064 u63 63) u127 127),Z460,Z460⟩,Z1188,(R u57 Z2074 57),(R (R Z3129 u53 53) u63 63)⟩,⟨Z560,Z1402,Z2255,Z3458⟩,⟨Z786,(R Z1579 u63 63),Z2426,Z3666⟩⟩,⟨⟨⟨Z178,(R (R Z3939 u63 63) u127 127),Z178,Z178⟩,(R Z1036 u92 92),(R u101 Z1889 101),(R u57 Z2918 57)⟩,⟨⟨Z496,Z4114,Z496,Z496⟩,(R u57 Z1242 57),Z2150,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z612 u92 92),(R u21 Z1461 21),(R u37 Z2278 37),Z3509⟩,⟨Z812,Z1635,(R Z2484 u128 128),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z924 114),(R u114 Z1758 114),Z2618⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u57 Z2949 57)⟩,⟨Z518,Z1331,Z2218,Z3331⟩,⟨Z671,Z1519,Z2354,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z962 u17 17),Z1809,(R u56 Z2666 56)⟩,⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u56 Z2030 56),(R u121 Z3040 121)⟩,⟨Z544,(R Z1388 u92 92),Z2236,Z3424⟩,⟨Z748,Z1545,Z2383,Z3641⟩⟩,⟨⟨⟨Z150,Z3919,Z150,Z150⟩,Z994,Z1850,(R u114 Z2798 114)⟩,⟨⟨Z471,Z4070,Z471,Z471⟩,(R u56 Z1195 56),(R u121 Z2100 121),Z3158⟩,⟨Z566,Z1406,Z2260,Z3488⟩,⟨Z791,Z1585,(R u64 Z2438 64),Z3708⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,(R Z1256 u17 17),(R Z2164 u122 122),(R u64 (R u56 Z3278 56) 64)⟩,⟨(R Z616 u92 92),(R u85 Z1481 85),(R u101 Z2304 101),Z3517⟩,⟨Z817,(R (R Z1655 u92 92) u128 128),Z2488,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,Z822,Z1723,(R u114 Z2583 114)⟩,⟨⟨Z261,Z3954,Z261,Z261⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2936 121)⟩,⟨⟨Z505,Z4138,Z505,Z505⟩,(R u121 Z1277 121),Z2170,(R u64 Z3283 64)⟩,⟨(R Z642 u5 5),(R u85 Z1493 85),Z2329,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z930 u81 81),Z1773,Z2643⟩,⟨⟨Z365,Z4022,Z365,Z365⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z2999⟩,⟨Z525,(R (R Z1340 u92 92) u122 122),Z2223,Z3351⟩,⟨Z691,Z1530,Z2366,Z3606⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,(R Z1815 u97 97),Z2681⟩,⟨⟨(R u65 Z437 65),Z4053,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1167 85),Z2055,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z551,Z1393,Z2241,Z3436⟩,⟨Z777,Z1554,(R Z2406 u63 63),Z3653⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z1013,Z1868,(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,Z1216,Z2122,Z3183⟩,⟨Z589,Z1411,Z2265,Z3498⟩,⟨Z804,Z1606,Z2457,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1749,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z292,Z3964,Z292,Z292⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z510,(R (R Z4153 u63 63) u127 127),Z510,Z510⟩,Z1309,Z2193,Z3319⟩,⟨Z660,Z1506,Z2340,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,Z1785,Z2647⟩,⟨⟨Z377,(R (R Z4033 u63 63) u127 127),Z377,Z377⟩,Z1129,(R u101 Z1995 101),(R u57 Z3013 57)⟩,⟨Z532,Z1363,Z2227,Z3384⟩,⟨Z698,Z1538,Z2371,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z981,Z1822,(R u114 Z2688 114)⟩,⟨⟨(R u65 Z449 65),Z4058,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1180,Z2064,(R u57 Z3111 57)⟩,⟨Z557,Z1398,Z2252,Z3449⟩,⟨Z782,Z1570,Z2415,Z3661⟩⟩,⟨⟨⟨Z175,Z3933,Z175,Z175⟩,Z1022,(R u37 Z1875 37),(R u56 Z2882 56)⟩,⟨⟨Z489,Z4111,Z489,Z489⟩,(R Z1231 u120 120),Z2140,(R (R Z3205 u122 122) u128 128)⟩,⟨Z595,(R u21 Z1449 21),Z2269,Z3505⟩,⟨Z809,(R u64 Z1626 64),Z2472,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,Z920,(R u114 Z1754 114),Z2606⟩,⟨⟨(R Z326 u5 5),Z3971,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1083 21),Z1957,(R u121 Z2944 121)⟩,⟨Z515,Z1314,Z2203,Z3325⟩,⟨(R Z668 u69 69),Z1513,Z2347,Z3572⟩⟩,⟨⟨⟨Z87,Z3870,Z87,Z87⟩,Z954,Z1799,Z2657⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,(R u21 Z1141 21),(R u101 Z1999 101),(R u121 Z3028 121)⟩,⟨Z541,Z1367,Z2231,Z3401⟩,⟨Z721,Z1542,Z2375,Z3632⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,(R Z988 u81 81),Z1843,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z463,Z4067,Z463,Z463⟩,(R u56 Z1189 56),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨Z561,Z1403,Z2256,Z3467⟩,⟨Z788,Z1580,(R Z2432 u127 127),Z3668⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,(R Z1037 u92 92),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨⟨Z497,Z4115,Z497,Z497⟩,(R u57 Z1245 57),Z2156,(R u64 (R u56 Z3275 56) 64)⟩,⟨Z613,(R u21 Z1462 21),(R u37 Z2284 37),Z3512⟩,⟨Z813,Z1646,(R Z2485 u128 128),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z925 114),(R Z1760 u97 97),Z2619⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u57 Z2950 57)⟩,⟨Z519,(R (R Z1336 u92 92) u122 122),Z2219,Z3335⟩,⟨Z678,Z1523,Z2356,Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,Z1810,Z2667⟩,⟨⟨(R u1 Z420 1),Z4047,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1157 85),Z2042,(R u121 Z3041 121)⟩,⟨Z546,(R Z1389 u92 92),Z2237,Z3427⟩,⟨Z751,Z1546,Z2387,Z3642⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,Z1001,Z1851,Z2799⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,Z1199,(R u121 Z2102 121),(R u64 Z3161 64)⟩,⟨Z567,Z1407,Z2261,Z3491⟩,⟨Z795,Z1587,Z2439,Z3712⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨⟨Z501,(R (R Z4123 u63 63) u127 127),Z501,Z501⟩,(R u121 Z1265 121),(R Z2166 u122 122),(R u64 (R u56 Z3279 56) 64)⟩,⟨(R Z617 u92 92),(R u85 Z1482 85),(R u101 Z2310 101),Z3519⟩,⟨Z818,(R Z1656 u128 128),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z823,Z1727,(R u114 Z2586 114)⟩,⟨⟨Z262,Z3958,Z262,Z262⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u121 Z2937 121)⟩,⟨⟨Z506,Z4139,Z506,Z506⟩,Z1288,Z2188,(R u64 (R u56 Z3284 56) 64)⟩,⟨(R Z644 u5 5),Z1496,Z2330,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,Z1774,Z2644⟩,⟨⟨Z374,Z4023,Z374,Z374⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u57 Z3001 57)⟩,⟨Z528,Z1341,Z2224,Z3359⟩,⟨Z692,Z1533,Z2367,Z3608⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,(R Z1817 u97 97),Z2682⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1168 85),(R Z2060 u120 120),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨Z554,Z1395,Z2243,Z3437⟩,⟨Z778,Z1558,Z2409,Z3656⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,Z1014,Z1869,Z2851⟩,⟨⟨Z479,Z4104,Z479,Z479⟩,Z1219,Z2135,Z3192⟩,⟨Z590,Z1412,Z2266,Z3500⟩,⟨Z806,Z1609,Z2462,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3789,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z897,(R u114 Z1750 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3965,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z511,Z4165,Z511,Z511⟩,Z1310,Z2194,Z3321⟩,⟨Z663,Z1507,Z2341,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3865,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,(R Z1788 u33 33),(R u56 Z2652 56)⟩,⟨⟨Z379,Z4034,Z379,Z379⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u57 Z3014 57)⟩,⟨Z533,Z1364,Z2228,Z3385⟩,⟨Z700,Z1539,Z2372,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,Z1825,(R u114 Z2689 114)⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,Z1182,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨Z558,Z1399,Z2253,Z3452⟩,⟨Z783,(R Z1575 u63 63),Z2417,Z3663⟩⟩,⟨⟨⟨Z176,Z3937,Z176,Z176⟩,Z1031,(R u37 Z1879 37),(R u57 Z2914 57)⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,Z1235,Z2141,(R (R Z3206 u122 122) u128 128)⟩,⟨Z604,(R u21 Z1452 21),Z2271,Z3506⟩,⟨Z810,Z1627,Z2474,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u114 Z1755 114),Z2615⟩,⟨⟨Z332,Z3972,Z332,Z332⟩,Z1102,Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨Z516,Z1319,Z2205,Z3327⟩,⟨(R Z669 u69 69),Z1517,Z2348,Z3574⟩⟩,⟨⟨⟨Z88,Z3871,Z88,Z88⟩,Z956,Z1800,(R u56 Z2664 56)⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R u21 Z1142 21),Z2009,(R u121 Z3029 121)⟩,⟨Z542,Z1379,Z2232,Z3408⟩,⟨Z723,Z1543,Z2379,Z3637⟩⟩,⟨⟨⟨Z141,(R (R Z3917 u63 63) u127 127),Z141,Z141⟩,Z989,Z1844,(R u114 Z2796 114)⟩,⟨⟨Z465,Z4068,Z465,Z465⟩,Z1193,(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨Z564,Z1404,Z2257,Z3470⟩,⟨Z789,Z1582,(R Z2434 u127 127),Z3670⟩⟩,⟨⟨⟨Z182,Z3944,Z182,Z182⟩,(R Z1039 u92 92),(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨Z498,Z4117,Z498,Z498⟩,(R u57 Z1248 57),Z2158,(R u64 Z3276 64)⟩,⟨(R Z614 u92 92),(R u21 Z1464 21),(R u37 Z2287 37),Z3514⟩,⟨Z815,(R Z1653 u92 92),(R Z2486 u128 128),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z927 114),Z1765,Z2630⟩,⟨⟨Z343,(R (R Z3980 u63 63) u127 127),Z343,Z343⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u57 Z2952 57)⟩,⟨Z520,(R (R Z1337 u92 92) u122 122),Z2220,Z3337⟩,⟨Z681,Z1524,Z2358,Z3598⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,Z1811,(R u114 Z2675 114)⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1158 85),Z2046,Z3052⟩,⟨Z547,(R Z1390 u92 92),Z2238,Z3432⟩,⟨Z771,Z1547,Z2389,Z3644⟩⟩,⟨⟨⟨Z155,Z3923,Z155,Z155⟩,Z1007,Z1860,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z474,Z4076,Z474,Z474⟩,(R u56 Z1200 56),(R u121 Z2106 121),(R u64 Z3162 64)⟩,⟨Z586,Z1408,Z2262,Z3493⟩,⟨Z796,Z1591,(R u64 Z2443 64),Z3713⟩⟩,⟨⟨⟨Z190,Z3950,Z190,Z190⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z502,Z4124,Z502,Z502⟩,(R u121 Z1268 121),(R Z2167 u122 122),(R u64 Z3280 64)⟩,⟨Z619,(R u85 Z1487 85),(R u101 Z2317 101),Z3521⟩,⟨Z819,(R (R Z1657 u92 92) u128 128),(R u121 (R u114 Z2516 114) 121),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
