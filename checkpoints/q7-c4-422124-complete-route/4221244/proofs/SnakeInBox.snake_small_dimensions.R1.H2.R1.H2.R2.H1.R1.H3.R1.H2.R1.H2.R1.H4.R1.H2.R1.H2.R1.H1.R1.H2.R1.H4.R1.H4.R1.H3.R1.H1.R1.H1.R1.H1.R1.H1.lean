import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2570154 : Store4 := (node (node (node (node (node (lf 1106053) (lf 14027432133) (lf 17249067261) (lf 1106053)) (node (lf 6641530511650192507012) (lf 119311441666201) (lf 14362632278) (lf 6641530511650192507012)) (node (lf 8486285992611741450374) (lf 9076870068535266394278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 9445818463007429755056) (lf 12819226783) (lf 12819226783))) (node (node (lf 7231862348606289805445) (lf 16040714383) (lf 3318163) (lf 7231862348606289805445)) (node (lf 6715326495144419672198) (lf 139103322218715) (lf 1597622) (lf 6715326495144419672198)) (node (lf 15906218125) (lf 132506789404901) (lf 15906218125) (lf 15906218125)) (node (lf 1859779) (lf 1859763) (lf 1859779) (lf 1859779))) (node (node (lf 6198790635083801870468) (lf 14698602707) (lf 3441021) (lf 6198790635083801870468)) (node (lf 8117414157133615890572) (lf 123710025195735) (lf 125357748158536) (lf 8117414157133615890572)) (node (lf 1387141674136125476) (lf 132507057823949) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 127007486189767) (lf 16577781943) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 6493974569610265067656) (lf 9076770979996205891734) (lf 14362542166) (lf 6493974569610265067656)) (node (lf 15100813465) (lf 9445746397715736690848) (lf 136355548954736) (lf 15100813465)) (node (lf 1116992775226982552) (lf 140203907735727) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 7969930299079227113608) (lf 1711436586065690716) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 1204359) (lf 15906480325) (lf 141304224686305) (lf 1204359)) (node (lf 87421443301523) (lf 119311307448473) (lf 16107462768) (lf 87421443301523)) (node (lf 10994736881380318609442) (lf 62129454243941) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 140200551833759) (lf 2056437) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 11208351879) (lf 132505178595529) (lf 3514795) (lf 11208351879)) (node (lf 32437673631771) (lf 139103322218709) (lf 15033876576) (lf 32437673631771)) (node (lf 16040452263) (lf 136904835899593) (lf 16040452263) (lf 16040452263)) (node (lf 125907840344261) (lf 16712114389) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 42333143965709) (lf 121510330671253) (lf 10201726992) (lf 42333143965709)) (node (lf 8191210140627843072142) (lf 123710025162911) (lf 136353669906516) (lf 8191210140627843072142)) (node (lf 12148056213) (lf 132507057627309) (lf 12148056213) (lf 12148056213)) (node (lf 127007083520135) (lf 991320) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 12013756563) (lf 66526426882133) (lf 1925272) (lf 12013756563)) (node (lf 1466531) (lf 8634112179769926238370) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 9372022478413690945710) (lf 1548349) (lf 1548349)) (node (lf 8560262142083443753096) (lf 9445872513900345131196) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 1597587) (lf 1695823) (lf 3522845) (lf 1597587)) (node (lf 118208171548823) (lf 9150562459341049888920) (lf 109962437656616) (lf 118208171548823)) (node (lf 1925293) (lf 66527500755017) (lf 1925293) (lf 1925293)) (node (lf 1548465) (lf 2056439) (lf 1548465) (lf 1548465))) (node (node (lf 7305658333200028598407) (lf 132506252353741) (lf 3408231) (lf 7305658333200028598407)) (node (lf 120407194820755) (lf 139103053717709) (lf 16107618416) (lf 120407194820755)) (node (lf 62125695639569) (lf 9150666052578913616040) (lf 62125695639569) (lf 62125695639569)) (node (lf 125907571875973) (lf 16443547861) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 918828892453732493) (lf 9002984002601856041108) (lf 1335448) (lf 918828892453732493)) (node (lf 53328528777233) (lf 140202699579599) (lf 126459138850916) (lf 53328528777233)) (node (lf 9076653868811560468630) (lf 9298240007368015970476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7896134315035445444742) (lf 8523849851) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 117108525670547) (lf 66526426865737) (lf 17046896766) (lf 117108525670547)) (node (lf 125906229436549) (lf 9003074085041039229124) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091053) (lf 132507057856721) (lf 16980091053) (lf 16980091053)) (node (lf 1794253) (lf 1720444884832075870) (lf 1794253) (lf 1794253)))) (node (node (node (lf 13221568645) (lf 14027448463) (lf 3547567) (lf 13221568645)) (node (lf 118209782145171) (lf 9224371956933029675162) (lf 131952670539816) (lf 118209782145171)) (node (lf 11879686309) (lf 66527500738601) (lf 11879686309) (lf 11879686309)) (node (lf 1153025970829394080) (lf 2056419) (lf 1153025970829394080) (lf 1153025970829394080))) (node (node (lf 84122371432581) (lf 8855446076609906966672) (lf 3449251) (lf 84122371432581)) (node (lf 981886983818403986) (lf 9298167940976811278492) (lf 15436636262) (lf 981886983818403986)) (node (lf 16174686381) (lf 2056427) (lf 16174686381) (lf 16174686381)) (node (lf 8412634141899923931268) (lf 17114783975) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 96217938927759) (lf 119311441649815) (lf 1245251) (lf 96217938927759)) (node (lf 15100813471) (lf 12986944728738600452128) (lf 136354877866086) (lf 15100813471)) (node (lf 2039991) (lf 140203907735783) (lf 2039991) (lf 2039991)) (node (lf 1646665) (lf 17114816731) (lf 1646665) (lf 1646665))) (node (node (lf 117110136316053) (lf 119311441764505) (lf 1490979) (lf 117110136316053)) (node (lf 100617059360903) (lf 9003074085041038983332) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325179) (lf 9445818464107210014896) (lf 17114325179) (lf 17114325179)) (node (lf 1925327) (lf 9445881521099197104318) (lf 1925327) (lf 1925327))))) (node (node (node (node (lf 1204357) (lf 14832771277) (lf 141304358904033) (lf 1204357)) (node (lf 7822230220957885309074) (lf 123709622493385) (lf 15302156388) (lf 7822230220957885309074)) (node (lf 8486322021408760414342) (lf 8781695141208057757862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325167) (lf 1007667) (lf 17114325167) (lf 17114325167))) (node (node (lf 10134560903) (lf 1712209) (lf 3408225) (lf 10134560903)) (node (lf 10805780629) (lf 139103053766869) (lf 13423263816) (lf 10805780629)) (node (lf 11879702695) (lf 128108608659657) (lf 11879702695) (lf 11879702695)) (node (lf 1613893) (lf 1728691) (lf 1613893) (lf 1613893))) (node (node (lf 7379454317793767399558) (lf 14430134419) (lf 3506557) (lf 7379454317793767399558)) (node (lf 88521357615255) (lf 140202833862875) (lf 126457259802696) (lf 88521357615255)) (node (lf 1387141674136125460) (lf 132507057823917) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 113812943986823) (lf 16577650871) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 7674638256168252833928) (lf 9076798002144061472918) (lf 15033630816) (lf 7674638256168252833928)) (node (lf 15100813457) (lf 9445746396616225063072) (lf 138555109113976) (lf 15100813457)) (node (lf 12685107355) (lf 140203773255855) (lf 12685107355) (lf 12685107355)) (node (lf 8560226109437932765320) (lf 1711436586065690684) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 1335431) (lf 13758931085) (lf 17249050849) (lf 1335431)) (node (lf 100615582834835) (lf 136903762026649) (lf 16644333688) (lf 100615582834835)) (node (lf 1433773) (lf 66527500755045) (lf 1433773) (lf 1433773)) (node (lf 140200551768223) (lf 2007267) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 13355835527) (lf 114912858284177) (lf 3539297) (lf 13355835527)) (node (lf 50029859676187) (lf 123709890928797) (lf 15302312036) (lf 50029859676187)) (node (lf 16040583343) (lf 128108474212521) (lf 16040583343) (lf 16040583343)) (node (lf 112713432342661) (lf 16980549861) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 95117487743109) (lf 9003002018649834406084) (lf 136349106503696) (lf 95117487743109)) (node (lf 8191210140077751713934) (lf 140202833862863) (lf 126458199326806) (lf 8191210140077751713934)) (node (lf 12282388647) (lf 139104127590605) (lf 12282388647) (lf 12282388647)) (node (lf 127008023109831) (lf 8121024600) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1220629) (lf 66526963769431) (lf 16107372656) (lf 1220629)) (node (lf 1859747) (lf 13134568226422340206660) (lf 1859747) (lf 1859747)) (node (lf 68723570810909) (lf 1974385) (lf 68723570810909) (lf 68723570810909)) (node (lf 12175328519692063703106) (lf 9445872513900345000124) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 873787397950718084) (lf 14027448519) (lf 3309867) (lf 873787397950718084)) (node (lf 100615582834823) (lf 14967087323) (lf 117659019165736) (lf 100615582834823)) (node (lf 1532079) (lf 66527500754985) (lf 1532079) (lf 1532079)) (node (lf 1548449) (lf 2023651) (lf 1548449) (lf 1548449))) (node (node (lf 40134926016521) (lf 132506252353737) (lf 3441009) (lf 40134926016521)) (node (lf 120409073901723) (lf 121510330736797) (lf 16644489336) (lf 120409073901723)) (node (lf 11879702673) (lf 1941739) (lf 11879702673) (lf 11879702673)) (node (lf 125908377247941) (lf 16443547829) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 918828892453707908) (lf 9003002017000365523092) (lf 11275534376) (lf 918828892453707908)) (node (lf 88521357631641) (lf 122609976598687) (lf 131956697071716) (lf 88521357631641)) (node (lf 1499317) (lf 9298226494919463764140) (lf 1499317) (lf 1499317)) (node (lf 8486430125394151096454) (lf 17114833147) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 117110136283283) (lf 66526963769417) (lf 136349911810076) (lf 117110136283283)) (node (lf 6641602578041397330052) (lf 9003074085041039229092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091037) (lf 141303419347153) (lf 16980091037) (lf 16980091037)) (node (lf 1925325) (lf 9445881521099734106334) (lf 1925325) (lf 1925325)))) (node (node (node (lf 13221601413) (lf 14966972615) (lf 3408201) (lf 13221601413)) (node (lf 118208171532423) (lf 1810525) (lf 136350717116456) (lf 118208171532423)) (node (lf 15906250925) (lf 66528037642281) (lf 15906250925) (lf 15906250925)) (node (lf 1614019) (lf 2056403) (lf 1614019) (lf 1614019))) (node (node (lf 110511187370117) (lf 14430150867) (lf 3375485) (lf 110511187370117)) (node (lf 85837127663781805736280084) (lf 1826911) (lf 16107724912) (lf 85837127663781805736280084)) (node (lf 16174686377) (lf 1941613) (lf 16174686377) (lf 16174686377)) (node (lf 8412670172895966150788) (lf 17114783959) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 96217938911367) (lf 9076798002144061571270) (lf 1597592) (lf 96217938911367)) (node (lf 123705863938193) (lf 9445746397716005191888) (lf 16108052592) (lf 123705863938193)) (node (lf 1482905) (lf 132507192058063) (lf 1482905) (lf 1482905)) (node (lf 99135754527527676485877828) (lf 17114816699) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 117108525670533) (lf 123709622509769) (lf 1491107) (lf 117108525670533)) (node (lf 127005875364007) (lf 1892455) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 8892402629997261095088) (lf 12819292335) (lf 12819292335)) (node (lf 1794243) (lf 9445881518900173848766) (lf 1794243) (lf 1794243))))) (node (node (node (node (lf 1335429) (lf 15906513101) (lf 17249067249) (lf 1335429)) (node (lf 7822230218758660702340) (lf 123709622493337) (lf 15436374118) (lf 7822230218758660702340)) (node (lf 1384489) (lf 9076843046387410583718) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 811059) (lf 17114325151) (lf 17114325151))) (node (node (lf 11208302727) (lf 62127843385361) (lf 3473761) (lf 11208302727)) (node (lf 10268876937) (lf 121510733455517) (lf 14228570196) (lf 10268876937)) (node (lf 12819226791) (lf 132506789404873) (lf 12819226791) (lf 12819226791)) (node (lf 55531042054213) (lf 9224480056518695862450) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 7379454317793767399556) (lf 14698569875) (lf 3359103) (lf 7379454317793767399556)) (node (lf 8191075032088930599054) (lf 123710025162959) (lf 131954818023496) (lf 8191075032088930599054)) (node (lf 1387137825643986964) (lf 139104396091597) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 127008023060679) (lf 2039929) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10134659219) (lf 9076798001593970114710) (lf 15302066276) (lf 10134659219)) (node (lf 1351843) (lf 6913040483) (lf 139654620758136) (lf 1351843)) (node (lf 12819325083) (lf 8855513644349823500462) (lf 12819325083) (lf 12819325083)) (node (lf 8560262138234951729288) (lf 1711436586065559612) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 1597575) (lf 15906611405) (lf 17248952545) (lf 1597575)) (node (lf 118207768879251) (lf 123709622395033) (lf 12215189544) (lf 118207768879251)) (node (lf 1417379) (lf 57731273498665) (lf 1417379) (lf 1417379)) (node (lf 1564849) (lf 2007251) (lf 1564849) (lf 1564849))) (node (node (lf 13355901063) (lf 123709085556937) (lf 3391845) (lf 13355901063)) (node (lf 120407060603027) (lf 139103322218701) (lf 15436529766) (lf 120407060603027)) (node (lf 16040452239) (lf 132506789159081) (lf 16040452239) (lf 16040452239)) (node (lf 125908377215173) (lf 16980549845) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 95118293082253) (lf 8117540287063797563540) (lf 10470227996) (lf 95118293082253)) (node (lf 18144022470673) (lf 140202699612375) (lf 136353804124246) (lf 18144022470673)) (node (lf 12819292327) (lf 139104127590573) (lf 12819292327) (lf 12819292327)) (node (lf 118211393151111) (lf 8121024600) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 46732801187861) (lf 66526426882121) (lf 16644243576) (lf 46732801187861)) (node (lf 55528894308389) (lf 13134568226422340206628) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091067) (lf 13577312605488242360368) (lf 16980091067) (lf 16980091067)) (node (lf 1695949) (lf 9445872513899808129212) (lf 1695949) (lf 1695949)))) (node (node (node (lf 10000343173) (lf 14966989007) (lf 3391797) (lf 10000343173)) (node (lf 118207768879239) (lf 14832853147) (lf 125355600674856) (lf 118207768879239)) (node (lf 1532067) (lf 66528037642341) (lf 1532067) (lf 1532067)) (node (lf 12685025441) (lf 2023635) (lf 12685025441) (lf 12685025441))) (node (node (lf 110511187370119) (lf 132506252353681) (lf 3457393) (lf 110511187370119)) (node (lf 120409073868947) (lf 139103053717661) (lf 16912924796) (lf 120409073868947)) (node (lf 16174686383) (lf 1958123) (lf 16174686383) (lf 16174686383)) (node (lf 125908377182341) (lf 16443416757) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 87420906365063) (lf 9003002018649834291348) (lf 12080840756) (lf 87420906365063)) (node (lf 10805829785) (lf 9371954918371161129118) (lf 136354743648356) (lf 10805829785)) (node (lf 1499305) (lf 69826572574823) (lf 1499305) (lf 1499305)) (node (lf 8486466154191170060422) (lf 16980599003) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 117108525703317) (lf 123709622509781) (lf 136350046027806) (lf 117108525703317)) (node (lf 8412526040113757855906) (lf 8707908163813707907236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325111) (lf 132507057660081) (lf 12819325111) (lf 12819325111)) (node (lf 1695939) (lf 9445881521099734106302) (lf 1695939) (lf 1695939)))) (node (node (node (lf 11074183301) (lf 16040714439) (lf 3424585) (lf 11074183301)) (node (lf 118209782210711) (lf 68725987057693) (lf 12215287860) (lf 118209782210711)) (node (lf 15906218149) (lf 62129453998121) (lf 15906218149) (lf 15906218149)) (node (lf 1630403) (lf 2056371) (lf 1630403) (lf 1630403))) (node (node (lf 110512261111941) (lf 14698586323) (lf 3391869) (lf 110512261111941)) (node (lf 85837127663781805736230924) (lf 69825498701911) (lf 16644595832) (lf 85837127663781805736230924)) (node (lf 12282388627) (lf 68727060930661) (lf 12282388627) (lf 12282388627)) (node (lf 1630279) (lf 17114783927) (lf 1630279) (lf 1630279))) (node (node (lf 927837190414786694) (lf 8191327264458147414166) (lf 13423018056) (lf 927837190414786694)) (node (lf 15100813469) (lf 9445746397716005191840) (lf 16643981419) (lf 15100813469)) (node (lf 1384601) (lf 132507192058031) (lf 1384601) (lf 1384601)) (node (lf 99135754527527676485861384) (lf 9372081034554964132026) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 117110136348821) (lf 136904298930391) (lf 1597603) (lf 117110136348821)) (node (lf 6715398561535624495238) (lf 13208337187768711561254) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 9445818464107209818288) (lf 12819292319) (lf 12819292319)) (node (lf 1925339) (lf 9408965512754617893054) (lf 1925339) (lf 1925339))))) (node (node (node (node (lf 1597573) (lf 14832738501) (lf 17249067233) (lf 1597573)) (node (lf 7822230220957885309060) (lf 136903762026697) (lf 1925283) (lf 7822230220957885309060)) (node (lf 8560081976655523119240) (lf 1908841) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015642808479) (lf 2023669) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 13355786375) (lf 123709085573321) (lf 3490145) (lf 13355786375)) (node (lf 7969714099905612644488) (lf 123709890928845) (lf 14362787926) (lf 7969714099905612644488)) (node (lf 11745419407) (lf 132506789388489) (lf 11745419407) (lf 11745419407)) (node (lf 117111747322053) (lf 16980582645) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 24740957921293) (lf 1744981) (lf 3383707) (lf 24740957921293)) (node (lf 8191210140627843104918) (lf 140202833862871) (lf 136352864600136) (lf 8191210140627843104918)) (node (lf 1387141674136010772) (lf 139104396091565) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 118210990497927) (lf 991336) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 10403111059) (lf 1777753) (lf 15436284006) (lf 10403111059)) (node (lf 1368227) (lf 15504023779) (lf 1368227) (lf 1368227)) (node (lf 12550824091) (lf 9372026984762365821102) (lf 12550824091) (lf 12550824091)) (node (lf 8560262142083443769480) (lf 9445872513900345131228) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 1335443) (lf 15906480269) (lf 3416479) (lf 1335443)) (node (lf 87421443301511) (lf 136903761928345) (lf 13087604776) (lf 87421443301511)) (node (lf 1532077) (lf 66528037642343) (lf 1532077) (lf 1532077)) (node (lf 2105535) (lf 2007219) (lf 2105535) (lf 2105535))) (node (node (lf 13356032135) (lf 132505178579145) (lf 3424613) (lf 13356032135)) (node (lf 120409073885339) (lf 139103322218653) (lf 1925302) (lf 120409073885339)) (node (lf 62125695688745) (lf 9150634525732254580904) (lf 62125695688745) (lf 62125695688745)) (node (lf 117111478853765) (lf 16980549813) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 918828891648401540) (lf 9003002018649834406036) (lf 1245219) (lf 918828891648401540)) (node (lf 53328528793629) (lf 122610245099679) (lf 136354475212896) (lf 53328528793629)) (node (lf 12819292311) (lf 8855504637150434525356) (lf 12819292311) (lf 12819292311)) (node (lf 127008023044231) (lf 9445854497302812360920) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 117108257235091) (lf 66526963769429) (lf 16912679036) (lf 117108257235091)) (node (lf 125906229469349) (lf 13134550210374361710628) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 13577312604388730732592) (lf 16980091061) (lf 16980091061)) (node (lf 1679555) (lf 9445872510601273245884) (lf 1679555) (lf 1679555)))) (node (node (node (lf 11074084997) (lf 16040730831) (lf 3506485) (lf 11074084997)) (node (lf 118209782161559) (lf 14967070931) (lf 126455112319016) (lf 118209782161559)) (node (lf 1053944579064430754) (lf 66527500738633) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1450145) (lf 2023603) (lf 1450145) (lf 1450145))) (node (node (lf 110512261111943) (lf 8855378520966094717072) (lf 3482023) (lf 110512261111943)) (node (lf 837756402579759250) (lf 139103053652125) (lf 17047142526) (lf 837756402579759250)) (node (lf 11879686289) (lf 1925347) (lf 11879686289) (lf 11879686289)) (node (lf 8412670172896167502018) (lf 9298276040562678857908) (lf 8412670172896167502018) (lf 8412670172896167502018))) (node (node (lf 96216999387271) (lf 1761367) (lf 1491096) (lf 96216999387271)) (node (lf 123705863954585) (lf 9371950412022486253726) (lf 131956831289446) (lf 123705863954585)) (node (lf 1499289) (lf 62129856897071) (lf 1499289) (lf 1499289)) (node (lf 8486466157489704943750) (lf 16980598971) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 117108257235077) (lf 119311441764553) (lf 11275624488) (lf 117108257235077)) (node (lf 1368103) (lf 9003056068993060733092) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9445818464107210014928) (lf 12819325087) (lf 12819325087)) (node (lf 1794255) (lf 9445881521099733975230) (lf 1794255) (lf 1794255)))) (node (node (node (lf 13221666949) (lf 16040845519) (lf 3293515) (lf 13221666949)) (node (lf 118209782145159) (lf 123709890978005) (lf 1491011) (lf 118209782145159)) (node (lf 15906349229) (lf 66527500509225) (lf 15906349229) (lf 15906349229)) (node (lf 1728707) (lf 1859795) (lf 1728707) (lf 1728707))) (node (node (lf 110512261243017) (lf 14295916691) (lf 3416479) (lf 110512261243017)) (node (lf 103914654638235) (lf 53332690001951) (lf 116561655005256) (lf 103914654638235)) (node (lf 1482805) (lf 139104396091621) (lf 1482805) (lf 1482805)) (node (lf 118211393167559) (lf 16577781975) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 927837191354310790) (lf 9076798002144061571222) (lf 14228324436) (lf 927837191354310790)) (node (lf 10805780625) (lf 9445746397716005126304) (lf 16644923512) (lf 10805780625)) (node (lf 2039961) (lf 140203907735759) (lf 2039961) (lf 2039961)) (node (lf 8560262142083443769540) (lf 2072701) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 117110136283269) (lf 123709622509721) (lf 14228414548) (lf 117110136283269)) (node (lf 8486322024707362447522) (lf 9076870068535266394310) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325175) (lf 9445818464106941382832) (lf 17114325175) (lf 17114325175)) (node (lf 1053962173398220994) (lf 141304359002337) (lf 1053962173398220994) (lf 1053962173398220994))))))
set_option maxRecDepth 65536 in
private def p2570154 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e60bc8183022d 0x10b2273c40705c5 0xe241f6442d887e 0xb4412d43ed87de) (w 0xe2c17c43ef8776 0x4b402e42f585ea 0xe5c1d08300825b 0xe541cd83f285f3)) (q (w 0xcfc00f81b8872f 0xf541f3824b049e 0x932274c23d075a 0x93a126c255071a) (w 0x9561d683e70736 0x13ae1d683d307cd 0x1112276c3bb04bd 0x98a21dc43b088e))) (q (q (w 0x6fc12ec25d072a 0x6bc1284263858a 0x45a03fc07f072b 0x12fa0bbc1770302) (w 0x1322145c28b051e 0xa2e14584c70512 0x11b422e828708bd 0x10041f5428b8516)) (q (w 0x5bc1d7828f87a6 0x111e20382dc888b 0x1232263c32b05e1 0x114a246c15702ba) (w 0x1236246845702aa 0x109e16c8429084d 0x982211c42305b1 0x69c1254429838a)))) (q (q (q (w 0xfa61e983e889df 0xb1c278c1c704b9 0x13d60d3824c89e7 0x107a27bc23305c5) (w 0x4240f584130842 0xebc0b783ea8213 0x7ae1c282ee82df 0x93a177c3d7022d)) (q (w 0x79a1d7c2b5075a 0x10521ebc1e50402 0x12f40094413887e 0xf5414c441f8916) (w 0xa4c10381fe8843 0x10fe17082e30436 0xa6225ec38f07cd 0x1102056c245015a))) (q (q (w 0xacc27a42458872 0x13e60af84608883 0x57c27dc15908ad 0x13fe0d682f689fb) (w 0xbc417b811d06a1 0x14061a582f086a3 0xde4109834903fd 0xdda281c19d06fe)) (q (w 0xddc1a9837f0236 0x14161ed811686a7 0x141e09281230331 0x109421ac4370869) (w 0x14260bf83f4886f 0xbda282c3390a09 0x6241fe450b836a 0x50c1c183e48313))))) (q (q (q (q (w 0x103c20a843d0287 0xf960da824c8707 0x50e22184170285 0x97a1f0c33d07c1) (w 0x49c02e43fd8476 0x103e0d1824c80bb 0xbb220ac23b04a1 0xde20a2c145070a)) (q (w 0xfc2176c37f040a 0x2ac084438586aa 0xb9c18240a98152 0x426122842e8157) (w 0x96a122c2c504b5 0x982182c2410582 0xf0c04c83f18486 0x5fc16383f6882f))) (q (q (w 0x10e4219442f8786 0x10e611682e28867 0xb24170443d855a 0xf8e19e83e28593) (w 0x7741b784330839 0xff2019c033044a 0x101c21741dd84ea 0xc7c18984c2844b)) (q (w 0x1e603c8250883b 0x2ec05e80470151 0xb0412e4047819a 0xe241c385088153) (w 0xc6c18c84d28177 0x10ce16384ec885f 0x79a221c50507e9 0x93a261c233064a)))) (q (q (q (w 0x5b408b44ed8552 0xb9c17f416d82e2 0x130e0e484c28a13 0xfec1fb83610a09) (w 0xc7c18d84c486c3 0xfe41c883fa898b 0x4b6110812c87f3 0x40a014c02900b9)) (q (w 0x39c07f405d81ce 0x40e19c83dc81ff 0x75a110c33506d1 0xcd41b241d7833a) (w 0x74e0ce81d28673 0x742174c1a105d1 0x66c0db41d1833a 0x6ee0cd81ba836f))) (q (q (w 0x98a0dcc19b0371 0x39c07e426384f6 0x39e073810081fb 0xd9a080c19d03a9) (w 0xccc1a741d5866a 0x3ce07280f28667 0x13ca07ac0e501e9 0xec427f433584f6)) (q (w 0xd961d8850a869f 0x10fa03cc3b500f1 0x44428143678336 0xda60fd84e88223) (w 0x1042019c1310065 0x7d400943dd8832 0x67e0cf801283eb 0x4a0cdc19b0025)))))) (q (q (q (q (q (w 0x684009419d833a 0x7be0f780128343 0x4a0fdc1fb0025 0x12ec00943fb891e) (w 0x106625080128823 0x4a21fc4b90025 0x440ff401388b6 0x116e23e81fe8023)) (q (w 0x7fa003c00703fd 0x121c22d400d801a 0xba607582e883ff 0xfea0d0c0eb0341) (w 0x122420843fb88ee 0x106623d84188823 0x4a21fc485087d 0x7c41b4401388a2))) (q (q (w 0xce18e803286d3 0x5020a2c0ed0289 0x130a0a0c0ed03d6 0xc6426041eb806a) (w 0x6b40f4431d863e 0x50222dc233064e 0x107a0a0c413085a 0x137c003800d0022)) (q (w 0xb0c165800c88fb 0xccc08f83ea890b 0x934104839b090f 0xaa412a83ad049e) (w 0x8cc19681e684ab 0xc2c18a84d6891f 0x121e24383e68943 0xfb41f5811b05dd)))) (q (q (q (w 0x12e61e983f685df 0x4ce09b8133022d 0xfba029c20b00a5 0xac4277420b837e) (w 0x12e620084b88977 0xbaa04dc09b09e1 0xb4c12e42eb867a 0x1fe1da807e85a7)) (q (w 0x96a19ec40107d1 0xfaa1f4c3bf038a 0xd641fc44c1873a 0x137e0e282fe8987) (w 0x10a2274c0fb02a1 0x992278c23b04ee 0x672279c151005e 0x3ec18044ff8022))) (q (q (w 0x27c130450386ba 0xd82282c3c3038e 0x110a1b0c40502f2 0x101409c813502f2) (w 0xc941ac82ec8887 0xbb620283590886 0xfa613b823b07d1 0x79a17ec43105f9)) (q (w 0x6e2218c325038a 0x944103850b800e 0x4d408b450d849e 0x71c27f450f8272) (w 0x3420844ff837e 0xb62208c4db0022 0xdbe1b78437886e 0x77a174c33705d1))))) (q (q (q (q (w 0x94200cc1e70032 0x4ac19c407380e6 0x79e01181e08257 0xcde0e3809f04b9) (w 0x96a19cc243033d 0x89c1704511859a 0x145610d81d68a27 0xf9a28bc2a90499)) (q (w 0xd642214519867e 0xd041c044438772 0x147604b825e8a37 0xc5624a83150931) (w 0x125a28fc035033d 0x982188c4910622 0xad414744918476 0xb9417542b582e6))) (q (q (w 0x148611d824a85d7 0x148e14181ad0495 0xfb2091c12301cd 0x8cc17045258552) (w 0x93a294c27b0a4f 0xb7a00fc24b003e 0xfca11ac409046a 0xfe2295c3b906b2)) (q (w 0x47407942cb8596 0x14be0b983ec8a5b 0x942214c3bf0851 0xeb42764531835a) (w 0x14ce0e583ee89db 0x14d612d802d04bd 0xbca0e6c1cd04b9 0x4ac1fb42f3867e)))) (q (q (q (w 0xec4298412b87e6 0x9dc1d684ba8a63 0x8a40f444bb8476 0x14e618f83ca8a6f) (w 0x14620e4c1c903c9 0x38416e45198756 0x8fc127453b8816 0x73604a81cc8a7b)) (q (w 0x14c21e5c2690795 0xb04210453f847e 0xad61d682b48843 0xf9a2a0c5350339) (w 0x81412585438736 0xb5a100c3ad0402 0x90429a40d781ae 0x151e12184288a8b))) (q (q (w 0xcba2a4c1ad03bd 0x8540f0432f820a 0x152e04a825d006a 0x14822a6c1d304b5) (w 0x55c24f4521835a 0x153e120825e893f 0xbc22a8c39f05e1 0xe341cf82f70a5a)) (q (w 0x154e11981e88a5b 0x54229fc06f0a7d 0xeb412545558786 0xffc27545578552) (w 0x7c416a43ff8552 0xff61e183fc89d7 0x11620c4c3bd0311 0x73c19c4459893e))))))) (q (q (q (q (q (q (w 0x73e1df825d04be 0x7a410e802703ad 0xee417f433983be 0xc0c1df81d0893f) (w 0xefc27841d18602 0x34008801289e3 0x1082234c469000e 0x32210c2a10482)) (q (w 0x10422acc227045a 0x1482208c4db000e 0x90428844db8762 0x71405545118776) (w 0x1314217831309ae 0xa9c27740ab860e 0x148604b826089df 0x74226fc2e709bd))) (q (q (w 0x11e20e8c3030426 0xf1a181c44f02ae 0x9ac1e4444f8636 0x13de14684f688f3) (w 0x48610781210665 0xb8a107c06b081d 0xa0c171440f842a 0x2342a3455b8466)) (q (w 0xe0410b82208a8f 0x8c41c0437986f2 0xa04214455d868a 0x136e13b84da8abf) (w 0x151a29fc2890a7d 0xa0c22d45478502 0x7ae14681ea88b7 0x802291c3b10a45)))) (q (q (q (w 0xa8c1b442018406 0x2ae18d80aa86d3 0x112176c3b905d9 0x21a021c0430002) (w 0xbb2022c0830006 0xc64268408383e6 0x1941f840878626 0xc4620e831085db)) (q (w 0xfb4090c1210181 0x158610483ec87e3 0xb7416f82330521 0xaac06e82e28523) (w 0xaae20682330506 0x32406580d30171 0x32e20782dc8173 0x512069c2750aad))) (q (q (w 0x9c12e4145885a 0x71418240238046 0xd341f3440f877e 0xc0c023442d890e) (w 0xc0e19184de808f 0x46608e811906f5 0x90c1e1809904bd 0xdee1038560823b)) (q (w 0x12f226fc4fb08d9 0x25c1fe439d873a 0x4cc025806087fb 0x46c0cc44bd8072) (w 0xa24126411b823e 0x78208fc1af00ee 0x13ee0d7824d002a 0x11a22b0c3210601))))) (q (q (q (q (w 0x7e4257856382ae 0xfd20f9c1f303fa 0x36406441f98772 0x34e11d80d283fb) (w 0xaa41d6823b003d 0x12be29a854c87eb 0xe122a6c02f03a5 0xabc297438587a2)) (q (w 0x1ec1f242af8816 0xbbc283815080f7 0x102c1f581990722 0x77a177c1f30756) (w 0x115a1c8c3250466 0x12721f2c45502a6 0x141e0ad849d82ae 0x56c22b43e587ca))) (q (q (w 0x127422a415b82a6 0xbbc1d584c0893b 0x13060ab84b085df 0x118c297c1570951) (w 0xd64173849e8acb 0xef40a8449f8642 0x15a60ab84a28acf 0xa3a2b5c4c108d5)) (q (w 0x1144237816d0756 0xa34293428f83e6 0xef40bf84b88a4f 0x15b61ac81f88973) (w 0xee417383590ac1 0x119c0ab84ac8ac3 0x15c61cc82f08adf 0x3ca2b9c32105e1)))) (q (q (q (w 0xb9c2b9434d869a 0x5e60f981788ae7 0xd9a08bc1f3022d 0x7cc0bb436783e6) (w 0xd460f9835082ef 0x5b21a9c1f306a5 0x7cc003416d83e6 0x4ce0f98132800f)) (q (w 0x42006c1f30019 0x7cc242401183e6 0x14360f9850c890b 0x142a1b0c1f306c1) (w 0x7cc287450b83e6 0x110e0f984428a1f 0x156227fc1f309fd 0x7cc25e455983e6))) (q (q (w 0x1c008841883e7 0x44006843e897b 0xcb42a9443f800e 0x441fd4575807e) (w 0xfc24743fb800e 0xa342ba448f851a 0x113403684548aeb 0x15de0aa845680db)) (q (w 0x15e6119832d06fd 0x12f21fdc00d07f5 0x5d408b44bd801a 0xd5e1ab836c8af7) (w 0x4ec19683390af1 0x15ee0bd857a8afb 0x15fe11681ab03c1 0x226044808f083d)))))) (q (q (q (q (q (w 0x1462047c35d0601 0x35c16d43018812 0x7b40f8820505c6 0xbd206bc48707ce) (w 0x321aec3410352 0xd9c2ba45818386 0x5421b3c233091e 0x8bc1c0448f830e)) (q (w 0x6a42b883e68aeb 0xdfa2b8c3ab0696 0x55c259458386b6 0xbda2c3c46d0b0b) (w 0x161a1a6c2f1069a 0xeac1a6458789fa 0x6c407882f6869b 0x16260b6819881e3))) (q (q (w 0x161a2c5c1050919 0xeac179458d8792 0x3ac23b83190906 0xc52072c30701ca) (w 0xc6423242f3885e 0x125c18d84d6862b 0x2f40248046885f 0x4140728488808f)) (q (w 0xc3c26840498636 0x6a428040bd89a6 0x120e114858281cb 0xade1a582b707cd) (w 0x121e1f38205090d 0xbda07dc0fb091d 0xec0d880a7003a 0x3ee1e080fa814f)))) (q (q (q (w 0x103a00dc01b00a5 0xefc181405384f6 0xc0e13c83fc85ef 0xd721fac27507e9) (w 0x10242ae435d864e 0x3c61d980f087fb 0xada1d9c3c10a05 0xa341b342b78756)) (q (w 0x37c00281f286cf 0x103e19c837683e7 0x12261ea82a101ad 0x1a247c15f09bd) (w 0x2e2268c22d044e 0x55c23640b98316 0x125a247c48f0317 0x125604384950616))) (q (q (w 0x125e229831308cd 0x126218ac31508a5 0x11da24cc30f0626 0x9a42c640498092) (w 0x119a23bc58704d3 0x682280c4650616 0x140e0068011000e 0xfaa05ec4a10179)) (q (w 0x5121c5c3990716 0x7428b41458826 0x6b41a78283069a 0xeba250c2e70646) (w 0x9321d7c071047e 0x760da8365003a 0x5121b2c47909bd 0x128422e41458632))))) (q (q (q (q (w 0xf241e3826d062a 0xd94231847708be 0x8d2136c57709be 0xdc417c40db81b6) (w 0x440cd42f9873a 0x6d40d981ff001a 0x440cf82528367 0x7fc00680070a16)) (q (w 0xe760ab826c86cb 0x182285c15d04d9 0x64400d823700ae 0x10b42ab84a102da) (w 0xf5411e848907d6 0xb8c0658201001a 0x1064005850b0816 0xeb412b80a50146))) (q (q (w 0x1dc03782850552 0x6e1ce826d00ea 0x102c12a80cb0365 0x13b411e85170552) (w 0x9b400d80e1050a 0x155a00dc39d0952 0x440ff819f0336 0xda4118800d000e)) (q (w 0xaa427b82e30196 0x15e0708409050a 0x51a00dc01b04da 0x12a2052c141041e) (w 0x155a00dc01b073a 0x55c25241418372 0xc9c2a88530828f 0x6461d6833f035a)))) (q (q (q (w 0x340cf808104a5 0x6cc0ff8011000e 0x2020dcc3ad0696 0x8c41b280070022) (w 0x156c17180cb06d2 0xaa41d681730326 0x60c165420f80ae 0xeb400f81408307)) (q (w 0x38427341418552 0x67c2ab4231850a 0x6cc0ff80070022 0xa1429d82c3090a) (w 0x94e1ff834b0552 0x6e416184b902c1 0xaa415a844504a6 0x66c12542b587fe))) (q (q (w 0x1bc10081ff001a 0xb8c244839b00ee 0xa1407080d704aa 0x32a06bc2a9075a) (w 0x60a12ac28501c2 0xf7c12a828f06c6 0x94c24341838552 0xf4c15483ad0462)) (q (w 0x94e03280808463 0x35e154825501ad 0xa3e141822d05b5 0xfac1a2839b0281) (w 0xaa41d6820f0a4a 0xb2e0c982e2841f 0xdea1a5c3eb090e 0x50412582010596)))))))) (q (q (q (q (q (q (q (w 0xeb4107834b0736 0x8841be41418552 0x6e42a185568403 0x6e615483ad0366) (w 0x34107c1ff033d 0xebc03d839b056e 0xaa40d981b90aae 0xade0ab845e8373)) (q (w 0x1142165c0e106cd 0x120a1a5c47b02ae 0x55c0094363864a 0xd9e2b184bc86cb) (w 0x15921cec26b0799 0x46c19943af88f2 0xf7e18d83cc8237 0xffe0d682890495))) (q (q (w 0x782222c2890a61 0x6b40f1447b8b02 0xc3c23541e38656 0x12541e3430f88ce) (w 0xc4618883c68907 0xcfc0d68327081d 0xc4414182330906 0xc4612b83af0812)) (q (w 0x60e1e281830569 0xf1a15ac0770a59 0x77a204c3110932 0xf1a207c1e9004e) (w 0xc462048311085e 0x102c12a823101ad 0x162c18840d78552 0x8a411780068463)))) (q (q (q (w 0x95c02b80d684ab 0x56c1d7823104da 0x35e0a4810680af 0x11e400d84010305) (w 0xebc0ad80570462 0x12cc0c5801b8b16 0x11b202bc01b02be 0x15e02b84fd0036)) (q (w 0x41e163827b04b5 0xecc17f8111022d 0x7e41cc83d907b6 0x5fc20283590886) (w 0x8941cd81068223 0x9d412d41078786 0xc4c1e3415b8476 0x62e1ad85088307))) (q (q (w 0x4620fcc38d04b5 0x42c0f6822f0442 0x93415a824a8233 0x58c05f80b68463) (w 0x8da05fc0c300ce 0x30e0f881f706d2 0x30c1198523090d 0xeb411e82a107aa)) (q (w 0xa8406c82dc8187 0x45608a80b684af 0x1182136c2a10a75 0xc3c1e342b588ee) (w 0x14c16d823305ff 0xc3e150826d056a 0x2dc12e800903a5 0x12ba188c163017e))))) (q (q (q (q (w 0xc4618883eb070e 0x106a1b4c27108b9 0x76c19d8453028a 0x2840de83ed02aa) (w 0x96c29a8067017e 0x69418883bf0a9e 0x11541208421062e 0x7dc22e846108ca)) (q (w 0x11dc12b82db0446 0x1b4180830f06d2 0xb7406e83d502de 0x8da036c26d0542) (w 0x7dc187806d01c6 0xa8416e82db03e2 0xe9c0c983ea80db 0xa8416e83d508da))) (q (q (w 0x1b6150853b00da 0x9b407180c308bd 0x1b415082dd05b6 0x18602f806080db) (w 0x118405fc01b08bd 0x3ee07d854c8187 0x1b4061827508bd 0x30c14281468187)) (q (w 0xeac08d40c380da 0xa440a2c3eb07da 0x120406c817d02da 0xf1415083d503e2) (w 0x55c0618477048e 0x3640be811a828f 0x5c41f6416d868e 0xa840f8816d0327)))) (q (q (q (w 0x14641d5842c82db 0xf540f8811702da 0x51c21080b30542 0x5420a3c15708a2) (w 0x9ec04e826501f6 0xe3c1c68387030e 0x54409381fc81f7 0x3ec2304127830e)) (q (w 0x30c23b806d03ee 0x118207dc14702ae 0x23a0b6c477013a 0x99411b81d306e2) (w 0x16402d846104f6 0x36416f80c90296 0x7dc09383a10746 0x5b41f3818708ee))) (q (q (w 0x30c0ab814701f6 0x7c41ea82a100da 0x16c1e1846080b7 0x16e061847702ae) (w 0x23e07480eb0749 0x13ca074c00f0229 0x3d401081fb013e 0x1441f583ab036e)) (q (w 0x43c0b2816302ce 0xf0c1ea81f1016e 0x45a010c0e90482 0xca028c57b09d2) (w 0x11ac2328453034a 0x11b4061845d0892 0x1b4133833b068e 0x5c41f683eb0756)))))) (q (q (q (q (q (w 0x1a413281d300a2 0x840048067016a 0x11407481550086 0x7dc06c80e301ba) (w 0xf0c21082a102de 0x9fc13e824107aa 0xb04036827b04ea 0xd1c0c940338816)) (q (w 0x1a413281d300a2 0x840048067016a 0x7c40fb82370086 0x5bc02282410786) (w 0x7440e9402187aa 0xeac004814d0662 0x75405b838b0332 0x43c0b88137085a))) (q (q (w 0x1440e940438216 0x7dc00480b500d2 0xfb4177811a808b 0x15ec02280b702c6) (w 0x7c40fb82590086 0x9f41ea82250786 0xb7c0aa8021046a 0x1b413f827504f6)) (q (w 0xb04150840b0842 0x2dc0b181448087 0x10c1328099029e 0xf540f88021046a) (w 0x9fc12083c30842 0xb7c036827b04ea 0x102c0aa82c10542 0x16409985888043)))) (q (q (q (w 0x4b417c85548087 0x74c02182370052 0x27406482650056 0x7c40fb80b302fa) (w 0x662014c2410786 0x10e28783470af6 0x540bd800100c1 0xccc0268133010a)) (q (w 0x10c11b81210236 0xabc05783eb0756 0xa401080ad02e6 0xf540b781f103ee) (w 0x9ec13a827f0842 0xa8420582df00da 0x36c02740218582 0x3a40b983f10182))) (q (q (w 0x23c042805b0756 0x43400780050916 0xa840b781f10042 0x9041e1842107aa) (w 0x1b413a827f04fa 0x86019840b0582 0x1182014c477017d 0xa2010c02102ae)) (q (w 0x86010848f02ae 0x15c05f81590991 0xce0ac846c8053 0x13b2021c1bf04b5) (w 0x8ec13a83f50102 0xdec06581fe808b 0x114154817301ba 0x120423f827501a6))))) (q (q (q (q (w 0x66a022c40b001e 0x12ec28284ff082e 0x9d406983f50282 0x1184010840b0476) (w 0xa40a9804508be 0x4742a0404d8042 0xfd40dc82c502b6 0x11841e1823b04ea)) (q (w 0x13422f840b0042 0xa40108153008a 0x10a022c2b50053 0xfb2021c2c504f6) (w 0x640cf404d832a 0x6fc0218337023a 0xb141e1827b044e 0x114c29c845c809f))) (q (q (w 0xa40aa803306d2 0x9ec16285128053 0x66c27f839080a3 0x440038411087e) (w 0xff202bc27b001a 0x134c026c345009a 0x15c156843d0ae2 0x102c18d83130632)) (q (w 0xbca02bc30704f6 0xab421e8571009a 0x124027805707f6 0x554010840b060e) (w 0x114014827b0066 0x1482010c033078e 0x55c01040298786 0xce1c381f88043)))) (q (q (q (w 0x974130829705a9 0x127c0178560808b 0x13623b84a48093 0x74a027c27f05c1) (w 0xa9c21c40578426 0x101c163804e80b3 0x16e16381dc809f 0x28402b80d90591)) (q (w 0x106202bc25f04b6 0x5fc1fc406186ca 0xeec0e98057043a 0x106202bc407058e) (w 0xed41254069812e 0x216143824a80db 0x14d2047c2c50a69 0x38422340978582))) (q (q (w 0x28603b8250813b 0x1564008800700c1 0x6b429640ad845a 0xb3c2a740af8a62) (w 0xefc0e582448167 0x8fc1da8072816b 0x2de160854e80e7 0x28205fc1c50721)) (q (w 0xa9412740a1835e 0x30e1a485748183 0x3260f681f70571 0x32e27f81bf000d) (w 0x882069c0010101 0x36e1c08377026a 0x15ca06ec22f0a35 0x74a074c1b30682))))))) (q (q (q (q (q (q (w 0x96a075c5110a8a 0x147207ac23b04f2 0x15406240fb8786 0x84c1cb83ee80ab) (w 0xec28f410d842e 0x45e0f684ea822b 0x78a08dc3bb06c1 0x34a090c0370386)) (q (w 0xf6409540098012 0x49e20284c281a7 0xbc2042c3a90109 0x22095c3b10366) (w 0x8f4128824b054a 0x4ce11781e8825b 0x10ba02dc3bb00b5 0x43c0f941358932))) (q (q (w 0x3961d580e4821f 0xb2a0a0c2a7051d 0xec41ff4145881a 0x52e14184ee828f) (w 0x62a027c0e1009d 0x90404b414d8642 0x37619380dc812f 0x43205fc27b017d)) (q (w 0xef4088410d85a2 0x1a604a80688223 0x11a0a7c3b10461 0x15c0804047819a) (w 0x33603884f480af 0x40620680e10a4d 0x384080829309ed 0x5961e883e282c7)))) (q (q (q (w 0x6740cf80290831 0x59e1e883e08053 0x5b61dd82c70a69 0x148a0b7c0710a79) (w 0x75a0b8c23d053e 0xc2c1e34173864a 0x61e1c483f282fb 0xe7c2968017069d)) (q (w 0x103406c855a802f 0x34e0fb80d281b3 0x62e2308157094d 0x320c9c2330af9) (w 0xfda047c097011e 0xde20cac3b907b2 0x6340bb81810686 0x60615384f482ef))) (q (q (w 0x7820c6c1c303bd 0x1820ccc02f004a 0x620d2c09f0132 0xf1a0d9c325038a) (w 0x9ec0d98155092e 0xf1a0d9c1570466 0x6e600c81b7860e 0x1182061c1390185)) (q (w 0x15fa0e1c45f04d2 0xa3401d855302e6 0x70c0d581ed0002 0x20c0eb41738366) (w 0xa9c06c84fb05ae 0x7c40b982830282 0x14119840d03da 0x154a002c1b30002))))) (q (q (q (q (w 0x9340eb8015064a 0x8cc003829f09f6 0x5ce0d782830002 0xdfa0d5c1c10721) (w 0x8741708197036e 0x4119840d0a2a 0xa0c0d781730356 0x5ce11982830372)) (q (w 0x6e6170829305c5 0x5cc0e5c1570385 0x162b581b3000a 0x5ce23f82690901) (w 0x6ce1a9835b0929 0xc541e081c10299 0x53607083c7092e 0xf1c18385490365))) (q (q (w 0x840a682e10436 0x5361418233081a 0x119c0d6817d08c9 0x5142bc83630672) (w 0x158c0a6813b065a 0x72c1418233081a 0x55418a83c68277 0x4ec206816302e2)) (q (w 0xd9209dc56b0396 0x32a005c00f0016 0x9ec04c8417016e 0x98c00640b78786) (w 0xf0c13d809f012e 0x2dc0148012812f 0x4ec005809704f6 0x148c2414029800a)))) (q (q (q (w 0x25e17d823b054e 0x824171819706f9 0x3e40cc8221040e 0x7b4119840d0aaa) (w 0x14141d1809f066a 0xd2410040f984f6 0x5d42bd817b0a1e 0x27c19a80f90277)) (q (w 0x3e60f68233081a 0xeda09dc1ed0275 0x40c17483a5012e 0x39c091811301ba) (w 0x54c2aa81f10042 0x90c13d84330276 0x4f404c840d0466 0x2c17d80f903de))) (q (q (w 0x119a010c1550786 0x120a04bc157064a 0x25c06180f306ba 0x3760aa8153081a) (w 0xe8c0cd80250aa9 0x10a405f8431082e 0x30c2bd80dd038a 0x9ec119840d012e)) (q (w 0x2640f740258016 0x2c0108025013e 0x8614181808017 0x84070815304a5) (w 0x103414182ab00b2 0x24e04981c2804b 0x24c0f7808b0385 0x960128173004a)))))) (q (q (q (q (q (w 0x52c07381290175 0x8fc0aa80830ace 0x204004800f027a 0x38416b817f02a6) (w 0xa9c02c802101b2 0x72c14182ab0282 0x7b40f8800b004a 0x103427e80050052)) (q (w 0x160ab845d0ad6 0x961e4826f08bd 0xf22014c01503e9 0xb0c0ca405984ce) (w 0x3b420980a48117 0x25e08481668127 0x73a034c069039d 0xb4a034c069011a))) (q (q (w 0x8f4060409f8122 0x662688018814b 0x2ee0068007041d 0x2fe15182b106cd) (w 0x3061c2843b02c9 0xbaa061c3bb01a5 0x9dc06640d98612 0x6fc04f40cd8566)) (q (w 0x3760df854a813f 0x53a00cc0530031 0x1272073c289035a 0xb34075407d80fa) (w 0xec407440eb83ee 0x13c203810c81d3 0x3e604a84f081db 0x1272040c13f0101)))) (q (q (q (w 0x3bc24e41038292 0x42609f816081df 0x1272079c13f01e5 0x1fc24e407980f2) (w 0x48e09f852c80ff 0x1272094c13f0699 0x4fc12940f181e2 0x1b6036849c827b)) (q (w 0x4b2039c0730939 0x4fc004412d827e 0x5e09f80168013 0x39a057c13f015d) (w 0x35c24e40e7827e 0x3ae13f80ea81af 0x30a056c2270159 0xb8429480ad00a6))) (q (q (w 0x80c23e4053858e 0x9dc10540c38526 0x2f41e3413f8476 0xbf2005c00b017b) (w 0x54418680f70126 0x10340aa813b0936 0x136417280c10ad6 0x136c0b5800b09aa)) (q (w 0x69c0368085045a 0x52c1c48225071e 0x19400780030476 0x7140de811d0576) (w 0x841e1827b05da 0x8403784bb08de 0x52c1c4822508e2 0x1134010806f0476))))) (q (q (q (q (w 0xe01080cd00de 0x2b2005c389003d 0x7e13d84fb060a 0x7c0e2836b0179) (w 0x136c0ec800500c2 0x9ec11d85050786 0x107c08f846c803f 0x9ec11d8505003e)) (q (w 0xc05b401f82b2 0x1242001c01f001e 0x7ba00fc1c703ce 0x19608f806f0696) (w 0x194001c00308ad 0x8ec0a58387003e 0x8413d822d034e 0x98c054800c803f))) (q (q (w 0x182010c1c704f6 0x7c11d827b011e 0x82032c06f023e 0xe1c125819b012a) (w 0x47c037834b00ca 0xc00f823b04f6 0x9340d780608007 0xc1278387011e)) (q (w 0x8613d801f0476 0xb042a780670531 0xe2402180210022 0x7c001824f070e) (w 0x115a001c23b04f6 0x98c007808d016e 0xc153829f0022 0x12d404b80d8801f)))) (q (q (q (w 0x7e25b84ab0962 0x860f080230051 0x8e11d81ad0a62 0x7a010c2490041) (w 0x68c1a58023027e 0x119c11d803304a2 0x9440d78061012a 0x10c01983c30042)) (q (w 0x32c13182c5016a 0x9ec1a58367015a 0xa7c154829b0476 0x7e0078003054e) (w 0x8ec02183c308ad 0x841ca81f48047 0xd2c0df80330476 0x9ec1628023039a))) (q (q (w 0x7c119800f0006 0xc14f82a706ce 0xf6416683f28007 0x80c04e400f8776) (w 0xbc200fc2c7009e 0x860d48341064e 0x8e19580ef05e9 0xa6193825503d1)) (q (w 0x1112019c4f90999 0xf1c259404380ea 0xa240f48329060e 0xd2c0d6853f022a) (w 0xca42c2406582ae 0x1be10182b880cf 0x33c15f84270285 0xa740b5808908ea))))))))) (q (q (q (q (q (q (q (w 0x21627e858480eb 0xd42003c213000d 0xec40d6839f036e 0x8f410180bb0452) (w 0x23e04280650a7e 0xe0a049c12f06ad 0x39a04bc16b053a 0x23e042808f036e)) (q (w 0x79410282130175 0x6b41d8832b098e 0x45411e839f0512 0x276032853f0696) (w 0x79409180e5000d 0x10dc1b64007873e 0x3440988355057a 0x138426c844b08e6))) (q (q (w 0x2a6019849b099e 0xca42c2801b0315 0xa240d6808f000e 0xd2c03281150476) (w 0x141c04e853f047a 0xa9c2ac847a800f 0xd40a381ad02e2 0x1c050853f00c2)) (q (w 0x72200dc3b10512 0xa4c03740658646 0x37412e81e1017e 0xd41448095038e) (w 0x57409a83c680df 0x14fc030803500ca 0x1c1d882890142 0xafc211408f835a)))) (q (q (q (w 0x138c23a8097019e 0x57c04bc4cf08e6 0xcc03580a3018a 0x2fc1b38293052a) (w 0x1e4109802d0056 0x6c037829b0a62 0xa24050853f00c2 0x23c0d680430762)) (q (w 0x1c0a382030446 0x37c02a80968057 0x30c271829500ea 0xa6c05f823906ce) (w 0x11cc26782030446 0x3fc08980b8805b 0x5a419e40558312 0xf7421a8093008e))) (q (q (w 0xdbc21584250676 0x4c426e82bf05b2 0x154018404781a2 0xf4c02384750112) (w 0x86422580a909ca 0x8ac10a80c9042e 0x126c01681f70422 0x133c27084d908e6)) (q (w 0xac0f283070652 0x1ac03c84590446 0xd4032829b0a62 0x6c037808f0066) (w 0xa24050853f00c2 0x1c02181470762 0x7a200dc15d035a 0xd4047801b00ce))))) (q (q (q (q (w 0x2840d6853f00c2 0x6e00382890762 0x7a40ef80350339 0x124c0c184ca8057) (w 0x57429783c904d6 0xd403281e5038e 0x284193802b0466 0x6c1a5853f0762)) (q (w 0x6b41448007010a 0xae401f8128805b 0x6740fd81a103ca 0xac1018233005a) (w 0x51c050801b064e 0xa2400380790086 0x6b41d8834b0a7e 0x140c19f812a800f))) (q (q (w 0x1c26f401b8572 0x118c23c84608057 0x5409e825d0056 0x6c11e82930a62) (w 0x77c10182330452 0xc9c00381ad03ca 0x125c00385768057 0x11840e28007078e)) (q (w 0xb6015800708f2 0xc6016800708c5 0x102019c40d0325 0x5c0718531002a) (w 0x6b428a803305c2 0x116c1198327000e 0x5c2984033881a 0x560d6803d002a)))) (q (q (q (w 0x67400881ab0065 0x116c0b882a7002a 0xc9c0d6834b0062 0xc23140118056) (w 0x46003802d0022 0x13f4008800708d9 0x8422d82b88023 0x644057839f006e)) (q (w 0x4004812d0a62 0x1c0d683b10022 0x740404009864e 0x92c126839f047e) (w 0x1c0d683b10012 0x14dc0064009864e 0x48c0cf8021006e 0x1ec0b7839f047a))) (q (q (w 0x6b41d8834b0496 0x482008c009064e 0x2ec091819f0452 0xc9c0d6834b047e) (w 0x34114818c802f 0x14c40388012801b 0xa940068007002e 0xc9c00480110566)) (q (w 0x540144013835a 0x2400882a50026 0x7d2004c327035a 0xe7c05d800d01e2) (w 0x1f42208531014a 0x1cc19383b10696 0x6a008c1ad0012 0x67c0ef806d0466)))))) (q (q (q (q (q (w 0xd2c0ce81ef03ea 0x6b40048073064e 0x8bc20740118022 0xe7c03f400d801a) (w 0x34008401381e2 0xc9c0048013035a 0x4608182f4801b 0x118423184970739)) (q (w 0xb9c0b8800708da 0x7ec1c980158a6a 0x1cc1a583270026 0x6b4004806d0526) (w 0x4200bc00d047a 0x35a008c3cf06e6 0xbc00b802306ea 0x103c1c98011004e))) (q (q (w 0x1cc1a5801303f6 0x24006823d0a62 0x5e1d881ad064e 0x4403682930029) (w 0x8f4298840f0726 0x5c0f280370762 0xc9c009800d03f6 0x6b400480730696)) (q (w 0x44081834e8023 0x24006823d0a62 0xa2c02c8009864e 0x2612381d90012) (w 0x117a006c27f01f5 0xda425f401184e2 0x65406940118022 0xf2a009c3bb0236)))) (q (q (q (w 0x86402f40158636 0x42c09b810f00c6 0x128a00bc03901be 0x18200dc4ab000e) (w 0x9fc076401d8a8e 0x8e140809e8043 0x372013c1ed01d1 0x9ec02940298502)) (q (w 0x7e13f801e8057 0x1a2016c3bb01d5 0x400b402f8696 0x4e0bc8012802f) (w 0x3f2018c10500b9 0x4140794033820a 0xde0828108806b 0x11a2019c1250065))) (q (q (w 0x105201cc29f054e 0x46401a403d836a 0x6a41938132806b 0x5e0258016807f) (w 0x1061af810d06fd 0x5a021c387030d 0x8dc0458013030a 0x13c00f802f06ce)) (q (w 0xb1c1a5802104fe 0x89400581a48027 0x2e11d827500b6 0x5e010802d06cd) (w 0xd9a010c3d906cd 0x1440dc82e3041a 0x9bc2b2402d84f6 0x11e1ef848c805f))))) (q (q (q (q (w 0x135a025c44f0919 0x13e246804b0306 0x146246802f07bd 0x146028846b0982) (w 0x101c070802b0025 0x41a009c051009e 0x11c0088457038a 0x460098051009e)) (q (w 0x62c008801308d5 0x462b5848d002a 0xe6c1ec80b506cd 0x129400882b68027) (w 0x3423340118022 0xbc1e6400d895a 0x15840248032802b 0xe6c1ac800c805f))) (q (q (w 0xeec20183f707f2 0x62c2468183058e 0xce00a83cb0022 0x7c070802b002d) (w 0x5fc01b40178806 0x441e280170057 0x7c0094017891a 0x100c163852b04fe)) (q (w 0x441e280170056 0x62c01983e5091a 0x15ba009c0150796 0x8200ac48d0626) (w 0x20c24f856d0436 0x128c2558405024e 0x5408884ab005e 0xc7c18380110696)))) (q (q (q (w 0x4624680130632 0x4600884a5056e 0x1402009c27308b9 0xf1a00ac0110012) (w 0x9e429a80310156 0x1234008823b0776 0xec401e401788ae 0x128c1398538803f)) (q (w 0x4400b83e9091a 0x4c1e640178952 0x123426280110606 0xfa417f4021802e) (w 0x5c00883030042 0x4400b830308c6 0x74c1978040802f 0x10c007850c8043))) (q (q (w 0x4e401083590a66 0x1dc00f840506c2 0x97c29a808d00c2 0xeec1e2827901ea) (w 0x5c24680110476 0xf1a007c4570696 0x3c1f48009010e 0x3e0088017091a)) (q (w 0x49c009841d0799 0xc0c00b848d02fe 0xf1a009c00f0022 0xc0c00983e9002a) (w 0x15940088017001e 0x123418f83c6801f 0x3c00184a30027 0xe400540158022))))))) (q (q (q (q (q (w 0x8ec181800d016a 0xbec02b400b84ea 0xeec0ad80030016 0x8ec0b6805b0132) (w 0x54181800f04ea 0x14e424640038022 0xc163856504e6 0x1074013831c8017)) (q (w 0x1c0418086801b 0xf1c18d856b001a 0xb4416683670022 0x1e1a5848d0006) (w 0xc6c23380830ad5 0x1c22e83c70626 0xb441668367091a 0xe1a5800b0006))) (q (q (w 0x73a003c0b306cd 0xd2c08a400b8696 0x3e1a58176801b 0xd2008c1c50031) (w 0xc9c01f835d0076 0x5e1e38586802b 0x14009c0130b0d 0x12c2c340058b0e)) (q (w 0x1622b8463000a 0x12342328319078d 0x2401240198b0e 0x11ac009845d0032) (w 0x12342278587000a 0x8c00340058b0e 0x12003c2810122 0xec00e400982ae)))) (q (q (q (w 0x46008801c8027 0x87c01482f70375 0x3e40058045022e 0xefc1408001012a) (w 0xc4c2564001838a 0x2e2c3848d002e 0x4c0f281b10955 0x151c0e2800100c2)) (q (w 0x1414080030016 0x123400b8319060e 0x7ac00840018b0e 0x8cc162802d01b6) (w 0xa040708101081a 0x2c00480008017 0x5c183831b0ad6 0x161c001848d000a))) (q (q (w 0x31c0c7800e8003 0x29c04d80610162 0xd9c1c38393059e 0x123400a8327000e) (w 0x24414085870006 0x14000802301aa 0x123418d856b010e 0x341eb40038b0e)) (q (w 0x151c0e2855f000e 0xa041838003077e 0x5c00280010122 0x5c18f85688003) (w 0x161c24680050002 0xc7c0ab801a8003 0x12342c380050632 0x42534003802e))))) (w 0x4001804c8003 0x3e50012 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570154 : (runProg 5 (evenMask 217) (s2570154,get4 s2570154 0) p2570154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h27 h58 h59 h64 h92 h96 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570154 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1932 101),(R u96 Z3294 96),(R u65 Z19 65)⟩,⟨Z506,Z2258,Z3998,Z506⟩,⟨Z985,Z2642,Z985,Z985⟩,⟨(R u96 Z1587 96),Z2911,(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩,⟨⟨Z87,(R u101 Z2000 101),Z3756,Z87⟩,⟨Z559,Z2358,(R Z4052 u27 27),Z559⟩,⟨(R u85 Z1112 85),Z2674,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z188,(R u121 Z2102 121),Z3876,Z188⟩,⟨Z723,Z2409,Z4106,Z723⟩,⟨(R (R Z1310 u28 28) u58 58),Z2791,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1797,(R u121 Z3040 121),Z1797,Z1797⟩⟩,⟨⟨Z400,Z2220,(R Z3930 u12 12),Z400⟩,⟨(R u96 Z822 96),Z2486,Z4162,(R u96 Z822 96)⟩,⟨(R u92 Z1444 92),Z2841,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z1866,(R (R Z3179 u58 58) u64 64),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1937 101),Z3304,(R u65 Z25 65)⟩,⟨Z539,Z2264,Z4010,Z539⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2648,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1598,(R u121 Z2931 121),Z1598,Z1598⟩⟩,⟨⟨(R u65 Z126 65),Z2043,Z3763,(R u65 Z126 65)⟩,⟨Z621,Z2367,(R Z4056 u27 27),Z621⟩,⟨(R u85 Z1168 85),Z2687,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1750,(R u121 Z2975 121),Z1750,Z1750⟩⟩,⟨⟨Z262,Z2161,(R Z3895 u12 12),Z262⟩,⟨Z775,Z2415,Z4121,Z775⟩,⟨(R u92 Z1328 92),Z2795,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z1801,(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188),Z1801,Z1801⟩⟩,⟨⟨(R u65 Z449 65),Z2226,(R Z3935 u12 12),(R u65 Z449 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2537,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1500,Z2858,Z1500,Z1500⟩,⟨Z1870,Z3206,Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1958,Z3458,(R u65 Z32 65)⟩,⟨Z545,Z2273,Z4022,Z545⟩,⟨(R u85 Z1064 85),Z2655,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R u121 Z2935 121),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩⟩,⟨⟨Z139,Z2051,Z3786,Z139⟩,⟨Z657,Z2372,(R Z4061 u27 27),Z657⟩,⟨Z1201,Z2699,Z1201,Z1201⟩,⟨Z1754,(R u121 Z2980 121),Z1754,Z1754⟩⟩,⟨⟨(R Z297 u69 69),Z2167,(R Z3921 u12 12),(R Z297 u69 69)⟩,⟨Z792,Z2425,Z4141,Z792⟩,⟨Z1393,Z2803,Z1393,Z1393⟩,⟨Z1813,(R u57 Z3106 57),Z1813,Z1813⟩⟩,⟨⟨Z492,Z2237,(R Z3939 u12 12),Z492⟩,⟨Z929,Z2588,Z929,Z929⟩,⟨(R u96 Z1541 96),Z2897,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1988 101),Z3620,(R u65 Z65 65)⟩,⟨Z554,Z2325,Z4030,Z554⟩,⟨(R u85 Z1103 85),Z2662,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u96 Z1656 96),(R u121 Z2939 121),(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨Z178,Z2061,Z3861,Z178⟩,⟨(R Z669 u69 69),Z2379,Z4090,(R Z669 u69 69)⟩,⟨(R u96 Z1223 96),(R u101 (R u85 Z2746 85) 101),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1761,(R u121 Z3036 121),Z1761,Z1761⟩⟩,⟨⟨Z334,Z2205,(R Z3926 u12 12),Z334⟩,⟨(R u96 Z813 96),(R Z2459 u64 64),Z4151,(R u96 Z813 96)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2837,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z1818,(R u121 Z3143 121),Z1818,Z1818⟩⟩,⟨⟨Z501,Z2253,(R Z3985 u27 27),Z501⟩,⟨Z979,Z2593,Z979,Z979⟩,⟨(R u96 Z1583 96),Z2907,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u101 Z1896 101),Z3261,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1933 101),Z3298,(R u65 Z21 65)⟩,⟨Z508,Z2260,Z4002,Z508⟩,⟨Z986,Z2643,Z986,Z986⟩,⟨(R u96 Z1588 96),(R u57 Z2925 57),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨(R u65 Z116 65),Z2011,Z3759,(R u65 Z116 65)⟩,⟨(R u92 Z603 92),Z2361,(R Z4053 u27 27),(R u92 Z603 92)⟩,⟨(R u85 Z1156 85),Z2676,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1712,(R u121 Z2944 121),Z1712,Z1712⟩⟩,⟨⟨Z192,(R u121 Z2106 121),Z3878,Z192⟩,⟨Z751,Z2411,Z4107,Z751⟩,⟨(R (R Z1311 u28 28) u58 58),Z2792,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1798,(R u121 Z3041 121),Z1798,Z1798⟩⟩,⟨⟨Z405,Z2221,(R Z3931 u12 12),Z405⟩,⟨(R u96 Z823 96),Z2487,Z4165,(R u96 Z823 96)⟩,⟨(R u85 Z1481 85),Z2852,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1867,(R (R Z3180 u58 58) u64 64),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1938 101),(R u96 Z3306 96),(R u65 Z26 65)⟩,⟨Z541,Z2265,Z4012,Z541⟩,⟨(R u85 Z1060 85),Z2649,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1599,(R u121 Z2932 121),Z1599,Z1599⟩⟩,⟨⟨(R u65 Z127 65),Z2044,Z3764,(R u65 Z127 65)⟩,⟨Z622,Z2368,(R Z4057 u27 27),Z622⟩,⟨(R u85 Z1170 85),Z2689,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1751,(R u121 Z2977 121),Z1751,Z1751⟩⟩,⟨⟨Z285,Z2164,Z3915,Z285⟩,⟨Z776,Z2416,Z4126,Z776⟩,⟨(R u92 Z1369 92),Z2796,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z1808,(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188),Z1808,Z1808⟩⟩,⟨⟨Z459,Z2229,(R Z3936 u12 12),Z459⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2562 u58 58),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1519,Z2859,Z1519,Z1519⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3207,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1985 101),Z3524,(R (R u65 Z34 65) u69 69)⟩,⟨Z546,(R u101 Z2304 101),Z4024,Z546⟩,⟨(R u85 Z1066 85),Z2656,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R u121 Z2936 121),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩⟩,⟨⟨Z160,Z2054,Z3828,Z160⟩,⟨Z660,Z2373,(R Z4062 u27 27),Z660⟩,⟨(R u96 Z1216 96),(R u101 (R u85 Z2736 85) 101),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1755,(R u121 Z2981 121),Z1755,Z1755⟩⟩,⟨⟨(R Z298 u69 69),Z2168,(R Z3922 u12 12),(R Z298 u69 69)⟩,⟨Z804,Z2426,Z4144,Z804⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2804,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z1814,(R u121 Z3132 121),Z1814,Z1814⟩⟩,⟨⟨Z495,Z2240,Z3958,Z495⟩,⟨Z930,Z2589,Z930,Z930⟩,⟨(R u96 Z1542 96),Z2899,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u101 Z1892 101),Z3258,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1995 101),Z3653,(R u65 Z68 65)⟩,⟨Z556,Z2329,Z4031,Z556⟩,⟨(R u85 Z1106 85),Z2665,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z182,(R u121 Z2093 121),Z3873,Z182⟩,⟨Z694,Z2382,Z4096,Z694⟩,⟨(R u96 Z1226 96),Z2753,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1763,(R u121 Z3037 121),Z1763,Z1763⟩⟩,⟨⟨Z343,Z2217,(R Z3927 u12 12),Z343⟩,⟨Z818,Z2482,Z4155,Z818⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2838,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z1839,(R u121 Z3144 121),Z1839,Z1839⟩⟩,⟨⟨Z503,Z2254,(R Z3986 u27 27),Z503⟩,⟨Z980,Z2594,Z980,Z980⟩,⟨(R u96 Z1584 96),Z2908,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u101 Z1898 101),Z3262,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1934 101),(R u96 Z3299 96),(R u65 Z22 65)⟩,⟨Z509,Z2262,Z4004,Z509⟩,⟨Z989,Z2644,Z989,Z989⟩,⟨(R u96 Z1589 96),(R u57 Z2927 57),(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨(R u65 Z117 65),Z2030,Z3761,(R u65 Z117 65)⟩,⟨(R u92 Z605 92),Z2362,(R Z4054 u27 27),(R u92 Z605 92)⟩,⟨(R u85 Z1166 85),Z2679,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1726,(R u121 Z2945 121),Z1726,Z1726⟩⟩,⟨⟨Z193,(R u121 Z2109 121),Z3880,Z193⟩,⟨Z772,Z2413,Z4110,Z772⟩,⟨(R (R Z1312 u28 28) u58 58),Z2793,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1799,Z3052,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z434 65),Z2222,(R Z3932 u12 12),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2490 57),Z4166,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1487 85),Z2855,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z1868,(R (R Z3181 u58 58) u64 64),Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1939 101),(R u96 Z3310 96),(R u65 Z27 65)⟩,⟨Z542,Z2267,(R Z4018 u27 27),Z542⟩,⟨(R u85 Z1061 85),Z2651,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R u121 Z2933 121),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩⟩,⟨⟨(R u65 Z129 65),Z2048,Z3776,(R u65 Z129 65)⟩,⟨Z651,Z2369,(R Z4058 u27 27),Z651⟩,⟨(R u85 Z1171 85),Z2692,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1752,(R u121 Z2978 121),Z1752,Z1752⟩⟩,⟨⟨Z287,Z2165,(R Z3918 u12 12),Z287⟩,⟨Z779,Z2420,Z4130,Z779⟩,⟨(R u92 Z1372 92),Z2797,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z1809,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),Z1809,Z1809⟩⟩,⟨⟨Z478,Z2231,(R Z3937 u12 12),Z478⟩,⟨Z898,(R Z2563 u58 58),Z898,Z898⟩,⟨(R u96 Z1530 96),(R Z2884 u64 64),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u101 Z1889 101),Z3208,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1986 101),Z3564,(R u65 Z63 65)⟩,⟨Z547,(R u101 Z2311 101),Z4026,Z547⟩,⟨(R u85 Z1069 85),Z2658,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u96 Z1646 96),(R u121 Z2937 121),(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨Z176,Z2057,Z3829,Z176⟩,⟨Z663,Z2374,(R Z4063 u27 27),Z663⟩,⟨(R u96 Z1217 96),(R u101 (R u85 Z2742 85) 101),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1758,(R u121 Z2982 121),Z1758,Z1758⟩⟩,⟨⟨Z331,Z2169,(R Z3923 u12 12),Z331⟩,⟨(R u96 Z809 96),Z2432,Z4145,(R u96 Z809 96)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2811,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z1815,(R u121 Z3137 121),Z1815,Z1815⟩⟩,⟨⟨Z498,Z2250,Z3978,Z498⟩,⟨Z931,Z2590,Z931,Z931⟩,⟨(R u96 Z1580 96),Z2901,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u101 Z1894 101),Z3259,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1996 101),Z3654,(R u65 Z69 65)⟩,⟨Z557,Z2345,(R Z4034 u27 27),Z557⟩,⟨(R u85 Z1109 85),Z2666,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z183,(R u121 Z2096 121),Z3874,Z183⟩,⟨Z697,Z2388,Z4098,Z697⟩,⟨(R u121 Z1277 121),Z2764,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1765,(R u121 Z3038 121),Z1765,Z1765⟩⟩,⟨⟨(R Z349 u69 69),Z2218,(R Z3928 u12 12),(R Z349 u69 69)⟩,⟨(R u96 Z819 96),Z2484,Z4156,(R u96 Z819 96)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z2839,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨Z1844,Z3155,Z1844,Z1844⟩⟩,⟨⟨Z504,Z2255,Z3992,Z504⟩,⟨Z983,(R Z2618 u59 59),Z983,Z983⟩,⟨(R u96 Z1585 96),Z2909,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u101 Z1901 101),Z3263,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1936 101),(R u96 Z3300 96),(R u65 Z23 65)⟩,⟨Z511,Z2263,Z4008,Z511⟩,⟨Z1038,Z2647,Z1038,Z1038⟩,⟨Z1596,(R u121 Z2930 121),Z1596,Z1596⟩⟩,⟨⟨(R u65 Z118 65),Z2042,Z3762,(R u65 Z118 65)⟩,⟨Z613,Z2366,(R Z4055 u27 27),Z613⟩,⟨(R u85 Z1167 85),Z2685,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1749,(R u121 Z2973 121),Z1749,Z1749⟩⟩,⟨⟨Z261,Z2117,Z3881,Z261⟩,⟨Z773,Z2414,Z4111,Z773⟩,⟨(R (R Z1314 u28 28) u58 58),Z2794,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1800,(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188),Z1800,Z1800⟩⟩,⟨⟨(R u65 Z443 65),Z2223,(R Z3933 u12 12),(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2516 121),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1490 85),Z2856,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z1869,Z3205,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1941 101),Z3331,(R u65 Z31 65)⟩,⟨Z543,Z2269,Z4021,Z543⟩,⟨(R u85 Z1062 85),Z2652,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 (R u92 Z1639 92) 96),(R u121 Z2934 121),(R u96 (R u92 Z1639 92) 96),(R u96 (R u92 Z1639 92) 96)⟩⟩,⟨⟨(R u65 Z130 65),Z2049,Z3778,(R u65 Z130 65)⟩,⟨Z654,Z2371,(R Z4060 u27 27),Z654⟩,⟨Z1189,Z2697,Z1189,Z1189⟩,⟨Z1753,(R u121 Z2979 121),Z1753,Z1753⟩⟩,⟨⟨(R Z296 u69 69),Z2166,(R Z3920 u12 12),(R Z296 u69 69)⟩,⟨Z781,Z2421,Z4138,Z781⟩,⟨(R u92 Z1373 92),Z2802,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z1811,Z3099,Z1811,Z1811⟩⟩,⟨⟨Z489,Z2235,(R Z3938 u12 12),Z489⟩,⟨Z924,(R Z2565 u58 58),Z924,Z924⟩,⟨(R u96 Z1539 96),(R Z2885 u64 64),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u101 Z1890 101),Z3210,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1987 101),Z3569,(R u65 Z64 65)⟩,⟨Z548,(R u101 Z2313 101),Z4027,Z548⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2661,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R u121 Z2938 121),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩⟩,⟨⟨Z177,Z2060,Z3830,Z177⟩,⟨(R Z665 u69 69),Z2375,(R Z4064 u27 27),(R Z665 u69 69)⟩,⟨(R u96 Z1222 96),(R u101 (R u85 Z2745 85) 101),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1759,Z2998,Z1759,Z1759⟩⟩,⟨⟨Z332,Z2170,(R (R Z3924 u12 12) u27 27),Z332⟩,⟨Z810,Z2434,Z4150,Z810⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2813,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z1817,(R u121 Z3138 121),Z1817,Z1817⟩⟩,⟨⟨Z500,Z2251,Z3982,Z500⟩,⟨Z936,Z2591,Z936,Z936⟩,⟨(R u96 Z1582 96),Z2906,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u101 Z1895 101),Z3260,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1998 101),Z3668,(R u65 Z70 65)⟩,⟨Z558,Z2356,(R Z4051 u27 27),Z558⟩,⟨(R u85 Z1111 85),Z2667,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z187,(R u121 Z2100 121),Z3875,Z187⟩,⟨Z700,Z2389,Z4103,Z700⟩,⟨Z1288,Z2790,Z1288,Z1288⟩,⟨Z1796,(R u121 Z3039 121),Z1796,Z1796⟩⟩,⟨⟨(R Z352 u69 69),Z2219,(R Z3929 u12 12),(R Z352 u69 69)⟩,⟨(R u96 Z820 96),Z2485,Z4157,(R u96 Z820 96)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z2840,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z1865,Z3158,Z1865,Z1865⟩⟩,⟨⟨Z505,Z2256,Z3996,Z505⟩,⟨Z984,Z2641,Z984,Z984⟩,⟨(R u96 Z1586 96),Z2910,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3293,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570154 ok2570154)
