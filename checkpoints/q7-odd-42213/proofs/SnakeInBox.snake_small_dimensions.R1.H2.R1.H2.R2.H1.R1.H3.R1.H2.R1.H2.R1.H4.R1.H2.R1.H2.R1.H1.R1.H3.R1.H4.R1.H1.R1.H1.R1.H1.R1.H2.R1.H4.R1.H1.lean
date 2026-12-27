import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2713732 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12550824091) (lf 1108016365720617126) (lf 138549740404776)) (node (lf 12147990675) (lf 125908377247941) (lf 2039929) (lf 136353669906516)) (node (lf 106113677910169) (lf 1712209) (lf 3178833) (lf 106113677910169)) (node (lf 4228259887) (lf 53332555817045) (lf 16644243576) (lf 4228259887))) (node (node (lf 1351813) (lf 106115557138605) (lf 130307497500845) (lf 105565330604086)) (node (lf 47832446984211) (lf 118211393151111) (lf 17114833145) (lf 138553766936676)) (node (lf 125905692598437) (lf 14698602707) (lf 3285391) (lf 125905692598437)) (node (lf 11879702697) (lf 121510330736797) (lf 136349911810076) (lf 11879702697))) (node (node (lf 84122371432583) (lf 69823216705567) (lf 1941681) (lf 126456722931776)) (node (lf 100615985488007) (lf 972891882211819656) (lf 3350935) (lf 100615985488007)) (node (lf 127005875314855) (lf 8191327264458147414166) (lf 3539327) (lf 127005875314855)) (node (lf 12685058213) (lf 123710025195735) (lf 12080930868) (lf 12685058213))) (node (node (lf 113810124972175) (lf 11806208975238779502624) (lf 1024101) (lf 16913031292)) (node (lf 8191075032088930599054) (lf 14832738501) (lf 3506487) (lf 8191075032088930599054)) (node (lf 828755251310133384) (lf 123709622493337) (lf 1245219) (lf 828755251310133384)) (node (lf 106115288719529) (lf 15504023779) (lf 15435874339) (lf 106115288719529)))) (node (node (node (lf 1204359) (lf 35738222026805) (lf 57731273269289) (lf 12080144436)) (node (lf 12147990681) (lf 8412670172895966150788) (lf 16980598971) (lf 125358687682646)) (node (lf 123705863905425) (lf 12396576851988690042896) (lf 3473751) (lf 123705863905425)) (node (lf 11879702695) (lf 53332555767837) (lf 10940022812) (lf 11879702695))) (node (node (lf 10134560903) (lf 139100905971885) (lf 13503516619794991923246) (lf 116560447045686)) (node (lf 87421443301523) (lf 8486430125394151096454) (lf 2089209) (lf 139653412798566)) (node (lf 125906229436549) (lf 186923151433796) (lf 3375481) (lf 125906229436549)) (node (lf 106114751733905) (lf 9298167940976811278492) (lf 98966650126366) (lf 106114751733905))) (node (node (lf 110511187370119) (lf 106115691372703) (lf 2023651) (lf 139650862661696)) (node (lf 6715326495144419672198) (lf 1695949) (lf 3547567) (lf 6715326495144419672198)) (node (lf 127005875298439) (lf 9076798001593970114710) (lf 10939924496) (lf 127005875298439)) (node (lf 170428463505430) (lf 140202699612375) (lf 12886237248) (lf 170428463505430))) (node (node (lf 7674566190327676371080) (lf 581699) (lf 827445) (lf 117661166649416)) (node (lf 35736342749213) (lf 15906480269) (lf 3408193) (lf 35736342749213)) (node (lf 1433773) (lf 123709622395033) (lf 12215058486) (lf 1433773)) (node (lf 106115288703129) (lf 125909249589412) (lf 16912449571) (lf 106115288703129)))) (node (node (node (lf 1597587) (lf 68723839311925) (lf 909419) (lf 117659824472116)) (node (lf 14295670937) (lf 98531217785703672605851654) (lf 1139548160517701820) (lf 138552827412566)) (node (lf 1351843) (lf 14027432137) (lf 3375457) (lf 1351843)) (node (lf 16040452263) (lf 105181121517887267174711324) (lf 105563585773596) (lf 16040452263))) (node (node (lf 13355835527) (lf 1564735) (lf 140203773452495) (lf 138550679928886)) (node (lf 100615985504407) (lf 44535120453641) (lf 16980582593) (lf 17046683755)) (node (lf 1368103) (lf 990910679573217476) (lf 3539321) (lf 1368103)) (node (lf 12550840499) (lf 69825498701915) (lf 116558836432926) (lf 12550840499))) (node (node (lf 92919001391241) (lf 140200551833775) (lf 2056371) (lf 14362001475)) (node (lf 102815008792731) (lf 1794255) (lf 3375401) (lf 102815008792731)) (node (lf 1384489) (lf 119311441764505) (lf 123154966773776) (lf 1384489)) (node (lf 9076653869361651925142) (lf 9371954918371161194702) (lf 14227767331) (lf 9076653869361651925142))) (node (node (lf 1237139) (lf 1859779) (lf 16712130775) (lf 136352864600136)) (node (lf 53330676293663) (lf 7449731143) (lf 3547567) (lf 53330676293663)) (node (lf 1053944579064430754) (lf 14967087323) (lf 13423018056) (lf 1053944579064430754)) (node (lf 106115288604825) (lf 1612349146718330950) (lf 98967321215016) (lf 106115288604825)))) (node (node (node (lf 11074084997) (lf 139101174472891) (lf 15906676909) (lf 15772057652)) (node (lf 14295670917) (lf 127008023060679) (lf 210015244501054) (lf 138553498501216)) (node (lf 1351717) (lf 15101206673) (lf 3539297) (lf 1351717)) (node (lf 35737416605737) (lf 139103053766813) (lf 117658213859356) (lf 35737416605737))) (node (node (lf 7305658333200028598407) (lf 35738356211743) (lf 1958125) (lf 109964048269376)) (node (lf 118209782161559) (lf 114912455614661) (lf 2040001) (lf 139654889193596)) (node (lf 100617059377319) (lf 188022327394326) (lf 3359103) (lf 100617059377319)) (node (lf 169328817643556) (lf 69825498701903) (lf 138549069316126) (lf 169328817643556))) (node (node (lf 95118293082253) (lf 1581121) (lf 1024121) (lf 15302418532)) (node (lf 1286173) (lf 6241755205) (lf 3391797) (lf 1286173)) (node (lf 10920940892388331913224) (lf 119311441666201) (lf 138548129792016) (lf 10920940892388331913224)) (node (lf 106115288719541) (lf 1585320401457348640) (lf 15033172003) (lf 106115288719541))) (node (node (lf 14161240211) (lf 125907840344261) (lf 17114783927) (lf 125358553464916)) (node (lf 53330676293649) (lf 16040714439) (lf 3162443) (lf 53330676293649)) (node (lf 12685025453) (lf 14967070875) (lf 15302066276) (lf 12685025453)) (node (lf 12819341499) (lf 1108016365720846534) (lf 116559507521576) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 16845856923) (lf 66527500755045) (lf 139649252048936)) (node (lf 14295474323) (lf 125907840311429) (lf 25233924200) (lf 138552693194836)) (node (lf 123705863954585) (lf 53331750412361) (lf 3391829) (lf 123705863954585)) (node (lf 7449485359) (lf 68725987057755) (lf 16912679036) (lf 7449485359))) (node (node (lf 1613957) (lf 139101174472885) (lf 1957999) (lf 12214362166)) (node (lf 47832447049751) (lf 127008023044231) (lf 2089213) (lf 139653278580836)) (node (lf 125906229469349) (lf 14430134419) (lf 3309935) (lf 125906229469349)) (node (lf 97318390276241) (lf 139103053717661) (lf 138548935098396) (lf 97318390276241))) (node (node (lf 92918464454791) (lf 69823216672799) (lf 1712305) (lf 12885778496)) (node (lf 118208171532423) (lf 972891882211803272) (lf 3416479) (lf 118208171532423)) (node (lf 127004935774343) (lf 9076798002144061571222) (lf 10201726992) (lf 127004935774343)) (node (lf 846777897163571364) (lf 123710025162959) (lf 12214255651) (lf 846777897163571364))) (node (node (lf 113810124955783) (lf 1441187619047604256) (lf 1024085) (lf 17046683715)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 3522871) (lf 8191210140627843104918)) (node (lf 828759099802173576) (lf 136903762026697) (lf 1335448) (lf 828759099802173576)) (node (lf 106115288719513) (lf 1876069) (lf 1925283) (lf 106115288719513)))) (node (node (node (lf 1335431) (lf 35738222026781) (lf 66527500738633) (lf 13087703092)) (node (lf 14295474329) (lf 1630279) (lf 16846119099) (lf 126458199326806)) (node (lf 7084274890716363292816) (lf 14027448521) (lf 3490135) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 68725987057741) (lf 92369446043676) (lf 12819243183))) (node (node (lf 11208302727) (lf 139100905971869) (lf 17114718439) (lf 123157516910646)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 17114800353) (lf 16643981419)) (node (lf 6641602578041397330052) (lf 14832836821) (lf 3424633) (lf 6641602578041397330052)) (node (lf 12953460905) (lf 9298167940976408625308) (lf 100066161770526) (lf 12953460905))) (node (node (lf 110512261111943) (lf 105015911309471) (lf 2023635) (lf 13423370312)) (node (lf 12416458905) (lf 1679555) (lf 3383707) (lf 12416458905)) (node (lf 6715398561535624495238) (lf 123709622509781) (lf 98965710602256) (lf 6715398561535624495238)) (node (lf 170427993604118) (lf 122610245099679) (lf 1597603) (lf 170427993604118))) (node (node (lf 7674638247921714299016) (lf 1614019) (lf 696373) (lf 125357748158536)) (node (lf 53328528793629) (lf 8707854109071898083468) (lf 3440961) (lf 53328528793629)) (node (lf 1417379) (lf 136904298930329) (lf 12886147136) (lf 1417379)) (node (lf 101716973658265) (lf 129757741613220) (lf 16912769148) (lf 101716973658265)))) (node (node (node (lf 873787397950718084) (lf 35738221912093) (lf 1958123) (lf 123157382692916)) (node (lf 12147990661) (lf 118211393167559) (lf 2089087) (lf 139652339056726)) (node (lf 1368227) (lf 114912724066449) (lf 3408225) (lf 1368227)) (node (lf 16040583343) (lf 123709890978005) (lf 13087506460) (lf 16040583343))) (node (node (lf 11208417415) (lf 35738356244535) (lf 140203773452463) (lf 139650191573046)) (node (lf 118208171548823) (lf 12101532530700077023300) (lf 2072801) (lf 17047576702)) (node (lf 56628540153895) (lf 1761367) (lf 3187075) (lf 56628540153895)) (node (lf 12550856883) (lf 53332690001999) (lf 117658348077086) (lf 12550856883))) (node (node (lf 110511187435657) (lf 140200551833759) (lf 1859795) (lf 14362894422)) (node (lf 120409073901723) (lf 1794243) (lf 3522857) (lf 120409073901723)) (node (lf 57727649128487) (lf 123709622509769) (lf 125353990062096) (lf 57727649128487)) (node (lf 9076626847213796245654) (lf 9371954918371161129118) (lf 14228414548) (lf 9076626847213796245654))) (node (node (lf 1269907) (lf 1613893) (lf 16712130743) (lf 139651399532616)) (node (lf 35736342732817) (lf 14027448519) (lf 3293511) (lf 35736342732817)) (node (lf 4094042157) (lf 14832853147) (lf 14228324436) (lf 4094042157)) (node (lf 136902151184537) (lf 1612349146718330918) (lf 100066832859176) (lf 136902151184537)))) (node (node (node (lf 13221568645) (lf 103916399665309) (lf 16980484269) (lf 136351522422836)) (node (lf 810733705035399300) (lf 118210990497927) (lf 1720444884026638398) (lf 139653010145376)) (node (lf 29140078370853) (lf 14430150867) (lf 3359079) (lf 29140078370853)) (node (lf 35737416605713) (lf 123709890928845) (lf 123155772080156) (lf 35737416605713))) (node (node (lf 1122313) (lf 69823350956087) (lf 1958097) (lf 116561118134336)) (node (lf 100615985488019) (lf 972891882211819716) (lf 1843393) (lf 100615985488019)) (node (lf 96218610196615) (lf 135804653068487) (lf 3383707) (lf 96218610196615)) (node (lf 103915996995749) (lf 69825498701855) (lf 139648580960286) (lf 103915996995749))) (node (node (lf 112710479126669) (lf 35738356162593) (lf 991333) (lf 16643981379)) (node (lf 1302559) (lf 14027432133) (lf 3522869) (lf 1302559)) (node (lf 101716168319113) (lf 136903762043033) (lf 139647641436176) (lf 101716168319113)) (node (lf 101717107974313) (lf 1585320401457250336) (lf 15033720928) (lf 101717107974313))) (node (node (lf 10537345171) (lf 112713432342661) (lf 16577781975) (lf 126458065109076)) (node (lf 88521357631641) (lf 13893165199) (lf 3260747) (lf 88521357631641)) (node (lf 12684992677) (lf 14698569883) (lf 15436284006) (lf 12684992677)) (node (lf 12685107355) (lf 1108016365720846502) (lf 117659019165736) (lf 12685107355))))) (node (node (node (node (lf 1335429) (lf 9224227824150620029082) (lf 66527500755017) (lf 100067638165556)) (node (lf 14295670931) (lf 125908377182341) (lf 136905708208312) (lf 139652204838996)) (node (lf 88521223381137) (lf 53331750395977) (lf 3359063) (lf 88521223381137)) (node (lf 7449468967) (lf 53332555816989) (lf 17046896766) (lf 7449468967))) (node (node (lf 13221798021) (lf 139101174472877) (lf 69826438291535) (lf 13087719478)) (node (lf 47832446984199) (lf 8486466157489772093634) (lf 17114833121) (lf 136354877866086)) (node (lf 125905424130181) (lf 8043744303020015894674) (lf 3342703) (lf 125905424130181)) (node (lf 11879686313) (lf 139103053652125) (lf 139648446742556) (lf 11879686313))) (node (node (lf 110510650499207) (lf 106115691405495) (lf 130857723101360) (lf 136352327729216)) (node (lf 118209782210711) (lf 745551) (lf 3449251) (lf 118209782210711)) (node (lf 100617059360903) (lf 9076770979996205891734) (lf 85771570872336) (lf 100617059360903)) (node (lf 1499191) (lf 123710025162911) (lf 12215148598) (lf 1499191))) (node (node (lf 927837191354310790) (lf 1441187618913386528) (lf 1024053) (lf 17047249022)) (node (lf 8191210140627843072142) (lf 13758931085) (lf 3350935) (lf 8191210140627843072142)) (node (lf 828759099802157192) (lf 119311307448473) (lf 11275534376) (lf 828759099802157192)) (node (lf 101717107875993) (lf 129757741859012) (lf 16643981347) (lf 101717107875993)))) (node (node (node (lf 1597575) (lf 35738221977645) (lf 66527500738601) (lf 109963242962996)) (node (lf 12147957893) (lf 47834058006599) (lf 2072701) (lf 15772336214)) (node (lf 8265006124671624773776) (lf 114912858284177) (lf 3277149) (lf 8265006124671624773776)) (node (lf 12819226791) (lf 53332555702301) (lf 98966515908636) (lf 12819226791))) (node (node (lf 13355786375) (lf 139100905906333) (lf 16040911055) (lf 125356540198966)) (node (lf 118207768879251) (lf 1646665) (lf 2089153) (lf 16644923512)) (node (lf 8412490009117514285188) (lf 14564368581) (lf 3449251) (lf 8412490009117514285188)) (node (lf 11879653521) (lf 1826911) (lf 13087522846) (lf 11879653521))) (node (node (lf 92919001325701) (lf 140200551866551) (lf 2023603) (lf 14227767363)) (node (lf 14563942553) (lf 1794253) (lf 3211543) (lf 14563942553)) (node (lf 8486285992611741450374) (lf 119311441764553) (lf 13087408144) (lf 8486285992611741450374)) (node (lf 7010591510958326464662) (lf 140202699579599) (lf 13422362659) (lf 7010591510958326464662))) (node (node (lf 7674638256168252850312) (lf 1630403) (lf 17114800375) (lf 126457259802696)) (node (lf 35736342749201) (lf 5436465223) (lf 3506497) (lf 35736342749201)) (node (lf 1532079) (lf 136903761928345) (lf 1245251) (lf 1532079)) (node (lf 136901614280873) (lf 1892455) (lf 17046683683) (lf 136901614280873)))) (node (node (node (lf 4630814725) (lf 68723839311901) (lf 16980484325) (lf 125356405981236)) (node (lf 14295474309) (lf 127007486189767) (lf 210015244632158) (lf 125359358771296)) (node (lf 1466531) (lf 15101206729) (lf 3490145) (lf 1466531)) (node (lf 1450033) (lf 139103053766869) (lf 109961632350236) (lf 1450033))) (node (node (lf 13355901063) (lf 69823350956091) (lf 131407143362735) (lf 12885450816)) (node (lf 100615582834823) (lf 12101532526851584983048) (lf 2072769) (lf 138555109113976)) (node (lf 56628540203047) (lf 188022797295686) (lf 3219847) (lf 56628540203047)) (node (lf 12282388627) (lf 69825498701911) (lf 123155906297886) (lf 12282388627))) (node (node (lf 110512261243017) (lf 9371810785588751548590) (lf 1859763) (lf 15033172035)) (node (lf 837756402579759250) (lf 1053962173398220994) (lf 3309867) (lf 837756402579759250)) (node (lf 10920940892388331929636) (lf 123709622509721) (lf 126453501706256) (lf 10920940892388331929636)) (node (lf 9076653869361651826838) (lf 1843297) (lf 14362001443) (lf 9076653869361651826838))) (node (node (lf 1466515) (lf 46734412161093) (lf 17114783975) (lf 117661971955796)) (node (lf 53328528777233) (lf 14966989007) (lf 3375433) (lf 53328528777233)) (node (lf 4094009381) (lf 14967070931) (lf 14362542166) (lf 4094009381)) (node (lf 136901614182553) (lf 1612345848116068390) (lf 105564391079976) (lf 136901614182553)))) (node (node (node (lf 11074117765) (lf 139100906021045) (lf 139104127590605) (lf 138550545711156)) (node (lf 954848893111255172) (lf 127007083520135) (lf 17114816751) (lf 126459138850916)) (node (lf 24741763391493) (lf 14698586323) (lf 3457383) (lf 24741763391493)) (node (lf 35737416572945) (lf 139103322218709) (lf 125354795368476) (lf 35737416572945))) (node (node (lf 40134925950981) (lf 69823350956079) (lf 1958065) (lf 117660629778496)) (node (lf 118208171532435) (lf 7969930299079227113608) (lf 3195139) (lf 118208171532435)) (node (lf 127005338443943) (lf 135804653068439) (lf 3441023) (lf 127005338443943)) (node (lf 103916265447589) (lf 69825364451415) (lf 11274616867) (lf 103916265447589))) (node (node (lf 87420906365063) (lf 1441187619047702576) (lf 991317) (lf 16644595832)) (node (lf 122608365609119) (lf 14832771277) (lf 3359031) (lf 122608365609119)) (node (lf 828759099802173604) (lf 123709622493385) (lf 10470227996) (lf 828759099802173604)) (node (lf 101717107974297) (lf 1585320401323032608) (lf 15301640227) (lf 101717107974297))) (node (node (lf 12147957907) (lf 125908377215173) (lf 16577781943) (lf 14227955796)) (node (lf 88521357631633) (lf 16040845519) (lf 3293515) (lf 88521357631633)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 1245291) (lf 11611185293)) (node (lf 12819325083) (lf 1071983720075411622) (lf 126455112319016) (lf 12819325083))))) (node (node (node (node (lf 1597573) (lf 1548349) (lf 66527500754985) (lf 105565196386356)) (node (lf 10537345157) (lf 7822338331541218279556) (lf 16980599003) (lf 123159664394326)) (node (lf 106113677861009) (lf 53331750363153) (lf 3424599) (lf 106113677861009)) (node (lf 7449600047) (lf 68725987057749) (lf 86871887822876) (lf 7449600047))) (node (node (lf 4764917767) (lf 103915996946589) (lf 69826438291503) (lf 109963377180726)) (node (lf 10256632915856606773254) (lf 7896134315035445444742) (lf 17114833089) (lf 138553901154406)) (node (lf 125906229502117) (lf 1744981) (lf 3482023) (lf 125906229502117)) (node (lf 11879686289) (lf 9298167940976811344028) (lf 10940039198) (lf 11879686289))) (node (node (lf 92919001325703) (lf 106115691372719) (lf 2056439) (lf 138551351017536)) (node (lf 118209782145159) (lf 12175328519692063703106) (lf 3514795) (lf 118209782145159)) (node (lf 127005875364007) (lf 9076798002144061472918) (lf 86871082516496) (lf 127005875364007)) (node (lf 170428463505446) (lf 123710025097375) (lf 12885426211) (lf 170428463505446))) (node (node (lf 6493974569610265067656) (lf 7121298999747529801888) (lf 827477) (lf 116561655005256)) (node (lf 1318945) (lf 15906611405) (lf 3375425) (lf 1318945)) (node (lf 10994736881380318609442) (lf 136903762026649) (lf 12080840756) (lf 10994736881380318609442)) (node (lf 136901614297241) (lf 129757741858980) (lf 16644333688) (lf 136901614297241)))) (node (node (node (lf 1335443) (lf 35738221977629) (lf 66527500509225) (lf 116560312827956)) (node (lf 14295441541) (lf 56630687899719) (lf 16980484317) (lf 136353804124246)) (node (lf 319523) (lf 14027448465) (lf 3318163) (lf 319523)) (node (lf 11745419407) (lf 68725987057693) (lf 100066027552796) (lf 11745419407))) (node (node (lf 11208351879) (lf 9298023808194401632412) (lf 16040911023) (lf 136351656640566)) (node (lf 87421443301511) (lf 57729796874311) (lf 2072825) (lf 16913358972)) (node (lf 8412526040113556504708) (lf 14832804037) (lf 3506553) (lf 8412526040113556504708)) (node (lf 12282405043) (lf 53332690034775) (lf 109961766567966) (lf 12282405043))) (node (node (lf 110511187370117) (lf 105015642808479) (lf 2056419) (lf 14228676692)) (node (lf 7969822190145161576584) (lf 1695939) (lf 3326247) (lf 7969822190145161576584)) (node (lf 8486322024707295297670) (lf 136903762043093) (lf 116557896908816) (lf 8486322024707295297670)) (node (lf 9076653869361651925158) (lf 122609976598687) (lf 13423108168) (lf 9076653869361651925158))) (node (node (lf 1204243) (lf 1728707) (lf 16712130791) (lf 13422649416)) (node (lf 53328528793617) (lf 7449747535) (lf 3522881) (lf 53328528793617)) (node (lf 1532067) (lf 8265118743802991411352) (lf 1597592) (lf 1532067)) (node (lf 136901614280857) (lf 61029808136231) (lf 17046986878) (lf 136901614280857)))) (node (node (node (lf 1122437) (lf 106115557187765) (lf 15906676941) (lf 126455917625396)) (node (lf 14295670941) (lf 113812943986823) (lf 210015244632126) (lf 136354475212896)) (node (lf 1859747) (lf 14027399313) (lf 3514795) (lf 1859747)) (node (lf 35737416622121) (lf 121510733455517) (lf 116558702215196) (lf 35737416622121))) (node (node (lf 13356032135) (lf 35738356211759) (lf 9372022478413690945710) (lf 13087801408)) (node (lf 118207768879239) (lf 12101532530700077006856) (lf 2040033) (lf 139654620758136)) (node (lf 88859811120685952352403462) (lf 188022797295638) (lf 3416479) (lf 88859811120685952352403462)) (node (lf 1482805) (lf 53332690001951) (lf 136350046027806) (lf 1482805))) (node (node (lf 6198790635083801870468) (lf 9371810785588751483038) (lf 1126035161941164210) (lf 15033983072)) (node (lf 981886983818403986) (lf 6241787981) (lf 3326251) (lf 981886983818403986)) (node (lf 10920940888539839889416) (lf 136903762043081) (lf 136349106503696) (lf 10920940888539839889416)) (node (lf 9076653868811560468630) (lf 1585320401457348688) (lf 14362632278) (lf 9076653868811560468630))) (node (node (lf 1728659) (lf 117111747322053) (lf 17114783959) (lf 123159530176596)) (node (lf 53330676293661) (lf 14966972615) (lf 3490121) (lf 53330676293661)) (node (lf 11879686309) (lf 16846151899) (lf 15033630816) (lf 11879686309)) (node (lf 7084382990303170461848) (lf 131407143297191) (lf 109962437656616) (lf 7084382990303170461848)))) (node (node (node (lf 13221601413) (lf 139100906021021) (lf 139104127590573) (lf 139650057355316)) (node (lf 1237015) (lf 127008023109831) (lf 17114783983) (lf 136354743648356)) (node (lf 99517413531813) (lf 14295916691) (lf 3539303) (lf 99517413531813)) (node (lf 97318524493969) (lf 139103053717709) (lf 126454307012636) (lf 97318524493969))) (node (node (lf 40134926016521) (lf 69823350956063) (lf 1941713) (lf 125357211287616)) (node (lf 118209782145171) (lf 972888033719779464) (lf 3326211) (lf 118209782145171)) (node (lf 100616656707719) (lf 9076798002144061571270) (lf 3506559) (lf 100616656707719)) (node (lf 12416622757) (lf 69825364418591) (lf 12080021539) (lf 12416622757))) (node (node (lf 96217938927759) (lf 1441187619047702560) (lf 991285) (lf 16912449603)) (node (lf 7010483411371519295630) (lf 15906513101) (lf 3424567) (lf 7010483411371519295630)) (node (lf 792726454291169416) (lf 136904298930389) (lf 10604445726) (lf 792726454291169416)) (node (lf 136901614297269) (lf 8302034753247350751392) (lf 15302156388) (lf 136901614297269))) (node (node (lf 14295441555) (lf 125907571875973) (lf 16577650871) (lf 15772319828)) (node (lf 88521357598865) (lf 16040714383) (lf 3342667) (lf 88521357598865)) (node (lf 15906218149) (lf 1810525) (lf 1925272) (lf 15906218149)) (node (lf 16845889723) (lf 1108012517094375590) (lf 136350717116456) (lf 16845889723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x75235dc28f0669 0x7420e6c1cd089a 0x90c24c41d5835e 0x1afe29d85048d7b) (w 0x14ec26e46c189ea 0x1af61dd86bc8d87 0x1b16226845507f5 0x141c262853d0931)) (q (w 0x72605181c8898b 0x4a23bc4770685 0x14e2363c07d011a 0x2bc00946c98a76) (w 0x131419b46cb8152 0x1b3e05183bf0d9b 0xd061a0844b068d 0x18521a3c3c30526))) (q (q (w 0x19e2225c61d082a 0x33a368c683082a 0xdb433341018202 0xd9434046d386ce) (w 0x15ca369c6d30ce2 0x1b4c2c0857106c6 0x9f409183ea8da7 0x1b5e29d85108dab)) (q (w 0x1b661ed85398a72 0x1b6e23c825303a1 0xf9236ec5370a05 0x1b8613e86df882a) (w 0x1b8e31c83650c75 0x17d62fa81e50c41 0x17d40f181f10be5 0xcd436b85048beb)))) (q (q (q (w 0x145628b85148daf 0xa641a244ed89da 0x9de13b83308dcb 0x18a2373c29b0681) (w 0x1262374c62706ca 0x133405346eb8476 0x133636184e6814f 0x2442cb46ed838e)) (q (w 0x2442f846ef8b1a 0x24430646f18bf2 0x24434046f38cce 0x24434246f58c36) (w 0x143c27e46f78c3e 0x1be60b382c709aa 0x4a37dc13f03a5 0xa6c00946fd810a))) (q (q (w 0x59c26084d68dff 0x1c0609f81cc89af 0x4fc01c47038492 0x224045860e8e0b) (w 0x79430246ef8dde 0x7742f947078be2 0xb022f9c70703d6 0x5c2383c2bf05b6)) (q (w 0x14dc26c470982ee 0x179c32e801289b3 0x19760da80128a6f 0x5c2385c1390399) (w 0x9b437f424d849a 0x44408981608dff 0x13ac296852a8e1b 0x14ae1e2834089d7))))) (q (q (q (q (w 0x74a28dc53b0a35 0x13540b3453b88f2 0x13560a1816282cf 0x11f414e865d03a5) (w 0x141419b465d8282 0x4a282c5110996 0x2b42d3c5a70b5a 0x16ca2d6c0b3016e)) (q (w 0x16b42eb86530d96 0x1b2e23f81d28b5b 0x1c3e08981150b8a 0x1bf2266c4cd04bd) (w 0x1fc00946fd8132 0x11842bc4711811e 0x1c5625486848e27 0x1c5e2b981ef0c1d))) (q (q (w 0x15a238cc4a90b09 0x181238dc56703be 0x1c6e38d81e703de 0x71a38ec4650b05) (w 0x12e431d471f8476 0x21c03d80128e43 0x8ec26681c68e47 0xde61bc83d08e4b)) (q (w 0x115a393c27d07d1 0x3dc39247298916 0x12bc38e472b841e 0x1bf608986fc8e5b) (w 0x1bf4396c72d0acd 0x160a37ec03704da 0x3c42af472f895e 0x131c28583348e63)))) (q (q (q (w 0x8ec1da81c709c2 0x1cce2968506898f 0x1cd6078823f04c5 0x71c29e852d09bd) (w 0x5c239bc49909bf 0xcd239cc21d0452 0x118c2c1473b876a 0x1bf637e84af0ae6)) (q (w 0x5c239ec41d07c9 0x126210fc21f045a 0x7f412a422d8a72 0x12fa12ac0e501c2) (w 0x11040b244bf8982 0x13060f6812307ce 0x1384285c5170a15 0x1d0611d87368e7f))) (q (q (w 0x15ca3a1c48708ad 0x118c2b9474588d6 0x13b6276825e8e8f 0xf9236bc6d707b1) (w 0x1cfc0e54749882e 0x13de28b84f68397 0x149228bc3210e51 0x6bc0e1472989ae)) (q (w 0x134e26484d28e7f 0x71c271c4c909c5 0x1d3609e81708e97 0x1cfa264c4c909b5) (w 0x12a430f44db824e 0x85e10b81708e9f 0x86e113821b02e1 0x128635084a10d45)))))) (q (q (q (q (q (w 0x12a43a8c4af0d71 0x1d5620a83e68ea7 0x132e26584dd0e3d 0x130e26185030651) (w 0x75226ec1df0e7d 0x107c1f3450383be 0x1d6625c86468eaf 0xf620e5c1cb0671)) (q (w 0x131c3a743398712 0x10a411a87288eb7 0x1ca624a8499030e 0xfa21b1c3630909) (w 0x118433c475d850a 0x1d6623287588ebf 0x1d4a3b0c4650c61 0x12bc3ac476388ca))) (q (q (w 0x1d9e23486a08ecb 0x1da62fd83b50c05 0x18723adc75b0c0d 0x44c363876b895e) (w 0x1db637e803704da 0x1db23b7c3890b45 0x12bc341477188d6 0x12123b8c7710ee7)) (q (w 0xdb4242477586ce 0x79c3ba87708eef 0x1b23b8c6fd08de 0x90c367477980a2) (w 0x9b408987228d9f 0x191c39585a3006e 0x1d4c31881310972 0x1dc4257876d0dfa)))) (q (q (q (w 0x1cae11c81c68e47 0x1c8a3b6c4630e45 0x7d43ba477188ca 0x1df618d83428ef7) (w 0x115a388c26d0e21 0x1cea100c2030402 0x80e29e852d0a0e 0x183a283c1ef0909)) (q (w 0xd6c28384630e22 0x1bf401b846f0226 0x1842296c7710e46 0x1c6c0f781f30eb6) (w 0x1dc437e828b0262 0x1db4307452d8a5a 0x11bc37e852d0eea 0x88410b452d8ee2))) (q (q (w 0x1bf408986c6842f 0x14b613680370a5a 0xf9a363c1ad0ef1 0x1a6a37ec3e905c6) (w 0x1a6e254852d096e 0xefe1df823f0931 0x1c460f380b103a1 0x192391c34f0909)) (q (w 0x17c0364065831e 0x11bc1f083fe831f 0x2fc19183448eb7 0x2fc29b476d88fe) (w 0xd401b81d28ee3 0x1c401085368ef3 0x109c37c477f8e7e 0x1b0415a4427884a))))) (q (q (q (q (w 0x1e061f083fa8d83 0x14723c1c02b019d 0x2e4387451d8a4e 0x1c3e00b80ce8a4f) (w 0x8123c2c46f0909 0xd2c3be40d181a2 0x1e1e22e8682840b 0x62c384478988b2)) (q (w 0x1e2e22a81c28e13 0xd0225fc4bf0001 0x11ec1ff478d8782 0x5240e9478f87c2) (w 0x936128824c8f23 0x74a128c16d045d 0x6360d781d5031a 0x13ba3c9c47d03a9))) (q (q (w 0x9340ea44ef89e2 0xbc03344f188f2 0x119c2bc47958056 0x24001809c8f2f) (w 0x1e6e01981ce8f33 0x5c2293c1c50a4d 0xfe210cc2250432 0x8542cf422587c2)) (q (w 0x2c436d479d8d4e 0xbc03246db835e 0x104e209843680cb 0xa92155c26d0555) (w 0x9b415442a584da 0xa9e13682a68553 0xa22192c26f0649 0x9ac143428984d6)))) (q (q (q (w 0xd1e1a98346850f 0x53a0a5c1130295 0x44c0a6414f8226 0x4b6088812c829b) (w 0x4ba095c1110255 0x11cc281412f8222 0x140e2388722886f 0x1c2236dc1dd0db5)) (q (w 0x43c09b47098222 0xa461348290826f 0x1c0a214c4110851 0x12c26a47038182) (w 0x1c46239871089ab 0x109a32ec26d0cb9 0x12f400044278822 0x12f627c82c68003))) (q (q (w 0xb1a27cc4fb058d 0x13fc16344fb89fa 0x12f629984bc858f 0x13e2000c5350001) (w 0x143c27944f98a42 0x13ee28784fa89e7 0x4a267c4e5099d 0x9bc00942cf859e)) (q (w 0x9ae135801284df 0x4a136c26d0025 0xb2c009427184e2 0xb4e16980128597) (w 0x4a272c6590025 0x193c00944fd8c96 0x143e31b801289ff 0x4a290c6610025))))))) (q (q (q (q (q (q (w 0x194c00945338cca 0x189631280128a6b 0x4a2b7c56f0025 0x182c00946378cae) (w 0x15362a680128c17 0xb52009c5930025 0x172c16a40118022 0x1e00382d48b27)) (q (w 0x164a006c00d05a9 0x45c13842d58bc6 0x164e0f0870284e3 0x13f2272c5df09c9) (w 0x174c27f44fd8b9e 0x143e2e4850e89ff 0x14ca290c5eb0a41 0x175c29a45338bde))) (q (q (w 0x17162e286248a6b 0x18da2b7c5630add 0x170430545c98bb6 0x15262a4854c8b97) (w 0x168a009c5890025 0xb0a2a6c20f0422 0x4429b458984fa 0x176e3568007001a)) (q (w 0x178e05a80ab04d5 0xffa0e4c2390391 0x182e0a085ef88fa 0x13540b08177025d) (w 0x13ac12f412f8286 0x189618a82c089ab 0x18de22e845b0cf1 0x192e306828f0c2d)))) (q (q (q (w 0x193e22c845b0d41 0x194e22d845f0c29 0x195e306840b0c29 0x11fc063879503a5) (w 0x19861d884988cb3 0x1984332c53907b1 0xf621c0c3810762 0x76439f47038762)) (q (w 0x1c0e1c287028e47 0xfd2096c1770259 0xe7c13b479f8266 0xf3c1e585da8f43) (w 0x1c00685328f47 0x16403345338d66 0x7640e847a580ba 0x90612084988f4f))) (q (q (w 0x1262061c0c30dcd 0xf3c1a046e78d92 0x1dc606387708f53 0x6060c081830935) (w 0xc2618484bd0a01 0x12f60ec82230e7d 0x1262208c4110929 0x12d43244501846a)) (q (w 0x12b435c46498946 0xfe2256c6490c8e 0xbbc24a46498532 0x1e9a3d5c3b907b6) (w 0x9413547a7835e 0xc6c1a686e48f5b 0x1ec604c85208f5f 0x120a3d6c1110f59))))) (q (q (q (q (w 0x9b2275c26509d6 0x6640b347b38022 0x51c1fd47b5832e 0x3429a47b7885e) (w 0x1a363468011000e 0x1baa373c6e709cd 0x1dc41a145398a72 0x31c1a2477188fe)) (q (w 0x97a3dcc47f0536 0x128c35a47bb89de 0x1efe28086f88f7b 0x176a3e0c6c90dd5) (w 0x12423e1c3a50732 0x148c21447c58912 0x199633284988f8f 0x1a823e4c4610d05))) (q (q (w 0xeec24c47cb88c6 0x147e271851e8f9b 0xec61dc83b109f5 0x14ce35980110a65) (w 0xf62359c4af0d41 0xe3c1ec47cf870e 0x45408881c28fa3 0x1f263e486788fa7)) (q (w 0x1eca3eac2a30689 0x1a8a3d9c2930536 0x1d0c16a47d788c2 0x1d0e138826d022a) (w 0xffc1fc81910295 0x11418b82c08323 0x1b9e3738262808b 0x1a423ecc32304dd)))) (q (q (q (w 0x4e40e747db895e 0xfe434d83fa8fbb 0xe9a34dc46d0926 0xce21d3c3ab059a) (w 0xbec155433981ee 0xeae23e879085f7 0x9ba282c50507b1 0xbdc15447918092)) (q (w 0x33a3f0c3430fbf 0x1f8e02080ff015e 0x1f9620c812707cd 0x14b61fc852d07f5) (w 0xf923f3c3e107cd 0xc6c1a247e987c2 0x11cc3cd84368fd7 0xf84296479b835e))) (q (q (w 0xa6415d47ed88de 0xc6c19847ef86ae 0x1fce1ab84848fe3 0x1faa113c22709b5) (w 0xf8422b44db818e 0x1fde01183308feb 0x1fe6161843f07d5 0x193425784630cbd)) (q (w 0x198e25486628ff7 0x1ff61da823b0989 0xce23ffc4650c11 0x11743264339876a) (w 0x200e22c865e9003 0x1822402c29507f1 0x11ec1a246098122 0x20260bf812a900f)))))) (q (q (q (q (q (w 0x1242372c47b0dc9 0x9f41f5480b8746 0xd0c17b8344901b 0x11c41a78342901f) (w 0x204e257865a9023 0x98a40ac0f107b1 0x1334395419d833a 0x196a266c2390422)) (q (w 0xd41a1472b896e 0xa841a04817867e 0xc6c1a788168543 0x141c3ff481988e2) (w 0xc84006481b88e2 0x1c1c1a2834105ea 0xcc23883570582 0xa1c1f447078056))) (q (q (w 0x207e0198344903b 0x18d2210c4210255 0x10ac34d46358dd6 0x14fc25c86348d37) (w 0x9a41da873b0a16 0xf92285c6510cc6 0x4cc263463584fa 0x72e09981ca898f)) (q (w 0x1e82328c3b50dd5 0x196a331c31b069a 0x117c304482188ba 0x208e18582c28c13) (w 0x30a412c29d057d 0x12cc40140c3878a 0xa8605b82a09007 0x972413c3e107d1)))) (q (q (q (w 0x200c395425d8476 0x200e28d83f48e57 0xffa414c3230dc9 0xa6423881910e0e) (w 0x1b6636c849a8e0f 0x197a383c3e10e0d 0x188c28584af1036 0x142a40dc72b0caa)) (q (w 0x1954311881b06b6 0x196a285c56d0e56 0x9f43f4462388b2 0xc2c13e82ba8cab) (w 0x182432d472b8526 0x97a40dc56d0a16 0xbd415e482b81ee 0x20b605b83410092))) (q (q (w 0x142c32d881b1001 0x1fc613e87f08a17 0xd0a400c1e70909 0x20241f2481b8642) (w 0x20be229880987d2 0x2d4418c049019d 0x20d623f81d69067 0x74a41bc0550585)) (q (w 0xb341e948398282 0x11cc0f387749077 0x1df623f877c907b 0x142c31184730ee9) (w 0x188c0ee87fe8c47 0x182440946238a16 0x1fec304c6230cbe 0x197e23988008c47))))) (q (q (q (q (w 0x33a3fdc43907cd 0x188c41047ff80aa 0x4aa304c6090c9a 0x10641f3462382fa) (w 0x204e19683e88c9b 0x34003801109fd 0x23427f48218cfe 0xa8c3ec483f80fa)) (q (w 0x1f6623d83410686 0x200623f835b1001 0x210609181b10385 0x1dda421c47d039d) (w 0x11ec3d7477788de 0x2116012812a8f5f 0x182a0bdc3e502f6 0x87c3e2484787c2))) (q (q (w 0x442b7484982e2 0x212e2bf8007001a 0x35e07081fd01ad 0xcda0fec39b04ed) (w 0x11942df4277876a 0x213e36483be909b 0xd3c428c4630ba1 0x21561dd83d890a7)) (q (w 0x214242bc4b90b8d 0x17a40ef84730eea 0x1bea428c561095e 0x11642f246fb818e) (w 0x214422e85e490b3 0x214404885d090a3 0x216e22c85e890a3 0x1e3a3c0c1470f01)))) (q (q (q (w 0x105442d478f8532 0x174242dc45b0bba 0x116422e85e90dc2 0x1034370c5dd07c2) (w 0x21762e684070bc2 0x42618c810900d9 0x158218cc3b50929 0x10543f3485190a2)) (q (w 0x1784430c12310bf 0x218e20584050bba 0x218e431840f0b79 0x2172432c1270ead) (w 0x174242ec48310c6 0x16f42e685dd0daa 0x218c201845d10b6 0x17322dec48310ba))) (q (q (w 0x120c431845b0dc2 0x17461f086488b9b 0x17942de85cd0bc1 0x1c7c3618529095e) (w 0x17b442885c3021e 0x16f625a85c70946 0xa1a2b0c1ef0ac1 0x11c424245c785c6)) (q (w 0x16f42f488530ac2 0x17b41da87408ac3 0x21442e1810f0952 0x12dc2ec85610baa) (w 0x16f42f4885910ae 0x158617c82a6821f 0x11bc3ba45bd87f6 0x1736087884c8b87)))))))) (q (q (q (q (q (q (q (w 0x17a22eac28b0e75 0x63a2e6c5cd095e 0x8fc12f418f833e 0x176623e8780833f) (w 0x1792068c1b301a1 0x43c2df85cd08be 0x16fe0568828821f 0x15b22e6c025050d)) (q (w 0x77c3cd456d8c12 0x178618d88108bbb 0x20fa061c3530185 0xd343f845e58122) (w 0x16fe1ac85be8bd3 0x1fca296c46f0a59 0x11bc3fa45ed88de 0x136e23f84da8c13))) (q (q (w 0x1caa324c47f0df5 0xc09746d5869a 0xff42248400825f 0x4be025812e87fb) (w 0x10062a984030aa9 0xfca2a9c2e10b99 0xedc34941838306 0xed42dd43f38776)) (q (w 0x115a1f9c3f30b66 0x1a6224ec49f093a 0x7840e6449f88b2 0xb41a041e18492) (w 0xef424a45558052 0xf6c16b83d88b9b 0x1b86087872885af 0x2213c10f084d)))) (q (q (q (w 0x43c25f4001821e 0x59e0878166897f 0x1efa26bc10f09ad 0x43c37c46fb821e) (w 0x43e08787b48df3 0x1ca62c083510d1d 0x1ca41a783670ae9 0x11c09f81628e53)) (q (w 0x19d41ad85728e57 0x1e0611f87cc8e83 0x1be227cc4f90a19 0x1d020cdc3090336) (w 0xfea184c4810e52 0x1aa286c3e10282 0x106c0be844505fe 0x106e3dd854080d7))) (q (q (w 0x1d06078823f0f02 0x1e060bf81770889 0x43a3cdc3b50935 0x8ce12f82650466) (w 0x1d323dac0f70fa1 0x6323a6c3fd0226 0x2e43be47bb83ba 0x1f6415483408efb)) (q (w 0x1f3614683348f7f 0x1cfa000c001014d 0xa8c1ff40a783b6 0x20e23e8c47b0286) (w 0x11f428647f188fa 0x204601682a68a1b 0x14c2414c45d0cfd 0x118c33f474b8e96))))) (q (q (q (q (w 0x20e622f86188cff 0x71a41fc071019d 0x21141f2484d8266 0xcc3c1485187ce) (w 0x8c039826c8f07 0x21c03d826c80e7 0x21e26584e680f7 0x135a265c4af0d5d)) (q (w 0x1aea104c209041a 0x215e27388538d7e 0x132e30c84650995 0x8be0e18089045d) (w 0x11230cc0530581 0x4cc38f48598536 0x186242dc53109c6 0x11340e1461986b2))) (q (q (w 0x217642d8482889b 0x14a240fc037103d 0xdc15448639006 0x1abc048867e90cf) (w 0x132e2bf84cb095e 0xc6429e87330d75 0x22c1d44319876a 0x76c0ea467f8662)) (q (w 0x21a601a82a68d5f 0x59a435c23104bd 0x20a2436c23d046a 0x132c356857f0122) (w 0x132e26586ad1072 0x120a177c2ef0df1 0x3e40ce44d589aa 0x38601880e0833b)))) (q (q (q (w 0x6e20bac17502b1 0x13cc3e3457f841e 0x77429d42918522 0x14ee0a483fe89e7) (w 0x914123811302e1 0x1ab626581d103a6 0x6e237cc1af09e5 0xe208dc11b041a)) (q (w 0x10541f5403980ba 0x187c251861c841b 0x7600e86228f8f 0x11d41f0842b07f5) (w 0x188e251861e88eb 0x185430f84750c2d 0x20a620f812a88eb 0x185430b844b0fd1))) (q (q (w 0x5c626581709073 0x86a10fc4cb043d 0x132c10b421b8996 0x1c262658708842f) (w 0x862126c4cb0499 0x132c39c42198996 0x13c626584f08e73 0x32003c4cb000d)) (q (w 0x132c008400d8996 0x1ece26587b28023 0x2122383c4cb0e0d 0x132c3a648498996) (w 0x1d3600385ca8997 0x163c2c386db0b49 0x21c6008852090df 0x1d36008800d0e99)))))) (q (q (q (q (q (w 0x2bc03180d701c9 0x1c006887080c7 0x3ec07f854481af 0x161c082854681f7) (w 0x142d340fb81f6 0x48c4134105801e 0x1f7612687dc90e3 0x1c02279c13f09e5)) (q (w 0x6940b84701816a 0x48c05348738342 0x93c1258170814f 0x162c04485f08497) (w 0x44006801290eb 0x24c2b74877800e 0x13ca040c55d0102 0x6d43f844f3835e))) (q (q (w 0x916122817090f3 0x21ee3f884550c15 0x91243ec1af0fe1 0xda44194245848e) (w 0x1c2e127870a86d3 0xcd20c3c1870851 0x412360c28f0d82 0x416005811303c2)) (q (w 0xf6a0f0c65d10f5 0x16f41ff465d8602 0x21fe32583348b7b 0x131619b82310989) (w 0x272221c44302c5 0x2760388003016a 0x1d5a408c81102c5 0x10bc1fd41218242)))) (q (q (q (w 0x220e25986b49103 0x1ff61da87fd066d 0x5c23d2c0430f49 0xb8414347578eae) (w 0x21043c5875685c3 0x5840b281890e72 0x210609180550eaf 0xf9a054c0a90b89)) (q (w 0x1c343ab45c58b8e 0x8c2e347578246 0x11242e3c3e907ce 0x221e25c856a910b) (w 0x1a62444c4630c61 0x68c3d2488b88c6 0x38601a80e08f4b 0x9c2446c4670d3d))) (q (q (w 0x1d5c3aa804d008e 0xfaa447c12300fa 0x5c2448c41704f2 0xf8434d48938362) (w 0xbe44398810912b 0x1fc443d81b30d8a 0x108c1fe46c58282 0x204623186b48fe3)) (q (w 0x2a243dc44907d1 0x1de413640a9815e 0x225e0c4814e8ef3 0x1a5a3f8c28b0fe1) (w 0x12d432248998966 0x227608887549137 0x10d417e82ff04a9 0xbfe2b0819084ab))))) (q (q (q (q (w 0xff22b0c3710e99 0x12dc309489f885a 0x228e235861a9143 0x20a61f2882907d1) (w 0x229613f812907d1 0x1c32019c03307fd 0x15e2386c5cf00aa 0x1174322440d881a)) (q (w 0x227a453c4af096a 0x9e439e4295852a 0x10ac21685328e7b 0x10e421788488857) (w 0x20162168804913f 0xf9a068c0d102e1 0x12420bbc85102ee 0x1fc21ccc4870732))) (q (q (w 0xa3c26347f18262 0x108c09883fc898f 0x1cec24d828b0e3e 0x5c2454c6bf0d92) (w 0x113c24488ab8f6e 0x228e25788a2915b 0x22be0f380b1019d 0x124420f824b01a1)) (q (w 0xc4c02d82ea81a3 0x16e20e8279074a 0x1e603c837b0649 0x1df2175c47b0ba1) (w 0x794380437b86a2 0x107e0ed887c874b 0x1caa054c0b10151 0x45c44e45d183ca)))) (q (q (q (w 0x1cae23e87b68e03 0x20e2000c56d0001 0x7ac420477d891a 0x20e60f5888e8f6f) (w 0x952031c00900c5 0x4d40c142558862 0x1ae0d3806a826b 0x1e920c1c4110dc1)) (q (w 0xb4403140fd81fa 0x1ae187806a80c7 0x5c2068c21f01a1 0x34422784890242) (w 0x87e227849081a3 0x211c36282f910d1 0x12bc2c0430f8a1a 0x75422486de8863))) (q (q (w 0xca424c82730462 0x1a7c04f86dd0d92 0x119c28285130a22 0x16841c480f70672) (w 0xed445181dd0112 0x160445384af0d6e 0x12bc3178697095e 0x16c2ed43298966)) (q (w 0x1a940ce82950aae 0x1504098813309de 0x8ac1cc86eb0e6e 0x228c3db85ff0476) (w 0x105419484310bce 0x1adc1da84670d3e 0xce202dc8a7095e 0xed402d85a10a72))))))) (q (q (q (q (q (q (w 0xca425786b7114e 0x227a02dc4af1132 0xff443282550f86 0xa2c35285a107c2) (w 0xcd435d833901f6 0x1ccc28a85ff033a 0x14fc098883909de 0x1cdc34f85410a7a)) (q (w 0x16dc04f84670dd6 0x9642f386cf0ffa 0xca411d81c51146 0x10c4453805b0ce2) (w 0x12bc35b8697076a 0x71c28f83f480b7 0x12cc02d40fb8266 0x3dc2ae405b8946))) (q (q (w 0xca6206856484ab 0x1aa219cc45d00b5 0x126a1fac603080e 0xed439d874b0fe2) (w 0x103629486c90d7e 0xae615c82db050d 0x1f9a286c23b0819 0xdf20bdc3e102f6)) (q (w 0x100c30b40d381a6 0x8c424d451f8c2a 0xff422a842303ae 0xcdc145809f07fe) (w 0x11f435f86c90e76 0x9c0004455876a 0xed4286873b066e 0xc3a000c5290d7e)))) (q (q (q (w 0x7860f285e303c2 0x14e62bc84030af5 0x178e20584030cd9 0x178c33584050d39) (w 0x177c205870c8bc7 0x4400382708cd7 0x11a434f466d801a 0x1c9c01088288d8b)) (q (w 0x12bc2ff46dd84fa 0x1c36010875c8dc3 0x181a3d2c45f0c09 0x9f430647b788be) (w 0x117c329877d0c1e 0x120c20787c388b6 0x1ff622f85668fe3 0x18407282f500d9))) (q (q (w 0x210622f86129053 0x211e1ca839f0bb5 0x1d720c5c18b02e1 0x182a092c3e1024a) (w 0x59a305c27104da 0x10c20b3c20b0426 0x128c2c248698ffa 0x223e22f858090fb)) (q (w 0x9aa2eac5d50eb5 0xa0416a800d0022 0x9a419a4899850a 0x227621c849084d3) (w 0x135232ec5110cb9 0xe7c3a6489f840e 0x1b0c45448a3872a 0x21e2453c23b076a))))) (q (q (q (q (w 0x1a243cc1e50156 0x7bc303406980ba 0xc7419848a983e6 0xde407248b1872a) (w 0x17e02f882901be 0x1a721bcc45b0bbd 0x1b0c0e445df88b6 0x72e14781ca8393)) (q (w 0x1e8234ec45b0af1 0x1c404d47a186ca 0x22ce234871a9053 0x1a0245ac2d504dd) (w 0x59c11948b78c6e 0xc141c683dc8467 0x22ee0cb82629173 0x1b32119c233046e))) (q (q (w 0xa42051c2430146 0x1cec1f7818505e2 0x8ec052849b038e 0x1b240c2c3b504ee) (w 0x22ea11bc6c30d7e 0x20cc2d34277847a 0x1fc04781e3020e 0x16bc2a3855f06ca)) (q (w 0xd9419841e38b56 0x1f4c2e0429184fa 0x1c0c3d584fa85e3 0x14bc364851505ae) (w 0x120c0cc886d0a52 0x1b361da84eb09aa 0x1eaa1c8c4f90721 0x145429484f98d92)))) (q (q (q (w 0xbb419a47ab8a5e 0x1f4e04585a485db 0x1bea45dc4110d61 0x1b2428a82770e06) (w 0x14bc3d5821309de 0x120c36685310a52 0x1852366c0f7076a 0x22f622d845f0122)) (q (w 0x99245fc45b0af2 0x1112460c2130332 0xf840bb84950846 0x12d43db48c3882a) (w 0x23161da88528f6f 0x1642463c0910f6d 0x231c2b545918116 0x61c24a48c7896a))) (q (q (w 0x232625a856a830f 0x230a465c1190fcd 0x180c35d85fd0122 0x233629486c90d7e) (w 0x1e0424884870855 0x244422828102f6 0x1aa41f087e707ca 0x105446686cd10a6)) (q (w 0xf6c18084a31176 0x14a436488c7117e 0x14bc28a88b90ada 0x117c37b417b8906) (w 0x24422f87c68857 0x5ee246817b076a 0x1354131819702cd 0x18cc05880e50462)))))) (q (q (q (q (q (w 0x13ec03080ff0466 0xfcc35885330ab6 0xed41d784a30ed2 0xf641838303075a) (w 0xdfc1ca839f07ba 0x231c19988b902f6 0x14bc28a853109de 0xf62072c56d0906)) (q (w 0x19ca0bdc3af070a 0xb5c36681978946 0x19bc241852f0a2a 0xebc1da8196875f) (w 0x231c2b680e50bee 0xa44048882e81cb 0x14541ec837f011e 0x1bda0cbc27d0a5e))) (q (q (w 0x9f410681190afe 0x3940cb83b50946 0x132446388bf0672 0x21d2072c4830a62) (w 0x180c2fe88c3036e 0x6640ba84ea875f 0xac41d787d30306 0x22fc18183350d76)) (q (w 0x39435f853109a6 0xc0446385290d92 0x120c297851507b6 0x22422f860c82eb) (w 0x128c07281750b2a 0x5d41da87d282eb 0x1f4a0bac0e50946 0xf761da83af8946)))) (q (q (q (w 0x22fc0728175032e 0x1b342c240e58906 0x1b2425188bb0aca 0x9a4297851505ae) (w 0x39424185290d7e 0xed443e4175918e 0x5d6072817509d7 0xe42299c14907f9)) (q (w 0xf6c19c848d05da 0x9a4297851505ae 0x14a436488bb0d7e 0x14cc2b742698906) (w 0x2542bd84230ad2 0x1aec2e686eb0106 0x1afc2b885850aba 0x9a419a828b0d92))) (q (q (w 0x1afc297851507b2 0x159a134c4830a52 0x124410381c10372 0x8341f28119089e) (w 0x128c20a826904fa 0xf641bf85310992 0x22fc241852f0a2a 0x13ac463817501ca)) (q (w 0x22c2c540e581ca 0x5d646380e501ee 0x4a134c7cd0721 0xa1403784550292) (w 0x14341f280010b1e 0x14a42d2859f07c2 0xf40458001851e 0x9a416c82b3056e))))) (q (q (q (q (w 0x1afc19c848d07ae 0x3c4297851509ee 0x231c072856d01ee 0x22ec45f841502ea) (w 0x120c29486c90946 0x167c465815880df 0x43c19a828f0562 0x14c426985a50a02)) (q (w 0x14a436488bb0d7e 0xc1427d808b0906 0x15b407b806f0606 0x10540ba88c701ca) (w 0x1b2425188bb117e 0x562037c4830a52 0x60c01e825b023a 0x134c2d280010932))) (q (q (w 0x3dc07886c90a62 0x1afc35d8335058a 0x192a000c4830a52 0x55408c87e70112) (w 0x46c29284cf026e 0x60c11e825b0852 0x424c84950dd6 0x1b2429884c909a6)) (q (w 0x9c35d82c5082a 0x14a435f8335066e 0x22fc03787d30906 0x5d446380e501ee) (w 0x22c2ca40018946 0x39407b8001004f 0x1ac0064001918e 0x4ac2a287a10092)))) (q (q (q (w 0x23c045845304e2 0x83445883e50122 0x413e836500fe 0x3e407b88bf082a) (w 0x1ff2000c8c701ca 0x407b855d012e 0xf72000c8c701ca 0x39400088c701ee)) (q (w 0x600083b510fa 0x1ae19c845f0de1 0x1be207845f0de5 0xce40cb80910fe1) (w 0x1bc0008407117e 0x1be000806b0672 0x3dc2cf86550b29 0x1ac203840f00de))) (q (q (w 0x22fc20a8001118e 0x1be2b2806b8116 0x9f41f283e10af5 0x1bc20784070ae2) (w 0x22fc20a806b0002 0xf8431a867280d7 0x10543b483f5081e 0x403583b50946)) (q (w 0x4a000c333117e 0x864133406b815e 0x17e0d4805100be 0x16ac067808f0151) (w 0x189c37480eb00aa 0x17a037c0e70b1e 0x3dc3e9405f83e2 0x2a624684a3095a))))))))) (q (q (q (q (q (q (q (q (w 0x1cd433081810335 0x2be2088241047e 0x20cc41f808f0a1d 0x18e4371862100aa) (w 0x161a072c1510bea 0x22c2c7410f8116 0x9c1b287fe8237 0x43c08d81e50162)) (q (w 0x12b2013c0f101ee 0x28e24681c90146 0x22f400088390f6d 0x63c03084128237) (w 0x111407f80510d8e 0x152c30f81ad0a1a 0x20e4251845f0b52 0x28c08d8483082a))) (q (q (w 0x41ed8301060e 0x120c29785150a52 0x3dc08d4061917a 0x21fa030c0610147) (w 0xebc11d845f081a 0x1afc00088390236 0xab445e84830a52 0xc3c30b406180c2)) (q (w 0x117c0a885f30c0a 0x14a435f83330d76 0x1c0441c82ad0906 0x18603088bd0002) (w 0x18e4371827d106d 0xd9441b411d896a 0xce408e413784fa 0x128c0c28672823b)))) (q (q (q (w 0xf6c18081370236 0x14c4271811b8002 0x145429486c90d7e 0x18445e84830a5e) (w 0x61405440a38146 0x28c08d84b50b22 0x14bc28a88bd00c2 0x138c29486bf0d92)) (q (w 0x402051c4830a62 0x1fc02a808f00d6 0x22c0f8859506ca 0xc3443b406b821e) (w 0xd9409b83131162 0x2a62ca854504fa 0xe92080c3010239 0x1bcc27e820f10d6))) (q (q (w 0x13bc19c808f00fe 0x4dc31381010a62 0x14541ed80a30602 0x120c45e80610a5e) (w 0x1eac057410f8002 0x13bc2b684a30fa6 0xf6c29486c90a62 0x2be297851505ae)) (q (w 0x16bc058870b01a1 0x4040878595015e 0x4dc2e7862703ca 0xf6c1ec830106fe) (w 0x120c29785150002 0x2be0518061117a 0x1fc082805f0a91 0x9240588593011e))))) (q (q (q (q (w 0x394253833303c6 0x3ac07a806f0672 0x5442fa83d501b2 0x2a202fc33901ce) (w 0x1ac077806f8116 0x39c19c80e500be 0x28c05780e7004e 0x9e00088bd00c2)) (q (w 0x22f422f88390c45 0x9e01383b50002 0x232202fc4530e79 0x14342bd4061804e) (w 0x1d2c24d833507de 0x128c2c283b50476 0x120c29486c90d7e 0x1a72030c02700c2))) (q (q (w 0x1f7439c406b804e 0x11e40d781db0452 0x28c053806a8147 0x9c2b480010ac6) (w 0x1b042b8406b80c2 0x1d5c139827d0076 0x116c2bc8123041a 0x422f856703b6)) (q (w 0xee01380610ad2 0x504421809f0989 0x76c01d857b083e 0x1842b481af0002) (w 0x117c2b3806b0b0a 0x9e01384eb004e 0x4da01dc45f0c2d 0x18341da82370cba)))) (q (q (q (w 0x117c302851f0c3e 0x10141f687b70002 0x18625187fd004e 0xf6c39982af0e75) (w 0x229c37585110a7a 0x187c30b83b50f86 0x9c19c845f0c0a 0x18603084a30f6e)) (q (w 0x832035c0910af1 0x20e4091857104fa 0x1014201800100d6 0x28e030806b804e) (w 0x2a62bd88390bbd 0x2be43080910d39 0x28c03080010152 0xb0401882fa80c3))) (q (q (w 0xd9402a83170d8e 0x28e2f185390802 0x10143fe806f0001 0x3e405180f70076) (w 0x4013806101ce 0x15ea01dc8c70666 0x28c01d806b1072 0x39c01380010666)) (q (w 0xee03088c701f2 0x132c14582030dd5 0xe8c424816d085e 0x117c30f858d076a) (w 0x105438083e10242 0x3dc00086530946 0xec03088c70f4a 0xee000803b015e)))))) (q (q (q (q (q (w 0xaac006805f0f41 0x4dc45882bf05e6 0x17e13e836500aa 0x1c041f281e110d1) (w 0x10541f0812510c2 0x9c45e853880c3 0x185c202860c80d7 0x15ec202857080df)) (q (w 0x9c22f806e8147 0x2a402f87fc8153 0x17e000806b0666 0x1ce4439813902b9) (w 0x76c09180a7043a 0x4035870100be 0x117c32b405f8076 0x4bc047860a80d7))) (q (q (w 0x79443c866b00d6 0xec02f802710d2 0x10f40b140278002 0x182c01a802907fa) (w 0x2140a081db083e 0x17c01383790132 0x17c03080010076 0x601d80010666)) (q (w 0x9e08881170e4d 0x15da01dc0011081 0x12cc01d80010122 0xee047882e8003) (w 0x17e161802d0575 0x1a030c0990add 0xb0a035c30b0622 0x12bc44d40a982b6)))) (q (q (q (w 0x34618186fa815f 0x39607b80f90a89 0xcfa077c8670399 0x89207ac31b0696) (w 0x104c3c04101885a 0x4160b482c90622 0xf9401084190255 0x16e42a68740821f)) (q (w 0x46e23286470ea6 0x1fb4211849708e9 0x71c09881330c2e 0x97c27386c30d92) (w 0x1d3a08ec4610c2a 0x7cc303811d0476 0x7bc38d81f50be2 0x7cc303821501ee))) (q (q (w 0x1874450811d83de 0x1a62090c1ef0b1a 0x4de232812f896e 0xec19841558242) (w 0x4840f9811a8077 0x1194341411b82aa 0x55607c83da8243 0xd0c1a283cf0551)) (q (w 0xfe401b814a82b3 0x16c408414b87f6 0x3c0b780d480b7 0x5b601b81d681ab) (w 0x5d630783390c21 0x21420c1c293067d 0x60a0c2c3e702fa 0x20820c1c3c306a6))))) (q (q (q (q (w 0xaa20c7c68d0672 0xf4a0cbc2f3001a 0x66e1a0834506ea 0x74c0d9852710e5) (w 0x6a605c81e508fe 0x1bba0e3c383058d 0x200433a41c9842a 0x78e239850683c3)) (q (w 0x213c28887b50ddd 0x18ec3b983b5036e 0x78425b86770972 0x1dca0f8c4a90d0a) (w 0x1bbc42985110f6a 0x6dc33d84b90c76 0x1a141da84810da6 0x12a40f084b70cee))) (q (q (w 0x5242f241e183c6 0x78e0d780b103a6 0x7840f181f10b61 0x1d020f0c47303ce) (w 0x8443a041e3841e 0x7ce232877283e3 0x12120f0c1e10c1e 0xef435d420383be)) (q (w 0xce400086768433 0x44c08b83fe844b 0x175c23d82990453 0xf341e4874c846f) (w 0x18440008174847b 0x4540b5822e82eb 0x139208ac16f0222 0x7bc08a416b88d2)))) (q (q (q (w 0x45624684650b82 0x179c08a84af0bd5 0x2c2de41158ac6 0x17aa0b7c1170226) (w 0x8ec24b422f88b2 0x45c08883e68493 0xdec3ef834484b7 0xd4418d847f0172)) (q (w 0x117c2f285c084cf 0x158c08a845d0016 0x179c25885ea8017 0x456005845f08ca) (w 0xbc2134c4630bd5 0x174a139c5c10446 0x7a4139809104d2 0x4542e085630016))) (q (q (w 0x7a623384e4822b 0x45e08b81110df9 0x9a61aa80b30a55 0x19fa139c46f0321) (w 0x40c03142af86ce 0xf0c40b4063878e 0xace1e088168563 0x9c215bc4590b05)) (q (w 0xd0c40b80ad011e 0xb16229844906a2 0x14d216cc0b509e5 0x1342176c0ab016a) (w 0x11bc1b142f19006 0x40614f810085f7 0x1ada186c6f70b09 0xf2c40d430f8ec6))))))) (q (q (q (q (q (q (w 0x1ae03582c28627 0x1612186c30f0619 0xcfa186c30d0856 0xc3e23d83f905fa) (w 0xcd617c82fd0681 0x206a019c0330321 0xd6c28343378782 0xde61e5889886eb)) (q (w 0x4ba1c1c3c50f7d 0xb441d4439187aa 0xa4c00343a38592 0xe3c37743a58f66) (w 0x2b42e543af864e 0xc04d43bd816e 0xf260998724878f 0x8121e6c4630c1d))) (q (q (w 0x18721e9c47f018a 0x1e410043dd88b2 0x80625c861a80f3 0x15820bac17507b9) (w 0xfac40b880f082e 0xef409585cb10f6 0xd4401d808f00fe 0xddc22b403b8636)) (q (w 0x1d603880750686 0xfbe1f0847b0636 0x1fa2080c47b0201 0x100644c83f5882e) (w 0x172c1f781010e9a 0xf842f887d1024a 0x1be306806f081e 0x17a436a88a307b9)))) (q (q (q (w 0xf72037c65300de 0xcb619684038efa 0xd3430684050816 0xf8c196406f80de) (w 0x2264201432d87da 0xfb41f1832d07de 0x1f4409285cb0202 0x1164225412587c2)) (q (w 0x1fc3ea82d2865b 0x17041428899077a 0xea1f6c47b0636 0xfb201dc7e90832) (w 0x4942b3803b06a2 0xf8c196403b8202 0x8f611e8476824b 0x19c083885d0c0d))) (q (q (w 0xbc40ab803f0a96 0xf9c0bb81330232 0xa2c0188605030a 0xd041bd82c50aaa) (w 0x185c03785c10f7e 0x187c09285f10076 0xd4414283bd047a 0x9f4306831b0502)) (q (w 0x81c0cf86068063 0xebc30e8491096a 0x14bc277851507b2 0x1bbc07584830a62) (w 0xdc430985a9064e 0xeb41e083cb06ee 0x8f430f81250062 0x1bc18d8351077a))))) (q (q (q (q (w 0x159c44c8281050a 0xfe1a885668063 0x1e0417a81970681 0xcd422483e710a2) (w 0x159c1de8125101e 0xc6c01882d1007e 0x9f414082850076 0xa8403f85ca8063)) (q (w 0x227a01fc28506a2 0x1634309849101ee 0x22c25988a3090e 0x6a42e8406780de) (w 0xc6c23f8267103e 0x19c30e406f86a2 0x8f430f823b08b2 0x226418d828106a2))) (q (q (w 0xc41de806f0c0a 0xc601d828504fa 0xc430384b507b9 0x1b9a018c3e3065a) (w 0x1634303819501ee 0x112c04584b5088a 0x16a412184590c3a 0xf3c17a86050c26)) (q (w 0xfc23f83ad0786 0x187c018880f066a 0xc6c1a883bd047a 0xc6140828507c6) (w 0x11c41a7831b067d 0x187c32886048077 0x126a01fc46d08e6 0x1e42033c3bb047e)))) (q (q (q (w 0xb2441d404f809e 0x41e0c3849880df 0x1bba034c04100d1 0xa8c403412588ba) (w 0x61604783bc82ef 0xcc4018c0310ca5 0x18741a8831b1146 0xc41f2418788b2)) (q (w 0x194c22c861d082a 0x61c18d880f0892 0x1bba018c351030a 0x4742424185864e) (w 0x11c425b8613030a 0xd44018861b0ed6 0x1784038826c8063 0x205201dc03b1032))) (q (q (w 0xf1a0c2c3bb045a 0x1cc1be41878012 0x5cc13140738662 0xc60188566832f) (w 0xc6c1a787f70075 0x67611d819c8353 0x7e00f82e5050d 0x8b630081f50b05)) (q (w 0x5e60fc81790315 0x19da0c5c40f0905 0xa7429d41f98966 0x64c0eb423d88fa) (w 0x64e23e81470bb2 0xf9c17188050021 0x1e4c0df85c707d2 0x122c0ff808500e2)))))) (q (q (q (q (q (w 0xf8423e807708ae 0x1f940b84077835e 0x1dc00783e1028e 0x5c40df864c850b) (w 0x6bc038819303a6 0xf841428077001e 0x118c340407788fa 0xa762318520850b)) (q (w 0x116414242a189fe 0x4a445285c685c7 0x227417083e485e3 0x64c39c8415115a) (w 0x5242f783fb006a 0x21940d7847d047a 0xce429a42e187c2 0xb8603b82e109fe))) (q (q (w 0xbd62d8845d0b6d 0xb82196c46309fd 0x9b2170c3e105e2 0xfe4089814905e2) (w 0x1dc1f0847d07f6 0x171c11e826a85e3 0xf8409383e90046 0x10e41f2433580ee)) (q (w 0xc941668287067f 0xd40eb81ff08ae 0x11f411e81490bde 0xbc403b81af07c2) (w 0x5c417080770542 0x4a43fd423d866a 0x8f617883e1047a 0xd413688a5054d)))) (q (q (q (w 0x51c21a81930bde 0x1dc0d783e1047a 0x4443fd419385e2 0x64e1f082f10326) (w 0x320b7c02702dd 0x115c18e88990e92 0xa9c01a81d703fe 0x1f940b881af07ee)) (q (w 0x64c0b783e10e56 0x9aa0ebc42d08fa 0xcfa11ec3e90eba 0xffc0a4823d0f5a) (w 0x5bc03b83e103ae 0x8f20ebc47d0326 0xfe40a4826d0252 0x5bc03b83e107f6))) (q (q (w 0xcfa0a4c47d0326 0x64c0a481d704fa 0x10e41fc414987c2 0x4a43d6826d07ca) (w 0x11f41f08077047a 0x96c21c83fa82df 0x11f41f0816f0226 0x11f4151853a8227)) (q (w 0xa0c216800682df 0x105414e419384d6 0xfa41f2812909fe 0xcd40b885170326) (w 0xffc1fc8229028e 0x44c03b81af08fa 0x51e1f0814902de 0xa0c00385171155))))) (q (q (q (q (w 0xcd4136812907d2 0x44c03b81af08fa 0x51c14f83e102de 0x45c40e40778292) (w 0xa6403b80050222 0x5240b78113028e 0x49c391400587c2 0xeaa03bc245042e)) (q (w 0xce42ba4111816a 0xce42fd41138ae6 0x22641f241178bf2 0x5262328690828f) (w 0x186a0c9c4650d69 0xce434741d788ba 0x108441342178d02 0x8a61f08899028e))) (q (q (w 0x8f617482e50fd1 0x182122c1b30e11 0x9ac15f4061810a 0xb341e8425b84da) (w 0x154c42f42838592 0x171a14ec4150fd2 0x22ba150c3e10246 0x176a170c10306d6)) (q (w 0x16a172c3930736 0x11c41ba405b88ba 0xbb605c82ec85d3 0x182178c3c507a5) (w 0xd740fe40618122 0xace19082b283fb 0xc3a03bc24700ed 0x9e41fa4247853e)))) (q (q (q (w 0xfec0c4814a861f 0x48c2e2414b888a 0x17e20c4c3e110e2 0x94219ac67b080e) (w 0x7b43f9416982d2 0xce433c425188e2 0xd7622e863a867f 0xce444543758c8a)) (q (w 0x48c15c814a86ef 0xf8423d83f90252 0x1e120a5c7e90fce 0xb41c142b983da) (w 0xd54081870f019e 0x19ea081c0b304d2 0x16e2134c3390002 0xd56118823f0e22))) (q (q (w 0xe0e1c8845d0d69 0x19920c8c2a70321 0x1a6404485a301ee 0xa9e044876f0706) (w 0xa9a1c8c4b900b5 0x191c0d7858306aa 0x12a435c83b50722 0x1a6402d846b0ed6)) (q (w 0xed415343558706 0xd5431885830476 0x11ac3b584a90d72 0x191c1c1869900b6) (w 0x2443c342a78722 0x2dc1ac883086ab 0xe460d786ca8707 0xa9c34882e90d69)))))))) (q (q (q (q (q (q (q (w 0xd541d7c0910d06 0xef623182a686ab 0xf1e3b580310799 0x6121e8c3bb0cc9) (w 0xa6c03d4185847e 0x1504277819c80f7 0x118c37743d38ca2 0x1ed21ecc5670ed6)) (q (w 0x14fc30f8515076a 0x181c3b5803f08da 0x12dc30984810402 0x12141ec83c70c22) (w 0x80611d882a807f 0x159c1ec811d007d 0xfe3b584b70c26 0x1dac01f83670799))) (q (q (w 0x148c083403f8ace 0x5d430d411d89f6 0xfc0eb4175807e 0x75e18183da807f) (w 0xfc307803102e9 0xfe015814e8063 0x19d20a7c2d50749 0xfcc332417588ba)) (q (w 0x5cc17743c78d26 0x198412082d707b6 0x14540cf80670302 0x14a429784ef0d92) (w 0x8fc07886e70a62 0x5ce111803080cf 0x160a0c0c0850f61 0xac4006419f86aa)))) (q (q (q (w 0xf843f242238566 0xac63c588128483 0xace3278001067d 0x5da177c46b0061) (w 0x11a4018433f816e 0xef619c83bc879b 0xf6634882a70d05 0x43e13e810f0e4d)) (q (w 0x19da1bbc3770ced 0x11943b343dd88c6 0xa5e14b82ba87db 0xc20ecc1d90061) (w 0x11742cb43f388ca 0xfde22c80d687eb 0xfe601580290399 0x2fc3b683370749))) (q (q (w 0xc21d2c47f06a6 0x11640cf43fb812e 0xe3c2cb43ff8062 0x117433b4403870e) (w 0x117c25a83fe8817 0x104e00b82ce8823 0x1a1a20bc2690d15 0xfcc3184225844a)) (q (w 0x10e40df83e68833 0x106425b862b0a5a 0x5da20cc78507c2 0x1062019c2a30066) (w 0x12bc4444177895e 0xd9c2b442a38c52 0xf620bbc1770546 0x160c32f883d06b6))))) (q (q (q (q (w 0x106600283f28547 0xa8a210c1e10ae5 0x5de0bb84af0832 0x12bc20cc4650c8d) (w 0x1a1a215c0310853 0x12bc09b44358672 0x165c19c8598887b 0x12bc230812e888b)) (q (w 0x11560bb844b8d2a 0x115222bc4630ebd 0x11843164455896e 0x12bc318446d82ee) (w 0x118431f446d88da 0x10b414f83fc88eb 0x9ee13d87ee853f 0x12bc323817708e9))) (q (q (w 0x200423643fd8972 0x1084459850288eb 0x118c23681770af2 0x170c0f044778aea) (w 0x11b4231847703ce 0x1a4423a858288ef 0x11b223ac4af08ee 0x119423bc4af0546)) (q (w 0x170c2318420892b 0xf5404b836e8937 0x11b40ef848508aa 0x126c23b409788de) (w 0x1254018846d03be 0x126e230859c86df 0x8c4282809f086d 0x95424d838f0cca)))) (q (q (q (w 0x1254018836f012e 0x11d419983b508ee 0xff4236845502ee 0xdbe2318674812f) (w 0xbec23ac45707b1 0x11b40bb81df0bda 0xbbc17dc097095e 0x10ec13d826e88ef)) (q (w 0xf3c296816f1042 0x1b94189834108a6 0x1a0c0f885b1018a 0xa6411b876d08ee) (w 0x11bc23a833306ae 0x12bc236845502ee 0xbec018809707fa 0x20f417d872c812f))) (q (q (w 0x1d4a04bc46d012e 0x5dc3eb416f88c6 0x25e25480970ea6 0xb020bbc3bd0d25) (w 0x1d6c139802b0876 0x9ce1f08097038a 0x624438801b0981 0x5bc186401b87c2)) (q (w 0xc6c1a7833082df 0x12bc230819e8313 0x1fb409187fa84f7 0x15dc13d857907c2) (w 0x9ee2b9878506be 0x9ec01888690e39 0xbee0f683f284f7 0x54417d84af0459)))))) (q (q (q (q (q (w 0xab4150845685f7 0x119401882b90da6 0x1dec13d42a18902 0x9ee17d846f0542) (w 0x9ec237877b0e5d 0x118c13dc27b0ee6 0xae625783d88543 0xa8613d83270542)) (q (w 0xc9c128801b0f2d 0x6e13d82a105d2 0xbba124c6c90491 0x19da00dc27b0036) (w 0x12dc2bb4251886a 0x9ec1b383dc84f7 0xa8428383f28543 0x4ba13dc27b08de))) (q (q (w 0x9ee25b827b095e 0x22a2150c4630c8d 0xbee2e184af0832 0x18ea186c3390541) (w 0xbee31e830d05f6 0xbee17d82e90855 0x1992186c0b30f51 0x3ae1dd824301d6)) (q (w 0xbee44384b905f5 0x91c44c807504d5 0xc6c0c4870d0066 0x71423784810e52) (w 0x1d61f0801b012e 0x1ccc39b81310ba9 0x8ec32883b50a7a 0x15e41f0869b02de)))) (q (q (q (w 0x9ec04b857508c2 0x7bc2e1424785f6 0xd5e12384650062 0x16c4034c0ff00d1) (w 0xf4c367801f0a9e 0x10e421d816f0fd2 0xf843f682ff0952 0x1ddc1ab85f90cf2)) (q (w 0x118c232803103de 0x6c04b81c508de 0x7e12382fb04f6 0x9ec3f683e10ff5) (w 0x10cc449849c86af 0x7fc06680e287a7 0x5c40d880790c12 0xc941e98283085e))) (q (q (w 0x4ac0f785070eea 0x2c1ea801b08de 0x1fb41f082fb04b2 0xf1a03cc2cd04f6) (w 0x36c11c80f10d36 0x1a241f0809705f6 0x9ec00f8309070e 0xf9c03c828681c7)) (q (w 0x1dd412084390fd2 0x1ddc17f80030012 0x9ec3f6801b03de 0x11bc04b81c507c2) (w 0xc07185b30b5a 0x7bc283877705fe 0x6c12381c508de 0x1a243f683e1012e))))) (q (q (q (q (w 0x11841f9827b003e 0x7c17483f2803f 0x212c200874680f3 0x10bc0b881b10a2e) (w 0x1fb408080310fca 0x1e42bc846507c2 0x9ec12c800b08de 0x7e230801f05f6)) (q (w 0x124c00f88950941 0x1fd40dd849080f3 0x38e2438395063a 0x1aca0ddc01f0e5d) (w 0x9ec00f842d0fda 0x8e600f86b283ff 0xc6c24782e7055d 0xf5403a8899028e))) (q (q (w 0xbec12c800b04f6 0x7c3b9833307c2 0x1d611c81ff0376 0x13bc034819d0a9d) (w 0x1b3c2a082db0b62 0x45c20e879b0fd2 0x8ec00f83d90cea 0x6ec17d807902de)) (q (w 0x64413d87ed0846 0x7140ff801b07c2 0x45e11e846f012e 0x45c1b385070451) (w 0x1d40c88003001a 0x6c04b81c508de 0x8e41f081ff0376 0xc9c00f82b880eb)))) (q (q (q (w 0xba4177411780ea 0x1d603a81170376 0xc3c06b86dd031d 0x1fb4383827305f2) (w 0x6c04b81c507c2 0x141c359801f04f6 0x7c237807506da 0x43c15c40758376)) (q (w 0x6c237836d0a0e 0x8e41f081bb003e 0x674034855881af 0x150436784ef0b72) (w 0xd5c3cd843b003a 0x141c25786910c02 0x1e40b7823b003e 0x1fb421181bb05f6))) (q (q (w 0xf8406b819104f6 0x6c03a82d10472 0x762378097038a 0xf6414384150fd1) (w 0x644001801d06ce 0x6c0e2846f01ae 0xb440dd8097003e 0x8e41f08075059a)) (q (w 0x1eb41f78286803b 0x10e41f387e9004a 0xd6c38383210066 0x8e41f087ed003a) (w 0x11bc0dd8075059a 0x9ec00d8097038a 0x12041d783cc8037 0x6ec257801f0036))))))) (q (q (q (q (q (q (w 0x7600388b48037 0x180200fc4af0745 0x3400e402588c6 0xce25c8638803b) (w 0xd0a034c1ed0061 0x224203ac323017a 0x1e618882790152 0x34a04bc4650de1)) (q (w 0xaaa054c3210796 0x8840e140bd81c2 0x11742fc40d3824e 0xa4c18640d78bfe) (w 0x43e149882c81c3 0x45e20a88990fd1 0xc20b7c3b303ad 0x9404b40898112))) (q (q (w 0x10dc01840978c02 0x25e04b85648323 0xc20ddc0b70f5d 0x7bc018411f823e) (w 0x70e0e1803083db 0xc2049c0930061 0x77c01841d583aa 0x246048803083bf)) (q (w 0xc204dc1b70135 0x214018407d80fa 0x2360468030810b 0xc204cc0990061) (w 0x7ac01841bf837e 0x76e0ed803083d7 0xc20eec1dd0061 0x6c401841af835e)))) (q (q (q (w 0x7be10e80308363 0xc2091c1230061 0x4a40184127824e 0x7de0db81f68253) (w 0xc2095c1b70255 0x70401841bd837a 0x7fe11580308383 0xc210ec73f0061)) (q (w 0x86c018422189ba 0x8a636d80308437 0xc2115c7390061 0x13c401842398efe) (w 0x6360c68030847b 0xc2123c78b0061 0x12f401842738f4e 0xa0e2ee803084f7))) (q (q (w 0xc2113c2270061 0x6dc41742878bca 0xb3622680308573 0xc2168c7bb0061) (w 0x1be401842db8d5e 0x206040803085cf 0xc2177c41f0061 0x21bc01840a7814e)) (q (w 0xbee452803085f3 0x20a217fc1b71011 0xba4018430d836e 0xb6616c803085d3) (w 0xc2002c0050061 0x184018407780ee 0x61e0db818680c3 0xc20a5c14b0061))))) (q (q (q (q (w 0xd5401841b78722 0x80e10180308643 0xc20cfc19f0061 0x60401842b18562) (w 0x90612080308303 0xc2071c0e30061 0x6c33d403181a6 0xce434540d38d02)) (q (w 0x7740ea432381a6 0xb5e16b86fa864b 0xe940fec31b03f9 0xd4c3fb4343801e) (w 0x12cc29043558636 0x17a41aa84e508c2 0xd0c1a9831b0f72 0x8143fb830c8687))) (q (q (w 0x42102c31b06a6 0xd1c1a0800f00e6 0x111c3fb830d0136 0x3e0fe831b06a6) (w 0xd12039c35310b1 0x88c0648337029e 0xdf20a7c3530306 0xd1c06a82d50782)) (q (w 0x53c22380c904d6 0xd1c3c6800c8193 0x42a06ac29b06a6 0xc541ef84bb00e6) (w 0x32406a833d06a6 0xd4c0a787f70662 0x1ce0fe83430636 0x441e0800f1035)))) (q (q (q (w 0x240428071068e 0x602004c1fd06a6 0x1fdc29b84b308b2 0xc6c1a98471001e) (w 0x2403983c50186 0x13942308180801f 0x7f42f480990e86 0x3d418d81830186)) (q (w 0xf140078205078a 0x352004c00900e6 0x454198826b016e 0xc6c1a9808f00fe) (w 0xa4312400f83fa 0x7f41a9829b01aa 0xfec04a85e902d6 0x2600780090106))) (q (q (w 0xe4c0088071068d 0x104a007c0090736 0xa4c19782bd0aaa 0xa41ce822e8053) (w 0x2400783150786 0xd4c01485e706a6 0x12dc18a800f0012 0xfdc172400f8786)) (q (w 0xe4c1cd84b7001e 0x1a0a004c009073a 0xce4153400f88b2 0x1c61fa85a08053) (w 0x4aa039c2790e91 0x21ec1f2802102fe 0x12bc0a440c38892 0x356376819c8193)))))) (q (q (q (q (q (w 0x1f6c232809106dd 0x2440ba40f58d1e 0xd942c4410b81ea 0x52603f8027009e) (w 0x720a7c2dd0751 0xf9415f82df05e6 0xc74229836504fa 0x52403f8027009e)) (q (w 0xaec024826c803b 0x15417f404f8586 0x9c1368271057e 0x23c13e809100fe) (w 0x7d4221414986ca 0x32c05e811a82ff 0x2440bf80c3090a 0xdcc1b888250116))) (q (q (w 0xc2c16e800d072a 0x9c03f808f009e 0xdc14d801d0522 0x9f41b28049057e) (w 0x52400683950326 0xc2c14882dd0122 0xd9400e808f009e 0x117c013827d00fe)) (q (w 0x10540a3401d8122 0xf92024c3a90cda 0x2f613e804f887e 0x20340ad84850325) (w 0x2f4224845f087e 0x1241ca801700ae 0xb7418a83170616 0x7413e82bf0576)))) (q (q (q (w 0x198c458804880af 0x1fe205ec6d504fa 0x8613e80170042 0x9c010803b0325) (w 0x41403c812a8043 0x64c44884a9090a 0x53c44882c30032 0x841b8833b0752)) (q (w 0x9f40048299017a 0x223a004c45f00ae 0x12dc00f4019803a 0x2400c801b0556) (w 0x2600e818700ae 0x114c18f870d0135 0x7413e80090662 0x12c411800c8013))) (q (q (w 0xc7415c826f00e6 0xcc404a808308a6 0x66004827d004e 0x7e006830b052d) (w 0x9b4138804f0575 0xe5c00f80270106 0x9f400480190742 0x8400b806a8043)) (q (w 0x9f40048019072e 0x12200bc3fb0013 0x9bc15d8331062a 0x9c13682cb059e) (w 0x5c13e8009010a 0x7c188805e802f 0x2404c827d002e 0xadc00e8580802f))))) (q (q (q (q (w 0x5c13e88b1003a 0x10fc0df83ea8033 0x17c2248019090a 0x214013809905a6) (w 0x13c13e8009002e 0x26400b82d300be 0x9f40138009010a 0x5e00085748013)) (q (w 0x5b200cc225093d 0x7415b401f806a 0x861958008803b 0x8341f281c1043d) (w 0x117c010827d082a 0xab4369401d803a 0x26004801d064e 0x55200ec4b50325))) (q (q (w 0x38c42f4021860e 0x117c0488564804f 0x8fc20d40358dc2 0xd404b403b877e) (w 0x1262398202806b 0xd42fc84af0049 0x9401a80d6804b 0xd6002814a804b)) (q (w 0xfc2025c19709a9 0x21b4415404f8a36 0x17e235868080af 0x15ba035c7c109cd) (w 0x15ca039c649017e 0x4089407988ba 0x15c2041c333056e 0x14e420280958012)))) (q (q (q (w 0x26403940978af6 0x1419481db05de 0x1a72039c1af012e 0x59c02b4097800a) (w 0x514127883480af 0x109c027409b818e 0x82c2948385071a 0x135424186650426)) (q (w 0x8c4259857704aa 0x205c145801f075a 0x6bc2b5856d09b6 0x1574039831b08fe) (w 0x109c24b404f87f6 0x8c426a804b0416 0x14a4364853109de 0x120c29785150e06))) (q (q (w 0xeb406883da8097 0x941a482771182 0x22e402582db003e 0x13bc36485150e06) (w 0x14c4294852f04aa 0xd2c24185710aee 0xfec2ae804f069a 0x25c2bd8061018e)) (q (w 0x16142be856d00e6 0xc6c23f81af0ad6 0x160200fc0830aea 0x1e42c0404b88b2) (w 0x1ce0538024809f 0x1a3a04bc45d0c51 0x59401240a782ea 0x30e2318320817b)))))))))) (q (q (q (q (w 0x92065c1ab0049 0x8dc12d40d18246 0x116425a832081af 0xe0c03e853681c7) (w 0x44e05c82d0820b 0x2b605680b70a6d 0x3aa091c4b50185 0x18bc2db85a1071e)) (q (w 0x4ae22c86b681d7 0x1bd20a3c4210d01 0x38e25c812301c6 0x92023c0470049) (w 0xe54006412382c2 0x16fc06b4149873e 0x135a06bc3590666 0x97c13282350332))) (q (q (w 0xbe20a5c2770412 0x53e24981c50112 0x55612982830101 0x56e22e83fb0ae5) (w 0x1cc412a81550b02 0x53e07b80f1029e 0x12940cf84ab0095 0x5920aac14f0aee)) (q (w 0x1440ee81a3023e 0x59604685a682c3 0xb3c0d680650211 0x2ac04680510b92) (w 0x584126823d039e 0x9640058479035e 0xb640ee8229029e 0x3b42d3406582aa)))) (q (q (q (w 0x8a4046807d0a92 0x3a42a340ed85b2 0x194076410981e6 0xdac17a406582aa) (w 0xb9c0a6878306c2 0x774114847905a2 0x2d4055816481db 0x39c07485b501da)) (q (w 0x1940aa8229029e 0x494046853681db 0x3b405580b50956 0x2242cd416182aa) (w 0x554076816102cb 0xdac0384161829e 0x1e0c04480910b36 0x58416882e7029a))) (q (w 0x5540ee806501da 0x19623c80e7029e 0x3b62ae80e90abd 0x16020a7c7310aed) (w 0x3dc00941618d3a 0x3c42c3416d8b92 0x17581ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(2,127008962437172),(3,119860593524869),(4,15369674953),(5,1573027),(6,119860593524871),(7,138552693170260),(8,119860593524883),(9,702641815212294172),(11,1139528367764340857),(12,123159664599136),(13,2040039),(14,136352394838069),(15,628950012374241572088294875188),(16,12986944728737325260817),(18,1376296),(19,626472017524212379006812201012),(20,8322211925),(24,8449478081654073696308),(25,136902620020800),(26,71939794170730649237487668),(28,59847953106111429574983815),(29,4685864843627962040351),(31,1035927981531652233),(34,972888033719361671),(35,84121834545192),(36,136903694671924),(37,16644243581),(39,16644735128),(43,8194885799887723414043628751126557),(45,16643711061),(47,136353669906485),(48,14295285812),(49,8301967165713808564359),(50,9408875406115842981921),(51,933445176927096136221992689695),(52,136901614182452),(53,1445725305683058743),(55,1144037465621373086),(56,136353670201372),(57,1031427681042202664),(58,9076798002144061153427),(59,8449478085502699847732),(60,14228324473),(61,7933005284632488550553),(62,10268860468),(64,83571876724764),(65,10201538647),(66,14295392308),(67,1445725303736819750),(68,10537345076),(70,10268745780),(72,14295441460),(73,10537181236),(74,125908376813640),(75,116560447348790),(76,14295277620),(77,7932924208295196221575),(78,954863736786706567),(81,1035937875659530345),(83,136353804877910),(84,9224362949183750496415),(86,9150553418602596302968),(87,16979525696),(94,828759099466383400),(97,138548733452340),(100,136903559659573),(101,12953460776),(104,125905154768936),(105,116556286443604),(106,314466088827968227580324397073),(107,69823399088004176815374468),(112,7969961827575354613913),(113,12953264180),(114,702640713217089569),(117,614073271440214840638880809057),(118,711654513232584737),(119,569514685130579030131716055190),(122,117658012811350),(125,3837386676580274069545),(126,6383334645262242160775),(128,127008962699471),(129,557138005042184789482498416793),(130,5030569956677818536771427964485684),(131,14094960859603549274190),(132,711647910324084765),(133,117658012532788),(135,65289927291497307480203399),(136,8523224525002509590663),(137,9076766458802043297844),(138,163),(139,9335092958719668560078),(141,9298280511172259315865),(142,7748194937405214367504232478244930),(143,95119098552372),(144,138552692867125),(145,828753601908244520),(146,84120760123420),(147,125905692565556),(148,125905155432500),(149,139654620758141),(150,1026918033095172228),(151,138555176222816),(154,13208337187765825708079),(155,138555175993397),(163,116560514449492),(164,1139532216055480455),(165,1012731670886960647221872500768),(166,1035923583082487942),(167,1008893188150665249),(170,9408663719890926338081),(172,4990042280206309504225031536951430),(173,86321864319028),(176,16644866200),(178,1008890435613392924),(179,14905446628856040898589),(180,1135012671898640540),(181,1026900988382969909),(182,67705601940169452897706017),(183,12986944724889437282336),(184,102266259734690),(185,139101174472756),(186,711654509541597217),(187,139652339056725),(188,105016045478050),(189,12986944727088997072925),(194,572010485164548127),(195,85772108619829),(196,1121517267924459716),(197,206716306792489),(198,9076626847213594787892),(199,9335034403677772824780),(200,1121500773102043188),(201,138555109081141),(205,5152341173534668555024111376777366),(206,96718751479049957876768785),(207,16912449588),(212,9187478468785342161058),(215,12282388532),(216,12550823988),(219,7932928714642998607924),(221,8523364153085175996551),(222,103916265316404),(223,12416491572),(225,846777896962129972),(227,1010196854899879905402200621122),(228,5645266682692395049012),(229,3800421132487614603286),(230,855785096552431766),(234,9076653869361651695668),(235,12986944728737727979552),(236,106115288719412),(237,101717107875892),(238,101717107744820),(239,136901614297140),(240,1121512867729973332),(241,4685909879623765975069),(244,1026900988382969941),(245,101716168220724),(246,136901614051380),(247,139100906020916),(248,4686035998006323879967),(249,136903425425461),(251,7084382990302365024309),(252,139102448779348),(255,139100905775156),(256,96718751479049958212427805),(262,139103590449316),(267,1139547059529613432),(268,12618144960200965808201),(269,851275997957562420),(270,846777897297674292),(272,1121499673590530100),(275,8449437548707335872564),(276,1148518520964980788),(277,1139514621251829812),(278,1135044007711178792),(281,1000352269719158940293994381341),(284,614075085788296564800222068788),(288,127008962355252),(290,860288146155643045),(291,1022420481855488052),(292,1860056472474886199),(293,860288145685758111),(296,1139533865390080096),(298,702645111263600673),(302,11806488200064943972400),(307,69521167687169556727668870),(308,1139537157682937943),(309,887298196832829572),(311,950348591616016516),(312,124804368744580),(313,9076667383459068690484),(315,11806488200064071442464),(317,1139516820879081524),(322,136353669947512),(323,84121632800820),(324,1026937276964839556),(330,127007486189734),(334,9335092958719869878472),(335,127008023109798),(336,138551350698048),(337,138555176706172),(338,1035945575865450695),(340,1035941177416278150),(343,5111783781967674704429161278636185),(344,69219010019235597269631028),(345,125352446558295),(354,1022439175633936537),(355,15053020595190753755202),(357,923326993851793540),(358,1112492474402897972),(359,932334193106534532),(361,986377388634980484),(363,34897276695311305196193266727534132517329560764448),(368,9187491959239500570760),(369,16644735101),(372,136903627317300),(373,1071983720276877513),(374,824242854582845526),(376,1013428127954034847),(378,136353670217758),(381,1031448572971753524),(388,136903760986196),(390,702645114888028213),(391,127008962617545),(393,9076784491345179041942),(396,4685968447312595968073),(400,138548733771828),(401,9335088446873300566118),(402,9076653868809882615860),(406,954843394345042045),(410,8486457129394494054484),(415,8523368657784918974599),(416,999917878962077846),(430,116561118437440),(433,1121531561441304760),(436,68009493773203469805756551),(442,136353670496320),(443,123159530176599),(444,69219231389185426411004063),(445,999917329071923353),(448,4685909893919564873760),(460,1139540462795194525),(467,1135030266232471708),(469,8523224525002509566087),(472,122408425186410819356295234),(478,712789),(479,1720444882482896927),(484,38387195094810625283792928),(488,4685909894467776938015),(492,138552828133500),(502,16913301557),(508,855785096552194183),(509,14295474228),(511,16912425012),(513,954848891298914397),(517,123159530381408),(518,113949781466451338357882935),(520,1581177),(523,1139537163924217958),(528,136903426236500),(532,136902083084341),(536,16979787896),(542,16710893621),(546,1139528367697264668),(549,136904500314208),(555,15302557821),(607,1842008532686258180),(609,229254349103172),(611,314467903397401870129397424169),(614,37781330187413863065190431),(620,3416373),(621,7969961830873688367239),(623,210560637919270),(630,1589806406750928928),(631,3547457),(636,15238595941778422620192),(637,14942340130748496445506),(639,954843394345042004),(641,136903627808952),(642,3579091739247999451158),(645,1491011),(650,3514721),(651,9076816018191838306482),(653,3383655),(654,3481959),(656,1134987379439861884),(667,1116972980930379896),(694,67),(695,83572682702980),(723,711649014467035166),(735,1040449724912705683),(739,1031448573710500004),(740,1008886589873487968),(749,1117012568181407864),(752,1121518367436087446),(780,7933036810931807658129),(795,15302557817),(808,14093884482798926438455),(812,4361173682034490242070852326752391),(854,74356059178275094828253334),(862,1720444883153903647),(863,3383639),(865,3383607),(866,136354743648309),(868,3383679),(872,1067469668241670228),(873,119305065365576),(875,3579091739247999762464),(876,38387453493361538668937248),(879,139103590695108),(883,4685896368825487982624),(885,1720444882952658999),(887,84118277095452),(889,900804043751358516),(890,1116976828281159732),(895,7933005284632488460420),(897,12987079838376621506589),(898,59848580340445931772117127),(905,15302066301),(906,136903425769556),(907,1121512867863625780),(908,16711352446),(909,136901613240372),(911,1396185707835744294),(912,136903425425472),(914,4685765761687045324832),(916,119311306784854),(919,16711352444),(923,572008833883758630),(925,1540300898059345990),(930,14228324405),(931,14228324477),(936,139654687867004),(937,16711139452),(938,139103590695076),(940,138555175731253),(944,138550679355445),(946,16710631477),(947,138553766936629),(952,614085362838499057492575682680),(953,136903425753172),(956,609126650177158998776142250116),(961,7969822193993922060423),(964,16913170553),(967,1040457422434017446),(970,6494006103054195196039),(972,116558702772359),(974,9298194926832661831741),(975,13208337187766832390185),(977,9150589481488032718968),(990,140204376555640),(994,1139540462862303419),(996,138553767657556),(997,138553766740053),(999,12987070831177568526368),(1004,69823657410009289765077124),(1005,136903559970902),(1008,4990042280206309504225034221305990),(1009,7969822189595405721735),(1011,129757876101284),(1013,9076770979996407218326),(1019,990910679573217413),(1024,136903627563161),(1029,9335178530960543547549),(1031,9076770979996205965462),(1032,138555109081173),(1035,9076798002144061571207),(1036,1121518367436087431),(1045,11806353092076257116189),(1059,9335169515514951745656),(1062,1396172513494884393),(1065,1860043277261791305),(1066,12987079838376688615455),(1067,1445712111543705673),(1069,13909417045358889328681),(1070,38387859353261304466300969),(1071,139103724937380),(1073,1697914241036107814),(1085,135805055565988),(1088,1108012517094187174),(1089,136354542354552),(1090,1112515016270610596),(1091,16711352384),(1093,138553498271829),(1094,136354743648341),(1096,125907840344228),(1099,1035927981732978822),(1100,1031444175731146949),(1111,75263602088697212062343304),(1115,136354744402004),(1116,12986944719391476154397),(1120,11806208965891655467037),(1122,15237582618668124790857),(1124,16979787840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713732,get4 s2713732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2020bfc2550aed 0x3a42d3418181b2 0x4e046807d0026 0x8a40ee81110112) (w 0x1960d7806502aa 0xdac03880e905e9 0x424038411186c2 0x33c0e9804108e6)) (q (w 0x244009809d0f06 0x77407381af0222 0x155c22e854e8027 0x24403880f3013b) (w 0x10401581d308e6 0x77400980b1035e 0x117410b88108083 0x120c1478862819f))) (q (q (w 0x1bd433d83350de6 0x1c1409880cf0cea 0x3cc04e805d0072 0x104170809100e2) (w 0xeac1b48103054a 0x77407381af00c6 0x4c05882590016 0x12dc22e85da8027)) (q (w 0xa1c16582cf05a6 0x4c005808d00fa 0x169a009c08904b2 0x2ac04685c901e2) (w 0xe600980b1016a 0x10633b82510185 0x8740d3817d0cb1 0x92c22c83210456)))) (q (q (q (w 0x26c1ad81d50d2e 0x5b43f1804108fe 0x3cc2a8809100fa 0x6bc2da80890b36) (w 0x96400581dd01ce 0xe604680390026 0x16841ad83bd0b31 0x3940b687e3024a)) (q (w 0x22403e86ef02ea 0x3dc046801303ba 0x3c40b240398072 0x4e009803901d2) (w 0x20c2ba403982b6 0x18e07c85768083 0x3f43ca812d0441 0x20410d822700b2))) (q (q (w 0x74c0c6824b0126 0x2c2c084730322 0x3640738259035e 0x18c2a1814f0072) (w 0x3040c040598026 0x166009814f00b2 0xe402c84b70b01 0x49c31b40398026)) (q (w 0x11640cf822b043a 0xbc40c681d50496 0x2c020847f018a 0xe40bf80ed04b2) (w 0x12dc0bf400b8026 0x4c01c800b0b02 0x2c0ef804a8017 0x7c03c40398026))))) (q (q (q (q (w 0x9640328039033e 0x2c0ef80130b02 0xeec03384828017 0x7e11f83d08027) (w 0x9aa01cc1e909fd 0x9c436f4041822a 0x244290816b0082 0xd6407040598ade)) (q (w 0x19624580a880c7 0x43a033c4170645 0x1f3c014407186b2 0x26e10881c88103) (w 0x9204ec1f50049 0x47c01240a9834a 0x2d60d080248157 0x92028c0510049))) (q (q (w 0x134012405580aa 0x10e0218024809b 0x92061c1e50049 0x4e401240cf83b6) (w 0x38609d802481b3 0x92072c13d0049 0x50401240e78286 0x3b609f802481d3)) (q (w 0x92079c1eb0049 0x574012406980d2 0x40e0b1802481fb 0x532012c15f0049) (w 0x5440fb410982a2 0x1b7c02c8038821f 0xe6290804104e2 0x3441f4405988b2)))) (q (q (q (w 0x47e23280388223 0x11c41ad809d0909 0xd6402a82be813b 0xb2c157832c824b) (w 0xb4c246804104de 0x16429b84b7022a 0x1062b780398072 0x16625c84af0c8d)) (q (w 0x4b600d84b90c81 0x2a605480b502e1 0x3ba09cc0550581 0x11fc18d87eb101e) (w 0x1f843f540ef8172 0xb240c382a88277 0x2f422083e6827b 0x5062578698827f))) (q (q (w 0x50e3bc84db0081 0x1faa09dc31b0275 0x6c18d8159005a 0x11940a0402d88e2) (w 0x48a0a0c3770122 0x40a0a6c0bd112e 0x40e0e681d3048a 0x50434b83330031)) (q (w 0x40e08181228033 0x5060e7817901f9 0xac0b880ab0179 0x39444040ab81c2) (w 0xd620a803481cb 0x3f20a7c0d107d5 0x1c02040ab8156 0x47a003c011001a)))))) (q (q (q (q (q (w 0x360da8047009a 0x33c07680c7036d 0x6600c86868023 0x2f208fc4a30f11) (w 0x3dc0bd4151816a 0x48c01b814c82ab 0x6600c8576806f 0x154092827f01ad)) (q (w 0x35e3c780e70532 0x39e1f080d10b8d 0xc92092c1b10a2d 0x4d40b341598172) (w 0x117c25183fe826b 0x96068802482b7 0x157a01cc08f0071 0x1b62047c0b9018a))) (q (q (w 0x3161dc8303084a 0x1b120aec4510921 0x22c2c0415f8012 0x596235868102c7) (w 0xccc3944167895e 0x1e8c14086c482d7 0x6e408c875482db 0x13a423484d90d3e)) (q (w 0x1dc4224862f0402 0x1fc020816d102e 0x78c2db831b041e 0x5ac3fb83310b02) (w 0x168425186b70636 0xcfc020416b8d02 0x5aa0bac31b00fe 0x59c1bf85a10712)))) (q (q (q (w 0x1ac1004167895e 0x59c0c9406b841e 0x5c40d981d082cf 0xde20b5c1150496) (w 0x11943de417b879e 0x1194397816682fb 0x60404587728303 0x4ea0c0c16708ca)) (q (w 0x1fdc0048187061a 0x1a0c350831b069e 0x4ee238801b095e 0x6240bd811b0a05) (w 0x12bc34186a10352 0xdfc23481150276 0x11ac0b384650302 0x64a09dc43d0237))) (q (q (w 0x60634b81678966 0x1d6408dc13b0236 0x46c057413b895e 0x46e2358120815f) (w 0x2be09d80af0325 0x1912090c15f00bd 0xc4c003401d803a 0x5c608a81708277)) (q (w 0x8aa0c1c1150435 0x4543ec4187822a 0x66608a824a832f 0x5e203bc11500ed) (w 0x45403d4179822a 0x68608a86fe80f7 0x2a20a1c1150285 0x45405540a9822a))))) (q (q (q (q (w 0x45608a81408157 0x21520a0c7f702e9 0x90c42684e10a2a 0xc6c423814082eb) (w 0x1d520a0c3330e52 0x6e41d68119058a 0x80427484d900d6 0x1adc234869f041e)) (q (w 0x1ad42d085810946 0x60400e805f08ca 0x78c0b685b68233 0x128c0a486b70662) (w 0x1ca418d85a1003a 0x1ca440781930666 0x11fc05c831b0666 0x18bc2c0826706f6))) (q (q (w 0x46602f86970232 0x1a04098829f0281 0x160435b846b0e4a 0x3dc08c820f0946) (w 0x64c00e85a10d2e 0x1fac17b81408293 0x11ac340835106f6 0x18bc05c811908f6)) (q (w 0x59c0c985810292 0x17c0b1805f02be 0xc2c149813880bf 0x4cc26640b986b2) (w 0x6241d0813c8233 0x7843144139800e 0x5061078200827b 0x1a9a08cc0f10231)))) (q (q (q (w 0x1d42b7414988ca 0x3f401f80bc80eb 0x57e25c805e807f 0x57e0af842900bd) (w 0x8b208dc4af0235 0x1d1428184af08ca 0x203c0bd813882c7 0x23c2f087eb0626)) (q (w 0x43c2c181f10abe 0xc6c1a78503095e 0x15dc12c84710036 0x58c2c28745096e) (w 0x43c25783ec821f 0x17c254815f00be 0x242578766821f 0x17c087811b08ca))) (q (q (w 0x22bc06e80ee821f 0x1ac2d140dd83ce 0x37423286b90c62 0xb41d6808b095e) (w 0x1d941ad801b0bc2 0x5d2016c11b0166 0x37623285b901e2 0x3742d581f10c61)) (q (w 0x4642dd40dd8292 0x37435486b90c66 0x1d9400d84af1002 0x12a421e802d013a) (w 0xc5c03d8618805b 0x6740a085590b46 0x4cc38f86c309ce 0x6c23286a70d72))))))) (q (q (q (q (q (q (w 0x2743b2802d095e 0x4dc25788010ec2 0x17c08784a9095e 0xef4340402d815e) (w 0x1ae1da806a80bf 0x1ee07c84ed0041 0x168435a808b042d 0x74016868f00d6)) (q (w 0x27623285810d6e 0x2be1da88571055 0x3a40e9800d0205 0xe2006c0c308fa) (w 0x1b402e803980fe 0x155c18080ff00a2 0x98401083db032a 0xed442984e70a22))) (q (q (w 0xe2010c6710d6e 0x8411881cd01da 0x1a04058800d0d4a 0x83c0f183bd0b6e) (w 0x1a3c35b801d01ee 0x27431780c3005a 0x5942d0400d8b02 0x19c2006c00d0043)) (q (w 0x1adc016868f118a 0x1c0c0b782c68073 0x139c288814b1172 0x5bc08e405181ee) (w 0x3dc1da88b90e06 0x1cea02ec0510d92 0x14941da8107051a 0x13bc35f86c90296)))) (q (q (q (w 0x14401c805d0a32 0x19c4006865b0d56 0x1a3c35b801d01ee 0x5f40908021005a) (w 0x3dc1c786d6801b 0x360068180803b 0x15d2010c4b90c85 0x4f42b9403981ea)) (q (w 0x3401680c880a3 0x119402c800c80bb 0x1761de805c80b3 0x3409b84af0019) (w 0x22c03585a280db 0x1d4c2c182a30c62 0x34257802d0072 0x340f9805908ca))) (q (q (w 0x15c40048578801b 0x16625b8018805b 0x117c02e800d00d9 0xec40eb84fa801b) (w 0x17607b88b90e06 0x11fc05f81b50d59 0x1b6080811680d7 0x1fe33480290ccd)) (q (w 0x71a045c11f0d09 0x5dc342409d8716 0x18c09d40b1823e 0x95a031c3590166) (w 0x74c0e88489028a 0xa2205fc15d0922 0x1bc17e807105d6 0x2dc0dd81970336))))) (q (q (q (q (w 0xa6423d83590006 0x1be00680908007 0x202a038c40f10b9 0x492061c00d03fe) (w 0x44444c8171001a 0xf84120810101ca 0x160a064c00d08f6 0x4d413140dd80de)) (q (w 0x8ec0bf805d0402 0x13bc28d85151192 0x14c4294852f0aba 0x15ec22784830186) (w 0x3243aa85770146 0x15b406884b3082a 0x15c40ad85850afa 0x3400085750012))) (q (q (w 0x182051c06f01ba 0x15d405185690022 0x3406e800100de 0x38402180248023) (w 0x252012c00d016a 0x9c036404380de 0x9e006841508f6 0x9c2bd80711191)) (q (w 0x15a013c15b0b0a 0xfec2ae805d1182 0x12d42b5800b04ee 0x56c2c2857d0ada) (w 0x14bc28a853109de 0x9c2b4840f0906 0x4402180dd001a 0x12cc2bb401180de)))) (q (q (q (w 0x4606e806f0022 0x372013c00d07f5 0x460378011002e 0x5e00680690909) (w 0x10c2021c34f08e2 0x4606e801100de 0x1ada02bc06f0b01 0x21ec1b140618f7a)) (q (w 0x3403480d104fa 0x34085857480db 0x44037804a812b 0x85407b83c88147) (w 0x32600680988187 0x922042c00d0109 0xac02040dd8846 0xae05e80fd0132))) (q (q (w 0x3f4091817907f1 0x38600680ed019e 0x34404280cb0055 0x206403a402b801a) (w 0x126435e83ad0abe 0x8ec09984df08e2 0x140c174871b0af6 0x15aa03ac00d0036)) (q (w 0x28c00684b905d2 0xba403a85768197 0x28c02180c9096e 0x1612021c0cb001a) (w 0x10c00684a905d2 0x120419383090072 0x110401f40398146 0x11241f383fb02d2)))))) (q (q (q (q (q (w 0x3440348017059a 0x28c00d8011091a 0x940c14017801a 0x2bc03d855d0a86) (w 0x214020823b076a 0x34415882070132 0x15c400d857b00d2 0xccc00c806f00da)) (q (w 0x1c6400680a306be 0x5c03780390ad2 0x165200bc0a304b2 0x802012c4c70186) (w 0x9c012859f0f3a 0x1234328854109de 0x2419980590036 0xe400880a3002e))) (q (q (w 0x12a40488584802f 0x5c012c00d0146 0x340488568802f 0xac2b54017802e) (w 0x34051806f00d2 0x55c00a82b48057 0x5627a84d1007a 0x864284851d0f3d)) (q (w 0x2741eb8305058e 0x10942888015097e 0xa3c1da831910a6 0x28405284090266) (w 0xcc01581cb004a 0xe428580110012 0x28c00b812d0042 0xccc02c80a28013)))) (q (q (q (w 0x1882004c0390012 0x5c00480a30972 0x741fd855c8013 0x15ec2c2828f076a) (w 0xc9c1f18309005a 0x12a4037801b0022 0x3400480a30092 0x46051806f110e)) (q (w 0x77c25b85030031 0x3400880090146 0x24079804e8013 0x1f40274011801a) (w 0x8c05a80ab0082 0x53c123818703de 0x34400484150eaa 0x1940864015801a))) (q (q (w 0x1c02280a90f06 0xdc05e8123029a 0x2e406b80551122 0xd64006808901a2) (w 0x37c3c480ea800f 0x171c2298345019a 0x6c40e1817903f6 0x48c01b80a9005e)) (q (w 0x39c02380b7017a 0xe9c00380d1110a 0x241ea82590112 0x1340a64017801a) (w 0x5c09540218082 0xe9c00380e70042 0x344004808900fa 0x12c00683d504b2))))) (q (q (q (q (w 0x2540088015033e 0x47c1424007801a 0x4400a819f000e 0x102003c00d0012) (w 0x16fc17d80630006 0x341f0847b061e 0x5600487888007 0x1a1433380710cf5)) (q (w 0x67c00a8284802f 0x16c2011c00d0012 0xeb41dd83410166 0x4cc07d828b0e6e) (w 0x1a1433d823b080e 0xd64004802588ba 0x2404b83d50006 0xd406e85288057))) (q (q (w 0x1a1433380170316 0x8ca016c00d0012 0x5c2017c0f700ba 0x10bc0de80338f8a) (w 0xa7401a885f0482 0xde00684150012 0xac04b845d0059 0x1f40d0402b8012)) (q (w 0x9fc0568345005b 0x1d54106844908a6 0x6fc01cc00d06b2 0x34044403d801a) (w 0x144c13a84c2807f 0xe24119802f09f6 0x21c11d80f70702 0xfc2d080f7018a)))) (q (q (q (w 0x24340823b0d56 0x1a94017c6710266 0x18bc35b803d006e 0x1c28580230056) (w 0x1a04231819e8047 0x8c08f84a30057 0x92011c00d0012 0x2408f800306b2)) (q (w 0x96004809707aa 0x1f9c00bc45d002d 0xde004811f082a 0xca00bc11f002d) (w 0xd4019c42f030e 0xdc0938017053a 0x940048015082a 0x5e0048097001a))) (q (q (w 0xb02012c0090509 0x4340298317005a 0xd6412c83d501b6 0x3542ab402d801a) (w 0xfc01685b701fe 0x8ec35281050266 0xe435b80030252 0xf54012819f0946)) (q (w 0x5c0154003801a 0x960068009000e 0xae251802f0d6d 0xa7401a82410065) (w 0x9420a802b0d4a 0x8c00b862f0006 0x34003850b0012 0x240278009014e)))))))) (q (q (q (q (q (q (w 0x24071835c8007 0x1e0048079001a 0x38c32240178006 0xc00b80238b02) (w 0x5440c34003801a 0x1d540108247008e 0x34068807d10be 0x4600480110f12)) (q (w 0x120c42d840d04d1 0x81c1cc40178476 0x63c07b825d088a 0x150414a86e709de) (w 0x1cdc375813102a6 0x5c2038269061e 0xf6420a823b076a 0x86004833308b2))) (q (q (w 0x8403f840f002d 0xccc004845907b2 0x440588009012e 0x20c00180090666) (w 0x2402f40118006 0x1c001c0110006 0xe00680030046 0x1e00684af033d)) (q (w 0x15409f40118006 0x1bba00bc00d01a2 0x1a1422480170186 0x1c5c36984a9090a) (w 0x34c39080510ae6 0x3415684810012 0x5e008800308c6 0xed4044801d0b2d)))) (q (q (q (w 0x1c843338685051e 0x42c240800901a6 0x118c00684a905d2 0x1d1c0018011002e) (w 0x762001c0110012 0x340d74011801a 0x760068126802f 0x5ca010c00d0251)) (q (w 0x3410e4023801a 0xae0068190804b 0x8e2016c00d030d 0x340c6402f801a) (w 0xd600682728067 0x89a01bc00d04f5 0x340494039801a 0x10e006808c807b))) (q (q (w 0x12022c00d00ed 0x340db4005801a 0x126006819e808f 0xc2025c00d050d) (w 0x340ee4031801a 0x13e00681de809b 0x1a2028c00d03d9 0x340684053801a)) (q (w 0x2e006800a80ab 0x44a02cc00d019d 0x34039405d801a 0x196006807c80c7) (w 0x102a006c00d02b1 0x222a034c0030012 0x240018677095e 0xe00180690d2e))))) (q (q (q (q (w 0x12dc25980150d69 0x2417140158006 0xe00a8003096e 0x5600484b307b1) (w 0x1a02034c12f0d69 0x384025406d8116 0x18c02a80090ae6 0x11fc08a404b8006)) (q (w 0x3640258029012a 0x15400b8049005a 0x118c001806300b2 0xdfc00f404b8096) (w 0x740b585b1017e 0x174020802d004a 0x10c02682ed00ca 0x11fc199800b04b2))) (q (q (w 0x2433b86850006 0x12cc00484a30ae6 0x2434183e30da2 0x7c2468788803f) (w 0x2421080090d02 0x10e22e801f8006 0x740cc81850b6d 0x16840168389004a)) (q (w 0x13401f800d00ba 0x1a5c001801f08fe 0x3602186b50b02 0x36006804300c1) (w 0x3600680431105 0x360068463003d 0x16142bb83870309 0x3400f84a91002)))) (q (q (q (w 0x3425780490006 0x1e6401c8198803b 0x200400180090abe 0xac02380330212) (w 0x12c002801d011e 0xc006804f08fe 0x42401c8798803b 0x7200fc0330332)) (q (w 0x4a006c00d096e 0x85c33e806d080e 0x241ec802900ce 0x2542b6804b000a) (w 0x4e00680190006 0x14540408459028d 0x2c00483bf0a7e 0x640018095076e))) (q (q (w 0xef40364019801a 0x25400480130032 0xef42104013801a 0x3404a80090026) (w 0x3400a40138006 0x26c01d40138026 0x2c004857300da 0xef4001800d012a)) (q (w 0x4e00680950026 0x108400683bd0129 0x4e00980030012 0x29a00ac0090e29) (w 0x74a00cc00d0012 0x5c004802b003e 0x13c239804b000a 0x118c3ed401d8006)))))) (q (q (q (q (q (w 0x3400486750032 0x13e40aa82d6801b 0x23040fc86c9076a 0x14bc277851504ee) (w 0x165c24185310a52 0x19f4006800b007e 0x1433d804b080e 0x1b43c480030012)) (q (w 0xc00481470ae6 0x16006805b0ada 0xed401e84030a09 0x30405d86770082) (w 0x743b984b7013e 0x2409e80150b62 0x34009800b038a 0x341de8003000a))) (q (q (w 0x8401b800e800b 0x11fc01a80c70082 0x114008803100d6 0x2431d86750d02) (w 0x2e0028003002e 0x31c01780231021 0x114008847f006a 0xc22e86450d1e)) (q (w 0xdd2001c00b000a 0x17c20880050012 0xa82001c0090006 0xc004863b095e) (w 0xe00184b9000a 0x16001806f02c1 0x22da004c45b0d01 0x1174002c003000a)))) (q (q (q (w 0x160018005111a 0x1f2a005c0030f91 0x140c00584670006 0x1f6a005c00500a6) (w 0x36001868908c2 0x1425780050016 0x157406185688017 0x3e2b580490af6)) (q (w 0x46027801b00a2 0x11c400b80c90285 0x44037800f069e 0x14042800b0036) (w 0x12e40028027095e 0x115c024400b800a 0x2c0028003095e 0x2c22580048017))) (q (q (w 0x2e002800d0006 0x3600182b30d3d 0xa4004800100ad 0x1184005800d0092) (w 0x6003800b001a 0x403780030e25 0x1c0018456800f 0x12cc35040018002)) (q (w 0x1e22c80030002 0x1c34f84b70001 0x2622d80078006 0x241ea84b300d1) (w 0x600384610002 0x118400087510009 0x12a400180010d46 0xa))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h74 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713732 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1490 85),(R Z2645 u116 116),Z4032⟩,⟨(R u74 Z491 74),Z1755,Z3052,Z4121⟩,⟨Z809,Z2011,Z3689,Z809⟩,⟨(R u21 Z1131 21),Z2330,(R Z3937 u12 12),(R u21 Z1131 21)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1537,Z2798,Z4050⟩,⟨Z528,Z1809,(R u128 Z3291 128),Z4146⟩,⟨Z922,(R u121 Z2102 121),Z3823,Z922⟩,⟨(R u120 Z1215 120),Z2373,Z3958,(R u120 Z1215 120)⟩⟩,⟨⟨Z172,Z1569,(R u128 (R u120 Z2900 120) 128),Z4072⟩,⟨Z555,(R Z1869 u116 116),Z3328,Z555⟩,⟨Z971,Z2218,Z3886,Z971⟩,⟨(R u74 Z1331 74),Z2409,Z3984,(R u74 Z1331 74)⟩⟩,⟨⟨Z335,(R Z1630 u64 64),(R u58 (R u57 Z2951 57) 58),Z4100⟩,⟨Z772,(R u101 Z1936 101),Z3578,Z772⟩,⟨(R Z1039 u116 116),Z2262,(R Z3920 u12 12),(R Z1039 u116 116)⟩,⟨Z1425,(R u121 Z2516 121),Z4003,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1501,Z2657,Z4036⟩,⟨(R u74 Z497 74),Z1763,(R u121 Z3138 121),Z4125⟩,⟨Z821,(R Z2034 u56 56),Z3721,Z821⟩,⟨(R u85 Z1156 85),Z2342,Z3942,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1544,(R Z2829 u56 56),Z4054⟩,⟨Z539,Z1814,(R u128 (R u120 Z3295 120) 128),Z4153⟩,⟨Z929,(R (R (R Z2139 u10 10) u41 41) u44 44),Z3858,Z929⟩,⟨Z1225,Z2379,Z3964,Z1225⟩⟩,⟨⟨Z176,Z1585,(R u121 Z2936 121),Z4078⟩,⟨Z559,(R u101 Z1889 101),Z3339,Z559⟩,⟨Z982,Z2222,Z3899,Z982⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2420,Z3988,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z401,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2955 57) 58),Z4104⟩,⟨Z780,(R u101 Z1941 101),Z3615,Z780⟩,⟨(R u85 Z1060 85),Z2267,(R Z3924 u12 12),(R u85 Z1060 85)⟩,⟨Z1432,(R (R Z2591 u116 116) u122 122),Z4013,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1513,(R u37 (R u21 Z2716 21) 37),Z4040⟩,⟨(R u74 Z501 74),Z1788,(R Z3209 u122 122),Z4131⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2049 120),Z3758,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1168 85),Z2354,Z3946,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1553,Z2849,Z4063⟩,⟨Z544,Z1825,(R u128 Z3303 128),Z4160⟩,⟨Z936,(R Z2164 u122 122),Z3864,Z936⟩,⟨(R u121 Z1268 121),Z2385,Z3970,(R u121 Z1268 121)⟩⟩,⟨⟨Z184,Z1597,(R u121 Z2941 121),Z4083⟩,⟨Z647,(R u101 Z1895 101),Z3508,Z647⟩,⟨Z989,Z2253,Z3909,Z989⟩,⟨Z1390,Z2429,Z3995,Z1390⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R u101 (R u65 Z1704 65) 101),(R u121 Z3028 121),Z4111⟩,⟨Z787,(R u37 Z1970 37),Z3620,Z787⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2304 101),(R Z3928 u12 12),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1437,(R (R Z2615 u49 49) u59 59),Z4017,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1530,(R u120 Z2792 120),Z4045⟩,⟨(R u74 Z505 74),Z1799,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4139⟩,⟨Z883,(R u120 Z2057 120),Z3764,Z883⟩,⟨Z1193,Z2365,Z3951,Z1193⟩⟩,⟨⟨Z139,Z1559,(R u128 (R u120 Z2887 120) 128),Z4067⟩,⟨Z548,Z1845,(R u128 (R u120 Z3308 120) 128),Z4167⟩,⟨Z967,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3880,Z967⟩,⟨(R (R (R Z1309 u10 10) u25 25) u28 28),Z2390,Z3979,(R (R (R Z1309 u10 10) u25 25) u28 28)⟩⟩,⟨⟨Z287,Z1606,(R u58 (R u57 Z2947 57) 58),Z4088⟩,⟨Z671,(R u37 Z1910 37),Z3564,Z671⟩,⟨(R Z1015 u28 28),Z2258,Z3916,(R Z1015 u28 28)⟩,⟨Z1421,(R (R Z2458 u44 44) u64 64),Z3999,Z1421⟩⟩,⟨⟨(R u65 Z450 65),Z1750,(R u121 Z3038 121),Z4116⟩,⟨Z797,(R u101 Z1996 101),Z3661,Z797⟩,⟨(R u85 Z1104 85),(R u101 Z2317 101),(R Z3932 u12 12),(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R Z2641 u116 116),Z4023,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1493 85),Z2649,Z4033⟩,⟨(R u74 Z492 74),Z1757,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4122⟩,⟨Z810,Z2016,Z3708,Z810⟩,⟨(R u21 Z1133 21),Z2332,(R Z3938 u12 12),(R u21 Z1133 21)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1539,Z2806,Z4051⟩,⟨Z531,Z1811,(R u128 (R u120 Z3292 120) 128),Z4147⟩,⟨Z924,(R u121 Z2106 121),Z3824,Z924⟩,⟨Z1220,Z2374,Z3959,Z1220⟩⟩,⟨⟨Z173,Z1572,(R u128 (R u120 Z2905 120) 128),Z4073⟩,⟨Z556,(R Z1870 u116 116),Z3331,Z556⟩,⟨Z972,Z2219,(R Z3895 u12 12),Z972⟩,⟨(R Z1336 u122 122),Z2413,Z3985,(R Z1336 u122 122)⟩⟩,⟨⟨Z344,(R (R Z1631 u28 28) u64 64),(R u58 (R u57 Z2952 57) 58),Z4101⟩,⟨Z773,(R u101 Z1937 101),Z3579,Z773⟩,⟨(R Z1040 u116 116),Z2263,(R Z3921 u12 12),(R Z1040 u116 116)⟩,⟨Z1426,Z2541,Z4008,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1503,Z2661,Z4037⟩,⟨(R u74 Z498 74),Z1765,(R u121 Z3150 121),Z4126⟩,⟨Z824,(R u120 Z2043 120),Z3722,Z824⟩,⟨(R u85 Z1157 85),Z2343,Z3943,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1545,(R u120 Z2837 120),Z4056⟩,⟨Z541,Z1817,(R u128 Z3296 128),Z4156⟩,⟨Z930,(R u74 Z2156 74),Z3860,Z930⟩,⟨(R u120 Z1226 120),Z2381,Z3965,(R u120 Z1226 120)⟩⟩,⟨⟨Z177,Z1591,(R u121 Z2937 121),Z4080⟩,⟨(R u74 Z603 74),(R u101 Z1890 101),Z3341,(R u74 Z603 74)⟩,⟨Z983,Z2250,Z3901,Z983⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2421,Z3992,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2956 57) 58),Z4106⟩,⟨Z781,Z1957,Z3616,Z781⟩,⟨(R u85 Z1061 85),Z2268,(R Z3925 u12 12),(R u85 Z1061 85)⟩,⟨Z1434,(R (R Z2593 u116 116) u122 122),Z4014,Z1434⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1514,(R u101 (R u85 Z2742 85) 101),Z4041⟩,⟨(R u74 Z502 74),Z1796,Z3211,Z4132⟩,⟨(R u85 (R u65 Z868 65) 85),Z2050,Z3759,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),Z2356,Z3948,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1554,Z2850,Z4064⟩,⟨Z545,(R Z1839 u44 44),(R u128 (R u120 Z3304 120) 128),Z4161⟩,⟨Z945,Z2170,Z3866,Z945⟩,⟨(R u121 Z1274 121),Z2387,Z3971,(R u121 Z1274 121)⟩⟩,⟨⟨Z185,Z1598,(R u121 Z2942 121),Z4084⟩,⟨Z660,(R u101 Z1898 101),Z3515,Z660⟩,⟨Z996,Z2254,Z3910,Z996⟩,⟨Z1391,Z2432,Z3996,Z1391⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1712,(R u121 Z3029 121),Z4113⟩,⟨Z791,(R u101 Z1985 101),Z3649,Z791⟩,⟨(R u21 Z1078 21),(R u101 Z2311 101),(R Z3929 u12 12),(R u21 Z1078 21)⟩,⟨Z1439,(R (R Z2616 u49 49) u59 59),Z4018,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1532,(R u120 Z2794 120),Z4047⟩,⟨(R u74 Z506 74),Z1800,(R (R Z3236 u59 59) u64 64),Z4140⟩,⟨Z894,(R u121 Z2093 121),Z3784,Z894⟩,⟨Z1196,Z2366,Z3952,Z1196⟩⟩,⟨⟨Z141,Z1560,(R u128 (R u120 Z2893 120) 128),Z4068⟩,⟨Z550,(R Z1865 u116 116),(R u128 (R u120 Z3310 120) 128),Z550⟩,⟨Z968,Z2213,Z3881,Z968⟩,⟨Z1319,Z2392,Z3980,Z1319⟩⟩,⟨⟨Z288,Z1614,(R u58 (R u57 Z2948 57) 58),Z4097⟩,⟨Z724,(R u101 Z1932 101),Z3570,Z724⟩,⟨Z1029,Z2259,Z3917,Z1029⟩,⟨Z1422,(R (R Z2460 u44 44) u64 64),Z4000,Z1422⟩⟩,⟨⟨(R u74 Z486 74),Z1751,(R u121 Z3039 121),Z4117⟩,⟨Z804,(R u101 Z1997 101),Z3666,Z804⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),(R Z3933 u12 12),(R u85 Z1107 85)⟩,⟨(R u85 Z1481 85),(R Z2642 u116 116),Z4024,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1496,Z2655,Z4034⟩,⟨(R u74 Z495 74),Z1758,(R (R Z3102 u116 116) u122 122),Z4123⟩,⟨Z814,Z2022,Z3716,Z814⟩,⟨(R u21 Z1142 21),Z2333,(R Z3939 u12 12),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1541,Z2823,Z4052⟩,⟨Z532,Z1812,(R u128 Z3293 128),Z4151⟩,⟨Z925,Z2112,Z3825,Z925⟩,⟨(R u120 Z1221 120),Z2375,Z3960,(R u120 Z1221 120)⟩⟩,⟨⟨Z174,Z1580,(R u120 (R Z2908 u116 116) 120),Z4076⟩,⟨Z557,(R u37 Z1879 37),Z3333,Z557⟩,⟨Z979,Z2220,Z3896,Z979⟩,⟨Z1341,Z2415,Z3986,Z1341⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z1632 u28 28) u64 64),(R u58 (R u57 Z2953 57) 58),Z4102⟩,⟨Z775,(R u101 Z1938 101),Z3613,Z775⟩,⟨(R Z1041 u116 116),Z2264,(R Z3922 u12 12),(R Z1041 u116 116)⟩,⟨Z1428,(R (R Z2588 u116 116) u122 122),Z4011,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1511,Z2662,Z4038⟩,⟨(R u74 Z499 74),Z1770,Z3158,Z4128⟩,⟨Z827,Z2044,Z3746,Z827⟩,⟨(R u85 Z1166 85),Z2344,Z3944,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1546,(R u120 Z2838 120),Z4057⟩,⟨Z542,Z1818,(R u128 (R u120 Z3299 120) 128),Z4157⟩,⟨Z932,(R u74 Z2158 74),Z3861,Z932⟩,⟨(R u120 Z1227 120),Z2382,Z3968,(R u120 Z1227 120)⟩⟩,⟨⟨Z181,Z1592,(R u121 Z2938 121),Z4081⟩,⟨(R u74 Z604 74),(R u101 Z1891 101),Z3424,(R u74 Z604 74)⟩,⟨Z985,Z2251,Z3905,Z985⟩,⟨Z1388,Z2425,Z3993,Z1388⟩⟩,⟨⟨Z404,(R u101 (R u65 Z1698 65) 101),(R u121 Z3026 121),Z4107⟩,⟨Z785,(R u37 Z1959 37),Z3618,Z785⟩,⟨(R u85 Z1066 85),Z2269,(R Z3926 u12 12),(R u85 Z1066 85)⟩,⟨Z1435,Z2594,Z4015,Z1435⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1516,(R u120 Z2790 120),Z4042⟩,⟨(R u74 Z503 74),Z1797,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4133⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2054 120),Z3762,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1182,Z2361,Z3949,Z1182⟩⟩,⟨⟨(R u65 Z129 65),Z1557,Z2851,Z4065⟩,⟨Z546,(R Z1842 u44 44),(R u128 (R u120 Z3305 120) 128),Z4165⟩,⟨Z954,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3868,Z954⟩,⟨(R u121 Z1277 121),Z2388,Z3972,(R u121 Z1277 121)⟩⟩,⟨⟨Z187,Z1601,(R u121 Z2943 121),Z4085⟩,⟨(R Z665 u69 69),(R u101 (R Z1904 u69 69) 101),Z3524,(R Z665 u69 69)⟩,⟨(R Z1011 u28 28),Z2256,Z3911,(R Z1011 u28 28)⟩,⟨Z1392,Z2435,Z3997,Z1392⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z1723,(R u121 Z3036 121),Z4114⟩,⟨Z792,(R u101 Z1986 101),Z3652,Z792⟩,⟨(R u21 Z1081 21),(R u101 Z2313 101),(R Z3930 u12 12),(R u21 Z1081 21)⟩,⟨Z1440,(R (R Z2618 u49 49) u59 59),Z4019,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1533,Z2796,Z4048⟩,⟨(R u74 Z507 74),Z1801,(R u128 Z3239 128),Z4141⟩,⟨Z895,(R u121 Z2096 121),Z3789,Z895⟩,⟨Z1199,Z2367,Z3953,Z1199⟩⟩,⟨⟨Z157,Z1562,(R u128 (R u120 Z2894 120) 128),Z4069⟩,⟨Z551,Z1866,Z3319,Z551⟩,⟨Z969,Z2215,Z3883,Z969⟩,⟨Z1325,Z2394,Z3981,Z1325⟩⟩,⟨⟨Z331,(R (R Z1628 u28 28) u64 64),(R u58 (R u57 Z2949 57) 58),Z4098⟩,⟨Z760,(R u101 Z1933 101),Z3572,Z760⟩,⟨(R Z1037 u116 116),Z2260,(R Z3918 u12 12),(R Z1037 u116 116)⟩,⟨Z1423,(R (R Z2461 u44 44) u64 64),Z4001,Z1423⟩⟩,⟨⟨(R u74 Z488 74),Z1752,(R u121 Z3040 121),Z4118⟩,⟨Z805,(R u101 Z1998 101),Z3668,Z805⟩,⟨(R u85 Z1108 85),Z2325,(R Z3934 u12 12),(R u85 Z1108 85)⟩,⟨(R u85 Z1487 85),(R Z2643 u116 116),Z4027,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1500,Z2656,Z4035⟩,⟨(R u74 Z496 74),Z1760,(R u121 Z3137 121),Z4124⟩,⟨Z820,Z2029,Z3719,Z820⟩,⟨(R u21 Z1144 21),Z2341,Z3940,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1543,Z2824,Z4053⟩,⟨(R Z533 u12 12),Z1813,(R u128 Z3294 128),Z4152⟩,⟨Z927,Z2117,Z3830,Z927⟩,⟨(R u120 Z1224 120),Z2378,Z3962,(R u120 Z1224 120)⟩⟩,⟨⟨Z175,Z1584,(R u121 Z2935 121),Z4077⟩,⟨Z558,(R u37 (R Z1888 u5 5) 37),Z3337,Z558⟩,⟨Z980,Z2221,Z3897,Z980⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2417,Z3987,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z400,Z1653,(R u58 (R u57 Z2954 57) 58),Z4103⟩,⟨Z777,(R u101 Z1939 101),Z3614,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2265,(R Z3923 u12 12),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1430,(R (R Z2589 u116 116) u122 122),Z4012,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1512,Z2667,Z4039⟩,⟨(R u74 Z500 74),Z1773,(R u128 Z3198 128),Z4130⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2047 120),Z3756,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1167 85),Z2345,Z3945,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1550,(R u120 Z2839 120),Z4062⟩,⟨Z543,Z1824,(R u128 (R u120 Z3301 120) 128),Z4159⟩,⟨Z934,(R u74 Z2161 74),Z3863,Z934⟩,⟨(R u121 Z1265 121),Z2383,Z3969,(R u121 Z1265 121)⟩⟩,⟨⟨Z182,Z1596,(R u121 Z2939 121),Z4082⟩,⟨Z616,(R u101 Z1894 101),Z3506,Z616⟩,⟨Z988,Z2252,Z3907,Z988⟩,⟨Z1389,Z2426,Z3994,Z1389⟩⟩,⟨⟨Z406,(R u101 (R u65 Z1703 65) 101),(R u121 Z3027 121),Z4108⟩,⟨Z786,(R u37 Z1961 37),Z3619,Z786⟩,⟨(R u85 Z1069 85),Z2271,(R Z3927 u12 12),(R u85 Z1069 85)⟩,⟨Z1436,Z2613,Z4016,Z1436⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1527,(R u120 Z2791 120),Z4043⟩,⟨(R u74 Z504 74),Z1798,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4138⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2056 120),Z3763,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1187,Z2362,Z3950,Z1187⟩⟩,⟨⟨(R u65 Z130 65),Z1558,Z2858,Z4066⟩,⟨Z547,(R Z1844 u44 44),(R u128 (R u120 Z3307 120) 128),Z4166⟩,⟨Z962,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3875,Z962⟩,⟨Z1288,Z2389,Z3978,Z1288⟩⟩,⟨⟨Z188,Z1603,(R (R u121 Z2945 121) u122 122),Z4086⟩,⟨(R Z669 u69 69),(R u37 Z1907 37),Z3525,(R Z669 u69 69)⟩,⟨(R Z1013 u28 28),Z2257,Z3915,(R Z1013 u28 28)⟩,⟨Z1393,(R (R Z2456 u44 44) u64 64),Z3998,Z1393⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z1749,(R u121 Z3037 121),Z4115⟩,⟨Z793,(R u101 Z1995 101),Z3658,Z793⟩,⟨(R u85 Z1103 85),(R u101 Z2316 101),(R Z3931 u12 12),(R u85 Z1103 85)⟩,⟨Z1441,Z2639,Z4022,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1536,Z2797,Z4049⟩,⟨Z512,Z1808,(R u128 Z3242 128),Z4145⟩,⟨Z920,(R u121 Z2100 121),Z3792,Z920⟩,⟨Z1214,Z2372,Z3954,Z1214⟩⟩,⟨⟨Z160,Z1563,(R u128 (R u120 Z2899 120) 128),Z4071⟩,⟨Z554,(R Z1868 u116 116),Z3327,Z554⟩,⟨Z970,Z2217,Z3885,Z970⟩,⟨(R u74 Z1328 74),Z2401,Z3983,(R u74 Z1328 74)⟩⟩,⟨⟨Z334,(R (R Z1629 u28 28) u64 64),(R u58 (R u57 Z2950 57) 58),Z4099⟩,⟨Z771,(R u101 Z1934 101),Z3575,Z771⟩,⟨(R Z1038 u116 116),Z2261,(R Z3919 u12 12),(R Z1038 u116 116)⟩,⟨Z1424,Z2483,Z4002,Z1424⟩⟩,⟨⟨(R u74 Z489 74),Z1754,(R u121 Z3041 121),Z4119⟩,⟨Z808,(R u101 Z2000 101),Z3670,Z808⟩,⟨(R u85 Z1109 85),Z2329,(R Z3935 u12 12),(R u85 Z1109 85)⟩,⟨(R u85 Z1488 85),(R Z2644 u116 116),Z4031,(R u85 Z1488 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
