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
private def s2713732 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282388627) (lf 123710025195735) (lf 105563317338136)) (node (lf 113810124955783) (lf 35738356211743) (lf 1126035161941164210) (lf 16643981347)) (node (lf 87421711769747) (lf 44535120453641) (lf 3383707) (lf 14227767363)) (node (lf 88255274414894044026257412) (lf 9076798001593970114710) (lf 3178833) (lf 138555109113976))) (node (node (lf 1351813) (lf 9076626847213796245654) (lf 1585320401457348688) (lf 92369446043676)) (node (lf 14295474323) (lf 105015911309471) (lf 16577781943) (lf 11275165736)) (node (lf 86441664369572614550798358) (lf 1679437) (lf 3178789) (lf 17047249022)) (node (lf 88859811120685952352403462) (lf 136903761928345) (lf 3514795) (lf 88859811120685952352403462))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 1108012517094375590) (lf 98966650126366)) (node (lf 47830433718291) (lf 1859779) (lf 1720444884026638398) (lf 15772057652)) (node (lf 35736342749209) (lf 7449862223) (lf 3211569) (lf 136353669906516)) (node (lf 10994736881380318609442) (lf 53332555702301) (lf 3473785) (lf 10994736881380318609442))) (node (node (lf 110510650499205) (lf 106115557187765) (lf 893035) (lf 12080930868)) (node (lf 100615985488019) (lf 8412634141899923931268) (lf 1843393) (lf 139650191573046)) (node (lf 123705863954585) (lf 14564368581) (lf 3522881) (lf 126459138850916)) (node (lf 3288719399) (lf 139103053652125) (lf 92368640737296) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 12416622757) (lf 123710025162911) (lf 116558433779736)) (node (lf 720655664502898824) (lf 69823350956063) (lf 991285) (lf 17046986878)) (node (lf 981886983818403986) (lf 1477224663142137864) (lf 3408153) (lf 15033172035)) (node (lf 125906229502117) (lf 119311441764505) (lf 3473751) (lf 125906229502117))) (node (node (lf 4764803079) (lf 101717107974313) (lf 1013431976714764448) (lf 13087506460)) (node (lf 12147957893) (lf 140200551833759) (lf 2040055) (lf 139649252048936)) (node (lf 122608365609119) (lf 5436448781) (lf 3375401) (lf 125357748158536)) (node (lf 127005875314855) (lf 16846135515) (lf 3457383) (lf 127005875314855))) (node (node (lf 13745036271621) (lf 9224227824150620029082) (lf 2040039) (lf 109961766567966)) (node (lf 30238247673863) (lf 42336097181701) (lf 17114833121) (lf 105565330604086)) (node (lf 18143888220177) (lf 53331750412361) (lf 3391797) (lf 125358687682646)) (node (lf 1532079) (lf 123709890978005) (lf 3219847) (lf 1532079))) (node (node (lf 1155085) (lf 106115557138605) (lf 13429720636300764741676) (lf 1597603)) (node (lf 118208171532423) (lf 47833655336967) (lf 3195139) (lf 116561118134336)) (node (lf 123705863938193) (lf 188022797295686) (lf 3293511) (lf 138553766936676)) (node (lf 7449468967) (lf 69825498701915) (lf 116557896908816) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 170428463505430) (lf 140202699579599) (lf 126454038577176)) (node (lf 87970662154376) (lf 69823216672799) (lf 827477) (lf 11274838056)) (node (lf 10478164982626875817996) (lf 12175328519692063703106) (lf 3522841) (lf 15435874371)) (node (lf 8412526040113556504708) (lf 123709622493385) (lf 3277149) (lf 8412526040113556504708))) (node (node (lf 11208302727) (lf 136901614297241) (lf 1892455) (lf 123155772080156)) (node (lf 14295474309) (lf 1441187619047604256) (lf 2072701) (lf 13087703092)) (node (lf 8191210140627843104918) (lf 120960037978252) (lf 3522857) (lf 138551887888456)) (node (lf 1384489) (lf 53332555817045) (lf 3285391) (lf 1384489))) (node (node (lf 40133852274697) (lf 68723839311931) (lf 1876169) (lf 125354929586206)) (node (lf 100615582834835) (lf 55531042021381) (lf 2089153) (lf 116560447045686)) (node (lf 53330676293661) (lf 12396644407632502292496) (lf 3506487) (lf 138552827412566)) (node (lf 3288703013) (lf 139103053766813) (lf 3383707) (lf 3288703013))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 2056439) (lf 14228414548)) (node (lf 7895918115861830975622) (lf 118210990497927) (lf 3293443) (lf 126456722931776)) (node (lf 319523) (lf 1540282755446259734) (lf 3490121) (lf 138553901154406)) (node (lf 35737416605737) (lf 53332690001951) (lf 138548129792016) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 135802505322663) (lf 1843297) (lf 138548666662936)) (node (lf 1269907) (lf 106115691372719) (lf 16712130743) (lf 117659019165736)) (node (lf 10537361549) (lf 1695939) (lf 3440925) (lf 16644595832)) (node (lf 30239321546759) (lf 119311307448473) (lf 3375457) (lf 30239321546759))) (node (node (lf 13355835527) (lf 9150449853405433495704) (lf 1612349146650951718) (lf 138548935098396)) (node (lf 954848893111255172) (lf 581699) (lf 69826438225983) (lf 123157382692916)) (node (lf 1318945) (lf 7449747535) (lf 3260715) (lf 125358553464916)) (node (lf 1333091880732508168) (lf 53332555767885) (lf 3252619) (lf 1333091880732508168))) (node (node (lf 92918464454791) (lf 35738221912093) (lf 15369576617) (lf 139648580960286)) (node (lf 118208171548823) (lf 117111478853765) (lf 2072801) (lf 126456051843126)) (node (lf 53330676293649) (lf 14430134419) (lf 3375425) (lf 15772418144)) (node (lf 11611185293) (lf 123709890863261) (lf 3539327) (lf 11611185293))) (node (node (lf 96216999387271) (lf 35738356244535) (lf 2056403) (lf 15302156388)) (node (lf 1261025489527685128) (lf 8486466157489772093634) (lf 3449251) (lf 138551351017536)) (node (lf 1859747) (lf 8191327264458147414166) (lf 3244363) (lf 16912449643)) (node (lf 11215908654132681342992) (lf 69825364451415) (lf 10939990040) (lf 11215908654132681342992))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824083) (lf 123710025195679) (lf 10201096216)) (node (lf 1187857) (lf 69823350956087) (lf 1024121) (lf 16644333688)) (node (lf 102815008792731) (lf 1477224663142154308) (lf 3293455) (lf 14228676692)) (node (lf 99517413531813) (lf 123709622509781) (lf 3391829) (lf 139654620758136))) (node (node (lf 1613957) (lf 9076653869361651826838) (lf 1585320401457348640) (lf 98966515908636)) (node (lf 14295670931) (lf 140200551866551) (lf 16577650871) (lf 15771959336)) (node (lf 86441664369572614550798350) (lf 5436448837) (lf 3211559) (lf 116561655005256)) (node (lf 100617059377319) (lf 9150593986187843141784) (lf 3539297) (lf 100617059377319))) (node (node (lf 1122313) (lf 16845873339) (lf 1892581) (lf 105563719991326)) (node (lf 17044108140551) (lf 1613893) (lf 17114816703) (lf 136351522422836)) (node (lf 53328528793625) (lf 14966972615) (lf 3244337) (lf 138552693194836)) (node (lf 1417379) (lf 68725987057693) (lf 3506553) (lf 1417379))) (node (node (lf 110511187370117) (lf 103916399665309) (lf 909419) (lf 12215148598)) (node (lf 118208171532435) (lf 1630279) (lf 1144052860462039232) (lf 12885450816)) (node (lf 106113677910161) (lf 14832804037) (lf 3547567) (lf 15301697636)) (node (lf 4228259887) (lf 9298167940976811278492) (lf 98965710602256) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 846777897163571364) (lf 123710025097375) (lf 117657945423896)) (node (lf 79724123619464) (lf 69823216705591) (lf 1024101) (lf 98967321215016)) (node (lf 1286173) (lf 972888033719779464) (lf 3424537) (lf 15033983072)) (node (lf 125906229436549) (lf 123709622509769) (lf 3490135) (lf 125906229436549))) (node (node (lf 1543626759) (lf 101717107974297) (lf 8634112179769926238370) (lf 109961632350236)) (node (lf 14295441541) (lf 9371810785588751483038) (lf 16980599003) (lf 100067638165556)) (node (lf 105014032031887) (lf 6241755205) (lf 3424553) (lf 13422649416)) (node (lf 100617059360903) (lf 16846151899) (lf 3539303) (lf 100617059360903))) (node (node (lf 22541666164741) (lf 1548349) (lf 1892553) (lf 116558836432926)) (node (lf 47830433718279) (lf 55531042054213) (lf 2089209) (lf 12214362166)) (node (lf 35736342732825) (lf 53331750395977) (lf 3424565) (lf 126458199326806)) (node (lf 1532067) (lf 123709890977949) (lf 3391869) (lf 1532067))) (node (node (lf 86321394720901) (lf 139101174472885) (lf 69826438291535) (lf 13422362659)) (node (lf 118209782210711) (lf 98531217785703672605851654) (lf 3227907) (lf 117660629778496)) (node (lf 7084274890716363292816) (lf 188022797295638) (lf 3375433) (lf 139653278580836)) (node (lf 7449600047) (lf 53332690034719) (lf 123154966773776) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 170427993604118) (lf 122609976598687) (lf 10201423896)) (node (lf 1204243) (lf 69823216607263) (lf 827445) (lf 13087604776)) (node (lf 10478164998020239958042) (lf 1695949) (lf 3326235) (lf 15436636262)) (node (lf 1368103) (lf 136904298930389) (lf 3293533) (lf 1368103))) (node (node (lf 13355786375) (lf 106115288703145) (lf 61029808136231) (lf 125354795368476)) (node (lf 14295670941) (lf 1441187618913386528) (lf 1711436585126035516) (lf 109963242962996)) (node (lf 8191210140627843104910) (lf 1695823) (lf 3162411) (lf 139651399532616)) (node (lf 26940786663433) (lf 68725987057755) (lf 3309935) (lf 26940786663433))) (node (node (lf 40134926016521) (lf 35738221977645) (lf 1876137) (lf 10604077086)) (node (lf 118207768879251) (lf 97926681115943859833552900) (lf 2072825) (lf 117659958689846)) (node (lf 35736342700049) (lf 14430150867) (lf 3522871) (lf 139652339056726)) (node (lf 4094042157) (lf 123709890928845) (lf 3441023) (lf 4094042157))) (node (node (lf 918828892453707908) (lf 139100905906333) (lf 2023635) (lf 14362632278)) (node (lf 1253401) (lf 127008023109831) (lf 3326211) (lf 12885778496)) (node (lf 1351843) (lf 135804250415303) (lf 3539273) (lf 139653412798566)) (node (lf 35737416605713) (lf 69825498701903) (lf 85772107743256) (lf 35737416605713)))) (node (node (node (lf 9463472261) (lf 7010591510958326464662) (lf 53332690051153) (lf 139648178307096)) (node (lf 12147957907) (lf 106115691372703) (lf 17114783959) (lf 123156577386536)) (node (lf 103914386186381) (lf 1794255) (lf 3522845) (lf 16912449603)) (node (lf 56628540153895) (lf 136903762026649) (lf 3408225) (lf 56628540153895))) (node (node (lf 11208417415) (lf 9150449853405299277976) (lf 196819494158374) (lf 139648446742556)) (node (lf 1237015) (lf 1614019) (lf 210015244632158) (lf 125356405981236)) (node (lf 18144022470681) (lf 5436465167) (lf 3309867) (lf 126458065109076)) (node (lf 1333091880732491784) (lf 68725987057749) (lf 3375481) (lf 1333091880732491784))) (node (node (lf 110510650499207) (lf 68723839311917) (lf 2040009) (lf 11274616867)) (node (lf 100615582834823) (lf 125908377247941) (lf 2072769) (lf 12214689846)) (node (lf 88521357631633) (lf 1744981) (lf 3408193) (lf 136354475212896)) (node (lf 12684992653) (lf 139103053717709) (lf 83572547584016) (lf 12684992653))) (node (node (lf 96217938927759) (lf 35738356244511) (lf 2056371) (lf 15436374118)) (node (lf 153933775577096) (lf 8486430125394151096454) (lf 3482023) (lf 139650862661696)) (node (lf 1351717) (lf 9076798002144061571222) (lf 3260747) (lf 16913358972)) (node (lf 12282405043) (lf 69825364418639) (lf 92369177608216) (lf 12282405043))))) (node (node (node (node (lf 1106053) (lf 1482805) (lf 123710025162959) (lf 13087473688)) (node (lf 44533509398537) (lf 35738356146207) (lf 991333) (lf 16912449571)) (node (lf 120407194837147) (lf 1477220814650114056) (lf 3277079) (lf 14362001475)) (node (lf 99517145063557) (lf 119311441764553) (lf 3359063) (lf 139654889193596))) (node (node (lf 1105927) (lf 9076653868811560468630) (lf 1585320401457250336) (lf 100066027552796)) (node (lf 12147990681) (lf 105015642808479) (lf 2039929) (lf 136350717116456)) (node (lf 86441664369572614550765582) (lf 6241787981) (lf 3227943) (lf 117661166649416)) (node (lf 96218610196615) (lf 9150593986187708924056) (lf 3359079) (lf 96218610196615))) (node (node (lf 22541666164743) (lf 12819325083) (lf 16711999717) (lf 10603749406)) (node (lf 30238650343447) (lf 46734412161093) (lf 17114587327) (lf 138550545711156)) (node (lf 35736342749201) (lf 13893165199) (lf 3309873) (lf 139652204838996)) (node (lf 1532077) (lf 68725718491165) (lf 3539321) (lf 1532077))) (node (node (lf 92919001391241) (lf 139100906021045) (lf 1925347) (lf 12886237248)) (node (lf 118209782145171) (lf 47834058006599) (lf 3162371) (lf 13087801408)) (node (lf 123705863954577) (lf 990910679573217476) (lf 3178821) (lf 15772450916)) (node (lf 3288719375) (lf 1826911) (lf 105562780467216) (lf 3288719375)))) (node (node (node (lf 1335431) (lf 1499191) (lf 140202699612375) (lf 123155503644696)) (node (lf 87970662170764) (lf 69823216705567) (lf 1024085) (lf 100066832859176)) (node (lf 51131384569883) (lf 647245) (lf 3473689) (lf 15301640259)) (node (lf 8412490009117514285188) (lf 123709622509721) (lf 3539287) (lf 8412490009117514285188))) (node (node (lf 9597689991) (lf 136901614297269) (lf 1876069) (lf 116558702215196)) (node (lf 14295670937) (lf 1581121) (lf 16980598971) (lf 105565196386356)) (node (lf 7010483411371519295630) (lf 13758931085) (lf 3457321) (lf 15772221512)) (node (lf 127005875298439) (lf 9224371956933029675162) (lf 3178861) (lf 127005875298439))) (node (node (lf 40133852209157) (lf 35738222026805) (lf 1892521) (lf 117658348077086)) (node (lf 47832447000599) (lf 46734143692805) (lf 17114800353) (lf 13087719478)) (node (lf 53328528777241) (lf 53331750363153) (lf 3359031) (lf 14362173526)) (node (lf 1053944579064430754) (lf 139103053766869) (lf 3416479) (lf 1053944579064430754))) (node (node (lf 112709673787525) (lf 103915996946589) (lf 69826438291503) (lf 13423108168)) (node (lf 118209782145159) (lf 118211393167559) (lf 3252619) (lf 123158187999296)) (node (lf 8265006124671624773784) (lf 188022327394326) (lf 3424585) (lf 15435915366)) (node (lf 12819226791) (lf 53332690001999) (lf 125353990062096) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 1396149973036613654) (lf 140202699579551) (lf 15771828248)) (node (lf 1812127763) (lf 106115691405495) (lf 696373) (lf 109962437656616)) (node (lf 10478164998020239958028) (lf 1679555) (lf 3375389) (lf 876611)) (node (lf 30239724216359) (lf 123709622493337) (lf 3211615) (lf 30239724216359))) (node (node (lf 10134610055) (lf 106115288703129) (lf 196819964190790) (lf 126454307012636)) (node (lf 14295670917) (lf 12953575585) (lf 139104999932092) (lf 116560312827956)) (node (lf 8191210140627843072142) (lf 5436465223) (lf 3195179) (lf 117661971955796)) (node (lf 1333091880732508196) (lf 53332555816989) (lf 3342703) (lf 1333091880732508196))) (node (node (lf 40134926082057) (lf 35738221977629) (lf 16711983305) (lf 136350046027806)) (node (lf 87421443301511) (lf 117111747322053) (lf 16980582625) (lf 123157516910646)) (node (lf 53328528744465) (lf 14698586323) (lf 3277117) (lf 125359358771296)) (node (lf 7315267629) (lf 139103322218709) (lf 3473791) (lf 7315267629))) (node (node (lf 9961593105863934074886) (lf 9298023808194401632412) (lf 2023603) (lf 15033720928)) (node (lf 153933775577110) (lf 118211393151111) (lf 3350935) (lf 15772155968)) (node (lf 1368227) (lf 135804653068439) (lf 3162443) (lf 16643981419)) (node (lf 35737416572945) (lf 53332689936415) (lf 86871619387416) (lf 35737416572945)))) (node (node (node (lf 1122437) (lf 9076653869361651925158) (lf 53332689952801) (lf 86871887822876)) (node (lf 14295441555) (lf 140200686117047) (lf 17114783927) (lf 125355600674856)) (node (lf 10805813389) (lf 1794243) (lf 3359007) (lf 16913031292)) (node (lf 56627600613383) (lf 123709622395033) (lf 3440993) (lf 56627600613383))) (node (node (lf 13355901063) (lf 4228358203) (lf 1612349146650951718) (lf 10940039198)) (node (lf 17044108140563) (lf 1630403) (lf 210015244632126) (lf 126455917625396)) (node (lf 35736342749213) (lf 6375989319) (lf 3326251) (lf 14227955796)) (node (lf 828755251310133384) (lf 53332555767837) (lf 3424633) (lf 828755251310133384))) (node (node (lf 110511187370119) (lf 68723839311901) (lf 2039977) (lf 11275624488)) (node (lf 118207768879239) (lf 117111747289221) (lf 2040033) (lf 136351656640566)) (node (lf 123705863954589) (lf 186923151433796) (lf 3440961) (lf 138553498501216)) (node (lf 103365704188044) (lf 121510330736797) (lf 85771570872336) (lf 103365704188044))) (node (node (lf 113810124972175) (lf 69823350956091) (lf 1859763) (lf 1335403)) (node (lf 7969822190145161576584) (lf 1646665) (lf 3514795) (lf 13422362691)) (node (lf 55528894308389) (lf 9076770979996205891734) (lf 3293515) (lf 17046683755)) (node (lf 12550840499) (lf 69825364418591) (lf 98966247473176) (lf 12550840499))))) (node (node (node (node (lf 1335429) (lf 169328817643556) (lf 140202833862871) (lf 109961363914776)) (node (lf 720655664502898824) (lf 69823350956079) (lf 991317) (lf 16912769148)) (node (lf 837756402579759250) (lf 1477224663142154248) (lf 3375385) (lf 14362894422)) (node (lf 125906229469349) (lf 136903762043093) (lf 3424599) (lf 125906229469349))) (node (node (lf 1543577607) (lf 106115288719541) (lf 1585320401323032608) (lf 105563585773596)) (node (lf 14295474329) (lf 140200551833775) (lf 3080313) (lf 138549740404776)) (node (lf 122606352326799) (lf 7315529805) (lf 3309863) (lf 123158724870216)) (node (lf 100616656707719) (lf 6241869851) (lf 3424615) (lf 100616656707719))) (node (node (lf 40133852209159) (lf 16845889723) (lf 15504023721) (lf 13087522846)) (node (lf 47830836387863) (lf 55530505183301) (lf 2089213) (lf 139650057355316)) (node (lf 53330676293663) (lf 122059683840142) (lf 3326257) (lf 123159664394326)) (node (lf 1433763) (lf 105181121517887267174711324) (lf 3187075) (lf 1433763))) (node (node (lf 7379454317793297612932) (lf 139100906021021) (lf 2056427) (lf 548899)) (node (lf 100615985488007) (lf 56630687899719) (lf 3187075) (lf 109964048269376)) (node (lf 106113677893777) (lf 1761367) (lf 3227973) (lf 136354743648356)) (node (lf 7449485359) (lf 53332690034775) (lf 109960827043856) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 170428463505446) (lf 122610245099679) (lf 125354526933016)) (node (lf 87970662170760) (lf 69823216672815) (lf 1024053) (lf 105564391079976)) (node (lf 10478020867438799962124) (lf 745551) (lf 3490073) (lf 15302418532)) (node (lf 8412526037914533249156) (lf 136903762043033) (lf 3178845) (lf 8412526037914533249156))) (node (node (lf 10134560903) (lf 106115288719529) (lf 125909249589412) (lf 117658213859356)) (node (lf 12147990661) (lf 1441187619047702560) (lf 9372081034554964132026) (lf 12080144436)) (node (lf 8191075032088930599054) (lf 14832738445) (lf 3506473) (lf 136352864600136)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3309933) (lf 8486285992611741450374))) (node (node (lf 22541666230281) (lf 35738222026781) (lf 2040037) (lf 123155906297886)) (node (lf 84023517546408279781031942) (lf 55530236715013) (lf 2089185) (lf 109963377180726)) (node (lf 35736342732817) (lf 12396576851988690042896) (lf 3424567) (lf 136353804124246)) (node (lf 1417261) (lf 121510733455517) (lf 3359103) (lf 1417261))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 13503516619794991923246) (lf 14227767331)) (node (lf 6715326495144419672198) (lf 127008023060679) (lf 3260675) (lf 125357211287616)) (node (lf 303139) (lf 1540282755446259734) (lf 3457353) (lf 136354877866086)) (node (lf 35737416622121) (lf 69825498701911) (lf 136349106503696) (lf 35737416622121)))) (node (node (node (lf 4630585349) (lf 135802102669463) (lf 9371954918371161129118) (lf 136349643374616)) (node (lf 1237139) (lf 106115691405471) (lf 16712130775) (lf 116559507521576)) (node (lf 10805813403) (lf 1794253) (lf 3391773) (lf 16643981379)) (node (lf 56628003282983) (lf 136903762026697) (lf 3318163) (lf 56628003282983))) (node (node (lf 11208351879) (lf 136901614280857) (lf 196819964190758) (lf 136349911810076)) (node (lf 810733705035399300) (lf 565315) (lf 2089087) (lf 117659824472116)) (node (lf 8191210140077751713934) (lf 6376005711) (lf 3244331) (lf 123159530176596)) (node (lf 1333088032240467976) (lf 68725718605853) (lf 3482023) (lf 1333088032240467976))) (node (node (lf 84122371432583) (lf 68723839311925) (lf 16711983273) (lf 138549069316126)) (node (lf 100615985504407) (lf 125908377215173) (lf 16980582593) (lf 125356540198966)) (node (lf 53330676293657) (lf 14698602707) (lf 3350935) (lf 15033262176)) (node (lf 4094009381) (lf 123709890928797) (lf 3506559) (lf 4094009381))) (node (node (lf 87420906365063) (lf 1564735) (lf 2056419) (lf 15301640227)) (node (lf 153933305790472) (lf 127008023044231) (lf 3416479) (lf 136352327729216)) (node (lf 1466531) (lf 9076798002144061571270) (lf 3195211) (lf 16644923512)) (node (lf 11215841098488869093392) (lf 69825498701855) (lf 10200834072) (lf 11215841098488869093392)))) (node (node (node (lf 13221601413) (lf 9076653869361651925142) (lf 53332555735073) (lf 10940022812)) (node (lf 12147990675) (lf 106115691307167) (lf 16577781975) (lf 126455112319016)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 3522847) (lf 17046683715)) (node (lf 88858040197222780681601030) (lf 136904298930329) (lf 3490145) (lf 88858040197222780681601030))) (node (node (lf 13356032135) (lf 4094124059) (lf 15503777959) (lf 92369580261406)) (node (lf 30238247673875) (lf 1728707) (lf 210015244501054) (lf 12080472116)) (node (lf 53328528793629) (lf 7449731143) (lf 3178801) (lf 15772319828)) (node (lf 385069) (lf 68725987057741) (lf 3449251) (lf 385069))) (node (node (lf 92918464454789) (lf 95509714816837451367415836) (lf 1646761) (lf 12080021539)) (node (lf 118209782161559) (lf 125908377182341) (lf 2040001) (lf 138550679928886)) (node (lf 88521357598865) (lf 14832836821) (lf 3506497) (lf 139653010145376)) (node (lf 1433647) (lf 139103053717661) (lf 86871082516496) (lf 1433647))) (node (node (lf 96217938911367) (lf 35738356211759) (lf 1728691) (lf 1925283)) (node (lf 10404369013426366930962) (lf 40136939708425) (lf 3547567) (lf 13423370312)) (node (lf 55528088969221) (lf 9076798002144061472918) (lf 3342667) (lf 17047576702)) (node (lf 12550856883) (lf 105785658223678075989245982) (lf 100065759117336) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x88a3c3c2e706d1 0x167210dc21b08ea 0x108c111c50b0b7e 0x1e2e0fd821e8f13) (w 0xdba3c6c291097d 0x3e428385010b0a 0x126c20883768f1f 0x1e4e2e885848f23)) (q (w 0x162427d85a90875 0x1e562e8854c89f7 0x1e6610887978a0e 0xfdc3c6479b81ea) (w 0x172e2e685ca8f3b 0x1e7e022804b0005 0x141a3d0c0cd01e9 0x174c25f47a38f26))) (q (q (w 0xdea27cc58709f2 0x17442e747a58936 0xde4239837e8f4f 0xdfe20282ed06f3) (w 0xa5e14b829f0399 0xa7e1cd83a10e45 0xa7c39783990e81 0x181c1cb8608853f)) (q (w 0x145a14fc29f0c2e 0x17242bb43978b9a 0xe862e885988733 0x15de21285178b9e) (w 0x87a2a5c5bf0a95 0x160a3d4c49d0552 0x1eb62cd87ab8b9a 0xda41d0c3a10b09)))) (q (q (q (w 0x167e2d0859e8f5f 0x1ece21287b18abe 0x175a3dac2ef06f9 0xb541b244fd89fa) (w 0x1ee60fd87a88f6f 0x12fa3ddc2f106f1 0x17442ac47bd8506 0x1f063ca85588f7f)) (q (w 0x1f0e31180ad0c59 0x1f1634b80ad0d15 0x1f1e39180ad0d65 0x1f2636180ad0e81) (w 0xc4429d85970af9 0x69c11047cb8382 0x1f3e05180148f9b 0x14f23e8c2f10029))) (q (q (w 0x87a29ec1c109ea 0x69c10d47d3893a 0x29c35a47d58536 0x15223e1c7c3014a) (w 0x1c6400a47d78b9a 0xbc41be47198d06 0x1f6e0d1821a8fb3 0x173a151c2a30399)) (q (w 0xaf43e845cf8f7e 0x16f62df85bc8f7f 0x10241bc47d18aba 0x1f7e2e885a48fbb) (w 0x11ce239847f0441 0x7023f0c49d0441 0x16141b5453b8a76 0x1f8e2cc85858a02))))) (q (q (q (q (w 0x191e31e86470029 0xaba3f2c4a30441 0x2d43e747c18f82 0x122c26987308f9f) (w 0x132c3a947e78e52 0x1fae26587448fd3 0x83a3f6c283041d 0x15723e0c2830f82)) (q (w 0x523f7c52b0b7e 0xd941bd8023012e 0xea61a983a90756 0x161a3f8c1470be9) (w 0x1fd62e987f38b7e 0x51c3fbc2890561 0x15b62df856c8ff3 0x1ff618387fb8b3a))) (q (q (w 0x16fc2a747ff884a 0x153e25f820f0ba6 0x732400c0530bb5 0x16fc295480384de) (w 0x99613288028a57 0xeb2401c3ef06d1 0xac2402c10507a2 0x12b424048078506)) (q (w 0x9cc0e642038406 0x145c25f426784ce 0x13ce27a84f284e7 0x120227ac5a10b15) (w 0x1ebc211458b8956 0xe861d084228f5f 0x14422b8c5a10ae1 0x202607d851189fe)))) (q (q (q (w 0x202e27684eb0005 0x4c23c4c78901f5 0x154182480d8206 0x204629e85b4901f) (w 0x82a409c0bb01e9 0x13fc298481583f6 0x13fe27f85528a63 0xb343944553841e)) (q (w 0x62440a42d185a2 0x20663fd8426902f 0xc4229bc5370381 0x9840e645798af2) (w 0x9b413181cc84c3 0x206e248876884c7 0x132c40ec4d30f09 0x208608283ac903f))) (q (q (w 0x15262a485cd0a11 0x1e6a2e6c4910ddd 0x15ba3cdc0c50522 0x208e286856f8b6e) (w 0x3ea412c06f03b9 0x15343f648279046 0x50c3cd45018a02 0x13dc2c1835c8a9b)) (q (w 0x160e116881489ef 0x1e6e02a80510bc1 0x3ec414c223084d 0x20b6116878a9057) (w 0x189a417c0c50429 0x3e2418c157029a 0x1eac28448338f2e 0x139c2728002906b)))))) (q (q (q (q (q (w 0x139e02a80fa89cb 0x1be241bc827101d 0x16dc296483989be 0x20ee1de84228a5b) (w 0x3e241ec14d0845 0x1e7c001883f8192 0x142a275c4ed09d6 0x142e2ae84ed8b7e)) (q (w 0xe861f783a11005 0x7ac237827d1021 0x3ea3cfc4bb097e 0x171c2904811809a) (w 0x210626586a88a43 0x1f3a421c05501f1 0x122c39c47cf857a 0x20e62478838908b))) (q (q (w 0x3e2423c06f0119 0xa6c09a48239046 0x212e28380fa9093 0x1aa2426c4930ed1) (w 0x168a427c69907de 0x134c36248519012 0x2156269874290a7 0x4ba294c5d10a51)) (q (w 0xd4c1bd48578132 0x16fc2c3880290b3 0xe642ca45878ba6 0xaca1ccc3ff0622) (w 0x9a413043ff83ea 0x165626e875e84c3 0x216e1fe8289097d 0x20be0628833105d)))) (q (q (q (w 0x1540dc485d8506 0x16fe2df85d290bf 0x13f628784fd097d 0x160a430c40506ed) (w 0x148429948638042 0xdda0c0c1c10302 0xdf2290c3570802 0x219625180e506b2)) (q (w 0x179a433c0e50e31 0x9822f3c055009e 0x82a434c26b0ef6 0x7160e281fd031a) (w 0x21ae01e803f0441 0x205404b80210e31 0x11ac23687ca90db 0x21c601880fc90df))) (q (q (w 0x16a22d3c5bf0b4d 0x14a42d245a98b6e 0x169622d87228a53 0x3f2220c2e30881) (w 0x40c12445b7803a 0x1fd63fa836a8b7f 0x21ce24e829d0439 0x1d0a43ac38310b1)) (q (w 0x21e62418877890e 0xde2279c4f30005 0xc4110487b8802 0x21fe0d6822090fb) (w 0x23a440c07b0269 0x904155488380ee 0xa8e15382a28483 0x7ec3c581ed0441))))) (q (q (q (q (w 0x11c425681cd054f 0x221e250878a910b 0x9063c582a70481 0x216a2b0c5630ac1) (w 0x1e2a3fac3fd0fea 0xd1a14ec29d093a 0xdc043488980fa 0x124430740378062)) (q (w 0x2c00280b89117 0x223e01d821c911b 0x147a448c29b0435 0x35c3d4451f8ac6) (w 0x11dc217489383f6 0x1cc4165876888ef 0x225e1fe84be912b 0xbe2257c467095d))) (q (q (w 0xaf417d42f9857a 0x10ae160842a85f7 0xdfa170c2bb05c1 0x5d40d7437f8716) (w 0x6360b9818c835f 0x6420c7c173031d 0x1264416419182e6 0xa76113829c905b)) (q (w 0x11a2449c22b1125 0x5c40cf446988c2 0x6860b881a0833f 0xbaa169c2b705a5) (w 0x118c23742eb8572 0x1f5607387d488df 0x21720e2c1cb0389 0xc741d4485d8282)))) (q (q (q (w 0x21be231886e8753 0xa278c4f10005 0x13bc00144e989d2 0x13be29981c08007) (w 0x702299c5350381 0x15d418841c18a72 0x14e62bd83108a6b 0xc422bac57d0621)) (q (w 0x174428e43118afe 0x143e2d0850e8a3b 0x13ba28dc5630a35 0x171c29a44ef8b8e) (w 0x13a62e484e88a6b 0x1492299c5c90a65 0x16e42b345258b72 0xe2d880028ac7))) (q (q (w 0x14e20e0c5b10381 0x165c28145398b62 0x159e2cb85688a07 0x13c22b4c5970b25) (w 0x165c2ba44f18b2e 0x144e2ab85128aeb 0x522a3c5570a8d 0xafc00a43198632)) (q (w 0xaee15d8014857f 0x5215ec2bd0029 0xc5400a42c18582 0xc7618e8014862b) (w 0x522abc6930029 0x1bfc00a457b8e1e 0x15fe38180148afb 0x522c9c6e50029))))))) (q (q (q (q (q (q (w 0x1c8400a45978e3a 0x16c638380148b43 0x522dcc6cd0029 0x181400a45c78e26) (w 0x174638580148b93 0x52302c6b10029 0x4c18f40158c52 0x18a6334831e8027)) (q (w 0xc7a004c009063d 0x19fc314400f801e 0x10ae0bc842a863f 0x1f52160c1790581) (w 0x19742ab4629845e 0x15ee33c857a8aaf 0x15fa2bec66d0af9 0x19942c9457f8ce2))) (q (q (w 0x165e34385968b27 0x16c22d0c6890b41 0x198c2dc45b18ce6 0x171e33d85c68b73) (w 0x17422e4c5f90b91 0x198430245d18cea 0x5630f80148c0b 0x1c621d4c4710751)) (q (w 0x1ddc004800f0026 0x176427f82108c3f 0x19b615187d28cd3 0x1ce2339c7d1055d) (w 0x1da233dc487090a 0x1a4e241867f890a 0x1ac632482810d9d 0x1b3624284890d75)))) (q (q (q (w 0x128c07680370441 0x1bfe010820a8dcb 0xd720e2c1c503fa 0xef40fec0fb106a) (w 0x1c1e40c83088e07 0x12fa385c0bf1015 0x27c2bf470f87d2 0x1c761f584228e27)) (q (w 0x12ac20783571009 0x33c00185048e43 0x33e05f80f48007 0x1416025804509e5) (w 0x108a3e9c0cf01f6 0xfa438785178a2e 0x2fc10847d58762 0x5fc0cc84f3100b))) (q (q (w 0x201428281bb0372 0x3ac14d821e82ff 0xa6e25181fb044e 0xec4282c3e90845) (w 0x1c761d8871c9033 0x205241ac0bd01e9 0x7042aa4899844e 0x13b407d41c184be)) (q (w 0x14161da850484bf 0x164a196c32d00e5 0x66c21d4555816a 0xa441fb84c09137) (w 0x227e0bf8310913b 0x1eda3c8c2ed0f21 0x103c30f48a187b6 0x1ac04848a38826))))) (q (q (q (q (w 0x229e1dc87ca914b 0x22a602a82cb0611 0x1dfc004800f0b41 0x1ac03080909157) (w 0x220e02d888280c3 0x22b603b806f010d 0x12fa457c227043d 0x30c07c428d851a)) (q (w 0x32438548b1808a 0x22ce06282108e17 0x1c643ddc0e90f75 0xe141b282d90146) (w 0xfdc32a48b586a6 0x176428f8120916f 0x22ee3d384be9173 0x1c623ecc0e90fb1))) (q (q (w 0x1e0a030c0611106 0x3a438c4883916e 0x3b443348b781c6 0x78c0f384bc90cf) (w 0x78c0f384c0917b 0x2306277853e917f 0xd3c2c0c5350b01 0x127c1778376869f)) (q (w 0xd4c1c2837a85df 0x3e40d982129187 0xc420d9c51109fe 0x105437d42138a8e) (w 0x12c07d45478c86 0xcf41a08434918b 0x231e28885c48683 0x6da2a1c80b0a85)))) (q (q (q (w 0xd242bc48c980aa 0x89c13588149197 0x233e23184ba919b 0x1bea468c27d097d) (w 0x1e12469c4c709b6 0x234e46986f909a2 0xaba463c8c7094d 0x15418348d58496)) (q (w 0x109419c84ba91af 0x7ec45748d987e6 0xcee19d8424915f 0x236e128827b055d) (w 0x18ca46ec34d0611 0xf0c39c88df8166 0x15ea470c4850776 0xdf405a82f10146))) (q (q (w 0x1ca2471c353070a 0x2ec47188e589ce 0x144407a86d70946 0x1bba473c4a70b8a) (w 0x93c29d48e989b6 0xa0c02582af09e2 0x238c24d876b01f6 0x2ec38686770ec6)) (q (w 0x239407a80c9017e 0x158428880b30c66 0x7bc0f884a70b8a 0x20fa471c8e711d2) (w 0x238c33d483f808a 0x55c47448e38ed2 0x1214470876911c6 0x39405a857a91c3)))))) (q (q (q (q (q (w 0x230c47248e381da 0x1ce428884a311c6 0x2fc46284f09187 0x6cc41f870d0cee) (w 0x144433b87630a76 0xabc12788de8367 0x230c36b81b304f2 0x7c40f781570e72)) (q (w 0x121c25385c50ac2 0x170c2cf842307ca 0x1a4a0d9c157094e 0x23840d986ef09b6) (w 0xe143da41b3890a 0x2cc36847b586a6 0x128c45748c38c4a 0x15562aa86e891bf))) (q (q (w 0x170a470c0b50b2d 0x1a1c43448e38ae2 0x1f44253486984d6 0x3ac11247d18566) (w 0x239e2d485c091cb 0xd1a474c07d0119 0x23ae209807d05e6 0xaf2476c4c70d25)) (q (w 0x75c0c048ef8026 0x8940258193036a 0x128c0fd80eb1012 0xa2414386d70ca2) (w 0x8f4476876b0506 0x158429882b104ee 0x55c3e884a70b8a 0x1d8c0d982050dde)))) (q (q (q (w 0x11a2025c4850cee 0x11ba0c0c5750b5e 0x136c3b441b38b6a 0x12e242804b0906) (w 0x14ea0dac22301f1 0x1d22111c1ef03e2 0x12e02585af890a 0x1fee21287fb0611)) (q (w 0x182476c8bb0ab1 0x1fbc0dc406182b6 0x15441547ef8562 0x23ce28b87bc91e3) (w 0x12c47ac48b0ecd 0x126c074888291ef 0x1c64178837706f2 0xd4c05a83e50146))) (q (q (w 0xbc4076837c9107 0x28c38c48f98946 0x23ee1a980b511f2 0x1d0247ec561055d) (w 0xd4c1c048ff8922 0x22a417187411203 0x106c4048573060e 0xf9439780550ece)) (q (w 0x1ff63fe84269207 0xabc12fc25f0ab9 0x18dc483c24f120b 0xd2c3e5827d0166) (w 0xd4c1c082e30ffa 0x15438b87750d02 0x14ea484c1f103de 0xacc13e828704b2))))) (q (q (q (q (w 0x18dc485c25f0562 0x23c41a585750166 0x3ac48188ff1212 0xfcc1f483f70caa) (w 0x1a041f284c70f06 0x1e0437b87170eea 0x1cbc02a876711ee 0x12c3a786dd0946)) (q (w 0x240e263878091e3 0x242612788ed055d 0x1f2c2c7827d078e 0x2cc31b490d8a6a) (w 0x2434488c3b5121f 0x1092486c3250692 0xd6c486891390a2 0x7c438b87750d02))) (q (q (w 0x154481878303de 0x1d9c47f86f70e5e 0x163c48583c6921b 0x14d602a85350aea) (w 0x1dd4340835b1222 0xc941a488ff0e2e 0x243440485a3084a 0x1e0c39780550ece)) (q (w 0x1f2a2c7c6f71206 0x163c3c4490b91a2 0x1cbc02a88f711e2 0x241c3e5458f8096) (w 0x209c45448f18782 0x23c431b80b30e82 0x1dd434081ef03e2 0x1543b386f70e2e)))) (q (q (q (w 0xc24195853491e3 0x23c440485731152 0x1c5c3ba86810836 0x1bdc14180550ece) (w 0x13aa29ac3e907e6 0x13fc2888579100a 0x1c1c2d182cf058e 0x23fa275c055084e)) (q (w 0x241c31b85738166 0x1a040f781f10f96 0x1c5c3ba80550ece 0x1e54295817e9153) (w 0x22a415885590aba 0x14d4275834b0622 0x1dd434083f307d2 0x1bdc14187670e2e))) (q (q (w 0x176428887d282ff 0x7c40f7890b0622 0xed4487874089d7 0x1dd434084eb0762) (w 0xec648187830e2e 0x1c3c3ca852b113d 0xac42ec85590aba 0xc941a483b11012)) (q (w 0x1c5c3ba86811226 0x1bdc14180550ece 0x23cc481878302fe 0x163c481878302fe) (w 0x12c47b86f70e5e 0xec61c288fa82ff 0x1302275c7a70981 0x187a29ac2b10b9e)))))))) (q (q (q (q (q (q (q (w 0x12d22c7c3e107a2 0xec447f45cf895a 0x12c3a787670dba 0xe1444143b182fe) (w 0x228c45a488391fe 0x48408682ae913f 0x141c276851d0aba 0x227c32a80c501ea)) (q (w 0x228431b88f3075e 0xa0c1a983850166 0x5fc1d8888311fe 0x240c3c187810ece) (w 0x12c37b874f11ee 0x5fe2d384c0821b 0xc221d8c7950421 0x1e0a441c50d0ade))) (q (q (w 0xb3c182489f89a2 0x14a629481b69153 0x6da3ccc79901f1 0x3143cc48b58336) (w 0x136c3c047998522 0x436086804b11ee 0x852478c48b0f01 0x14a421d42159066)) (q (w 0xe141a982ee8a53 0x18dc2b9876685df 0x12e025810d029a 0xaf4257824310c5) (w 0x120407680e50752 0x134c265837b06ee 0x7ec24b8353070e 0x12bc12181c4821b)))) (q (q (q (w 0x112421584810756 0x125c1a984d30996 0xeae28b84be8753 0x1f4c28bc7971009) (w 0x15ce2bc83111016 0x1e5e02a87e70095 0xea4224842b0219 0x8723e9c1fb045a)) (q (w 0x5d40e381cb0556 0x1f4c232810c838f 0x195c1fb8784821b 0x218c2ae88d48fa7) (w 0x39407c857f09da 0xaaa3f3c0bb01da 0x20b41538241038a 0x1d1414487e7038b))) (q (q (w 0x71c08682418c96 0x8b40fd84970996 0x1da20e3c4910362 0x20ce26987e7891a) (w 0x1f9a431c25f0561 0x13f407c47e7898e 0xfdc14481c50176 0x43439c87e70ed6)) (q (w 0x6c40e386790ca2 0x160a0e3c22d092e 0x6dc157817b0496 0x1434276852d0aba) (w 0x64c416827701f6 0x7ec11686798442 0x3ac33c47e781d6 0x125c0fd822d038e))))) (q (q (q (q (w 0xddc01e80ee838f 0xd4c1c380a306f6 0x23144054679892e 0x1b42458c8b1106a) (w 0x3cc33c88d58922 0x12c3cb81c70dae 0x3a405a82bc91e7 0xe1c051837b06ee)) (q (w 0x235447bc49706a6 0x71c36b866311e6 0x1ba20e3c04b0f2e 0x1994364810d0b9a) (w 0x43602581b1038e 0xea423384650901 0x8b40fd849706a6 0x8b424b8240838f))) (q (q (w 0x1f9c0e384cb0dd2 0x6c40e384970dd2 0x71c4198491038f 0x90600482e0838f) (w 0x134c36b848b0dbd 0x1e5c025810d038e 0x71e34488f6821b 0x71c1d4c2830421)) (q (w 0x1e54079820d0cf2 0xdec05d80f90a0e 0x132c1a98497070e 0x119e1fb84be838f) (w 0x15d2331c4ff0b55 0x15e23f3c3f307d2 0x153c46ac3f307d2 0x85416782c70e16)))) (q (q (q (w 0x145c07c42c78506 0x2152167c70b1016 0x12c0e387390916 0x1ba447b8678838f) (w 0x12c07981c70cca 0x71e086820d0f2e 0x14742ce833b0249 0x31407c850709da)) (q (w 0x1dfc00988aa8677 0xeec26987688a2f 0x13ae27585988cf3 0xd243ff8425067e) (w 0xb14167857311aa 0x7f2167c7d505a2 0x19dc3b182cf0cf2 0xa0c02587290e1a))) (q (q (w 0x12c2488832859f 0xebc3c441c7838e 0xb461a9838706ca 0x192a2b9c2c30e46) (w 0xb4433cc745082a 0x20ce1f282830502 0x19bc39e82c70cf1 0x85406282d1056e)) (q (w 0xb0c1f285731066 0x1ac420a8732858f 0x15bc17183048ae7 0x3ec074850d06fa) (w 0x90405a83150d63 0x1dfc32c840f0826 0x28c2b984cb0d12 0x19e41a9838705a2)))))) (q (q (q (q (q (w 0x83424b82830502 0xb8c41b424187ca 0xe1c265837d0e66 0x15ce24b867906a6) (w 0x15cc3bfc5011095 0x90410a80bb018a 0x1942163c04b058e 0xa0c140876b082a)) (q (w 0x10543bf876a9067 0x20cc10a80c50ca2 0xb0c12042c7858e 0xa0433c83e505a2) (w 0x132c39942418506 0x3a405a85a08cf3 0xb0c05185730cb2 0x88a2b9c3e505a2))) (q (q (w 0xac446d80750a06 0x13b428e855d024a 0x15cc06280f90a0e 0xd24265877d103e) (w 0xb0c12087fb069a 0x1fac33c83e505a2 0x1d427e80fa80eb 0x6640ca817107ca)) (q (w 0x1d602582c70482 0x1552120c4cb0df5 0xb0c3cc86430d62 0x1b9c1f2849705a2) (w 0x1ba41a983870146 0x1e5c02580750482 0x20ba03ac1c7021a 0x1ec421142418502)))) (q (q (q (w 0x7c411f88a6858f 0xac415784230e3a 0x14742ae859d0242 0x85428384ed032a) (w 0x1944062833b01f2 0x1c34419876b082a 0xf9424887630cee 0x66424882ce832b)) (q (w 0x1d42e681950efe 0x1d63cb810d038e 0x108a086c3bb0845 0x5cc10541958786) (w 0x137c03a419982ee 0x124437440758096 0x55c41886ef0166 0x2cc05a8014838f))) (q (q (w 0x12c26f81c6847f 0xbc4477407580ea 0xd6c46141c785da 0xb461d88558859f) (w 0xc7a11fc0a3047d 0xb0415e81770b16 0xec614183b08677 0x17b227ec48b0ef5)) (q (w 0x1eb41ae45038922 0x10ae232842a8a3b 0xa0c1d885590561 0x155647682b088cb) (w 0x1d6025845b00e9 0xafa2b9c02f0615 0x1ec046458b86b2 0x1d424587488b9b))))) (q (q (q (q (w 0x19e626987508bdb 0x12e03a804b0bda 0x14d203ac077010d 0x23722f6c3f70512) (w 0xcf421246b180a2 0xdda19ec3490606 0xd04212477f85c6 0x1e5e46081f68683)) (q (w 0x1e6619c83350869 0x1ac2c943418682 0x1eb6047809100ee 0x1ec602c805f0b25) (w 0x6e047801b0119 0x10920f9c1f30565 0x68c10e43f587ea 0x20be2068376903f))) (q (q (w 0x91e2618247095d 0x632234c5ad08d1 0xd34212418d85ae 0x54441d44c382aa) (w 0x20ce05d821a8b5b 0x108a41bc4a110fd 0xb9c3d747e38fc6 0x21fe06f837a9097)) (q (w 0x3f2453c34305f5 0x22ae02b815f01aa 0xdf20c6c2d90319 0x28c2ab42d986a6) (w 0x20b2461c0b51183 0x223e0fd8499111e 0x13ca46dc2e706dd 0xc441b580c10196)))) (q (q (q (w 0x23be1a9836491bb 0x12f2479c79306d9 0x9b440b45a78b4e 0x23de07682d8902f) (w 0xdb2165c2cb06b9 0x8c1b248fb819a 0x241e246871a91ff 0x241a381c14d0e05)) (q (w 0x1c7a483c70109a6 0x55c3d0490d8996 0x24460ab80f4921f 0x24561f7828309f1) (w 0x1c022d6c3ef0b59 0x120c38d4917890e 0x246e05686ae9233 0x247615b82b90609))) (q (q (w 0x226a48fc49f06f9 0x238c25349218572 0x3d2471c055123a 0xd0c1be47a38f46) (w 0xe1c1bd491d86f6 0xa041d54923892e 0x1e8c1b8428182ae 0x2496269871686e3)) (q (w 0x108a168c2d1055d 0x7d41584927828e 0x24ae26e87169253 0x1c42459c2911165) (w 0xf41bd47118892 0x2484388492d86ee 0xc142b587df0e23 0x3a417a83788ad7))))))) (q (q (q (q (q (q (w 0xd4c1c3892c9243 0xec1be492f892e 0x137c3de86e29263 0xfbc40184f50bae) (w 0x13d6382890d0572 0x1c7c37183ef0f79 0x2282486c4cb09be 0x1c5a450c353070a)) (q (w 0x122448d4933890e 0x24d62dd84a69237 0x24b249bc1430845 0x1eea23cc47108f2) (w 0x50415749398812 0x246626c89189277 0x24aa49ec2910421 0x1f7c21d49199232))) (q (q (w 0x15de2bb84c09257 0x1c0438280d910b1 0x123448683e50c8a 0x1c6c38f87bd0f3a) (w 0x175426984cb0952 0x117434887110b52 0x1b8c48c87090d96 0xe3c27a44a989be)) (q (w 0x246438486cb0952 0x13d603880908953 0xadc15c80550ad5 0x1bf425486030d96) (w 0x117434842b788b6 0x238c37e42b7856e 0x12a622984510d22 0x1e5a2b5c4830e2d)))) (q (q (q (w 0x1c322eac7150cce 0xadc38b84850952 0xadc48d87168953 0xaba254c4a90c06) (w 0xbec1bb464582a2 0x1c5c25489168ccf 0xb5c47742b7856e 0x12a61ab837a85af)) (q (w 0x1b2e06d805d01f9 0xd92371c4a30449 0x6a4110470587aa 0x1c4625188588e13) (w 0x122c386844f0ad5 0x1c6c48d89248ad7 0x24cc483856b8ad6 0x180a2b5c56b0e02))) (q (q (w 0x15fa38ac56b11c6 0x1cfc00780090026 0x26c054857e8f2f 0xdec17b858a8f3b) (w 0x8722c5c49f06f2 0x127c3da48598942 0x10ec0f4819e8f6b 0x55c3f8419f886a)) (q (w 0x73413385ce8fe3 0x215e04b88568b9f 0x842084c2450211 0x6f2122c795019a) (w 0x20ba010c021003a 0x4ba417c49b06ae 0xf4c3db41098212 0xbae19a82ea8f6f))))) (q (q (q (q (w 0xdaa471c7a710b5 0x122c33b47a38f46 0x13c0fa886291df 0x23c08e808a90c7) (w 0x1a1422788ee823b 0x5c4464468589a6 0x114c32d416f82de 0x14c4228866b02de)) (q (w 0x3b43e6416f8b8a 0x196e242867682e3 0x19ae34284870d01 0x17dc33580ad0cdd) (w 0x129c0b7865a8bef 0x5be34286810bee 0x3d22fbc0c70fe9 0x13c07d465b918e))) (q (q (w 0x5fe0bf84368cd7 0xf1a21bc289055d 0x1224340466f864a 0x5be0b7865f0d0a) (w 0x223a2b5c56b0c05 0xd4c4914603845a 0x19de1c589388cbf 0xb5a340c0ad0f39)) (q (w 0x128c47b42d7870a 0x5c625181708d0b 0x218a2f6c1470bd9 0x56c3d6479d82a6) (w 0x126411681c48f5b 0x1f360c188cc838b 0x179e2f388010c0d 0x1fd617380c106d9)))) (q (q (q (w 0x5bc0fb85d50a85 0x1756060836a8a87 0x1e021b6c2e706d9 0x120c3bb48018d26) (w 0xfdc1f8875290c7 0x19341f78658911f 0x23d43c04659911e 0x231e2428776911f)) (q (w 0x1d6c464c4850ea9 0x23de241875c91df 0x7ca382c3830e09 0xfc1bc41f382a6) (w 0xcc1bc49078076 0xfe425d490d805e 0x10941928422922f 0x1e7e0b7879e9233))) (q (q (w 0x1392437c16f10dd 0x5bc27444e582de 0x13ce0b784f289d3 0x13c2405c16f1015) (w 0x5bc29d44f182de 0x14f60b7853c8a77 0x13ba29bc16f0a6d 0x5bc29944ef82de)) (q (w 0xe0b780028a67 0x1f2a485c16f1215 0x5bc11147cb82de 0x7060b781c08447) (w 0x1c2a458c16f1161 0x5bc46e470b82de 0x23761a487ca82df 0x1d3a48dc2891275)))))) (q (q (q (q (q (w 0x182a491c6170712 0x248e49183870736 0x249639a838f0c11 0x1642233c28908cd) (w 0x164633785398a72 0xae090802b0245 0x48625289231249 0x19be398834d0be1)) (q (w 0x119c47ec8fd0bb1 0x24960a384678512 0x12b411081a30399 0x1742499c47108f6) (w 0x1d640098009001e 0xacc13c82229273 0x5440ca493b855e 0x24fe11582a6832b))) (q (q (w 0xde2388c0df0e21 0x20524a0c58b05f6 0x79c23749438452 0x1c262508708928b) (w 0x1cfa4a3c4830ef5 0x154c2e2473f890e 0x1b0624486c08aa7 0x199a4a3c4db128d)) (q (w 0x199e24b892f06a6 0x21c20d9c53d0365 0x26415e48718076 0x33423240238046) (w 0x24541b7446582ae 0x12143b2436f87de 0x140628085589293 0x252e2dd879311f5)))) (q (q (q (w 0x23fa382c3530e09 0x14f24a6c3d506a6 0x1e1a4a7c24d04a6 0x29413a49518f26) (w 0x1543f749538416 0x66c3f647ef82ae 0x1f2a4aac5c509fe 0x83a4abc25104b6)) (q (w 0x1e641a7495984ee 0x25760ab82b092b7 0x82a4a4c4511291 0x9dc419495f88ea) (w 0x25564aa84a69067 0x16ea498c03f1261 0xfc17d492b9256 0xa0c33484c092c3))) (q (q (w 0xdb2334c3ef019a 0x134c27e436d8f26 0xdbc219854e89fb 0x334141866907de) (w 0xd9405383e286df 0x113c27e876487c7 0xb1e16382b289fb 0xbea12fc25f0565)) (q (w 0x251c37a40398072 0x1c3a37ac4fd0eee 0x13f4431494784ee 0xfcc23584ba90c7) (w 0x10241c1842892c7 0x16041a8496587ae 0x1ddc4a4872c86a3 0x20242e2458189fa))))) (q (q (q (q (w 0x202602a872d894e 0x13643ac81570b02 0x13f43bb86150dea 0x160635188630ef6) (w 0x1d9230ac4fd118d 0x13a42a046a388a6 0x13a60fb804d008e 0x15062c086150d45)) (q (w 0x13ca2c0c0550611 0x1e2a30ac0c10196 0xf0c41e46a38452 0xee61dc84268deb) (w 0x1d66143827d0a75 0x1ddc2a080ad0e7d 0x13f43bb86c109fa 0x150619c87ca89fb))) (q (q (w 0x642339c673094d 0x564494419188a6 0x1cfe12c87588d83 0xcfe1b4833f0975) (w 0x6dc0dd81e10341 0x195c11388908343 0x75c0dd41b78dbe 0x17602e859683af)) (q (w 0x22123b2c22b0fc1 0x5d40e6477789fa 0x87c11082950532 0x7ec3b2477b89fa) (w 0x1f8603b80408ecb 0x1b1211ec23d097d 0x1bb241ec6c7098e 0x872376c4d909b6)))) (q (q (q (w 0x1b1a431c17702ea 0x110c35e4885898e 0x13f40e648918d76 0xa5e27e8296839b) (w 0x98a133c4fd04cd 0x13f4130426389fa 0xa8e27e82a284c3 0x19b2132c4fd04c9)) (q (w 0x13f4004466d89fa 0x3e27e800e8013 0x71a009c4fd0025 0x13f42e741c789fa) (w 0x13f627e89328b9f 0x86a463c0090c09 0x224c31d492981ce 0x14ea312c6250c3a))) (q (q (w 0x4c2cb493384fe 0x4c00785c69293 0x3c46349678012 0x4c2ab48c78026) (w 0x42409a49698012 0x20606a80810213 0x356004800f1291 0x252612682530a75)) (q (w 0x17724b5c25d0c41 0xa8c40f496d82a6 0x40e08181cc8547 0x73240fc1871285) (w 0x102150c2a50542 0x1722020c1a500fe 0x6962f9809f015e 0x7324b4c00f12d1))))))))) (q (q (q (q (q (q (q (q (w 0x7ec3844295852a 0x5cc46686868e13 0x24a60d3892892df 0x68c04c82490399) (w 0x13f4494821b0b26 0x250c37f81830542 0x1f6a124c1fb0cca 0x92413782650542)) (q (w 0xa5614c82948493 0x1b2a0c8c1910379 0x39c2e8439d873a 0x7ac23744fd81c2) (w 0x1b2e0ab80fa83d7 0x2036150880d0399 0x250e07380e10e31 0x25c61b5827709f1))) (q (q (w 0x25c00280db0171 0x25ce22987668173 0x25d63b384590e5d 0x23ea1e5c3cb0c3d) (w 0x102c30f44fb89f6 0x25de26c878091f7 0x24561f7891506d5 0x25ca456c0591159)) (q (w 0x1da24b9c4870922 0x25cc246849108ae 0x25e4269897292f3 0x25e6246875c92e7) (w 0x24524bdc1430fc5 0x132c3c24915819a 0x25ee1f8897a92fb 0x1e0a4bfc4910ecd)))) (q (q (q (w 0x220c07c4981898e 0x260e2b783069107 0x19921b6c36d0a0d 0x111c3b7466592de) (w 0xf2a4b7c72f05ce 0x12343c043cb87b2 0x261e0808718930b 0x165a435c86b0579)) (q (w 0x3d24c4c0e101ce 0x13643ad498b8282 0x263e26d86f6931b 0xc1a499c2791265) (w 0x31c4c54991869a 0x19ae0aa866a9317 0x31c1fe813b0f45 0x26560ec808c9327))) (q (q (w 0x18da4cbc4950d85 0xa5442c4999877a 0x8cc0fd81a90f9a 0x24007857c8467) (w 0x152410347cd8026 0x136c24386f68a93 0x52c318499b89a6 0x267e1508134933b)) (q (w 0x3f24cbc4d3132d 0x3e24d0c23101ae 0x1544894045808a 0x97a4d2c1571347) (w 0xcb212fc0550296 0xe24388401f803e 0x1c461c1894c865b 0x2592384c2290e11))))) (q (q (q (q (w 0xe1c333415d82ba 0x20600580808ccf 0x22b23cfc8cf0f3d 0xc6c04048ad82b6) (w 0x2536063897a8103 0x3ea4b2c17504c9 0x23ea4bdc15300a2 0x11443b348fb8806)) (q (w 0x1dba4d3c4d30922 0x1e1c3b389a98886 0x3ec28387930922 0xfbc4d3872f00aa) (w 0x185c269899b02ae 0x269e26987830eb6 0x1dbc3c384510e5d 0x1e9c25f8277110e))) (q (q (w 0x16643b380bb0f26 0x5442d684910fc6 0x8ac0528637077a 0x134c3c183ef132e) (w 0x12444ba45ad9336 0x221e26986a505fa 0x25bc13889990741 0x1e0c2488767103e)) (q (w 0x134c2d6861702ae 0x1a9444389971336 0x1b743ad85ad134e 0x20321d0c4d909a6) (w 0x1dba2d6c2a11102 0xa0c2a7819b0896 0x1d9c1d084590d4a 0x134c3c183ef0922)))) (q (q (q (w 0x112e269898d1336 0x174c3f987871351 0xe8424887bd0ece 0xfbc4cd844b0e5e) (w 0xe8626987830eb6 0x66c10786630875 0x131c26c83a08897 0x11660a580f48743)) (q (w 0x153e0a881570be5 0xe8211ec23d0381 0x39c2d04663890e 0x4c00482c08f7b) (w 0x124c3b3480d801e 0x221e26986c31103 0xdc23d1c0c10f45 0xda2014c0cb0052))) (q (q (w 0xdaa175c56705d6 0x221a175c2eb0196 0xf6c4b445678886 0x134c3524887879a) (w 0x25d6269861692df 0x22424cbc4890d59 0x10c621884850912 0xc0440145678ace)) (q (w 0x5dc0ba82209123 0x266624485fc82eb 0x1ae24cdc07d011d 0x134c3ad49a78912) (w 0x5be1a4816e9357 0x1432043c05f010d 0x96429d49839306 0x1224442453b849e)))))) (q (q (q (q (q (w 0x26be0508604935b 0x94c10381d10565 0x26c6263861a840f 0xc7c00780130575) (w 0x19ca16fc2df05b6 0xae41b449b382ae 0x11c174878e8573 0x116065804485d3)) (q (w 0x16ea174c0cb05d1 0x9f411149b58762 0x231a4dbc2b3055e 0xdaa4dcc3cd07b6) (w 0x141446549bb87f2 0xda2465c919084a 0xd541b244418882 0x25442cc4355879a))) (q (q (w 0x26fe4a88506937b 0x121436b49c181f6 0x194624286508daf 0x1cba4e1c4850ddd) (w 0x3ea4e2c5ef00a2 0x152407d49839306 0xc1a4e3c2550a93 0x121434e48239046)) (q (w 0x272e242860e9393 0x13ee0cd82e709f5 0x271a4e6c097016d 0xafa4e3c14b02fa) (w 0x19ec3a049cf863e 0x24ee29d893a93a3 0x274e1a583c1084d 0x9fc4eac1ef0561)))) (q (q (q (w 0x124279493b9276 0x1e8c0148311069e 0x109448c850501f6 0x9640f9402987de) (w 0x141446c834f0f96 0x15842cf84251232 0x1e9c46885c50b86 0xa1c4ea41f387de)) (q (w 0x108c13b8272869f 0x1e860a687a093ab 0x15d24ebc1990cc1 0x167c48c850511b2) (w 0x1d642dd85c30f4e 0x1f4433984a703e2 0x131c42749d987de 0x1f4439f895c93b7))) (q (q (w 0x224407d473f82a2 0xa1c45f895c9123 0x213c212889103e6 0x1a441b384c70d52) (w 0x171428885610d42 0x167c2dd87a70f26 0x25762fd81510b86 0x270a29cc539078d)) (q (w 0x1e9c46c49c389b6 0x170c2cf85bb13bb 0x234e1f788d293bf 0x1df231dc0a70c75) (w 0x141448548cf919e 0x15843d3859f069e 0x16ec2e189df04b2 0xfbc25389d90b8a))))) (q (q (q (q (w 0x2b435d49d982a2 0x161a4efc4850912 0xfbc21288d9066a 0x1e4c3d3833e866b) (w 0xcd61f783350b32 0x18cc24480b30d75 0x1c34263876b13b2 0x12144e489c30ec6)) (q (w 0x9640f882b2867f 0x16f62de84a68b0f 0x278648c870d8b3a 0xb824f1c3ef02a2) (w 0x29c30742e180d6 0x278c31989e102ae 0x131c3b583ef067e 0x265a19fc4851386))) (q (q (w 0xfbc4a8499789b6 0x278622886e69387 0x3d20f5c1eb0975 0x1bc225dc8c50c2a) (w 0x1e4c19f87870886 0x278e26d84a70b76 0x278a272c4e50ac9 0x27822b2c4b111a6)) (q (w 0x15962b2833f09b6 0x1e1c4f0c4430d3d 0x27962dd879313c7 0x27644a884430ee5) (w 0xcfc26388cf13ca 0x15ac2dd87a70aca 0x170c2cf89d301e6 0x122441e49e5894e)))) (q (q (q (w 0x12c44f283ef015a 0xf9c1da8422907b 0x279e263873293cb 0x170c2cf891913b2) (w 0x279a4f4c72b094e 0x20f434a89e907de 0x11442b280f30ad6 0x75c3e8483d867e)) (q (w 0x278431d879f03e2 0xd241b487870602 0x1e4c2e28531067e 0x15942dd87a7107a) (w 0x129c2e1859f084a 0x29424486b283af 0x131c41e81d70c56 0x75c1f7863a83af))) (q (q (w 0x18ea0ebc83d098e 0x75a31dc3ef098e 0x27a20ebc33f08a2 0x276430d88c502de) (w 0x144426388cf12ba 0x10944f287a70b8a 0xae42e1859f1232 0x114425385bb0f26)) (q (w 0x5be2b281d7067e 0x2314188861501f1 0x186c3be89d300aa 0x131c4ae87330e3e) (w 0x167c4f285c50a22 0x11441f683ef0b86 0x75c19f816f094e 0x278c34a416f8aca))))))) (q (q (q (q (q (q (w 0x18563c9833f08a2 0x181c3c384430c21 0x2cc359471f8f26 0x1c7c404862b0912) (w 0x185422884a70b76 0x16ec0b781d7067e 0xd9c4ed416f894e 0x2024399461582de)) (q (w 0x131c22883ef0c36 0xcfc0eb816f0c2a 0xb9c221863482df 0x129c2dd879306d2) (w 0x15940b78151014e 0x29c31541d7867e 0x15940b7815103ae 0x26620ebc33f08a2))) (q (q (w 0x55c0a885f30166 0x75e2b2816f03ae 0x75c2b281510c75 0x75c1f789b102de) (w 0x5be2b2816f02ae 0x14ea0ebc2930981 0x114c0b7433f917e 0x136c356456593be)) (q (w 0xc0c00b82d28c2b 0x2cc315463b860e 0x136c300471f8d66 0xdaa3e8c5650f3f) (w 0x129c2dd879311a6 0xdae25887d1019a 0xda4219844d0c21 0xfbc14185530982)))) (q (q (q (w 0x1e4c263816f0c36 0xdac25385bb0f4e 0x1714288890f0aca 0x9921b4c36b094e) (w 0x7ec114826f0546 0x114c30742a3893a 0xdae2b2816f090a 0x7cc2ba88bf0e7d)) (q (w 0x1e9c2e2856113ca 0x24642dd87930572 0xcd425385c30b3e 0x254422f86b283e7) (w 0x5bc24484a70b76 0x171428888908867 0x167c21285bb0f26 0x11ba2a9c4a70b86))) (q (q (w 0x16443878917050e 0x154c17580290b66 0x1db42638773066a 0x109421189190866) (w 0x1e4c3d3859f0572 0x17142dd85c30a22 0x198c2588997094e 0x26b2014c56706d6)) (q (w 0x190a014c02907de 0x8a405d80c70492 0x16ea124c4b10cca 0x1bba15cc4a70b0a) (w 0x5bc26d848508a6 0x92626d824885d7 0x1b844a881f3059d 0x16ec3d388cf06d2))))) (q (q (q (q (w 0xa426382eb094e 0x259410d42cf86d6 0x92c4d982770fb6 0x1ddc25a43358452) (w 0xcd440a81990306 0x2ec16784338452 0x167c21182b9075e 0x5bc17584a70b86)) (q (w 0x1682167c02906d6 0x1bec05a86290146 0xbae26386590dc2 0xa8c4d9827710c5) (w 0xa8e114849d0496 0x6640c188130cd9 0x8a40fd82a3102a 0xa8e07087bc8333))) (q (q (w 0x60c18c82a11251 0xf6c40a85170146 0xa8c2198335079a 0x1a243708229016a) (w 0xfbc17584c70cb2 0xda40b78367059e 0x1b5a167c02906d6 0xda436c816f088e)) (q (w 0x22440f94335859e 0x16ec3c985c50a22 0x129c2e1859f084a 0x10ce26d86f083e7) (w 0x8cc42c89710df5 0x131c12484330352 0x5bc11482cf06d6 0xa4258866503f6)))) (q (q (q (w 0x18d40f987728467 0x233c15c80bb0e12 0x129c2dd87a7098e 0x1714288819883e7) (w 0x7cc1194199894e 0xcd405982cf06d6 0x1c220f9c16f0052 0x66432c87730546)) (q (w 0x2d40f983ef05d6 0xda40b78367066a 0xa6167802906d6 0x179405087b10f59) (w 0x5bc26d86270c86 0x5540a1814d02ae 0x1b9a014c36b0052 0xa4464416f89b6))) (q (q (w 0x203a0f9c4d90333 0xa44d3423385ce 0x2cc4ce88088493 0x1a6c39380ad0c1a) (w 0xa612480290dda 0x136401484510331 0x66647384a68053 0x892124c345011d)) (q (w 0x2d42e442a381ce 0xbae02688a8859f 0xa6014845303e5 0x3e20f9c94b094d) (w 0x91219ac0c70276 0x204427842458506 0xdae242857a86d3 0x263a151c1ad0545)))))) (q (q (q (q (q (w 0x13bc29f443389a6 0x1544e0444783ee 0x145e1a4890a88df 0x17722a9c27d0f95) (w 0x1a322b2c15102b2 0x12fa2eec6a90506 0x120c3bc45e58516 0x18d624486be8c53)) (q (w 0xbea32cc4550095 0x18a43ba466588b6 0x1df4263877d0996 0x1a2624187748cdb) (w 0x1b661a9838306ed 0x18d2370c48f0d7d 0x1bc606f84a30f16 0x9dc25e85bd0ba5))) (q (q (w 0x18d22dec4630de2 0x16f636d85bd0456 0x24c41a1843f0cc9 0x87c23f837b06fa) (w 0xe3c11880df0946 0x111424587628687 0x64c231817f0eda 0x134c3bc834304ee)) (q (w 0x1db42d3843882ff 0xf941bc82e3087e 0xe3c06f846302fe 0x5fe1a182770326) (w 0x5fc11081fb0dc1 0x128c11884d30ef2 0x16f43ba417f81be 0x1f3a0bfc6db02fe)))) (q (q (q (w 0x1cf435f86d9125e 0x18a43ba848d091e 0x128c33e84d90ef2 0x1dd21a1c6db0e9a) (w 0xb7c382443989aa 0x121c242873d0ec6 0x137434444398872 0x101420084390ef2)) (q (w 0x87a1a1c74d0686 0xfdc13b865301d6 0x128c23188cf097a 0x1b2c3794439896e) (w 0x50c07d429b8536 0x1764288829b0ca6 0x196439580550872 0x1d34116845d0d42))) (q (q (w 0x110c3b6429b83f6 0x3ac1c082e3086a 0x233c1f283f70ca6 0x129c2dd87df0f4e) (w 0x121439e876306a6 0x118c14d8775090e 0x1d5c25b874d0946 0xd0c31a829b8c26)) (q (w 0x1b6c3a6866d02fe 0x134c24787788873 0xa6c21c87750d7e 0x1d34336817f0686) (w 0x13743ae417f8db6 0x10921a1c48f0537 0x104c17d443982b2 0x16fa21fc37b06fa))))) (q (q (q (q (w 0x2612222c47108ea 0x72c08343a18742 0x1ba401486ea820f 0x54c0a085de88ff) (w 0x41e008810689ab 0x1ada2d3c03f0449 0xdda2dec6b50cc6 0x121c38c45bf85da)) (q (w 0x18a6243874e8ba7 0x16fe202838b0b7d 0x179e3cd85e70d29 0xd720dac0550369) (w 0x168c28880fb002e 0xaea00bc59b0f56 0xd921aec0ed01ca 0xc4231ac2df07a6))) (q (q (w 0x78410746538766 0xaf415f83768cb3 0x1b4c33186d08ccb 0x19f612e87c28cdb) (w 0xad4094844f0389 0x241c0d38871098a 0x37c110882d0d02 0x48424c823103f6)) (q (w 0x212a090c0f30e6a 0xfbc42a85a50786 0x21c439d81390fd6 0x1a0405c8221035a) (w 0x8c424c87c3014a 0x137439b81fb040a 0x6543e141298242 0xfbc10288e30b32)))) (q (q (q (w 0x1cdc26f86e910aa 0x132c3a2812109ba 0x16640ca8854838b 0x137c37487c312a2) (w 0x129414f82050e76 0x1cdc3a283ef01e6 0x4a4265812109ba 0x8840d686808243)) (q (w 0x192a094c1fb01ae 0x8c40908129038a 0x95449241218932 0x7161a687fe8253) (w 0x48435a848f10a9 0x8c60a983fe8243 0x116214fc3f90f0d 0xa439b42b586da))) (q (q (w 0x1034463436d8cc6 0xa42de43ff8822 0x70c4a944c58d6e 0x5de0e5817302ee) (w 0x5da2d2c4930af5 0x12c42478661046e 0x16f6269868682ef 0x5de2fc868302ee)) (q (w 0x1a1a344c4870ce1 0xa0c25e46b78906 0xcb4453837c8d97 0xe241a984a301be) (w 0x122434086608db7 0x5cc21746e1801a 0xf64214417382f2 0x5dc24386e082f3)))))))) (q (q (q (q (q (q (q (w 0x122438c41778bf2 0x1a0c26b868687b3 0x10be0bb8489091e 0x1dfa26bc48d0d0d) (w 0x9ac4eb46e187ca 0x135c33846eb8cc2 0x5dc11a86eb015a 0x8d621786610bf2)) (q (w 0x1d62217c4910af5 0x147421044d78fce 0xa2e14584bc8a3b 0x9d22fcc40710e9) (w 0x72c0e189d70166 0x3ac2d641c38cc2 0xe3406c87dc8397 0x1bae12b82d084eb))) (q (q (w 0xf8a378c38306c9 0x584040439b8736 0x101449640818816 0x1bee200892c87c7) (w 0x21ca39fc4830c31 0x7ec113829d0076 0x34406d85b08077 0xd2c1df84268e9b)) (q (w 0x1d8e20784a88eaf 0x21823b6c0551169 0x2423b9c49f05e6 0x7a093c08b024e) (w 0xc8c169477f83b2 0x9740a782b285a7 0x1eb620084a88647 0xeb23d8c40f05bd)))) (q (q (q (w 0x1eb4200809908e2 0x10244a0409986a6 0x1f4620c829a8f7b 0x23fc4e68099016d) (w 0x2661ab83c90706 0x223edc4830d85 0x10920e3c1c705da 0xf0c3e141b5836a)) (q (w 0x122c35d47dd86b6 0x37406986048d77 0x203e1ed836481a7 0x20461a6882912f5) (w 0x1992409c0bb1105 0x162e2c580e901c6 0x1f02332c005016d 0x5043fb48298336))) (q (q (w 0x128c07588748fef 0x212e24186c4907b 0x1aea430c4df0d85 0x41446346bb889e) (w 0x1316262884a90c7 0x1f2a441c9b91095 0xffc3d24891917e 0x92c21b86ac914f)) (q (w 0x1f7436284b509b6 0x170c2b0859f0846 0x1f0c09f84a70b8a 0x136c425413f86b6) (w 0x3ac25183808fbb 0x134023880a9153 0x21fe251887e916b 0x125c1c3835306ed))))) (q (q (q (q (w 0xfdc14484c09193 0x103c20988c68983 0x38e0718604919f 0x234e1fb81430849) (w 0x214c36184510d99 0x7ac25f48e38962 0x72e0ad81ca83d7 0x10861f983490841)) (q (w 0x1ca452c05f1149 0x121c3e1407383b6 0x241e17b891e91cf 0x2242487c80b1195) (w 0x74c3d3828d0e1e 0x155425389b30b76 0x22461fb81430512 0x22ee25388bb0b75))) (q (q (w 0x1a2c0d3822f0321 0x73c07d804300aa 0xa4c14887cb0d56 0x1435f86af1176) (w 0x1e9c14685c50a22 0x1b12002c4a70b76 0x141d9819189b6 0x224435683f70286)) (q (w 0x108c35786bf0692 0x234c1fb81431232 0x8040728220800b 0x8430242938946) (w 0xf0c0c840218526 0x245e1dd894c8323 0xdf43edc4970fb5 0xbc447186c5123f)))) (q (q (q (w 0x1b12494c353070a 0x3d23edc8e30fb6 0x5044a0c3b10a0e 0x1b1424188610d5a) (w 0x17f447c86ab11c6 0x24a407486410176 0x21861a986b3070a 0xffc4a5c2d50615)) (q (w 0x1f6c49688610d8e 0xe141788929005e 0x247a1ffc3530d66 0x1b1417883ff01ba) (w 0x1acc1c2835311c6 0x34e05580d287ff 0x203a1f5c3eb0f95 0x120c36686c505be))) (q (q (w 0x1e94453891d081a 0x34c1c483530936 0xb7c255813e8f4b 0x1b1436689b906ca) (w 0x233c35c86410906 0x1e9436383e50802 0x1b341b282df05b6 0xe2424186c51372)) (q (w 0x114c345413f86a6 0x110c35e843b0336 0x1aac17181990d9a 0x4fc0ccc32d06f2) (w 0x66209fc0d30712 0x22ea0ccc38901a6 0xf9420986410522 0x247425186ab0332)))))) (q (q (q (q (q (w 0x34c1c48353027e 0x214a069c7a50d8e 0x34c361813f8d76 0x66605889ae81a7) (w 0x24bc32f80970579 0x9cc49342919192 0x3a407142bd87ee 0xe261fb893681c7)) (q (w 0x4fc36183db1095 0xd9416d86cc8957 0x12ac09f86c306a6 0xf3e1e788208957) (w 0xde423c82f5118e 0x1432088cf01d2 0x12ac1a9819907fe 0x17f425385c30b3e))) (q (q (w 0xffe09f86c301a6 0x15e2332c00b0cc9 0x274c02686bb8e16 0x231c0e383330d66) (w 0x53433086bf0d5e 0x1b1c18d88828d8f 0xd4c1bd84a30d56 0x144407d80bb06f2)) (q (w 0x534282865b0b8a 0x170c2cf83ff0c46 0x12ac09f86c3094e 0xeb218dc0d30bfa) (w 0xc6c3d2c3650046 0x11c425186ab0d8e 0xd4c330837906f6 0x170c2cf85050956)))) (q (q (q (w 0x129c2e2851101f6 0x188c0a6865b0176 0x199409f86c30bfa 0x243a18dc0d307fe) (w 0x2f447186b3009a 0x233c24186410d8a 0x3ec013831b07ca 0xffc311814d0cb6)) (q (w 0x17142e185110b3e 0x17f435f86af094e 0x12ac09f86c301a6 0x100420288c68637) (w 0x1b1e25186aa87ff 0x17f405d80c510ea 0x4ec3edc65b01a6 0x4ee06986c30bfa))) (q (q (w 0x524021899b0bc5 0x17f432d80f70272 0x129c2e2851101a6 0x178c0b2808e8293) (w 0x203e1a2804300a2 0x3ec09c88570211 0xdfc1a286b3101e 0x14440a480bb06f2)) (q (w 0x4ec32084a70b8a 0x42c36180d30bfa 0x1ae41ff813f118e 0x42c04c84ab0636) (w 0x26618d86b901a6 0x10a432081390fb5 0xf5c06985fd02ba 0x1ae41ff80990c46))))) (q (q (q (q (w 0x4fc36184ab0636 0x104081812e8133 0x56c0748077115a 0x40e14189b28083) (w 0x10633080410331 0x178c2cf88d30c82 0xb8c18480430d62 0x15c42c0868b0606)) (q (w 0xe0c35c84a70b86 0x34c2fe83870d86 0x42604c83850d66 0x196c4e9833d0d75) (w 0x424311814d0a0a 0x13417188a90d56 0x1afc35783090606 0x15c41c286b306a6))) (q (q (w 0x170c2cf88d30c82 0x1b0c06985fd094e 0x2641c186b9070e 0x67c22686bc8213) (w 0x13417f85250e16 0x1094345802711aa 0x202432d89d301f6 0x1acc35f86af029a)) (q (w 0x1f7c2e28511070a 0x129c2e1859f0b76 0xe1c36180d30bfa 0x42404c83830d72) (w 0xbd4431812e8213 0x66402080e900ee 0x10c02885e302b6 0x234c32083850d66)))) (q (q (q (w 0x17f425385c30b3e 0x1ae41c386c301a6 0x42431180990706 0x1bc04386048083) (w 0x4d40808297115a 0xf3c463807d025e 0x1ab42f1838108e2 0x55c0aa80bb05c6)) (q (w 0x3ec07b83070272 0x1acc1a986610082 0x15c42e28511070a 0x170c2cf88d30c82) (w 0x1b0c06985fd094e 0x2641c186b9070e 0x4d2020c1090c46 0x231c0cd807d12b2))) (q (q (w 0x11c424f83cf0d7a 0x2ec45483810d56 0x3dc17185e30272 0x15446b866b1012) (w 0x42431180410d16 0x17f41a988d30c82 0x13fc1c286b301a6 0x167c2b885c50a22)) (q (w 0xe0c35c84a70b86 0x10604c83870d86 0x21e03e8373068d 0x3dc03580430111) (w 0x2260ad80bb01c6 0x40417a801b0c09 0x21c044812f0702 0x34c2fe835300fa))))))) (q (q (q (q (q (q (w 0x1b0c25385c50a22 0x21e0ad8099070e 0x2260ad8089025d 0x41404480770331) (w 0x34c2fe8087118e 0x1b0c25385c50a22 0x1041a685e3070e 0xe1435983830d72)) (q (w 0x113417d40878132 0x23c044c07700fa 0x1d6445f82b081c7 0x43c20d82590a76) (w 0x22404580690222 0x22a407181630d5a 0x202c38580950d56 0x1a2c0138043009a))) (q (q (w 0x196c07d85790aea 0x188c0a685051012 0xd4c35f86af010e 0x14442b080d30bfa) (w 0x16ec3d385c50a36 0x1b0c25385c30b3e 0x178c1a4834b070e 0xe0c35c8041069a)) (q (w 0x21e04c83850d66 0x6a44b081670491 0x232c1c080210c46 0x1aac40584a3045e) (w 0x9c05e8043009a 0x1ab434580bb018a 0x2244404865b01f6 0x19041fb8143000a)))) (q (q (q (w 0xd341a485e3010e 0x14442cf80410696 0x1abc25385c50b86 0x34c2fe83530d7e) (w 0xe0c35c83850d66 0x8604c83870d86 0x64431181671149 0x1aaa020c0e50c0a)) (q (w 0x1a2c3568041127a 0x210c1a488910bc6 0x234c1c489190986 0x1abc1fb8143000a) (w 0x171428884ff0d7e 0x2ec25385c30b3e 0x21e0e982b08083 0x232a044c9b5094d))) (q (q (w 0x1cb42fe40e391aa 0x2641c386c301a6 0x1abc46a88b50203 0x1acc06985fd0d7e) (w 0x2641c186b9070a 0x1b0a082c0210642 0x42604c83870e1a 0x2f42cf88b501c5)) (q (w 0x1904253865b0b86 0xe1435986bf0d5e 0x8419083870d86 0xe0c35c814d0202) (w 0x43e06985fd0132 0x41445a81091195 0xe1435986bf0d5e 0xe0c35c814d0202))))) (q (q (q (q (w 0x41606985fd0132 0x1afc357810901c5 0x8419083850d66 0x2641c186b9029a) (w 0x1af2088c0d30bfa 0x22a422682e3033e 0x16ec05f87df0d56 0x44429284a70cb6)) (q (w 0x404023810f020a 0xd4c0a688090d16 0xe1435980d30bfa 0xe1c36183830d72) (w 0x10c436141058132 0x12087c099070e 0x34c2fe86410e1a 0xe0c35c83850d66))) (q (q (w 0x1604c83870d86 0xcc002815b00e9 0x2641c2810f05f6 0x41431180710626) (w 0x1dc04640058042 0x6640ad8071021f 0x8601081050c46 0x196c1c080c50d8d)) (q (w 0xd4c32081430082 0xe1435980d30bfa 0xe1c36183830d72 0x1601080050132) (w 0x178c0aa80510201 0x1acc06985fd000a 0x2641c186b9070a 0x1afc4488614800b)))) (q (q (q (w 0x50c48c83490d5e 0x4242fe884b11a6 0x1ae4361800507ca 0xe1c1c286b30706) (w 0x662010c0d30132 0x1063118071021e 0x26cc2c88575067d 0x1e9c38785550906)) (q (w 0x40620f84a70b76 0x15d412d853b0b21 0x1a2c22986cc820b 0x242c08282b30446) (w 0x107c2e285610aea 0x129c2dd87a711a2 0xc841a48101050e 0x1acc0108641119e))) (q (q (w 0x1ae400283e5070a 0x2641c386c30706 0x1afc1ad80d30bfa 0xcc2080c6ad0d5e) (w 0x188c082c07106c2 0x402088c3af0a0a 0x178c20f81110fba 0xf9408485fd0986)) (q (w 0x233c1c386c301a6 0x1ae400280210c82 0x2641c286b30706 0x55c30a86c48203) (w 0x17f408084230906 0x1b0c1c186b901a6 0x4241f28099070e 0x5340204101800a)))))) (q (q (q (q (q (w 0x233c08084250272 0x130c2f180210c82 0x1ae400283e50212 0x2641c283830d66) (w 0xa42002c0d30bfa 0x861a9838711fe 0xfd2020c1690851 0xa0c36040998692)) (q (w 0x3de2f380f681a7 0xcc2080c4d90e6d 0x1d02036c2dd00da 0x4462418109891a) (w 0x1e0a097c4830e31 0x195209dc745090e 0x15fa0a4c64b090e 0x12841514169891a))) (q (q (w 0x9840c488988323 0x50430e4199852a 0x92606d8836845f 0xa4630486630c15) (w 0x1b0a14ac48f0f01 0x198c3a74297890e 0x7ec11d42a38e82 0x25a211dc2250436)) (q (w 0x1a9a16ec3c907a6 0x28c16742fb8906 0xbfe0fa8322859f 0xc0e46280451015) (w 0x2372184c49b0bf1 0x246421184250766 0x5841cf89a08637 0xf241e9861e8647)))) (q (q (q (w 0xcfe24383a0867b 0x20f21b9c0df0e99 0x2b416743a18812 0xf3e1c887b6859f) (w 0x23921abc3570df5 0xa640cc43f58946 0xffe24f858a8333 0x16b20d9c4630365)) (q (w 0xc942c8441f82b6 0xa3e1478658864b 0x3da218c1551021 0x198c39c40f781e6) (w 0x3ea28dc7490957 0xd2c1dc4525916a 0x11c06784f28773 0x1ba2067c0fb009a))) (q (q (w 0x162e37b84f3890e 0x24b22c8c66312f1 0x1ef22d6c49b080e 0x5842db80fd0066) (w 0x36606c8275071a 0x58633180290e75 0x9d631680290c71 0xe3635380290d2d)) (q (w 0x139418382d30609 0x14442d189dc85a7 0x26c2cb44e58a0e 0x18c02e45b78152) (w 0xcfc227881a80bb 0x178e227884c80c7 0x22622f3c4df0f01 0x133c3ae45f990d2))))) (q (q (q (q (w 0x181605688768bfb 0x1856302845d0f01 0x2252311c1fb0fc9 0xf9428e8641889e) (w 0x18e4486866f077a 0x2942db805700ba 0x26c3e8875d01fa 0x18143c0838f046e)) (q (w 0x2b43a180630ea2 0x17406e85b680bb 0x2b43a180630ea2 0x132c3e9842280bb) (w 0x1da416587ab0b36 0x113c39887d10eba 0x1d741de813902be 0x190438342cb8fa2))) (q (q (w 0xb2c2f8866f00a6 0x1a9c0528639077a 0x1d7402e81390c2a 0x1cc405687430fa2) (w 0x18143c0845b0f02 0x13c405f865a80a7 0x144446285611276 0x1760a584a70b8a)) (q (w 0x14fc396804903ed 0xa3c29d84ef09e2 0x2fc2b084ff100e 0x171412782590192) (w 0x55c25381030112 0xadc04480c900ba 0x1543c44049841a 0x226246806280bb)))) (q (q (q (w 0xaf2081c3f70755 0x167c4ee42bd8512 0x1912165c5590abe 0x33c188451d8506) (w 0xd2417287fe819f 0x16de1f387ae8a7f 0x18162ba85b303d5 0x131609f84c50d85)) (q (w 0x15e214bc13f052d 0x1092292c8350a4a 0x26429246158692 0x1312292c71d0772) (w 0x1614b86b5000a 0xa5e0f081e70879 0x10f60a180c701e9 0x1602262c1430a49))) (q (q (w 0x13ba292c34b058a 0x14442427f84fe 0x1609f86c31096 0xe2020c3d70081) (w 0xc7c0e34039868a 0x13be2438734827f 0x246421281d30a81 0x130445f870f051a)) (q (w 0x15843d3859f086e 0x15542e285bb0b86 0x1221bc289028e 0x9ac00245418912) (w 0x155605188e084d7 0x14a602a82e70a51 0x256a320c3910615 0x109428289190b52)))))))))) (q (q (q (w 0x170c2e0804f0b3e 0xfbc0a684a70e5a 0x1cc40c686410eba 0x1c6c3bc81890a52) (w 0x186435380b30c72 0x1e142fc817b00a6 0xc401f81930076 0x1bfc2cb81ad0ee2)) (q (w 0x1a1c13080a303f6 0x6da01fc693044e 0x13e36f86571312 0xec3c2803f1326) (w 0x98405186ff0b2e 0x18e40fd82270d0e 0x14c30c86df0166 0x13c1fe82b88077))) (q (q (w 0x86c3c280bb016a 0x1b7c0fd822710e6 0xfc0d58554807f 0x179c36f803b0532) (w 0x1d4407685548077 0x24c41c1875c807f 0x8840cc85550096 0xd4c251803f11be)) (q (w 0x89c0fd803b0ea2 0x186435386870dbe 0x534404403b80a6 0xd5c1f1800e807f) (w 0x9f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,212945636025492529259076435972),(2,1474612),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,13023815693936053395461),(13,87970662170757),(15,108313439338637),(16,9187478468785342161058),(17,896324638614970502),(20,139102516093015),(21,86441664369572614550798343),(27,752189108433027207),(28,126457260597391),(29,76170185817991283435601974),(31,4464548955136492544025),(32,8302034751048125751441),(34,10330568516987066195975),(36,314473343895676560885011423257),(37,8412530502476195242009),(39,74357239914028594649202823),(41,138550613057660),(46,29319919527911915526553625),(48,74960817123383302285303928),(49,138546787311701),(54,990909029768372357),(57,918838238302544004),(58,5903674255651797794951),(64,8301967165713808564359),(67,11806208975238846586912),(68,16912146517),(76,12986944720490987782175),(92,954863736786706567),(103,46525130010742826557783018533422366745),(105,96718751479049957876768785),(106,1135026966690889852),(108,557138005042184789482498416793),(113,65803925514002631188444720421774032925),(123,10331077493571463618582),(128,139102448779348),(129,4685909894467776938015),(130,8117544790663089070225),(131,89620802142363),(132,136353669947512),(134,12987070831177568526368),(135,720663361285619847),(136,16644735101),(142,86321394729096),(144,1121512867729973332),(147,1004390137809961096),(148,4685909879623765975069),(151,1116972980930379901),(157,139654621462654),(159,8043748803320638677191),(164,136353670217758),(174,1013428127953838237),(176,1139537157682937943),(180,954843394345042045),(183,139101643276352),(184,7932928714643804070023),(185,15369535651),(186,1107986675685154966),(187,12886237208),(188,8302034751047588905117),(191,7181353014),(192,269902968788186869195566759980),(199,1026919682362613892),(200,8523251546600273862791),(202,12987070831177568362525),(204,8449478085502700003490),(207,108209708004933900502892550),(208,732949363068065805943653335046),(210,815235104430587928),(215,1035923583082487942),(217,4095636594410358423596),(218,240188780329932554224498057238),(224,307041168527758110209454997532),(225,9298118385435709562932),(226,29319919442341872734969864),(227,8043748802220925706402),(229,549710363957796167558068674705),(230,102266259734690),(235,14093884489946221633567),(245,14094960859603549274190),(249,544983388365709337),(254,3394583752916427022344),(257,9335160511064274591891),(259,11807303351597028188192),(265,11252991316006586122306),(266,18740379517029239962648584),(269,855785096552431766),(273,14905446628855839596585),(279,5829873724570430832665),(280,11806208974137992618001),(281,99135717629532080812924953),(282,1335320),(285,5030646706240392600735480630411414),(286,63473212971790566438557358302467293212),(287,117110136160284),(288,19647073881740212246355976),(290,15237582609869884022809),(291,138555311210687),(292,8523224525002509590663),(303,22065294554938933353095193),(305,851279847053607069),(306,1139514621721690274),(307,1139514621251829917),(309,139101174472756),(313,194072325898302),(314,5755942663877466685468),(319,117571946960034927953240108),(320,314466089898014497342797111321),(325,1720444884026351671),(326,1720444882952609823),(327,1396185707164606511),(328,1139528367697231896),(329,968375087236694163),(330,138555109081141),(331,1612345296145489967),(333,138555176222816),(334,1148524020133961878),(335,12618144960200965808201),(336,860288145685758111),(337,1139547059529613432),(339,9076626847213997645974),(346,31133049917344035582976022),(347,1491011),(349,887298196832829572),(350,572010485164548127),(351,950348591616016516),(352,124804368744580),(355,29319919527907518755242016),(357,1445725305884500000),(359,117110136160280),(360,2398355985748178763798),(361,54500376276137908035091755152999235588),(363,1031445275377049801),(364,9076770979996407218326),(366,8302030245798761267240),(367,1031444175731146949),(368,68916298890444174362026125),(372,3468379739159299039239),(373,12101519016052702519301),(375,1040453574143418569),(380,1035945575865450695),(381,138549740380200),(383,11806479192864413949969),(385,983009019209995691255138557970),(388,1148541614467752086),(392,15053020595190753755202),(394,923326993851793540),(396,932334193106534532),(397,479138343962291102634094280808997119688736),(398,986377388634980484),(399,119860593524899),(401,9187491959239500570760),(402,2515281262251981731508037960089628),(406,999917329071923353),(410,10330568511489306730504),(413,5132058759699407531524040141357188),(414,9150598491986426708088),(415,16643711061),(416,13209454080476232409120),(417,138555175993397),(423,11806488200064071442464),(424,262472305868950137102397882384),(426,1139531116745236676),(427,9076811514592278274183),(430,7932987261437885997188),(436,1002816059322052936641384955910),(437,1026900988382969977),(438,1139533859148005463),(439,38387195238940657437827097),(440,3468379737510031597590),(441,824242854582845526),(444,999917878962077846),(447,1013428127551529110),(452,12987079838376688607257),(454,6198664521646495924264),(459,3416349),(460,2555846082063747991168796903096350),(461,5111783781967674704429161278636185),(462,68009493773203469805756551),(464,1013428127954034847),(468,1396185707835744278),(469,4685909895569302077472),(472,1860056469454905366),(476,12986944723789791436832),(485,9150598491985956544632),(487,1013427028241260745),(492,1116972980930379829),(501,17614238573113873849913672600012554271),(506,7932955736241568268447),(511,69823657410009289765150852),(527,549700692145365843257385468049),(528,12987079838376689000521),(533,15436906723),(535,1026900988382969941),(536,3579082721601907793937),(537,16979525696),(539,933445176927096136221992689695),(540,12986944728737795022865),(542,1261061227816411161),(543,4990042280206309504225031536951430),(544,103372234415590829414137943),(546,9113547359708362563741),(547,32038674262801896899411984),(549,463909248687333417),(556,1261043631738003478),(562,38386973832963681350451225),(563,4685909879624235745311),(564,1747456585514975276),(567,31133308234815861151760409),(569,950360688727212182),(571,138004078821540),(572,1130525566757953671),(575,9335016377178527531072),(596,9076798003793396162710),(597,1139536064278200407),(599,1144052860663316666),(605,123622995624126564679286809),(608,14093884489946423107615),(609,12986944728737324933137),(610,7140101458947501073167453675315225),(618,711647910324084761),(619,2576128492272046993798201755557932),(626,1265581320789680160),(627,1261048030589878297),(628,12130544221903226470881691335905116169),(629,1589840494832894014),(630,3449113),(631,117661972242518),(632,1823994134176776196),(633,116561118437440),(634,923325895078453384),(635,229254349103172),(636,188574767759422),(637,3800421132487614603289),(638,8264965591174996852832),(639,3547447),(640,1445725303736819750),(641,125353989939216),(642,12987079838376621506589),(645,2629913),(647,3514649),(648,3547417),(649,3350811),(651,34894767832891256237378619946521831871945787162668),(653,1139536064413335652),(654,96718751479049958212427805),(655,3547423),(656,9076811514592278274246),(658,99135496259598196402364441),(661,3449129),(662,3481897),(664,3547433),(665,1769972931565568044),(666,38387453479834795660148768),(667,1783483730447679532),(668,2515281262251981731506388558430236),(669,14905446628856040898589),(670,1842030525603495980),(671,29319919505397218072068104),(672,1474681),(673,1176501089039917271056484411686916),(675,8228216236355917185054),(676,2213847999418753818632),(677,3449141),(678,572010482681241625),(679,702645111263600673),(681,21103644591356310488466182758950354988),(682,1135024216233525372),(683,756685010740740136),(688,3547457),(689,3252549),(690,702640713217089569),(691,16980435124),(692,3318109),(693,548888),(694,3449161),(695,3481929),(696,3514697),(697,7969898772232433492103),(698,14942340130748496445506),(699,38387453493361538668937248),(700,14610298737421724516418),(701,1026900988382969956),(702,900800198816596040),(703,954843394345042004),(704,12101424440460393652249),(705,1121499673590669476),(706,227055460081686),(707,11806208965891655467037),(709,136353670496320),(711,9335169515514481582200),(712,123151745474645),(713,864771401797632064),(714,139654687866976),(715,1134987379439861884),(719,3514721),(720,1143994578694602878),(722,1026900988382969909),(723,74356280566225577106915463),(724,3481959),(726,9408852906269715611783),(727,125358687854678),(728,963850593599782998),(731,3579082731498989207584),(732,819735405523927094),(734,16711442556),(735,9076811512392852299977),(739,1035908187637710950),(740,684627416702812184),(741,3416445),(742,788217906391556236),(743,9335043388884110295197),(744,1008886589873487968),(745,1116972980930379861),(746,1540282755445891091),(750,9371765736939972976680),(753,138555176222773),(754,1720444882952609847),(755,138551418126456),(758,4685968444011913281567),(763,572004985794191385),(766,140204644991072),(769,1121500773102297223),(770,7748194937405214367504232478244930),(778,12986944728737727979552),(783,1117012568181407864),(785,7932928714644005372054),(786,54709649410832983379918876),(788,136353803845717),(794,567044548113810799563835556045),(797,812186592452325406393152118854),(802,11806353092076257116189),(803,711649014467035166),(808,125354929758238),(809,1010196854899879905402200621122),(813,66522601168918),(815,1121518367436087446),(817,16979255381),(818,98966516727943),(819,75264118773201901591314632),(820,38387453493357689371549721),(822,1139528367697477686),(823,9298059812248247607377),(825,544971293200973856),(827,1013428127148531847),(828,136903559970902),(829,15302557817),(830,5645266682692395049012),(831,138553766936697),(832,99516071067732),(834,7969961830873688367239),(836,14228414585),(841,16913301625),(849,9076653868811761819798),(859,16912769145),(869,1720444884026400823),(875,125356540370998),(876,9076811516241478590662),(877,69521167687169556727668870),(880,9076770979996205047879),(881,7932955736241568268438),(882,532369834232725850830689894535),(885,37781330218940160975044630),(886,16979329088),(888,8302025743299115630788),(890,12987070831177568067609),(895,846777897163571333),(897,3579051193653321211912),(898,1139534415213011140),(900,1040432131384615062),(901,14647012062339038109700),(903,1720444883154198590),(904,1139534415213011077),(905,7822234725106060394580),(906,66525352976425),(908,1116972980930379896),(911,959376676624957468),(912,1139531116677685405),(927,138548666638360),(939,12987070831176427577376),(940,14905541226988472623148),(945,9076784491345179041942),(946,9408663735840623763606),(950,89464311009554755215458329),(953,8523409190731657134287),(955,626473526762809314453939830934),(957,74356059178275094828253334),(959,108312969576589),(963,1540287703718486089),(965,9076653869361651949718),(966,1720444882952577055),(967,28412966809682178847457288),(968,9408812373322977894601),(969,3383639),(970,3383607),(971,981901280825409620),(972,196819494248527),(973,756683907134595081),(974,292768063391211537),(975,139098421985304),(976,10330613578273650876441),(977,423386195876323347),(978,41542878107970445643222130851709206662),(979,3383679),(980,9408668240540568117398),(982,9076811514592278274198),(983,3579091739247999762464),(984,69219231389185426411004063),(985,1445708813008764960),(986,1040449725718405270),(988,9408668240540769443990),(989,8191327264457543114887),(991,7933005284632488460420),(992,4685765761687045324832),(993,84118277095452),(994,756688855675338792),(995,900804043751358516),(996,1116976828281159732),(997,262470492037476332793191841836),(998,981897982156275784),(999,959376134184910982),(1002,4685909893919564873760),(1003,3416373),(1004,74356907868128918866485383),(1007,3383655),(1008,59847953106111429574983815),(1009,3579091739247999451158),(1011,122408425186410819356295234),(1012,136903559987286),(1013,136903425769556),(1014,1396185707835744294),(1015,240182432915927719463038009369),(1016,711652310518341665),(1017,3449175),(1018,12618036865012607426579),(1019,11806488200064138469401),(1020,11806488217657465503775),(1021,29319919473868721810046984),(1022,29319845686892427106058248),(1023,29319919473868721944264712),(1024,138555109965948),(1025,1540300898059345990),(1026,1396149973036507155),(1027,11806488200064608370720),(1028,544975689837969433),(1029,1787965337157812228),(1030,124809201172684),(1033,45639901498304203214495752),(1034,846777897297813668),(1035,8449437548707872874653),(1036,12987079838376621940768),(1038,139654687867004),(1039,1031427681043259561),(1041,24181209932196912868540424),(1042,846771848708595857),(1043,180871810457608),(1044,38387195094810625283792928),(1045,3579082725447983898632),(1046,1121500773102297238),(1047,1148538315999994054),(1048,864776896871931929),(1049,828762947890700311),(1051,8523224525002509566087),(1052,138555175731253),(1053,12986944728738130296861),(1055,10330424401798990340103),(1056,136900472979496),(1058,125358553669716),(1059,779210707002597518),(1060,67102504256071074493677710),(1063,9371909852130196578344),(1064,194065949990920),(1066,136903425753172),(1068,8523251547150365376678),(1069,1720444882482896927),(1070,38385793097212930845515784),(1071,10920801280799883444249),(1074,972895730301067411),(1075,9150553435095270719608),(1077,609126650177158998776142250116),(1078,614075085788296581294037450872),(1079,314470321470415540720478142508),(1080,7969822193993922060423),(1082,9076811516241478590614),(1083,138552693194873),(1084,16913170553),(1085,8302021240249378193558),(1086,74355727132375417770549383),(1087,8191327264458147291289),(1088,136354743648309),(1091,9335047913926496157736),(1092,999912930018582673),(1093,125354526810136),(1094,116558702772359),(1095,138555109965944),(1097,1148518522441425049),(1099,1720444882482872351),(1101,1612345296145539113),(1102,14093884489946423025695),(1103,136352394887288),(1104,1139528917520589001),(1105,9150589481488032718968),(1108,8191322758108935544991),(1109,7969822189595405721735),(1111,9076667383459068944534),(1112,119996218070693340481052697),(1113,1396185707164459033),(1114,14647043593583743614985),(1115,9150553421901131186296),(1116,115758115495227372037423126),(1118,210015244132399),(1119,1720444882952527919),(1120,7859128219300793450536),(1121,959366237707616296),(1122,1261030437799796741),(1125,65803925514002631188525785215066701853),(1126,1139516820879220900),(1130,119688342092277903713206338),(1132,14094897809208430420000),(1133,12618036868861838041110),(1139,84120760123420),(1140,932333094467412108),(1141,1040449725315408017),(1142,176480139853886),(1143,136354744500320),(1144,138555109081189),(1145,227054990180374),(1146,136354743689336),(1147,138553498476640),(1148,7969961829224622252167),(1149,9150598493085333971064),(1150,1724914395572043808),(1151,990910679573217413),(1152,9076798001594171441302),(1153,140204376555640),(1154,2398355985746635202568),(1155,8523368657784918950023),(1156,38386863053418398291853341),(1157,519972560299795235629690440237428496515116),(1158,999917878961578119),(1160,1261061226339966998),(1161,3579091732647238639624),(1162,4685909891719199383577),(1163,4612122915425703157785),(1164,1585320401457225760),(1165,11806488200064943775769),(1166,9076770979996205965462),(1168,8191327264457945768071),(1169,977398225181523992),(1170,572010483352567839),(1173,207264854622246),(1174,9076798002144061571207),(1177,14905446628856175190060),(1178,3375225),(1180,1008926177124515936),(1181,1000352269719158940293994381341),(1183,9076622342514455814294),(1184,4685765758936722645014),(1185,9150409306713055330424),(1186,1648378493358686257),(1187,1720480069539602523),(1188,14905446628856040955950),(1189,7969952819276588564616),(1191,15089914069593136472110),(1192,1860043277261791305),(1194,4686017986906349297705),(1195,2535563670948496279326200072478766),(1199,1112492474403037348),(1200,1035941177416278183),(1201,1720444883556900943),(1203,1035947774888738918),(1204,981897982156013608),(1205,6198808639032118452264),(1206,5756032705080064180249),(1207,139099496185896),(1209,1384533),(1210,139098422444056),(1211,136354542354552),(1212,138553498271829),(1213,1261048032200433681),(1214,138555176239228),(1215,136354743648341),(1216,139104864944248),(1217,2951807853051380965384),(1218,138555109081173),(1219,74959267587872811111186552),(1220,9297983259302731743356),(1221,1261055728781877273),(1222,139104864895072),(1224,12101501001654192971784),(1226,779213455982993550),(1230,8264843959344669401113),(1231,549700692145365843807275499662),(1233,29319919473868719998107673),(1234,29319919473868721608794137),(1236,136354810757222),(1237,139103254282336),(1243,1000352270494106844473351020576),(1245,1540300897656692758),(1246,1589827299619561545),(1247,1265568126448885833),(1249,15237582618668124790857),(1250,9150485859658302169097),(1251,30527775260712291088408584),(1252,125355600846888),(1253,125354527105048),(1254,810733705035440260),(1255,65894242622850078675615876),(1256,136354744402004),(1257,12986944719391476154397),(1258,7047228246642347704352),(1262,15238595941778422620192),(1266,12986944727088997072925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713732,get4 s2713732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17320bdc4e10eb9 0x1ec0ad81330236 0x63601484aa8267 0x55c16841b78d26) (w 0x7a60f481b284c3 0x22214cc0dd120d 0x18c3a140898cc6 0x164439b42b98ea2)) (q (w 0xf8e1f787e285a3 0xae2113c2270009 0x121c31643fd8906 0x35624180d48957) (w 0x14a6018802f0435 0x39443287ad038d 0x1cc20e3c4a30716 0x2cc00245918906))) (q (q (w 0x164626d85908b83 0x83422f803b10ed 0xee00285910906 0x18b22c8c0530c31) (w 0x1cda2fcc3bb0786 0x136c01d4641890e 0x7418c403b8912 0x5860b0874a8cb3)) (q (w 0x26da330c36d0e8d 0x1822335c34f1292 0x123434b468b8242 0x1ab633187468d57) (w 0xc0a1a1c4d30685 0x3a448345d58baa 0x1ac612d853c8d5f 0xdec17183e50ffd)))) (q (q (q (w 0x1b8441146b386fa 0x15435980bb036a 0xfdc3d987f8836b 0x12e02580048d67) (w 0x1d54269848b0535 0x1ae624688448d6b 0xf461e883e10f2d 0x1cd235dc48b0ddd)) (q (w 0x2bc38946bd891a 0xe1c1b246bf8c5a 0x75415946c186a6 0x143c2e5855f0966) (w 0xae20eac25b0a12 0x1ab439b425b89a6 0x124624886088d5b 0x1aca361c48d0df1))) (q (q (w 0x34c2f446b3828e 0x1b1600489ce81a7 0x1b1e347896b0d4d 0x1b360a5825d0f81) (w 0x1a5c370c48d0d4d 0xf9c1da87e28df7 0x14ec064836887cf 0x13ae27584228e0f)) (q (w 0x1c362ec84ff1165 0x25b2375c2830dd5 0x9e413f47138296 0x1c7624787c484ff) (w 0x1cb631f81410d1d 0x17862f0879b1321 0x12ba39cc48f0d4d 0xb7c1b242438486))))) (q (q (q (q (w 0x82a3a6c2dd0e97 0x2272134c18904d2 0x1e842fd470d8e1a 0x121c34b47898f8a) (w 0x1a64241838c8f2f 0x137c24186a48f57 0x59e0b384f48f67 0x120c3dbc4870719)) (q (w 0x1bfe37f80048f7b 0x1a923e0c7bd0d31 0x136c35347d18f2e 0x15023d9c7b30fa7) (w 0x6c2ab47db8166 0x14ea00dc0a102b6 0xa5e32282b1052e 0x9dc11d81930875))) (q (q (w 0x274c2828575052e 0x1a84348868f02ae 0x158419984a501e6 0x167c2dd87df0b8a) (w 0x188434f84a70b86 0xccc0b188488667 0xbd41a285e10036 0x3ac45482e305e6)) (q (w 0x129c2e185710946 0x10da00dc3530826 0x1f3c2a0416387ee 0x1124352865d05eb) (w 0x1124352879705ee 0x112435284870f56 0xcce26382fa85ef 0x1a3c25381630d52)))) (q (q (q (w 0xd1634886a10f66 0x15d41cc84b9052d 0x2cc310439993a6 0x1434b838d0732) (w 0x122424384350682 0x158417186a10d22 0x167c2dd87df0b8a 0xfa434784a70b86)) (q (w 0x1a7c0ab84c70d52 0xd143d9868f05ee 0x6c4b0438d8d4e 0x177405d84a30476) (w 0xa5c32d86a904ee 0xed434b8575098e 0x3cc35086911076 0x1a7c25282fd05c6))) (q (q (w 0x1f7c2e2856105ee 0x1a9c1a2863f0b76 0x108c48c87b70d32 0x55c1c684250692) (w 0x1a3c25385c30b3e 0x56c047423b8f66 0xe4021823b0c42 0x15c42f082fd05ee)) (q (w 0x170c1a2863f05c6 0x14440ab80fb094e 0x1ecc34784a70b8a 0x95c2e040398906) (w 0x8ee34784b10d8e 0x177217bc0ad0d55 0xf0c1d58277105a 0x2cc461862101d2)))))) (q (q (q (q (q (w 0xc4c355866707ca 0x55c26586a90892 0x1a3c00282f70bf6 0x1f64460434589be) (w 0xd143558353016a 0x821a2c005092e 0x434363869707ba 0x175c2b0859f1236)) (q (w 0xa241fb84bf0bb2 0x106432e863f082e 0x132c35483170626 0x1417b85fb02ae) (w 0x137c34786a70e72 0xbde1c386aa8043 0x1a9c39c8021068a 0x213c11687b88043))) (q (q (w 0x1bd431f868d0176 0x167c4c587a101ea 0x1a3c2ae855f09da 0x1bd2189c69909be) (w 0x7543e585a307da 0x9e43c483e70a22 0x78c301868d019a 0xc4c15782b304ee)) (q (w 0x17ec310854f0786 0x8ec3e280b31186 0x137c34786a10d22 0x78e002835b0d32) (w 0x8601083210d4e 0x185213cc3b30b6d 0x123c010431387da 0x1a62010c6fb0d4e)))) (q (q (q (w 0x29400243178112 0x1a9c370871c814b 0x246c14488ec868b 0xf944b4840f0c7e) (w 0x137c347865f123a 0x23b21c6c353092e 0xe6648d828907ee 0x230c34686eb0009)) (q (w 0xe6431f80e901d6 0x1a3c0ab838d0176 0x17ec42084df0476 0xd1437086970042) (w 0x20b400240218d4e 0x4dc08b813481d3 0x109c19481e2826f 0x55c1e1848f022a))) (q (q (w 0xc5c34b823b0d1e 0x168c284839709be 0x1405986210a22 0x2ce18b8697091e) (w 0x78c41683bf13a9 0x1aa4427848f000a 0x2ec06684cb0d1a 0xc5c34b80b301ea)) (q (w 0x137c34781570d32 0x2cc17b80208167 0x8635383450bf6 0x1cf2059c41312d1) (w 0x7ca0f1c7790052 0x52c10341f385ce 0x1afc03b8846840f 0x20c432d423b8c5a))))) (q (q (q (q (w 0x9b6136800485ef 0x120c1c1830009 0x82c0024237846e 0x2be05780048417) (w 0x1218bc78b0009 0x2b4002422d845a 0x27e04f8004815b 0x1205bc205016d)) (q (w 0x28c002409b8136 0x2a605480048147 0x1205ac0b50009 0x61400242098412) (w 0x8a61148004830b 0x12115c22b0009 0x61c00241fb83f6 0x6260c48004830f))) (q (q (w 0x63a0c5c18b0009 0x9c4002418f840a 0x9be137800484e3 0x12194c8150009) (w 0x98c00243458b06 0xa7614e800484c7 0x121c6c8930009 0x21b4002426584ca)) (q (w 0xa9e15380048733 0x121eec8af0009 0x8fc00243e7919a 0x105e3018004847f) (w 0x1221dc8170009 0x1f3c00244b98d02 0x160e4af80048a83 0x122dbc93f0009)))) (q (q (q (w 0x1ddc00245dd8d46 0x180e3b280048bc3 0x120d2c1a50009 0x207c00246678e12) (w 0x189631280048d03 0x27322b3c2050acd 0x66400246a3840a 0xb3e16780048333)) (q (w 0x12102c2050cc9 0x14c00246238c46 0x16462c8800480a7 0x122aac5550009) (w 0x9a400246658d7e 0x1611d800484d3 0x8ee01486630c95 0x1aae1c183530e95))) (q (q (w 0x240235fc7df1135 0x139c39746c78936 0x1ac612886b08dd7 0x1bee1a983850f21) (w 0x1752384c22b062d 0x15642ae879309da 0x19142c387588bab 0x5442ba85790baa)) (q (w 0x1c761e083b507de 0x14dc02287a31015 0x161c1a788c504fa 0x1c7416584e50c8a) (w 0x242a022c3ef02a2 0x168c282871d9232 0x141c28884e50f4e 0x240a272c34f0b0e))))))) (q (q (q (q (q (q (w 0x13942d18783032a 0x1dd42ea83030a22 0x19520cac7a30e2e 0x13963d3894310b6) (w 0x71c1e7c353079d 0xe2c47f41c78022 0x13642cb45d586a6 0xb5c2ea857b0916)) (q (w 0x71c1c5835311f2 0x15ce2b982d8838f 0x21d42eac8ff0d45 0x4a39cc3530716) (w 0xdfc1bc80110f4a 0x11c447f86a3016e 0x1a8e1e783530716 0x22c039877f0415))) (q (q (w 0xde422f80350472 0x13c178890d08ea 0xdf2039c4e10716 0x13c07787ad027e) (w 0xeb2027c38b0b7e 0xdfc083831f0802 0x13c23880ef0576 0xdfc43d800e8117)) (q (w 0x5aa077c2f10716 0x71c21484e100e6 0xd4c1b288ff079e 0x22c07783750716) (w 0x125c47f8365016e 0x71c1a9838b009e 0x1a8c2544073879e 0x25c1bf80130802)))) (q (q (q (w 0xf3c1c5800b0146 0x136424185548117 0x125c35188ff0e32 0x102433b83530716) (w 0x1552083c08b00e6 0x2d419d857b0916 0x16fc33b83cf05ae 0x1ce420486d906a6)) (q (w 0x22c0398409020e 0xaec06e80ee80e7 0x2ac04e823506ca 0xf3c1a9838b01e6) (w 0xeb41a3800e8117 0xdd401a8429022e 0xd4c1c582f101de 0x11c40458073079e))) (q (q (w 0x170405882d70b4a 0x37604580730142 0x28406e815d009d 0x71c1a9808b00e6) (w 0x25c1bf404f879e 0x13c1e983c90026 0xc2c486865880e7 0x1ada045c2ed06c6)) (q (w 0x1cc202808b07aa 0x22c341838b009e 0x1374039804f0716 0x35419e4073880a) (w 0xf241e984dd00e6 0x1d0a027c04f07aa 0x24642bc40738906 0x25e0bd86f88117))))) (q (q (q (q (w 0xb7a031c66300c5 0xe0c382891d0f5a 0x12ac31b40d586a6 0x123c05686bc81bb) (w 0x154a077c74f0cf2 0x544322834f0b0e 0x3bc05684ee820f 0x4fe2d7874e822f)) (q (w 0x23da0aec4830be1 0xf42d3416b8cc2 0x5ee2e08636807b 0x2b20e3c4db0529) (w 0x4e421442d78912 0x122405a42df81ea 0x1a3407680e50aae 0x1024354863f0f1a))) (q (q (w 0x16ec3d383e5080e 0x116434742ed894e 0x3dc020862109c2 0x144405d8383009e) (w 0xb5c2fd84a70b8a 0x594214404185da 0xc14062879b0c7e 0x1a541b282c305be)) (q (w 0x3dc1ea82fa81ef 0xdec17184a30d1a 0x14441c1835306f2 0x129c2e185710b8a) (w 0x10402782d70bf6 0x74c05e854281ef 0x1fdc48d80f5117e 0x11c270868f0e5a)))) (q (q (q (w 0xa34175830500a2 0x1e3434641658c7e 0x594171837d0946 0x1d341b2869d0586) (w 0x1014200863f05ba 0x1aa407b83e50812 0xe0c1a980410612 0x1e9c2e285110ac2)) (q (w 0x129c2e185710b76 0x13c34a82d70bf6 0xd3421c40418f82 0x2ce20780b281ef) (w 0x1f4a0b2c3f70519 0x73c0e6428d8906 0xa5c25a8759095a 0x6b40d5869f04ca))) (q (q (w 0x1b42ba85570fc2 0x109404983490602 0x11c1f280b30006 0xbdc021804d0f36) (w 0x3ec4e988a901d6 0x18fc00d8505110e 0x158428887df0b3e 0x16ec2e181630d1a)) (q (w 0x129c02480390b8a 0x1a3c24483330d52 0x1974350814d051a 0x1ef434c83530d22) (w 0x1a6c34a84830d4e 0x6e3ed86210082 0x122400d80ad0bf5 0x6c22889c88037)))))) (q (q (q (q (q (w 0x1a6a01cc96f0037 0xa2447e404189ba 0x84020404790b6 0x6e00d86a50072) (w 0x6c34b84d30dc1 0x8400d87d08043 0x8604386728037 0x191201cc7df0869)) (q (w 0x12543a040418eb2 0x1cbc46d874e80db 0x187c2248966810f 0x2ce014867a8127) (w 0x6b646284f10cd5 0x6c02f80590e31 0xd442b1863a80bf 0x121c30441cf8af2))) (q (q (w 0x1cfc0148290851b 0x110c4e5429186ce 0x10629d8040852f 0x3b40d582a50dc5) (w 0xf04437803885af 0x96412785bb076a 0x153c33984a70756 0xf9413b84d90c1a)) (q (w 0x1a1449682e3007a 0x128c0fd86010ad6 0xe62e085f306a6 0x84127886f0979) (w 0x17142b082770ce6 0x167c28285bb0f4e 0x1092010c4a70b86 0xd3c2c383e50a2e)))) (q (q (q (w 0x177401e801b0702 0x167c28289d30042 0x170c2a785610f4e 0x181c30685c50b76) (w 0xe41c28383094e 0xb3c07685c10be6 0x184c2b582970c22 0x128c0fd86010c36)) (q (w 0x86148860b06a6 0x185a01cc4910c1d 0xa3430b42978906 0xb76340801a859f) (w 0x26618d809907d5 0xb7e3a286630ea5 0x38a175c4870da1 0x3d44e9804d0e16))) (q (q (w 0x38e287859f01f6 0x1d3a176c8b9097d 0x123402942f789de 0x61e0c3801a85f7) (w 0xc0624184db00a5 0x16da182c2ad0865 0x136c17d430981be 0xc6e22b801a8617)) (q (w 0x1d0218fc4510e4d 0xc043e443338d16 0x6a180c4df0616 0x18d4049430b88ba) (w 0xf6c1e6800e8127 0x9f40f8853c8677 0xd3c4a782af0566 0x4c403b8986867b))))) (q (q (q (q (w 0x68c0de4131826a 0x7ec37f801d04ca 0x189209ac1850452 0x61625b820d014a) (w 0x6f615484170349 0xd1e24385c10c11 0x1fc42a781bd0c2e 0x6160a88147030a)) (q (w 0x13242c884cd052d 0x18b20dec1850c1a 0x25cc325436392e6 0x2b40528363027a) (w 0xdd6054864686c7 0xd8e0de838d06c5 0xde60a7813d0bbd 0x21c41ca839f0291))) (q (q (w 0x12742db8603035e 0xdd21bec22b071a 0x193c1be80db01a2 0xe340c28139027a) (w 0x1c621bac363037a 0x36c26688e70152 0xdf60de837501a2 0xdf41d6c0a50c61)) (q (w 0xdf60c281bd06ea 0x2b4318839f01b9 0x180c0d78871014a 0xd8c1ba837d0b6e) (w 0x4e40c281bd0456 0x170439b4185893a 0x3a43ad81bd890e 0x133c318864f0552)))) (q (q (q (w 0x6140a5814102ae 0xdd605784fc86c7 0xd8c26786310c9e 0x6140ab81410296) (w 0x52c09e85f4830b 0xd8c11785f286c7 0x193c0a0860c845f 0x55c1ba43638fe2)) (q (w 0xdf64e5861686eb 0xf262e881510029 0xf3e0a881470c39 0xf562a7899d0c19) (w 0x42c0d243eb899e 0x27c05785d0882f 0xaa40c8841702ae 0x7ec1f584cf06c6))) (q (q (w 0x4f43234191830a 0x56054809b002a 0xe341158249014a 0x6160fd81850322) (w 0xe7c06e813d0291 0xde406e4149872a 0x3f411080570932 0x2b400a80b910e2)) (q (w 0x8ac09c81fb0292 0x17bc24385e8802b 0x2b406e814f0173 0x15c01882210932) (w 0x8ac00a80d703f6 0x121c151898480af 0x129c173892a81fb 0x1cd43e4873b0f8e)))))))) (q (q (q (q (q (q (q (w 0x2e43f0819301fa 0xc8c05680dd029e 0xe7406c82f900ae 0x4e40fd8081106e) (w 0xab407981770456 0x187a00ac01501ae 0xc6418e84dd090e 0x2a404d84b9062a)) (q (w 0xab400a80f302ee 0x51c3234015814a 0x36c06880a90ba2 0xbea02bc01501ae) (w 0x1b92040c7370d5a 0x14c132832903b2 0xc5c3ad82a10906 0x20425182d7071e))) (q (q (w 0x2b404d83c91156 0x294318814f0bd6 0x8ac09c81fb0c9e 0x5415680f302ee) (w 0x18ba029c0a900ae 0x239c31b838f0112 0xf3c2b283c91156 0x8ac052809b0f86)) (q (w 0x14c0a880a9002a 0x4f40a383ac80a7 0xd1c00ac01500a6 0x136432b40538282) (w 0x14e029848300af 0x39c040c4870cc9 0x35e148860a81a3 0xc4096811900e9)))) (q (q (q (w 0x1206cc0770432 0x36410d82a1090e 0x35c00681530172 0x128c2e080d10102) (w 0x129408580150272 0x21f403a400580a6 0x1bc04f857f01ce 0x199206cc1fb015e)) (q (w 0x364150831701ce 0x1d206cc10b0ce2 0x121c06c40db8062 0x14c25281390172) (w 0x5406b8153000a 0x10ec33d40d98b82 0x17040ba83170542 0x14c00280d901d6))) (q (q (w 0x176c0ab85ea800b 0x54c0ac860c80a7 0x7ec37285c881b3 0x55c37285d081bb) (w 0xa84057806f01ba 0x3ac04f8175062e 0xd8c09c81fb0946 0x5400280d900a6)) (q (w 0x35c0ab816a81bb 0x16002801501ba 0x27c03780370ba1 0x3a411082a1015e) (w 0x7ec33a875b0932 0x694037803681bb 0x126407482210542 0x3740ab81770c2e))))) (q (q (q (q (w 0x42c09c82ad03f6 0x3640298363000a 0xdd420b4037802a 0x541b1803701ce) (w 0x1ec035808c806f 0x2bc26e894280a7 0x19540a0861680d7 0xdc03584dd01b3)) (q (w 0x185a035c015000a 0xdc002801509ba 0x10ec28185e881bb 0x3a40ba82a10b82) (w 0x54c26a85ef0932 0x222a07ec06b000a 0x17d434582a10876 0x176c07481450b82))) (q (q (w 0xab407e81770c2e 0x3f60358005002a 0x1d209ec4dd006d 0x107c29488fb00e2) (w 0x1a0c03b88470542 0x2bc04f8718828b 0x50409e8655028a 0xdc03580fd01ba)) (q (w 0x185a002c139000a 0x160a01bc6370296 0x23c0188221132a 0x3415080e703f6) (w 0x76c046403180ee 0x4e438980770062 0x14117800d0542 0xe844464031802a)))) (q (q (q (w 0x8bc1ea803101ae 0xda018c015000a 0x141ea803109ba 0x120c13a4031802a) (w 0x35c0a5862f090e 0xc5c07484a3006e 0x1411780e70062 0x8fc2554031802a)) (q (w 0xc601880050296 0x99419481890cf5 0xc5c15084830b22 0x128c07583a1054e) (w 0xab4018817701ae 0x5400283d5045e 0xdc26e83d48063 0x1600a80050062))) (q (q (w 0x141168483006d 0x136431c4031802a 0x541ea814b0062 0x5426c83d48063) (w 0x35e241859080d7 0x5401b803100d6 0xa5a018c005045a 0x1ae00a8005045a)) (q (w 0x1ac2c880210519 0x5430b82ad030a 0x1a0a010c005045a 0x1b141bd406b8d12) (w 0xdfc1c581790ec6 0x19a06ec4090cee 0x211c0488077015e 0x37420481cb00de)))))) (q (q (q (q (q (w 0x2e425180eb013e 0x5409c85c100d6 0xc40028229045a 0x4c2035c02102a6) (w 0x36c38c40b9815e 0x2e447d8071015e 0x47a05cc1fb044a 0x211c474812b0796)) (q (w 0xa94150826300de 0x1c42e681cc81b7 0x2e447d8847088a 0x1c644a1813100ee) (w 0x23ea05cc0db015e 0x4cc03d808d00e2 0x27c05c40dd84c6 0x2e62f780db01ba))) (q (q (w 0x20406880770259 0x43a068c10b0b82 0x42c2e080810232 0x47a068c0d10103) (w 0x344150806f0102 0xafc10b848080df 0x2034121812d0026 0x100c08d8071001e)) (q (w 0x1ec04680530816 0x9b413182a10266 0xf5c1fe405383f6 0x2e426c805300de) (w 0x8b4018802102a6 0x6140358139000a 0x8b409c80b902ba 0x840a98031000a)))) (q (q (q (w 0x1adc341405389b2 0x1364002822d00a6 0x1d6c0de803080a7 0x55c002822d00a6) (w 0x120c06c40318042 0x54002822d0062 0xd8c010814100ae 0x1922002c0150062)) (q (w 0x193a00ac80908a2 0x54025402189b2 0x1400d80210476 0x5632b84d30caa) (w 0x60c21582030399 0x199c13283290d02 0x191c0728359054e 0x541148171026a))) (q (q (w 0x195411d864d0946 0x7ec32b863d09a6 0x86229836a802b 0xc61fb8437094d) (w 0x40a029c7150df9 0x22c429b40578512 0x1b4c014866c80d7 0x1ee23b84b480df)) (q (w 0x4ba040c3df07a1 0x10bc2bf40b989ba 0x2e426c868681a3 0x134c34140b98576) (w 0x36e245857a81b3 0xaec1b586830b7a 0x164a07ec44f01bb 0x2e42e8815709b6))))) (q (q (q (q (w 0x2e615d82350d0e 0x8d4081c8090035 0x15f424180b908a6 0x37407e871908a2) (w 0x5cc1b540b98576 0x3662cb80d90172 0x165a06ec4dd0ba1 0x113c1ec40fd89b6)) (q (w 0x466056810f8b4a 0xc7401484d30c3d 0x165c06c83150632 0xd941ef80b68237) (w 0x202422887cc816f 0x6a095c1570096 0xc7418c812b0042 0x17242698719062a))) (q (q (w 0x1c142e880d90232 0x165c05c80fd0b26 0x40a010c11b0b62 0x1c640ab85a508a6) (w 0x16c438285d109a6 0x8407e85930236 0x2e42cb81190b92 0x1f341c280b681fb)) (q (w 0x46c2d8802101fa 0xafc2cb80b90232 0x36418a831d0632 0x2de22f801a8043) (w 0x78a06cc04b0ba1 0x8fc33240fd80c6 0x46620989208207 0x18a086c10d00c5)))) (q (q (q (w 0x95c33e411b922e 0x4b623081808257 0x14fa098c28304c1 0x60c00d413387da) (w 0x4f6229801a826b 0x6a0a2c44d0035 0x16400d406580ca 0x51e114801a80b3)) (q (w 0x6a0a4c1a30035 0x69c00d414f8352 0x54e0d881ae8037 0x8e20acc1b1031d) (w 0x6c4033415d8362 0x5c60ab819480cf 0x174a068c02101a1 0x842bf80d1089e))) (q (q (w 0x1b1a068c4830043 0x113c0974173882a 0x1234010412f8042 0x840c380da82eb) (w 0x5a206dc021091e 0x2e415f83150736 0x3cc11a831d0962 0x84068871909ba)) (q (w 0xdbc26f85928173 0x11242e384cb0b42 0x34606e80b90b92 0x7241a2815301b5) (w 0x91c2578243043a 0x70c15f831d0902 0x126411684df0996 0x15fc06885b903f6))))))) (q (q (q (q (q (q (w 0x8425882c102ea 0x34608787190892 0x36206dc30b0e31 0x43c05c85c909ba) (w 0x1c6409780db01a2 0x86010848301a3 0x202206cc8bd088d 0x114439840db800a)) (q (w 0x43e26986f881bb 0x1d02097c3f70501 0xd4c37841698162 0xb9c06388f282eb) (w 0xedc19b81ce82ef 0x15bc08a8787060e 0x141c28683970f26 0x97417380fb0a12))) (q (q (w 0xdc31b84d90f02 0xc84198806900e2 0x1dd4216835b0832 0x5d43a7876f0e2e) (w 0x138437b83d305b6 0x185c1c8872f00aa 0xde0418393072a 0x6ec0ce801905a5)) (q (w 0x1fcc29587f510be 0x15b4119805505ce 0xbfc12b817a8033 0x157411884d90f02) (w 0xdc2f781f50032 0x185c38b842d06b6 0x5d43a7876f072a 0xe4439783d305b6)))) (q (q (q (w 0x4f41c984e10dee 0x244016808c806f 0xde2218036805b 0x110200ec01d00cd) (w 0x161405d822108fa 0x19e3c984a1029e 0x1742034c0290e45 0x24e2041c0b50146)) (q (w 0x23637d882f1296 0x19d404682f10a81 0xbc401782d8811b 0x20e24d808d0106) (w 0x342046c4d30eb9 0xb6208ac86b0d0a 0x11241a9843f0066 0x7b40a94033892e))) (q (q (w 0x8040728293043e 0x2b4247808c829f 0xd9c0b5408d85a2 0x83a046c08d0eb6) (w 0x1d20b5c1f11266 0x11b425e405980b2 0x240104075850e 0xca2004c013001e)) (q (w 0x3b4311400f826a 0x3a009c1470036 0x1d1a007c14704de 0x253c188408d811a) (w 0x5d62638878826b 0x10f20bcc07d0011 0x60e2e281818a22 0x44003800d0041))))) (q (q (q (q (w 0x360a889e4800f 0x1802008c08d0c19 0x2092046c5470286 0x2620c2c2710312) (w 0x37c38440998eae 0x13c405f8910830f 0x13a20c7c20d056e 0x4dc102405180a2)) (q (w 0x6461e68008826f 0x1620cac4c701ad 0x2c4004802100e2 0x656244819480b3) (w 0x1a4a0cec0a30041 0x1620d1c4c7027a 0x131c47b405982b6 0x24b42a08376834b))) (q (q (w 0x1c1a9849b070a 0x6a60098554834f 0x20220d7c4850c65 0x1be40d181b182ae) (w 0x6ee24484c70b22 0x6ec0dec4c70e61 0x12240ba81a709a2 0xbd20d3c1a50906)) (q (w 0x1b641c183530b5a 0x1c0ba849b034e 0x2ae05580b8834f 0x35a046c1570119) (w 0xb400e40b98912 0x177c30e816700e2 0x4e40a68143011a 0x130c40480f30012)))) (q (q (q (w 0x65425385c30b3e 0x103420883e5096e 0x68c17e81a7082a 0x760d38407034a) (w 0x170431586f50379 0xf9425385c30b3e 0x5d400e81950912 0x15cc010408d834e)) (q (w 0x2d416a80a30f7e 0x126c244808d070a 0x1044206800902ea 0x20a046c007034e) (w 0x23439383850912 0x5d40d38407003a 0x48c04a80fe803b 0x5e40474083824a))) (q (q (w 0x5fa046c15b09ea 0x267a06bc4630d96 0x3ac03e88470826 0xc4203ec00702b6) (w 0xfa41a5841d067a 0x21bc0eb87ca81ff 0x13b42cf84c48247 0x232092c55d0abe)) (q (w 0x25ec07d85ef0086 0x79428f80828273 0x11b409185350bb2 0x11ac2bb4083837e) (w 0x12d2091c3f30692 0x16ac1a0414388f6 0x4f43b341678b46 0x204c1c041798926)))))) (q (q (q (q (q (w 0x187c47582f3138a 0x127c39787211146 0x28403e8058832b 0x27141a6891280b3) (w 0x6ca0d1c72f0bde 0x114444041a583ce 0x16643d38962834f 0x6ce1a483f3084a)) (q (w 0x54428e80e30abd 0x6f622188808377 0x6fe45182db1101 0xd4c04e829901a1) (w 0x7340ff821e81a3 0x5e20e1c0070542 0x103c00441c98616 0x73620987b08397))) (q (q (w 0xd242b482230d65 0x1aca0ebc539078e 0xc341a58577034a 0x7a43f741d98512) (w 0x6820edc2890bda 0x1764298851f0056 0x1304386802b8a46 0x76c0f781a50a66)) (q (w 0x55c3ba876702fa 0x94c144872f00aa 0x110c3c18925049a 0xc3c1d384c70ede) (w 0x94c12681d903ae 0x55c38b8775124a 0xf94263878306b6 0x724397848f0f02)))) (q (q (q (w 0x14e41a489a28343 0xd6c0ab87170eea 0x15220f1c1c9091e 0x55c221876702fa) (w 0xb620f2c72f00aa 0x47c1b286af0046 0x68c0ad8071020a 0x5a445b81e50496)) (q (w 0x55c0d086551146 0x127c31b835306b6 0xebc0e483e50ede 0x240a011c1a7000e) (w 0x5f4015411f891e 0x1d9c29984c10e1a 0x76c22181ef034a 0x7640eb830f074e))) (q (q (w 0x24941448253049a 0x123c08f878307ee 0xd6c0ab87170eea 0x8c177872f00aa) (w 0xffa015c1c90ede 0x23ac00480b1020a 0xbbc39081570346 0xcac0ca4105800e)) (q (w 0x106c1f985390642 0x131c3c1810507d2 0x8c177802b0caa 0x1c5c3ba83af0ede) (w 0x1e041a9835b02ae 0x1fea011c637091e 0xae0eb83250656 0x4162b085110359))))) (q (q (q (q (w 0xbb42ec80c3017a 0x48c01583a70e1e 0x55c4928289049a 0x5640ee402b80aa) (w 0x17340e682670b9e 0x56c05880710662 0x68c01586551146 0xebc1f284c70f06)) (q (w 0xd6c0ab87170eea 0x1cbc31b848f0f02 0x30e00380230392 0x251a015c3f70055) (w 0x141c03b81370f4e 0x28407d88b70042 0x78a058c0f30162 0x68c05889a50696))) (q (q (w 0x195402a863702ae 0x30c08f87830056 0x1c5c1ad80230e5e 0x8e0e4848f0eea) (w 0x14e419588270b01 0x8c1f4841b07e6 0x1cbc02a811f0f06 0x123c38b87750392)) (q (w 0x8e0d3835b02ae 0x1544e384430ecd 0x17543da402b8e5e 0xd4c079802b070a) (w 0x59c083402b8216 0x1444263855f0f06 0x1cbc02a80fb0a1e 0x69c0ab87170eea)))) (q (q (q (w 0xed412a802b0ede 0x7241d780230782 0x8e036848f0f02 0x73443f88290db9) (w 0x131c3c181290caa 0x124c3b3815106a6 0x1e04053863704aa 0x23fc1b280d10ede)) (q (w 0xd9c3a083531246 0x185c24781c9075e 0x1da2011c4950046 0x123c24984d3089e) (w 0xd0c011c0230057 0x1124005814e8163 0x136414a400b892e 0x8c068c75b0187))) (q (q (w 0x142c37540238162 0x133c3c140b18562 0x134c0118838826f 0x8e0118432829f) (w 0x1cbc2f789c50389 0x53c011829482b3 0x100420286aa8047 0xb340268702829f)) (q (w 0x27141a6882a82d3 0x1e0a0bec72f0bde 0x1dd40dd8195823e 0x18dc37b82550e2e) (w 0x274c26b41a18c2e 0x168c10386450846 0x143c28887d70abe 0x68e12a81570a12))))))))) (q (q (q (q (q (q (q (q (w 0x1914159827d01b1 0x1e9c2a5855b040e 0x44c28a8519072e 0x9c0268003012a) (w 0x4a40d1845901f6 0x654218825502ae 0x1c5c3ba802306ce 0x71c31b81a10dee)) (q (w 0xe397875b0c2e 0x10840f0834b0269 0x1c3c1578807084e 0x1e9c2af85a30fda) (w 0x141c28785110f2a 0x4e2013c28302ae 0x9c24787810e42 0x1dd4011812f0caa))) (q (q (w 0x1bdc0ca81570e2e 0x162013c72f0eb6 0x2f4028404d8e42 0xac407a80fb03ce) (w 0x13ac2d185610a22 0xa241fb838904a6 0xa5202cc157124a 0x5f402c8655009a)) (q (w 0x1cbc0ab87170046 0x9c36e875b0dee 0xb0c198404d832a 0x187c021807103fa) (w 0x1d8c03e808d0b1e 0x1e0c02c865501d6 0x12340be8781098e 0x8c0268741074a)))) (q (q (q (w 0x1d6c37b81570e2e 0x9c36e84a30e5e 0x69c30b81c70006 0x9e0e386f68007) (w 0x131c1a480ff0f05 0x157c2d18781084e 0x3ec2878511091e 0x8c397805500ba)) (q (w 0x69c0ab87170eea 0xc3ad8617004e 0x1f43b180088007 0x1c13240238946) (w 0x13600385ce8087 0x178202cc0070a81 0x1c150407d800e 0x2f6003835c812b))) (q (q (w 0x45206cc0070331 0x13640014007800e 0x20a43c14003852a 0x123c3c084c702f2) (w 0x9c31b815104aa 0x195207ac76f01a2 0x1e0c1b28129037e 0x18dc01384c70676)) (q (w 0xc079892306a6 0x248c48e829506ce 0x37c1a9836701e6 0xc36d832d0946) (w 0x1b43ad80f50dba 0x30e0d380c3037a 0x1b406180a70005 0x65c45e81b88007))))) (q (q (q (q (w 0x53c1e9800880db 0x48436840c3880a 0xe015800281bf 0xae04980370c3d) (w 0xde2f7815502b1 0x232a049c0890e81 0x26fc07d88b5137a 0xad4060815707de)) (q (w 0x9c3ba87171302 0xc3a786170e5e 0xb841aa40f5852a 0x17c046809109ea) (w 0xb9c09e803702b6 0xa8c050874f0e5e 0x1e044c0874f07de 0x18dc00183a3091e))) (q (q (w 0x1dbc30b875b01ea 0x31c1f88370806f 0x1dbc17380370caa 0x55c001872f0e9e) (w 0x6f430b80270eb6 0x17e192805c806f 0x17c14f81050b19 0xba43c787ff0182)) (q (w 0x4cc173806307de 0x3d44c0815700aa 0x1c5c3c085670ede 0x1cbc013874f0eea) (w 0xdc3ad86170006 0x69c2478977091e 0x1dc04e80aa806f 0x17bc0af8065011e)))) (q (q (q (w 0xfbc4a8859901ee 0x5143b7872f0f06 0x4a404486550e82 0xc3a78783004e) (w 0x29c3a0405f806e 0xdc001874f0112 0x17e02f80378c6e 0xc3a789c30e5d)) (q (w 0xc4c18840658f06 0x166419e89d30a0a 0x181203bc1510ab2 0xfbc4e985050626) (w 0x23603b87a702a2 0xfbc0f582e51005 0x1e4c3d3833d0b6a 0x19404685a30ac2))) (q (q (w 0x17c38b877500ee 0x1e0c01381510e5e 0x69c01b80030e9e 0xf0c3d74003823e) (w 0xc068402782a2 0xefc1a587fc8007 0x6600c855c806f 0x1daa02fc4d30005)) (q (w 0xa032c73308a2 0xe02f848f0bc6 0x17e30384510c1d 0xa03bc14d01c5) (w 0xadc03b40038912 0x5843b84077841a 0x1b2c26d86f2811b 0x118c0bf877d0ef2)))))) (q (q (q (q (q (w 0x1c4405e80d48123 0x1d4204ec4a30e0a 0x1d72050c785003a 0x1bc36f40a786da) (w 0x2ae23f86f880df 0x14143f386150ae9 0x3460a880bd93a6 0x128c07282010ef5)) (q (w 0x3d61ed819081ab 0x3de3b5801d0e91 0x1ae0a0834f00d5 0x3fe373803b0d9d) (w 0xb7a07ec0fd02fd 0x274394410582ea 0x1c9204ec7230d9e 0x104c0e5406980d2))) (q (q (w 0x1c9400e87328227 0x47e0ba8744822b 0x1ba2090c3bf0ca5 0xaaa069c6d101a6) (w 0x88410f84ad0356 0x41a094c143096a 0x2b2083c0d10a76 0x170431c40ad8006)) (q (w 0x2b430c8049026b 0x4e600180a10ef2 0x50636f88090351 0x2b430c81570272) (w 0xc22887310ea2 0x129c4e185ba8273 0x11441b3808d0e62 0x2320a2c1390886)))) (q (q (q (w 0x2b430c81f30886 0x1144398813906ce 0x1ea405a8988811b 0x51a0a7c00303f6) (w 0x60c32b814f01b6 0x1cc4046806f094e 0xd9c056861908a2 0xc0a287850272)) (q (w 0x8444028706811b 0x13fc2888807051e 0x129c33985c50ac2 0x50409cc2830296) (w 0x13c31c87310296 0x18643a880a10b82 0x1d7405687790e36 0x24d2027c003011a))) (q (q (w 0x2b430c804f048a 0x1e1404685fc8143 0x6c419408d8142 0x92c2aa82af0cb6) (w 0x1584002814705ba 0x23403784a70b8a 0x2b430c804f06ce 0x202406e40a18006)) (q (w 0x23403780050142 0x2b430c804f06ce 0xfc09a404f8006 0x114439880970006) (w 0x4f4056804f0c32 0x4c05a819c809f 0x10b402f40138006 0x1c7a037c0ad00bf))))) (q (q (q (q (w 0x5bc001872b0092 0x13642288065063e 0x13c037801d085a 0xd840e6892c80cb) (w 0x28c05a802106a6 0xd7c08c406f8006 0x28c05a802101ea 0x82403e408d8006)) (q (w 0x23403d84b50312 0x8416b804300de 0x5407580a3016a 0x1bf407e80ff02c6) (w 0x128c3938029022a 0x27425386cf03f6 0x17c228835b085a 0xc0278065015a))) (q (q (w 0x18444aa879e802b 0x17e00e861b0886 0x17cc06885870081 0x1804002834f0b82) (w 0x186c309856b09b6 0x167c2e28561003a 0x17c2ff84a70b86 0x4f400a804f0006)) (q (w 0x13643064041815a 0x10602780ad0082 0xc2e0803f0c4d 0x170201fc1b109b6) (w 0xfc020405f8006 0xfe0278015027a 0x14c09c85c10c61 0x14e376800305fa)))) (q (q (q (w 0x1b54376800301b5 0x24426c875f00a6 0x129c2dd87a7007e 0x7409e80150082) (w 0x11fa00ac04f0052 0x182c09e81b109b6 0x13c1ad80690052 0x76056801508a2)) (q (w 0x5400e84d90e8d 0x1b0200ac04f0052 0x7340938009065e 0x1d8c32f8033123a) (w 0x85433786570176 0x1cc402a81b510ba 0x125c18d819b06a6 0x55c2248771070e))) (q (q (w 0x1e0414d80ad0c32 0x1be42288283002a 0x2600a878112fa 0x1a00ec0150bcd) (w 0x7ec11680b50016 0xc6c00e80090dbe 0x543c08387092e 0x2b44ba40098006)) (q (w 0x41a005c009002a 0x59c036850513a6 0x1e9c296855f0b46 0x141c286850f0a22) (w 0x17c31b80fb003b 0x131c22187830ede 0x15438b87750012 0x2c37b8157027a))))))) (q (q (q (q (q (q (w 0x263400a84510e5e 0x242698009002a 0x2400a83048017 0x240c3c140098016) (w 0x5c442888ca8017 0x15438b877507de 0x17c31b898102ae 0x2b430b84510e5e)) (q (w 0x1bdc3c080090e9e 0x1e044c6813d002a 0x543c08305002a 0x45c3054009889e) (w 0x120c00440158006 0x2405682968067 0x9740a88828807f 0x13e00180b48083))) (q (q (w 0x1c3c157875712ad 0x1e9c2af85a300ea 0x6cc283850f0a22 0x12c415684e280a7) (w 0xcc0bd4065896e 0xc0bd40698006 0x1d600180a280df 0xe0c43a87ad0185)) (q (w 0x141c1b4893a80f7 0x2fc10682b70ab2 0x5cc17186bf0192 0x11a203ec14d0176) (w 0x168c13f84b30eae 0x142428881d50b96 0x195403e80f9042a 0x97402082410f06)))) (q (q (q (w 0x53439780550eea 0x139a03ec19b0786 0x15140fc408d829a 0x109c05e81d1069a) (w 0x168c036876d0372 0x143428887a70a5a 0x15410682b70a0e 0xf0c046819b029a)) (q (w 0x10b403e86f7113e 0xfc03487750012 0x4f401984510e5e 0x1b6019874f1352) (w 0x1bda03ec19b0d99 0x2409b807d09c2 0x1d6c034813d007e 0x1482034c03300da))) (q (q (w 0x1dcc015835700b2 0xe0c034876f093e 0x1d3c1a9806d0eb6 0x1d6a015c0030066) (w 0x13ec4d4406989c2 0x4f4228872f0056 0x82015c033007e 0x1ec02780e501da)) (q (w 0x20c358406d8946 0xecc09082510a26 0xa2415e8467077e 0x1b4032407b87ee) (w 0xcc01586dd0e9e 0x168c04c40658012 0x14440ea828504f6 0xf0c12e80fb120a))))) (q (q (q (q (w 0x5cc01e805880fb 0x128c0fd80eb0552 0xc01580330dba 0xf403e8654807b) (w 0x1943c1805f0c6e 0x15438b87750012 0x1b43ad872f027a 0x14228803f0e9e)) (q (w 0xc01580330dba 0x1dec05a8866807b 0xf437b822704d2 0x1b740fd874f0946) (w 0xf6001802b0066 0x7542e5812d0965 0x9741e184bb0a12 0xc44216805f0c6e))) (q (q (w 0x1c5c173803704f2 0x1dbc00481330eea 0xfc09e80550886 0x14228872f007a) (w 0xc01580330dba 0x7d400c82fe806f 0xf1419384b28033 0xfec1fc83510b96)) (q (w 0x3e43c788230a12 0x73c164823280b3 0x15bc278829f0f32 0x9f411187930fbe) (w 0x97c4c185070a1a 0x30406580fb120a 0x18dc12e801900b2 0x241ad842d00be)))) (q (q (q (w 0x4f402a87170eea 0x1cbc01e82e7007e 0x14221876f08a2 0xcc01b802b0dba) (w 0xdc3ad81370006 0xfbc02e40198066 0x24034814d0786 0x1cbc01e803f027a)) (q (w 0x1bdc2e0863708a2 0x2600180330032 0x195419a81770a0d 0x243c1829d1286) (w 0x1bdc2e08637016a 0x4f402a803d0032 0x110c3b784510e5e 0xfc019802b0dba))) (q (q (w 0x21e4004c44f0006 0x1d144aa873a8033 0x24ea015c0090886 0xaa019c15101a2) (w 0xae00482eb090e 0x13da01bc0030149 0xcc2ba859b058a 0x5443ea83bd1276)) (q (w 0x54409185010506 0xa0c3ba80370c6e 0x1cbc0cd80090e82 0x1e0c22884430ede) (w 0x4f415b802b0dba 0x1d0424685908057 0x240158175098e 0xae00482cf0006)))))) (q (q (q (q (q (w 0xc004830109e5 0xce0158009051a 0xcc30b83010ded 0x472015c0030056) (w 0x1c8c03f803380b6 0x1e74404804d0bd2 0x50c10581030312 0xc004810b04e2)) (q (w 0xfe024862c807b 0xa0c39e8157007a 0x153432584830e86 0xf600481750e8a) (w 0xb8c2b0888901a5 0x1cec253844b0b8a 0xf942a6864b0886 0x57401e83af0756))) (q (q (w 0xa0c0ab813d055a 0x3cc00481750e8a 0x20401f40598056 0x120c3a1803d00b2) (w 0x5740ba87450e7a 0x3cc1568009027a 0x23644a2403d8056 0x88c0b5828b0336)) (q (w 0x16cc0ab80d7100e 0xbac243803c807f 0x136c039403d8012 0x121c00486e90012) (w 0x2064067403d807a 0xf943d3823c80b3 0x11e428381f1120a 0xe9437580b100aa)))) (q (q (q (w 0x77c03c80330e5e 0x843ce804d0bde 0xa0c10580af0312 0x27c3c184b50286) (w 0x1e043a784c704e2 0x10641d783bb00c6 0x1dd4004874101e6 0xce00181570216)) (q (w 0x16e004803d0211 0xa0c3ce80610bdd 0x4bc32a84c70f06 0xfa02ec4c70f06) (w 0x143c3ca87a70abe 0xee402c87e70a0e 0xfe0ab84230842 0x202c2f2852511a9))) (q (q (w 0x201441f818f0446 0x14443d3856d100e 0x167400b856109fe 0x1cbc01f85a30b32) (w 0x27c3c1828300ba 0x16c0318781098e 0xab40ab815d0066 0x4f43ba80090e82)) (q (w 0xac07982b70dba 0x1d0200bc003007a 0xf4019c009130a 0xf400b86f709b6) (w 0x14dc38583a8802f 0x9641278807117a 0x6ec2af85510bae 0x1144397816901c6))))) (q (q (q (q (w 0x53400487410eea 0x1e0c2468902807f 0xfe0048741007e 0xfc37b84db0065) (w 0x5c31b82b70dba 0x164200bc03d0056 0x5a015c00309a6 0x18c33c4017889e)) (q (w 0xf600182268067 0x62201fc00303f5 0xc0c540598006 0x176001826a80b7) (w 0x3a2030c0030651 0xc02140658006 0x1a600183988087 0xf72036c003054d))) (q (q (w 0xc1f340798006 0x1fe00181c080fb 0x1bfa025c0030095 0xc21d40818006) (w 0x23600180ae8107 0x362048c0030151 0xc2c840978006 0x27600182688133)) (q (w 0x8b204fc0030455 0xc11b40a18006 0x1600180048147 0xc22052c003028d) (w 0xc04d40a98006 0x3e001800e8137 0x61a057c0030309 0x2432040038006)))) (q (q (q (w 0x134c4bc40b5802e 0x1d6c00480170e6e 0x1e0200bc017016a 0x5c26e84d90032) (w 0x137400481108033 0xae200bc019002e 0xca00cc00909b2 0xa6c3c040b5891a)) (q (w 0xae401982a2817b 0x2fe08f87408067 0x192c09483af00ad 0x10c03080590386) (w 0xdcc04d80a90042 0x141568091013e 0x1d1400b84a306ce 0x1c8a02bc0090e6e))) (q (q (w 0x4f4048c80908a2 0x1402b80090c12 0x1d0c26c8017098e 0x134c3a040578012) (w 0x15e004874300ae 0x1d0402b84b110f1 0xf0c03d409b8012 0x9dc029407b857a)) (q (w 0x192c07580fb00ca 0x1d1439b81b300f6 0x5fc00284cb09ba 0x1cec380820d06ce) (w 0x1c8c02a80570886 0x26c345813d08aa 0x121c029c0170012 0x25415e865480af)))))))) (q (q (q (q (q (q (w 0x10c1de806100b2 0xdc00180a90c6e 0x5c02984a3013e 0x22c404540038eb6) (w 0x157c23584ed0b3e 0xfdc3fb85ed0aba 0x1baa02cc2890faa 0x1860b285d90a22)) (q (w 0x184035801d00fd 0x1641a782af03e2 0x15438b8289024a 0x173402640598e5e) (w 0x56c05783e100e2 0x8e00b80eb0046 0x1c5c31b801d0dd5 0x7630b872f00aa))) (q (q (w 0x4f40fa80230bdd 0x5c00280b08047 0x143c375404d827a 0xfd40c9885f0a5e) (w 0x74011804d04ee 0x1cbc1d280590caa 0x4f401f800908a2 0x8341b3817f000a)) (q (w 0x1d6c00b84430ede 0x14c3c080030c2e 0x15c005400380ae 0x15c4bb40038006) (w 0x123402940038006 0x2232001c44f0006 0x1b404a81530106 0x1cf401880be803b)))) (q (q (q (w 0x2415c80630546 0xc00880150ad6 0x43424183328047 0x2442d85d70b3e) (w 0x5c00a83f1000a 0x4ea008c0030022 0x22405f40318012 0x5400480230022)) (q (w 0x22434540118006 0xc00a80090022 0xc00c4011802e 0x4ac02340118022) (w 0x140048609017e 0x22400b8003002a 0x4600180150022 0x1a2c00180890029))) (q (q (w 0x4600880170012 0x1cd200ac0030c51 0xc00880150bee 0x5600885f70012) (w 0x123415c81050065 0xc0048015017e 0x1cdc0c085d8802b 0x2439a84dd112e)) (q (w 0xa2400a80110006 0x6600a8003016a 0x1652011c0090fd5 0x1fa4008811b0996) (w 0x5400c80230006 0xc00482f68023 0x19400e8220802b 0x4f4221803f0012))))) (q (q (q (q (w 0x6600b80a10932 0x1cd400a848d0cf1 0x1c72001c0030012 0x1e9c1f789dd001a) (w 0x167c1a785870202 0x17142dd85c30ac2 0x1401b862d094e 0x2409e873d0006)) (q (w 0x182405f8879002e 0x15ac00b80090666 0x242006c003067e 0x4f400b8009000a) (w 0xcfc00680090e82 0x17e43f1400d8006 0x1cdc01083ef011a 0x137405d80e701c2))) (q (q (w 0x8c325801910aa 0x14106800901be 0x5c00680030022 0x1ca001c0030112) (w 0x3b4010805b00fa 0x27406a84a300f2 0x1cd43a08097007a 0x5c01f80090dd2)) (q (w 0x1744c240058006 0x128c03c80ed00d2 0x1bdc3a78097007a 0x140018017090e) (w 0xc004858a800b 0x13844e18736801b 0x5d4018800d0076 0x2439d84a70b76)))) (q (q (q (w 0x121c00280170886 0x1600480050126 0x2437484d30d85 0x1426f8003000a) (w 0x1bbc24286f68007 0xc056837c800b 0x3624287408013 0x26001800913a1)) (q (w 0xc008c48311e9 0xc2a686d6802b 0x250200bc0030ca2 0x5c36e8655018a) (w 0x1534321401782ae 0x23bc00480170d92 0x1eec01040178006 0x1a4a00cc04f070a))) (q (q (w 0x2b44e5401d8006 0x2b430b40238006 0x62019c7410063 0x6645080750226) (w 0x1e9c06b8049035d 0x17c00184a70b76 0x23c201bc0030dae 0x6600187670032)) (q (w 0xda407c80010e15 0x22f429d80510a6e 0x74c27f8511100a 0xa0c157824f100e) (w 0x34445e853a8003 0xabc40380010b46 0x175a000c28302ae 0x17c31b800100ee)))))) (q (q (q (q (q (w 0x600c872f0eea 0x42af807700dd 0x1b743ba80190e5e 0x2402582b7006e) (w 0xc4e88003002e 0xc0028003027e 0x82000c00311de 0x82002c0750102)) (q (w 0x4a004c075009e 0xc01180138096 0x185a00bc0030cf6 0x5c3a080ad0026) (w 0x12000c0030002 0x86c0a4801b0086 0x29401f800f012a 0xc000813e800b))) (q (q (w 0x121c000c00311de 0xac404280f88027 0x9cc2ac8507084a 0x5e0ab82830762) (w 0xc000801312fd 0x426d801c8003 0x4c001888e8027 0xc2c000c00109b6)) (q (w 0x17cc02085fe8027 0x12c30080990c22 0xc22480a30033 0x13c003401d8142) (w 0xe1c24b84a5007e 0x112400e80ad0032 0xc00080750026 0x137c000805f09a6)))) (q (q (q (w 0x12c01c40078002 0x134c35c80988033 0x6200ec00301e6 0x4009801d0006) (w 0x1ad40004007800e 0x182a003c003000e 0x4c25280ef0096 0xc00080070e8e)) (q (w 0x1d9c0c680b88003 0xa401840078006 0x1c04c8063001a 0x4003848b0002) (w 0xd9c48a80aa800f 0xce4109401380c6 0x10940fb89191376 0x74c0f3827309f2))) (q (q (w 0xa0c0ab8131002e 0x1dd437b84650cd2 0x33410682b707de 0x5c2418012802f) (w 0x19fa009c001000e 0x5e00180b30006 0x8400f802d02b1 0x1cbc03a836505ce)) (q (w 0x3cc23980b70746 0xd9c151804f00be 0x2200cc0a5001e 0xebc00c40098036) (w 0x19540b680c707c6 0x55c07983ef000a 0xa8c004805f0dee 0x67a002c00106ce))))) (q (q (q (w 0x3c429385a9004a 0x1d417380d10b12 0x166405b872f010e 0x1405d84e51286) (w 0x1dd438b80f307de 0x17c31b804f0dee 0x1b7400083670546 0xd4017808e800b)) (q (w 0x1d426180f10bde 0x16640b680b70e5e 0x21640338221012a 0x24002876f0942) (w 0x3c01f80a500be 0x5c3c086dd0546 0x3cc00983ef06ce 0x120c002c001000e))) (w 0xc2c001800511ea 0xb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033426006),(1,229),(2,1008911878170877992),(5,136347898577016),(6,136353669750868),(8,16644866173),(10,2031741),(19,37782510954693659789369373),(20,139102516093015),(21,16711122968),(25,136347495596056),(34,172881056634404904272801227475779668123673),(47,1745053),(49,8322211925),(55,136353737015324),(76,16912449560),(83,1008874494372872279),(94,138546787582048),(123,1026889992394014806),(135,136902083575872),(184,65967969625543085155113219779864010777),(219,125352446558295),(301,136903560691836),(348,138552828133500),(355,29319919527907518755242016),(357,1445725305884500000),(385,983009019209995691255138557970),(423,11806488200064071442464),(567,31133308234815861151760409),(630,3449113),(653,1139536064413335652),(667,1783483730447679532),(700,14610298737421724516418),(719,3514721),(860,15302557821),(861,125357211492416),(903,1720444883154198590),(977,423386195876323347),(979,3383679),(1024,138555109965948),(1038,139654687867004),(1156,38386863053418398291853341),(1164,1585320401457225760),(1237,139103254282336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x9a003c0030d71 0x1d84319872905ce 0xca004c48b0006 0x403180990052) (w 0x24641818578801f 0xc400401382ae 0x96402282c6802f 0x660ab83ef03e2)) (q (w 0x6e143827d0a6d 0x13b42cf870f0025 0x15742af82cb0f4e 0x242429b834f0ab2) (w 0x640ab83ef0f46 0xfbc0b880190036 0xa403787750e2e 0x1be2009c001002e))) (q (q (w 0x3c00986f70052 0x146a007c0050002 0x18c00782b9001a 0x54001800106ce) (w 0x1cc2007c02b001b 0x11241f7877108de 0x3c22d84d302ae 0x43c00680050002)) (q (w 0xfbc0044005801a 0x1124000845b00be 0x1aea004c005001a 0x1600280090006) (w 0x14003836704b5 0x5a002c001001a 0xc008800509b6 0x26aa002c00509be)))) (q (q (w 0x143ae8001014e 0xc00287550916 0x426c87688003 0x2002c4830006) (w 0xc002876709ba 0x2f2003c485000b 0x4003841909b2 0x3da000c0050916)) (q (w 0x40018767036e 0x2a003c485000b 0x1424580070002 0x122c000881d000b) (w 0x132c00180010ed6 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h74 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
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
  have good : Claims4 f s2713732 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1277 121),Z2409,Z3925⟩,⟨Z344,Z1559,(R (R u121 Z2945 121) u122 122),Z4011⟩,⟨Z645,Z1825,Z3341,Z4081⟩,⟨Z908,Z2222,Z3689,Z4165⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1391,(R (R Z2456 u44 44) u64 64),Z3943⟩,⟨(R u74 Z492 74),Z1591,(R u121 Z3040 121),Z4028⟩,⟨Z747,Z1905,Z3488,Z4102⟩,⟨Z962,Z2269,Z3763,Z962⟩⟩,⟨⟨Z139,(R u85 Z1475 85),(R Z2646 u119 119),Z3964⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),(R (R Z3236 u59 59) u64 64),Z4045⟩,⟨Z783,(R u37 Z1972 37),Z3546,Z4121⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2344,Z3862,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z180,Z1527,(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨Z550,Z1761,(R u128 (R u120 Z3310 120) 128),Z4064⟩,⟨Z810,(R u74 Z2158 74),Z3619,Z4141⟩,⟨(R u21 Z1130 21),Z2375,Z3900,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u74 Z1328 74),Z2415,Z3929⟩,⟨(R Z401 u104 104),Z1563,(R u58 (R u57 Z2950 57) 58),Z4016⟩,⟨(R Z669 u69 69),(R (R Z1844 u44 44) u52 52),Z3433,Z4085⟩,⟨Z927,Z2253,Z3721,Z927⟩⟩,⟨⟨(R u1 Z92 1),Z1422,(R Z2483 u104 104),Z3948⟩,⟨(R u74 Z499 74),Z1598,(R u128 (R u116 Z3083 116) 128),Z4033⟩,⟨Z760,(R u37 Z1909 37),Z3508,Z4106⟩,⟨Z971,(R u101 Z2310 101),Z3789,Z971⟩⟩,⟨⟨Z152,Z1496,(R u120 (R u116 Z2678 116) 120),Z3969⟩,⟨Z520,Z1725,(R u128 Z3293 128),Z4050⟩,⟨Z788,Z2016,Z3564,Z4125⟩,⟨(R u85 Z1066 85),Z2356,Z3868,(R u85 Z1066 85)⟩⟩,⟨⟨Z247,Z1537,(R Z2776 u56 56),Z3992⟩,⟨Z556,Z1774,Z3319,Z4068⟩,⟨Z818,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3649,Z4146⟩,⟨(R u21 Z1142 21),Z2385,Z3907,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2425,Z3933⟩,⟨(R (R Z405 u88 88) u104 104),Z1572,(R u58 (R u57 Z2954 57) 58),Z4020⟩,⟨(R Z693 u10 10),(R u37 (R Z1888 u5 5) 37),Z3439,Z4089⟩,⟨Z934,Z2260,Z3746,Z934⟩⟩,⟨⟨(R u65 Z117 65),Z1430,Z2594,Z3952⟩,⟨(R u74 Z503 74),(R (R Z1631 u28 28) u64 64),Z3158,Z4037⟩,⟨Z773,(R (R Z1957 u104 104) u118 118),Z3515,Z4112⟩,⟨Z989,Z2330,Z3823,Z989⟩⟩,⟨⟨Z159,Z1504,(R u120 (R u116 Z2685 116) 120),Z3973⟩,⟨Z541,Z1732,(R u128 (R u120 Z3299 120) 128),Z4054⟩,⟨Z793,(R Z2035 u56 56),Z3578,Z4131⟩,⟨(R u21 Z1077 21),Z2365,Z3881,(R u21 Z1077 21)⟩⟩,⟨⟨Z288,Z1545,(R u121 Z2935 121),Z3996⟩,⟨Z560,Z1800,Z3325,Z4072⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2196 u41 41) u59 59),Z3658,Z4152⟩,⟨Z1193,Z2389,Z3916,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1385,Z2435,Z3938⟩,⟨(R u74 (R u65 Z437 65) 74),Z1584,(R u121 Z3029 121),Z4024⟩,⟨(R u74 Z702 74),(R u101 Z1894 101),Z3454,Z4098⟩,⟨Z944,Z2264,Z3758,Z944⟩⟩,⟨⟨(R u65 Z127 65),Z1445,(R (R Z2617 u49 49) u52 52),Z3959⟩,⟨(R u74 Z507 74),(R u37 (R u1 Z1672 1) 37),Z3231,Z4041⟩,⟨Z777,(R u37 Z1961 37),Z3522,Z4116⟩,⟨(R (R Z1014 u28 28) u52 52),Z2340,Z3854,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z173,Z1514,(R u116 Z2689 116),Z3980⟩,⟨Z545,Z1753,(R u128 (R u120 Z3304 120) 128),Z4058⟩,⟨Z797,(R u121 Z2106 121),Z3614,Z4136⟩,⟨(R u85 Z1108 85),Z2370,Z3886,(R u85 Z1108 85)⟩⟩,⟨⟨Z332,Z1554,(R u121 Z2940 121),Z4002⟩,⟨(R (R Z590 u28 28) u44 44),Z1812,Z3333,Z4077⟩,⟨(R u85 (R u65 Z875 65) 85),Z2218,Z3665,Z4158⟩,⟨(R Z1206 u56 56),Z2394,Z3921,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1280 121),Z2412,Z3926⟩,⟨Z353,Z1560,(R u58 (R u57 Z2947 57) 58),Z4012⟩,⟨Z647,(R (R Z1839 u44 44) u52 52),Z3388,Z4082⟩,⟨Z920,Z2250,Z3708,Z4166⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1392,(R (R Z2458 u44 44) u64 64),Z3944⟩,⟨(R u74 Z495 74),Z1592,(R u121 Z3041 121),Z4029⟩,⟨Z748,(R u37 Z1906 37),Z3500,Z4103⟩,⟨Z967,Z2274,Z3764,Z967⟩⟩,⟨⟨Z141,(R u85 Z1482 85),(R u120 (R u116 Z2674 116) 120),Z3966⟩,⟨Z517,Z1712,(R u128 Z3241 128),Z4047⟩,⟨Z784,(R u101 Z1995 101),Z3547,Z4122⟩,⟨(R u85 Z1061 85),Z2345,Z3863,(R u85 Z1061 85)⟩⟩,⟨⟨Z182,Z1532,(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨Z551,Z1765,(R u128 Z3313 128),Z4065⟩,⟨Z811,(R u74 Z2161 74),Z3620,Z4142⟩,⟨(R u21 Z1131 21),Z2379,Z3901,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1336 u122 122),Z2417,Z3930⟩,⟨(R (R Z402 u88 88) u104 104),Z1566,(R u58 (R u57 Z2951 57) 58),Z4017⟩,⟨Z671,(R Z1866 u104 104),Z3434,Z4086⟩,⟨Z929,Z2254,Z3722,Z929⟩⟩,⟨⟨(R u1 Z99 1),Z1423,Z2537,Z3949⟩,⟨(R u74 Z500 74),Z1603,(R u121 Z3137 121),Z4034⟩,⟨Z764,(R u37 Z1910 37),Z3510,Z4108⟩,⟨Z979,(R u101 Z2316 101),Z3792,Z979⟩⟩,⟨⟨Z155,Z1500,(R u120 (R u116 Z2679 116) 120),Z3970⟩,⟨Z521,Z1726,(R u128 (R u120 Z3295 120) 128),Z4051⟩,⟨Z789,Z2022,Z3566,Z4126⟩,⟨(R u85 Z1069 85),Z2359,Z3874,(R u85 Z1069 85)⟩⟩,⟨⟨Z284,Z1539,Z2823,Z3993⟩,⟨Z557,Z1788,Z3321,Z4069⟩,⟨Z824,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3652,Z4147⟩,⟨(R u21 Z1144 21),Z2386,Z3909,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2426,Z3934⟩,⟨Z406,Z1573,(R u58 (R u57 Z2955 57) 58),Z4021⟩,⟨(R Z694 u10 10),(R u101 Z1889 101),Z3449,Z4090⟩,⟨Z936,Z2261,Z3747,Z936⟩⟩,⟨⟨(R u65 Z118 65),Z1431,Z2613,Z3953⟩,⟨(R u74 Z504 74),(R (R Z1632 u28 28) u64 64),(R (R Z3182 u61 61) u64 64),Z4038⟩,⟨Z774,Z1958,Z3517,Z4113⟩,⟨Z995,Z2332,Z3824,Z995⟩⟩,⟨⟨Z160,Z1511,(R u120 (R u116 Z2686 116) 120),Z3975⟩,⟨Z542,Z1737,(R u128 (R u120 Z3301 120) 128),Z4055⟩,⟨Z794,(R u121 Z2093 121),Z3579,Z4132⟩,⟨(R u21 Z1078 21),Z2366,Z3883,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1546,(R u121 Z2937 121),Z3998⟩,⟨Z565,Z1808,Z3327,Z4073⟩,⟨(R u85 (R u65 Z862 65) 85),Z2204,Z3660,Z4153⟩,⟨Z1196,Z2390,Z3918,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1388,Z2437,Z3939⟩,⟨(R u74 Z488 74),Z1585,(R u121 Z3037 121),Z4025⟩,⟨Z705,(R u101 Z1895 101),Z3458,Z4099⟩,⟨Z945,Z2265,Z3759,Z945⟩⟩,⟨⟨(R u65 Z128 65),Z1446,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3960⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4042⟩,⟨Z778,(R u37 Z1962 37),Z3524,Z4117⟩,⟨(R (R Z1015 u28 28) u52 52),Z2341,Z3858,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z174,Z1515,(R u120 (R u116 Z2690 116) 120),Z3981⟩,⟨Z546,Z1755,(R u128 (R u120 Z3305 120) 128),Z4059⟩,⟨Z805,Z2117,Z3615,Z4138⟩,⟨(R u85 Z1110 85),Z2372,Z3895,(R u85 Z1110 85)⟩⟩,⟨⟨Z334,Z1556,(R u121 Z2941 121),Z4004⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1814,Z3335,Z4078⟩,⟨Z883,Z2219,Z3666,Z4159⟩,⟨(R u121 Z1265 121),Z2399,Z3922,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1288,Z2413,Z3927⟩,⟨Z372,Z1561,(R u58 (R u57 Z2948 57) 58),Z4013⟩,⟨Z648,(R (R Z1842 u44 44) u52 52),Z3427,Z4083⟩,⟨Z923,Z2251,Z3716,Z4167⟩⟩,⟨⟨Z88,Z1393,(R (R Z2460 u44 44) u64 64),Z3945⟩,⟨(R u74 Z497 74),Z1596,Z3052,Z4031⟩,⟨Z749,(R u37 Z1907 37),Z3501,Z4104⟩,⟨Z968,Z2275,Z3784,Z968⟩⟩,⟨⟨Z149,(R u85 Z1487 85),(R u116 Z2675 116),Z3967⟩,⟨Z518,Z1723,(R u128 Z3247 128),Z4048⟩,⟨Z785,(R u101 Z1997 101),Z3550,Z4123⟩,⟨(R u85 Z1062 85),Z2349,Z3864,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,Z1533,(R u101 (R u85 Z2745 85) 101),Z3988⟩,⟨Z554,Z1770,Z3317,Z4066⟩,⟨Z812,(R Z2164 u122 122),Z3632,Z4143⟩,⟨(R u21 Z1132 21),Z2382,Z3903,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,Z2420,Z3931⟩,⟨(R (R Z403 u88 88) u104 104),Z1569,(R u58 (R u57 Z2952 57) 58),Z4018⟩,⟨Z681,(R u37 Z1873 37),Z3436,Z4087⟩,⟨Z932,Z2256,Z3724,Z932⟩⟩,⟨⟨(R u65 Z115 65),Z1424,Z2541,Z3950⟩,⟨(R u74 Z501 74),Z1606,(R u121 Z3138 121),Z4035⟩,⟨Z771,(R u101 Z1938 101),Z3512,Z4109⟩,⟨Z982,Z2325,Z3810,Z982⟩⟩,⟨⟨Z156,Z1501,(R u120 (R u116 Z2680 116) 120),Z3971⟩,⟨Z522,Z1727,(R u128 Z3296 128),Z4052⟩,⟨Z790,Z2029,Z3572,Z4127⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2361,Z3875,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z286,Z1543,Z2824,Z3994⟩,⟨Z558,Z1796,Z3322,Z4070⟩,⟨Z826,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3654,Z4148⟩,⟨(R u85 Z1166 85),Z2387,Z3910,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1366 u28 28) u59 59),Z2427,Z3935⟩,⟨(R u1 Z417 1),Z1580,(R u58 (R u57 Z2956 57) 58),Z4022⟩,⟨(R Z697 u10 10),(R u101 Z1890 101),Z3451,Z4091⟩,⟨Z941,Z2262,Z3752,Z941⟩⟩,⟨⟨(R u65 Z125 65),Z1432,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3954⟩,⟨(R u74 Z505 74),(R u128 Z1642 128),(R (R Z3209 u118 118) u122 122),Z4039⟩,⟨Z775,(R u37 Z1959 37),Z3519,Z4114⟩,⟨(R (R Z1011 u28 28) u52 52),Z2333,Z3825,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z161,Z1512,(R u116 Z2687 116),Z3978⟩,⟨Z543,Z1749,(R u128 Z3302 128),Z4056⟩,⟨Z795,(R u121 Z2096 121),Z3602,Z4133⟩,⟨(R u21 Z1080 21),Z2367,Z3884,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1550,(R u121 Z2938 121),Z4000⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1809,Z3328,Z4074⟩,⟨(R u85 (R u65 Z868 65) 85),Z2215,Z3661,Z4156⟩,⟨Z1199,Z2391,Z3919,Z1199⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1389,Z2444,Z3940⟩,⟨(R u74 Z489 74),Z1586,(R u121 Z3038 121),Z4026⟩,⟨(R u74 Z708 74),(R u101 Z1898 101),Z3460,Z4100⟩,⟨Z946,Z2267,Z3760,Z946⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),(R (R Z2619 u52 52) u59 59),Z3962⟩,⟨Z513,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4043⟩,⟨Z780,(R u37 Z1969 37),Z3525,Z4118⟩,⟨(R Z1036 u88 88),Z2342,Z3860,(R Z1036 u88 88)⟩⟩,⟨⟨Z176,Z1516,(R u120 (R u116 Z2691 116) 120),Z3982⟩,⟨Z547,Z1756,(R u128 (R u120 Z3307 120) 128),Z4062⟩,⟨Z807,(R (R (R Z2139 u10 10) u41 41) u44 44),Z3616,Z4139⟩,⟨(R (R Z1128 u88 88) u118 118),Z2373,Z3896,(R (R Z1128 u88 88) u118 118)⟩⟩,⟨⟨Z335,Z1557,(R u121 Z2943 121),Z4007⟩,⟨Z616,Z1818,Z3337,Z4079⟩,⟨Z898,Z2220,Z3668,Z4160⟩,⟨(R u121 Z1268 121),Z2401,Z3923,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1309 u10 10) u25 25) u28 28),Z2414,Z3928⟩,⟨(R Z400 u88 88),Z1562,(R u58 (R u57 Z2949 57) 58),Z4014⟩,⟨(R Z665 u69 69),(R (R Z1843 u44 44) u52 52),Z3432,Z4084⟩,⟨Z924,Z2252,Z3719,Z924⟩⟩,⟨⟨(R u1 Z90 1),Z1421,(R (R Z2461 u44 44) u64 64),Z3946⟩,⟨(R u74 Z498 74),Z1597,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4032⟩,⟨Z759,(R u37 Z1908 37),Z3505,Z4105⟩,⟨Z970,(R u37 Z2285 37),Z3787,Z970⟩⟩,⟨⟨Z150,(R u85 Z1488 85),(R u116 Z2677 116),Z3968⟩,⟨Z519,Z1724,(R u128 (R u120 Z3292 120) 128),Z4049⟩,⟨Z787,(R (R Z2009 u104 104) u119 119),Z3551,Z4124⟩,⟨(R u85 Z1065 85),Z2354,Z3866,(R u85 Z1065 85)⟩⟩,⟨⟨Z191,Z1536,(R u101 (R u85 Z2746 85) 101),Z3989⟩,⟨Z555,Z1773,Z3318,Z4067⟩,⟨Z817,Z2170,Z3635,Z4145⟩,⟨(R u21 Z1133 21),Z2383,Z3906,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2421,Z3932⟩,⟨(R (R Z404 u88 88) u104 104),Z1571,(R u58 (R u57 Z2953 57) 58),Z4019⟩,⟨(R Z692 u10 10),(R u37 Z1879 37),Z3437,Z4088⟩,⟨Z933,Z2259,Z3742,Z933⟩⟩,⟨⟨(R u65 Z116 65),Z1425,(R (R Z2592 u118 118) u122 122),Z3951⟩,⟨(R u74 Z502 74),(R (R Z1629 u28 28) u64 64),Z3155,Z4036⟩,⟨Z772,(R u101 Z1940 101),Z3514,Z4111⟩,⟨Z985,Z2329,Z3816,Z985⟩⟩,⟨⟨Z158,Z1503,(R u120 (R u116 Z2684 116) 120),Z3972⟩,⟨Z538,Z1728,(R u128 (R u120 Z3298 120) 128),Z4053⟩,⟨Z791,(R Z2034 u56 56),Z3575,Z4130⟩,⟨Z1076,Z2362,Z3880,Z1076⟩⟩,⟨⟨Z287,Z1544,(R Z2829 u56 56),Z3995⟩,⟨Z559,Z1799,Z3323,Z4071⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2195 u44 44) u59 59),Z3656,Z4151⟩,⟨Z1187,Z2388,Z3915,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1377,Z2432,Z3937⟩,⟨(R u74 (R u65 Z434 65) 74),Z1582,(R u121 Z3028 121),Z4023⟩,⟨(R u74 Z698 74),(R u101 Z1891 101),Z3452,Z4097⟩,⟨Z943,Z2263,Z3756,Z943⟩⟩,⟨⟨(R u65 Z126 65),Z1436,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3958⟩,⟨(R u74 Z506 74),(R u37 (R u1 Z1666 1) 37),Z3211,Z4040⟩,⟨Z776,(R u37 Z1960 37),Z3521,Z4115⟩,⟨(R (R Z1013 u28 28) u52 52),Z2339,Z3830,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z172,Z1513,(R u116 Z2688 116),Z3979⟩,⟨Z544,Z1752,(R u128 Z3303 128),Z4057⟩,⟨Z796,(R u121 Z2102 121),Z3613,Z4135⟩,⟨(R u21 Z1081 21),Z2368,Z3885,(R u21 Z1081 21)⟩⟩,⟨⟨Z331,Z1553,(R u121 Z2939 121),Z4001⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1811,Z3331,Z4076⟩,⟨(R u85 (R u65 Z873 65) 85),Z2217,Z3663,Z4157⟩,⟨(R Z1205 u56 56),Z2392,Z3920,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1390,Z2450,Z3942⟩,⟨(R u74 Z491 74),Z1587,(R u121 Z3039 121),Z4027⟩,⟨Z721,(R u101 (R Z1904 u69 69) 101),Z3467,Z4101⟩,⟨Z957,Z2268,Z3762,Z957⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1455 21),(R u116 Z2630 116),Z3963⟩,⟨Z515,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4044⟩,⟨Z781,(R u37 Z1970 37),Z3545,Z4119⟩,⟨(R u21 Z1044 21),Z2343,Z3861,(R u21 Z1044 21)⟩⟩,⟨⟨Z179,Z1525,(R u120 (R u116 Z2692 116) 120),Z3983⟩,⟨Z548,Z1758,(R u128 (R u120 Z3308 120) 128),Z4063⟩,⟨Z808,(R u74 Z2156 74),Z3618,Z4140⟩,⟨Z1129,Z2374,Z3897,Z1129⟩⟩,⟨⟨Z343,Z1558,(R u121 Z2944 121),Z4008⟩,⟨(R Z643 u5 5),Z1822,Z3339,Z4080⟩,⟨Z899,Z2221,Z3670,Z4161⟩,⟨(R u121 Z1274 121),Z2408,Z3924,(R u121 Z1274 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
