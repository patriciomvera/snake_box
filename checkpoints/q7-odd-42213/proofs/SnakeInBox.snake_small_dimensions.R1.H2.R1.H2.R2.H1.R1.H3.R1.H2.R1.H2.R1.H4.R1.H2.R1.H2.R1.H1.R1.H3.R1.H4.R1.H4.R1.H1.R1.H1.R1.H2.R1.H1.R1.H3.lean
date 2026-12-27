import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2604076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 14966972615) (lf 2072701)) (node (lf 7674638256168252850316) (lf 35737416572945) (lf 16846151899) (lf 3309861)) (node (lf 100615582834823) (lf 16845889723) (lf 1153045214564942032) (lf 85771570872336)) (node (lf 18144022470673) (lf 1581121) (lf 140203773452495) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 15435874376) (lf 10000343173) (lf 10000343173)) (lf 96768366002340) (lf 1080978823360118928) (lf 1720444884832075838)) (node (lf 29138736029715) (lf 132503030800529) (lf 123709890977949) (lf 3522871)) (node (lf 720660063086346376) (lf 139101174472891) (lf 7449927719) (lf 105563317338136)) (node (lf 88521357598865) (lf 1153027620231053472) (lf 1153054011731837136) (lf 1925283))) (node (node (node (lf 13356032135) (lf 14362173526) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 990909030104334484) (lf 141304358904033)) (node (lf 86321931657349) (lf 1482805) (lf 69825498701911) (lf 3211609)) (node (lf 120409073868947) (lf 9298010295745849426076) (lf 909419) (lf 92369446043676)) (node (lf 303139) (lf 118211393151111) (lf 2023603) (lf 131952670539816))) (node (node (node (lf 112710479126669) (lf 16108052592) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 712777) (lf 3260675)) (node (lf 30238247673875) (lf 1396149973036711958) (lf 140202699612375) (lf 3391859)) (node (lf 121508719763613) (lf 106115691372703) (lf 16980484301) (lf 100066161770526)) (node (lf 12148088997) (lf 1925339) (lf 17114783927) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 16040714383) (lf 139105067180221)) (node (lf 1543675923) (lf 132503030849705) (lf 9224371956933029675162) (lf 3195179)) (node (lf 118208171532435) (lf 1548349) (lf 1153045214564843680) (lf 9664225296)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 9372026984762365821102) (lf 1597603))) (node (node (node (lf 11074183301) (lf 16912449608) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 14698586323) (lf 141304358756543)) (node (lf 29138736029701) (lf 1466419) (lf 139103322218709) (lf 3408193)) (node (lf 87971199107208) (lf 106115557138605) (lf 1071983720075411622) (lf 116558433779736)) (node (lf 123708011454623) (lf 680003) (lf 1153054011731607728) (lf 16912769148))) (node (node (node (lf 92918464454791) (lf 139652339056726) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 1098999269653250196) (lf 141304224686273)) (node (lf 117108257235077) (lf 1387141674136010772) (lf 69825364418591) (lf 3318163)) (node (lf 981886983818403986) (lf 35738356211759) (lf 1958123) (lf 10469531676)) (node (lf 1351843) (lf 963883583311200390) (lf 1859795) (lf 13087703092))) (node (node (node (lf 25840603766799) (lf 139654083887216) (lf 25840603766799) (lf 25840603766799)) (lf 16040468655) (lf 696345) (lf 3350935)) (node (lf 47832446984211) (lf 135802505322663) (lf 122609976598687) (lf 3219847)) (node (lf 8117414157133615890572) (lf 140200686117023) (lf 69826572574799) (lf 10603790366)) (node (lf 12148056197) (lf 14027432133) (lf 2056315) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 132506252353743) (lf 9445872513900345131228)) (node (lf 14161191059) (lf 106114751766697) (lf 68725987057749) (lf 3375413)) (node (lf 118209782210711) (lf 35738221977629) (lf 15906414757) (lf 117657408552976)) (node (lf 35736342732817) (lf 141300197744801) (lf 62129856946225) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 126458065109076) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 14698569875) (lf 9445881521099734106302)) (node (lf 46732801122309) (lf 3959873587) (lf 139103322218653) (lf 3162443)) (node (lf 50029859676187) (lf 139101174472877) (lf 7584145481) (lf 10201423896)) (node (lf 123705863938193) (lf 1728707) (lf 2023669) (lf 11274838056))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 1108007568553951430) (lf 1157564759124345024)) (node (lf 117110136348821) (lf 846776247694688404) (lf 140202833862875) (lf 3342691)) (node (lf 51129505521685) (lf 69823216705591) (lf 68727060930605) (lf 117658213859356)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2072821) (lf 126455917625396))) (node (node (lf 113810124972175) (lf 12819226767) (lf 12691792315561036808216) (lf 3522833)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 1843297) (lf 3441021)) (node (lf 86441664369572614550765582) (lf 105015642808479) (lf 69826438094895) (lf 126454441230366)) (node (lf 30239321546759) (lf 15906480325) (lf 8523833403) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 123709085556881) (lf 9335178535360133824700)) (node (lf 12013756563) (lf 132504104607917) (lf 68725718491165) (lf 3522869)) (node (lf 1253401) (lf 68723570810925) (lf 134155586797732) (lf 10200834072)) (node (lf 53330676293657) (lf 869299194305052832) (lf 132507192107185) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 138552693194836) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 6241820693) (lf 9408965512754617893054)) (node (lf 117108257235091) (lf 12550856883) (lf 139103053652125) (lf 3342667)) (node (lf 120407060603027) (lf 139100905906333) (lf 925737) (lf 139648178307096)) (node (lf 123708011454617) (lf 13758931077) (lf 2007219) (lf 117659019165736))) (node (node (node (lf 42333143965709) (lf 15772467302) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 1108007568553853078) (lf 3187075)) (node (lf 7822230220957885309074) (lf 9002857884217955877012) (lf 123710025162911) (lf 3211631)) (node (lf 103914654638235) (lf 106115691405495) (lf 16175177901) (lf 138548935098396)) (node (lf 99517413531813) (lf 1695939) (lf 2007221) (lf 13087719478))) (node (node (lf 1187857) (lf 26941189333009) (lf 14967087323) (lf 3522845)) (node (lf 118207768879251) (lf 12819341499) (lf 123710025212065) (lf 3408255)) (node (lf 8191075032088930599054) (lf 7084410014100092207262) (lf 132507192058031) (lf 11275624488)) (node (lf 100617059377319) (lf 14027448519) (lf 17114816731) (lf 589891))))) (node (node (node (node (node (lf 155655) (lf 14362894422) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 16040714439) (lf 1711436586065690716)) (node (lf 7674638256168252850312) (lf 62126769446953) (lf 14967070875) (lf 3211559)) (node (lf 118207768879239) (lf 12550824091) (lf 1013431976714698912) (lf 86871082516496)) (node (lf 35736342749213) (lf 1441187619047702576) (lf 140203773452463) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 876616) (lf 11074084997) (lf 11074084997)) (lf 92919873962120) (lf 1728595) (lf 1720444884831944766)) (node (lf 29139004465171) (lf 132504104607889) (lf 139103053766869) (lf 3359035)) (node (lf 720660063086346376) (lf 103916399665309) (lf 131407143297191) (lf 10201096216)) (node (lf 106113677910169) (lf 1153027620096835744) (lf 1153054011731837104) (lf 16107044899))) (node (node (node (lf 7305658333200028598407) (lf 15772336214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 1098999269653364884) (lf 141304358904001)) (node (lf 99516339658901) (lf 1387141674136125476) (lf 53332690001951) (lf 3178845)) (node (lf 837756402579759250) (lf 1564735) (lf 876643) (lf 98966515908636)) (node (lf 319523) (lf 127007486173319) (lf 2056419) (lf 138549740404776))) (node (node (node (lf 112711552868493) (lf 16912449643) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 712729) (lf 3293443)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 122610245099679) (lf 3252619)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 16980484269) (lf 105563719991326)) (node (lf 11342749829) (lf 1053962173398220994) (lf 16577781975) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 1712209) (lf 141304224653501)) (node (lf 10134659219) (lf 106114751783057) (lf 1810525) (lf 3244331)) (node (lf 118209782145171) (lf 35738222026805) (lf 1153045214430625952) (lf 13087408144)) (node (lf 53328528793617) (lf 106115691421873) (lf 9372022478413690945710) (lf 589859))) (node (node (node (lf 13221666949) (lf 17046683720) (lf 13221666949) (lf 13221666949)) (lf 368675) (lf 14295916691) (lf 140204578824383)) (node (lf 46732801155093) (lf 3691421747) (lf 123709890928797) (lf 3440961)) (node (lf 87971199090824) (lf 106115557138589) (lf 1108012517094375590) (lf 117657945423896)) (node (lf 88521223381137) (lf 811075) (lf 1153054011597390000) (lf 17046683683))) (node (node (node (lf 92919001325703) (lf 126458870415456) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 1761367) (lf 141304224555201)) (node (lf 117110136316053) (lf 103915996995749) (lf 69825364353055) (lf 3375457)) (node (lf 981886983952621714) (lf 35738356211743) (lf 1925347) (lf 13087506460)) (node (lf 1368227) (lf 1035941177349128326) (lf 1859763) (lf 12080185396))) (node (node (lf 43432789811215) (lf 12819226791) (lf 794697) (lf 3416479)) (node (lf 30238650327047) (lf 855784546461073558) (lf 140202699579551) (lf 3375485)) (node (lf 1302559) (lf 105015911309471) (lf 69826572574767) (lf 116558836432926)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 8523849851) (lf 12885491776)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 123709085573265) (lf 9445872513900345131196)) (node (lf 10403111059) (lf 97318390276241) (lf 68725987057693) (lf 3391797)) (node (lf 118209782145159) (lf 68723839311925) (lf 134156258132164) (lf 123154966773776)) (node (lf 53328528777233) (lf 106115557105825) (lf 7584210993) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 14227955796) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 1744981) (lf 9445881521099733975230)) (node (lf 83418980732527781374738436) (lf 12282405043) (lf 139103053717709) (lf 3195211)) (node (lf 87421711769747) (lf 139101174472861) (lf 843849) (lf 15771828248)) (node (lf 123708011454621) (lf 1859779) (lf 2056437) (lf 13087604776))) (node (node (node (lf 684626317392527492) (lf 138553498501216) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611185293) (lf 999917328870719638) (lf 1157564759124213952)) (node (lf 117110136283269) (lf 1098981675319574692) (lf 123710025195679) (lf 3260781)) (node (lf 51131384602653) (lf 69823216672815) (lf 13429734148749316948012) (lf 123155772080156)) (node (lf 29140078370853) (lf 1695949) (lf 16980549845) (lf 131953475846196))) (node (node (lf 113810124955783) (lf 16040583343) (lf 1794139) (lf 3178773)) (node (lf 84023517438318590189256710) (lf 1107989974220062870) (lf 53332690051105) (lf 3539325)) (node (lf 88521357615255) (lf 140200551833775) (lf 110620845065368920025317422) (lf 131951999451166)) (node (lf 56628540203047) (lf 13758931085) (lf 17114833147) (lf 126456722931776)))) (node (node (node (node (lf 873787397950718084) (lf 14227767368) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670245) (lf 132505178579089) (lf 9445872510601273245884)) (node (lf 14161240211) (lf 132503030833297) (lf 105180088500219139439820828) (lf 3359031)) (node (lf 84122774184073) (lf 68723570810909) (lf 1099008066618687652) (lf 10939990040)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 141303419363537) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 139652204838996) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 12544200348022960848916) (lf 141304359002353)) (node (lf 99516339626131) (lf 12282388627) (lf 9298167940976811278492) (lf 3227987)) (node (lf 120409073885339) (lf 7084401006900703232156) (lf 7583899689) (lf 86871887822876)) (node (lf 123708011454609) (lf 14295801989) (lf 2056439) (lf 123156577386536))) (node (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 9076798001593970114710) (lf 3195139)) (node (lf 7822230220957683957892) (lf 1098981675319459988) (lf 140202833862863) (lf 3285391)) (node (lf 86322065875085) (lf 106115691405471) (lf 139104396091597) (lf 139648446742556)) (node (lf 95119098552453) (lf 1794255) (lf 16443416757) (lf 12214403126))) (node (node (lf 82209907429036952849072136) (lf 62126769446959) (lf 16846135515) (lf 3522847)) (node (lf 87421443301511) (lf 12685107355) (lf 141302345490593) (lf 3441023)) (node (lf 8191210140627843104910) (lf 9371810785588751548590) (lf 140203907735759) (lf 12080021539)) (node (lf 96218610196615) (lf 14966989007) (lf 17114816699) (lf 1597512))))) (node (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (lf 100617059360903) (lf 13893165199) (lf 1711436586065690684)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 14698569883) (lf 3309863)) (node (lf 118209782161559) (lf 16845856923) (lf 1153045214564941984) (lf 9663963152)) (node (lf 53328528793629) (lf 1441187619047702560) (lf 131407143362735) (lf 1597475))) (node (node (node (lf 13221568645) (lf 1925192) (lf 13221568645) (lf 13221568645)) (lf 96768366002312) (lf 102157552558725185994768402) (lf 1720444884026638398)) (node (lf 46732801122323) (lf 8855301943827497320616) (lf 121510733455517) (lf 3522875)) (node (lf 87971199107220) (lf 139100906021045) (lf 1108016365720846534) (lf 13087473688)) (node (lf 123705863954585) (lf 1597507) (lf 1085498367919390896) (lf 16107462768))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1098995421161226388) (lf 141304358772929)) (node (lf 117108525703317) (lf 1387141674136125460) (lf 69825498701855) (lf 3342685)) (node (lf 981871590655615122) (lf 35738356244535) (lf 1007723) (lf 100066027552796)) (node (lf 417827) (lf 127008023044231) (lf 2056403) (lf 139649252048936))) (node (node (node (lf 112710479093893) (lf 17047576702) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 794709) (lf 3318163)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 140202699612319) (lf 3449251)) (node (lf 8117288054694580748428) (lf 106115691307167) (lf 9298240007368015970476) (lf 10603749406)) (node (lf 99517413499013) (lf 1679437) (lf 16577781943) (lf 131953610063926)))) (node (node (node (node (lf 1335429) (lf 1925187) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 62128917192777) (lf 141304224522429)) (node (lf 10403094675) (lf 132504104607919) (lf 68725718605909) (lf 3309867)) (node (lf 100615985488007) (lf 68723570860085) (lf 13060772241828601151522) (lf 9664266256)) (node (lf 53330676293663) (lf 106115691421857) (lf 1974385) (lf 1335368))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 14698602707) (lf 140203773386943)) (node (lf 29139004465157) (lf 3959857203) (lf 139103322218701) (lf 3522881)) (node (lf 1269787) (lf 139101174472885) (lf 9076870067985174806694) (lf 123155503644696)) (node (lf 106113677893785) (lf 1614019) (lf 1007667) (lf 17046986878))) (node (node (node (lf 84122371432581) (lf 15033262176) (lf 84122371432581) (lf 84122371432581)) (lf 11879686285) (lf 6376054807) (lf 141303419248833)) (node (lf 99516339626117) (lf 103915996881045) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 1286173) (lf 69823350956087) (lf 2056427) (lf 10469572636)) (node (lf 1466531) (lf 647245) (lf 1728691) (lf 116560312827956))) (node (node (lf 87420906365063) (lf 11745419407) (lf 794649) (lf 3547567)) (node (lf 47830836371463) (lf 1107989974220161190) (lf 9371954918371161129118) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 140200551866551) (lf 69826438291535) (lf 117658348077086)) (node (lf 1368103) (lf 15906513101) (lf 8389615707) (lf 116561118134336)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 132505178595473) (lf 9445872513900345000124)) (node (lf 12013723795) (lf 132503030833321) (lf 68725718556749) (lf 3424565)) (node (lf 6715326495144419672198) (lf 68723839311901) (lf 134156258132132) (lf 85772107743256)) (node (lf 53330676293661) (lf 141300197728433) (lf 141303419363565) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 15772319828) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 6241820755) (lf 9445881521099197104318)) (node (lf 86321931657363) (lf 12550840499) (lf 121510330736797) (lf 3244363)) (node (lf 102815008792731) (lf 103915996946589) (lf 843817) (lf 131951596797976)) (node (lf 106113677861009) (lf 14295867589) (lf 2007267) (lf 11274879016))) (node (node (node (lf 756683911430455428) (lf 139653010145376) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 1108007568553951382) (lf 1157563658807279808)) (node (lf 6641530511650192507012) (lf 1098981675319574676) (lf 123710025162959) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 69823216672799) (lf 16980517101) (lf 126454307012636)) (node (lf 29139809902597) (lf 1679555) (lf 16980549813) (lf 105565330604086))) (node (node (lf 927837190414786694) (lf 16040452239) (lf 6376104027) (lf 3277079)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 6510321697) (lf 3359103)) (node (lf 122608365592727) (lf 140200551833759) (lf 140203907735783) (lf 139648580960286)) (node (lf 56628540137479) (lf 15906480269) (lf 16980599003) (lf 131954281152576)))) (node (node (node (node (lf 2483200005) (lf 14362001480) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 132506252353681) (lf 2089087)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 123709890978005) (lf 3408183)) (node (lf 88520954929289) (lf 106115557187765) (lf 134156257886372) (lf 92369177608216)) (node (lf 88521357631633) (lf 1153027620231151776) (lf 132507191877809) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 117112149942421) (lf 141304359002337)) (node (lf 117108525670547) (lf 12550824083) (lf 9298154428528259072156) (lf 3277139)) (node (lf 102815008776339) (lf 9298023808194401697964) (lf 598057) (lf 10469269532)) (node (lf 8265006124671624773776) (lf 954875284410613892) (lf 2023651) (lf 126455112319016))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 712789) (lf 3227907)) (node (lf 7822230220957885309060) (lf 1499191) (lf 123710025097375) (lf 3342703)) (node (lf 121506572230805) (lf 140200686117051) (lf 139104396091565) (lf 10603487262)) (node (lf 11611218085) (lf 1925327) (lf 17114783975) (lf 116560447045686))) (node (node (lf 6493974569610265067656) (lf 35737416605737) (lf 14832853147) (lf 3178789)) (node (lf 100615985504407) (lf 16845873339) (lf 141302345474257) (lf 3539327)) (node (lf 8191210140627843072142) (lf 9371810785588751483038) (lf 140203907735727) (lf 12080930868)) (node (lf 127005338443943) (lf 16040730831) (lf 16846119099) (lf 14227767363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 16040845519) (lf 1711436586065559612)) (node (lf 1204243) (lf 97318524493969) (lf 16846119067) (lf 3162411)) (node (lf 100615985488019) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 10939924496)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 1335363))) (node (node (node (lf 13221601413) (lf 16107044936) (lf 13221601413) (lf 13221601413)) (lf 96768365985928) (lf 14430150867) (lf 141304358887615)) (node (lf 29139004497941) (lf 8855234388183685070992) (lf 123709890928845) (lf 3375425)) (node (lf 84122707067016) (lf 139100906021021) (lf 1108016365720846502) (lf 10201137176)) (node (lf 123705863954577) (lf 565315) (lf 9445818464107209818288) (lf 16912449571))) (node (node (node (lf 84122371432583) (lf 138552827412566) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 9003002017000365523092) (lf 141304224686305)) (node (lf 99516071190661) (lf 1387137825643986964) (lf 69825364451359) (lf 3211615)) (node (lf 981886983952629915) (lf 69823350956091) (lf 1941739) (lf 105563585773596)) (node (lf 811043) (lf 1035945575865442498) (lf 2056371) (lf 12080144436))) (node (node (node (lf 918828892453707908) (lf 138554572243056) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 696393) (lf 3326211)) (node (lf 30238650327059) (lf 105015642742935) (lf 140202699579599) (lf 3187075)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 1957999) (lf 13087522846)) (node (lf 12148121765) (lf 7315628109) (lf 16577650871) (lf 139650191573046)))) (node (node (node (node (lf 1597573) (lf 16107044931) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 62128917192721) (lf 139104127525053)) (node (lf 12013707411) (lf 132503030849681) (lf 68725718605853) (lf 3326251)) (node (lf 118208171532423) (lf 35738221977645) (lf 1892579) (lf 116557896908816)) (node (lf 35736342732825) (lf 106115691323553) (lf 7584211053) (lf 14227767331))) (node (node (node (lf 2617434119) (lf 123159530176596) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 14430134419) (lf 9445881521099734106334)) (node (lf 46732801187861) (lf 3557187603) (lf 123709890863261) (lf 3547567)) (node (lf 32437673631771) (lf 106115557073053) (lf 925799) (lf 126454038577176)) (node (lf 123705863938201) (lf 1630403) (lf 1666398938913718322) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 15772418144) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 122609976533143) (lf 1157564759124345056)) (node (lf 117108525670533) (lf 134702859460773) (lf 123710025195735) (lf 3539297)) (node (lf 18143888236565) (lf 69823350956063) (lf 1941613) (lf 116558702215196)) (node (lf 1859747) (lf 745551) (lf 9224480056518695862450) (lf 117659824472116))) (node (node (lf 96217938927759) (lf 16040452263) (lf 598041) (lf 3383707)) (node (lf 47832447049751) (lf 1107989974220161174) (lf 9371950412022486253726) (lf 3416479)) (node (lf 86441664369572614550798350) (lf 140200551866527) (lf 69826438291503) (lf 123155906297886)) (node (lf 30239724216359) (lf 14832738501) (lf 8389615675) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 2751782949) (lf 132506252353741) (lf 9445872513899808129212)) (node (lf 14161207443) (lf 106114751766673) (lf 68725718556701) (lf 3506485)) (node (lf 7896026205551422750854) (lf 33538661785629) (lf 129757540286628) (lf 86871619387416)) (node (lf 35736342700049) (lf 141300197728417) (lf 132507192107217) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 131955623329876) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 5704933397) (lf 9445881518900173848766)) (node (lf 99516071190675) (lf 12148170899) (lf 139103053717661) (lf 3293515)) (node (lf 120407194837147) (lf 139100905971885) (lf 925769) (lf 138548666662936)) (node (lf 123705863905425) (lf 117111747289221) (lf 2007251) (lf 116559507521576))) (node (node (node (lf 24740957921293) (lf 15435915366) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 1108003719927611542) (lf 3162371)) (node (lf 7822122132367603810436) (lf 1098977826827436180) (lf 140202833862871) (lf 3342701)) (node (lf 88521223397525) (lf 69823216607263) (lf 16175177933) (lf 131951865233436)) (node (lf 10773096719422698307588) (lf 1794253) (lf 2007253) (lf 12214362166))) (node (node (lf 927837191354310790) (lf 1450033) (lf 6241869907) (lf 3293463)) (node (lf 100615582834835) (lf 94905178124558541550665754) (lf 12986944728738600452128) (lf 3383707)) (node (lf 7010483411371519295630) (lf 140200551768223) (lf 132507192058063) (lf 11274616867)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 16980598971) (lf 139650862661696)))) (node (node (node (node (lf 9463472261) (lf 15033172040) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 1008921229322190992) (lf 1720444884832075870)) (node (lf 1220629) (lf 132504104607913) (lf 139103322218715) (lf 3424567)) (node (lf 88520954912905) (lf 106115557187741) (lf 1892455) (lf 100065759117336)) (node (lf 123705863954589) (lf 9445602264933595480224) (lf 132507057660081) (lf 1925155))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 1098999269653364932) (lf 141304359002305)) (node (lf 117110136283283) (lf 6863008549520194945170) (lf 1826911) (lf 3490133)) (node (lf 120409073901723) (lf 9298023808194401632412) (lf 893035) (lf 10940022812)) (node (lf 1335331) (lf 127008023109831) (lf 2023635) (lf 15771959336))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 794711) (lf 3252619)) (node (lf 1237015) (lf 1396149973036711974) (lf 140202833862815) (lf 3359091)) (node (lf 103914654638229) (lf 106115691372719) (lf 132507057627309) (lf 10940039198)) (node (lf 99517145063557) (lf 1794243) (lf 17114783959) (lf 117659958689846))) (node (node (lf 7674566190327676371080) (lf 62126769446957) (lf 14967070931) (lf 3227941)) (node (lf 118208171548823) (lf 12819325083) (lf 123709890896033) (lf 83572547584016)) (node (lf 1318945) (lf 9371806279240076607646) (lf 132507191861423) (lf 12214255651)) (node (lf 100616656707719) (lf 14027448463) (lf 9372081034554964132026) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae0c1834b0709 0x21b623584651035 0xbae17585c105e5 0xb4616885b905b5) (w 0x79606681e5066a 0xb42179c2b305dd 0x188a437c0cd03be 0x21ce1aa88718bd6)) (q (w 0xd761ae8367047d 0x185e30d85b30c2d 0x186e2ef84e708a1 0x21ca43ac6f70d35) (w 0x1bbc3764877898a 0x145c2da851c90f3 0x147613a80748a2f 0x21ee2e085cb0a4d))) (q (q (w 0x21f62df85c50c5d 0x17d443fc5550c21 0x2340a148818ba6 0xbec0a5415782ae) (w 0xb82441c16502d2 0x1102442c6230b5a 0xb82220c4490b6e 0x221e07784498556)) (q (w 0x22262e985f30c21 0x3fc445c5df08a9 0x223e37b86f4911b 0x132430386230dd6) (w 0x16fc22c48918bd6 0x16ec308445388a6 0x224e0d2812888b3 0xd6e1ad8365047d)))) (q (q (q (w 0x18521b2c1a30251 0x110a44ac5f30c7e 0x1bbc35448978196 0x226e37486b29133) (w 0x1dba369c6db0da5 0x4a444ec1b90346 0x22862f98614913f 0x1b7e33786df0b5d)) (q (w 0x1a52451c6450a09 0x227c3f846958dca 0x6e40d28762913f 0x1a423b1c129113e) (w 0xdd4177489f90ea 0x155428948a58bc2 0x22a634d82de914f 0x1a4a455c66f0d21))) (q (q (w 0x22ac45448ad9132 0x17ac30f48a9858e 0x22be26c84548c3f 0x225a458c5eb0c41) (w 0xd3431148978bb6 0x22d637b86a69167 0x1a9a450c63d1141 0x32c3a748b790ea)) (q (w 0x170416a47438e86 0x22ee148823e9173 0x1f2a45ec2ab058d 0x185a45fc81b0196) (w 0x199433b48c18aaa 0x17542e987cc8ccb 0x1a3436486b68cef 0xbc2461c22f07a2))))) (q (q (q (q (w 0xadc16a48c583fe 0x76416848c7817e 0x175419686149193 0x8bc334868e9197) (w 0x233621384428d1f 0xbba454c2ab1151 0x23461b188cf8bc2 0x10a469c1ff05d5)) (q (w 0x17dc11f404383fe 0x2236275888c91ab 0x1d0c06180c50f99 0x12dc2e984428e87) (w 0x236615982d491af 0x1a4a46dc249047d 0x1b3434b46938dde 0x7e417546978d7e))) (q (q (w 0x1b361b6823e8d7f 0xe1c45ac8b50de9 0x237e14f822691bb 0x23860d781ad0fe1) (w 0x88a27dc4fb0c29 0x48a471c1c90396 0x136422948e5835e 0x16fc2e682f091cf)) (q (w 0x23ae2fa848891d3 0x105c476c4ad0a01 0x23c62f082f091df 0x1422346c68d045d) (w 0x162a479c1a509be 0x4e424448f58806 0xa7c2d448f78862 0x23ee14f83a091f3)))) (q (q (q (w 0x1d9e3af87670035 0x1e0447ec5e705e1 0x89247fc1cb039a 0xccc1d14901853e) (w 0xefc40e4903835a 0x241e45b8384920b 0x181c378c6950de1 0x242e24986069213)) (q (w 0x1baa486c3bb0889 0xd3430382df10ea 0xd3416f490f8bd6 0xd3448382de9223) (w 0x226644c86ec920f 0x3040954913870a 0x245e2fe85ce922b 0x1c5a48cc9090585))) (q (q (w 0x226c36c491b831a 0x18ba48ec57307a2 0x1b9434f491f8be6 0x188c16f869f8df6) (w 0x1a2c371865c8dcb 0x9542b246fb800e 0x8fa490c5130a32 0x181a491c325066e)) (q (w 0x2482335c66b0dda 0xaac16146ed8776 0x24962b085149243 0x8fa493c2ab05bd) (w 0xdea193c3270672 0xce60be817905fe 0x8fa1bdc6690ccd 0xb5c16a836b04a2)))))) (q (q (q (q (q (w 0x173a333c2b305e6 0xae411f46698572 0x24ae2f586029253 0x1b92496c34d124d) (w 0x17d42e7492f869a 0x24ce2f586069263 0x181a49ac3590739 0x22b41c249378dd6)) (q (w 0xf8a49dc2c51273 0x16a42d183f90abe 0x93c2d0455f875e 0x17ec11f493d8b52) (w 0x250644c8604927f 0x197632f865d000d 0x197e13582650735 0xbba4a1c42d122d))) (q (q (w 0x24a60e582071252 0x1a824a2c2b305a5 0x7f411f46a18cda 0x19b63368698928f) (w 0x251234cc6fb045d 0x1a2c11746fb83ce 0x1ed410087da8d17 0x1ad635a83d09293)) (q (w 0x8fa4a5c31d047d 0x12224a6c3350646 0x94416a494f826e 0x254e05582c692a3) (w 0x1c3215fc099057d 0x1452206c40d081e 0x38c172440f8ac6 0x255e2d6862292ab)))) (q (q (q (w 0x195e32c8657000d 0xe2232cc35512a9 0x153449f43898d52 0x7040e28952927f) (w 0x255615c830692a7 0x110a4acc5f30c61 0x14624adc09f0916 0x1a6c171495d8776)) (q (w 0x17c040466f8cde 0x257e1a1893a8d37 0x2724b0c3bb0881 0x259605e89638266) (w 0x110a4b3c36f0c71 0x4dc0b344b7896e 0x25ae1a5892692d3 0x11524b6c9390585))) (q (q (w 0xc0c2e7496f884e 0xc643024305860a 0x226c36345518aa2 0x9b403e46c787a2) (w 0x25c617d833c9137 0x1d24b3c5fb12cd 0xc6c3a3407584da 0x252e194894a8e8f)) (q (w 0xb124b9c251067d 0x22dc1724975913e 0xfc428a42e5870e 0x109c22249778a32) (w 0x13241a7862292f3 0x16a41f685a292f7 0x25fe136807692fb 0xe841ce828b1295))))) (q (q (q (q (w 0x171c12482d29303 0x230a4c1c24f0c26 0xdf2097c12f0262 0x1142098c231046a) (w 0x10bc22b498589aa 0xb424c3c5e70216 0x8fa4c4c3a30492 0x18ca18fc31f065e)) (q (w 0x104178432f89be 0x100c2c4498b807e 0x263e2878526931b 0x4a24c8c47d0291) (w 0x8c16b4993806a 0x21ca4cac0c70256 0xd7c18f49978992 0x24d24ccc3a10746))) (q (q (w 0xa64146823f063e 0x22ac37a49359332 0x22ae20885088deb 0x23fa4ccc4d90a11) (w 0x135428448ff820a 0x1284282499b8822 0x404107499d899e 0xbb417781cb04ca)) (q (w 0x4be034812e933f 0x268609480210249 0xb5c16a82f912e5 0x268e13283a092e7) (w 0xd641af8299047d 0xbb24d2c39d0746 0x14d439749a7840e 0x12a425880d69353)))) (q (q (q (w 0x24008864b0c2a 0x26b61ac823e9357 0xbb209ac135060d 0xb424d7c5e106c6) (w 0xbca4d8c0210046 0x20824d9c5e50116 0x184a4dac53d0a6a 0x14f43ed49b78aaa)) (q (w 0x236e13388da9373 0x236a4ddc0370a55 0xe8c16a82db056a 0x26f6065844485b7) (w 0x26fe2da85cb05a5 0x27062da85cb05ad 0x270e2ed84271379 0x14624e2c3ed0a15))) (q (q (w 0xdec00349c79382 0x27262ee852686f7 0x272e28785e30a55 0xbc24e6c28d1295) (w 0xd7c4a549cf8416 0xdf24e8c3a30742 0xd3c44849d385f2 0x1b361b986cc93ab)) (q (w 0xcfa4ebc4970c0d 0x7a416b49d98476 0x9ac17849db8bb2 0x269a4eec2b305e6) (w 0x179417949df8bca 0xbcc4ee89d293c3 0x278e29e87ea93a7 0x222a4a8c95105ad))))))) (q (q (q (q (q (q (w 0x1abc35649e589ae 0x279e13282ea8d5b 0x274a4f4c6cd05e5 0xacc16a89dd0cce) (w 0x274e2f089e88ccf 0x23fa4f4c93f0c61 0x12a422148ff85ba 0xcc4190823e93d7)) (q (w 0x8c411d834093db 0x27b4134895893df 0x27ce287852493e3 0x279e1af89e70741) (w 0x19ea4fac0250889 0x17ac4bd467b8d5e 0x18cc2be893e92f7 0xc543a649f78c6e))) (q (q (w 0xd3c46e49f99052 0x14e441349fb92f6 0x3f445249fd8a7a 0x27344d249ff8566) (w 0x170c28d49cd93a2 0xdbc31949d18c22 0x184a500c93f047e 0xb5416d85c70a8e)) (q (w 0x18da16dc32d073a 0x45a31ac6350b76 0x147231bc2b3056e 0xe44bf451d8812) (w 0x1d601c807492ff 0x162a2a6c54d0bfd 0x15242c3458b8a92 0xf1e1d783c68b0f)))) (q (q (q (w 0xf221e5c3af0795 0xeb41de43c9875e 0x8360e5820c877b 0x83a108c1cb0421) (w 0x15242c4420f8396 0x15962a385648b13 0x23d20f5c1c903d5 0xc0c15f45ff8a92)) (q (w 0x236e0e488da857f 0x154a47ac5491319 0x70c0fb45538a7e 0x10961d4842483ef) (w 0x14322b9c5410ae5 0x7040eb450d8a86 0x150e2e8892483af 0x2572207c5d1081d))) (q (q (w 0x176c4de49258bae 0x26362e889d092bb 0x24a219bc3371305 0x8dc2af49298bca) (w 0x157e2eb86ec846f 0x1a1cac39513e1 0x196c00346638cc6 0x1e33080068cb7)) (q (w 0x8ba330c687045d 0x1a8c17b422f8d12 0xbde35282f68d0f 0xf42344c6b107a1) (w 0x1adc1e846a38d66 0xf4635c83d08d4b 0x1092358c6bb0849 0x1b4428644258d7a))))) (q (q (q (q (w 0x16be37085ae8a1b 0x16ba343c6f70d0d 0x1abc33c45af8dde 0x19c635786708cf3) (w 0x198217bc6af05ed 0x1b9c34446618dce 0x196e374865a8d13 0x1a8a117c6e9045d)) (q (w 0x1b8c33f46a38dd2 0x1abe37186b08cff 0x198a003c6db000d 0x1b2435246638d92) (w 0xf661ec801a8d4b 0x6a1d8c3b10035 0x1e1400d43ad875a 0xe961d2801a8d63))) (q (q (w 0x6a1d7c3af0035 0xf5400d43b38766 0xf7e1ef801a87ab 0x6a359c7b30035) (w 0x1ffc00d46b78ff6 0x1aee40a801a8d73 0x6a35ec8190035 0x200c00d46c99022)) (q (w 0x1b6e3ec801a8da3 0x6a370c80b0035 0x201c00d46e38e4a 0x1ba63e4801a8dcf) (w 0x6a376c70b0035 0x641f1401b8e96 0x1bbe3c483e28033 0xf8a007c00f07c5)))) (q (q (q (w 0x1e843774015802a 0xafe0e682be87c7 0xe92358c1bf0d61 0x73c1d943a58f0e) (w 0x14360e3850c8767 0x1ada359c7790d65 0x1e4435c46b78f1a 0x1aee3d486ba8d73)) (q (w 0x1b2235ec7ad0d79 0x1e5436846c98f4a 0x1b6e3c086da8da3 0x1b8a370c79d0dc1) (w 0x1e6437346e38e36 0x1ba63be86e88dcf 0x6a376c7070dd9 0x175419b401b8e7e))) (q (q (w 0x1bbe49482ea866f 0x1a621c5c38b0729 0xb140ea82af055a 0x3dc1d641d58592) (w 0x3bc17043958202 0x179429546998696 0xb82383c2010def 0xd544cb86fd0d42)) (q (w 0xcfa385c0ef0556 0xb5c28a82b50ab2 0x7842ec89c105a2 0x155c20b85a08e4b) (w 0x78415b82d68e97 0x1e1636688ce8f03 0x11743c4c4611035 0x1ece2ba85a28f43)))))) (q (q (q (q (q (w 0x247c319827306f1 0x77c16b47c98be6 0x23a40ff83b08fb3 0x1ffe20885008ff7) (w 0x1f6a401c42b0759 0x5c2403c7690696 0x5c4035816d025e 0xaac4ba8886825f)) (q (w 0x7f449f416d8696 0x1ecc31885270ab2 0x5c628785dd0aea 0x15d4405c2010a4d) (w 0xe82408c5e10a1e 0x27b41c5881586ce 0xa2c14b89ac8717 0xe8240cc3a3073a))) (q (q (w 0x27b4145892986be 0xe2c1ce48199032 0x99c138807c8717 0x260e01482d292eb) (w 0x185c30a824f11a9 0x23562f98632849f 0xa2e14b828b047d 0x1ae2070c0e10cb9)) (q (w 0x171422b49978176 0x4d615a8134935b 0xe924dec5df11a9 0x1af24e8c0bf01a6) (w 0x27c6432800f002a 0x280e036805f00f9 0x2212070c0e501c1 0x1b3c36586a1111e)))) (q (q (q (w 0x1514302886281cb 0x17bc30345458a7e 0x1b3e2f184508d97 0x26f2431c63b123d) (w 0xcb446c48858c76 0x15d42d449bd8baa 0x17541968944940b 0xd1c2f88622940f)) (q (w 0x28262ed8838868f 0xbd2505c02d0759 0x15d432a4a0d840e 0x282232ac6330c72) (w 0x179c1794a098baa 0x282e0e48a0a941f 0x12ea2f8c5f10c41 0x247a508c44507de))) (q (q (w 0x1b542a94a138af6 0x1b742b94a158d4a 0x285e2ba85268dbb 0x28662bc82070a4d) (w 0x6400780150da1 0x22d43124a1b9086 0x17dc30c4387870e 0xb842d688b2943b)) (q (w 0x27da50fc875111e 0x27a2510c64306ba 0x190c14c828d06ba 0x288e447862293d3) (w 0x184a489c9131265 0x15743094a258bee 0x28a62e18526944f 0x27c24a0c9410709))))) (q (q (q (q (w 0x1da2432c8650032 0x1892275c82b09d6 0xa3411f49f18dfa 0x7241694a2b8532) (w 0x171c16b4a2d839a 0x344069801a945f 0x6400a86c89463 0x21d41704a3390c2)) (q (w 0x2fc5184a358d4e 0x287e1a68a1e9463 0x14ac292826f0419 0x260e4c182d4946f) (w 0xec251cc2730b0d 0x1840b44a3b885e 0x156c2598888947b 0x269e1b889a6947f))) (q (q (w 0x2906068894d05a9 0x290e041801f0101 0x1812522c4e108a1 0x100c1e54a478626) (w 0x22c00783ae9493 0x10fc22284a7093a 0x113c1e44a4b807e 0x1ed2227c03f0802)) (q (w 0x19a526c7bd0a66 0x293e0408083003e 0x2622528c5af0df1 0x2626322835d0652) (w 0xb6e32585d505b5 0x184227dc4f909f5 0x14dc3e04a538c8e 0x295e06389da94ab)))) (q (q (q (w 0x15252cc4a90881 0x296e09480db0022 0xe2e1b185e10715 0xc844f68a2b1251) (w 0x17944e74a5d934a 0x297e0828124939f 0x27a252aca550f69 0x5224f4c5dd0aea)) (q (w 0xdc1e54a6185f6 0x298e22a845709aa 0x26ea457c0ff115d 0x155c28b49bb806a) (w 0x299e2ab85aa94cb 0x1112534c0231249 0x41422a4a6b8bae 0x29be23587b494db))) (q (q (w 0x1ed2102c20505d5 0x19ac37c4a718a6e 0x124c18d88710bd6 0xe2e31f838a8927) (w 0x4aa335c64914b9 0x23a422b4a73809a 0x10041e54a75820a 0x4a253cc45514ef)) (q (w 0x29ee02381a101f6 0x29f609280330255 0x145253fc5db05a9 0x1452540c55903ce) (w 0x109c22b4a838a1e 0x2a1e01e820e950b 0x2062544c4a90c2d 0xcd437d48198376)))))))) (q (q (q (q (q (q (q (w 0x2a3606689da9517 0x173a547c1131509 0xac2214a918a1e 0xadc5054a93887e) (w 0x110a54ac2d105aa 0x2341d249d193a2 0x2a662218a978192 0x1fe254dc46b0ff1)) (q (w 0x175c2214a9d88ce 0x1852550ca97153f 0xac06a4aa38ba2 0x1214221843f011a) (w 0x11bc3fc4aa588fa 0x110a554c723154f 0x45406784550b62 0x121409b8139074a))) (q (q (w 0x4e6552847d0906 0x203e40785370ff1 0x2a6623e84851531 0x1152552c41d0a0d) (w 0x1a64170880101be 0x2a743fe46998696 0x2a72555c5d7153b 0x125c4894a999532)) (q (w 0x274409c4aad862a 0x118c40084690ffa 0x12145558a990e46 0x2a6c402413988fa) (w 0x52418182d4890b 0x27460f082d08607 0x2a662ee85750c5d 0x2022446c4271119)))) (q (q (q (w 0x1b7c49b4aab8a66 0xeac1d482ab0626 0x2a862138aa0926f 0x2a72032c0651105) (w 0x6940a24aa19542 0x11843fc4aaf835e 0x13c29e87b09563 0x2ad655888009567)) (q (w 0x136c31a4aa19542 0xbfc55cc57b156f 0x2aee0a281470032 0x2abc04d809308a9) (w 0x200426b85df0a12 0x3c1d2409b88ba 0xfac2088aaf8032 0x12ac55d4abd901a))) (q (q (w 0x23cc04d87fd094e 0x19a04dc80d0c82 0x1c419c80810462 0x23ce00580930032) (w 0x12fc4798a610605 0x223c1c1887104ee 0x1d9438485db0d5a 0x6443e386f30dd6)) (q (w 0x24dc303817f0306 0x1d242f583151226 0x12a425384ab1026 0x205c1a6848b101a) (w 0x12145508abd0136 0x26e3eb87e90272 0xc4416286970875 0xe9c1d482ab015e))))) (q (q (q (q (w 0x203c04d8a9c8607 0x31c18187c68137 0x2a5c1d287490ffa 0x122c04d808d02ba) (w 0x26e3eb87e91542 0x1e020aec0af0589 0x68c09243038bb2 0x4940dc8484874f)) (q (w 0x2acc3fc443b8126 0x68c0a246978256 0xe9434b8709835a 0x26c54e8a970876) (w 0x178c22b409b8272 0x26e04d8aa88273 0x184a21dc29f0441 0x158c2e885f30662))) (q (q (w 0x1e062e989ea8d2f 0x3040b4801f0245 0x11542008456803f 0x23ce0dc8124901f) (w 0x13b249bc17f02d1 0xb82530c4570802 0x482071c2ab01c6 0x111254bc1a100a2)) (q (w 0x110a550c44307de 0xefc30d4a119422 0x28d651a83849553 0x38a559c5eb1165) (w 0x129c2204abb86aa 0x114401f8454957b 0xf061e08452957f 0x149410484070b11)))) (q (q (q (w 0x43c22d4ac18a56 0x2b162aa85149587 0x115a563c3bd0a31 0x17a42d74ac9807a) (w 0x18bc51c86329597 0x2b3602582249473 0x2aaa567c3110589 0x31425b4aab878a)) (q (w 0x2b4621384b78ba6 0x2b32569c35b0731 0x174443f4ad5853e 0x2b5e2e2861490ff) (w 0x2b6624184d90289 0x2afa56dc2fb1545 0x185a56ec5bb0b8a 0x6e428249c5938a))) (q (q (w 0x63c1c24adf8c96 0x40c230880095c3 0x2b9615582c495c7 0x16c406284ab0885) (w 0x109c229845715b2 0x119c40087fd1556 0x1c8c571801108c2 0x201404d87f9154e)) (q (w 0x61c1c2409b9536 0x2a6e14f85aa900b 0x2004555c427112d 0x1fe423384610ffa) (w 0x272553caa70e46 0x3e405b82b7085e 0x2b8e26b850095b3 0x2aba573c42b0885)))))) (q (q (q (q (q (w 0x9ac1d04aaf802a 0x15545124ae98442 0x2abe4068aae944b 0xf02575c34d1225) (w 0xe9426a83c18206 0x270c56c8aaf0776 0x1ff4400849d094e 0x11bc23384610e46)) (q (w 0x1ff604d8aa70ff2 0x1462553c25b0ac9 0x133c4754aed8a1e 0x26de2e889b695df) (w 0x1222578c34d0705 0x18d2579c4d10bf2 0xeba57ac3fb07fa 0x13543674af7957e))) (q (q (w 0x202440083bf084e 0x2abc3fc853308c2 0x1b3e54e84a7093a 0x3e42d88a930749) (w 0x109c22984510206 0x11bc23087231002 0x2be61fd83f90ff2 0x21d440485e30d31)) (q (w 0xc4443586a70a66 0x6943a487e90eca 0x135428181af0372 0x11843918801084e) (w 0x1b3c57c82ab08de 0x21ca34cc7c70ff2 0xeac1d485eb14a2 0x29461da843e8fd3)))) (q (q (q (w 0x2abc3f488130ba6 0x135c2678765102e 0x2ac4400842709b2 0x1f1c36782ab097e) (w 0x1d963eb87fd0d32 0x10fc3f4c5c50c21 0x205e2e983e907da 0x23ae557842911d5)) (q (w 0xf7c2318add1001 0x1d2406280bd0e46 0x27c34882c50636 0x17a42218a930dbe) (w 0x1e1c21484890b66 0x2ad22f4c3ab0752 0x2abc2eb8a51084e 0x1b3c34c87650bd2))) (q (q (w 0x1f5c3fe87c70556 0x172428945e98136 0x174c1da8561087e 0x17a440988eb0d9e) (w 0x1b3c04d86990eca 0x26e54e87d70ffa 0xb822f4c1b90a11 0x9642b24699869a)) (q (w 0x1d262168abe8d9f 0x144a3b2c3130585 0x15fc2d147878a1e 0x1f5e0ca83848f8f) (w 0x243204dc09b0909 0x13c1d244858192 0xf2c22843a58096 0x200610182228ffb))))) (q (q (q (q (w 0x236a409c42d08a9 0x89417882eb0572 0x20243d882010446 0x26c40685330a7a) (w 0x1fe404d85e7020a 0x23ae15d82f0901b 0x20243d88201074a 0x41404d85330a7a)) (q (w 0x26c2f387f9101a 0x1ec61888384874b 0x229a1d2c3a51569 0x191c46048098ba2) (w 0x229e2f382f4901b 0x10fa486c36305d5 0x222254ec4a90ba6 0xbc2557c4a90c7a))) (q (q (w 0x176c16b4ab18402 0xac0934ab58196 0xbe430b4af9804a 0xd401b8a7495f7) (w 0xaa44af4afd8bce 0x2bfe1eb84ec92bf 0xb5a580c5e712dd 0xb5a581c2b30bb2)) (q (w 0x2c162ec81e1016e 0xbd2509c4db1425 0xc1a583c5e106ea 0x7845814b09827a) (w 0x3c00c86b89617 0x4d2586c835002a 0x31c35c413586de 0xf1451d436f816e)))) (q (q (q (w 0x28ee2f1845308aa 0x241c48784f30dc9 0x1622279c34d0bd6 0xad41694b0f84d2) (w 0xa1445d4b1183c2 0x2c4e2f282ec9177 0xf2258ac5dd0a49 0x2c5e29385290bc6)) (q (w 0xf461f3847507a1 0x7aa334c5e50cd1 0x143c3834b19805a 0x246e0cc891a9637) (w 0xc9e11f83271439 0xdee05280b106f5 0x3c00a80190dc5 0x10b45774a1d8e66))) (q (q (w 0xbfc0a44aef893e 0x14cc29b885a85ff 0x96417c823e963b 0x28ca58fc6150c22) (w 0x87a519c861001e 0x2912590c0290042 0x5e2522c5df085a 0xc6c4854b2385fe)) (q (w 0x414229490b8bd6 0x9d42048586964b 0x8c411d833c8b0f 0x7040e28764964f) (w 0x1dec18989390ecb 0x14d458587769273 0x3dc52b86b09653 0x115a595c2b30202))))))) (q (q (q (q (q (q (w 0x34c3ec4b2d820a 0x44c4624b2f8bb6 0x2c9626b8b24918b 0xbc406381ff0d61) (w 0xacc5958b0b160a 0x12c0f082229657 0x2dc06386b103fe 0x2cac2f2879b1652)) (q (w 0x2cae2db809c9653 0x2cc605b80c70d61 0x61c2ea8aad0f4d 0x1d743d5878305a6) (w 0xdac1b6835905f2 0xd0c59487190566 0x2cce234878e955b 0x2cd65948719017e))) (q (q (w 0x8fc12585d91305 0x1e3c39e8227155a 0x2cbc0ef80cd0042 0xbcc0ff8b350d62) (w 0x1e7c0df82f113ba 0x8411149838566 0x118c3c94aad83be 0x2ab43588113166b)) (q (w 0x22c594871905ce 0x1ac45978b32955b 0x22c55682ed007a 0x2ca438c82b31306) (w 0x1c642f38b349307 0x260e58589831652 0x263a556c1830709 0x14d43bb498f840e)))) (q (q (q (w 0x2cce29e878a9653 0x260e4c18b358eee 0x2cde20e81b70105 0x4a259cc4650f2d) (w 0x15545414b3b95fa 0x1754299879b03c2 0x2cfe297879a967b 0x1e2a5a0c5cd05ad)) (q (w 0x14dc3c54b3d967a 0x2cd459e8b438f46 0x5400c86b0967b 0x1e2a5a3c00f168b) (w 0x17744ac4b4988d6 0x2d243cb49598aea 0x2d3634f86209697 0x2d1a5a7c3f10779))) (q (q (w 0x2d463cf84e309d2 0x1e2a5a9c1b90741 0x17ac4974b5588c2 0x70c25f84d70f56) (w 0x1dfc59e87a7038a 0x24be5aa87931306 0x1c645abc46f0f15 0x2d6e299878a96b3)) (q (w 0x1f643584b5d8f36 0x17342e48b31146e 0x114408180f90b6e 0x1e4c5ae85e308a6) (w 0x2d2c4978b5916aa 0x12ac44b47d99306 0x1e3c3d18725084e 0x2cc459a84670a6e))))) (q (q (q (q (w 0x2d2c3ec83c50f16 0x2d543c98b5916ba 0x1ac23eccb3d0702 0x8fa497c0f9009e) (w 0x7f42ac894b1622 0x143c0f082210a2a 0x1e8c3bb829f0bb2 0x1e7c0df85370a7a)) (q (w 0x1f663c587d90f06 0x14a629483f9162d 0x2c424c1c1a315a5 0x2d7251bc5d9063a) (w 0xd8c47d47d98fb2 0x149c20183c895a7 0x12d42528b469623 0x1d943bd4b318f3e))) (q (q (w 0x76c11347658fb2 0x22ec358823f009e 0xaec15c81ff03f2 0x1e7c0df88cf05d6) (w 0x12c430a41db86c6 0xb0c05783090e7a 0x1dec0e081c5058e 0x4f404e4b3d8fb2)) (q (w 0x12a456b89ea827b 0xfec28549eb8ba6 0x540dc8adf07f7 0x2a7418883f10f06) (w 0x17142fa86b10e7a 0x185406480c50172 0x1e7c18489eb1512 0x12a42e987d90ef6)))) (q (q (q (w 0x2b5e1a7838493d7 0x2b7e06480b90d61 0x263a5afc5e513e5 0x23ac358498f8bca) (w 0x894566804f023a 0x23ae14f85e50402 0xf2a49cc7d91271 0x2d12566c4010402)) (q (w 0x12c40d784cf003e 0x7e5aa87930f3e 0x2d1a5a2c04f0255 0xb8c3bf4b478f3e) (w 0x7140e180df020a 0x7a5b0cb550f26 0x12c40d784d5138a 0x16ec2e2873d08aa))) (q (q (w 0x27ac3c78b3d015e 0xc241638b550f26 0x1f643bd81c10586 0xd7c2c4401f838a) (w 0xbc417583bf10f6 0x4142f3820114ea 0x16ac1fe858a94eb 0xd6411f855d0b46)) (q (w 0x162e3cf81bf06be 0xe6c17581f913d9 0x6fc14f81db0b16 0x2d0c3cd8b290f3e) (w 0x76c4758b3483b7 0x2d0c3cf81bf14ba 0x68c1aa875c83b7 0x108c457458b8f56)))))) (q (q (q (q (q (w 0xe82211c6df0eba 0x162e1a189590b16 0x28ec22b84010031 0x110c55084a30d62) (w 0x1e3c025804f084e 0x22a404f80af024e 0xa7c481873d0b16 0x70c2f18b330eee)) (q (w 0x1dec0e0879f037e 0x17445aa87930fb2 0x2d740ed877f1686 0x162e232878e83b7) (w 0xc443cb873d15a2 0x7040e282c3003e 0x1f643bd8b550f26 0x1cf418887d6803f))) (q (q (w 0x11943c78427096e 0x2d543c987d90ef6 0x1d7420e89988eef 0x5fc0c881830e0a) (w 0x1f643bd8311070a 0x1e2a382cb550f26 0x23ae3c7879f88ce 0x1c144acc73d15a2)) (q (w 0x1a4c35487770f2e 0x1e0c5aa8793003e 0x7e2e88b4303b6 0x156c30884b30b15) (w 0x139c2708797168e 0x2d543c985f309ae 0x9dc0ca83888e0b 0xb0c2d5873d0d26)))) (q (q (q (w 0x184418483eb0972 0x1dec0e081c50c26 0xbba1c4c55b0fb2 0x179c3cb83890b8e) (w 0x1d743bf84d916a2 0x1c143d5834f069a 0x2d0c2e88b550f26 0x76c3c1801f0686)) (q (w 0x11542e682ee8713 0x1eac1a6877f0bce 0x7c1a18389110a 0x2d543c981db0f06) (w 0x2b2c59e401f9686 0x71c4f5878f086e 0x70434982c3058e 0x2d2c0e287d90ef6))) (q (q (w 0x174400f8b610d3a 0x76e01683bc803f 0x16aa00fc01f16b1 0x10de2ad8389882e) (w 0x1422309c4ad1389 0x1dde0db8705883a 0x1e3c442c4270f01 0x7141638953013e)) (q (w 0x1dec5aa87930382 0x7c3d349538fb2 0x10943698552803f 0x1b7c1f3843508ee) (w 0x7142f589330c0a 0x2d5411581c7000a 0x1f643bd83130b1a 0x1d9433686f30d22))))) (q (q (q (q (w 0x2d8438c4005803e 0x1e2c43e846f13ca 0x143d584d70aea 0x2d543c98b5b0f36) (w 0x7c3b2869110ea 0x2d1a002cb490f2e 0x2d1a00fc4a7093a 0x141428584cf082e)) (q (w 0x8ae5aa87931336 0x266c115801f11d5 0x2d243cb8b550f26 0x7c0dc8b58803f) (w 0x143c18b490f2e 0x1d943d340059686 0x29d459f401f8f06 0x18745aa87930f46))) (q (q (w 0x8ac3268b4a8457 0x2a7a115cb59000a 0xe4417544258956 0x24ba21ac1290723) (w 0x1e4c092812b0206 0xd54211447796aa 0x27c45e88a90d22 0x1e6c0dc84770bc6)) (q (w 0x2d5c2f5852f0e32 0x192c32687a70f46 0x71c0e081c50386 0x1dfc0028b550f26) (w 0x2d2c3ec877b0456 0xc444ac87a6838f 0x1a4c115c2c30eca 0x7040e28b610d3a)))) (q (q (q (w 0x1f643bd8b550f26 0x714348822a8847 0x1dec5aa87930382 0x8ae0e387830fb2) (w 0xaec22a8acd05e1 0x13c358842f130e 0x1dfc2f3812715fa 0x108c11588751222)) (q (w 0x2d543c981c50386 0x1d72115c1c70f06 0x194c43884d9069e 0x2cc422185d30f4e) (w 0x115422b84bf0802 0x223c488877f0bce 0x140e281c310ea 0x1e3c21387830c3a))) (q (q (w 0x11de5aa879308d2 0x1e9c23689530f2d 0x1e9a329c6910eca 0xd3c0c3893911ae) (w 0x24443bf81110eba 0x109c329887508ee 0x11a4053878f0e7a 0x70c04f822b0e32)) (q (w 0x1e0c5aa8793038a 0x11de3ec877b038e 0x2d543c983c516b9 0x194c56f88ea8ca7) (w 0x2d543c985e708ae 0x2d5c38c822b0846 0x1a4443a89110efe 0x7140e08477058e))))))))) (q (q (q (q (q (q (q (q (w 0x1dec0e387830386 0x1ec439e46538fb2 0x2684060834302fe 0x173421787fb05de) (w 0x1c64211822b0ca6 0x24443bf85e716ae 0x1a4434988750d52 0x71c3c18477058e)) (q (w 0x7040df81c50386 0x1f643bd8b550f26 0x1e9c31e8b388383 0x26843c1817f1272) (w 0x233c3fd834306c6 0x1eac00281bf020a 0x1e3c21785cd0382 0x71e5aa8793084e))) (q (q (w 0x1e3c0e384690e31 0x71e5aa8793084e 0x13c09380c90b15 0x2d1c15d81ff07aa) (w 0x138427388cf05d6 0x279444587970c52 0x71c5ab8719020a 0x145aa8793037e)) (q (w 0x7a0dfc1c10f56 0x16002863d0c8a 0x1406f866f0d21 0x1e3c2138b4b13ca) (w 0x1eac0df877f0f3e 0x1e4c0e281c30382 0x1c8a002cb3516aa 0xeac286401f874a)))) (q (q (q (w 0x7061fa8aa6837f 0xdba0e1c63f0d2d 0x17944d341c58196 0x8ae2ec8a8a838f) (w 0x28921b7c3eb102d 0x179c54743a58ba2 0x108e2f388c487eb 0x22021e8c53f07a1)) (q (w 0x176c52044778946 0x162e1428ae88a1b 0x1952329c64b1031 0x2c06e46558bba) (w 0xadc58240d981b2 0x19be0ec8a0681bb 0x247a34bc9b51499 0x190455246b18c7a))) (q (q (w 0x1c661f886168da7 0x1dda391c3ef03b5 0x3e435e473d89ae 0x31c539475d8206) (w 0x3e405b81248ecb 0x1dee0dc812a8eef 0x77c3bfc9c11249 0x12ec22347838196)) (q (w 0x1e2e1ea83df075a 0x130e26284c31091 0x130c3b684c10ee9 0x209429b88608983) (w 0x20a2261c8bb053e 0x21723bac8670a6e 0x160c31c478f8a66 0x1e4e0fd821e8c73))))) (q (q (q (q (w 0x8fa3cbc5331095 0xf8402588bb0f26 0x173415b8a110f16 0xcb418e832b039a) (w 0x176c16882d70652 0xf860f087830196 0x64e38181930e75 0x64c0c2818b0e01)) (q (w 0x117c235881c8317 0xaac18984f28327 0xfee1fd850489e7 0x1e0e20b84af0a0d) (w 0xb8416f802f01e5 0xc0e05f83028f17 0x1e4e019803708a5 0x2c26c81091475))) (q (q (w 0x104c007479b802e 0x140ea479f8832 0x195e002865683ab 0x196a003c005000d) (w 0x1432e465b800a 0x198e00286628cbb 0x4ba346c0050d19 0x14347412f800a)) (q (w 0x1a2e002868a8d1f 0x8ba330c0050cc1 0x14461422f800a 0x38600280e08f47) (w 0x2012002c00506f5 0x63449d437b869e 0x1e9e1a784c512ae 0x1a16331868503ed)))) (q (q (q (w 0x22407582630a42 0x21d42628a1f125a 0x49402881bc8f57 0x64c5688105024e) (w 0x11ac3ed84f110da 0x1eac414846b0e4e 0x5ac1c0801f08d6 0x27c26288710c4a)) (q (w 0xe14353801d0426 0x11b40c6834f0f4e 0x1eac34a82c28f57 0x1a561a784c512ae) (w 0x63434a86ab0709 0x11e42764695869e 0x115422184010d57 0x109c22b85e7084e))) (q (q (w 0x4142e9881d0bce 0x11ac278886d103a 0x20a423587db0e4e 0x117c2358217124e) (w 0x21c40b5861d14de 0x21d404f834f098a 0x1a4c161846d0d4e 0x63434a83850d52)) (q (w 0x1e9c1a784c512ae 0x1a562518a60842f 0x202a3d3c87b05e1 0x14410f47ab8a1e) (w 0x1bf435683848f63 0x6341a782170fb3 0x75c3318680842f 0x3c00a86e68d03)))))) (q (q (q (q (q (w 0x249a3fdc84f0032 0x7cc2b78353169a 0x179c085845483e7 0xfbc38c456f885e) (w 0x89401182208e33 0x202e0dc850a900b 0x96e12d825902d1 0x2c0240bc1cb128d)) (q (w 0x1b0c24d4819820a 0xf2c22946898d12 0x7434046c39476 0x1f2340c2c3058a) (w 0x213e026828b00ba 0x178c10183c50a55 0xb8445b886a90c3 0xc440ae48818696))) (q (q (w 0x222e233882c82bb 0x2092454c7a1103a 0xac09548bb88ce 0x2ac2461c3bd004a) (w 0x17943d548c58bca 0x23ae01b83c8919f 0x244629380410a49 0x4aa497c3c51585)) (q (w 0xbba49cc1290116 0x1dea4a3c2ed150e 0x32409549538192 0x269e2ee863092b3) (w 0x271628a8b190a25 0x264a4f5c4611049 0x2e40934993807a 0x14f44124a1181f2)))) (q (q (q (w 0x210e4f58842943f 0x2a724f5c1050251 0x109c5494a25884e 0x1152520c4a90ba6) (w 0x3f444948e991d2 0x293629988249127 0xf42456c8ad0705 0x24cc0fa856d000a)) (q (w 0x188445982c50c0a 0x223c3498879124e 0xe0c35386a910ea 0xc4c2f5834d0556) (w 0xf462dc82ec800b 0x1452459cabf0ff9 0x4141754a5d8bae 0x16c42e082d294c3))) (q (q (w 0x29d60208ac894e7 0x1812543c0410795 0x3140924a8b8bd6 0x3fc4d08a3a951f) (w 0x11c0944aa5834a 0x2ac601d83ca954f 0x1cca561c2ad0585 0x1364281473388de)) (q (w 0x41c4b24ac98956 0x20924b2c42b0576 0x7c432e47338e66 0xc3430241f18d16) (w 0x8bc34145ef8bde 0x2b2e2b5882583ee 0x1892566c3610741 0x33c4b046259596))))) (q (q (q (q (w 0x2b2e0648126819f 0xe0c49382150585 0x85635686a10cda 0x1e3c580070ce9) (w 0x258a33ac1ad151d 0x874508478b8576 0x175c28985151416 0x1efc4218861162e)) (q (w 0x20d45268859143e 0x151c2a587331176 0x235210ec54907ba 0x9b410743dd8c7a) (w 0x2c1c1ba817d0072 0x1b4a01cc4df033e 0xa406b454789be 0xe8a2a4c9bd140e))) (q (q (w 0x14aa2a5c32d0c96 0x72c11f46d38416 0xbbc178835906be 0xacc4784733843a) (w 0x15d42878b148f7f 0x125424686b4906b 0x207c258874c9087 0x22ee1868ac290b3)) (q (w 0x258e0e681cb05d9 0x287e31f863d0fe1 0xc5e0e983170591 0x285a36fc2ad0dbd) (w 0x144a50bc5dd0a1e 0x8741ae4a4d8b86 0x8fe10e823e86bb 0x157a1adc21d06b5)))) (q (q (q (w 0x874377455f843a 0x253610e894c8ddf 0xc7a4a5c21d1295 0x8744e6431f843a) (w 0x236e10e88da939b 0x2692366c21d0d99 0x8744f649a5843a 0x248e10e892293db)) (q (w 0x199a500c21d1401 0x8744e94667843a 0x260610e898093a7 0x3a3c2c21d0f09) (w 0x874127400f843a 0xa2e10e828a849f 0x6200ac21d0029 0x8745104019843a))) (q (q (w 0x143610e850c9443 0x28aa4c4c21d1311 0x8745254a2b843a 0x27a610e89e89497) (w 0xe2a335c21d0cd5 0x87449a438b843a 0x194e10e8652926b 0xc9a547c21d163d)) (q (w 0x8743cf4327843a 0x260e10e89828f3f 0x205a427c21d109d 0x6e43a9421d843a) (w 0x3c3744817835a 0x2b7e08682ea9587 0x1d1439d89ff0eb5 0x1d6e4d786da8e8b))))))) (q (q (q (q (q (q (w 0x26be00780190db5 0x1b82574c0190d75 0x2bf60078019002a 0x2c06322864310a1) (w 0x271a382c1bb0e09 0x2b0a4e3c1e10bb2 0x1452561c019002a 0x145a582c1dd0ab2)) (q (w 0x1d6a583c1dd0ab2 0x73400680130396 0xc84261475b802e 0x3c00c86b2962f) (w 0x152c51b84c2963f 0xe741ac84c28a97 0x130c4944b298746 0x24a6594832113da))) (q (q (w 0x3ec0398b2302f9 0x22e62d888b880e7 0x2ba22d6c5ad0585 0xe0a574c00f002a) (w 0x2c8e16186810486 0x1a36185830f0d19 0x1c022d6c5ad0c0d 0x72416b4b31832e)) (q (w 0xddc31c4b33839a 0x78457646398bba 0x25344644aed8bb2 0x23c21b9c3730d9a) (w 0x40446948c983fe 0xa2414a823e91a7 0xe2e3ad838a91e3 0x1d6e2ec81e11289)))) (q (q (q (w 0x2cd61b8836b047d 0x2ce60d983331651 0x6a566cb171599 0x2c5e0078019002a) (w 0x1b8a59ec2510c2d 0x2cfe38a80bb019a 0x2312464c2b31191 0x5458f4b438576)) (q (w 0x26be00a89ae963f 0x1fa5a3c359047d 0x172c3834b4980de 0x9840fb4707918a) (w 0x72450387a883ef 0x2b7e0ff8ade84c3 0x2ce2566cacd1651 0x6a45664b298c96))) (q (q (w 0x3ec0904acd8c96 0xd7c5a34b398096 0x1754516854a968f 0x41c08686e68a97) (w 0x2d362b586209697 0x1eaa5a8c3710d7d 0x1eae2f28b1b11ea 0x1c825aac2470585)) (q (w 0x24d2566c737159a 0x1c6c56649358c9a 0x15542e88a4c959b 0x2ca438a4a4d90fe) (w 0x492594c7370e36 0x14aa5abc0fd034a 0x23d42934b119622 0x87c12586cc96b3))))) (q (q (q (q (w 0x23d25adc5e105da 0x231443d82eb04e6 0x35a383c2010e0e 0x35e04580090202) (w 0x231616a892312e5 0x149a5aec1dd081d 0x24fc09a4b618af2 0x2cac16a4135847e)) (q (w 0x2cae15b80bb0266 0x280a5b1c41d0a15 0x191c43f4a038092 0x2d9e133817c96cb) (w 0x2da6027804b0d75 0xb425b5cb4f0a29 0x1c325b6c0c3129a 0xac5a74b6f832e))) (q (q (w 0xb5c5a7c5190a2a 0x280a5b8c5bd0b82 0x98c3104a038526 0x2dce0f183bc84c7) (w 0x1ac62c085dd0d61 0x2dd64e889bf169d 0x17dc11f821d16c1 0x16041e44b778b86)) (q (w 0x1ab43368b2296f3 0x16c42de851896f7 0x262e4c583ae96fb 0x23aa5bfc2650421) (w 0x105c28548eb8806 0x3dc08086b69703 0x2e1609b81649707 0xc7e0d6831f0745)))) (q (q (q (w 0x2e1e0e481cb0441 0x2b1234cc2ab0d31 0x2e262e88b650b86 0xa7c2ae8b470735) (w 0x93e133824e9717 0xd725c6c03b0791 0x2e3e31981c38386 0x17cc318840711a9)) (q (w 0x75618b81d491ab 0x1c62129c2530101 0xb458c83bd0662 0x17442aa85130a2a) (w 0x159c2d143178a1e 0xe7e4f6839e9633 0x2b125c8c5b50a49 0x7240e78ac58ba2))) (q (q (w 0x2e562aa85a29727 0x238e47184c30449 0x2e5e38e85390e69 0x1ef63de853910b5) (w 0x279a471c21d11c5 0x25525ccc1a301fa 0x9a44c749558bee 0x2d665ac852a84d3)) (q (w 0x14e45c9cb930f49 0x3c00a86b69737 0xa7c5c34b9d8032 0x168c2bc89ec970f) (w 0x2e861d28a2a973f 0x1faa5bac1e116e9 0x2e963f98ba38a66 0x1fd45d3c5370fd5)))))) (q (q (q (q (q (w 0x2ea62ae823e8feb 0x12223d3c5e50f4d 0x2eae2db85b30276 0x255a2bfc57f0b41) (w 0x63c3a94957916a 0x2ebe07e8122975b 0x1842331c6630d19 0xcea25cc5610972)) (q (w 0x2cf42074bb185f2 0xaac0ae440f8ac6 0x2cf62c1898e82bb 0x24ea0e9c1d30585) (w 0x22b4162495792ae 0x14aa456c2ab069a 0xacc5974bb38786 0x295e1598a56965f))) (q (q (w 0x1cf2509c63d1425 0x191c21b473d8c82 0x151e0d38546886f 0x2862564c19f1591) (w 0x174425c4a198bca 0x23a62f388e88973 0x24d209ac94d0269 0x190c56949358366)) (q (w 0xe2e16e838a95a7 0x2a92427c00d109d 0x440394aa589b2 0x2dc62d88b7080e7) (w 0x2dd25c5c6491715 0x2ccc3334b758bb2 0x231659988c48ccf 0x152a097c181025d)))) (q (q (q (w 0x674501454b865a 0x213e0da884e833b 0x1492039c3db00e5 0x17dc5d44a0387f2) (w 0x248a5d4c6150c2e 0x105c38c85a10af2 0x2a0c28981e9077a 0x155432385d50a1e)) (q (w 0x255e4ab8384976b 0x2ede0ca81990e29 0x141a5dcc04d0245 0x2bc3e54bbb833e) (w 0x2d9c19c4bbd8e9a 0x1eec29a884a8673 0x26a64d4871c96cf 0x1f0629785350f81))) (q (q (w 0x1de252ac9fd14a9 0xfa41de4b9b9736 0x2f0629e881e977f 0x172c1774bc38f76) (w 0x9444e24bc58b7a 0x198a128c50f1506 0x14cc3e546638162 0x15d44e447d18fa2)) (q (w 0x1eb60e581cf0f5a 0x27262e185b50c29 0x1a025e3c2730f55 0x2082116c22d0616) (w 0x2c744138bc98a5e 0x1554128880c963b 0x2f2e209850284a3 0x235e05e842b11ad))))) (q (q (q (q (w 0x2f360e681cb05e1 0x2f3e26e807102f9 0x2f4624f84ad1619 0x93e1ce824f0745) (w 0x2f4e23184610e4d 0x2492133c267047d 0x233a5eac50f03c6 0x14dc39a4bc7978e)) (q (w 0x255a5ecc72717af 0x104c5864957869e 0xc3c13f88ac97b7 0x11341a3862484ff) (w 0xd3434c892d01e2 0x5400c83ac868f 0x18961dd83b507c6 0x1a1219dc2fb0675))) (q (q (w 0x24b4078828304f6 0x1a84356869915e2 0x195c33980b281e3 0x2ebc44140b3803e) (w 0x2d0a013c027004a 0x324373428381ee 0x14dc40f46578172 0x2d0e036807e8ce7)) (q (w 0x3c2127c64b049d 0xaac57282c3003a 0x1a8434c80e90cda 0xec41d68a9c81d3) (w 0x3c00c80f187c6 0xfec23b8417002a 0x2ebe32384a90a16 0x1bba36ec68f0db9)))) (q (q (q (w 0x17445414bdd968e 0xe8c13589ec97bf 0x17341764be18742 0x14cc4154be38b7e) (w 0x9ac1bc4be590be 0x8c411a837e86f3 0xec406a844697cf 0xf8c00c800f002a)) (q (w 0x2fa62e985610c4a 0x18924dbc5c3136d 0x293643f8a4d0bea 0x2a625f5c461103d) (w 0x27b45d44bed89a2 0x128c25987fa9753 0x23c43e3823e97df 0x15542e185f716ba))) (q (q (w 0x1f1e0538ae48bef 0xcea2fbc5f71499 0x10a45798897096e 0xcee2e984a91142) (w 0x2ec225bc1b907f5 0xff457a887d112e 0x136c1fd8501035e 0x8241e1852c91e3)) (q (w 0x14dc39343c38b0a 0x7842e382d28a5b 0x352579c32d1196 0xff42924bb18116) (w 0x2fa43f48a9c97e3 0x1fa625485d30c4a 0x545f4c3e30761 0x235c06785c50972)))))))) (q (q (q (q (q (q (q (w 0x12a431287e9153a 0x1fa60dc866a8973 0xc5a358c4db0d61 0x17d45294317976a) (w 0x16ac2088bd1161a 0x17442aa829f086e 0x294e22f8bea91af 0x293a54ec071149d)) (q (w 0x2712527c08104ae 0x23042e18331065a 0x8fa5dac55510fe 0x1c40bd428f851e) (w 0x28b6516877c80e3 0xb22538c53914e1 0x27b20a8c15302a2 0x20c1d183a104e2))) (q (q (w 0x54e14e8051036a 0x1bb254dc6491535 0x4c0e481cb0f62 0x8ba3d8c017001a) (w 0x7845034bd1868a 0x2fce29987da97d7 0x20aa5fac5370f19 0x1f6a434c8690a6e)) (q (w 0x144a5fbc7e50a6e 0x2c725fcc3ed07d2 0x14bc39a4bfb8a3e 0x2fcc3f14bfd8e5e) (w 0x1d3429b875697ff 0x300e29987269803 0x23406a4c058e5e 0x301e0db8502811b)))) (q (q (q (w 0x2d92556c3111559 0x16345c984a90bee 0xcec3128a588bef 0x174c450863d11e2) (w 0x2e4e55785630952 0x2e4064801501e1 0x18f45c988f10676 0x158425485d31142)) (q (w 0x17da078caaf0ac6 0x14cc40f833b8c8e 0x2d0444b4563963a 0x22863e588bf03c2) (w 0x158e34b845f0ac5 0x8b2478c533103d 0xcec58e422d855a 0x158c22f884b0d2e))) (q (q (w 0x2abe04480b28ac7 0x144630c851105b1 0x1b9a5c9c53710a1 0x94452a4c098096) (w 0x94625485630ba6 0xf0e1d683c31245 0x1442128c25114a5 0x296431283bb0786)) (q (w 0x17142e6842b0852 0x94444b80cb0b7e 0x174c2308bd30f1a 0x294c25485630a1e) (w 0xc8402888e284a3 0x142c127836f0842 0x174c32581b9096e 0x80c5d9424f8952))))) (q (q (q (q (w 0x10ac21483b10c4a 0x143c3c08a590b7e 0x227c1a3432197aa 0x3a413f8ae50dfa) (w 0x1f6c5c1870681d3 0x3143a6831101d2 0x3c44158321013e 0x2284413824f0fd6)) (q (w 0x7c23088230f1a 0x174c22e8bd30232 0xcec10984a90a3e 0x143c5ae8bd514a6) (w 0x1c02074c2510ac6 0x1ada078c1950336 0x93e0958a7d004a 0x2db4143889b043d))) (q (q (w 0x6ac006805b03be 0x8dc11f425180a2 0x17e42fd8a190a4a 0x15d44f489a70b86) (w 0x208a11bc3630c86 0xc4c4a042878a6e 0xd1e06989da8643 0x298a1e1c42708a1)) (q (w 0x15dc4f94511885e 0x1c1e2db84508ac7 0xc860c3834f0641 0x22861cd83071455) (w 0xe1a0f7c1ef03e1 0x123c05941f18ace 0x7c32e86b51086 0x18842c88a46870f)))) (q (q (q (w 0x1a44336888f0de6 0x17ac15582c5115a 0x134c24e85028b23 0x1ad626e8bca8cbb) (w 0x2a40f780e105c5 0x832054c2ab0142 0x38629385250082 0x50a0f7c26b1345)) (q (w 0x5cc04982fb02b2 0x210e5b2842082e7 0x238e2fa83d707b6 0x69c47149a3893e) (w 0x238e24f85010a0a 0x50a4d3c52f1061 0x441e549f3847a 0xbec0b9814308a6))) (q (q (w 0x296655f83ca85f7 0xbec30a85b11165 0x210e0db884285f7 0x14042fa83d707b6) (w 0x8fa459c49f0a0a 0xf2c2948a190396 0x204c2288abf022a 0x185c2d8855d0b2e)) (q (w 0x4ec0ac89c90c2a 0x14141ed842d15de 0x17d447b88e30a02 0x119c3934115893e) (w 0x17d45b2413b88d2 0x14dc40e4159893e 0x117447bc8450a53 0x204c0b98aa29393)))))) (q (q (q (q (q (w 0x2bbc0b9c2fb0bc6 0x10840d889c9085a 0x17d41eb83db02b2 0x238c24f85050a02) (w 0x17d41ed817282b3 0x10b4471849f0a0a 0x454210417395de 0xf5c1ed81730362)) (q (w 0x210c24f85010a0a 0x14042fa83d707b6 0x55a08ac49f0a0a 0x1e043e78489064a) (w 0x127c2fa80e90852 0x206c29b883682af 0x19dc30a815702e7 0x238c4d1841d0bea))) (q (q (w 0x45424f85050a02 0x234244411582b2 0x174c21487811526 0x6c408a82c102e6) (w 0x17d445989a3083a 0x56424f85050a02 0x14dc43f8836811b 0x14cc41f41159036)) (q (w 0x56629b884482af 0x207429b8b651089 0x7340e785ce85f7 0x65c0c387028c2b) (w 0x210e00b89f28cef 0x50e2fa8adb0285 0x22ce5a38a0d047d 0xf2c45983311545)))) (q (q (q (w 0x24c0a0809908b6 0x6cc42181430022 0x2bbc24f83db0352 0x133c21685f50bce) (w 0xcc430b48438c96 0x116c1e588b30aba 0x4404981410132 0xf5c1ed84210286)) (q (w 0x2bbc329842d0bce 0x192c267849f0a0e 0x1bc145839e8133 0x147443d88a68283) (w 0xec1e5814100ea 0xd84088817d08b6 0x10b42f383db027e 0x2641998aa28077))) (q (q (w 0x192c57785f50076 0x185201dc4cf093e 0x179c2fa803b0ba2 0xf4201dc843085a) (w 0x127c17d40758b62 0x45201dc5f50076 0x127c01d845d01d2 0x1ae201dc64b0bea)) (q (w 0xe7204cc0e908ba 0x281c19681e7168e 0x22c4d586d0822b 0xbb417585bb0bce) (w 0xe6c5d082a70cbe 0xcb432581e7168e 0x26f450380290566 0x282430082610ca6))))) (q (q (q (q (w 0x1e0209fcbd30c02 0x3562138a4101aa 0x6cc38c83fb07c5 0x289406a84a90666) (w 0x192c00b87950f22 0x50629e881a81ab 0x15bc57b41438f6e 0x290425c84d50786)) (q (w 0x2112130c5e7084e 0x1ee42e88539176a 0x192c254803b04c2 0xec09f80d50286) (w 0x17dc47b413f97a6 0x2fac06a82610c96 0x4fc5e9803b0c96 0x192c46b817281ab))) (q (q (w 0x152408587328287 0x50a130c2b30cde 0x98206ac13f01aa 0xd640a3413f8bce) (w 0x10bc08582ef013a 0x27b20a1c5e70576 0x352130c38d0d7e 0xe4c4aa42a788d2)) (q (w 0x23a217dc38f0986 0x9842e385b909f6 0x24a4089842303fe 0x100c2d342618c96) (w 0x13e427f8a1d08a6 0xbec5c58617095a 0x4fc06c8143028a 0xe0456680d50866)))) (q (q (q (w 0xec3008b29029a 0xa9c38d864b1252 0x2014173820117fa 0x24a40a282fb0736) (w 0x1c6c13086e30c96 0x10cc09f80d90286 0x5341c08acd01aa 0xec30082a71652)) (q (w 0x27b40fc88048667 0x24a40a282fb0666 0x1c6c13086e30c96 0x10cc09f80d90286) (w 0x5341c08acd01aa 0xec30082a71652 0x4fe234872a81b3 0x36606a845d01b2))) (q (q (w 0x1ee40a1c53d1039 0x98629e8726828b 0xd5c5a642a78e3a 0x295418b869685f7) (w 0x10cc18bc64b1736 0x35606a80d90667 0x36a06cc8ff0f29 0x11743c843578032)) (q (w 0x1fa4422439f8f2a 0x3543dc87950a72 0x108e2f38b2c87a3 0x2e644f3810509dd) (w 0x142c210861313da 0xec325850507f6 0x194c3f481b90716 0x23fc1cf403b81aa))))))) (q (q (q (q (q (q (w 0xe7e06a803b0717 0xe7c01d80e901b1 0x11741e8403b81aa 0xec254838b1252) (w 0x36606a81b90c96 0xec254838b0229 0x45606a81b90c96 0x12a43d080d91059)) (q (w 0x268452d40d98076 0x45406c8105024a 0x12c41c589290ca6 0x3540dc803b0952) (w 0x1724228403b8c96 0x3562e8851916fa 0x3661fc80150795 0x1edc20b853b106d))) (q (q (w 0xfec405881b161a 0x192c0dc8505099e 0xc5e2548316822b 0x641f183ad1449) (w 0x10643cf8b0d002a 0x2ebc1b784208717 0xfec267838b022a 0xccc18b880b0a0a)) (q (w 0x19a08ac1b90c96 0x2f844ba84191642 0x4ac19889ed02a6 0xe8c1d087b11206) (w 0x192c03c829d00a2 0x9cc5ca40798372 0x45432582850742 0x127c1ab41538372)))) (q (q (q (w 0x54c210880b0952 0x240c03c81b90a96 0x1e63258115050a 0x28a20a9c5b108b1) (w 0xa141d0827303de 0x149a14ec1b90c96 0xa7430883178b6a 0x24e4217815314c6)) (q (w 0xdbc1f680db01f2 0x152c03c84ad1016 0xe84139890303de 0x6e408a864b050a) (w 0x2bc3498ae480f3 0xaac17086b90d3a 0xec400d86e90f02 0x29f406f80f90db6))) (q (q (w 0x152c01d8079024a 0xe8c18489030472 0x192c14283a10686 0x2d1203cc1b9022a) (w 0xa140f780791642 0x1e608a81b90c96 0x2632046c4cf0119 0x27b41f683e90392)) (q (w 0x192c25686131016 0x14dc51940db8372 0x2e744f683a3053e 0x23403c80db07c6) (w 0x1e608a81b90c96 0x35206dc5b10e0d 0xf4c1fd84a91186 0x13540dc850907f2))))) (q (q (q (q (w 0x2d14014864b00f2 0x3e4081811507b2 0x192c28483f908a6 0xa603c84d50372) (w 0xfe401481c901a9 0x135425485091186 0x6e403c83d307f6 0xa1410f40298c96)) (q (w 0x3562dd89ac80f3 0x114c22b847f09d9 0x16041df8b14822b 0x44c08583ac82a7) (w 0xa1618d87c683df 0xa762ef84d707b9 0xcc641a8041142d 0x1894199c4a7087d))) (q (q (w 0x74a1abc5d7173a 0x7a43bf41d38632 0x176c06888cc86df 0x2344778b9c8717) (w 0xebc1d88450873f 0xf7651186a687a3 0x1e9a1f1c311042d 0x8c410386ef04e6)) (q (w 0x1166189821687d3 0x302222dc2b91455 0x3a4417447f809e 0x73c29544ed88ba) (w 0xc4c1c144f98396 0x14762aa8bde89f7 0x14ac11c81c911ea 0x26436885e30a4e)))) (q (q (q (w 0x4c00b800d0f52 0x1e9211cc1cb039e 0x149c11c85750a6e 0x1ea404c86d10bc6) (w 0x3435b81cf0396 0x1e4204cc0170026 0x14043cc423988ce 0x165c235847b0902)) (q (w 0x2a0c2ba854d0b2a 0x14dc2eb86c90c2a 0x1adc3ce823d0392 0x180400b8013001a) (w 0x178c2938239084e 0x3435b81cf0396 0x1e7404c80170026 0x72c0098b108133))) (q (q (w 0x11843ca4239839e 0x4c00686b70132 0xf9c3444099802e 0x133636384cc847b) (w 0x14ee0e781c914b9 0x3400b85330d6d 0x26604c85498026 0x41440c8a7708ad)) (q (w 0x146a2a5c4270bce 0x73c0e485d10aaa 0x29405880068a37 0x1754516455d8556) (w 0x14222cac77d065a 0x25da2cbc64509ae 0xb5a0e7c1cf0392 0x72400981cd1462)))))) (q (q (q (q (q (w 0xd461a885f08bef 0x14122f8c4ab0881 0x14dc35b461187d6 0x185629e86b68c27) (w 0x133c30bc49d0a09 0x7240e68ab48ca7 0xe2e255838a839b 0x28d2337c0ff11cd)) (q (w 0x1622363c2ab0626 0x9be295852504de 0xe761ce88db0745 0x1ce26e81a500e5) (w 0x2afa2c4c4d5157d 0x6e44514707899e 0x1dfe0c489fa8e3b 0xeca3c0c1ff043d))) (q (q (w 0x115455f80f9090a 0x12162e485b50b7a 0x16d605b80c70da1 0x1b423cac1011191) (w 0x29fa3cfc0f70202 0x55c40e47b18196 0x12c02786d08f8f 0x1a4c43c85ac8fd3)) (q (w 0x158e1df85628b5b 0x204a402c5570a25 0xc4c4b6484389c6 0x1ccc15c823e9147) (w 0x22ce230882a8e67 0x14f428788610f89 0x2192461c82b17ca 0x135426786250666)))) (q (q (q (w 0x1af2199c5d7084e 0x14f446187c503c6 0xccc4b747c59056 0x11ac39c885501f2) (w 0x2f943e285e308de 0x1892199c83b1056 0x28ec22b84790802 0x11423e2c5e3084e)) (q (w 0x230e2f18525080e 0x23262f183bf1309 0x1bda466c4a71701 0x24c0b148d78a1e) (w 0x11f40a548e38116 0xccc45988488297 0x5944b881688667 0x14745b9878682cb))) (q (q (w 0x133c40948e78ba2 0x23be252844291d3 0x110a2f8c0c50be1 0x240e2ed842b017e) (w 0xaac0c780a71275 0x2acc1fb86209253 0x28c017888f070e 0x28d424c86a7003a)) (q (w 0x2bac1c288a31276 0x24a42f582ab120e 0x1b0a1c3c315069a 0xd2c44348a389b2) (w 0x110c0128802910f 0x12ac2f88a7d0256 0x19045024803835e 0x255607c84569253))))) (q (q (q (q (w 0x1924b8c3b51579 0x1da032c3d7095e 0xd3c489427584ea 0xdfe17c837e9227) (w 0x1dfa0dbc1b716c5 0x39427b477f8502 0x13de1548a3481cb 0x28ec087810907a1)) (q (w 0x179c088896e8213 0xfd61e283f4821f 0xc7e0d68815063d 0xc142e784870a99) (w 0xa344f68ba0890f 0x115424085ce8a9b 0x173a047c08b011e 0x111423d87c5012a))) (q (q (w 0x175c213808f0886 0x158a047c50f0bc6 0x155c3c340958bc6 0x2b0c240c62508f7) (w 0x2f54374808f012a 0x143c3d787d310c2 0x1f2c3e8853d0a6e 0x23a2b1c5d70efa)) (q (w 0x1d241e5408f8016 0x102413a46e9948a 0x10262f38a6c84eb 0x1df641a83310791) (w 0x1ebe3e684670f95 0x186a3e2c6431531 0x1f361fe83f910fa 0x15323e8c34d0c41)))) (q (q (q (w 0x70c46a454d8c92 0x177c5c741c38bbe 0x18fc0e147d38c7e 0xac615886868387) (w 0x218a343c3d315fd 0x20562bd84e70bbe 0x4e2430c5df1441 0x42c1784139878a)) (q (w 0x27d2431c5e70576 0x314472487d8192 0x239632688cc91ab 0x2e124a7c4a5129d) (w 0x17e451c496f894a 0x25de31d8a3e92eb 0x18cc5478273123d 0x6c428149858be6))) (q (q (w 0x174c31d89848363 0x2c06080648c77 0x143c5ae4065835e 0x1d340618726931b) (w 0x3fc1b249a38f96 0x40407b86b89357 0xbe41258266935b 0x26f6237872884cf)) (q (w 0xbd2218c431122d 0x1794103898f04e6 0xacc17c82d4922f 0x272404b89e09393) (w 0xf22048c5d90122 0x26cc46c49c98216 0x2442e782fd0602 0x1764159850f0bca)))))))))) (q (q (q (q (q (q (w 0x1fb418a874e8123 0xb6405f8b4e91b3 0x8fc0f3851504b2 0x1764159850f040e) (w 0xbc24d9c091002e 0x17944d982b30116 0x145412c82d893c3 0x245a4f3c5d903ce)) (q (w 0x27844f3823f1392 0x26cc37b85270806 0x179400880170122 0x276a048c2b30a1e) (w 0x26ce2ec81e9169e 0x1ae44e4c45d0da1 0x17944c5852b0416 0x143c15989b30122))) (q (q (w 0x79c5a789e69367 0x27862ec82b30a1e 0x26ce2f282391365 0x524f6c5d91501) (w 0x173c2148625100a 0xf2401f82f50602 0x8fc2ec82b30a46 0x8e42878a1913da)) (q (w 0xc062bb85e51366 0x7a435b853d0d65 0xeb2402c20b0a47 0x20124f9c519124a) (w 0x14ac10589f31636 0x143c2ec80910602 0xc062f289b30472 0x82c1d781e913e5)))) (q (q (q (w 0x176428785270a4a 0x17944d982390122 0x184e30986c8900b 0x1b262ec89f303d2) (w 0x79c4f3843d0a31 0x23d431586cd0b9e 0x1bdc01f891705ea 0xacc28786c90416)) (q (w 0x26cc11c80910bb2 0x201418088050bca 0xbd623786e28473 0x7a450586b71386) (w 0x143c11c809113e6 0x88435943018bb2 0x1e3429385990a7a 0x72c5fa87a50a76))) (q (q (w 0x244180800d0392 0x1b4a0e5c5e50a1e 0x1592180c5e5078a 0x145400783250aee) (w 0xac50583b905b2 0x10f62ec850f075a 0x250c21e85230a31 0x13e410389e1047e)) (q (w 0x17942958b1b0a4a 0x72c04885d90566 0x10f628782390602 0x81c5b086090ac9) (w 0x250c216823f0b9e 0x2d3c1dc82d9001e 0xebc0f485190a2a 0x176415985e513c2))))) (q (q (q (q (w 0x143c18081cb0122 0x24611c843d077e 0x340e481cf158d 0x8e418081cb0122) (w 0x1e92048c5d90a1e 0x10b449841cb97ea 0x2f4c237881c839f 0x2d1c4a586fa8473)) (q (w 0x61c39d443d8bb2 0x25443c2866689f3 0x189428945238566 0xeac36f453b8bae) (w 0x1b64351822f0752 0x164c1f382450ae6 0x15141fb847504be 0x18841c18933148e))) (q (q (w 0x223c35486f30c46 0x180434886930cda 0x2c7a117c3130bd6 0x236a122c49d094e) (w 0x1c8c28e43a98572 0x25321d5c5550f0e 0x2744392852703fa 0x17640f08b4f16e2)) (q (w 0x1eb43ce45738a1e 0x2fd43d2861d0a92 0x1e72315c35d0c13 0x175c54845498a92) (w 0xb840fb82e28d67 0xe0c44c893283ef 0x1b92171c34d062a 0x72a18ac2ab06aa)))) (q (q (q (w 0x1f043de451b8a36 0x1b4e2548bee8d93 0x17da36ccb870395 0x4143cf45f78bb6) (w 0x1b962ed88c68dbf 0x8e2087c4d9021d 0x8d442742398232 0x1bee0d38bce8def)) (q (w 0xdba391c1a31671 0x6e42cb40d381a6 0x10b6216870686df 0x29aa2cbc42f12a9) (w 0x139c3e64707884e 0x1e7e214894e8f3b 0x2bca21ec35f0879 0x19245d447a58baa))) (q (q (w 0x8de2f082368f5b 0x230a3dec5bb16ed 0x178c08447c1877e 0x1f360808b3a8213) (w 0x239a2a0c5410db9 0x2ccc29146dd8aaa 0xe7e323839e8a47 0x1572013c02b004d)) (q (w 0x1e3c414402b803e 0x70412d81648abb 0x28dc10e843a8383 0x87628789ed03c2) (w 0x5400783af1069 0x38212dc8650032 0x10ee2d2852704ca 0x1e3e32085f917d9)))))) (q (q (w 0x201625084d31775 0x20d62f086cd13ed 0x149a304c6090d99 0x17742e1893f04ca) (w 0x104420b825a84cb 0x18742ba878f127a 0x89a119c2330c82 0x16ac20b83bd004a)) (w 0xa542ac8b0703ba 0x8ce32082330d2e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2576175535806559587752570792615984),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,548888),(19,4462669914206844764081978162167941),(20,1139534415212847257),(21,51509329334359951176778211917119528966),(28,5172583969358076896419974768468118),(29,139103321989303),(33,59848580340445931772117127),(50,8301958157964865118341),(56,67103020796430335752749201),(57,8301967165713808564359),(58,134702926586022),(60,7121231435306550722696),(70,1153060607929049303),(71,8523382168584002486419),(72,15503646901),(74,132506655056079),(76,163),(77,1491011),(84,540419908405385789073630399235132445892629),(89,25388475337673277540712452),(103,120960574529669),(105,14295670917),(106,138003139313814),(107,7822243731756700311687),(108,1035947775090065607),(109,134705074331846),(110,99517144965267),(112,74357719596934550942761128),(113,11437260579116945760281),(114,2576106208444534829790038247866390),(116,16980287575),(120,702640713217089569),(132,8523395679379462021252),(135,1013428127954034847),(138,628947897159989211547749826710),(151,389300641935232441916208542080267184160785),(152,1144019871287582878),(154,77075699505508196780597405),(156,1040449725516660871),(157,1245269),(158,63475505413779753958277267),(159,117657945423957),(160,14227767337),(161,14362001449),(162,14362673238),(165,995397782834733202),(168,11363613213309903577117),(169,1148544913740849359),(171,126458199195721),(172,131955757334601),(174,11363577191111229612061),(178,5111711971772587458231506138464396),(182,26296534923593984560586772),(184,633902378027486212865582768290),(185,16107864148),(197,711654512695975969),(201,1753185),(206,6383334645262242160775),(216,8302034753246813462673),(219,9445818456959310045329),(223,27381252195),(224,5111761502976050173715964948095124),(225,9408979006508989161634),(226,815235655193903188),(227,1040432131183337631),(229,1966243),(230,117110136397977),(231,76473634987712128990503090),(233,11363757328498919055401),(234,51177427936563469212387985891740778502),(235,1315075283132653572),(237,116561924366501),(242,99517413433477),(245,810742502202318980),(247,7932987261437885997188),(248,72238003618342918676676640),(249,4686022490505305563183),(251,767611684168060962188527058950),(258,855784546259615879),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(266,1072075721353374567144484126761),(267,4685909879624235917343),(270,1085494516742791337),(277,100617462063261),(278,762591013874160361819242381318),(279,93394205601230858849075253),(281,1148550411231854765),(283,9408924972108614131874),(284,1753113),(286,2211045119104011747347490360803356),(287,102266259734690),(290,8302030245798761267240),(295,7268737825104515448904),(296,6678482549341814923397),(297,62870636653088118829883534),(304,10200883224),(305,14093884496541143916583),(306,77078282337941328869294242),(307,105016045478050),(308,127005875380399),(311,76775866424604137023455430),(314,131402243891334),(319,38387564029689350561570836),(321,1040432130579177619),(322,11363757329598631878681),(323,925803),(325,869296994543485073),(327,8892168410377017901201),(334,1148557008301646014),(339,11275534360),(344,124826092160020613624684570),(351,100067639189659),(360,103366241058964),(365,76472859994752709356159124),(369,38388006873149807222194205),(370,19647332212727234408218646),(373,104465886920854),(377,1107989974220185750),(378,684627416702812233),(379,130870721258093759498174490),(381,14093884496544566468639),(383,981889732597473426),(384,1040455773166428295),(385,117110136447123),(386,9076897086833086128283),(394,38387896201687066527186975),(395,1108020214481346726),(399,77380661164105355031191705),(400,314474553411841525468658655257),(403,626471413061253001856599474333),(407,77380661420849020926410911),(408,140203907670151),(409,139649050722388),(411,1153060604975915181),(412,5152281742740121750094793346826382),(413,1139543211977121961),(419,117110136520837),(424,1720444884026351671),(427,8302016735000147902536),(429,869299742987010207),(430,1148524020670759074),(434,869282149525799048),(439,9408852905719489896601),(441,631407152995754114171500994708),(444,7084410014100092149918),(445,11806488200064943775769),(447,9371806280889344049310),(451,314474552821352054828417941533),(452,9445818463006959968432),(453,1013428127954018461),(456,9482495749231247368342),(458,7268841412844082880644),(462,9445602263833949544608),(463,76473450434700799683182664),(466,1153060609002537147),(467,869282149525799060),(468,860288146155643045),(469,9335151512112766623956),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(480,999917328669024391),(481,1108007568553976006),(483,126458200178887),(484,117661570228358),(485,126457663250566),(488,74357129229031411410845828),(490,923326993851793540),(492,932334193106534532),(494,1445725307562344510),(495,986377388634980484),(496,8265100717857529208985),(497,4685909879623765975069),(500,127005875363990),(506,1040449725718257799),(509,1153045214430617760),(516,999917328870596761),(518,79172421296209),(519,1153060607996166317),(529,968389381894627481),(530,1013427028240867476),(534,1108009218089869447),(536,74357940935341589365407891),(538,77680605177702377904586888),(539,1139543211977056432),(541,4990069521537040648312524694274216),(542,869299743725363362),(544,120960574849172),(548,1396149973036736534),(551,14966907031),(553,122060220711062),(556,4686035998006323879967),(557,8892199938873414262946),(571,1153060609002791125),(573,1099010815733375172),(575,8264902537481343279200),(576,73753367367587282646843597),(578,1022439175633936537),(579,628949711360505988119847649435),(585,38388006895683748747452445),(603,9445746396615620960409),(604,633901772974222061043531022488),(608,1144031963700273247),(609,869296994543542434),(614,2150173131189928875084353894891550),(629,1004420922859913246),(630,139103254085719),(633,38388006895667805359087654),(635,54101828783740403746865174),(636,5829873724570430832665),(637,11806479192865823432752),(646,7859128224801036189853),(648,74357424422001724364054665),(651,15839297700),(653,16980148387),(654,139104396042404),(657,74357940782199410422628500),(660,14362222678),(662,10201473048),(669,1062973771504853198),(672,33854018585804027250196524),(673,139103389196452),(674,208924121587772),(675,9408924968811890991249),(676,1884323),(677,8486470664936548933766),(678,1139543209829343394),(680,14020088513050473570349),(681,1639371844329504812),(686,16913318012),(687,9298240001319292731525),(689,118211795648564),(690,1135039063399170220),(695,122060220588179),(697,5111763979158766117828384676716706),(703,9445818463005819134127),(707,131957436235919),(708,9076811512392852299911),(709,9445602256685983105184),(712,2576175538828136249009048058765332),(714,139101174259764),(715,1108003719121936531),(726,15385147558008749203492),(727,1878068121400131634),(730,7896021699202881994838),(756,9445746397715199697049),(759,1711436585125765173),(760,1013427027301343385),(763,117110136397852),(767,1144045712428294318),(772,140200551833772),(776,9445746397715266904224),(777,131951194325124),(778,80273342496809),(779,9445746397715938058400),(781,1148536116574019782),(783,1720444885033402462),(786,119861063303365),(789,140200686117036),(794,1153061708313116862),(795,7896021713497137275014),(796,9408965504507206557855),(797,631425893670518139329705582754),(809,9445746396066402181280),(810,631425591586592153365460287678),(811,8265100695865148883040),(812,11437553313091718209561),(813,1769950938648330244),(814,8302021238599640678559),(815,1153027620096827559),(816,1751958533056086060),(817,17613995112394178188941906138840055814),(818,3318039),(819,628947897897755379059177734292),(820,75566866777478066511241399),(821,9335137974922383736992),(822,3547445),(823,1013428126947205273),(824,3547409),(825,15033311328),(826,959372834039341206),(827,711647910324084761),(828,3547421),(829,3547423),(831,3252517),(832,6247145584145743035067464222392326),(834,252559716987521837668862312452),(835,1144037465621373086),(836,2150173130585465956269840052797468),(837,1783483730447679532),(838,14905446628856040955950),(839,1842030525603495980),(841,3416373),(842,345768926617067603884948831490324571603094),(843,1884328),(844,11437553318590417379350),(845,62870636653085369849487502),(847,3137847),(848,3547447),(849,14499618272979467206722),(850,14942340130748496445506),(853,9371954918371362455710),(854,3547457),(855,14647120165776485146642),(856,1148557008704381135),(857,9224480049370997866674),(858,8302025738897511932049),(859,80273342496840),(860,954843394345042004),(861,1134987379439861884),(862,1143994578694602878),(863,855784546259771542),(865,67103316016394208050987140),(867,37781330218940160975044630),(868,16108011688),(869,1711436584052031547),(870,1148522920622260386),(871,1135039063399170237),(872,963850593599782998),(873,1139532216055480416),(876,12953395363),(877,819735405523927094),(878,9335137995815051165865),(879,824242854582845526),(880,1035908187637710950),(881,684627416702812184),(882,117110606307475),(883,1008886589873487968),(884,77078097834466849771413710),(886,657604719426961424),(887,1040435979809554582),(888,3121461),(890,3137845),(891,7121222419309793493125),(893,8301967182756440096913),(898,9445818456959444590737),(899,118211795779732),(900,8043649699386536173714),(901,4686035992508094652447),(908,1153060606586691772),(910,9408852909568585900185),(913,7121204408210355814535),(914,76171218831155811610493076),(921,74356059173766546995822742),(926,9408924968811555397777),(929,689132662241525788),(930,54709649410832983379918876),(931,7084252354570109820981),(932,1108007568822427783),(933,1153054011731747021),(941,103366375415977),(942,9371914347487110922366),(945,5645379301272462032926),(946,815239503753126021),(947,711649014467035166),(954,16913399932),(955,968373436425642131),(957,1013416029299310728),(958,1148550411634524366),(959,38388006850631808145678353),(960,6752301057431852613767),(961,77380144799411770892746909),(962,9408663734191759048854),(963,134156258173124),(964,14227791956),(965,63475357754257671850197139),(967,1148550411634614491),(969,122060220211335),(970,9408663735840825090183),(971,126458870366281),(973,1040455223410417811),(974,1153061706769506511),(975,9224371956382870790301),(976,1736791),(977,262470492037476332793191841836),(978,9445872497404247711913),(979,1071983717189468310),(981,9372026980360896495785),(982,76473561187221734990135458),(983,14228553780),(984,959370086871089305),(985,9445881516151260635312),(990,76473819441644812828483746),(991,1148518522441482390),(992,1040455773166649551),(994,9408965510005369061569),(995,15436791894),(996,5192928284428498061084938158391454),(998,968374535937269895),(1000,14093884496544365289527),(1001,77078356178955873983930530),(1003,11806353092076257116189),(1004,1724914395572043808),(1012,7895967656007152246870),(1018,16107700288),(1021,1008926177124515936),(1022,74357424408490929508958342),(1023,9445818456959444811983),(1024,1040424433662099591),(1025,73752776990681340564414612),(1026,9445746396065931976861),(1027,819741998432395327),(1028,139104396001476),(1029,9445746396615688069273),(1030,1139543211977179324),(1031,1108003719927685270),(1032,1148550411634270377),(1033,1108007568822427798),(1034,1148557009375387855),(1035,869283249036984348),(1036,999917329071923353),(1042,262474118076930293647676858374),(1050,77380661380303427321823394),(1057,1108005919286091926),(1068,1139532208202645532),(1072,77077913330993465621053602),(1073,118209782268051),(1076,17047617662),(1077,11806208974138932191261),(1078,1736801),(1079,846776247090651269),(1080,1720444885033271358),(1081,14093884498192558907423),(1082,3383607),(1083,14093884498192760234015),(1084,3416445),(1085,130857387319462),(1086,9002970490149880799365),(1087,1153060609606951132),(1088,19647258425752038611853334),(1089,544759509646406076895413289100),(1090,1139534415213011092),(1091,11437373174605322559519),(1092,9445881522748330311893),(1093,117661971955785),(1094,1148536116774953113),(1095,3383679),(1096,38388006873161902319960095),(1097,1013410532143865992),(1098,9408979022452780179644),(1099,990909030104211609),(1101,53199193175658590463164552),(1102,869283249036984350),(1103,2548021),(1104,5192915901399372249449100794413210),(1105,557138005042013638951957479556),(1106,1148518522240098454),(1107,7932955736241568268438),(1108,1753300),(1109,9445818456959444705440),(1110,38385793119740276307787796),(1111,9076811512392851906713),(1112,1720444885033402430),(1113,17046683735),(1114,3137857),(1115,2629943),(1116,135802303979668),(1117,1387177408666705956),(1118,1387138925356941332),(1119,689132662241689652),(1120,1153060609002799292),(1122,604172774658078561908974387348),(1124,1040455223410835663),(1125,9445872513898734166197),(1126,9445818456958840709280),(1127,130857387352233),(1128,1148524020133937302),(1129,855784545856987271),(1130,8301994186211859808392),(1131,127006882062502),(1132,7822284264151601283133),(1133,105015844151461),(1134,1724914395571945504),(1135,1085473624411111560),(1136,725165861937872960),(1137,6936696433976968110220),(1138,8892344070555909496992),(1140,1108009218089869462),(1141,131406002446473),(1142,9445872500154973159629),(1143,9002997513400737833108),(1144,15033229408),(1145,1013416029299327124),(1147,16107880534),(1148,9445818464105330647209),(1149,9445818439365110866080),(1150,968374537145335958),(1151,118209782243481),(1152,1085473624411127944),(1153,120960574726291),(1154,1040445326731427912),(1155,38385793119740276106379296),(1156,1391681012522254396),(1157,14020097521897922011165),(1158,1148524020133838998),(1159,314474552304843223513463930918),(1160,1108016365720846471),(1161,38388006873149807557607455),(1162,720662262310830213),(1164,37783433282875301464260644),(1165,711652310518341665),(1166,2271904730338006202848682145497134),(1167,9445881522749001547998),(1168,1387141674270367780),(1169,1139514621721690274),(1170,124259109470341),(1171,1396149973036736550),(1172,9408924972110761820336),(1173,1711437685778645084),(1174,11437553318590417379366),(1175,74357461301979076927676551),(1177,1711437685778513980),(1178,8892344059559316570269),(1179,8117414155483744403489),(1180,87971199082632),(1181,19647332235247982129446932),(1182,1153054011731607725),(1183,1148555905367113890),(1184,37783433354935644885319712),(1185,74357940935341591244529842),(1186,1098981675453816996),(1187,74357424264358147099312296),(1188,1040423327975784488),(1189,869298644079460514),(1190,851279847053607069),(1192,1098977826827509908),(1193,8301994206003068993669),(1195,314465182133594508309072961556),(1196,959354691828908165),(1197,1098995421160382485),(1198,959382182505652377),(1199,57732812113743895796645908),(1200,120960574455941),(1201,135252682399907),(1202,959367336615452819),(1203,9408947493956987871391),(1204,66499000599473590939918484),(1205,11437274089915827929119),(1206,19647332235247982129479712),(1207,66196547657539709675143308),(1208,123709353992340),(1209,623995531359238162279860240532),(1210,633902378211994207992644591822),(1211,1148557009375371469),(1212,1098996520874180756),(1213,14093884498192089227295),(1214,1153054011731583152),(1215,113260906135695),(1216,77378373754332164943773841),(1217,58337607564905675761115289),(1218,633902378470275654318923940002),(1219,118210789040275),(1220,631417429234200762587020525716),(1221,74356280534697629862477956),(1222,139103724478633),(1223,130857387352239),(1224,995397782700515474),(1225,91819959591047),(1226,9002826357370088792197),(1227,64079746868077093224218708),(1228,9445746393866908729503),(1229,9445818456958974943392),(1230,9445746396066401747101),(1231,609136019573621941037767655577),(1232,87971199107205),(1233,671075930386694168),(1234,77380144655277889642840224),(1235,126458065199188),(1236,126455112728600),(1237,968380033428299912),(1238,7822243730107432730708),(1239,981897982156128310),(1240,103366240837765),(1242,1884201),(1243,1153060609002856636),(1244,12214255657),(1245,1108012517093875847),(1246,116558433779785),(1247,124807187701924),(1248,124806717800596),(1249,968391031027835033),(1250,9003074081739215569064),(1251,107764287611028),(1252,963850593599782997),(1253,127008023036070),(1254,77380144655275140729553056),(1255,1040432131183132807),(1256,103366241099924),(1257,9408663735841026490518),(1258,38388006873161902521286687),(1259,14020088513048594579485),(1260,9298023808193663434908),(1261,99517748904069),(1262,1107986125795221654),(1263,1040435979809603759),(1265,12885426217),(1266,1148541614467727510),(1268,9408924972108614082722),(1269,968374535937269896),(1270,132506319233197),(1271,1135011022027219100),(1272,1945624865395163198),(1276,1134992872836702269),(1278,1966121),(1279,1148518522441425049),(1280,633902378211913112409670434975),(1281,9076870067985174896847),(1282,9445881516150924902576),(1285,108312969494662),(1287,968378385771700374),(1288,968391028141875336),(1289,9408979023553701355727),(1290,277331515939624790701357154348),(1291,140203907670182),(1293,981902380337037398),(1294,981897982155882520),(1295,1157565308946088000),(1296,77078097884006443927306402),(1298,1139534415213011140),(1299,77380587633871627650302125),(1301,1085473625552068770),(1303,1130537659036631188),(1304,959366236432547868),(1306,19647332235249081641074710),(1309,8523395679379461947524),(1310,66498484090639526938181777),(1312,1139534415213011077),(1313,7674638256168252850309),(1315,14020088513050138124341),(1316,131407076188294),(1317,4949465080691734459407733284421783),(1318,9445872508950932005070),(1319,515044718533180521813973803150),(1320,1098999269653364941),(1321,1835095),(1322,1966248),(1323,100617461899397),(1324,74357424408490929508958407),(1327,968374535937269908),(1328,968378385771577497),(1330,132504910069924),(1331,1153054009718317232),(1332,124259109249157),(1335,11275083816),(1336,1376369),(1337,135802303979684),(1338,1108003719927357575),(1340,74357424376962982599639174),(1341,87421443252359),(1342,87971199090823),(1345,134156258173092),(1346,1108003720128938134),(1347,126457663250599),(1348,9445872506202488479932),(1349,1711437685778645052),(1350,99517748977797),(1353,1098999269653364869),(1354,9002898420463094104198),(1355,6235715653377287422097),(1356,9445881521099398504670),(1357,9335137998563561709737),(1358,4219253766397522424581977686638737),(1359,120960574963860),(1360,1098995421161300116),(1362,8523409190178344132761),(1363,720660063086321799),(1364,1148544913002610895),(1365,990910129817165977),(1366,11806208975238309601309),(1367,25388475337674377253666820),(1368,126457663250575),(1369,14093884498192558989367),(1370,959366238378950809),(1371,9445881514501254799550),(1372,9445881516150522241214),(1373,11437553313092724842521),(1375,1108007568553951367),(1376,628947897750357090497287733383),(1378,139104396001444),(1380,8302003224201131188381),(1381,959350843336884357),(1383,11363487112521276694548),(1384,1139528917520195737),(1385,9408924951217222000800),(1386,8892199931175960256647),(1387,11806488200064943783967),(1388,968373436022988947),(1390,138003609215111),(1391,855784545857036423),(1392,11806208975238779346969),(1393,9445881507354093740240),(1394,1387141674270367764),(1395,1098999269652856979),(1396,1135026966690889852),(1397,38388006873149807557795872),(1398,127006747828393),(1399,1139534415481462938),(1400,11806488200064943972400),(1402,1153061706366836926),(1404,108312164221061),(1405,9445872506202152755387),(1406,1035947774888738918),(1408,1157565304919687264),(1409,100617461989524),(1410,1099010815397568681),(1412,75564874335441879278280851),(1413,100617462030484),(1414,981901280825409620),(1415,1144046262788145329),(1417,1040435979809603750),(1419,981897982155915292),(1420,1153054011597127791),(1422,1966310),(1423,981897982156013608),(1425,435612606275438937280907693534607654928390),(1426,9408852905718818726041),(1427,1135012671898681519),(1429,6936791010669057196179),(1431,959367338091946117),(1432,5756032705080064180249),(1433,134152566628500),(1434,860288145685758111),(1435,72846082459332233862955144),(1438,140203236188335),(1439,6678405983748827086872),(1440,1098994319703179412),(1441,62870046294216368882516103),(1442,761196308224704645),(1443,869299743725289634),(1444,62870599701049876713406600),(1445,8264965591174996852832),(1446,14093884496544566591535),(1447,1099002568120762517),(1448,824254950418931862),(1449,9445746381771072995481),(1450,11363685274753373192237),(1451,1013410532143866004),(1452,76775866424604137023193254),(1453,5172482445580949881309593787973768),(1455,130857387475127),(1456,9076883578784056729766),(1459,126458870956128),(1460,9297920205609078169724),(1461,9003029038047501254788),(1462,6678505071188846551193),(1463,648557933122297881),(1464,135803914592420),(1466,116560850493609),(1468,9408915964910768808070),(1469,71945804071843358302318007261224648710),(1471,1035927981732978822),(1473,824242854582845512),(1476,1139543211977179300),(1478,117661570228367),(1480,1108020214481346758),(1481,131956428505161),(1483,131952670867480),(1486,119860593524808),(1487,5192923329041194566371423450169506),(1489,12885745728),(1490,15436611648),(1491,12885827648),(1493,9039904516195933970589),(1494,8264843959344669401113),(1496,6641530511650326749316),(1499,702645111263600673),(1500,5903647236803349586053),(1502,810733700538499093),(1503,116562259910788),(1504,15033172009),(1505,15033761888),(1506,124807321936022),(1507,9372026980361433440425),(1508,15435964488),(1510,135252212474006),(1512,118780872779649556926545964),(1513,1245271),(1515,131951596478488),(1516,16107372568),(1517,68010121088617062100770900),(1518,8523265057398753345686),(1519,139104060498084),(1521,116011228913830),(1522,17047535742),(1523,1144019320927789214),(1524,65894242622850078675615876),(1528,9076838540037863366854),(1529,12214657078),(1531,16107618358),(1532,134155586904269),(1533,1966183),(1534,131956831617048),(1535,15436529718),(1536,16107405340),(1537,10201391128),(1538,15436283928),(1539,8302034753246813429905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2604076,get4 s2604076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2604076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e57e85331739 0xef63a685330ea9 0x213e3b485370ee5 0x2daa432c00f0c25) (w 0x143c2ec8aed03c2 0x20a429e87c29133 0x942cc82268f87 0x78444c85730a2a)) (q (w 0x87428785d915da 0x166611889d88ae7 0xebc1d884230db5 0x17b423a86068847) (w 0x230e5a382ec8bdb 0x1b9a463c467103d 0xb42473c0f90206 0x135c55f48f5818e))) (q (q (w 0x129c5ce49178bbe 0x191c5444931893a 0xd343ec87d0929f 0x2f45734955831e) (w 0x7845df843a817b 0x2a0c28785e303d2 0x266221dc5d90f0e 0x228a308c4d90c22)) (q (w 0x6944d08129006e 0x20c2451c0ff0cde 0x1f8a4d9c45d01d2 0x135428149d98bce) (w 0x26cc41f49e18826 0x229e08988a69367 0x293425984a304b5 0x2a6c32485a307fa)))) (q (q (q (w 0x2c7434b829f0aaa 0x20e422e884684b7 0x185e26986168b47 0x279e28283eb0a11) (w 0x24ea06dca5901b5 0x128424449f38556 0x1ddc2d14137826e 0x168e08e8b690606)) (q (w 0x18aa32fc9ef0cbd 0x190c3d981710ab2 0x13943194171853e 0x1c943ba44e58bf2) (w 0xf842d1877a8f67 0x27d622e88390f66 0x27d43d988f307c1 0x26523d9c45d1072))) (q (q (w 0x1f0a479c87d0b9a 0x190c50249958f66 0x40c07c86ba93eb 0x10a424e889693ef) (w 0x2816065897093f7 0x176c3d488031329 0x214c55588470196 0x14bc3928866932b)) (q (w 0x211c46481b910ba 0x168c09547258f66 0x211c2138725024a 0x265425587c30f66) (w 0x214c4fd8a0515d2 0x2da409345a38196 0x1c963e180cb0606 0x1ece4e183bb13ed))))) (q (q (q (q (w 0x1c943d9845f108d 0x8c5a045a38b46 0x1c962ed80cb10fa 0x1ea43ba85730ab9) (w 0x16cc51745738b46 0x1ea62db8b408b47 0x1f0a3d9c2b311f9 0x10bc4f245738ae6)) (q (w 0xedc220442f81f2 0xa3e14d828e876f 0xb8a06dc5b701b5 0x175c541429b892e) (w 0x8fc49f86688f87 0x219e0608bb88cd3 0x1eba3e5c4610f95 0x1f2c3e745638ac6))) (q (q (w 0xd410845638ac6 0x1f2e11988608f5f 0x6c23e7c41714cd 0xf6c4ba41b18956) (w 0x10162028ab091fb 0x2b92455c4db1155 0x25d6057893f8636 0x17742ba850f01c1)) (q (w 0xe8422d899e81c3 0x2656268871c88b7 0x158a4fbc94b0ac5 0x136c50d432d865a) (w 0x162400a4a0589a2 0x143c4f64589885a 0x17742fc8632940f 0x23b632388ec9413)))) (q (q (q (w 0x28362db85bf0a45 0x7407380eb0165 0x25a625289688167 0xfdc3d18b4d1429) (w 0x207250cc8710c42 0x129c1db4a1b81d2 0x288e07c88e8876f 0x23ca514c1030271)) (q (w 0x2ad208ec5db023a 0x3d430948f38566 0x4de2698136945b 0x134e074845d106d) (w 0x28be0d984ab0a09 0x21ce55d869f10e5 0x204e2ef84e11025 0x25d418d84971211))) (q (q (w 0x176c54a89789213 0x44c08586129467 0x20d626b8834946f 0x283c175865f0e65) (w 0x20b232fcb470bce 0x1d3a416c46308d2 0xbaa51cc75108ba 0x20c2019c0350066)) (q (w 0x299a51fc83f08ba 0x105c3268697053e 0x141c3be84ee948b 0x105c1eb83d30c9a) (w 0x6e45e944ef894e 0x207452284ef0a0f 0x13bc0d488cc89df 0x2072277c8270c9a)))))) (q (q (q (q (q (w 0x2f4c40e45078a0e 0x16c42de89c4948b 0x1a413c807a938b 0x1adc02587b503aa) (w 0x494022809f0172 0x37c07689a10252 0x1c342058181025e 0x19b433881b70a16)) (q (w 0x1bf424584990cf6 0x20ac26488711122 0xd841b182410ed2 0x208c3fc8343168e) (w 0x27342b1803b1052 0x269418489350e9a 0x2a4a022c64d0f1a 0x1ccc5c1844f1722))) (q (q (w 0x167c21489c508b6 0x142c2828b9d0b3a 0x24d44d289ef096e 0x23ec3c689cd0076) (w 0x1a632683a10532 0x101c2008b5f0d2d 0x1a449884110a12 0x141c522804511f6)) (q (w 0x209c326881d09de 0x1adc2eb8a92808b 0x24c45ce84cf0ade 0x1a621385e70b12) (w 0xf0c20188f90d2d 0x1a420884d51192 0x1a632684270bce 0x1a41e983d706ad)))) (q (q (q (w 0x1164138045084e 0x114034c13b1035 0xa6412c838880f7 0x2694474865f173a) (w 0x6e449a81051336 0x117440e85e700f6 0x19343c680451036 0x207a022c8270076)) (q (w 0x3b6022807b88ca 0x1ada097ca5f0325 0x4bc3e680c90172 0x206c022881f0326) (w 0x289c414418181da 0x16e41a1838d0926 0x82c4e782eb0b8e 0x1e345c186b717ba))) (q (q (w 0x1da426281ad0e9a 0x21f409341d58346 0x174c50d8427020a 0x16e44bc42598192) (w 0xd0c08282ef15f2 0x96441484930326 0xe4212cc4c50192 0x2e0c35b81d50416)) (q (w 0x68c3b485e504b2 0x20aa0eac1ad0e9a 0x7563c681d5046e 0x1ec44a5838d13bd) (w 0x124c414420b8566 0x20ac1a18a1b0982 0x15446882ef1422 0x4415d80f70506))))) (q (q (q (q (w 0x82c2b181d50016 0x68c0d681b50e9a 0x1e3441385e50302 0x3b440d8045103e) (w 0x41434a88188303 0x286c3d685e7084e 0x131424988290ba6 0xd0c1b1835f1056)) (q (w 0x68c3b4881f0f1a 0x1a5a0eac1ad0e9a 0xbbc15d86b711a6 0x68c3b482591706) (w 0x64a105c1ad0e9a 0x2432105c20b0bce 0x109c082854b14ea 0x82c41581930bc2))) (q (q (w 0x1a5a0eac81f03aa 0x754105c56307c2 0x82c40d41d59036 0x8de0c086968417) (w 0x966469854b0325 0x4ba13cc5ef0f45 0x1314249874d018a 0x9641a183610ed2)) (q (w 0x82c11b8ad31056 0x6040ea866b1052 0x1e3441380ed1036 0x1c9a076c045103e) (w 0x60640f812f88da 0xc6454582470591 0x3b4022818083ab 0x606236881e81db)))) (q (q (q (w 0x82e3aa85350e81 0x1ca211bc5730e6d 0x13b441e424788ca 0x1ef41d5887e84b3) (w 0x10c400c4283931a 0xd861dc800e8533 0x58a1c4c4d11411 0x1284007414b8296)) (q (w 0x1bc44994163895e 0xee60c389568723 0xf863a780cd132d 0x48c43380470761) (w 0x10c651681248817 0x164213cc55104f1 0xbc015445b869a 0x1a6449682c70057))) (q (q (w 0xaac1a686a10cda 0x1a8401586988927 0x13cc10b89330de6 0xb7a10bc313069a) (w 0xae15582e10056 0xb0c16380eb0cc5 0x1a8433684930d32 0x124e15582dd0136)) (q (w 0x184a250c3f71239 0x160455b44c18206 0x85615582148993 0x247436a82290aa5) (w 0x11d41f383f70d4a 0x15145238ab30c42 0x85437986fd1266 0xc4c16e809b0bd6))))))) (q (q (q (q (q (q (w 0x13062608a3a88eb 0x28ea268ca330ac5 0x23ba260c4c101f2 0xd3423a44ed8852) (w 0x29ec3b2843088eb 0x180423a44318342 0x1acc165861888eb 0xb2e2fa84a30852)) (q (w 0x5ee037837702f5 0x19a1bbc00f17d1 0x19e041807f049a 0x1fe00c801510c9) (w 0x247a041c69f0fa1 0xdda126c58109ce 0xc2c49d4377802a 0x128c259807e89df))) (q (q (w 0x209412e8b588a0f 0xa62285c51f03da 0x20c34c4299857a 0xc4c22d40838bd6) (w 0x116e1a586c6857b 0xc6618c8b550c09 0x74c57280a90d15 0x2a615582dd0136)) (q (w 0x140428481af0979 0x2f20e9c3db07a6 0xd3436340bd8956 0x14260c78b30897b) (w 0x1516155834d1275 0x10fa195c32b0ac5 0xca416945818c4a 0x100c48f41e783ce)))) (q (q (q (w 0x16462ef84e70c36 0xa121d3c0ff074d 0x1a5a071c0e3113e 0xe2c2b14285812a) (w 0x34606885628717 0x1e1a2cec41711d9 0x167e2eb85550c4a 0x2ee2061c0c30ac5)) (q (w 0x138437441a18342 0xadc2b145b987b6 0x12062eb8480856f 0x2f6a2fac7831619) (w 0x14cc41846198832 0xdbc322879c8c37 0xcd619a85628cbf 0x158a0ecc1d90ac5))) (q (q (w 0xb5c2b142d385a6 0x7960f2856285af 0x158a179c2f30ac5 0xc742b142d585aa) (w 0xca61948562863b 0x158a065c0cb0ac5 0xb442b142d985b2 0x198e437856285a3)) (q (w 0x158a066c0cd0ac5 0x2dc2b140bb8176 0x2fe05f8562816f 0x158a063c0c70ac5) (w 0x176c2b145d58baa 0x17662ec85628bb7 0x158a0efc1df0ac5 0xb041a042b38566))))) (q (q (q (q (w 0xad615a85628683 0x158a191c3230ac5 0x7842b14325864a 0x7a60f4856283c3) (w 0xcf20f5c2c103d5 0xb342b1433d8582 0xb3e1678562859b 0x158a335c9450ac5)) (q (w 0xb0415f4671929a 0x1a564d88562857f 0x158a34cc9ff0ac5 0x270c2b1469f92ba) (w 0xcde19b85628d4b 0x158a359c9510ac5 0x248c2b146d592e6 0x199e33385628dd3))) (q (q (w 0x158a399c9d30ac5 0x276c2b1474193ba 0x1ef64c085628f1b 0x158a3e6c9bf0ac5) (w 0xb044f747d19382 0x18de31b856290cb 0x158a433ca0f0ac5 0x28c42b1450d8a1a)) (q (w 0x21f64c4856290df 0x158a115c22b0ac5 0x2a542b1489193a2 0x232e4658562913f) (w 0x158a44bc8970ac5 0x2a342b148d195b2 0x7160e2856291a7 0x2c9a476cab50ac5)))) (q (q (q (w 0x2c2c2b148ef8582 0x23ee581856291f3 0x158a48ecaab0ac5 0x1ddc2b140dd81ba) (w 0x1d963b285628eef 0x158a181c3030ac5 0x29cc2b14923965e 0x252e52b8562928b)) (q (w 0x158a3dfc7bf0ac5 0x271c2b1494d967e 0x4d609a856292a3 0x158a462c8c50ac5) (w 0x1d6c2b149579656 0xb6e16d85628eb7 0x158a1b9c3730ac5 0x22e42b147458e8a))) (q (q (w 0x257659985629173 0x158a4b9cb6d0ac5 0x2dd42b1498196e2 0x26361608bbc9313) (w 0x158a3d8c7b10ac5 0xb0425c47a58f4a 0x94612885628973 0x158a069c0d30ac5)) (q (w 0x17dc2b141cd839a 0x265e1608bb08bef 0x592481c9030ac5 0x1e542b141658582) (w 0x1b9637285628f2b 0x158a048c0910ac5 0x8742b1443d887a 0x148e2918562843b)))))) (q (q (q (q (q (w 0x158a44cc8990ac5 0xd1c2b149a193da 0x70616081c0868f 0x158a160c9fb0ac5) (w 0x1ecc2b1443b8876 0x15ce2b985628f67 0x158a2d1c5a30ac5 0x23d42b147a98f52)) (q (w 0x1c96392856291eb 0x158a479c8f30ac5 0x16d42b14237846e 0x269650685628b6b) (w 0x158a08ec11d0ac5 0x281c2b143e187c2 0x10c621885629363 0x158a165c2cb0ac5))) (q (q (w 0x106c04241e783ce 0x116e077845a8837 0x188443883f70999 0x41c36845638bd6) (w 0xad42e749bf821a 0xc8c16c45cf8bf6 0x11f40a342d9856a 0x109c2eb858088fb)) (q (w 0x258606489608b03 0x270604c84230dc5 0x206a32dc65b0d81 0x67c3c149c38a66) (w 0x20dc14187b68f07 0x206c29b853d0ba2 0x271632588310f22 0x190440284df0be9)))) (q (q (q (w 0x17e4270862e8beb 0x11bc40d48058bbe 0x253e2aa894e938f 0x289440788e90c49) (w 0x170416b49cd884e 0xc6c4eb45c18b62 0x52e0a5816893a3 0x1c723e7c29f0f9d)) (q (w 0xfae26b836f07d6 0x30606080b507a9 0x8b45bd830f1049 0xc4451a471d8cda) (w 0xf9c2a949d38556 0x154e1898607148e 0xa36321828d0735 0x22de43588b712d5))) (q (q (w 0xc4c10b83910589 0x254210bc4910556 0x20040ab43918776 0x1fa440e83910da2) (w 0x51406581e101ba 0xdda06ec81d1116 0x1ba20abc42b0852 0x1ed21bbc60d0afe)) (q (w 0x120458f439188c2 0xf42214c697050a 0x133c54984430116 0x175c12288e9085a) (w 0x295414284290bc6 0x22e21387790d2e 0x2ae206dc5b101b5 0xe443dc42458c82))))) (q (q (q (q (w 0x29bc3dd408b8116 0x3bc4e9408b8116 0xd3c3ec40ef8696 0x147c34b428592f6) (w 0x90e12189208723 0x22c3db84670f69 0xae055802a8117 0x10a6493802f0891)) (q (w 0x22a2216c34d0fad 0x135411c44918866 0x114e4cb84528aff 0x14041fc82391482) (w 0xfec0d984b70afe 0x8e21fdc64b0952 0x174c1fd8443084e 0xfe422943fb8952))) (q (q (w 0x109c51785010886 0x3a439584d51482 0x12a42e984b707f6 0x119c39443f98c96) (w 0x22a21fdc3f90e4e 0xfee1fc83fb0052 0x11a440d445388de 0xfe41fd8453096f)) (q (w 0x109c046835687f3 0xfee32580e9103a 0x207401484690e4d 0xfe41fd881b08ba) (w 0x2bbc15f81ce87f7 0x1cd43e786dc839f 0xa4237864b0e5e 0x14f404585370a66)))) (q (q (q (w 0x12444e242bf87f6 0xafe1fd8533057e 0x114e074833b1089 0x114c014808d0971) (w 0x14f429b808b057e 0xafe1fd83f90c96 0x1a41fcc4671379 0xb6c06588a880d3)) (q (w 0xafc01481b90b2a 0x14f44c4808a87f7 0xcb4248c81b08a7 0xff450144b9857e) (w 0x15fe074814487fb 0xafc254832d1019 0x12a43d245958972 0x1b7625c864b057e))) (q (q (w 0x15fa3bcc0e90285 0xeb22bfc4b90dba 0x290438c89030b12 0x16540e5857f144a) (w 0x12a446585bb0b8a 0xafc196864b0972 0x15fe2b0807e8973 0xfee1fd813b0971)) (q (w 0x12e62ea832d05a9 0x22a2c4c1df05a1 0xd245e845958a7a 0x2240fb84490d06) (w 0xa0a001c2ab0006 0x14dc4d984d30c8e 0x3a43c885d10a66 0x22629e808b08ba)))))))) (q (q (q (q (q (q (q (w 0x249a077c18301dd 0xd4c43a888f04c6 0x17841b982ec83ef 0x24460242638566) (w 0xd4e0488bfc8507 0xec396846b0e4d 0x8601089788077 0x143c2eb8b05054d)) (q (w 0x1cd43d58a7089a7 0x2a4c51b44d389a6 0xd7c2698c048d07 0x134e1b1871b168e) (w 0x274438a4247848e 0x188437c8879126a 0x156458c85eb0e36 0x10f439b864d1456))) (q (q (w 0x2d1c1b187390076 0x1ca41a183590e36 0x2f5c123872d09a6 0xf9c50a403b8e4e) (w 0x188c52389330bda 0x1a9c354888f10f2 0x8a412f85710706 0xc4c2f58731003e)) (q (w 0x7442a787c28453 0x1bcc0a782f6848f 0x2b3c1238a471282 0x53e18982ad1176) (w 0x188c37c88790aa5 0x150434783f70dae 0x1cbc2f58731029e 0x233c045414f845e)))) (q (q (q (w 0x1ab41c1821b04bf 0x17ac1238a470de6 0x13d424d421b8626 0x1be435685ad070a) (w 0xfdc36286230dfa 0x150434783cd079e 0x1cc40a7821b1176 0xc4c39787290bd6)) (q (w 0x53e11782290ace 0x9f61c1827d04bd 0x17b41f383f70d11 0x21e42d68623148e) (w 0x9f435386a9111e 0xc4c2f58731003e 0x1284311427d8ace 0x244c447848f0932))) (q (q (w 0x17ac55681830d4e 0x86c13e42f78626 0x2cd438b845905ee 0x159c114814f0482) (w 0xa0c39787310e36 0xec390813b0e52 0x53e6018343003e 0xdf424182f902cd)) (q (w 0x16942038273143a 0x59420e80610362 0x5ac0c481310dfe 0x1caa098c17f0e42) (w 0x1c5c087816797a6 0x1cb404f87150262 0x122c27a82c902a2 0x24cc13b854f048e))))) (q (q (q (q (w 0x21e41c18385148e 0x188437e86f90d5a 0xa0c189822f029e 0x4ec3948c030e5e) (w 0x1c8430083430e6a 0xee2f5861d0076 0x16345fe8bc7172d 0x181a01dc61d0076)) (q (w 0x1d6c045413192b6 0x301440882a6829f 0x14b439a803b0e72 0x149c5bc852a8077) (w 0x3c1b08a6482a3 0x86e0dc8b448363 0x1ae265806b02dd 0x516454833b0289))) (q (q (w 0xcac18e847d11a1 0x176c0e6889f075a 0x32c1d386a5123a 0x22e419684ba82df) (w 0xdc3c98a8508f2 0x29f409386750372 0x1a941f780cb0206 0xeec0b741cd923a)) (q (w 0x3740b7c6a5039a 0x8a6113808a839b 0x207c16883930a7a 0x906063812b03d2) (w 0x2c120847f1785 0x191443e86328483 0xaa43c6424789ae 0x181c37986a105c2)))) (q (q (q (w 0x20ac1aa84970bd6 0x16543ed87690e9a 0x91c34a832b0612 0x3401185a30b82) (w 0x15cc1d380df0282 0x22c52f81250256 0x90410d81b905b6 0x73406e800d018e)) (q (w 0x1b8410e808a8437 0x87630985330a7a 0x1ddc35b81b90eee 0x1ddc37342418372) (w 0x91e06e821b0482 0x177c4308a0911f9 0x15c15887a284fb 0x19e4035815500b2))) (q (q (w 0x181c37986eb0cf6 0x9f442a85eb06aa 0x219c23984830fc2 0xe341cb814704ba) (w 0xc24194831d13ee 0x5fc096884d0f32 0x1662ec82d480af 0x205c389849700ae)) (q (w 0x23840d1889d036a 0xe0408c801f048e 0x15cc468882f11ce 0x1b9c05b82b70972) (w 0x86c06e81cd0482 0xf142e48ac080af 0x212c2f18a3b0272 0x24009858d0a5e)))))) (q (q (q (q (q (w 0x452035c61d0206 0x18742f183c5012a 0x4b6478884a822b 0x68c0358851022a) (w 0xf143cb406b8206 0x160c2be8b1c822b 0x27dc1cb838d0c62 0x79c31541478026)) (q (w 0x14dc4288b011142 0x16dc2e6881f028e 0x177c00980d508ae 0x1ac42a88130e12) (w 0x207a035c0110206 0x37402b806b022a 0x484025859480d7 0x114c40f40d5903e))) (q (q (w 0x2f0c0258078822b 0x4544fb82cd0412 0x1e5c081801301aa 0x7840454079903e) (w 0x374035807881ab 0x26d2035c057039a 0xdc4c980799396 0x40c094804b0116)) (q (w 0x37402b806b0372 0x16dc2e682d480af 0x2dc15b82d680d7 0x3740b7886c822b) (w 0x78446f405780ae 0x5560258612828f 0x1da20b7c6f910ed 0xad418341a390ee)))) (q (q (q (w 0x79e0da8aa6839b 0x49c01b806b08ad 0x171c16a406b8206 0x117c42842098b66) (w 0x86c4488a708437 0x1174248421b80ae 0x18dc02c424180ae 0x15c2258a7d024a)) (q (w 0x90210dc21b0372 0xadc58442418f62 0xd6c4c186130986 0x8240ec85890e46) (w 0x295410d82d10392 0x86e52980568393 0x19341ce82b50481 0xb440e4821b0372))) (q (q (w 0x18942098a4e8393 0x23b416784451542 0x1e2402b42418582 0x1ef4138824108ba) (w 0x5c04b89f70516 0x15c22581170c6e 0x29f40e4831d0656 0xe8204bc1b9024a)) (q (w 0x10c438282a302ea 0x25e0dc8125012e 0x1dec3928a7d00a9 0x11740a041178372) (w 0x15c0458097022e 0x25c3268a54812f 0xc0c3928154812f 0x11740b941178ef6))))) (q (q (q (q (w 0x25c02b864d022e 0x1b642c589f6822f 0x25c08b81b903c2 0x15a04bc21b0392) (w 0x14f4413405788ba 0x55647c8096822f 0x22c29c853d01d9 0x51a04bc09702aa)) (q (w 0x226458e40ed8096 0x14f410e808b01da 0x25c05b80cb018e 0x12e025808a81db) (w 0x15c04b80ed117d 0x25e2f589d080af 0x1bdc04283ff00ed 0x1340da8231052e))) (q (q (w 0x12bc20b880a81db 0x21e40988ae4828f 0x31440141318d26 0x29d44868bfe82ab) (w 0x152421181030bbe 0x2c742ac85a682eb 0x2d1c1af838f0bfe 0x15245ff843505d6)) (q (w 0x203c343841f0252 0x5d455f8a75150a 0x40c09481b903ce 0x26ac50885490846) (w 0x5d42f38bfe82eb 0x1b6c47f842282eb 0x72451481748393 0x88c04541759422)))) (q (q (q (w 0x1a5c56a8b1c83c3 0x1bc449f41e79452 0x15745f283bd1216 0x79c53a85df04b6) (w 0x19d4514817500ae 0x5d60818127013e 0x40c09481b90259 0x22a0bac1751452)) (q (w 0x170c3e241e79202 0x38210dc4e702a6 0x1e641b3836302e2 0x27d457a87fa81c3) (w 0x17e43cc89e912fa 0x15d42ee80e10c62 0x294c41e40e18c86 0x876237881e82e3))) (q (q (w 0x41439942238e5a 0x13a427187fa8483 0x9c60a28844848f 0x19c2145c01d155d) (w 0xacc4b182ed03f2 0x16c026807c852f 0x40407b826d0ece 0x1ccc14b899f05da)) (q (w 0xacc19a86710c12 0xacc02c86990bc2 0x1d1406186990e06 0x16604c861d05ba) (w 0x43408388d30dc5 0x246c5db82b3114a 0x6540c6819b00b2 0x248c34b405982fe))))))) (q (q (q (q (q (q (w 0x1cac371845d0e52 0xbcc088810d020e 0x52a136c5e106ea 0x8d419a805f11c6) (w 0x1b8c04981cc8297 0x52c3318209047e 0x98c179829703f2 0x1c542f0894d06e6)) (q (w 0xa4c0ec87808127 0x7fc02482ed0d9a 0x62437f89a90126 0xacc13687170306) (w 0x12604c85e102fe 0x14414981d9044d 0x7364a587668127 0x1ccc07b87950306))) (q (q (w 0x12404c86990126 0x89e1288a388413 0xf64150897f166d 0x94602886130dce) (w 0x8241288923044d 0x90439982ed01ee 0x178415980930d9a 0x1e5434c80590132)) (q (w 0xa5c51c40938092 0x4845ad810505ce 0x77c491804f11ea 0x17840bf82b3018e) (w 0x1bb40c487668413 0x3dc05b8124844f 0x1a640bf8209044e 0x60c38142098f2a)))) (q (q (q (w 0x24c10482278322 0x24e02486990132 0x8263b6845d0ed5 0x1d043df8993041d) (w 0x3dc0e642418bc2 0x60c0e6c2410202 0x24c024869902fe 0x73634c81cc8483)) (q (w 0x6c1ca85f11359 0x1c3a128c0f70202 0x4ac1288765023a 0x1d94368426d8e86) (w 0x414136845d0e22 0x62404c80f70202 0x5fc0498241039a 0x226c4a3426d8092))) (q (q (w 0x134366899f05da 0x1b9c061805b0296 0x3dc13687530e26 0x2642f082b30202) (w 0x9040e681890d32 0x5fc02c80490126 0x1d4c5928a38839b 0x10409080c30196)) (q (w 0x1d043df820f006a 0x1240498241039a 0x1262f0817f00b2 0x1cec02cc37505e5) (w 0x1240c781870bc2 0x7361c887708127 0x61c04982b30072 0x2ec3b340398092))))) (q (q (q (q (w 0x1ccc1b981ff03ca 0xbcc4528bcd05e2 0x178415980930072 0x1dba01cc049030e) (w 0x6642f0803900b2 0x198a01cc049030e 0x2d2c1ba8b67052e 0x1662f087530ede)) (q (w 0x76419785b30cd5 0x7e430981350c82 0xa5c4b182ed0cc6 0x24e1ba85e10566) (w 0x1074255845d0be9 0x184c36882450a8e 0x3a09ac3750dda 0x1904122878309ca))) (q (q (w 0x4d404986c909be 0x1784088810d020e 0x61c0c7803900b2 0x5fc02481970332) (w 0x7e4131409386ea 0x11743b580d10a1a 0x1d7c159876d039a 0x3342dc8882826b)) (q (w 0x14c43b441cd80b6 0x1d7c36682450ee6 0x3340a581cd02c6 0x4d408581130ece) (w 0x178404986770ee2 0x61c0c7803900b2 0x24e0bf80490332 0x28e452189230549)))) (q (q (q (w 0x259c32084fd0b0e 0x1cfc2f0823f1402 0x524038410b89be 0x28e4253849d162e) (w 0x26440bd4071846a 0x1c408541358476 0x6c1ba84df026a 0x28e44918a7080e3)) (q (w 0x6c03885470eae 0x1cec088810d020e 0xe402c80930a12 0x1240cc8187031e) (w 0x1c5a01cc17f0702 0x1c52024c18f0306 0x1cb2024c04909f2 0x16648d876f030e))) (q (q (w 0x1c637381950035 0x24e5db8bad0e59 0x2dc00d81830ecd 0x24401c410b818e) (w 0x64402687028073 0x1c0209ac73b0ece 0x60c0c4801b009a 0x29f409580f7026a)) (q (w 0x28e209ac17f024a 0x4a43d98047044e 0x32c08580d71326 0x1c3a06bc17f026a) (w 0x644085c71108ba 0x16c446280cb1472 0xcc01a837105e2 0x228c07e82b3008e)))))) (q (q (q (q (q (w 0x35c03983810132 0x1b40218696808f 0x32c51c81910216 0x228c1e380470242) (w 0x5fc1598073139e 0x10e06b80fd0132 0x7144e0845d0b69 0x46416e80c7016e)) (q (w 0x10e06b804316ae 0x11e02180c316ad 0x2cd417885b10d65 0x35e1598033006a) (w 0x4d606185d90ccd 0x1a5c02180c311f1 0xe41c081350bca 0x117412840398086))) (q (q (w 0x2644a580dd026b 0x4d436f4149820a 0x42c0c48208826b 0x41409a804d023a) (w 0x10c0a680990072 0x5240904039808e 0x30c0bf8039029a 0x6343b340398086)) (q (w 0x40407b894b0dce 0x1d4a021c03901fa 0x25cc07887130322 0x13401185c10e82) (w 0x2640bf80c70242 0x1b9a023c0430072 0x4844d280d70f16 0x2f0a026c0990186)))) (q (q (q (w 0x1d4c0c88713152e 0x5fc0218047009a 0x1c206bc0390702 0x1c4c06b80b714f6) (w 0x1dbc02687530322 0x10c01c838102fe 0x14cc4d1404d808e 0xacc4e787550232)) (q (w 0x30c05b80710186 0x65402380430072 0x10c0bf804d024a 0x1d4c0618124808f) (w 0x10c0238183031a 0xa0c01cc17f0072 0x11a438b4043830e 0x1db2023c0430072))) (q (q (w 0x11c3b5838b08c6 0x10e02180390e2e 0xdc4505810d0409 0x14344b284470b82) (w 0xacc25580d10bee 0x11e2df85b1029a 0x186402d80231691 0x11740cb86b90e1e)) (q (w 0x43401c817f0506 0x1afc1c8404d820e 0x134416872a80e3 0x25743388b3500e2) (w 0xacc45c85c10d66 0x16ec09b85b10072 0x11c2f28a3f0b7e 0xf82026c5e70086))))) (q (q (q (q (w 0x1c608689bf08ba 0x2d0a05bc9c907c1 0x5dc00a815b0832 0x4dc17480350df6) (w 0x35e03685bf0b76 0xbac078c22b1669 0x4c0cb810b01ae 0x2ec03880b70506)) (q (w 0x179c023804d019a 0x10c0a6803902fe 0xe44168282808f 0xdc414b8696809b) (w 0x17dc28682d5038e 0xacc02685db01a2 0x1360238043029a 0x4445e680f105e5))) (q (q (w 0x10e0218047009a 0x11e37f81990e25 0x1360cb819b0e59 0x1b9c0ce89cf16cd) (w 0x2cd433881e512ae 0x1e6415982f30e82 0x2de4698b4a80e3 0x2da038c2b300e2)) (q (w 0x19c43ad40b78566 0x179405b8b6716a2 0xa0c0cc879900e2 0x10c02c804d008e) (w 0x236c33540438072 0x28e403185db0102 0x5e426e84d9162e 0x2cd4086801105fe)))) (q (q (q (w 0x46036836b0026 0xbc44a2824904a5 0x441eb8067006a 0x2cd408680090566) (w 0x3002008c06d0026 0x95c0404047883a 0x1b402380110496 0x24c0bf818f0a12)) (q (w 0x10c0248013166a 0x4601c82830072 0xa0c0c785350ea9 0x273c0088adf0116) (w 0x10c02482b3021a 0x248c00d40118072 0x11e08881071472 0x22e400d813d067d))) (q (q (w 0x28e443789230d66 0xbcc2d885bf0bce 0x180410582b3008e 0xe402480910702) (w 0x6e021818f0022 0x11e3a880e91471 0x11c2f3811105e5 0x10c024801b0eb2)) (q (w 0x1d3a00dc18f0072 0x1b52026c10f08d2 0x28e402385db10de 0xacc0c7801b009a) (w 0x10c04980490702 0xe414180110072 0xf44520881e8023 0x2f9a00dc427157e))))))))) (q (q (q (q (q (q (q (q (w 0x12740dc89950c2e 0x10e04c83ac8073 0x146a023c64115c5 0x184a024c6bb0086) (w 0x1aec02183b31012 0x5e00b8048809b 0x91a024c4d71409 0xf4c240405989b2)) (q (w 0x19e2ee824c80c7 0x1ad2038c5df0b71 0xd9c1464093834e 0x2ee2e883aa816f) (w 0x230a066c5f30fa5 0x190441a40d18566 0x3c60e584c081af 0x2852076c00901d9))) (q (q (w 0x17740a841078a7e 0x4361ae827c8217 0xc82005c00b004d 0x6ac20540278bd6) (w 0x4862ea82ca823b 0x22a09ac60f06ed 0xa5404541378522 0x5260ec808a827b)) (q (w 0x22a0a5c29f0115 0xa2404541518542 0x146028808a82b7 0x22a027c04f0115) (w 0x7e4045416383be 0x5ee0fd808a82ef 0x22a0cbc1fd0115 0x80404541998406)))) (q (q (q (w 0x6760ee808a8337 0x22a0d3c1e30115 0x88404541c783fe 0x76610f808a839b) (w 0x832045c2250115 0x84c0f541dd8426 0x156109805483bf 0x14620f1c53f1431)) (q (w 0x11420f2c5d901aa 0x7ae22585df0092 0x1464289825503bd 0x7ee17a86b683f3) (w 0x24aa0fec19b0a55 0x1af40e888bd0de2 0x14642a7809f0916 0x14ec383843f03d6))) (q (q (w 0x119c21186b90bae 0xebc026846b0dce 0xf641ef83d50762 0x10c30a81e503f6) (w 0x8a2021c6b70766 0x1184368404d823e 0xd02021c6b70086 0x9ac0ee411f85f2)) (q (w 0x7ae2f281fc83bb 0x218c021c0990085 0x7ea011c02303f7 0x17f424441fb809e) (w 0x7fe0a8841a83fb 0x80609e815b047d 0x3cc33e800103ad 0xc2c18786650cc2))))) (q (q (q (q (w 0x7d416282c70d1a 0xaac16f802b05c2 0x145a015c66d0d42 0x10fa079c557076a) (w 0x1df44224203884e 0x20742998537107e 0xed42eb820307a6 0xfc3774205894e)) (q (w 0x8260f58b470792 0xc604280310101 0x1c2c042c4611051 0x23da106c84f0417) (w 0x834434420f8c9a 0x192c0b38057041e 0x2fdc32282390c9a 0x2e4092420d8c9a))) (q (q (w 0x84e0278952841f 0x24e409481010085 0x83e07b820e843f 0x9a44c788eb0115) (w 0x81e10389fd11ae 0x1794103850f16b1 0x87c0258042840f 0x81e0cd82068443)) (q (w 0x3a410587db0a72 0x117429b87691036 0x2c74225858d0c3a 0x3a440d420b8b1a) (w 0x89e0478042844b 0xf9440d8b9d0abe 0x21e43018279092a 0x249c18a869d098e)))) (q (q (q (w 0x244429281ed077e 0x15ac2b4858f0a4e 0x1fe42c681cb0ace 0xd5441485eb1046) (w 0x1a02115c50f0bc6 0xc64073850b061a 0x21e422489270852 0x1bf437c86a10cda)) (q (w 0x27f4287822b1162 0xd5429788210bc6 0x1fe42c6861d0556 0x8ae41485eb1046) (w 0x1d45f1868300d1 0x181c2458a6105d6 0x193a03ac58d0bd6 0x1d341cc839b0366))) (q (q (w 0xc24189831b0fd6 0x69c0e642359052 0x12fc2b780430477 0x1d4375888f0c3e) (w 0x9cc1348567046a 0x143c5ac85270602 0x163430e89fd0336 0x8ac3ed85e71052)) (q (w 0x1d640e858d163a 0x8ae24e84a71439 0xbaa0bac04b02e9 0x1d211ac1c70226) (w 0x14a203ac20b0a6e 0x119c3a742418416 0xfa45ac42478e9a 0x2c7429b89490a1e)))))) (q (q (q (q (q (w 0x1874082858d13fa 0x16345fb852d0bce 0x9fc05886848493 0x8b45ac850b04ba) (w 0x249c21480e703da 0x1aa443a86930892 0xd3c2c6861d0d4e 0x21c24989f08163)) (q (w 0x3c402181d1097e 0x159c5ce80650a86 0x149c1df83c504ba 0x73c30e852b16b2) (w 0x178c2e882dd0a1e 0xc9a116cad11036 0x17442b08543033a 0x94e5f88502849b))) (q (q (w 0x9345ce84d5120a 0x6bc258822d032e 0xb7428781cf0396 0x206a116c5e30ba2) (w 0x220405880df139a 0x8b43a6831110d6 0x14dc2f1850f103e 0x16344fe8b1d0a5e)) (q (w 0x924155834f003e 0x82c03a8241174e 0x1cb2058c2870a5a 0xa4339422d857e) (w 0x90403a80b1045a 0x8b605c80428163 0x1f042838a930886 0x1fac12d8a290a1e)))) (q (q (q (w 0x109c568874d07c6 0x11ac43687270ba6 0x90403a858d0162 0xd5c51b81ce8163) (w 0x178c464850f139a 0x290421385d3163a 0x11b42378069103e 0x1d412080b10232)) (q (w 0xabc16340758b1a 0x11b410e40a18142 0x3ec07a80428163 0x19545d5837881eb) (w 0x17e427680e1020a 0x1c4252881309c2 0x906062888d15a2 0x1fec124caa90f2d))) (q (q (w 0x906213881f0482 0x20f42138249103d 0x15d418b4249905e 0x9243fd807109da) (w 0x20f406285df0482 0x2a82120c82f0e5a 0x31421382410bae 0x2e4c417872d107a)) (q (w 0x874529881f08ce 0x9061a589f2843b 0x92625a83b50881 0x110c0e085c90a29) (w 0x9362ef81708383 0x287c44a85910da5 0xc4442987f10ba6 0x95621383090636))))) (q (q (q (q (w 0x5c212ec8c7105d 0x98e3b7825d111a 0x49c09280510379 0x9a60278aca837b) (w 0x262c11a825512bd 0x27c05c86570196 0x4145428269037a 0x8d61c087530f32)) (q (w 0x109c32b8a290f2d 0x1d4c0c189d284ab 0xb5a134c34b043a 0x9a42ed816309ee) (w 0x6f447380df0696 0x60c11a87e104aa 0xe040b58753103e 0x98c1268a53107a))) (q (q (w 0x134211ac21d1782 0x40c11a83090622 0x5ac12a8381037a 0x2f0440f8a53107a) (w 0x97410e875304c6 0x1fc4070812c837b 0x29e454240e1837a 0x3843398850837b)) (q (w 0x143c0d3892481c3 0x3860708222843b 0x1d8a11ac3bb12f1 0x1aac54f424d8096) (w 0x3843cc88e70d86 0x5d212ac657084e 0x1462004c009084e 0x28a412a417586c2)))) (q (q (q (w 0x14cc425821d012a 0x207c0b884270a7a 0x38442a807510a2 0x32c09340758ede) (w 0x18c02c425580ea 0x178c10e81091086 0x14dc29988511096 0x1e6440f82550a7a)) (q (w 0x1a9212ac25d02e2 0x87442542638776 0x119c29e8533105e 0x5c412a88e7103e) (w 0x87e4ac821e84ab 0xb42134c401150d 0x762063c0c702c6 0x18820b1c1ed03a2))) (q (q (w 0x109c0de426b91ba 0x95612a8222837b 0x7ea010c0250041 0x35416b40258336) (w 0x1e5a136c5db056e 0x2a8403a80591476 0x9b447384270f32 0x2f0412a804f0dce)) (q (w 0x207c237872d0cae 0x1e402540598bae 0x16412a8037006a 0x5c412e80378446) (w 0x8a45bf81e080b3 0xbc41d4808a80eb 0x5dc11f407985d6 0x1e1436682b905d6))))))) (q (q (q (q (q (q (w 0x88e06a88fa82e3 0x27621584870139 0x3b212ac19b0115 0x66c46b405d80ba) (w 0x1e603c81e081db 0x97617682670399 0xca44fb817701a1 0x34009801681a3)) (q (w 0x8fc0a48228801b 0x16a2009c17b006a 0x2da00bc57b0f3a 0x2ec460403590ca) (w 0x15ba05bc555173e 0x7ec021898704d2 0x2da0a4c04b009e 0x65c5b040b78a9a))) (q (q (w 0x13842bf888883f7 0x3360e180cd0a0e 0x3c00a80190085 0x66256849f002b) (w 0x144c562843703b5 0x21fc17e85c30402 0x1554300800d1182 0x13543ff41c38ba2)) (q (w 0x1f241f68afa83b7 0x10240468501001e 0xa7401480f1115e 0x19c00c89850b6e) (w 0x135c300800d0bbe 0x4d44db8ac4801f 0x36300800d01aa 0xa6207802d03bd)))) (q (q (q (w 0xb62aa80910875 0x19e2ac813d0b55 0x1ff209ac41103a5 0x74e2ef84d7122e) (w 0x15d4494893d04c9 0x4341b4805c83bf 0x3c403f84210712 0x72c32f836f07d6)) (q (w 0x6e41d1405d89ae 0xe44558014821b 0x2d4c46682f90682 0x6e404c831f021a) (w 0x14a01cc14b00ae 0x4c0e6405382f6 0x25f420880148027 0x15d43c7814b13ea))) (q (q (w 0x99646680148397 0x1414208849d0029 0x9a60dc85e9119a 0x184430b899b0029) (w 0x84c11041a98352 0x992107c1b9041e 0x52110c99b0ca6 0x52132c61709ba)) (q (w 0x6e44cd899d028e 0x6742ac87c2828f 0x9e60ce851484e7 0x12c13ec04f0085) (w 0xa2643680e0850f 0x1eca146c2bb050d 0x1142089c1c70226 0x18d42e28add1492))))) (q (q (q (q (w 0x8a2148c5df0c66 0x8a2149c15100a2 0xb640ad801304fa 0x176408a80c312e6) (w 0x186c40d401381aa 0x70c509801884fb 0xa2458e86410aba 0xa5e45482958bbe)) (q (w 0x4d40d789e70029 0xa7626b864100e2 0x26341a181911275 0xa74148870d0e9a) (w 0xaac23487270e7a 0x35a148c4d70c82 0x119c14887db0466 0x180404c8289163a))) (q (q (w 0x35e45482970626 0x105c02383ef03c9 0x4d40e980150b92 0x35c58e864100e2) (w 0xa54300828909ae 0x2612023c8a900d2 0x11c13e40d78032 0x135c3e54047974a)) (q (w 0x11c1448b1d0132 0x4d60d68914808f 0x270a023c0471151 0x1194070423388ba) (w 0x56e0ad822884fb 0x1060f0804100e9 0x149c29583c504e9 0x9403c427592fe)))) (q (q (q (w 0x143c180819b020a 0x26ec01f80788523 0x177428788d70216 0x16dc0ba410b8336) (w 0x3a0bac9e51026 0x9dc03e400f8c7a 0x1a9c38684fb00b6 0x91c43a817f0312)) (q (w 0x9d444084490d8e 0x37c07f8769100e 0x143c0d3815302ea 0x10bc14380470bba) (w 0x20a418987db0556 0x4ec23380f1001e 0x3e14484d7008e 0x3c02dc4670fd5))) (q (q (w 0xa44034400f9152 0x23dc00780470bba 0x80412a400f88ba 0x2c4c07b836d050e) (w 0x15d40cd887b0f4e 0x54c20b801480fb 0x135c54c85c303be 0x22a409dc78f0c82)) (q (w 0x3c13e809902a7 0x86c00a400f808e 0x5d62ba8643100a 0x1a432281cb00b9) (w 0x11c007827d1152 0xfc436782d0801f 0x176428a8519169e 0xb5a02ec50f01aa)))))) (q (q (q (q (q (w 0x7ec5a7823f056a 0x143c4d880d50bb2 0x86e2ee81cb8132 0x18e212ac2b505a5) (w 0xa262ee81fb0b86 0x190c2ba897d02e9 0x1ac406b41758296 0x135c2ee863d0baa)) (q (w 0x35c02e804681af 0x9f400780470132 0x3c06e813e81af 0x11c10d80d708ba) (w 0x35e0b9800f801e 0x20ba09fc19b142d 0x35a007c00f10da 0x11c04c800f02a6))) (q (q (w 0x28f2023c539001f 0x45c00740d78356 0x173c11f4047808e 0x54e3e68b4e822f) (w 0x6820b9c2b51285 0x4ec4da41a181fe 0x11c00780990357 0x1174007853d103a)) (q (w 0x285c19881dc808f 0x11e023827c83bb 0x246210dc30d0d95 0xc4c054427d8626) (w 0xd241a2866d0d42 0x85618982148153 0x19043c7874b0029 0x50400742958aea)))) (q (q (q (w 0x1ac268400f808e 0x11e48e80cb0c1a 0x18ec035c4a30029 0xa5e2ef8977102a) (w 0x10c0b080210255 0x9b41f784bb09a2 0x24740658071157e 0x176c21385df0d4a)) (q (w 0x84023891e8043 0xdc236846b0e4e 0x114455f83cb0806 0x862ef800f084e) (w 0x4ba023c46b025d 0x87401b846b01e2 0xde236803680e3 0x1c600780711639))) (q (q (w 0x81410e822700fd 0x112c03889171192 0x2640078b1d084e 0x37c0c686c680e3) (w 0x4be03081fe80ff 0x1fe3b4880700fd 0x2ffc5d2846b08aa 0xa5c2ae84270bbe)) (q (w 0x264007812d00e2 0x12142368c0482c3 0x175c2ac819d0a2a 0x177c510800f025a) (w 0x840b0809900e2 0x11e023812c8043 0x860078021111a 0x1c414b846b1051))))) (q (q (q (q (w 0x1f6a096c099001e 0x177c235845500fe 0x1fe096800f084e 0x1fc096c46b0fd5) (w 0x384010807102ea 0x259c139823e80ff 0x15d42ef807f0512 0x264007802100e2)) (q (w 0x26c40cb811680ff 0x176c04c8a170a1e 0x109c2ef802100fe 0x9e2010c00f00e2) (w 0x2064023407f8ab2 0x1c409f8021001e 0x80400b40218042 0x74c2bd862f0bf6))) (q (q (w 0x5c04c813a802f 0x177c03880210c82 0x5e04c800f084e 0x852010c5d70469) (w 0x14f400b40478152 0x86064802080e3 0x115455f80f90086 0x109c2ef80710e4e)) (q (w 0x1c60078037001e 0x27f2054c0911369 0x26403880170356 0x174c2598a50802f) (w 0x18fc0664071801e 0x10a066c09912ee 0x284409581178192 0x5c26b80368257)))) (q (q (q (w 0x18c5ff4037801e 0x135c23580e08277 0x14409540e1802e 0x19a2095c17f0316) (w 0x143c3128519033a 0x2640078b3d0bae 0x26403e854a827f 0x3c2ab853a80fb)) (q (w 0x5c27384e1002a 0xdb4100897c82c3 0x172c453862d0c52 0x139c270801502c2) (w 0x58604c81c7002e 0x176c21380cb1541 0x12d40628a9e8317 0x6ae5688828831b))) (q (q (w 0x3c21380711051 0x5c27384e1002a 0x27c120407181c2 0xc4c2eb8bf71542) (w 0x3c3f58b1d027e 0x3c2138071002a 0x38400b84e709c2 0x38400b861d09d6)) (q (w 0x10c0b0813a80e3 0x69c04f80b90482 0x109c2eb80f31542 0x5407087eb0626) (w 0x3c00b84e709c2 0x38400b861d09d6 0x1c44bb88290e4e 0x139c2708015001e)))))))) (q (q (q (q (q (q (q (w 0x20a2038c0e1002e 0x138400a800f019a 0x336070801709ce 0x175c10e822d1541) (w 0x54213852f1042 0x138400480e1104e 0x1c9c007801709ce 0x22a09dc07101c2)) (q (w 0x6f410880f9050e 0x2418f803500fa 0x190c30085df001e 0x301404c81750296) (w 0x1c4066813b02ea 0x18e03189b4806b 0x138400a800f13fa 0x1d1a038c01709ce))) (q (q (w 0x1c401a407d8626 0x6140c6874c806b 0x384213861d09d6 0x5c27384e1002a) (w 0x38401a8727001e 0xd40c58726806b 0x139c2708015001e 0x207c01b80e1002e)) (q (w 0x5e00b84d701c2 0x1c5a01ac1d70141 0x178c14840378222 0x2f943f3873900e3) (w 0x1c43b8408b802e 0x1c63b485330ec2 0x79c18080230399 0x8e0cd850f0296)))) (q (q (q (w 0x2862f382911639 0xda066c2ad09dd 0x4c437c4037820a 0x4460d381d881c3) (w 0x88209dc3dd0709 0x22144a7864702be 0x57e44788b0827f 0x4ba0b0c9bb00a9)) (q (w 0x76c00a412f80a2 0x5d6323859d011a 0x178c497821d0085 0x13542c04185884e) (w 0x2c3c11d418d899e 0x218c29383bf0086 0x143c0cd81eb0602 0x84c11641bd8bce))) (q (q (w 0x193411041d38012 0x51e326814683af 0x27da0edc099047d 0x26437441e78132) (w 0x7fe04c839483d7 0x292a10ac09907b1 0x26451d42278132 0x8d604c86c2845b)) (q (w 0x1eb211dc0991549 0x2640f7423f8132 0x42604c810883df 0x99a047c099011d) (w 0x26414742418132 0x47604c811c84cf 0x552060c0990181 0x26412841558132))))) (q (q (q (q (w 0x6e04c801a84a3 0x822009c0990025 0x26410042098132 0x77e04c81de8403) (w 0x34205bc099016d 0x26412e40d18132 0x26604c817084bb 0x5c6254818d02e9)) (q (w 0x12c409f86470385 0x5d605c8286827f 0x9e607f8365074e 0xaac05180ad000d) (w 0x2be40d38518800f 0x15bc02185b70b92 0x179c26a83c1101e 0x2d414340a3820a))) (q (q (w 0x392056c129024a 0x135412940b5898a 0xb82072c5e3077e 0x1bcc3508b7b01d6) (w 0xc4c1a582ab1266 0x634253801481d7 0xd5405a41a789aa 0x854081880e816b)) (q (w 0x266430880d8842b 0x206206cc1a50cde 0xc442164253834e 0x25c37889748513) (w 0x7343d78228812f 0x8c42c28208851f 0x17940cd8b590a4e 0x95c19e42098a1e)))) (q (q (q (w 0x1e7c4b789690bfa 0x24cc11e86048463 0xa3403c42578bd6 0x66e2f2819b05e2) (w 0x1b405cc0b9022d 0x45e20a8a9c80db 0x93612680b90249 0x14459b806d0249)) (q (w 0x87a036c1a502a2 0xa360d28b5702ea 0x1da07bc0f7050d 0x92c02f869b0062) (w 0xc60b4816511de 0x110a02fc1830509 0x474221407782ae 0x2c2eb8251017a))) (q (q (w 0x10cc0d7814d07b6 0x22c208ec0c50be2 0xe1a0b2c383116a 0x4dc2b241698322) (w 0x182209bc2290a2a 0x946122857b127a 0x2acc18985eb01c1 0xa5e235805881c3)) (q (w 0x82214ec4291049 0x26cc42e41bd837a 0xa7e2f189d88413 0x73c5fc83fd0029) (w 0x2732150c5d10a1e 0x179c5128a4103de 0xa8e2378bd883df 0xa9642f8017107d)))))) (q (q (q (q (q (w 0x61626c879b0309 0x2ee32380bb0385 0x86a0e1c4cf0029 0x215210dc5ef047a) (w 0xc211ec83d002e 0x6cc110403180c2 0xc140fe41b38c9a 0x80c0c681db0c4a)) (q (w 0x109c11582730bae 0x143c0fd83f9052e 0x1cac2f182a3012a 0x8fa0fec46f0e5e) (w 0x15540fd853b0946 0x174c2f180950a1e 0x2bc2101c649016e 0x7f2115c30f0486))) (q (q (w 0x167a0fec53308c2 0x64014423f812a 0x14742aa85d10f0e 0xa632380950a1e) (w 0x772035c4b300d5 0x1df420884c904a2 0x14f40fe41dd8c82 0xd3414e892c83fb)) (q (w 0x1fac01187da8487 0x1fac15f881e8047 0x143c0e7862484a3 0x7bc2e98a250bc6) (w 0x20a403484271192 0x7f423680591042 0x1a623181fd103a 0x73e40e845d1035)))) (q (q (q (w 0x7be3f583fb103d 0x16441381711035 0x1a429781fd08da 0x1d3409f8826852f) (w 0xa5e2348296827f 0xa5c12c846304e1 0x1a6034846d0a5e 0x20aa112c2251039)) (q (w 0x7f44144259802e 0x96440e406980d2 0x20ea14bc1fd04b3 0x8c410429d801e) (w 0x6143b44023903a 0x164410881d1036 0x6160fe846908da 0x1fac40d81b30e99))) (q (q (w 0x1da432681a88367 0x11a40d4c7eb1036 0x14bc4138059103a 0x61623681fd030a) (w 0xa8e3f580450fb5 0x118c0c242a7903e 0x1abc0008034830b 0x1a2c0df867f0b5e)) (q (w 0x11a417d821b0d1e 0x1a4c43c86fd0aa2 0x1a7435084c70996 0xd5455d887301c6) (w 0x1f6a000c5eb0556 0x187441087eb037a 0x11b403480010b1a 0x60fe87f9030a))))) (q (q (q (q (w 0x11a402c81b31039 0x209c011835501c6 0x11b403481fd0002 0x11a40d94001830a) (w 0x2074151835501c6 0x14bc02c8023904e 0x11b403481fd0002 0x7f44118297030a)) (q (w 0x132c12b400188c6 0x14fc09d8879098e 0xdec013834f0d52 0x29c0558313030e) (w 0x241400a40358bd6 0xf0c0cf8231076e 0x206c26c81090bc6 0x207441087690e9a))) (q (q (w 0x962071c09f03fa 0x7f43fc80e3006a 0xe0423680690c02 0x29c05584630002) (w 0x194420880da81c7 0x12ac21385050886 0x206c26c8ac9033e 0xd440e87690e9a)) (q (w 0x11b403486010c3a 0x29c04f80010702 0x2ac3fc80e30a3e 0x7f412c81fd08c6) (w 0x29e236805908c6 0x11a443c87f904ad 0x1aa429f84c70996 0xc4c1bd80270772)))) (q (q (q (w 0x151420e8b6e8157 0x12ac28287db0ca2 0x2b240cf84d9021e 0x20743b4874d1036) (w 0xc4c1c086010156 0x78a06dc4690c3a 0x223c349887903aa 0x1aa41f380cd098e)) (q (w 0xd3c1dc89130d4e 0x17ac189837b004e 0x43c3ed4027831e 0x9c40e87691036) (w 0x1fe406d818f0a8a 0x11a4189846d03fa 0x1a40008463014e 0x118c12c846d00b2))) (q (q (w 0x2b8412b400183fa 0x22c435485ed07ee 0x4c407086f30dfa 0x10cc2f58047069a) (w 0x9c05540478626 0x1f6c0878769006a 0x1fe427885d7008e 0x9e40e84271046)) (q (w 0xd621981a913f9 0x207401a85390045 0x7f40348001004e 0x118c05881fd096e) (w 0x623181fd04b2 0x1a4c43c81d5020d 0xf9c24684390996 0x2504489813b0d52))))))) (q (q (q (q (q (w 0x8e1a785eb15ae 0x60fe80010e4d 0x100c0cd81010791 0x179412f80ed0522) (w 0x119c41040278002 0x179c47482531062 0x9c425883f020a 0x51442340278002)) (q (w 0x54459b403580b2 0x10a418c8680808f 0x1be4350866d10f2 0x8d425f88710dfa) (w 0xa1c027808701f2 0xaac0008119003e 0x6240f840698bd6 0x12fc38685a104ee))) (q (q (w 0x6dc20b855b086e 0x23400c8015073e 0x1c72043c0010c8e 0x8ac49684290006) (w 0x1bac35686a103ee 0x1f0c2a78a8b0de6 0x8bc16182c503a2 0x46400f834d0626)) (q (w 0x29e2f582ab0002 0x5545a9811f0219 0x2ae000814b0c9a 0x1044066c1df1531) (w 0x1df432082050092 0x2ac3f780a71092 0x22a442085d704e6 0x211413887df006a)))) (q (q (q (w 0xa6201ac02700b2 0x28a405c804312e2 0x874139842703b6 0x143c0fd80950bae) (w 0x119c3ed40498bc6 0x2d4c1bf810c81b7 0x38611d814b0c9a 0x48a06dc0db0fb9)) (q (w 0x3fc0d2879b050e 0x12c03440e38002 0x1a61a683130002 0x5a40c480b30979) (w 0x464419876b0e1e 0x3ac3b440b38002 0x2cc2338439014a 0x38c13a8069008e))) (q (q (w 0x8bc1628921013e 0x46400f8313069a 0x1a615580010bc6 0x384034805b0fd9) (w 0x400b85e303f6 0x964233883a80b7 0x25402480db00b6 0x16e00b850f0002)) (q (w 0x87407884cf034d 0x1a4233883680d3 0x402d80b3904e 0x16e013803500b2) (w 0x2ec41484671071 0x405980010092 0xd601a805b00b2 0x8ac21480031645))))) (q (q (w 0x4c416286a90d3a 0x7c1a68313045e 0x17ac15580010232 0x1fcc0dc81d68007) (w 0x215c2eb84270006 0x119c41840038002 0xe41080030093 0xc42e81710091)) (q (w 0x20fc42d87e31042 0x9c01a884b054a 0x164c1a882428007 0x22b443a888f04f6) (w 0x2bc188869104fe 0x3582ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,4132530092455261282344),(2,2576175535806559587752570792615984),(3,421964425521710937570785373972794387374086),(4,7933059324528877953064),(5,544759511011577729990475849861),(6,633901773564531379452405776424),(7,2089172),(8,100609676443681),(9,1085453832127152168),(10,14631420108),(11,2089175),(12,139103322218702),(13,626472017007631478547913900104),(15,548888),(16,118211795427461),(17,21104030011610256850005907630073315359),(18,69823399006939383589814312),(19,6751967750922017611816),(20,76473450461724046713593897),(21,39553070139973708443460824226875583832570214989848),(22,76473450493252542641373236),(24,2810193378061855516080963661631723765637455925),(25,104465886683271),(26,21103786607844871194245891190444851229),(27,968374535332282392),(28,42540468503560864991337578439998906408),(29,860288144343277592),(32,8486398590298805567528),(33,9798992004),(34,1013416031312281672),(35,72846082355745044185546792),(37,84121834545192),(38,6493992592805605842984),(39,84121834528808),(40,84122371432488),(41,52896666505286962776145960),(42,648593671881523241),(43,12953264180),(44,1835104),(46,9298240004068003446824),(47,38388006850631809420746781),(49,1085487371259584553),(50,8301958157964865118341),(51,1153054009718054952),(52,72544072586067932249006120),(53,139103053717710),(54,596755108871935747256183037992),(56,7932811604552495464478),(57,8301967165713808564359),(58,8486322019207656554536),(59,9003002017000097153172),(60,9076622334266440745000),(61,15033081928),(62,864776898751209525),(63,1099010815397568552),(65,38388006954214600514904086),(66,16912449623),(67,344405802881437282918490396258014721384479),(68,1139534415144869961),(69,968343192741412888),(70,1153060607929049303),(71,1040451924875976851),(72,15503646772),(73,1013430876330254481),(74,132506655056079),(75,4686035991408583024669),(76,1148518521837371432),(77,1491011),(78,42208100642531451327933982405200871571),(80,1080982120351080488),(81,8302003220900918534184),(83,38385778846009576457416423142442049576),(84,12281348137),(85,5111771407705474838396270216126504),(86,720662262310944808),(88,1835033),(90,314466089824173472353328816150),(91,9445872508951670194369),(92,117108257235078),(94,1099002018432000147),(95,117107988783156),(96,923324245542609030),(97,86321931657268),(99,846760851511083048),(101,117108257234996),(102,77380661380308377943130320),(103,120960574529669),(104,9076667382909312073768),(105,14295277620),(106,11073388584),(107,66498484090637877402304657),(108,77379738971039950930436249),(110,117658012532788),(114,69823805024497028424130720),(116,16980287575),(117,21104029962086912844008999152672563218),(118,127006882062376),(119,3210026233041367851037),(121,132505447014564),(122,87421443301508),(123,824242854582886440),(132,1040453574142976132),(133,1148544912935280680),(136,792724803010207784),(137,968374534258720808),(138,1098968479300739124),(139,4888573283318027548572236979077265),(142,557139516457745249448200708241),(144,626472017524212373508851015732),(149,4361245475000170661199032611045409),(150,12885696576),(151,72845344517513891003113512),(152,8458368983844965922367143781261365),(154,869281050014056581),(155,5111771407403280236448363159027752),(156,1040449725516660871),(157,38387896201692564689485856),(158,132503030833192),(159,76472860093793961966370844),(160,14227767337),(161,14362001449),(162,1139543211977130070),(163,8892344071654615523481),(164,8486470648441861120040),(165,132504104607784),(167,103366374359080),(168,132503030603816),(169,9002965974456363819060),(170,1099002018432000153),(171,117112150016204),(172,131955757334601),(173,1085463728470687784),(175,1860056473481887806),(176,74357461319954437875204137),(177,792708303892570149),(178,38388006954214600984723504),(179,14362542104),(180,314474552821352054828417916945),(182,26296534923593984560586772),(183,15348263095205009743903),(184,1139543211977138389),(185,74357940935341591244529716),(186,959350843269783592),(187,100617059360808),(189,96218475716648),(192,15032975385),(197,968391031631585332),(198,1013432526470570197),(201,1753185),(203,127005338427432),(204,127004801294376),(205,1040432129505411112),(206,11611185192),(208,7932816108158431928453),(209,115458245516350257065689143),(213,7933059304737668563016),(216,1085487370789486725),(224,343045172178500473981275822356475208171573),(225,1013432526134952140),(226,689132665597231156),(227,100616522227752),(228,7932789082711437377590),(229,9076883578783116197928),(230,96768164659240),(231,14363033672),(233,68010010412647419955290152),(236,792724804889280552),(237,12483674284),(238,9408924972110761869353),(240,91270472073256),(242,124257967702056),(243,106115557081140),(244,11074052148),(245,139100905914420),(247,139094663954496),(249,4686022490505305563183),(252,9003029029247045247017),(253,9076883578784056729640),(255,887309742174822532),(256,132503634845736),(257,9335137995815252402216),(259,9372026980362976944168),(260,126458199507046),(261,711638567696916533),(262,9482639881463565566110),(263,8301994206005082398760),(264,1035927981531652230),(265,8301994206003068969000),(266,74356870952121120821756036),(267,2576175533993207837387167369699352),(270,127007888285736),(271,959367336682528904),(272,9445818456958974992544),(273,100615246479400),(274,139102582898760),(275,604182749107877741626920566935),(276,96768030212136),(278,1040453574142902404),(281,14227923031),(283,138546787024920),(284,1753113),(285,1040455223410417817),(286,123153758814294),(287,9335137995815453909205),(288,12819341489),(290,1148550411231813822),(291,14228357148),(292,117111746961556),(294,527410819413735861554096963614),(295,7268737825104515448904),(296,1139463487115231285),(297,8302016736099860668569),(298,1098981675722113076),(300,8456421448),(301,139103657697473),(302,74355911599816155940028456),(303,130857387352104),(304,10200883224),(305,968391028141760564),(306,77379554494589265062920351),(307,132503634845841),(308,77380144799411771429888153),(309,38387896273750158727315488),(310,959348094355800104),(311,76775866424604137023455430),(313,1085494518084902952),(314,74357461319993475168714895),(316,7933059324529280753704),(318,37783433282878050243330084),(321,100615514914840),(322,38388006850631809420754975),(323,84122438541352),(324,96718751479049957876867101),(325,25388807397082652425232390),(326,8301994200505913647144),(327,8486322025807276703784),(328,9076838533988804141096),(329,1085457680418611240),(330,1148550411634614478),(333,38388006841624609830600733),(334,14228111444),(335,135804115271734),(336,626472017339717908974699724853),(338,126452293746774),(339,504455939655991350),(345,12282388532),(346,12550823988),(350,38388006967725399397015572),(352,1013430326977044532),(360,103365100077108),(363,1098976176620339252),(369,38388006873149807222194205),(370,19647332212727234408218646),(384,1040455773166428295),(401,103916399468596),(402,139100906020916),(409,139649050722388),(411,1153060604707446836),(412,5152281742740121750094793346826382),(419,117109934825524),(425,1080964526083833880),(427,8302016735000147902536),(432,119860593467525),(453,1013428127953821748),(466,1153060609002537147),(478,15436316700),(497,4685909879623765975069),(506,1040449725718257799),(510,1108012517094465743),(514,15436669071),(518,79172421296209),(530,1013427028240867476),(541,596759038729724015453832396852),(551,14966907031),(556,4686035998006323879967),(557,37782141889190203077427231),(570,314474553042879622396837797929),(571,1153060609002791125),(573,1099010815733375172),(603,14227669017),(614,2150173131189928875084353894891550),(630,1098998719897116820),(633,38388006895667805359087654),(648,74357424422001724364054665),(654,139104396042404),(657,74357940782199408342237236),(660,14362222678),(669,1062973771504853198),(674,38385793119740276307656724),(677,8486470664936548933766),(686,16913318012),(689,519972560685190730473846523740230540312606),(697,138548733771828),(715,1108003719121936531),(716,1135012671898640540),(736,135800693096500),(748,2007092),(756,9445746397715199697049),(760,1013427027301343385),(772,140200551833772),(778,80273342496809),(779,9445746396066267529375),(786,119861063303365),(812,11437553313091718209561),(813,1553778156534546436),(814,8302021238599640678559),(823,1013428126947205273),(841,3416373),(847,959382182505422900),(849,14499618272979467206722),(850,968391031027605556),(871,1135039063399170237),(879,824242854582845526),(882,117110606028852),(890,3137845),(901,4686035992508094652447),(932,1108007568822427783),(942,9371914347487110922366),(954,16913399932),(956,139102583955497),(957,1013416029299310728),(959,38388006850631808145678353),(976,1736791),(980,116009483796532),(992,1040455773166649551),(993,129757875970212),(995,15436791894),(998,124807187562548),(1000,124805576818740),(1018,16107700288),(1031,1108003719927685270),(1057,1108005919286091926),(1063,16107421726),(1068,1139532208202645532),(1076,17047617662),(1078,1736801),(1082,3383607),(1088,19647258425752038611853334),(1090,1139534415213011092),(1091,11437373174605322559519),(1095,3383679),(1097,1013410532143865992),(1099,990909030103982132),(1108,1753300),(1109,9445881516150522241184),(1111,9076811512392851906713),(1112,1720444885033402430),(1113,17046683735),(1115,19647258425753688349073437),(1126,9445818456958840709280),(1130,8301994186211859808392),(1132,7822284264151601283133),(1138,8892344070555909496992),(1140,1108009218089869462),(1142,959364588171894836),(1145,959367336950964276),(1153,120960574447668),(1154,1040445326731427912),(1155,38385793119740276106379296),(1156,4612235504314862706717),(1157,14020097521897922011165),(1159,314474552304843223513463930918),(1160,1108016365720846471),(1161,38388006873149807557607455),(1162,720662262310830213),(1166,990910129816936500),(1168,1387141674270367780),(1170,124259109470341),(1176,1013431426489106504),(1179,8117414155483744403489),(1184,37783433354935644885319712),(1189,100615582687284),(1190,5608481308422950846488),(1194,314473646274561299195126587417),(1200,120960574496901),(1206,19647332235247982129479712),(1208,123709353992340),(1216,135803914453044),(1232,132506319167540),(1233,671075930386694168),(1235,126458065199188),(1239,981897982156128310),(1240,132506654711860),(1242,1884201),(1244,12214255657),(1245,1108012517093875847),(1251,14227767321),(1257,19647332212729982784610326),(1258,38388006873161902521286687),(1264,8302025743298712567953),(1265,12885426217),(1269,968374535937269896),(1276,1134992872836702269),(1278,1966121),(1293,139102583955528),(1297,9076811514592210657427),(1300,1040449725516685447),(1311,126458200227942),(1313,7674638256168252850309),(1321,1835095),(1332,124259109249157),(1360,1098995421161300116),(1366,11806208975238309601309),(1378,139104396001444),(1384,1139528917520195737),(1392,11806208975238779346969),(1397,38388006873149807557795872),(1422,1966310),(1435,72846082459332233862955144),(1447,1099002568120762517),(1456,9076883578784056729766),(1473,824242854582845512),(1476,1139543211977179300),(1478,117661570228367),(1486,119860593524808),(1489,12885745728),(1490,15436611648),(1506,124807321936022),(1508,15435964488),(1513,1245271),(1516,16107372568),(1519,139104060498084),(1522,17047535742),(1529,12214657078),(1531,16107618358),(1533,1966183),(1535,15436529718),(1536,16107405340),(1537,10201391128),(1538,15436283928),(1539,8302034753246813429905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2604076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3aa024c5290005 0x7c15e8439014a 0x2b202dc0010232 0x140c072826f089e) (w 0x16c41482a110b2 0x30040d7823b109e 0x21a42f1850f006a 0x206c5fb8823002e)) (q (w 0x42c6881f00d2 0x4d402140358a6e 0x2b407c8103050e 0x6e404b8c0100b7) (w 0xd40f787eb0eea 0x2fdc40f80691036 0x9c024801710d2 0x400185370b1a))) (q (q (w 0xe001858d163a 0x2b436f804f1229 0x1d7409240278002 0xd60dc81d30426) (w 0x12620884db0199 0x66a02dc05b0001 0x9a2034c00103fe 0x6e432688e504ca)) (q (w 0xe63228038812f 0x15dc23d8157044d 0x97c076819b00d2 0x1a6000821d0bae) (w 0x208a052c4610fb5 0x214056c0a708c2 0x3a402c8069014a 0x2b43ba40698006)))) (q (q (q (w 0x112c034820717ee 0x1a630e800301d2 0x9cc05584610fd5 0xc02c85d701d2) (w 0x1184413408580d2 0x932059c003015b 0x82c0b581a501ea 0x87403480850166)) (q (w 0x1a6000800300b2 0x12632080490529 0x42c10340859166 0x1a40428bf70167) (w 0x2ee001844b00b2 0x5f2056c0850159 0x14ac2828b8d0c4e 0x1cc0cc89111262))) (q (q (w 0x17740d280c50172 0x694415812509be 0x1a429b80ac819b 0x332056c00300b2) (w 0x7440e040cd81ea 0x27c34984ab1242 0x5b434e874d02fe 0x1da444380ef08b6)) (q (w 0x112c18980ad019a 0x8742eb80e90a1e 0x16403480850702 0x1dd405d80030002) (w 0xc02c80e9010a 0x2ac3fb408580d2 0x1262eb82730092 0x409281750251))))) (q (q (q (q (w 0x66401f852a8157 0x40dc87f4807f 0x2ee02487f4815b 0xfc0f085dd0665) (w 0xfe05c811b0332 0x177426d83fd0bd1 0x110c24e801510d2 0x25c43bd82870856)) (q (w 0x2ac07a820d007e 0x12405980ad0176 0x175c10e8069010a 0x16422e844b01d2) (w 0x1e8428780030002 0x1184410403f8006 0x49a01fc003007e 0x2e4012c105004a))) (q (q (w 0x2a844d7404987ea 0xa440e480b9011e 0x109c14f87c11452 0x175c10e850f0326) (w 0x1a628f803f0002 0x147c042c45f007d 0x2b42358258815b 0xb12059c51f007e)) (q (w 0x408c82c30516 0x2e403584428177 0x29c51487c11052 0x11ac0c98823084e) (w 0xfc00085d70a1e 0x1a605980690a3e 0x1a9c0178875000d 0xa244e989070a8a)))) (q (q (q (w 0x7c0ca831107c6 0xd3415580010232 0x147c096803e800f 0x6b402d402f80d2) (w 0x11ac0c9874d00b7 0x147c01f80a78002 0x9e40d140cd805e 0x1bac2358193111e)) (q (w 0x147c01f80cd1216 0x36e000802f0166 0x20a2070c193007d 0xfc070846b0406) (w 0x38e01780db0a3e 0x1032070c51f01c1 0x37c12780b5036a 0x1ac482880f0b2e))) (q (q (w 0x174c22284430916 0x11ac4148769104e 0x178c13c80b90256 0x38c07084270012) (w 0x2b4059851f007e 0x534000802f01b6 0x1243ea402f819a 0x11ac3ed40498fde)) (q (w 0x38400480b9004a 0xbc024851f007e 0x260008069015a 0x2428f886d007d) (w 0x23344558b9c8013 0x9632081a50c2e 0x17c427688ab0c49 0x5b43a6817f013e)))))) (q (q (q (q (q (w 0x943b480ef08b6 0xc4c58e85d70c82 0x11843f5882b1052 0x24000819300b2) (w 0xe45f2402581d2 0x1640048001163a 0xb7407480250326 0xa942998258804b)) (q (w 0x960048025005f 0x410f80f70155 0x2645e2807e8073 0x91449889611706) (w 0x104403b40498bae 0x19c079804d09fe 0x124304819d027a 0x2f942eb86410072))) (q (q (w 0x16458e8bff0a66 0x24000808508be 0x240174025804a 0x3d40914025804a) (w 0x12ac05e80cf050e 0x40d285d7018a 0x1bc1088110805f 0x11c0a880f501f6)) (q (w 0x5a4386805100da 0x208c3b4802f0e9a 0x43858b1d0a66 0x2ffc01f8ba30012) (w 0x94004845f00b2 0x11e07480090aba 0x2fcc38585330ed1 0x6e410980ab01ea)))) (q (q (q (w 0x9422f803f00b2 0x242ae8001008e 0xa143b4404781d2 0x6bc03e8ba50a66) (w 0x164146803902fe 0x94004808508be 0x294a012c001008e 0x40238025041e)) (q (w 0x9600480e90aba 0x9401cc0090f8d 0x117c119803e804b 0x58c4874025804a) (w 0xc4c15585eb04fa 0x960128038807f 0xef201cc08d01b1 0x24000886d0356))) (q (q (w 0x112c0038533004a 0x2b444364047804a 0x11c42e87550093 0x112c0048001000e) (w 0x4fc40f4047804a 0xc29785331052 0x136012844b008e 0x2bc00e865b08e1)) (q (w 0x25b40fa80e70a8a 0xc4445b88810306 0x408c801f009a 0xc299834d0556) (w 0x76012844b008e 0x207c3b486470071 0x14cc00e8829163a 0x2400080470006))))) (q (q (q (q (w 0x245ff80250896 0x2ea00ec009174a 0x148404188b10dea 0xd34155831303ea) (w 0xe423588208073 0x46410b84f3000e 0x24012844b0002 0x3142124039803a)) (q (w 0x70c6034047884e 0x4bc01f848b13c2 0x6243868051083a 0x206c00282770046) (w 0x2c7440f81af008e 0x2408c801f077a 0xc299852f0626 0x1600080250896))) (q (q (w 0x22dc353852102bd 0xd341898005155a 0x16012844b0006 0x1bf424a848d0ac5) (w 0x206c143802b007e 0x46400f802f0266 0x208c2258003069a 0x24337840502f2)) (q (w 0x3fc40f84d9034a 0xae01280010ed2 0x5a440d806d0e19 0xce401583bd1212) (w 0x3fc0d284d9080a 0x207c41187690cde 0x14cc0f98005163a 0x2400080390006)))) (q (q (q (w 0x17ac01280170896 0x2e940048bff003a 0x5c0048be50012 0x16c0004005804a) (w 0x96c2ae401d804a 0xae002800910da 0xc6c3b4813102dd 0x29c21382790bae)) (q (w 0xac2f5846b10da 0x2f940008005004a 0xae01280170012 0xe0400482510ab9) (w 0x9422580030a66 0x2424110881a805f 0x207c1de81b90c9a 0x7429788270012))) (q (q (w 0x9422580030a66 0x7601785eb0002 0xd441d84671055 0x4015801d047a) (w 0x1401280170896 0x1e2002c00917fe 0x21b42a58149038e 0x1408285e70012)) (q (w 0xa1a00ec0250002 0x4142f380090a22 0xae0128001000a 0x14cc40f81af004d) (w 0x112c000801d0006 0x162013c005004a 0x8c414401d803a 0x7c1a78183010e))))))) (q (q (q (q (q (q (w 0x7e18880010232 0x206c00f889300e1 0xef401580a304a6 0x14cc2978ba50142) (w 0x7427888e90006 0x179c16e844b0012 0x940008005020a 0xb7408c808b004e)) (q (w 0xe0128001000a 0x40dc802b13d5 0x740018005004a 0x41409180550007) (w 0x4e44da40058002 0x40818003084e 0x1d3402488288013 0x1f6c0038475003b))) (q (q (w 0x112c000881f04b2 0xc29a85390a7a 0xa423a8828800f 0x27f44da82590fb6) (w 0x14e429e844b000e 0x72003c0030a6a 0x96400083e308b2 0xc4002401d8896)) (q (w 0x6bc03284af0182 0x206c20b801f0e9a 0x23a40148253002a 0x14e43b4801d103e) (w 0x96400081050bce 0x27f404a844b0a7a 0xc4da850f0602 0xd8423d4005800e)))) (q (q (q (w 0x1364457822d0b6e 0x54031886d103e 0x26d404a80051086 0x179c001853d13fa) (w 0x1fac0008007020a 0x14ea002c0030a7a 0x19242aa80b708ee 0x1892003c0950a1e)) (q (w 0x175c02181f9011e 0x143c00080090042 0xc4da89fd012a 0x1d340a3807a8013) (w 0x1c41485eb1212 0x400289fd136a 0x2440d844b04b2 0xa9a003c0030a7a))) (q (q (w 0x2440d800708ca 0x141c0853d0a72 0x31412440058006 0x175c2768624800f) (w 0x76255811c8013 0xc29e80050449 0x1440e401f8866 0x117c010c0030a7a)) (q (w 0x1fac04b87688047 0x77441584750e16 0x14d429c89fd136a 0xc29e801f1052) (w 0x1401180590042 0x1c03b40258002 0x1d34245801d018a 0x1dfc02f89d50e1a))))) (q (q (q (q (w 0x1143f583130042 0x20a429c80250fb6 0x77441585d7003e 0x8c02c89b513fa) (w 0x4001853d000a 0x2c0498160800f 0x12ac46a84ed0012 0x143c2eb80c50be2)) (q (w 0x1f6c07e89b50bca 0x1c3b481a5004a 0x8c02c80030a7a 0xaec04e40098002) (w 0x48c4dd8a690086 0x27f40ee85d7003e 0x3f44da85e50a1e 0x1da40d280250fb6))) (q (q (w 0x164001853d000e 0x2e00080050046 0x189432e859b0c2d 0x2e40fc80731222) (w 0x694004800b0192 0x143c2f280070ed2 0x1642eb89fd136a 0x401287db0046)) (q (w 0x1445480030a7a 0x9b42e082148003 0x98c21380cb01aa 0x165c02140038002) (w 0x162f18a29077e 0x1ac00289b50005 0x109c1318573123a 0x3a406e40078002)))) (q (q (q (w 0x1e00080070ae6 0x76c004c00102e5 0x2540fd81e50c4a 0x17642f1850f1362) (w 0x211c2ae800b8002 0x763ba88290a7a 0x7200fc5330411 0x76003873708c6)) (q (w 0x4dc37289bb0085 0x8740f283f10d9e 0x17642f1850f0f86 0x3012010c00101aa) (w 0x2f64074872b0016 0x2c2003c007003a 0x8e00e800702e2 0x63400d85e31639))) (q (q (w 0x13c444284a9017e 0x7401180010302 0x1e003846f000e 0x88c1a380bf0085) (w 0x6e00082b30226 0x8e00e80071435 0x1c06a851d003d 0x5640008023003a)) (q (w 0x1c00e80e90046 0x8fc090851c800f 0x26d400085550bc6 0x7e003801d13fa) (w 0x7400f8779000d 0x406a8b88800f 0x419283a4803b 0x10c23c8748803f)))))) (q (q (q (q (q (w 0x98c2e08115002a 0xe0658003123a 0x8e00080dd0e55 0x406a85d90005) (w 0x2c0798c050007 0x96000802301aa 0xe000818b0005 0x8c001802517b1)) (q (w 0x8a40dd8052804b 0x88406981cd051e 0x354005814b0c9a 0xcfa013c0010006) (w 0xa600080131342 0x49a015c45f0049 0x10c02581d9007a 0xad419f83bb0496))) (q (q (w 0xb5c0aa81150d3e 0x176406582d10f52 0x406a80070c02 0xac02c8bd3005f) (w 0x15c5e9402b804a 0x9600080250056 0x10c04780050c49 0x98c35284271452)) (q (w 0x940a189b50002 0x225c2df8910800b 0x2f425580cf0c2a 0x44da850f0bb2) (w 0x9dc08b870c8057 0x122c57582e30322 0x1da40d284dd0a06 0xac3a689f900be)))) (q (q (q (w 0x14f44da85771362 0xb0400a86010822 0x400380cb12e2 0x278c22f805913fa) (w 0x941308025000a 0x402b8260800b 0x372002c025000a 0xc017805908be)) (q (w 0x962001c00100ae 0xc22f80258a7a 0x7744da402b800a 0x94225882b13fa) (w 0x94015805908c2 0x2492001c003000a 0x59a015c00103d2 0xc0028739002e))) (q (q (w 0x1962002c0b10007 0x148435384cd10ea 0x4ec2b6848f0932 0x63c4aa8aeb15c2) (w 0xd34410874d13f2 0x208c005838b0bd6 0x26c300881d04b2 0x4278800705ba)) (q (w 0x207401387ea8017 0x11bc16e88270016 0xc2318003000a 0x25042c789548017) (w 0x18041a689f9031e 0x2f2200bc74d0bd6 0xe2c00b87eb0042 0x1c300881d04b2))))) (q (q (q (q (w 0x118c29b80010b1a 0x1600180050016 0x63448187490c29 0x2542f1893106ae) (w 0x11bc0588239084e 0x26d4000850f0056 0xe001800513fa 0x1f445fb82b50051)) (q (w 0x15c47988ed05a2 0x35400386010196 0xa0c38f40058002 0x148a002c001000a) (w 0x252c5c1881d0bce 0x1f6c39380cb00ae 0x1429e80010bb2 0xc05240078006))) (q (q (w 0x40544007800e 0x160018007000a 0xc002846f0fb5 0x78412080328007) (w 0x8e2003c1c7039a 0xc04889b50036 0x21b4001c001000a 0x10c0278074800b)) (q (w 0x7ac12a81da8017 0x8a40f0833702f6 0x7aa00bc0010096 0x13c06381e1032e) (w 0x45400b80430016 0x56c0f540178002 0x2b1400587cd0096 0x3542ec81150a3a)))) (q (q (q (w 0x54c168401b8002 0x8600080030bb2 0xc39485350025 0x113423840278002) (w 0xb9409d86c10a66 0x123c24c81910d46 0x594171870f0ada 0x78413b815103da)) (q (w 0x12c2f588d90452 0x6c08a800b046e 0x20cc04d85d901aa 0x1fb414e834d0a3e) (w 0x9c3a7872900ae 0x14d40008003000a 0x644149870e804f 0x23642a785eb1282))) (q (q (w 0x4c28a82370e9e 0x1fb42ec80d50036 0xc14e872900ae 0x2240e740298002) (w 0x76c2bc802d028a 0xc11b8647003e 0xa200fc0011362 0xd34418850f0282)) (q (w 0x15c3f6829d004e 0x40018729106e 0x64208800c804f 0x6c3968647003a) (w 0xb5a006c001000a 0x42ec40198002 0x7600082b28037 0xc8a014c0010569)))))))) (q (q (q (q (q (w 0x40f4402b8002 0xbe00081e6805b 0x252a018c00103d5 0x44a640338002) (w 0xe60008980806b 0x24201fc0011345 0x421d40458002 0x1260008236808f)) (q (w 0x712026c0011361 0x4061404f8002 0x14e00080d480a3 0xd4a02ac00100ad) (w 0x400840578002 0x16e00081148023 0x53a009c0010025 0x4111405f8002))) (q (q (w 0x196000811280c7 0x172033c00101a1 0x40e5405d8002 0x2d3c2e484568003) (w 0xf402080030072 0x16c005804b03c2 0x8a01ec0530036 0x6401e804188ba)) (q (w 0x12c11482010052 0x147c00d805b0016 0x14d40138c0300a6 0x1402c400b97f6) (w 0x3400f89b4800b 0x9dc14d400d8092 0x16643aa885f051e 0x4c01c80210002)))) (q (q (q (w 0x154300800300a6 0xfc18489368027 0x11ec1f783f3048e 0x5414d816504d6) (w 0x76c004853d0432 0x7b42938b610ace 0xd342f580030036 0x178c04a804d0a1e)) (q (w 0x10c51180148033 0x20452189bb00c2 0x10740d785e3166e 0x13640d08108803f) (w 0xa04386801f04ea 0xa602885e304ee 0x23a402385570029 0xb9413580df0ace))) (q (q (w 0x178c04a834d0006 0x11ec1f780d6807b 0x99c004802b002a 0x1da40c4870d003e) (w 0x254287801b04ea 0x6c2004c0510bc6 0x13644218109005a 0x562f1809501fe)) (q (w 0x143c01480090079 0x2baa004c015012a 0x27e43a684970306 0x14f400a87690012) (w 0x18042f589b50032 0x34001800f0026 0x94013800b000a 0x3c005800d0026))))) (q (q (q (q (w 0x14013845d0006 0x60018000800b 0x178c3f580098a7a 0x15400580050fe6) (w 0x16013845d0046 0x1cac2f180090e4d 0x9c002872f08ba 0x182c01040058016)) (q (w 0x6c0298bdf002e 0x2e001805c8013 0x9c0028467104d 0xc23489c6800b) (w 0x2112002c005001b 0x45ff401388ba 0x1f9400180530072 0x600289b9000a))) (q (q (w 0x16000858d1639 0x1634002800917b1 0x12004c0490002 0x163400486010016) (w 0xc25b40058002 0x1600080050a6e 0x600285390001 0x13a002c00f0e71)) (q (w 0x14c0018729000e 0x1e000806300be 0x117401185e704b9 0x1240188177000e) (w 0x402f8053003a 0x16f40bb825c8013 0x20dc41c8ac50062 0x17c029801d0006)))) (q (q (q (w 0x11a4004400b8002 0x16c02140098016 0x4029801b0066 0xbbc48980368017) (w 0x7400180050076 0x179c008805f0612 0x125c00080650016 0x18c032800b006a)) (q (w 0x10400480070002 0x732002c00d000e 0x1e0a5802f02ee 0x14c00188370fda) (w 0x26002800100be 0x1142f380671749 0x36002800100be 0x343f7845d0011))) (q (q (w 0x4029805f000e 0x240068013000a 0x16342348056800b 0x4032800b000a) (w 0x11400189a6800f 0x1e0038001000a 0x114001852f147d 0x26d40038001000a)) (w 0x1008a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h52 h60 h64 h92 h100 h114 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u58 := (R u60 (R u52 (R u44 Z3066 44) 52) 60)
  have u28 := (R u60 (R u52 (R u44 Z3072 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2604076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u101 Z1995 101),Z3158⟩,⟨Z403,Z1199,(R u101 Z2316 101),Z3495⟩,⟨Z546,(R u85 Z1488 85),(R Z2482 u108 108),Z3896⟩,⟨Z779,Z1606,Z2849,Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4107 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1037 u92 92) u116 116),(R Z2060 u100 100),(R (R Z3233 u59 59) u64 64)⟩,⟨Z462,Z1227,Z2359,Z3579⟩,⟨(R Z612 u92 92),Z1530,(R u52 Z2601 52),Z3925⟩,⟨Z808,(R Z1657 u92 92),(R Z2906 u116 116),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R Z2165 u108 108),Z3298⟩,⟨Z496,Z1288,Z2388,Z3726⟩,⟨Z663,Z1551,(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u121 Z2938 121),Z4030⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,(R u21 Z1140 21),(R u60 (R u44 Z2231 44) 60),Z3323⟩,⟨Z515,(R (R Z1364 u28 28) u59 59),Z2420,Z3835⟩,⟨Z713,Z1585,(R u114 Z2796 114),Z3965⟩,⟨(R u114 Z924 114),(R u101 Z1901 101),(R u121 Z3038 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 Z2000 101),Z3193⟩,⟨(R u1 Z408 1),Z1215,Z2325,Z3519⟩,⟨Z551,Z1500,(R Z2486 u108 108),Z3904⟩,⟨Z785,(R (R Z1632 u28 28) u64 64),Z2856,Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4112 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u121 Z2096 121),Z3247⟩,⟨Z473,Z1235,Z2367,Z3615⟩,⟨(R (R Z616 u92 92) u108 108),Z1537,(R Z2643 u116 116),Z3929⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),(R Z2910 u116 116),Z4014⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,(R u85 Z1103 85),(R Z2169 u108 108),Z3305⟩,⟨Z500,(R (R Z1314 u28 28) u58 58),Z2401,Z3756⟩,⟨(R Z669 u69 69),Z1558,(R u101 (R u85 Z2742 85) 101),Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1813 u100 100),(R u121 Z2942 121),Z4037⟩⟩,⟨⟨⟨Z308,Z4164,Z308,Z308⟩,(R u85 Z1159 85),(R u60 (R u44 Z2239 44) 60),Z3328⟩,⟨Z528,Z1385,Z2426,Z3868⟩,⟨Z723,Z1589,Z2814,(R Z3969 u100 100)⟩,⟨(R u114 Z929 114),(R u101 Z1932 101),Z3105,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,Z2045,Z3205⟩,⟨(R u65 Z441 65),Z1219,Z2341,Z3563⟩,⟨Z557,Z1512,(R u114 Z2586 114),Z3908⟩,⟨Z791,Z1642,Z2863,Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4117,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u121 Z2109 121),Z3259⟩,⟨Z479,(R u57 Z1248 57),Z2371,Z3661⟩,⟨Z622,Z1541,(R u52 Z2653 52),Z3934⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),(R u121 Z2930 121),Z4020⟩⟩,⟨⟨⟨Z184,Z4137,Z184,Z184⟩,(R u85 Z1107 85),(R Z2217 u108 108),(R Z3312 u124 124)⟩,⟨Z504,(R Z1335 u92 92),Z2411,Z3774⟩,⟨Z684,Z1566,Z2768,Z3951⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u121 (R u114 Z2977 114) 121),Z4043⟩⟩,⟨⟨Z335,(R u85 Z1169 85),(R u44 Z2245 44),Z3399⟩,⟨Z532,(R Z1391 u92 92),Z2435,Z3876⟩,⟨Z749,Z1596,Z2826,Z3974⟩,⟨Z944,(R u101 Z1937 101),(R u57 Z3118 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u52 Z996 52),Z2052,Z3209⟩,⟨(R u65 Z449 65),Z1223,Z2349,Z3570⟩,⟨Z565,Z1518,(R (R u114 Z2591 114) u116 116),Z3920⟩,⟨Z796,(R Z1653 u92 92),Z2889,Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u44 Z2130 44),Z3263⟩,⟨Z489,(R u121 Z1274 121),Z2375,Z3670⟩,⟨Z651,Z1546,(R u60 (R u52 Z2665 52) 60),Z3939⟩,⟨Z822,(R u114 Z1757 114),(R u121 Z2934 121),Z4024⟩⟩,⟨⟨⟨Z262,Z4149,Z262,Z262⟩,(R u85 Z1111 85),(R Z2221 u108 108),Z3318⟩,⟨Z508,Z1339,Z2415,Z3820⟩,⟨Z700,Z1580,(R u114 Z2792 114),Z3959⟩,⟨Z920,(R u101 Z1894 101),(R u121 (R u114 Z2981 114) 121),Z4052⟩⟩,⟨⟨Z353,Z1188,(R u101 Z2304 101),Z3458⟩,⟨Z542,(R u85 Z1475 85),Z2465,Z3882⟩,⟨Z772,Z1600,Z2839,Z3982⟩,⟨Z967,(R u101 Z1985 101),(R u121 Z3143 121),(R Z4079 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4084,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R u101 Z1996 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z404,Z1200,(R u101 Z2317 101),Z3500⟩,⟨Z547,(R u85 Z1490 85),(R Z2483 u108 108),Z3897⟩,⟨Z780,(R (R Z1628 u28 28) u64 64),Z2850,Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4108 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1039 u92 92) u116 116),Z2064,(R (R Z3234 u59 59) u64 64)⟩,⟨Z465,Z1228,Z2361,Z3589⟩,⟨(R Z613 u108 108),Z1532,Z2639,Z3926⟩,⟨Z809,(R Z1658 u92 92),(R Z2907 u116 116),Z4009⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,(R u21 Z1077 21),(R Z2166 u108 108),Z3299⟩,⟨Z497,(R (R Z1310 u28 28) u58 58),Z2389,Z3742⟩,⟨(R Z665 u69 69),Z1553,(R u37 (R u21 Z2719 21) 37),Z3944⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u121 Z2939 121),Z4032⟩⟩,⟨⟨⟨Z289,Z4158,Z289,Z289⟩,(R u21 Z1142 21),(R u60 (R u44 Z2233 44) 60),Z3325⟩,⟨Z518,(R (R Z1365 u28 28) u59 59),Z2421,Z3854⟩,⟨Z718,Z1586,(R u114 Z2797 114),Z3966⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,Z2011,Z3199⟩,⟨(R u65 Z434 65),Z1216,Z2329,Z3521⟩,⟨Z554,Z1501,(R Z2487 u108 108),Z3905⟩,⟨Z786,Z1634,Z2858,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4113 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1045 21),(R u121 Z2100 121),Z3252⟩,⟨Z475,(R u57 Z1239 57),Z2368,Z3616⟩,⟨(R (R Z617 u92 92) u108 108),Z1538,(R Z2644 u116 116),Z3930⟩,⟨Z814,(R u37 (R u1 Z1678 1) 37),(R Z2911 u116 116),Z4015⟩⟩,⟨⟨⟨Z175,Z4134,Z175,Z175⟩,(R u85 Z1104 85),Z2170,Z3306⟩,⟨Z501,Z1319,Z2402,Z3758⟩,⟨(R Z670 u69 69),Z1559,(R u101 (R u85 Z2745 85) 101),Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1814 u100 100),(R u121 Z2943 121),(R Z4038 u100 100)⟩⟩,⟨⟨Z309,(R u85 Z1166 85),(R u60 (R u44 Z2240 44) 60),Z3331⟩,⟨Z529,(R Z1388 u92 92),Z2427,Z3873⟩,⟨Z724,Z1591,Z2815,Z3970⟩,⟨Z930,(R u101 Z1933 101),(R u57 Z3106 57),(R Z4067 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,Z2046,Z3206⟩,⟨(R u65 Z443 65),Z1220,Z2345,Z3564⟩,⟨Z558,Z1513,(R (R u114 Z2588 114) u116 116),Z3909⟩,⟨Z792,Z1646,(R u52 Z2866 52),Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),Z2117,Z3260⟩,⟨Z481,(R u121 Z1265 121),Z2372,Z3663⟩,⟨Z645,Z1542,(R u60 (R u52 Z2655 52) 60),Z3935⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),(R u121 Z2931 121),Z4021⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4139,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1108 85),(R Z2218 u108 108),(R Z3313 u124 124)⟩,⟨Z505,(R Z1336 u92 92),Z2412,Z3814⟩,⟨Z687,Z1571,(R Z2776 u50 50),Z3952⟩,⟨Z894,(R u101 Z1889 101),(R u121 Z2978 121),Z4046⟩⟩,⟨⟨Z344,(R u85 Z1170 85),Z2276,Z3412⟩,⟨Z534,(R Z1392 u92 92),Z2439,Z3879⟩,⟨Z751,Z1597,Z2829,Z3977⟩,⟨Z954,(R u101 Z1938 101),(R u121 Z3132 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4103 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u52 Z1002 52),Z2053,Z3210⟩,⟨(R u65 Z450 65),Z1224,Z2351,Z3572⟩,⟨Z593,Z1519,(R u114 Z2592 114),Z3921⟩,⟨Z797,(R Z1654 u92 92),Z2893,Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R Z2142 u58 58),Z3292⟩,⟨Z491,(R u121 Z1277 121),Z2379,Z3701⟩,⟨Z654,Z1547,(R u52 Z2666 52),Z3940⟩,⟨Z823,(R u114 Z1758 114),(R u121 Z2935 121),Z4025⟩⟩,⟨⟨⟨Z284,Z4150,Z284,Z284⟩,(R u85 Z1112 85),Z2222,Z3319⟩,⟨Z510,(R Z1340 u92 92),Z2416,Z3823⟩,⟨Z702,Z1582,Z2793,Z3960⟩,⟨Z921,(R u101 Z1895 101),(R u121 Z2982 121),(R Z4053 u100 100)⟩⟩,⟨⟨Z378,Z1191,(R u101 Z2310 101),Z3467⟩,⟨Z543,(R u85 Z1481 85),Z2471,Z3883⟩,⟨Z774,Z1601,Z2840,Z3983⟩,⟨Z968,(R u101 Z1986 101),(R u121 Z3144 121),(R Z4080 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4085,(R u1 Z15 1),(R u1 Z15 1)⟩,Z979,(R u101 Z1997 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z405,Z1213,(R u101 Z2320 101),Z3505⟩,⟨Z548,(R u85 Z1493 85),(R Z2484 u108 108),Z3898⟩,⟨Z781,(R (R Z1629 u28 28) u64 64),Z2851,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4109 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1040 u92 92) u116 116),Z2086,(R (R Z3236 u59 59) u64 64)⟩,⟨Z469,Z1230,Z2362,Z3596⟩,⟨(R (R Z614 u92 92) u108 108),Z1533,(R Z2641 u116 116),Z3927⟩,⟨Z810,Z1659,(R Z2908 u116 116),Z4010⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R u21 Z1080 21),(R Z2167 u108 108),Z3300⟩,⟨Z498,(R (R Z1311 u28 28) u58 58),Z2392,Z3749⟩,⟨(R Z666 u69 69),Z1554,(R u37 (R u21 Z2720 21) 37),Z3945⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u121 Z2940 121),Z4033⟩⟩,⟨⟨⟨Z291,Z4161,Z291,Z291⟩,(R u85 Z1156 85),(R u60 (R u44 Z2235 44) 60),Z3326⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),Z2424,Z3861⟩,⟨Z719,Z1587,Z2803,Z3967⟩,⟨Z926,Z1905,(R u121 Z3040 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,Z2028,Z3200⟩,⟨(R u65 Z437 65),Z1217,Z2335,Z3524⟩,⟨Z555,Z1507,(R Z2511 u50 50),(R Z3906 u100 100)⟩,⟨Z787,Z1635,Z2859,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u121 Z2102 121),Z3257⟩,⟨Z476,(R u57 Z1242 57),Z2369,Z3619⟩,⟨Z618,Z1539,Z2646,Z3931⟩,⟨Z815,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z4016⟩⟩,⟨⟨⟨Z178,Z4135,Z178,Z178⟩,(R u85 Z1105 85),(R u44 Z2177 44),Z3310⟩,⟨Z502,Z1331,Z2404,Z3763⟩,⟨Z671,Z1560,(R u101 (R u85 Z2746 85) 101),(R Z3949 u100 100)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1873 37),(R u121 Z2944 121),Z4039⟩⟩,⟨⟨Z331,(R u85 Z1167 85),(R u60 (R u44 Z2242 44) 60),Z3339⟩,⟨Z530,(R Z1389 u92 92),Z2432,Z3874⟩,⟨Z747,Z1592,Z2823,Z3971⟩,⟨Z936,(R u101 Z1934 101),(R u57 Z3111 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z2047,Z3207⟩,⟨(R u65 Z446 65),Z1221,Z2346,Z3566⟩,⟨Z559,Z1516,(R (R u114 Z2589 114) u116 116),Z3918⟩,⟨Z793,Z1647,Z2887,Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u44 Z2118 44),Z3261⟩,⟨Z486,(R u121 Z1268 121),Z2373,Z3665⟩,⟨Z647,Z1543,(R u60 (R u52 Z2656 52) 60),Z3936⟩,⟨Z820,(R u114 Z1755 114),(R u121 Z2932 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4140,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1109 85),(R Z2219 u108 108),(R Z3316 u124 124)⟩,⟨Z506,(R Z1337 u92 92),Z2413,Z3816⟩,⟨Z695,Z1572,(R u114 Z2790 114),Z3954⟩,⟨Z897,(R u101 Z1890 101),(R u121 Z2979 121),Z4050⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1171 85),(R u37 Z2278 37),Z3427⟩,⟨Z539,Z1393,(R u44 Z2448 44),Z3880⟩,⟨Z769,Z1598,Z2837,Z3980⟩,⟨Z956,(R u101 Z1941 101),(R u121 Z3137 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4104 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,Z2057,Z3211⟩,⟨Z455,Z1225,Z2356,Z3574⟩,⟨Z596,Z1527,(R (R u114 Z2593 114) u116 116),Z3922⟩,⟨Z805,(R Z1655 u92 92),Z2895,Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),Z2152,Z3293⟩,⟨Z492,(R u121 Z1280 121),Z2380,Z3703⟩,⟨Z656,Z1548,(R u60 (R u52 Z2667 52) 60),Z3941⟩,⟨Z827,(R Z1760 u100 100),(R u121 Z2936 121),Z4027⟩⟩,⟨⟨⟨Z285,Z4152,Z285,Z285⟩,Z1129,(R u60 (R u44 Z2226 44) 60),Z3321⟩,⟨Z511,Z1341,Z2417,Z3825⟩,⟨Z704,Z1583,Z2794,Z3961⟩,⟨(R u114 Z922 114),(R u101 Z1896 101),(R u121 Z3036 121),Z4054⟩⟩,⟨⟨Z400,Z1193,(R u101 Z2311 101),Z3488⟩,⟨Z544,(R u85 Z1482 85),Z2475,Z3886⟩,⟨Z775,Z1603,Z2841,Z3984⟩,⟨Z969,(R u101 Z1987 101),(R u121 Z3150 121),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u101 Z1998 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z406,Z1214,(R u101 Z2322 101),Z3517⟩,⟨Z550,Z1496,Z2485,Z3899⟩,⟨Z783,(R (R Z1631 u28 28) u64 64),Z2855,Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1041 u92 92) u116 116),(R u121 Z2093 121),Z3246⟩,⟨Z471,Z1231,Z2366,Z3614⟩,⟨(R (R Z615 u92 92) u108 108),Z1536,(R Z2642 u116 116),(R Z3928 u100 100)⟩,⟨Z812,(R u37 (R u1 Z1666 1) 37),Z2909,Z4013⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,(R u21 Z1083 21),Z2168,Z3304⟩,⟨Z499,(R (R Z1312 u28 28) u58 58),Z2398,Z3752⟩,⟨(R Z668 u69 69),Z1557,(R u101 (R u85 Z2736 85) 101),Z3946⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1812 u100 100),(R u121 Z2941 121),Z4036⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4163,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u60 (R u44 Z2237 44) 60),Z3327⟩,⟨Z524,Z1384,Z2425,Z3866⟩,⟨Z720,Z1588,Z2806,Z3968⟩,⟨(R u114 Z927 114),(R u37 Z1913 37),(R u121 Z3041 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,Z2031,Z3204⟩,⟨(R u65 Z440 65),Z1218,Z2339,Z3525⟩,⟨Z556,Z1511,(R u121 (R u114 Z2516 114) 121),Z3907⟩,⟨Z789,Z1640,(R u52 Z2860 52),Z3995⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4115,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3258⟩,⟨Z478,(R u57 Z1245 57),Z2370,Z3620⟩,⟨Z621,Z1540,(R u60 (R u52 Z2652 52) 60),Z3933⟩,⟨Z816,(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩⟩,⟨⟨⟨Z181,Z4136,Z181,Z181⟩,(R u85 Z1106 85),Z2214,(R Z3311 u124 124)⟩,⟨Z503,Z1332,Z2409,Z3764⟩,⟨Z672,Z1563,Z2753,Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),(R u121 Z2945 121),Z4040⟩⟩,⟨⟨Z334,(R u85 Z1168 85),(R u60 (R u44 Z2243 44) 60),Z3341⟩,⟨Z531,(R Z1390 u92 92),Z2434,Z3875⟩,⟨Z748,Z1595,Z2824,Z3972⟩,⟨Z941,(R u101 Z1936 101),(R u57 Z3112 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z993 52),Z2051,Z3208⟩,⟨(R u65 Z447 65),Z1222,Z2348,Z3569⟩,⟨Z564,Z1517,(R (R u114 Z2590 114) u116 116),Z3919⟩,⟨Z794,Z1648,Z2888,Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u44 Z2121 44),Z3262⟩,⟨Z488,(R u121 Z1271 121),Z2374,Z3668⟩,⟨Z648,Z1544,(R u60 (R u52 Z2664 52) 60),Z3938⟩,⟨Z821,Z1756,(R u121 Z2933 121),Z4023⟩⟩,⟨⟨⟨Z261,Z4148,Z261,Z261⟩,(R u85 Z1110 85),(R Z2220 u108 108),Z3317⟩,⟨Z507,(R Z1338 u92 92),Z2414,Z3817⟩,⟨Z698,Z1573,(R u114 Z2791 114),Z3957⟩,⟨(R Z906 u50 50),(R u101 Z1891 101),(R u121 (R u114 Z2980 114) 121),Z4051⟩⟩,⟨⟨(R Z352 u69 69),Z1182,(R u37 Z2281 37),Z3428⟩,⟨Z541,Z1470,(R Z2459 u64 64),Z3881⟩,⟨Z771,Z1599,Z2838,Z3981⟩,⟨Z959,(R u37 Z1972 37),(R u121 Z3138 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4105 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1036 u92 92),(R Z2059 u100 100),(R (R Z3232 u59 59) u64 64)⟩,⟨Z459,Z1226,Z2358,Z3575⟩,⟨Z602,Z1529,Z2594,Z3924⟩,⟨Z807,Z1656,Z2901,Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2164 u108 108),Z3294⟩,⟨Z495,Z1282,Z2382,Z3713⟩,⟨Z660,Z1550,(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨Z830,Z1808,(R u121 Z2937 121),Z4029⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,(R u21 Z1133 21),(R u60 (R u44 Z2229 44) 60),Z3322⟩,⟨Z512,(R (R Z1363 u28 28) u59 59),Z2418,Z3833⟩,⟨Z709,Z1584,Z2795,Z3962⟩,⟨Z923,(R u101 Z1898 101),(R u121 Z3037 121),Z4055⟩⟩,⟨⟨Z401,Z1197,(R u101 Z2313 101),Z3491⟩,⟨Z545,(R u85 Z1487 85),Z2476,Z3895⟩,⟨Z777,Z1605,Z2842,Z3985⟩,⟨Z970,(R u101 Z1988 101),Z3155,Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
