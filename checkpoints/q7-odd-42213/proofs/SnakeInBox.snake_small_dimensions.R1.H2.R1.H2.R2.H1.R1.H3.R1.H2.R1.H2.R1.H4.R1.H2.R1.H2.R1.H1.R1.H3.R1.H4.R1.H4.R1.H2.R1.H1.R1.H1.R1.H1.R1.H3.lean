import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1970206 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 14698569875) (lf 3195211)) (node (lf 927837190414786694) (lf 7010591510958326464662) (lf 1826911) (lf 2064419)) (node (lf 1261025489527685140) (lf 140200551768223) (lf 132506789404873) (lf 1867988)) (node (lf 123705863954577) (lf 128107668906121) (lf 1859763) (lf 123705863954577))) (node (node (lf 13221666949) (lf 16040468655) (lf 119311441748119) (lf 3449251)) (node (lf 12013756563) (lf 12819341499) (lf 140202833862815) (lf 1597620)) (node (lf 7969822190145161560200) (lf 869299194305118368) (lf 139104396091597) (lf 16913268832)) (node (lf 99517145063557) (lf 1925339) (lf 139105067180221) (lf 99517145063557))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 123709622493385) (lf 123155503644696)) (node (lf 117110136283269) (lf 106115557138589) (lf 1013431976714764496) (lf 15302311990)) (node (lf 103914386186389) (lf 117111747289221) (lf 140203907735759) (lf 17047715966)) (node (lf 127005875314855) (lf 14966972615) (lf 1040497) (lf 127005875314855))) (node (node (lf 7379454317793297612932) (lf 103915996995749) (lf 123709890977949) (lf 12080889886)) (node (lf 118207768879239) (lf 69823216672815) (lf 1062975421309026468) (lf 14362894422)) (node (lf 18144022470681) (lf 118211393151111) (lf 132507192107217) (lf 18144022470681)) (node (lf 128104447402149) (lf 123709085556937) (lf 3375401) (lf 128104447402149)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 121510330671253) (lf 3490135)) (node (lf 114910844559501) (lf 9076653869361651826838) (lf 52232909938719) (lf 105564391079976)) (node (lf 88520954929301) (lf 1581121) (lf 128108474212521) (lf 2064596)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 17114783959) (lf 106113677893777))) (node (node (lf 10134560903) (lf 12819226767) (lf 135804653068439) (lf 105562780467216)) (node (lf 15944596496389) (lf 12819325083) (lf 140202699579599) (lf 15033860192)) (node (lf 120407060603027) (lf 1614019) (lf 139104127590573) (lf 16107995248)) (node (lf 125906229502117) (lf 15906513101) (lf 139105000063164) (lf 125906229502117))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 1008925627905540248) (lf 16912678936)) (node (lf 1237015) (lf 139101174472861) (lf 1013431976446263456) (lf 13087801408)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 140203773452463) (lf 8117414155484147122316)) (node (lf 127005338427527) (lf 14966972559) (lf 925761) (lf 127005338427527))) (node (node (lf 918828891648401540) (lf 846777897163571364) (lf 123709890928845) (lf 117658348077086)) (node (lf 118209782145171) (lf 140200686117051) (lf 196819964190758) (lf 16107724912)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 1085498367919587504) (lf 35736342749209)) (node (lf 128104447385737) (lf 132506252353737) (lf 3522857) (lf 128104447385737)))) (node (node (node (lf 9463472261) (lf 12684992677) (lf 990909030104334484) (lf 3375457)) (node (lf 7674638256168252850316) (lf 101717107974297) (lf 123710025195735) (lf 117659019165736)) (node (lf 119307817394327) (lf 106115691389105) (lf 909419) (lf 15772336214)) (node (lf 123708011454617) (lf 1695949) (lf 16577650871) (lf 123708011454617))) (node (node (lf 13355835527) (lf 1450033) (lf 9076770979996205891734) (lf 139647641436176)) (node (lf 117110136283283) (lf 1548349) (lf 9371954918371161194702) (lf 16107602032)) (node (lf 837756402579759250) (lf 1613893) (lf 9298240007368015970476) (lf 16913317990)) (node (lf 1026919682631049348) (lf 13758931085) (lf 2089087) (lf 1026919682631049348))) (node (node (lf 92919001325701) (lf 132504104607889) (lf 16846135515) (lf 105563585773596)) (node (lf 47832447000599) (lf 139100905906333) (lf 125909316706469) (lf 123158187999296)) (node (lf 88521357615255) (lf 56630687948871) (lf 8855513644349823500462) (lf 88521357615255)) (node (lf 1035927981128999046) (lf 62127843418129) (lf 3482023) (lf 1035927981128999046))) (node (node (lf 96216999387271) (lf 846777897163456660) (lf 139103322218653) (lf 16912728094)) (node (lf 118209782145159) (lf 106115691307167) (lf 9076870068535266394278) (lf 14228717640)) (node (lf 53328528777241) (lf 1646665) (lf 2056439) (lf 53328528777241)) (node (lf 8560118009301034123428) (lf 8265082710607389065360) (lf 3506487) (lf 8560118009301034123428)))) (node (node (node (lf 10000375941) (lf 15906218125) (lf 188022797295686) (lf 3359079)) (node (lf 10403094675) (lf 106115288703129) (lf 140202833862871) (lf 16912810024)) (node (lf 6789122479188201341064) (lf 106115557105825) (lf 2056427) (lf 15302656096)) (node (lf 1351717) (lf 1695939) (lf 17114816731) (lf 1351717))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 119311441764553) (lf 105563317338136)) (node (lf 117108257235077) (lf 103916399665309) (lf 12986944728738600452128) (lf 13087719478)) (node (lf 981886983952621714) (lf 125908377215173) (lf 110621361578709332567638062) (lf 2064619)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1148555360443678910) (lf 100617059377319))) (node (node (lf 110512261243017) (lf 12550840499) (lf 9224371956933029675162) (lf 131951865233436)) (node (lf 87421443301511) (lf 1564735) (lf 130307497435301) (lf 131954281152576)) (node (lf 8191210140627843104910) (lf 127008023060679) (lf 7584211025) (lf 8191210140627843104910)) (node (lf 1333091880732508168) (lf 132505178595529) (lf 3375385) (lf 1333091880732508168))) (node (node (lf 113811198713999) (lf 170427993604118) (lf 139103053652125) (lf 1736739)) (node (lf 7896026202252887867526) (lf 140200551866551) (lf 9076870067985174806694) (lf 16913072200)) (node (lf 123705863954589) (lf 1477224663142137864) (lf 2056419) (lf 123705863954589)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 3375433) (lf 10994736881380318609442))))) (node (node (node (node (lf 1106053) (lf 1925295) (lf 121510599237829) (lf 3293515)) (node (lf 927837191354310790) (lf 9076653869361651925158) (lf 69825498701911) (lf 17046683683)) (node (lf 1261021641035644936) (lf 7084410014100092207262) (lf 132506789404841) (lf 15436775526)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 1728691) (lf 123708011454623))) (node (node (lf 13221798021) (lf 12819226791) (lf 122610110881943) (lf 3219847)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 140202699612375) (lf 13423247432)) (node (lf 102815008792731) (lf 869299194305052832) (lf 139104396091565) (lf 139653010145376)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 139105067049149) (lf 125906229469349))) (node (node (lf 40133852274697) (lf 132503030833321) (lf 123709622493337) (lf 15302066200)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 8302034753247350751392) (lf 131953610063926)) (node (lf 103914654638229) (lf 125907840311429) (lf 140203907735727) (lf 103914654638229)) (node (lf 127004935774343) (lf 16040714439) (lf 1040481) (lf 127004935774343))) (node (node (lf 86321394720901) (lf 103916265447573) (lf 139103053766869) (lf 100066161770526)) (node (lf 118209782161559) (lf 69823216672799) (lf 1062977070777794724) (lf 15033983072)) (node (lf 35736342749213) (lf 127007486173319) (lf 132507192107185) (lf 35736342749213)) (node (lf 101716705222821) (lf 132505178579145) (lf 3424553) (lf 101716705222821)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 990910679573217476) (lf 3539287)) (node (lf 6493974569610265067656) (lf 9076653868811560468630) (lf 52232641437727) (lf 13087604776)) (node (lf 84122774184073) (lf 11806208975238779502624) (lf 132506789159081) (lf 17047388286)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 17114783927) (lf 123708011454621))) (node (node (lf 11208302727) (lf 16040583343) (lf 9076798002144061571270) (lf 14228258832)) (node (lf 99516071190675) (lf 12550824091) (lf 122609976598687) (lf 1867956)) (node (lf 120407194820755) (lf 1630403) (lf 130307497500845) (lf 2064612)) (node (lf 125906229436549) (lf 14027432077) (lf 139104999932092) (lf 125906229436549))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 1008925627771322520) (lf 139648178307096)) (node (lf 30238650343447) (lf 103915996946589) (lf 1013430876934635680) (lf 109964048269376)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 131407143362735) (lf 8117414157133615890572)) (node (lf 127005875298439) (lf 16040714383) (lf 794689) (lf 127005875298439))) (node (node (lf 918828892453732493) (lf 846777897163571348) (lf 139103322218709) (lf 123155906297886)) (node (lf 100615985488007) (lf 106115691372719) (lf 196819494158374) (lf 2064451)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 1085498367919390896) (lf 53328528793625)) (node (lf 128104984289417) (lf 123709085524113) (lf 3309867) (lf 128104984289417)))) (node (node (node (lf 10000343173) (lf 11611185293) (lf 990910679573102740) (lf 3440993)) (node (lf 7674638256168252850312) (lf 106115288719529) (lf 140202833862875) (lf 123156577386536)) (node (lf 119307817394325) (lf 106115691389089) (lf 1941739) (lf 131955757547606)) (node (lf 123708011454609) (lf 1679555) (lf 17114833147) (lf 123708011454609))) (node (node (lf 11208417415) (lf 35737416572945) (lf 9076798002144061472918) (lf 92369177608216)) (node (lf 99516339658901) (lf 106115557187765) (lf 8265145767599913156766) (lf 2064564)) (node (lf 981871590655615122) (lf 117111747322053) (lf 9298226494919463764140) (lf 139653412798566)) (node (lf 1368103) (lf 15906611405) (lf 8523735103) (lf 1368103))) (node (node (lf 110511187370117) (lf 7084346957107568115856) (lf 14832853147) (lf 14228357148)) (node (lf 47832447049751) (lf 7084401006900703232156) (lf 130307766132933) (lf 15302393920)) (node (lf 105014166282391) (lf 118211393167559) (lf 9372026984762365821102) (lf 105014166282391)) (node (lf 1384489) (lf 53331750363153) (lf 3547567) (lf 1384489))) (node (node (lf 113809185431687) (lf 1499191) (lf 139103053717709) (lf 139648580960286)) (node (lf 6715326495144419672198) (lf 140200686117039) (lf 8781695141208057757862) (lf 123158724870216)) (node (lf 35736342700049) (lf 1477224663142154308) (lf 2023651) (lf 35736342700049)) (node (lf 8560118005452542083208) (lf 8855378520966094717072) (lf 3522871) (lf 8560118005452542083208)))) (node (node (node (lf 11074117765) (lf 1433647) (lf 188022797295638) (lf 3457383)) (node (lf 12013707411) (lf 101716973658265) (lf 123710025162911) (lf 139649252048936)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 139104396091621) (lf 126458870415456)) (node (lf 99517413531813) (lf 1794255) (lf 17114816699) (lf 99517413531813))) (node (node (lf 1122313) (lf 106114751783057) (lf 119311441764505) (lf 13087473688)) (node (lf 117110136316053) (lf 139100906021045) (lf 123710025212065) (lf 14228570166)) (node (lf 1286173) (lf 117111478853765) (lf 140203907735783) (lf 17047576702)) (node (lf 96218610196615) (lf 14027448519) (lf 1148555360443547838) (lf 96218610196615))) (node (node (lf 6198790635083801870468) (lf 12148170899) (lf 1810525) (lf 16912711708)) (node (lf 100615985504407) (lf 35738356211743) (lf 1062977070778040516) (lf 16913006656)) (node (lf 8191210140627843072142) (lf 118210990497927) (lf 7584210993) (lf 8191210140627843072142)) (node (lf 1333091880732491784) (lf 132506252353743) (lf 3473689) (lf 1333091880732491784))) (node (node (lf 96217938911367) (lf 1396149973036613654) (lf 8265136760400524181660) (lf 15033172003)) (node (lf 7896026205551489900678) (lf 140200551866527) (lf 132506789404901) (lf 139651399532616)) (node (lf 106113677910169) (lf 119310502125765) (lf 2056403) (lf 106113677910169)) (node (lf 1433773) (lf 14295916691) (lf 3424585) (lf 1433773))))) (node (node (node (node (lf 1204357) (lf 128655344124076) (lf 121510599237781) (lf 3359063)) (node (lf 1187857) (lf 9076653869361651925142) (lf 53332690001951) (lf 12080971816)) (node (lf 1261025489527685128) (lf 9371810785588751483038) (lf 132506789388489) (lf 1925332)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 1126035161941164210) (lf 106113677893785))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 119311441649815) (lf 3383707)) (node (lf 1220629) (lf 12685107355) (lf 122610245099679) (lf 1736884)) (node (lf 120407194837147) (lf 869299194036617376) (lf 132507057627309) (lf 15436906598)) (node (lf 125905424130181) (lf 14027432133) (lf 139104127525053) (lf 125905424130181))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 119311307448473) (lf 15771828248)) (node (lf 7822122132367603810436) (lf 106115557073053) (lf 1013431976714764448) (lf 16912924726)) (node (lf 8117288054694580748428) (lf 125908377182341) (lf 132507191861423) (lf 8117288054694580748428)) (node (lf 100617059360903) (lf 13893165199) (lf 1040449) (lf 100617059360903))) (node (node (lf 95118293082253) (lf 101716973625493) (lf 121510733455517) (lf 105563719991326)) (node (lf 100615985488019) (lf 106115691405495) (lf 1892455) (lf 1867971)) (node (lf 53328528793629) (lf 127008023044231) (lf 132507057856721) (lf 53328528793629)) (node (lf 97318121808009) (lf 132506252353741) (lf 3457321) (lf 97318121808009)))) (node (node (node (lf 1597587) (lf 11879686285) (lf 990910679573217428) (lf 3211615)) (node (lf 7674566190327676371080) (lf 106115288719541) (lf 69825364418591) (lf 109962437656616)) (node (lf 88520954929289) (lf 106115691421873) (lf 1080992019110461640) (lf 123159664394326)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 16577781975) (lf 106113677861009))) (node (node (lf 13355786375) (lf 16040452239) (lf 8191327264458147414166) (lf 123154966773776)) (node (lf 117108257235091) (lf 16845856923) (lf 140202699579551) (lf 15436513382)) (node (lf 120409073901723) (lf 1728707) (lf 9298240007368016167084) (lf 17047519358)) (node (lf 810742502202318980) (lf 14832738501) (lf 1139548160517701820) (lf 810742502202318980))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 14967087323) (lf 92369446043676)) (node (lf 47830836387863) (lf 139100905971885) (lf 15504023779) (lf 14228652096)) (node (lf 1302559) (lf 1630279) (lf 140203773255855) (lf 1302559)) (node (lf 819750800968704134) (lf 8781650092566125265038) (lf 3227907) (lf 819750800968704134))) (node (node (lf 918828892453707908) (lf 828761849185206420) (lf 123709890928797) (lf 15302115358)) (node (lf 118208171532423) (lf 106115691372703) (lf 131407277777095) (lf 2064579)) (node (lf 18143888220177) (lf 8486466154191170060422) (lf 1085498367650955440) (lf 18143888220177)) (node (lf 128105521160329) (lf 132505178546321) (lf 3359031) (lf 128105521160329)))) (node (node (node (lf 11074084997) (lf 15906218149) (lf 1761367) (lf 3473761)) (node (lf 7674638256168252833928) (lf 106115288719513) (lf 123710025195679) (lf 15302197288)) (node (lf 119307817394313) (lf 106115691323553) (lf 1958123) (lf 16913186902)) (node (lf 7084274890716363292816) (lf 1794253) (lf 16980599003) (lf 7084274890716363292816))) (node (node (lf 13355901063) (lf 62125695639569) (lf 9076798001593970114710) (lf 12080840728)) (node (lf 117108525703317) (lf 106115557187741) (lf 9371950412022486253726) (lf 17047126142)) (node (lf 981886983952629915) (lf 125907840344261) (lf 1957999) (lf 16108052592)) (node (lf 30239724216359) (lf 14832738445) (lf 8523604031) (lf 30239724216359))) (node (node (lf 110512261111941) (lf 8855234388183685070992) (lf 16846151899) (lf 123155772080156)) (node (lf 87421443301523) (lf 9298023808194401632412) (lf 130307766132901) (lf 126456722931776)) (node (lf 7010483411371519295630) (lf 127007486189767) (lf 9372022478413690945710) (lf 7010483411371519295630)) (node (lf 1333091880732508196) (lf 62127843385361) (lf 3383707) (lf 1333091880732508196))) (node (node (lf 96217938927759) (lf 170428463505446) (lf 121510330736797) (lf 1474595)) (node (lf 7895918115861830975622) (lf 140200686117023) (lf 9076843046387410583718) (lf 15302459464)) (node (lf 53328528744465) (lf 1477220814650114056) (lf 2023635) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 8855446076609906966672) (lf 3375425) (lf 8560118009301034123400)))) (node (node (node (lf 13221601413) (lf 11879702695) (lf 188022327394326) (lf 3244399)) (node (lf 10403111059) (lf 106115288604825) (lf 140202833862863) (lf 12215287862)) (node (lf 7969822186296669536392) (lf 7121298999747529801888) (lf 132507057823949) (lf 15772418144)) (node (lf 95119098552453) (lf 1925327) (lf 16846119099) (lf 95119098552453))) (node (node (lf 22541666164743) (lf 132504104607919) (lf 123709622509769) (lf 14228324376)) (node (lf 117108525670533) (lf 139100906021021) (lf 123710025179297) (lf 117659958689846)) (node (lf 88521223397525) (lf 125907571875973) (lf 132507192058063) (lf 16913399920)) (node (lf 127005338443943) (lf 14966989007) (lf 1148555359906676926) (lf 127005338443943))) (node (node (lf 7379382255801213173892) (lf 12550856883) (lf 123709890978005) (lf 139648446742556)) (node (lf 118208171548823) (lf 34638576148511) (lf 1062977070778040484) (lf 139650862661696)) (node (lf 8191210140077751713934) (lf 127007083520135) (lf 7583965233) (lf 8191210140077751713934)) (node (lf 97318121824421) (lf 123709085573265) (lf 3490073) (lf 97318121824421))) (node (node (lf 113810124955783) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 1867811)) (node (lf 7896026205551422750854) (lf 140200551833775) (lf 128108608659657) (lf 14363033686)) (node (lf 123705863954585) (lf 128106595147913) (lf 2056371) (lf 123705863954585)) (node (lf 1532077) (lf 14698602707) (lf 3457353) (lf 1532077))))) (node (node (node (node (lf 1597573) (lf 1417261) (lf 119311307415701) (lf 3473751)) (node (lf 82209907429036952849072136) (lf 9076626847213796245654) (lf 69825498701855) (lf 100066832859176)) (node (lf 1261025489527668744) (lf 9371806279240076607646) (lf 132506789388457) (lf 16107864176)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 17114783975) (lf 123705863938201))) (node (node (lf 9597689991) (lf 16040452263) (lf 135804250415255) (lf 92368640737296)) (node (lf 15944596496403) (lf 16845873339) (lf 140202699612319) (lf 14362771542)) (node (lf 102814874558611) (lf 869298094524989600) (lf 139104127590605) (lf 1925348)) (node (lf 99517413499013) (lf 14832771277) (lf 139105000063196) (lf 99517413499013))) (node (node (lf 40134926082057) (lf 132504104607917) (lf 123709622395033) (lf 131951596797976)) (node (lf 7822230220957683957892) (lf 139101174472877) (lf 1013431976714698912) (lf 139650191573046)) (node (lf 8117414157133615939732) (lf 7822338331541218279556) (lf 140203773452495) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 16040845519) (lf 925793) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 103915996881045) (lf 139103053766813) (lf 14228373534)) (node (lf 118208171532435) (lf 106115691405471) (lf 196819964190790) (lf 15436636262)) (node (lf 18144022437905) (lf 8486466157489772093634) (lf 1085498367919587536) (lf 18144022437905)) (node (lf 128105521160357) (lf 123709085556881) (lf 3506473) (lf 128105521160357)))) (node (node (node (lf 106662426886276) (lf 15906250925) (lf 972894631594852500) (lf 3318163)) (node (lf 7674638247921714299016) (lf 101717107974313) (lf 105785658228184424664121374) (lf 14228455464)) (node (lf 101715631349911) (lf 106115691421857) (lf 1049465172316979368) (lf 15302574166)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 16577781943) (lf 123705863905425))) (node (node (lf 11208351879) (lf 8781505959783715618958) (lf 9076798002144061571222) (lf 16912613392)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 140202699514015) (lf 1925300)) (node (lf 120409073868947) (lf 1859779) (lf 8855504637150434525356) (lf 131956831289446)) (node (lf 1026915284316102788) (lf 15906480325) (lf 139104060407996) (lf 1026915284316102788))) (node (node (lf 110511187370119) (lf 132503030800529) (lf 14832853203) (lf 12080873500)) (node (lf 47830433718279) (lf 139100905971869) (lf 1053968771944571074) (lf 117660629778496)) (node (lf 52231030431759) (lf 56630687899719) (lf 9372026984762366017710) (lf 52231030431759)) (node (lf 1035923583082487942) (lf 1712209) (lf 3252619) (lf 1035923583082487942))) (node (node (lf 87420906365063) (lf 846776247694688404) (lf 139103322218701) (lf 131951999451166)) (node (lf 118209782210711) (lf 140200686117047) (lf 9076870068535266394310) (lf 17047249022)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 1085497268139327664) (lf 35736342732825)) (node (lf 6789194545579406164104) (lf 132506252353681) (lf 3473719) (lf 6789194545579406164104)))) (node (node (node (lf 13221568645) (lf 15906349229) (lf 52232641372183) (lf 3514795)) (node (lf 10134659219) (lf 106115288703145) (lf 123710025162959) (lf 131952670539816)) (node (lf 119309428072601) (lf 106115557171361) (lf 1925347) (lf 139652339056726)) (node (lf 8264866511433774596240) (lf 1925325) (lf 16980598971) (lf 8264866511433774596240))) (node (node (lf 13356032135) (lf 106114751783081) (lf 123709622509781) (lf 100065759117336)) (node (lf 99516071190661) (lf 139101174472891) (lf 1843297) (lf 105565330604086)) (node (lf 981886983818403986) (lf 112713432342661) (lf 69826572574823) (lf 2064491)) (node (lf 56628540153895) (lf 15906480269) (lf 1148555360443678942) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 12282405043) (lf 14967070875) (lf 15302098972)) (node (lf 118207768879251) (lf 9298010295745849426076) (lf 128108474179749) (lf 15772155968)) (node (lf 8191075032088930599054) (lf 113812943986823) (lf 1974385) (lf 8191075032088930599054)) (node (lf 1333088032240467976) (lf 123709085573321) (lf 3457297) (lf 1333088032240467976))) (node (node (lf 113810124972175) (lf 170428463505430) (lf 139103053717661) (lf 12885426211)) (node (lf 7896026205551489900690) (lf 105015911309471) (lf 9076870068535266164902) (lf 131954818023496)) (node (lf 106113677910173) (lf 1477224663142154248) (lf 2023603) (lf 106113677910173)) (node (lf 8560118009301034107016) (lf 14430150867) (lf 3440961) (lf 8560118009301034107016)))) (node (node (node (lf 11074183301) (lf 12819243183) (lf 1540282755446259734) (lf 3482023)) (node (lf 12013723795) (lf 864792845495894168) (lf 123710025097375) (lf 12886376512)) (node (lf 7969822190145161576584) (lf 869299194305118384) (lf 132507057823917) (lf 131956428636256)) (node (lf 125905692598437) (lf 1794243) (lf 9372081034554964132026) (lf 125905692598437))) (node (node (lf 22541666164741) (lf 132503030849681) (lf 123709622509721) (lf 117657945423896)) (node (lf 117110136348821) (lf 106115557138605) (lf 123709890961569) (lf 123157516910646)) (node (lf 103914654638235) (lf 125908377247941) (lf 132507192058031) (lf 139654083887216)) (node (lf 100616656707719) (lf 16040730831) (lf 1148553160883421374) (lf 100616656707719))) (node (node (lf 7379454313395251101828) (lf 12282388627) (lf 139103322218715) (lf 92369580261406)) (node (lf 100615582834823) (lf 69823216705591) (lf 1044961022799544484) (lf 1736899)) (node (lf 1318945) (lf 127008023109831) (lf 132507192107241) (lf 1318945)) (node (lf 92919941079177) (lf 132505178595473) (lf 3522841) (lf 92919941079177))) (node (node (lf 113811198697607) (lf 105015642742935) (lf 9298154428528259072156) (lf 16107044899)) (node (lf 1253401) (lf 140200551833759) (lf 128108608659625) (lf 15034122336)) (node (lf 106113677910161) (lf 119311039013061) (lf 1859795) (lf 106113677910161)) (node (lf 1925293) (lf 14430134419) (lf 3539273) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2220cc34f0831 0xa12140c2810aee 0xbcc102428984ae 0x181420f42e985d2) (w 0x1a23a1c5d90baa 0xa6413547458762 0x10aa3a4c2c10e8f 0x18123a5c5890952)) (q (w 0x186c27546058c4a 0x107c2e8c6070ba2 0x17b23a6c34f036e 0x1d462ec874f8c4a) (w 0x13c23a9c22d0101 0x4023aac5770b02 0x1cc047475781a2 0x16da3acc3a300da))) (q (q (w 0xd223adc5750af6 0x102c206851b0042 0x1d761fc85950b4e 0x4f609e80990261) (w 0x1d7e20d86050bb1 0x1d8e0218761820a 0x1d962d3857b0819 0x10ba3b3c5930b4d)) (q (w 0x15d421947698b12 0x125c1a9842d885a 0x30419d840e8867 0x1acc28d86aa8ed7) (w 0x146c380476d8d62 0x169a3b7c7070e12 0x60c33847718ae2 0x8123b9c7210db6)))) (q (q (q (w 0x1a92173c2e705e2 0x16aa3bac6a3088a 0x2ec20647778b26 0x1dee28d87668ef3) (w 0x1b743bec6d90da6 0x1dec34a477f8db6 0x1e0634b869b0d32 0x1bfa3c1c2c30eed)) (q (w 0x1bc23c2c6f3088a 0x1e163c284470886 0x181a3c3c2f50b75 0x9d23c4c61b0c3e) (w 0xd64218478b8bda 0x1e3e199840a8f1b 0x1e4637d84470e45 0x10b23c9c5930b51))) (q (q (w 0x1e5e24c879586b6 0x8123ccc57704d5 0xccc209479b8482 0x1e7e12683268f3b) (w 0x16ba3d0c3e90995 0x2ec38547a38a36 0x183c30147a58d6a 0x7e60fc838f0bd6)) (q (w 0x17ae058825b04d5 0x16aa301c24d063d 0xfdc206460f8586 0x1ea62c582848f4f) (w 0xc7a3d5c2f502b5 0x1eb6161819b05d2 0x8123d7c2cf0b55 0x11dc20647b18b2e))))) (q (q (q (q (w 0xe241d2838a8f67 0x1ede10482048f6b 0xa023dcc5210b5d 0xbe410247bb8372) (w 0x1aa40c8869e85f3 0x1c340c886ce8f7b 0x186631286188f7f 0x1302312c59508b1)) (q (w 0x11ac3bb47c188de 0x5f425084c88f87 0x1f1e22984c48f8b 0x11623e4c3c30aa9) (w 0x191a094c4010252 0x12843d544018b92 0x2cc09047ab8306 0x164414347cb830a))) (q (q (w 0x142c12681f48f9b 0x61416483268f9f 0x1f4e23a879c8fa3 0x178e2f186210bed) (w 0x137a258c4570961 0x18842fd45f78672 0x164c2db45fb8c26 0x137c10a85308c27)) (q (w 0xb34102462189b6 0xb4410247d58576 0x96c05142bd857a 0xbdc108820485a3) (w 0x95c144826d04d6 0x182630b860885ef 0x16542c247d78be2 0x1f6e17283208fb3)))) (q (q (q (w 0x15a41dd85250745 0x159a3eec32b0ada 0x8123efc56d041e 0x1f5c13c47e18b36) (w 0x177e2e985de8faf 0x23f1c0c90209 0x1e2a000c5cf0b9a 0x87418f45cd8baa)) (q (w 0x87419145cf8446 0xea4299478b8446 0x4123f2c5690ada 0x95c13447e78082) (w 0x17a62e985e88fd3 0x8122e9c5d30be5 0xacc10245f3837a 0xb2c15c82048fd7))) (q (q (w 0xb2e09284588573 0x17f23f6c21104d5 0x1fbe2ed85fd8c3e 0x9ea3f8c52909b9) (w 0x17923f9c2e30196 0x1fd62ed85e58c3e 0x1f823fbc7d70839 0xb6c13d47e18a32)) (q (w 0x1fee2c985b88ff3 0x198a13dc2d904f5 0xd1426f4663819a 0x85c15382d48ffb) (w 0x17542f682788fff 0x4122f6c0cb0bab 0xd1420947ef8fde 0x200e09281469003)))))) (q (q (q (q (q (w 0x1612402c3f7085d 0x202155c2ad0556 0xafc3f54081844a 0x1fae10882d4855b) (w 0x15a2403c3f7081d 0x107a404c56d0752 0xab2405c34f091a 0x203619283210476)) (q (w 0x16a42be820904d1 0xc07a480f841e 0x15241024811800a 0x205624b842a9027) (w 0x10aa40bc437100d 0x10c240cc3fd0922 0x206e2c880e907fe 0x2076193820904e1))) (q (q (w 0x164417784990b75 0xb0c39c82ac903f 0xad416282049043 0x208e25085ba856b) (w 0x7f412c81af04d1 0x209e015811e904b 0x2dc090801504d9 0x9f62f7827c9053)) (q (w 0xad2415c23d0649 0x20b6192832705d6 0x8f410282b50fb5 0x9f23edc82d048e) (w 0x132a13ec2e301a6 0x20c6237882f87c2 0xc84193824705cd 0x186e30f861a9067)))) (q (q (q (w 0x132241ac49b0991 0x19c241bc3db092e 0x20e638a8741091a 0x20ee08f80130235) (w 0x1faa41ec45b0825 0x1fae136826b0542 0x9aa41fc21d0649 0x91c10248418afa)) (q (w 0xc8419382e505d6 0x21160e382829087 0x16ac23584710189 0x812423c0030012) (w 0xbbc141484985ca 0x914049484b8b16 0x10dc402484d8326 0x4c00a8270909f))) (q (q (w 0x9fc01981cc90a3 0x146c2d4427f8446 0x21562d4873890a7 0x215e389834f0ded) (w 0x964193821f0f6d 0x20723dbc26b04e2 0x2ec207481d857e 0x216e2c0826c90b3)) (q (w 0x132a42ec3f710b1 0xfa42b6485f8752 0x124421648618a0a 0x219624c842c90c7) (w 0x133427d858d09e9 0x21a6022837890cf 0xa1a435c23d0559 0x17043a0486d8396))))) (q (q (q (q (w 0xc9417582ac90df 0x34c3374871864e 0xa8418248738d86 0x150c29d81ce860b) (w 0x21d62c585b90506 0x9b217cc2fd05f1 0x89c14148778356 0xa24111828690f3)) (q (w 0x165c102887b84ae 0x163c422487d8ae2 0xa2443d8304908b 0x21fe2e086d8860b) (w 0x1da23f6c7ed04d9 0xc07e48818932 0x8741404883800a 0x221e17c8288910b))) (q (q (w 0x9ac43d82f70609 0x162c44342f784ae 0xbbc2c58288860b 0x221e3f085b88513) (w 0x103c444c339035d 0x8d439e488b84da 0x2407b42358c5e 0xb9c19240f781f6)) (q (w 0x1032446c18301f7 0x170435a488f88d6 0xb1c15b82049123 0x7ec10082d69127) (w 0x224c11087fa912b 0x22662be85b8912f 0xc9244dc4cd09dd 0x103a442c2eb110a)))) (q (q (q (w 0xbb4140489d802e 0x16ec2a187e0913f 0x172439f48a18b7e 0x172439e48a38b8a) (w 0x19c406986c4914b 0x21c44358842914f 0xafc123832690d7 0x22a62bc84e090e3)) (q (w 0xbec2dd48ab8b4e 0x16a2456c7e1040a 0x9ac3db857d0a26 0x16fa3dbc2c30642) (w 0x3f22dec5bd0ae2 0x6ba07ec25704b6 0x1d4a2dfc01b0426 0x743a247538796))) (q (q (w 0xbe01780808e8b 0x1552040c5190b3d 0xcac1b745558a2a 0x154628a855086df) (w 0xd9a2a7c5150a9d 0xcac1b543678656 0x133e19784ce86d7 0xd2a1b4c32b06d1)) (q (w 0xca41a3434b8652 0xd261948348868f 0xdb2219c43d0865 0x14542a9436d8656) (w 0x14be289852e8aa7 0x14b2298c5130a61 0x144c299452d8a26 0x167e28a87c88a67))))))) (q (q (q (q (q (q (w 0xa222d0c5a10ffd 0x10ec42e4289851a 0x2ce05987488f93 0x1e5a288c5110a71) (w 0xa643e54539887a 0x1e5e066880a8e93 0x203a3e5c0d30ff1 0x7fc3ee47f9859a)) (q (w 0x1d761cf875c83ff 0xe3a3acc00b0eb1 0x187c2eb438f8c02 0x177630b85dc8baf) (w 0x3a1c7c623071d 0xcb400743998732 0xca6194800e865b 0x3a195c32b001d))) (q (q (w 0xe4c007432f865e 0xe7e1cf800e8727 0x3a300c68b001d 0x1b7c00746178dca) (w 0x188e364800e8c3f 0x3a345c6ed001d 0x1ba400746c98dde 0x1b86370800e8dbf)) (q (w 0x3a35cc6b9001d 0x18ec00746e58dce 0x1b8e371800e8c77 0xe8a007c6a1001d) (w 0x1c1d1400d801a 0x2e00583a2800f 0x225a1d1c3950eb9 0xa5c3d646a1861a)))) (q (q (q (w 0x1ba600187588dcf 0x1bb600580070659 0x1bbe1fd875b0a82 0x1484377849d0dd9) (w 0x1d941fd83f90a26 0xe32376c46b081a 0x1bbe1f485050672 0x9b43f68015035d)) (q (w 0xfa419e838c8eb3 0x34c13b475d8a0a 0x147c16a476585b6 0x9c413684dd04b2) (w 0x1eb628381a310b6 0x1f7628e83e50acd 0x1ffe249849d0015 0x14bc405c2170b55))) (q (q (w 0x1fb416a826a901f 0x9b216ac57d0b36 0x1ea242ec1a304b6 0x142c1c547a985f2) (w 0xd3c356489787d2 0x8ac18146a38d46 0x22be2c986130b76 0x1d02458c1a104d9)) (q (w 0x203c2d348b38b8a 0x22d61ed84c0901f 0xfec19448b7893a 0x22ee20987791173) (w 0x224c35082f30649 0x8ec12288488d43 0xc92424c3270642 0x224c11d88bd85d6))))) (q (q (q (q (w 0x1a8419048499092 0x87c114808a8d43 0x230600f8268917f 0x814412c82504b2) (w 0xc9c19087f9043e 0x16fc0a548c38f6e 0x85429748c584e2 0x16ac13488c78766)) (q (w 0x23262b885770b52 0x16bc2d5820f0f61 0x232e2c985ba8f63 0x6ba461c2c31185) (w 0x9a4135801f042a 0x23362d785ab0afa 0x209612c882504d5 0x233e122823b0409))) (q (q (w 0x41a468c57b0861 0x162446540a98152 0x235614687e891a7 0x234a46bc5970b55) (w 0x1b246cc4ad05ea 0x8c1a448db8762 0x2fc20648dd875e 0x23861d985aa91bf)) (q (w 0x1e3a471c3530e95 0x3431148e588e6 0x1b22473c0070016 0x23a639d80070016) (w 0x412475c28d0509 0x3c436448ed808e 0x23c6065827691df 0x1e4a3cac0ed0f29)))) (q (q (q (w 0xd6421548f38a46 0xa3413548f58b1a 0x10e421748f784ae 0xbfc46548f987ee) (w 0xc7c15f88a091f7 0x1a2a47ec28d05de 0x9c247fc0f101d2 0xb0432d49019042)) (q (w 0xb0c47b49038586 0x1d042568670920b 0x24261618792920f 0x1fa614682c30fd1) (w 0x9bc485c57d0b55 0x16f2487c2c3121b 0x1e0c33b49118a76 0x1042489c6810d06))) (q (q (w 0x95c475491587ee 0x245e011832891d7 0x6ba48cc1c70515 0x170c396491b8a46) (w 0x340058616923b 0xf1c251891f800e 0x148c17487fb1196 0xb0c2c487930a42)) (q (w 0x1c9c2e1872b0e5a 0xfdc21c878c9243 0x24962c888ea9247 0x1b72493c0c10d15) (w 0x1fd40ed49298b86 0x170c385492b820e 0x24be11e8204925b 0x1b6a473c6d711cd)))))) (q (q (q (q (q (w 0x241c3c349318b96 0x9e23c3c7410ce2 0xeb423e49338196 0x15043094935881e) (w 0x24e616688f2926f 0x24249dc3b30f25 0xcaa49ec07707be 0x172c369493f801a)) (q (w 0x228412383229283 0x25024a1c2f502ee 0x24862e387291242 0x13c213fc27f0869) (w 0x22824a0c53f038e 0x162c17788fd048e 0x1c00586e091fb 0xc7a388c711001a))) (q (q (w 0xc7a4a2c28d05d6 0x1c3a4a3c28d05da 0x20c04749219242 0x2c43f6888a8107) (w 0x10c2445c76b04b6 0x25262c8835b01e2 0x164c49c82f90b75 0x25361fb84349297)) (q (w 0xde24a7c2e91141 0x221a1bcc5db0bfa 0x221e123823d05d2 0x23da4a8c2f50b79) (w 0x75a4a9c2c1017e 0x5fc1914955836e 0x14ec404495784a2 0x256629d88870a02)))) (q (q (q (w 0x23d621c83f711e9 0x32c08287510fe5 0x14041ac838a8fe7 0x103c1d6834892b7) (w 0x14058895d881a 0x25862cb85a892bf 0x234c309822b1159 0x1fd40eb49639272)) (q (w 0x1f5429185a892cb 0x2c48b4967840a 0x25ae003834892d3 0x22823dcc4730f71) (w 0x178c185496d8602 0x1cec00688e88bc7 0x185630a84b88e77 0x7643fac7f50209))) (q (q (w 0x25be239800a91d3 0xba2497c247125d 0x15f413649719272 0xba42a485bc92e7) (w 0x24fa4bac2bf055a 0x1b7a49fc35306b6 0x25de39a800d0016 0xe324bcc0b10655)) (q (w 0x9641374337866e 0x13bc11381cc92f7 0x1ed41fa41cd89ea 0x145c26743f58716) (w 0xe2c00b8382899f 0x1ed6058840e8a2f 0x1542460c8c104d5 0x234c309897d8456))))) (q (q (q (q (w 0x206228808092ff 0x26061ad80f10859 0x52a4c1c3ff0659 0x150c2dc498580ce) (w 0x14842398766930f 0x1f8e2ef87e29313 0x9ba4b2c1b312c9 0x246c13444098812)) (q (w 0x15c42bb85a91182 0x262e1d783489237 0x4604980110121 0x127c4c6c3d70991) (w 0x26461e0836e931f 0x264e02980b70241 0x1fea4cac81d05d1 0x11ac20949978b16))) (q (q (w 0x266e28d85a69333 0x47c063800900bd 0xbbc2c586a0933b 0x224c49788bc8d43) (w 0x21b2421c843056e 0x14ec443486d8b1e 0xac08e48878b0e 0x158c3c9499f850e)) (q (w 0x1fec2a18893063e 0x2686027832c8ac7 0x268e21783c106d5 0x269643882e90641) (w 0x6ba464c91b1191 0x48248dc02309ae 0x22224d3c11b0052 0x216c26f48898676)))) (q (q (q (w 0x26ae3f681ae9353 0xfe420849ad84da 0x147c0d484dc935f 0x26ce26684dc9363) (w 0x10c243cc22b10f1 0x25c42b149b587ee 0x26de1e7856a8ac7 0x212a20fc34f083d)) (q (w 0x71e0e385491132 0x1dda44cc033039d 0x102a4dcc2c908ee 0x21e43f049bb87ee) (w 0x26f617c85bd0b76 0x102a4dfc01b0115 0x1e9a4e0c4410672 0x181420e49c3886e))) (q (q (w 0x271e10e81ce938b 0x11ac2d749c98502 0x27361f4856e9397 0x1302424c1931091) (w 0x274624b89cf87ae 0x10724e9c3e90991 0xa5c3cf49d581a2 0x275e26685848f3f)) (q (w 0x276620580210819 0x9c4135825b122d 0x27762a185bc93b7 0x277e2de822d02b5) (w 0x104a4f0c4430ef1 0x131a4f1c0bd0676 0xd5427749e587de 0x161c29d85b693cf)))))))) (q (q (q (q (q (q (q (w 0x27ae24e85bc93d3 0x125c4c649ed8a82 0xa94160813693df 0x27ce28d879293e3) (w 0x16ba4fac58d0861 0x5ec08d49f78592 0x27ee02c811c93f3 0x16aa3c6c58d0f19)) (q (w 0xa5c13849fd8592 0x136420849ff8346 0x103a501c9cb1403 0x11ac5014a058672) (w 0x281e1af81cc9407 0x28262a084af0b79 0x14a42c982c70b51 0x28361ee84c89417))) (q (q (w 0x283e21783c10861 0x103a508c1910235 0x1032509c40d075a 0x17f41ba4935926a) (w 0x285e0c584c6942b 0x10ba50cc4690825 0x14ba50dc42b006a 0xcc2184a1d875e)) (q (w 0x146c2908348943f 0x288e02181049443 0x25f62db897d0b75 0x2896026829d03e9) (w 0x289e1fb843911c9 0x16aa514c0b50f65 0xb1c2d54a2b854a 0x28ae5158130945b)))) (q (q (q (w 0x286a4b1c58912c5 0x16ba517c5710af6 0x644262485f90be 0x28ce24d87949463) (w 0x51a22bc4570f8d 0x15ba3e3c18b0582 0xce42094a35849a 0x28a51cc0bb146f)) (q (w 0x35c055825b07fe 0x258628d89608147 0x14c251dc21f0ad5 0xfec5024a3d8432) (w 0x18962488624947f 0x2906249859908b1 0x290e1de83bf0b79 0xcaa522c3f91481))) (q (q (w 0xe942654a479436 0x292e2bd85a69493 0x29361d283a90816 0xe0a298c2170a61) (w 0xd4c1ec85050672 0x29462a28568949f 0x159a0e9c1d30a1d 0xdac2154a538a82)) (q (w 0x11f41cd844d14ab 0x290c2b54a579426 0x28e62228a3894b3 0x1e9e05d843b0f4d) (w 0x10ba4ddc3391375 0xfa41c64a5b87fa 0x297e0568a3e94bb 0x47e06f804f023d))))) (q (q (q (q (w 0xa2a4cfc0df133d 0x11ac2054a618b22 0x2996235876694c7 0x2012533c0bb04d9) (w 0x2ec48248058b22 0x29ae12b826c94d3 0x29b60d180ab04d9 0x29aa49bc49d126d)) (q (w 0xd2a537c28f0346 0x29c61c18517075e 0x2c003800d0c3d 0xd944c14a738e0a) (w 0x260e2c6842d085e 0x9a22a9c2210aa5 0x1e6a53ac1a304b2 0x8e40fa479b846e))) (q (q (w 0x161c2774a77837a 0x248e2c6892294f3 0xb7e16f82e103f1 0x18ea170c0230359) (w 0x1914003800b001a 0xfec05882d08c77 0x117c1fe86248c8b 0xaa615481368c4b)) (q (w 0x29ee1eb83e10015 0x9da4cbc2f9132d 0x81253ec74f01a2 0x16ac2d382170542) (w 0x1cd4003897694ff 0x7c00981ee92ef 0x2a0e15481569503 0x2a1602c84450241)))) (q (q (q (w 0x1e3a295c52b09c1 0xf2c2a8478f88d2 0x30445843cb845a 0x22c62e186828aa3) (w 0x1daa543c5c10cfd 0x12042de4a89888a 0x1a0428d867c9517 0x2a3e23587a6951b)) (q (w 0x2a462c484991195 0x2a4e2f7861b09d1 0x2a56237852f0b51 0x1a0c33f8a8d0ecd) (w 0x19e423585c50b92 0x146c54389128d07 0x19e433e846b1396 0x19e634186770586))) (q (q (w 0x281233ec1a90fe1 0x1e4a341c3f70872 0x19dc33f82c3151a 0x19e433d85cb0b8e) (w 0x19de33c867b1162 0x19e629d85870ff5 0x1a0233dc5351515 0x2ec54246778cee)) (q (w 0xfec445467f8322 0xa5c1598a748d03 0xab4174882a9117 0x1042415c9a510e2) (w 0x62c26548b18672 0x244e1f4844108da 0x136a0cec19d03ed 0x111c3d049a58752)))))) (q (q (q (q (q (w 0x29d62bd84108f43 0x132a542c5431125 0x6445188a87877a 0xfa422084ca9517) (w 0x19d633b8674951b 0x48233bc20f0a5d 0x155254bc29d00a2 0x2a662b4856f077e)) (q (w 0x2a6e29083e50add 0x132242fc46f10bd 0x223a54ec18f07de 0x28f254fc3f7086e) (w 0x10f45194a3d876e 0x26ee21c89ba9467 0x1bba52fc44514bd 0xe9c52646ef8882))) (q (q (w 0x29de2818a76949b 0x29b2527c439149d 0x118c1d14a6d8536 0xb562c982d48747) (w 0x21aa550c43d13a1 0x2ec45d486b851a 0x252e2c5894a9177 0x25fa4acc58712b1)) (q (w 0x163c0e3497f8b12 0x26f62c589bc838f 0x13ce279857309ed 0x257a27bc25b14d9) (w 0xe5c4ac495f87f6 0x71e17e81c692b3 0x280217ec19b0fd1 0x16ac2d7890d0af6)))) (q (q (q (w 0x280605f82cf08ee 0x15144b4c00d12d1 0x79c0f1837f0ada 0xebc0d7852f0692) (w 0x104413582050046 0x165c2ca8215081a 0x16bc28c857b0afa 0x2fc16787af121a)) (q (w 0x5e409c41e388ee 0x6bc0a4814b000a 0x119c3d741498b7e 0xebc2d741e78b2a) (w 0x119e1f584ca86ff 0xd222dfc58b11f5 0x23ee509802309ae 0xcb2536c0bb10b2))) (q (q (w 0x160c00a8759009a 0x2a961a784e69547 0x1cf2553c0d10205 0x247438c4aa990de) (w 0x2aae246866c923b 0x16ba48fc727123d 0x247a556c523059a 0x2282557c45f08de)) (q (w 0x184c2a1821714fe 0x169c290891f0926 0x1c9c49b8aaf0eee 0x110426047278b26) (w 0x35c3644aaf87d2 0x171c39f4ab181c2 0x2400180c69567 0xe3c306848e956b))))) (q (q (q (q (w 0x123e0608978871f 0x123c208837b0819 0x35c055811a86f7 0x2ec4d58a668157) (w 0x110c0c881208c1b 0xab40de8a5692f3 0xc641d0888303de 0x276408e893502f6)) (q (w 0x15dc02880030242 0x9c416082c304ae 0x160c54480bb0342 0x1aa4d5c2990aa2) (w 0xed62018025076a 0x1cb4360827d0cd9 0x1cc41a783730bfa 0x15ac1e787150df2))) (q (q (w 0x6f411385b90a1a 0xd0429988210366 0xed42088331068a 0xc3c18c81ef03ee) (w 0x15dc028818d02f6 0xb0c15f82570afa 0x2ec0d082710582 0xa642a885831512)) (q (w 0x934554427d8876 0xd0616183250b72 0x7ba1b9c73905cd 0x1454156879b044e) (w 0x15f42bb8340876b 0x220c1b98259076a 0xafc161855104ae 0x9f408c81a104e2)))) (q (q (q (w 0x2ec02889ab0876 0x11f4208427d8532 0xe4c1cf83290683 0x220e1a4841086e7) (w 0x121e24384850e2d 0x121c33484830ce5 0x19a62e3873c890f 0x1d0239ac5c70e69)) (q (w 0x1ce441589ab8b86 0xb0c14c882b8cd2 0x6ec4104a578222 0x13408c831903de) (w 0x68c136858306e6 0x9f414c80bb09ee 0x13de52b82c10586 0xe7428983f10ad5))) (q (q (w 0x6ec28682ad072e 0xc640f781f70386 0x13408c83b5031a 0x9b42c1825b06e6) (w 0x111413e82990176 0xe5e16082b30586 0x26aa1cec2c30e71 0x2ade2dc83b58586)) (q (w 0xe427683c306cd 0x6ec5128ab7045a 0x2ade2ba857b065a 0x8b42a283670071) (w 0xe5422688829573 0x16f41da4abb8966 0x2ae4117807f1576 0x19a203fc1bb0a1a))))))) (q (q (q (q (q (q (w 0x6ec512807f14ee 0x10ec2228ab706e6 0x1e6c15682c10586 0x13dc159827d073a) (w 0xa6408c830f02f6 0x220a03fc0bb14ae 0x191409a839508a6 0x5ec03f83b587f6)) (q (w 0x9f414c80bb0232 0x295c16082b3088a 0x2a8c1b9407f89ee 0xd241a041198176) (w 0x46407d83b48683 0x1e6c03f8115009a 0x295c27b8397073a 0xafc16182b30582))) (q (q (w 0x111413e82990176 0x183c231896e80ff 0x13e419583630cd2 0x8ac08a81f50a1a) (w 0x173c11b831f064e 0x15dc4ff84450406 0x9ac12d85810afa 0x81207dc2990176)) (q (w 0x96413e80fb0e6a 0x1fc138819b04d6 0x215207dc2990176 0xa64135857d0a26) (w 0xd02101c0bb00fe 0x24721a0c3910736 0x934101831f05d2 0x27fc138819b01f6)))) (q (q (q (w 0x1fe14c80bb00fe 0x3ee05d89ff0e31 0x1534259420380fe 0x16142dc85bb07f2) (w 0x25d4450850c872f 0xd0455d439d857e 0x15ec2bf83968683 0xb04161839d0682)) (q (w 0x6ec0f742ad855a 0xe5e16187208683 0x3ea03fc07f0406 0x289408c40fb872e) (w 0xb0c13e829903ea 0x48208cc1a30582 0x257a0f2c31903ca 0x68c0fa811900b2))) (q (q (w 0x2ec14c807f03ca 0x7961b783f48233 0x1343cd83410409 0x96c49a83730742) (w 0xb0c15982c10b06 0x2ec138826d057e 0x80e03f827d0532 0x7921a0c32d06e5)) (q (w 0x81411381bd0fca 0x35c49a83a10736 0xacc1a083fb12be 0x66c0d1827d0586) (w 0x6343a481e103ba 0x77c08e80330242 0x1fc14c80bb0406 0x276c3e480fc83bb))))) (q (q (q (q (w 0x5ec01981dd04d6 0x2ec0ef8121023a 0x776101807f0532 0xa6418f82e91551) (w 0x66c49a83a10f36 0x68c1a487cf04b2 0x269c0c281dd1426 0x160c2078329009a)) (q (w 0xa64135825b00fe 0x16a405d820304fa 0xd2402687cf0a5e 0x96c509840f0652) (w 0x2ec135857d0b06 0x68c03f827d0532 0x77e0ee82030336 0x170c39c82ad0e81))) (q (q (w 0x19a43e78a6d0aea 0x98407d827d01c2 0xc3c0bd81a30586 0x4640f4811d0242) (w 0x2ec10181dd03be 0x19a20f0c07f0532 0x7841a0895f0f9e 0xb0c160811903d2)) (q (w 0x80c0d181dd03be 0x2ec13e807f01f6 0x1454409407f8532 0x131207dc58709f2) (w 0x10dc5314119950e 0x2c442e895e83bb 0xa4016842c83bf 0x16341ac881883c3)))) (q (q (q (w 0x80e0c0815683cb 0x9861f383dd000d 0x9f640785290b4d 0xab606681690209) (w 0x7e2000c6750001 0x19d416f41f98cea 0xd0622684b285bf 0xdce37c83d30c5d)) (q (w 0x34003800b0dc5 0x171c32343978e3a 0x164c4298642873b 0x171c32043a18586) (w 0x191c3c1863d08d6 0x3a421743a18742 0x15ba1dac3ff0b22 0xeb41bf43f58a36))) (q (q (w 0x13de54287fa86ff 0x560fa801503e1 0x132a28ac57d0b4d 0x52a33ac191087e) (w 0x201239ac219042e 0x14ec1f947cf81c6 0xc8a402c3bb06d6 0x13d2409c217041e)) (q (w 0x20662c681c306ca 0x104a035c21900d5 0x215619d80b9088a 0xcec20980130709) (w 0x25d6147855092df 0x106a512c0c10821 0x13c252bc48d019a 0x160c42c4a6d89f6)))))) (q (q (q (q (q (w 0x269c13589db14ef 0x171c1cb4a858176 0x2a8e16185a8950f 0x144c28c87390d5e) (w 0x59e0b381048d5f 0xa120ecc1b703b1 0x183244cc2831132 0x19fc03f4a899512)) (q (w 0x2ade0c984ca8cff 0xd1a55dc5870b71 0xb8426d40218042 0xcc4134abd89ba) (w 0x95c148860c904f 0x2afe23684c68c1b 0x144e28985190b4d 0x27620eec3f703b9))) (q (q (w 0x23228cc46b07ee 0x11ac382408d80da 0x172c39c871d0a26 0x208a289c6af0dae) (w 0x1d32357c58b05fe 0x15dc13446d781a6 0x1c7601b8a1e8e0b 0x46a20cc6050831)) (q (w 0xcc441e4739816a 0x287e018836a907b 0x130a560c01f0359 0x2b0e236849b086e) (w 0x20024fbc47113ed 0x61439c4801817a 0x1cb42c587268e73 0x1c9e36087190e56)))) (q (q (q (w 0x312562c4a113c9 0x31648287e9003e 0x2332563c7730641 0x14141fa4ac98586) (w 0x2b2e2e086c287eb 0x1b14338828d113d 0xb3c2c9865c913f 0x252a566c7a31336)) (q (w 0x1e0c363494b8a26 0x17043584acf8d8a 0x250c16288a095a3 0x1ec43c5828a9287) (w 0x144c2d583230ae2 0x2b562e2869e95a7 0xc1628982910609 0x2b5e28083e90705))) (q (q (w 0x1a2a56cc5c90d61 0x1dec3584adb809e 0x2b7635986b50d56 0x192a56fc2c3064d) (w 0x18d631a86490742 0x2b863a082890d89 0x81243ec51310f9 0x144c14282e505d6)) (q (w 0x2b962e286da95c7 0x2b9e14c819115bd 0x111c1f485050705 0x242e4858ad295d3) (w 0x29e2569c2510645 0x29e627d853b099a 0x46a575c1910995 0x144c4cb4aed852a))))) (q (q (q (q (w 0x2bbe28982f8932f 0x1c8c35487830e41 0x1df63be86da95e3 0x2bce35a89050d8d) (w 0x240257ac29904e1 0x2bcc3a049018532 0x162c17c88ca95e7 0x266c2d386c30a52)) (q (w 0x274a17cc5130b26 0x172c39149d3888e 0x2be6242867095ef 0x2bee2c582ef1195) (w 0x29b257ec53b1575 0x29b62c384cd0a76 0x2bfe2c582ef0b75 0x1ad434e8afb0d3d))) (q (q (w 0x2c062bc84da8d3b 0x2c0e2c385490c25 0x13ec26d4b058faa 0x1ddc58286d4960f) (w 0x2c1a582c5130f06 0x144c1744b07899a 0x816289820485d3 0xb9a374c5130dd1)) (q (w 0x144c37342e78a26 0x1f9628987e48dcf 0xae215ec5130579 0x144c31042b98a26) (w 0xad628982b48c43 0x20ca416c5131059 0x144c43548338a26 0x2236289888c90d7)))) (q (q (q (w 0x1f52449c5131125 0x144c45647d58a26 0xbde28982f6915b 0x1ea2406c5131019) (w 0x144c00347a98a26 0x230e28988c2800f 0x233a3d8c5130f61 0x144c00548cf8a26)) (q (w 0x36289800c8017 0x258a3ffc5130ffd 0x144c4b349638a26 0x253e289894e92cf) (w 0x26524b5c51312d5 0x144c2b149958a26 0x24be289892e8ac7 0x221a4b8c51312e1))) (q (q (w 0x144c42148878a26 0x1a8628986a09087 0x24fa3edc5130fb5 0x144c4de493f8a26) (w 0x21262898848937b 0x1e6a53fc51314fd 0x144c53d479b8a26 0x986289826094f7)) (q (w 0x17ca4b4c51312d1 0x144c27b45f38a26 0x144e17a891089ef 0xc84584c5491041) (w 0x1a2a585c2f50b7a 0x1c00740d581aa 0x7e416e838e961b 0x2bc436841f985be))))))))) (q (q (q (q (q (q (q (q (w 0x162c57785ba85bb 0xe3e006868a85bf 0xf841eb8a7b000e 0x161c2a3861295e3) (w 0xf841eb873a961f 0x3400586e49623 0x8dc15a46e5800e 0x340058b0c856b)) (q (w 0xc9c12082e89627 0xba42dd4b158642 0x67c28f84e2962f 0x2bbc4504b198a0e) (w 0x9643cd48a18b16 0xb0c138826b0dce 0x180e4b886028dcf 0x1806003800d0c01))) (q (q (w 0xadc174879b0649 0x180a4b8cb15058e 0x6444b846038586 0x222c2cb8a9492e3) (w 0x8dc3fc879b0f62 0x1e7e1618adf0f3e 0xc9c19082e50f35 0x224c3cd88bc952b)) (q (w 0x277245eca95056e 0x2b7e3ea89dd8602 0x2c562bb8259115d 0x36403e8a8302b5) (w 0x26a628489a880fb 0xe3e003800b071d 0x225e2238059112d 0x232a541c5c90d85)))) (q (q (q (w 0xf2c0ad4b1b8602 0x8142c382fb0b7a 0xc044ef4b1d915a 0x277e29a85bc8603) (w 0x1a5a180c3011639 0x2b7c3bb4b1d8b92 0x22e03a808a95bf 0x2c7e11c82430409)) (q (w 0x1aca590c6350c71 0xf0c2db4b2395c2 0x12ca592c36f0782 0x2c9e46587fb078e) (w 0x2ca625384af11cd 0x2cae2c385490ff5 0x15b24d4c1a31351 0x1802596c3e90a16))) (q (q (w 0xb9410246018016 0xb0c420860e965f 0x14243cd81f69083 0x2cba598c1a31116) (w 0x170c3544b2f85d6 0x7d428381b09667 0x111c08f4b3583de 0x2cde1ed84c6823f)) (q (w 0x266c283851b1601 0x2ce649783229603 0xad654a82b51059 0x95c3f68ae305ed) (w 0x1fc60cf87f0905b 0x1f8254ac53f09e1 0x17444ea47df8fbe 0x2cee24f8b368ba3))))) (q (q (q (q (w 0x15aa59ec3a9098d 0x141c26e4b3f8a8a 0x6443cf4b418a36 0x1f542bb8b1a9687) (w 0x1a2a58dc27104da 0x22ba026c051009a 0x9c415d82c31636 0x812028c26d0aee)) (q (w 0x9ac13882590336 0x26a442e83289637 0x2234108832690bb 0x174c13b49a98306) (w 0x9da5a3c60b168b 0xde40824b498e9e 0x22b64b688ac86f3 0x11ea15ac18b0569))) (q (q (w 0x68c382496d889a 0x35606c80d48e0b 0x1a2a06cc1b304f1 0x2852072c0e501d6) (w 0xf9426540eb869e 0x2d2e1f1856e942b 0x51215ac2930569 0x1f5c20d4145824a)) (q (w 0x2d3610f87b08faf 0x16ec5a7ca0b05d1 0x16e41e388ca96a3 0x12fc4664b538b26) (w 0x1f9a5aac2c31186 0x173c44c417582ea 0x83c17447e78506 0x6143e887930642)))) (q (q (q (w 0x14f42794b578592 0x2d6e29182e896b3 0x16a418f852305cd 0x197e0c1865e96bb) (w 0x1e4a108c2110359 0xdfa5afc67916b6 0x8c1708347058e 0x146c27d84db09ba)) (q (w 0x6ac26f42e1899a 0xcc27a433d867a 0x2d8e449832296c3 0xcd44b483d90add) (w 0x137426d8595125e 0x146c42989610af2 0x232c2268b2689bb 0x232e2c38b4f0eee))) (q (q (w 0x36e0bd80db1109 0x2caa4b4c8cf00d1 0x2cae44982c705d2 0x9e226ec50509b9) (w 0xbf45974a939526 0xfd61f483f496cb 0x1bcc5b3c4dd0e31 0x137437d4b698e3e)) (q (w 0x25844974b6b8e5a 0x2d661aa8b5896db 0x2dbe29d853d0e75 0x279a5b8c5230409) (w 0x150c4cb49e78a7a 0x26ce27d89b296e7 0x2dd61eb849f0981 0x2dde02081731255)))))) (q (q (q (q (q (w 0x16fc25384af12ed 0x149c23c85a68b7f 0xf601e810488f3 0xb4a5bcc3a9101d) (w 0x2de42d34b7b8542 0x236e00e88da96f3 0x792035c3b700d5 0x95c4ba41e5887a)) (q (w 0x1f3e21d87ce92eb 0x2d6228cc4370a31 0xa6433f4b598a02 0x2b160c08ac48cff) (w 0x1b9a0bcc1791585 0xa5c30146e7852e 0x25062c789408c07 0x258a4f3c50113cd))) (q (q (w 0xa5c5984963895a 0x1e7e14b879e9587 0x2d0a3edc18b0fb5 0xa4c45e4b31853a) (w 0x2c5612b8b14917b 0x2ae203ec00900f9 0xbd44a14ab98a7e 0x2c2e0c18b0a9287)) (q (w 0x1a820f1ca0103c5 0xe6c03e46a1852a 0x28061138ab880fb 0x2a9a55cc4a11615) (w 0x11c44664b0b808e 0x165c5b848cd859e 0x15b25a1c5ab0b5e 0x2d025b8c3d90a8a)))) (q (q (q (w 0x19dc1934b418346 0x15f414546778b52 0x6a443e428b8ae2 0x21f612b885304d2) (w 0xdfc2b3853f0fa9 0x136c0d5834707ca 0x146c27d84cd1366 0x2dfe2508ade96fb)) (q (w 0x210a470c8e10f25 0x12744c64843852a 0x2e0615d8824931b 0x19e633c822314d9) (w 0x24342cb82150291 0x15b20a4c1e70b5e 0x1eba486ca7f043e 0x52616784710292))) (q (q (w 0x230a167cb030fa9 0x2c325c1c1910532 0x2c3624987ff001a 0x25dc249845f05f1) (w 0x2bde2e28af6970b 0x8125c3c5c50d69 0xcba46bc7d511ae 0x2e26005800d000e)) (q (w 0x1c7a5c5c5790b55 0x4025c6c5c90b96 0x1d0c0804b8f8ebe 0x2e462ca880e8e87) (w 0x18025c9c5950b4d 0x1eca5cac46308e6 0x2d4a3d9c0af07f6 0x2cac3bb4b9785de))))) (q (q (q (q (w 0x2e6e00f84129733 0x2e76191823b0f61 0x202e2c9880b0ecd 0x52a233c44108cd) (w 0x56a031c063017a 0x29ca05ec49f00ee 0x17da5cfc45f08de 0x24a5d0c4cd09fa)) (q (w 0x2e8e03b815b077a 0x2e96293833f09c1 0x2d361908b4d064d 0x7c400a82150361) (w 0x6c610f8204802b 0x2e9e23584710ca5 0x23921d2c3a50691 0x29ca472c5211496))) (q (q (w 0x2d4c5cf4ba987ba 0x28de2208a369757 0x159628a85650ea9 0xcfc005800d0651) (w 0xcb42084755868a 0x2c003896b001a 0x2eb60c58b4c92d7 0xb2a01ec0cf0079)) (q (w 0x33e23b859507f2 0x288a165c2c91759 0x344331417382e6 0x118c2398b1288ef) (w 0x2eb615282d28cc7 0x34196832914c5 0xe8c1f2800b000e 0x11ac3d084cb0232)))) (q (q (q (w 0xd2453147a18886 0xc9c1118892975f 0x162c5cb4bb1864a 0x15d42bb8a88972f) (w 0x2ece0d7826e9513 0x2ed623183f90815 0x1752559c5c31565 0x2cac5af4bb7836e)) (q (w 0x1e4c5ad831e96bf 0x214c231891e96b7 0x2ee64c485930eee 0x116c2d289b70971) (w 0x169452c84b2936f 0xda252cc5bd08c6 0x34c5db4bbb8782 0x15a428d8014976f))) (q (q (w 0x5628185f3053a 0xc8a494c5cb1251 0x148c1748b5b022e 0x12c40ad41178f26) (w 0x55603a8ba302aa 0x8142a18a5915b9 0xb1c15b82e9125e 0x105425b84b18586)) (q (w 0x198436b868495bb 0x4cc00281af1202 0x24bc5938577055e 0x45c174824d047a) (w 0x148c2c98853082a 0xa643cc41178f26 0x45c59386ad0daf 0x2d7c1b8844905d2))))))) (q (q (q (q (q (q (w 0x45e3c98523082a 0x74236bc6d70ee9 0x142c1c0822f0dd2 0x12cc1f68b710792) (w 0x150c19185bd032e 0x180c5d941d1847a 0x1db41c0c7930a46 0x8141578133000a)) (q (w 0x15dc36b844903a2 0x10545af82e9164e 0x1e4c291859310a6 0x45e25b811704e6) (w 0x19842a080070701 0x45c24084850b7a 0x2c9c2bb858b0d82 0x118c202852305d2))) (q (q (w 0x2b743bb879310a6 0x26244dc8593096e 0x1db43c94117882a 0x4ce20a84b70962) (w 0x1dac08080a50701 0x1d345db86f50bb2 0x11dc336869502d6 0x180c46482991642)) (q (w 0x2c9c2ba85770266 0x118c2c9885305d2 0x12c43c985230eee 0x1c941398415096e) (w 0x12c42c9885316be 0x19b2099c415096e 0x12c44298133090a 0x4ce2c98415096e)))) (q (q (q (w 0x164c429858b0d81 0x7441748b2683a3 0x1e4c23185230266 0x105408b84b10eee) (w 0x6dc3eb4117896e 0x1cbc46587288267 0x1b0c43986970266 0x12dc20a89050dce)) (q (w 0x19bc24286b10586 0x3345c741d18b8e 0x29405d839d0cde 0x19bc0b2848503a2) (w 0x26e408b86b10cb2 0x45e2e385c30b96 0x7461268297063d 0xabe069874d16d5))) (q (q (w 0x40405289ff0e59 0x192c16c8a7d0bb2 0xabc34d807f03a2 0x812157c0d30586) (w 0x25842b4867d0a7e 0x146c26684fb16da 0x12dc15787330e5a 0x78c32e81650586)) (q (w 0x6a448e42af8d6a 0x65c128831f165e 0xa343f4886b14d2 0x78c16182af0d8e) (w 0x1ad455984870ce6 0x170c25b8415022e 0x14143a686ca822f 0x290c11c85670d12))))) (q (q (q (q (w 0x1994069841514b2 0x118c473851b0a86 0x107c36542af9312 0x15a430885050c0a) (w 0x146c157821f136e 0x121425b86d30efa 0x34c0f1865102ca 0x1a7c3ea85430cca)) (q (w 0x19e436941658db2 0x1b643ea81650daa 0x214c36941658d3e 0x59636c859302ca) (w 0x2c9c2a1846311ad 0x1adc2c58aef132e 0x24a436c893902ca 0x12dc20a81170d3e))) (q (q (w 0x277208bc5c70b96 0xadc5898205094e 0xbd450482c3058e 0xbd44c48a091772) (w 0xc040bd83a082cb 0x6dc54980c901a2 0x282c102888b0d2e 0x14d42a6872f0e52)) (q (w 0x2d4c36185bd0b0e 0x11cc4bb85bf095e 0x594358878308c6 0x66c134416585ea) (w 0x177c0ba42af852e 0x192c1bb80d10bfe 0x18c414c83d3008a 0x13821c0c957063e)))) (q (q (q (w 0xb9c0d4839d8812 0x15f45a0869b0702 0x214c5b6834f0af2 0x1cb45b5851b0f46) (w 0xaba1c0c6b50586 0x7445ae82e70afa 0xe86161824d052e 0x15a4231847316dd)) (q (w 0x146c27d87a316da 0xb0c1c087330e5a 0x6ba1c0c1650d6a 0x251c06087f916da) (w 0x1b1c579828d0fd2 0x2acc16183a10702 0x171c2e181650d6a 0xbec5044165822e))) (q (q (w 0x2774231896711ce 0x164c4c48b2915be 0x59434f89290db2 0x45e2e585c7022e) (w 0xc1a0b2c02d0dd1 0x13da17dc1fb03fa 0x1042183c2c705d2 0x82c2b543819316)) (q (w 0x10261de83c98a46 0x107e0fd81fd0605 0x2c19680c30821 0x149c3aa800d000e) (w 0x11de59787e68893 0x1d52243c7ef06ed 0x12c64cd8b010b2a 0x1cea06cc0d909e9)))))) (q (q (q (q (q (w 0x3406144b388e6 0x16fe0c887a089ef 0x13da32cc1170d51 0xe8c1f2896b000e) (w 0xc5c54684cb0232 0xb262df846b0592 0x104227bc57b0815 0x2cfa330c4e11582)) (q (w 0xade15b8893125e 0x1654330875507b6 0x169c16385790af6 0x146c354846b1396) (w 0x184a332c1170d56 0x15042c589970812 0x19be24989e88813 0x161c2de850f1219))) (q (q (w 0x24dc24e85410882 0x19f61ed846b116e 0x2b54235877b0d69 0x196633286590d56) (w 0x1fa414688c1035d 0x255a0d7c2c304ae 0x5b4335862d05ce 0x45c38c466582c2)) (q (w 0x1b5e05d87468d2b 0xf3c38d834f090d 0x15a42b580d109f6 0x8144a285450d7e) (w 0x11c1ce81a90cca 0x11cc1cb86d70c82 0x1e8c2bc857d0b2a 0x2da44298b6d12c2)))) (q (q (q (w 0x78c32a85570586 0x12bc4ee44878a36 0x15ac1ef862c895f 0x17d418582310466) (w 0x58c16d87cb0e9e 0x1afc0db84af0cd6 0x150c33c84090e36 0x118c15887d5072e)) (q (w 0x1c8c4c4877b0f26 0x146c24386d10b8a 0x45c34986550d2a 0x1cb20b1c65903c6) (w 0x60c59d430b8f06 0x243c48d841087bf 0x2e3a204c60f0af6 0x19b2243c48d02c2))) (q (q (w 0x1024052848707be 0x3441ed85450ada 0x1b0448f88d7125e 0x78c18586570c86) (w 0x165c55681af1706 0x1484235860f0b2a 0x58c32c82c31396 0x110c376872c835f)) (q (w 0x2c41c0430b8176 0x29045578131000a 0x19f431d83f90926 0x164c4c48a6516fe) (w 0xc2c14f864b1702 0xc2e139846b03c6 0xc2c1c0c5c50da5 0xc2e0d781630cb2))))) (q (q (q (q (w 0x18341efc02314cd 0x160c37686c70522 0x2ec22189e11332 0x2dcc46b440988d6) (w 0x2ab4204864b0c6e 0xf7c4cc440988d6 0x110c12b82910c1a 0x171431c86b70176)) (q (w 0x58c32c830b0812 0x2374028430b835e 0x25ac1fc84930822 0x11ac33e86ed0882) (w 0x14653289890b26 0x19f40988a45123d 0x164c23581e316fe 0x2e0402880b11312))) (q (q (w 0x9cc39680ff053e 0x45c18583810e4e 0x1460d7865902c6 0xdd414587e30bfd) (w 0x9b40d7c34f053e 0x87c27d891b0e66 0x15142b58567043a 0x1044198875507b6)) (q (w 0x270437d89e10c96 0xcc4075428b8af6 0x26cc45585db0e66 0xa2c0528267020e) (w 0x1bec46b816f008e 0x2b343bf87810c96 0x14543bd8aad0aae 0x1e8c16185950a36)))) (q (q (q (w 0x266c2bd89c113c2 0x5b40d740eb88d6 0x246c31486d504da 0x87411f821f09f6) (w 0xf6c2a2856b0ace 0x11c20883310eaa 0x18e434489c10d96 0x6520d7c57b13c2)) (q (w 0x13042b5849f047e 0x101c1ed85450232 0x99c5d288ab11ce 0x171432888d7035e) (w 0x145455681e301d6 0xb0c2ca85790a36 0x266c2bd89e10f46 0x58c235865900a2))) (q (q (w 0x3ae4498b4280a3 0xe5a0b1c2f51411 0x12c40d7c46308e6 0x2c7c52882048517) (w 0x146c2bc85970fe2 0x2944449430b8a0e 0xa8458f4375849a 0x15042b385691486)) (q (w 0xdd436885c50e46 0x141c145830b10a6 0x14408b86950a36 0xbcc58685bc8517) (w 0x3ac4c486030a86 0x27aa1efc72d08d6 0x1514396840785e6 0xf7e23580eb07be)))))))) (q (q (q (q (q (q (q (w 0x247a204c16d1445 0x183c4e585950a42 0xa2c23586ab0586 0x3445558742895f) (w 0xe41a686c10c86 0x304134839903d2 0x57c11480a50162 0x21042e780f70afa)) (q (w 0x183c3cf81d1128a 0x1aac16182970742 0x12bc1ed85450ada 0x11ac20a80eb07be) (w 0xa2c2df8051049a 0x14058888281d7 0x247c1fc8a410262 0x8040f1898916fe))) (q (q (w 0x1cb42358aad11ae 0x2cb42a1872c83d3 0x2ab446b823903d2 0x7a61c086ab08d6) (w 0x26642c185510691 0x110c4f080bb0536 0x5941b6434988d6 0x2cdc0ca8229079a)) (q (w 0xe4424e8b7f0b7a 0x235c2a283db0736 0x15b4281872d155a 0x105446b82390a8a) (w 0x78c1a48aad07b6 0x5961c8846b0d56 0x93c3d882bd0329 0xf0459688970472)))) (q (q (q (w 0x2a345578b75078e 0x59623581650882 0x93e23589d9175d 0x3ac0f4838102c9) (w 0x12c2075c28b00a2 0x11ac075899b0616 0xb72028c0510516 0x120409940eb835e)) (q (w 0x34454985350b7a 0x1aa416186d70c82 0x161c38d81b70aee 0x2e5c35f869316a6) (w 0x1b443918b4f01d6 0xb0c14b87048267 0x3ac5a986a902cb 0x1c8c34a8b4f0266))) (q (q (w 0x1c7c5c685c10da2 0x2baa075c051022e 0x1e0c35541178886 0x144394413388d6) (w 0x7a42e486d283d3 0x298a0f4c0eb0266 0x1d54003800d065a 0x110c51884930ffe)) (q (w 0xa2e532852708d6 0x1a8c15ec1b70ba1 0x1a1434e8b990d5a 0x124c18485b11642) (w 0xa2c22483f91382 0x11ac3c189b914ca 0x27845148bac85bb 0x11ac3bb83f91482))))) (q (q (q (q (w 0x1724473430b8886 0xd3c2e8434992ee 0x2c0c397836d836e 0x2e1432386f7040a) (w 0xaf435b43818d2e 0x2c0c36a834f05be 0x1a2431c86cb040a 0x124c2c983810b92)) (q (w 0xc2c4e082a50692 0xb741a483f91482 0x1ddc40581e90a4e 0x3ac235805114ca) (w 0x1ca42e0872c85bb 0xe8602882dd0703 0xf7e451887f0db9 0x11ac2ca860f0d61))) (q (q (w 0x15e42bd8660895f 0x272c2d382c70586 0x12bc4bb87550a4e 0x183c35a44af88d6) (w 0x99c108451588d6 0x149c5d2801f1396 0x16543aa873b0822 0x170428a85790af6)) (q (w 0xb741ef83a1095e 0x846075846b00a2 0xe0216ec4431515 0x101a0f4c05103d2) (w 0x1ddc44983a18a9a 0x27845bd440788d6 0x61c1df8a430eb6 0x127422181190982)))) (q (q (q (w 0x215c3ad89c0895f 0x6dc3ea85d10a9a 0x191c17c872f0d62 0x127458784150d2e) (w 0x1ddc4058407095e 0x270436542f988d6 0x174429a834f0eb6 0x1adc0db80d11526)) (q (w 0xb7c36a86890c72 0x101c25782f90b92 0x1ddc405849d161e 0x3ac23580510b26) (w 0x1ac217cc1e90422 0x215c2e8454d8586 0x243a2a8c415036e 0x11ac2d5857b1406))) (q (q (w 0x7241b184f88ba3 0xa3423b43638a96 0x1cbc2a886c308ef 0x304058839906c6) (w 0x270410286b10ba2 0x15c42bd857d0b2e 0x272c2d58b8b0a52 0xb7434b86470a9a)) (q (w 0xb0c35a454b88d6 0xaf423b8ace8a9b 0x1b241b18733069e 0x1ad42e880c10162) (w 0x15344e58529040a 0x15f42cb89c10df6 0x14542b885790af6 0x152c2e0869b0c96)))))) (q (q (q (q (q (w 0x7a417c83df05ba 0x3ac23580510422 0x45c1458b788423 0x18d208bc59308d6) (w 0x1e244ea428b8b62 0x1a8c2de853509ce 0x202c5cc82e90d5a 0x16c4184869d0f06)) (q (w 0x124c4e0828b0f06 0x45c099844907f2 0x11ac53289b90f06 0x4ce2e08728822f) (w 0x14407581170701 0x68c2be82688517 0xbe616182970c1e 0xbe402881170d69))) (q (q (w 0x3ac23582110516 0xa2c17c805115a2 0x45e075846b0422 0x3ac08b84070e59) (w 0x1ad2099c0510266 0x4cc17c8117080e 0x2b44075846b0422 0x11ac108813305f2)) (q (w 0x18e208bc05101d6 0x2b6434f41338802 0xe0654186b68517 0x6ec02580710071) (w 0xfcc1b38205073e 0x10442638587068a 0x50409f80f7115e 0x149c2c980cf0252)))) (q (q (q (w 0x202c185849314ca 0xfe452082a51382 0x277a025c46b0eee 0x186c13b8aa505b2) (w 0x275430586070ba6 0x1bdc397885700e3 0x1c2067c0d1082a 0x34458286cb069e)) (q (w 0x172416780ce80e3 0x9cc02582d300e2 0xa942498211082a 0x270409987771482) (w 0x149c1a4830b07f2 0x11ac4058a6503d2 0x3ac028811707be 0x3de16f83808097))) (q (q (w 0x164c1a484930096 0x7a4293846b1016 0x14408b83df14ca 0x172434f404b81d6) (w 0x14408b828a8253 0x7a622089ce8283 0x50406785c900e1 0x1ddc2578133161e)) (q (w 0xf7c24e81e91016 0x11ac0258051022e 0x12c24e80f701d6 0x45c1ef880b0b26) (w 0x12e075846b00a2 0x272a028c0970185 0x15f416182af0a5e 0x1302038c46b101e))))) (q (q (q (q (w 0x93a067c44107c2 0x16ac29080eb8af6 0x3de23582c91396 0x2de408bc3170995) (w 0x45c1bf41338b56 0x15ec127840b149a 0x3de23580f70266 0x298a08bc5550ad5)) (q (w 0x11ac3aa84491496 0x11e4005832c8267 0x298c3d988010af6 0x4ce23587550266) (w 0x210a0a0c04b0e01 0x127458741e98322 0xb0c5b281d08423 0x8445cf8b988517))) (q (q (w 0xabe55688d68423 0x214c164c2c30d49 0x1b3438587070b26 0x5042e585c30b8e) (w 0xb3e02586ff0096 0x1a941618b6d15cd 0x1bc41a782bd0c7a 0x12c0a082cf0d1e)) (q (w 0xb7e5be82e085a7 0x2414062809710f9 0x7a4352828d0586 0xb7c38182d30d76) (w 0xb3c0a0851b13ee 0x128418042d38096 0x34e06480d30cce 0x34c549867b0e99)))) (q (q (q (w 0x6dc15e863d0322 0x29ca069c68f069e 0x2e7c24985a70a4e 0x1aec16fcb9715f6) (w 0x2d3c108870301a6 0x170438585931416 0x50437882d30e0e 0x2dea069c04b059e)) (q (w 0xf24150821f12ce 0x12742a085bd0ad6 0x1e4c2388b9f07b6 0x1c1c3b785930ef6) (w 0x1b342e285c90e16 0xb3c0a0804b01a6 0xb4e2498a7281a7 0xf6c5cf8b9314e5))) (q (q (w 0x141c1268a9b0ade 0xa744b842e18a36 0xbe40b28baa8603 0xbe638586a5169e) (w 0x50417087070b82 0xc2e02580d3059e 0x141c5cf83db14a5 0x1c2c383876f0ef6)) (q (w 0xc2c36685c50b92 0x34c16781410096 0xfd411e889281a7 0xb3c069814109ba) (w 0x20c41698a308617 0x12dc1b887850322 0x1e140c8898d173e 0x2e7a169c4b706e2))))))) (q (q (q (q (q (q (w 0x14d43c185bd093a 0x18f40688a930d4a 0x84438181b705a6 0x34c2e0870b169e) (w 0xc2c38382cf0d1e 0xb7a108c1410096 0x1aec2e0870b0b26 0xc2c38381410422)) (q (w 0x2e7a108c2cf0096 0xfa428285670a82 0x1c2c383876f0ef6 0x50416fc5c50b92) (w 0x34c02582110d9a 0xb7c3664211859e 0xbe436642e185c2 0xb8438382df0b82))) (q (q (w 0x34c16782110282 0xb0c55e404b8096 0x266c3d18579058e 0x8fc10240d38a36) (w 0x8460b887568283 0x36a11fc8130a5d 0x111453b40db852a 0x13dc2d542cf8dae)) (q (w 0xb860db8a9285bf 0xa6454242f98a6e 0xfe01f80a88617 0x224a054c1b304f5) (w 0x24c19383250452 0xa741258057031a 0xc5e22289fa84f7 0x3661a6841701b1)))) (q (q (q (w 0x1fa21a4c5090bed 0xcbc26d43678346 0x343aa80070016 0x15a41d18a4d077e) (w 0xe0628d824d146a 0x1a221e4c0070659 0x11ac47243f58cbe 0xb41c144018882)) (q (w 0x1d6c2084407871a 0x1ac459886d8882f 0xf561ea80868893 0x11de06681610209) (w 0x138223cc201055d 0x10aa257c1ab068a 0x81227bc499087a 0x166c4a084ef03fe))) (q (q (w 0x221c55d85790b32 0x21da0ffc2ef0a76 0x10dc21545158182 0x14f444d453787ee) (w 0x1cac37786f88a97 0x24ba2a8c7210e12 0x21c4419888d0566 0x17d6111883e8ba3)) (q (w 0x274152813f0261 0xe8c1f9415182a2 0x2de21d1c3950736 0x16541d183e91382) (w 0x1c022ffc3f908be 0xfcc1d186039336 0x6042ca83950736 0xe8e22f84c1098a))))) (q (q (q (q (w 0x1b34306c5c90e0d 0xe8c1f484c50306 0x1c4a1d1c45f0982 0x18b636786298b92) (w 0x13040c085ff0745 0xdaa1d1c45f098a 0x544098842d0012 0x16aa31bc5ab054a)) (q (w 0x16542628625027e 0x5442d5413f88be 0xe6c31b858d14b6 0xe8c22f84c50b2a) (w 0x1bf209fc13f0c4a 0x12c36746378096 0x116415d813c8c73 0x12c1fc888f0d4e))) (q (q (w 0x16ac31b845f0b2a 0x117c26283a30b2a 0x2204385413d827e 0x54402585c10dfa) (w 0x17fc38384c508b2 0x130409e83e907d6 0x4fe2ca845f0b56 0x17fc09f83fd0c6d)) (q (w 0x117c260813d07d6 0x117c3d786a4827b 0x10dc353413f8b2a 0x16543d7813f0096) (w 0x1eea09fc13d08be 0x12c35341518526 0x1c4c4ee87168747 0x16ac3ea85c90b8a)))) (q (q (q (w 0x18a22ffc59508be 0x2c4208898b1336 0x11642ff8131000a 0x12c37e844107f2) (w 0x18e42d585a70576 0x117c2ca83a30c1e 0x1c1a15dc13f027a 0x1c1a2ffc5c90c06)) (q (w 0x183c35246038b82 0x10dc2ff86cd0c53 0x4f422f85950576 0x17fe2ca8a2a8577) (w 0x18e659789190409 0x28421a836b145a 0x17fc004809d025e 0x117c1cd81830316))) (q (q (w 0xff42ca85910c4a 0x190e248813d087a 0x18e429182c70b5d 0x4bc050843506d6) (w 0xfcc2ff8009013a 0xff42c883950736 0x28431c836a8a47 0x2861cd8009025e)) (q (w 0x28409882a51215 0xe54212827d165e 0x148c4f285950b22 0x189409e843d098e) (w 0x28aa050c49108be 0x1654050843501d2 0x117c1fe85910c4a 0x233c5b140a18922)))))) (q (q (q (q (q (w 0x1594530407580ea 0x1d41f9802f0ea6 0x56c21a803106d6 0xe6c09682ed01de) (w 0xbe1fe8591072a 0x165401789fd0141 0x131c09e843d0c4a 0xbe321849108be)) (q (w 0x117c017860f0d4d 0x2bfa017c04b0b2a 0x10c37840758926 0x33424340a18c56) (w 0x22f414688c2825b 0x6a45978320825f 0x9f63f4828d0586 0x164404b88470dc1))) (q (q (w 0x173c14182810ae2 0x2cbc18f8b6d04aa 0x7c12b82c30352 0xa3442489050fd2) (w 0x1bf41da80c485db 0x2b245aa846b0976 0xa34176812f119a 0x248c4c5412f8096)) (q (w 0x73c38081dd1396 0x2b8c14381fb058e 0x24002859101d2 0x4bc02586a704be) (w 0xbb61a9842a839f 0x10dc28c80c3111d 0xb2c353848787ee 0x12c0e7870108d6)))) (q (q (q (w 0x206c19441cf825e 0x3dc5138949127e 0xfdc21b81dd0a32 0x73c38086a7005e) (w 0x1a9207bc04b025e 0xed452341cf825e 0x146409984970a6e 0x4ce2c883f7086e)) (q (w 0x3dc0e7802f0d4e 0x1a9a07bc04b025e 0xbc1b3813306ce 0x1c3a097c0f70096) (w 0x1c2099c12f0096 0x1c6161828b06fe 0x125c187837f0019 0x97c07483b5050a))) (q (q (w 0x1c415a88bd090e 0x4cc2c8843703ba 0x3dc149802f025e 0x2e7c29385ae80e3) (w 0x3a4571412f94e6 0x1a9412b82fd018a 0x1c437e8591056a 0x1c602580f70526)) (q (w 0xbb2062c3c30ad5 0xcb207bc497087a 0x3dc4c083b50a2e 0x164421e83d706a6) (w 0x10f44f74133892e 0x59e0208166839f 0x1b94194893f15ad 0x2c006800712ee))))) (q (q (q (q (w 0x34063425f887a 0x7a4301870a8517 0x64423582b58d42 0x298c53942cb80e2) (w 0x1c194832d05db 0x20c41658119001a 0x6440178447023e 0x12d208fc071052a)) (q (w 0x224c06d888501c6 0x46426583f310be 0x644350802f098a 0xa5442481e9023e) (w 0x64415a402f80e2 0x110c01740db80e2 0x2e0a017c07101b6 0x1c40c888bd04fa))) (q (q (w 0xbc235863681b7 0x2bb441d899c83d3 0x36c0f4843f01c6 0x11ac23888bd1092) (w 0x64414a811f005e 0x1624309402f80e2 0xeec005836a80e3 0x47e56586c681b7)) (q (w 0x7a64bb85c10e75 0x77213ec46b0d49 0x2c00682958652 0x9861f3826114e6) (w 0x1a943d08a4d07e5 0x131408c849104c2 0x10fc0c8827d0cea 0x1cc1b08038856b)))) (q (q (q (w 0x187c07088270092 0x283201cc43f025e 0xe412a4049892e 0x1edc10f845f016e) (w 0x1fe45b68321169a 0x2e0c14c82c30156 0x64415a8a8f15ce 0x2a040364039887e)) (q (w 0x9ec5d888bf07ce 0x1f4409082c71126 0x92c02b8327064a 0x3202bc29d0322) (w 0x31c085836b10c6 0x16fc59a8015156a 0x8040fd879f087e 0xc9411587d10bea))) (q (q (w 0x64401c829d046e 0x11ac22f828a802b 0x1e7c00a83f30cea 0x1f4421f80570322) (w 0x5601c829d046e 0x1e7c18488910891 0xf940c8830100af 0xe400a846f0cea)) (q (w 0x3e06b800e802b 0x10fc00a811b134e 0x64401c829d0f3e 0x545408a96802b) (w 0x10fc0c882370bea 0x4f200ac039053a 0x224c42f40738922 0x2aa063c0070157)))))))))) (q (q (q (w 0x25da055c191087e 0x1b24193824d0b82 0x3400583011126 0x1cc00a80c70156) (w 0x10fc01c8191053a 0xefc0388056802b 0x64426488370072 0x5621f8015092e)) (q (w 0x10fc039883103d1 0xe60c88015039e 0x24fc01c858909ed 0x1c005800d065a) (w 0x73c21f80731062 0x247a01cc191002a 0x24fc194803915d2 0x73c003800d0016))) (w 0x10fc03980151062 0x158322 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965337157812228),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,7932910683750807945348),(8,7674638256168252850309),(10,1139534415212847257),(16,954875284611965077),(23,139103321989303),(30,10330568516987066195975),(31,10330361346456203501573),(36,8302007728900203085969),(37,2072663),(38,1135000025098764425),(40,6641530511650326749316),(49,66498779238544706290983045),(53,130302598054029),(56,1148557009174118615),(57,1139534415481471191),(58,9408965501208470495415),(62,67103020661321796974485639),(63,8265100717857529208985),(64,1144052860663341242),(65,4219251282054889266484086431613062),(69,53199193144132843315757192),(70,4219246329085289787507094672441476),(80,954873081829203977),(81,968373436022988947),(84,1396220899052937238),(89,869294245831483545),(94,68009715161141307633746065),(98,8892393607403165769904),(103,8302034753247149400265),(105,76473450466229845700911272),(106,1134994527540666500),(108,6288156113757567189795192640692279),(109,8486484173537817460935),(114,1135007722082852996),(117,626473528386311963368935227592),(123,9076811512392852299977),(125,77077544414117043620905126),(126,7896021713497137275014),(139,628946386445504106124769886382),(140,1013430876934627488),(143,139654084345910),(148,12886376561),(150,4685864824934183936020),(153,8560302678328783478967),(158,1139534415682822360),(159,1139534415682822301),(160,1085469776657350801),(162,66499000473372251483439244),(164,76472970819332340091953300),(168,7121298996998146695318),(170,345764107516461582118808967110381446242440),(177,1148550410023739551),(178,9335165016312028504233),(179,10330361345906179227665),(185,10330505479785952755729),(186,10330613552982870114321),(188,8302003224201131188381),(206,70124486732196270763475077),(215,9335061429123894853728),(216,105015844151468),(227,9408879915221015519407),(230,609136625549358428175966994566),(231,1013428127551529120),(232,8892199942722308972713),(233,1049465172316979241),(236,10920936392637465042952),(238,1139534415213011140),(239,65289853472986468395065491),(240,999917878961578119),(241,139102516584605),(242,1040455223679312073),(243,139102919237789),(252,144295676237479092629783422816950273032236),(255,77078097884011944035754167),(257,68010268423848631332905102),(258,12483674284),(264,84628386433217747979804692),(282,1135039057156775977),(287,72544293960501566989910176),(295,626466576952128180762808254664),(303,557138912068617926376648736870),(304,76472860107361394892587153),(318,139103322218676),(319,609133602644441523650890629287),(320,855785096552431766),(324,1148524020133961878),(330,76472860093849492270399620),(340,981889732597473426),(341,1108009767241474203),(342,10330568530181138620424),(343,1139543211641315502),(347,76473450484232698465886397),(348,103915996954781),(349,139103322226907),(350,3800421130838347161625),(356,139102449574077),(359,64382716368408277247500441),(360,7748447747163028619411),(361,77078356066360384802005145),(362,77078282130749907755303060),(366,8302025742199201210521),(367,9335043411976606220476),(368,495452587550908438),(371,106115691282591),(372,140200686117036),(374,626465669999509051109457625284),(379,628947895979257966596365402260),(380,4685981958108659130390),(381,1144019320927789214),(386,9408663735841026416790),(387,9408979023553701093565),(389,65289853441463470026653849),(395,64382716314351885230456980),(404,108311694327940),(405,109411205955716),(406,116008275722372),(407,124804368744580),(411,70125667467949770584162437),(414,8560320698774204096645),(416,8265145769249180598430),(419,954875284611965060),(420,8449626716386238996644),(421,1026937276964839556),(433,9076838540037728886919),(436,963883583378350214),(438,3800421132487614603289),(439,1035945575865442438),(441,1135017066924613713),(442,626470506366942352223598256297),(444,24181209923189713613799432),(445,66498779337646440900370566),(447,139101979844796),(448,5132046386948955289880037984575657),(455,138553096519884),(457,112709740839044),(459,1008926177124515936),(460,113809252466820),(462,4787215711312250152694669966196900),(463,120406322233476),(464,1148541613930717359),(465,16980295860),(466,1026935627428962436),(474,999917878961954963),(484,8043730788922128744582),(485,131957436235919),(490,673473536219091807956344356872),(495,17047617728),(506,8301791526421677801502),(512,9335137992516583399625),(515,8560262142083443753095),(516,10330505459994743455761),(523,77077802650531773485187220),(524,1860043277261791305),(527,864796144030818462),(534,999917878962077846),(537,1013428127551529110),(555,1013430327178428571),(563,8302025742198798286993),(571,10330568511489306730504),(572,1139543211641364661),(583,959376134184804486),(599,8707894651364685815941),(600,76473450452714098546819241),(601,76776124593445628339142782),(615,15436906723),(622,9335137994714801250492),(633,1071984270166769830),(648,13503584177088541343790),(649,9408924972110560370847),(650,8449568153646822473861),(651,8560262142083443769477),(652,1139534415213011077),(661,8449626711987856973988),(662,1135039063399366828),(663,1080994217999302828),(664,1135039063399170237),(665,1135037413527748780),(667,9076811516241478590662),(668,9408852905719019782279),(677,74357830281905344760897734),(678,1144053406526578814),(679,1144046262788341934),(680,1135039606376104008),(681,1144046262788145329),(682,1144045712428351662),(689,77078356160951919358443701),(719,1144045712428294318),(720,1130533811484336284),(734,140203706269886),(742,227053312335910),(744,72846082535910472374550687),(745,3547447),(746,227052842434582),(747,3481873),(750,3514649),(751,3547417),(753,10957658747848140128288),(754,3481897),(756,3547433),(757,959370087072440467),(758,1860016885224169497),(761,1040433780048076967),(762,869295894897680544),(763,8560320698775009566884),(765,2892105),(766,3481929),(768,981897982156013608),(769,16107864191),(770,3383639),(772,3514711),(774,16107864129),(775,1139548159443738805),(777,1148557009711120606),(778,15643275875352775884832),(779,125354124558468),(780,3383655),(781,3481959),(783,116558031536260),(784,76171182117838041390874820),(785,864771401797632064),(788,1139548159443894465),(790,131955758202966),(794,106113073659928),(795,16980295892),(797,981897982155882520),(802,959366236768223379),(817,1139532216055480500),(820,16913399905),(823,9408965510005369086171),(827,5132068672287477118411905649016992),(831,7859218305040390627481),(832,65289853477490068022427795),(833,1031442526463664276),(837,138548264091780),(855,1148555359033942175),(860,819735405523927094),(868,1143994578694602878),(879,1080944183911415920),(880,963850593599782998),(881,1008886589873487968),(887,8892362091552025682056),(904,981902380337037398),(910,9076770979996205637767),(922,8744747577974843482260),(924,65289853441461269392728214),(925,1144034165945630846),(929,28412966809682178847457300),(930,108313439240333),(932,7969862734086948462728),(933,9408812373322977894598),(934,31133308234815862091358230),(935,3383607),(936,2547993),(938,1031444175731146949),(939,10330568524683647590420),(940,68915560935102388437680265),(941,140203706269907),(942,72846230253995843654844549),(943,154487692648470),(944,3468379716618840883208),(945,28412966823192977729568785),(946,1396163717603188767),(947,140204713017564),(948,9408839395470833500310),(949,7969952822025367494789),(950,15906275440),(952,139104798736604),(953,1134995623226376222),(955,140204712886460),(956,8117540287063797440665),(961,1148557007965921461),(963,76171551115762211568467998),(965,869298093920936096),(966,8523368657784919367830),(967,8302007727800893153481),(968,9371923354684687646792),(969,140204713017532),(970,8191327264457543114887),(971,103367843513964111937658905),(972,1112492474403037332),(973,106115355779241),(974,8117540287063462060180),(975,9335065917328211648672),(976,9335137992516583030937),(977,1139543212245614780),(978,139648245604478),(979,990910129817165977),(980,9408668240540568223894),(981,9408852893621573304462),(982,5111763976437244051550882002862228),(986,7969952822025031950483),(987,9334921797192333394068),(988,1139543211171750076),(990,810736453881167936),(991,7895931627206777421888),(992,9335065933273479381197),(993,1148557008301629628),(994,9408852906269245431961),(995,68010194790009567702106260),(996,968391031027835033),(998,7932928714643804045462),(999,999917329071923353),(1001,7969952819276588228756),(1002,139100905971886),(1003,423386197419933718),(1004,9335160511064878760114),(1005,8892344059559383851165),(1006,8892402627798036652237),(1007,77078282351455979733385390),(1008,140204578291884),(1010,76171219038349435975631020),(1011,4990042273254063605149242020479144),(1013,623979815286658158755778363540),(1014,828761849185280148),(1017,38385424085766964454301704),(1018,1337586683192983560),(1019,391851654179504150),(1021,1148557009711120574),(1022,8560320698775009263749),(1023,1148541615004549255),(1025,66499000599473590939918484),(1026,631421661064923781390836826246),(1027,972895731307806868),(1028,1085498367650930864),(1029,140204712886445),(1030,7121298997548305088657),(1032,963857191877664901),(1033,1067459227310989472),(1034,74357239914028594649227462),(1035,1013428127954141332),(1036,8560329705974398263431),(1037,972895730301067411),(1038,7121271974300736553108),(1039,9408965501208202059959),(1040,106115557138606),(1041,9408965512753745215647),(1042,8412562077158187901096),(1044,65288783476258500376731781),(1045,9298028309044914290785),(1046,76775866172376166591283348),(1047,8302025743848334500000),(1048,9335065929974206242976),(1050,8302007728900270194847),(1051,8892344072205848141984),(1052,1144052858179797087),(1054,972894627433259077),(1058,8523251547150365376687),(1061,9408708773487305965734),(1062,68009752068147399820951688),(1063,9076811516241478590614),(1064,846777897163235461),(1065,1139548160853319868),(1066,990909029500002437),(1068,7969952822025031950489),(1069,1022418282630906004),(1070,567037293304356864596162691204),(1072,8892402626148500578480),(1073,8302021240249378193558),(1074,9408852906269715513494),(1075,8892371100950437871782),(1076,12101424440460393652241),(1077,1085473625350774944),(1078,8523224525002509566087),(1079,17047715953),(1080,8892199939423304261792),(1082,5172633491795609871536364742574214),(1084,9076874545743393079471),(1085,9076626847213997645974),(1088,9408852906269715611798),(1091,1148550411634352305),(1092,7859218307238809895077),(1093,1031430430090764457),(1095,9335065929974743187604),(1097,139101174472878),(1098,1135011022027219100),(1100,609136019573626447386241253544),(1102,7969952822021810364549),(1103,76169447894176891979350046),(1104,1148550411030290604),(1106,16913399873),(1107,1135007172259405847),(1108,1130533264211607716),(1110,9408947495606255190175),(1111,631425893670432554441829171358),(1112,8449599694789079015572),(1113,17047715905),(1114,8892344075504718643407),(1115,9408924968811891458255),(1116,959382732328190084),(1117,66498890031610683836121220),(1119,7047444454062500708488),(1120,846777897163571333),(1122,4624934140076169162931527503552660),(1123,1080994217999442085),(1127,106115355779217),(1128,9261373529272213880982),(1129,1148557008100319422),(1130,869298094457921700),(1131,1139531664151920812),(1132,1148557007630377119),(1133,108313439338637),(1135,8117540287063797440669),(1136,1148557009979285692),(1137,9408812373322977894601),(1139,981897982156210240),(1140,14508622639543973983731720),(1141,9076667383459068944534),(1142,10330505466592283009046),(1143,76774722469722402436710526),(1144,1396149973036556313),(1145,1148557009375166637),(1146,1040453574143418569),(1147,869298094457921684),(1148,9076798001594171465878),(1149,576945348160505239364827390100),(1150,9408924967160811806901),(1151,1135025315879510148),(1153,106115557138460),(1155,1135029716073299998),(1156,1148557009039663285),(1160,1148550411634589886),(1161,8892344070555641061533),(1162,990910129817288852),(1163,108312969494662),(1168,125356473065558),(1170,7932969250889076744342),(1171,9298118379386046660742),(1172,17047224417),(1173,14508622630536774728974344),(1174,17047388257),(1175,132504104681649),(1176,16913006689),(1177,1396146123605008409),(1178,623989487689483388551901184148),(1180,1148557009375109293),(1181,1148557008033128636),(1182,72845418376549429549342860),(1183,8043748802220925706372),(1184,8892375605650314944687),(1185,77078097884006443927199901),(1188,7969961829224622252167),(1189,9408979020803646873781),(1190,9076798001594171441302),(1191,9408947495606255362220),(1192,1148548761762930847),(1193,959372835784401053),(1194,10920936392636995239944),(1196,9408924972109419585729),(1197,72846304000439192561197192),(1198,68916741670855888258367620),(1199,8412688192242479177875),(1200,1139543212245352635),(1201,9408979020803177095327),(1202,1265603307263787016),(1204,61662338081325388810788996),(1206,8265145769249046364316),(1207,66498890031625530464845957),(1209,1130504673687797908),(1210,959367338091946117),(1211,1080983771162443888),(1212,68009936535594184767340680),(1213,846779546430898324),(1214,77078245480486929828659406),(1215,77078356133924276226678990),(1217,8523395679932774531204),(1218,66498484090639526938181777),(1219,9408965512754818957487),(1220,1148557009375371469),(1221,1067478469435760772),(1223,8302007724501753921695),(1224,1035950524204638342),(1225,65289410679069454651039877),(1226,77076142303933757819977876),(1229,1139548160853319900),(1231,609131788111892360949530787975),(1232,7785431306752970793092),(1233,4990042280206309504225034221305990),(1234,8560320698774741164228),(1235,7969822190145161560199),(1236,8301904129064263000223),(1237,17047715937),(1238,68915560935102388437680260),(1239,990912328840544404),(1240,8892375604550803300525),(1242,9076770979996407218326),(1245,1031445275377049801),(1246,9408839377876499710124),(1247,53198824209243672341971077),(1248,8449622216635707965641),(1249,1013430876867567764),(1250,227054990180374),(1251,1035925232349929606),(1252,569509848836932696514374058118),(1253,1139540463198052540),(1254,8892393620598513279152),(1256,8302025743849005637833),(1257,8892344075503443116185),(1258,1540278906014588953),(1259,9224480049372071608498),(1260,990910679573217413),(1261,7268863942938726662278),(1264,8302025742199402438809),(1265,8117540287063193264261),(1267,9076883578784056991945),(1268,1148555360108077278),(1269,1148548761964372158),(1270,1148550411231813822),(1272,8043649714781443809426),(1273,1148557009375502524),(1274,8523368657784919343254),(1276,65289115531152180200521876),(1280,596759340149382546285063635079),(1282,8449581680390569533588),(1283,4990047236500344320192460119933062),(1284,1148550410023714975),(1287,9076770979996205965462),(1288,68010047216058627024666772),(1289,972894631594926228),(1290,8892344074404938490016),(1291,8302034753246813757597),(1292,8302007727800557535380),(1293,9076798002144061571207),(1294,1080994217999245484),(1295,1035941177416278159),(1296,9335137999112780685444),(1298,8117526774614708363397),(1299,1139528917520589001),(1303,1130525566757953671),(1305,1013428127148531847),(1307,8449622216635707891860),(1308,8449599694788474871961),(1309,8892402629995650343087),(1310,138554573168781),(1311,8449581680389965119635),(1313,140201759989950),(1316,8302025743848334467232),(1319,8892362086054467592393),(1322,4990042282019735149658621567631494),(1323,1540300897387798553),(1325,9076798003793396162710),(1326,72846340934460285912645768),(1327,1031441426146336915),(1328,7932955736241568268438),(1330,1148557009039925461),(1331,7859141737249454194841),(1333,828762948898160788),(1334,1148550411634647206),(1335,1031424932129874068),(1336,586853704731496090487578239174),(1337,119860996194508),(1338,1130524467044843668),(1340,1148550411634647238),(1341,1013429776953188487),(1343,1139548159443722414),(1347,1008926177124515953),(1348,611611296037914189755713912985),(1350,8892344074404737130656),(1351,9335065929424987136153),(1352,1148557008301646014),(1353,495452587550883862),(1354,74357830281905344559308966),(1356,76775681939149551442460846),(1358,8892344075504449691793),(1359,1139534415213011092),(1360,1013430876867518665),(1361,1139548160517480629),(1363,10330568524683177787400),(1364,17047716080),(1367,8892344075504718618825),(1368,9371914347487110922366),(1369,17047617633),(1371,8302025743848535761041),(1372,77077544409610695080321183),(1373,1148555359906750654),(1375,8302034749398522790045),(1376,810742502202318997),(1377,8449514115399096279176),(1378,9408924968811890991249),(1379,623980117481237590307926179870),(1385,8892199942722308800657),(1387,72846304040972138493558980),(1389,9298064320797154025604),(1392,9298028307393566195766),(1394,16913006719),(1399,140200551833772),(1400,1135030815786934473),(1401,1144020418157330486),(1402,7121289988698641997972),(1403,17047486529),(1404,1134993974026297431),(1405,1148557008100139191),(1406,1148555360108077246),(1411,1085497268072390852),(1412,9408915964909359440053),(1413,84628017435285879810891796),(1416,9371959419221405409406),(1417,119860593524916),(1418,77078356052838589461323934),(1419,9408965512753543913644),(1420,1085493417432424617),(1421,6936804533563708219540),(1422,131952670154792),(1425,1135013219036807222),(1426,77078245480481431196590214),(1429,1148557008704118973),(1431,106115691372716),(1433,15033860223),(1435,8892344075504718569632),(1436,8892199942722309013664),(1437,8892344074404334141599),(1438,8744770122915042140320),(1442,238048428613654),(1443,188570405363734),(1444,227053312335894),(1445,8892393620597171101872),(1446,9335043399330544681120),(1447,1148557008569901247),(1448,77078356178969069063225537),(1449,1148557009710866622),(1451,9408978994412817457305),(1452,1085494517682479270),(1456,74357498236005667501695111),(1459,76473450430185653707178080),(1462,9335137994714264338609),(1465,9408979020801029562540),(1467,19646815640836177815306257),(1475,17047126081),(1476,124809201172684),(1477,139103456428220),(1478,16107962433),(1480,9335133490566693347532),(1482,9335047913926496157736),(1485,8117540287062857785477),(1486,76472675527316921807798417),(1487,1139534415615656142),(1488,1040457422299799716),(1491,139103322218524),(1492,8302016734450324963473),(1498,1139531116745236676),(1501,1004420378071195782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6421e807305d9 0xb0c13e40398652 0xe2c1a584d30b52 0x28bc02bc1e1070a) (w 0x2c4e8849708d6 0x1cc49f803914f6 0x125c02b4039887a 0xcb453d800b13a2)) (q (w 0x24fc01c857b07ee 0xdfa01cc43d00e6 0x289c01483850592 0x15e1ad843d07c2) (w 0x289c314857111a1 0x15c1ad843d08de 0x1c01cc0390726 0xc0794057801a))) (q (q (w 0xfb412480948157 0x31e0c98092812b 0x104c207844f08f9 0x29e401b8a6c8217) (w 0x7a6234840a825f 0x11b415442018eaa 0x1ff2125c4c508ae 0x270a12ac1ab10b6)) (q (w 0xcb4215427b817e 0x125415d427d8656 0x1142f181da8517 0x974497429d8466) (w 0xaee44c8325056b 0x2c6a163c209063d 0x1432164c2971042 0x7cc126879b1116)))) (q (q (q (w 0x2c4a0f9c29703de 0x188a165c4a90946 0x126403842ed8b8a 0xc06234882e85fb) (w 0x213a1b0c46d0825 0x60c41a43678932 0x111e1d384c486d7 0x1244224c45d0989)) (q (w 0x9ee236827a889f 0xe7c1cc8499150d 0x115e2e086c90726 0x10fc46c8afb01e5) (w 0x10d42e383970d16 0x1b242c484570856 0xe7c2e488e70b82 0xcb41c983990656))) (q (q (w 0x1c44025868a887f 0xe7c1c98399087e 0xd862218360887f 0x1f624f817d00f9) (w 0x286a22bc4971435 0x6fc0f744878922 0x269431041ef851e 0xfbc55b44f78706)) (q (w 0x148e02586488a1b 0x212a2b2c0cb02e9 0x95c14682890066 0x16fe05d826a8067) (w 0x152a0edc7f503b5 0x85454c454b86be 0x103a104c1fb0412 0x8c5cd45c991f6))))) (q (q (q (q (w 0x178e2528a5a8b9f 0x17fe07380ed0d91 0x25c2c8802901e5 0x10cc07b83850bfe) (w 0x117449f873b1622 0x189621c83f70f1e 0x12443aa81e90e75 0x12ca0f4c3f7092e)) (q (w 0x2acc3a08a4f176a 0x12ce4dd83390872 0x117439d8ab10865 0x10e41fb878f0c4a) (w 0x189425987228c4b 0x1a0c19c89bb003e 0xb9c33944b38e16 0xc860af81610642))) (q (q (w 0xb9c36388f10ce5 0x1d3c18f82d9165e 0x41c49585d90462 0x11ac39143218642) (w 0xf7c49488b30f46 0x197402383210dba 0x2fc13282670d36 0x66438581a30352)) (q (w 0x99625986fb014a 0x99e55987a30e81 0x99632582650d69 0x132422e846901b5) (w 0x1e9413240db898a 0xc86447874084cb 0x1c2c1fb82650876 0x18a614c86b48c4b)))) (q (q (q (w 0xe043a046398236 0x120430a43819566 0x17c43481e10bfa 0x18c41e983810d36) (w 0x18a408e43d38df6 0x18e40af818d07a6 0x103422d83310b92 0x10ec20780231562)) (q (w 0x12cc132892907ee 0xf4e31287230e16 0x10c422683c10ea9 0x18562c683f71306) (w 0x163427783c70855 0x18962b38ab289df 0x7a41de83c70e46 0x103c26c84b30b92))) (q (q (w 0x7a638583f704ca 0xe043a08aa30359 0x12cc2e489290412 0xfdc20784d90046) (w 0x15c4559870b04ca 0x134427781e90856 0x103c2e483210e46 0x1c2c1fb84b304ca)) (q (w 0xf0c1dd8624835b 0x1d042318755035a 0x172426c83210e46 0x9941fb840f081a) (w 0x10b20d6c70b0966 0x25520f4c3c3078e 0xdd42584209808e 0x24a4559826701a6)))))) (q (q (q (q (q (w 0x1c8c26c84030e82 0x34e38581ad086e 0x1ad2133c51b0e81 0x153442943218346) (w 0x1c8c49483758e82 0x15e438581ad086e 0x34e069826709b6 0x2aca133c4730e81)) (q (w 0x6b421b872301a6 0xdd455940d38e16 0x10dc39185711252 0x10d21bac70b035a) (w 0x15142b583bd0776 0x2db44b0873b040a 0x1d040d484630586 0xfdc4948ab30d6a))) (q (q (w 0x13540d684370e46 0x1c2c06984d7122a 0x24a21bac37504ca 0x13ec559438195e6) (w 0x24541338374878f 0x1c2c13280d309ae 0x17fc0d586b481a7 0x1794104838084cf)) (q (w 0x66402381050bb6 0x19cc0b580c904ca 0x12cc37d80d304ce 0x1c2c0d684370e46) (w 0x23ba132c3d30c96 0xc8434d426781d2 0x165c3a0426584ca 0x1b242f9809f0b0a)))) (q (q (q (w 0x67c27f881909ea 0x109c38583f7034a 0x13340d680d3084a 0x7320cfc2650e66) (w 0x133439183c716c2 0x4144b284f4839b 0x3bc339816b078e 0x67c34d8047039a)) (q (w 0x10941328733099a 0x1c8c06980c9084e 0xf4c32581ad086e 0x1c2c0cc84b30df6) (w 0x16341af881481a7 0x34e069872c833f 0x6b61fb845d0819 0x1b720e6c4691429))) (q (q (w 0xfec3da42659166 0xdd622e89ae8643 0x1d021c0c21311b5 0x34e06987170096) (w 0x7c21e3c49114b5 0x2b5a1e9c297049a 0x119420644b186b2 0x2d605a83608967)) (q (w 0xd861fd80b10819 0x124404c857108b1 0x2661fb81ad078e 0x22e20d6c2c30a61) (w 0x269c090840d002e 0x2d60c3846d016a 0x276402880990185 0xff422e8437081a))))) (q (q (q (q (w 0x61e2928b4a8133 0x13561c8839b08f9 0x13be49f8353000d 0x2c4a27ac33f1431) (w 0x384007454588ba 0x15360a984c8801f 0x2c4a218c4ef0861 0x1fca2f9c3db07ca)) (q (w 0x12442f945ff82c2 0x1aca312c4c50996 0x3bc42743a38746 0x7342a240ef8b22) (w 0x151621b8625106e 0x17ee25c85fb10d1 0x250a312ca430991 0xad418f4629895a))) (q (q (w 0x8f44498b6c856b 0x1aa43de85448c63 0x8061008b128a8b 0x26c21784550b09) (w 0x27c2c2409b812e 0x103420784510c2a 0x13342c683f70136 0x27e2c6854a8137)) (q (w 0x1d5422ac51d160d 0x185616587688a97 0x18e653c812f06d1 0x1d2a321c58b129d) (w 0xefc1dd86478eb6 0x195e28f8b068ca3 0x2d4a32cc5c70d61 0x2d4232ec589169e)))) (q (q (q (w 0x12644bf465f8b12 0x199602989a08cc3 0x1c62a084a900e1 0x130204fc4fb013d) (w 0x10541d145f38be6 0x19ce2c4894e8cdb 0x1624339830711e5 0x19e61b289f48ceb)) (q (w 0x1ac205cc0b91139 0x170c2e386b500e2 0x14644ec86a90cc6 0x3c21d83f70d66) (w 0x1ad444086a8801f 0x2e1a331c5c10b8e 0x1ac435485451102 0xfdc21d800f0cc6))) (q (q (w 0x1ad44c486148a8b 0x1ac42a285c30d66 0x3c21d83f70cc6 0x2ccc10086aa801f) (w 0x8061ca83f70722 0x151624884971625 0x1acc358846b0be5 0x1aa42a285f38b82)) (q (w 0x4ec04c82010b86 0x3e2e186a9001e 0x193c2f9813f0d65 0x170c3548545001e) (w 0x11940a2400f8402 0x3c21b8b328133 0x4fe1838658801f 0x184a0a2c59912f9))))))) (q (q (q (q (q (q (w 0x164c2dd8a7f0456 0xa8410581b08403 0x21941ff80f28363 0x82e2c484990856) (w 0x22922a2c5510e79 0x229436d45f38096 0x193e57287408c2b 0xca2331c5cb0dc5)) (q (w 0x1b7a26fc4df0ffa 0x137c0d5867b887e 0x19f60d484e089bf 0x3ea342c3fd0fb1) (w 0x6a429546958b36 0x20840d488d48a57 0x3c4436469d965e 0x1fb43d482f68d43))) (q (q (w 0x1d5426d42f784ae 0x117423486008d47 0x195e19c86568d5b 0x2024c1930091) (w 0xd9a000c03f007a 0x11ac5cf403d8b12 0x6be23581ae807f 0x4f2077c49b01dd)) (q (w 0xbac0a8413d8926 0x2f60c080bc82a3 0x952067c469019d 0x11043c741818182) (w 0x1d62cc807484ab 0x12c21b3c3fd090d 0x12a43284487887a 0x1946175869c8963)))) (q (q (q (w 0x9820ffc58b03fd 0x12a4323426187ba 0x1a562bc86948c8f 0x2aa2119c23316ed) (w 0x6444e9469d8b0e 0x115619a84548d6f 0x13c2337c5990cdd 0x2a62c385bd0152)) (q (w 0x97a361c0070cf5 0x121c04f81e5066a 0xa0a0f2c55709ca 0x18212fc28d165e) (w 0x25ea19ac0050012 0x1b1e1ba813713e2 0x1b2e06b80e10dc5 0x214a05bc0b715e9))) (q (q (w 0x286a36ac51b1152 0x9a236bc5890932 0x15f434a8821058e 0x16f42dd84ed0a92) (w 0x126c2238834858f 0x13b60258698888f 0x112236fc4430e11 0x12c42644449892a)) (q (w 0x5be0b7865a8dcb 0x278a373c469071d 0xd1440b46e988da 0x1cac34187088ddb) (w 0x49423084588deb 0x14140d6829e824b 0xd24137826d09c2 0x6ac2c1857f0bee))))) (q (q (q (q (w 0xc84345848f0ed6 0x11744e041ad8672 0xaf434c429f87f2 0xce4220838d0a12) (w 0xaf6384829f15e2 0xdbc1c881ad0d65 0x139407f82bd005a 0x1c54384844104e6)) (q (w 0x7620d6c72b069a 0x9e42f785e50ab6 0x1a6439e81b71526 0xe0c01d85090a0a) (w 0xce414f8af1070a 0x1c2422081ad0e56 0x24c20d6c71501a2 0x12143a0867112a2))) (q (q (w 0x1f5c29a84810906 0xf4c33441d99526 0x1e6c0f842bd9262 0x68c28482bc8693) (w 0x7640d981b70d32 0x766390872b0d66 0xa5c0d1888b0691 0x1cac0d186b2857b)) (q (w 0x1acc28382bc8693 0x77c38443d38e56 0x16636f8059009a 0x118636f817d0241) (w 0x2520cec0550339 0x170c390409580ca 0x3240688b228bcb 0x1bee4d587208bdf)))) (q (q (q (w 0x1c82381c6690e41 0x6940fb47059262 0x14e0298ada834b 0x129e2cc84a70b75) (w 0x77c02689790c29 0x1c0c14d87090dbe 0x1c9433f86148e4b 0x1eb439547258e12)) (q (w 0x25e2392c7250536 0x1c9414d807f00b2 0x1b7c50840598e12 0x1cc429f873c80ff) (w 0x1b14453874d0b8e 0x9c14086f9045e 0x19c4242802b009e 0x1a2c52f805e804f))) (q (q (w 0x208418c830f004e 0x1c243ac826b0a2a 0x47403f87210d32 0x9e08d817b031a) (w 0x13c37c83730bf5 0x1de4345833108b6 0x160c12d80b910b2 0x18bc3388485004e)) (q (w 0x4740af818d02f6 0x1c8434c87090236 0x4bc395402780fe 0x1cf42e18741009f) (w 0x229c3a685c70e62 0x19c424282570d8a 0x13cc018822e88b7 0x17e20e4c4fb0392)))))) (q (q (q (q (q (w 0x8be1a783770832 0x171c39e8a010391 0xc64187822f0e62 0x116c13589ad1042) (w 0xdcc08a84150d16 0x1a640c6862f008a 0x1c2401384450df2 0x1c840bd8671090a)) (q (w 0x1ac27041c980fe 0xd140d584cd004a 0x9c0c681150e56 0x1cf2035c70900b2) (w 0x13642e381158ade 0x114c1f889af09ae 0x4d418c839b072a 0x17ac13689ad054a))) (q (q (w 0x7241fd825b05a2 0x1214117873100d6 0x18bc1b98671008a 0x1c8434c818d02f6) (w 0x9c22286f900fe 0x1c8441580590e12 0xce4395402780fe 0x1caa022c709059e)) (q (w 0xdba035c709140a 0xe3433480350a02 0x104c1c883a7070a 0x160c13688890216) (w 0x105402282bf00d6 0x1640138111021a 0x1160c887210e12 0x1844434883d0971)))) (q (q (q (w 0x106c30386050bfa 0x121402286f906e6 0x5ec390862f0ce2 0x57c0c88111031a) (w 0x32402c86990e12 0x1e40484045804e 0x1ae22e875507ba 0x236c035882b0e41)) (q (w 0x17c45d83210476 0x3f43ac88290d16 0x1640138415029a 0xc2c15f8821134e) (w 0x1ae02281210e12 0x1e605c85831051 0x1ac338807f81aa 0x11401387090242))) (q (q (w 0x1c84022882a80d7 0x1a2a035c06b0dbe 0x11143408993134e 0x1c24022806b0217) (w 0x12743aa404580b2 0x22cc3908a9d08ba 0xc844af85f30b96 0x269c345805f1176)) (q (w 0x1ae02c87090242 0x96c4eb85871355 0x123c4d7868b08a2 0xfe419c84cd067a) (w 0x5ee0f286fa8223 0x1a2c1fc801f1409 0xe241ec835d071e 0x111452f8053071a))))) (q (q (q (q (w 0x7e22a83391742 0x9742ce83f913ad 0x25044f38205071e 0x115432b84cd0b1e) (w 0x29e40bd41c98e12 0x17542f081d682f7 0x6cc1c3803b03cb 0x1792117cb5907b2)) (q (w 0x344117838f053e 0x7c22a81990c92 0x1c543848ba10672 0x1d040e486c502f6) (w 0x1aca00fc69914f2 0xe3c14f87210222 0xd541ae870908aa 0xdec560401f803e))) (q (q (w 0x137c35941119162 0x8541d9811107f6 0x2e8419c84db0c42 0x7c266835d0e12) (w 0x13dc22087028223 0x7c08887090672 0x208446a4111899a 0x38406b868a82f7)) (q (w 0x1f141ed838e8393 0x2b9413281cd0892 0x18540be86df0532 0xa6430a422f8532) (w 0xfe422e89e084bb 0x2ec27a872a84cb 0xb6c14e42cf8886 0x63c36286710c5e)))) (q (q (q (w 0x267c03e86f902be 0xac4444869900d6 0x1b6c0cc85cf122e 0x299c2df87ed00b2) (w 0xb3c1c780b5008a 0x2ec209836104ca 0x27842c185750886 0x22ca03ec7a70e2a)) (q (w 0xe3c22185f3116e 0x1e9c38a8265059e 0x1c8403e82990db6 0x2d610f825280fb) (w 0x15ac2b684d30a65 0x1d6c20f840f016a 0x12742a08a9d0b7a 0x97405ac3db0886))) (q (q (w 0xa6c11786db1166 0xe3c05d82910532 0x63e3908265059e 0x2ec13980b50c29) (w 0x53413282cf071e 0x1fac43a85f2816b 0xbdc12b871501be 0x2d4362858b0f9e)) (q (w 0x994167838f093a 0x11b405d82d50db6 0x2d60c7872100fa 0x5f4230807f0235) (w 0x63c39084430176 0x6444ca862480ff 0x110c05d849d016a 0x1c8413282cf071e)))))))) (q (q (q (q (q (q (q (w 0x1fe03f8671031e 0x1c54022806b0db5 0x48408580790392 0x11b422180bb0236) (w 0x1ae0c7872100fa 0x1d04035819115c9 0x11b402c872100fe 0x16605d872100fa)) (q (w 0x172c36d80b30089 0x72406a871501fa 0x46c4d3812100f2 0x24c2035c0590176) (w 0x16403580798532 0xc5c340805280d7 0x16403c80bb023a 0x1e603c805880a7))) (q (q (w 0x24d402f844d03c1 0x1e9c3e483f7002e 0x6340c280270e2a 0x4740358059096e) (w 0x24c402c40178176 0x14c03c8017004f 0x77c026811c802f 0x14c00b80bb0536)) (q (w 0x15dc2dd89aa802f 0x9b4228844d061e 0x724011893513b6 0x1e9c3e483f701c2) (w 0x9c3a480450e2a 0x43c02c84b70176 0x5e0358017021a 0x20aa013c5cb00b1)))) (q (q (q (w 0x9c36d8045030a 0x10ec38a80590176 0x5e3848079002e 0x7ba013c2570f99) (w 0x1160a8868b0052 0x14aa026c4830835 0xe3c2258053867e 0x15e42bd8673085e)) (q (w 0x1e1c4838163094e 0x1663a085890ce2 0x6cc0db8a6d0e61 0x23b42f685d880bf) (w 0xd0c295406b8196 0x3b4073838f0d16 0x58c25385790ce6 0x19c43c3890700b2))) (q (q (w 0x162407f86f900d6 0x1054490805f096e 0x1c2203cc7410d32 0xe2a03ec3490bee) (w 0xedc299407f86ae 0x4fc2d540b38432 0xecc16540b58b26 0x162418386750f26)) (q (w 0x2d62c480b50cb2 0x50206ac8791131 0x15419b40df8492 0x42e0c18a8c81fb) (w 0x692086c4fb03fd 0x2d4359405580aa 0x1ad435485cb0d3e 0x2d633686a71666))))) (q (q (q (q (w 0x1a94359876d14c9 0x43e2ab86b5016a 0xe8c087800f0d49 0x43e1cd8144801f) (w 0x16f43ad84ff04fd 0x151c1af80a909f2 0x1aaa054c4cd0b12 0x2d41d184990cbe)) (q (w 0x4a435986b50b26 0x1ac42e0800f0d62 0xf1450f400f801e 0x24c1d5806c816b) (w 0xafc0d88229117e 0x2094497406d9042 0x46e12682c30c62 0x1c42094c2b70b51))) (q (q (w 0x132c08c83a9027a 0x4662358a650882 0xfc09fc783001d 0x5163e186fc8283) (w 0x1c340a083a11126 0x171c38a85c10e2e 0x2cda0a0c7130c5a 0x6c42b54151893a)) (q (w 0x12742a083db0b7a 0x214c22f846f0e22 0x1c3c2c9899b0a36 0x2eea0bec14102c7) (w 0x29e4097891110c2 0x3a0c2c53b110e 0x5f438a418d9042 0xb0c429892082fb)))) (q (q (q (w 0x3a0c7c593001e 0x63c38a41a5851a 0x5f438685cb0d9e 0x13e4287417d8282) (w 0xf6c59b856d0782 0x1e2c59c87110456 0x14842b88595047a 0x1e8c5c582af08f2)) (q (w 0x11ac4e58a8d0c1e 0x3c37e879f0586 0x170c367870d0e2a 0x5040be87170b8a) (w 0xb0c3d1870e8283 0x5f637e846b001e 0x1c342e1818f0e2d 0x514386417d82fa))) (q (q (w 0x5162e087170b8e 0x5140c7c2c3001d 0x3a0a2c17d0e26 0x51438a417d9116) (w 0x1c540b1870c83bf 0x18b42e285cb0e2e 0x1120b1c1df0d9e 0x29bc4ba817b0162)) (q (w 0x249a022c88b0f36 0xa5c41082c90bd6 0x1cac28482bc83bf 0x156427341ef8096) (w 0x181c2fe861b06ee 0x1cf4362803b13aa 0xd241e9804503e6 0xd3c00b86490e56)))))) (q (q (q (q (q (w 0x12c39881ef0df2 0x5fc57c8720808b 0x13fc15e41ef8326 0x6f40ef41f3808a) (w 0xd3c39881c38386 0x3440f981b30fee 0x7fe02580170c92 0x1caa10cc04b0e55)) (q (w 0x70e02581c303e6 0x15442e80b1065d 0x7fc37c850900fa 0x12c11b81bb0432) (w 0x1f60e18045052e 0xac0ff8ac30df1 0x12c03e81df0432 0x77a03ec1c3008a))) (q (q (w 0x1f436281b9037e 0x11602581c3008a 0x18142e18797158d 0xc2402381d70bc2) (w 0xa7c578838480fb 0x22242f281bb8882 0x19440d4807d0df2 0x66400b86490d32)) (q (w 0x6cc019874102f6 0x72c398802b006e 0x17ac12b88c10d16 0x1f6395828d1042) (w 0x1b1433880e5113d 0x1d0403e812d02f7 0x2304052868b0066 0xa3441085eb11ee)))) (q (q (q (w 0x1b144a9865b04ae 0x1caa03ec0170c92 0x170c2a841bf8a2a 0x11dc01d80471552) (w 0x123420d860b0bbe 0x324395851502f6 0xa3442582810e82 0x1b144a9865b04ae)) (q (w 0x1be20bdc0170c92 0x2184246862f0ec6 0x1c840af87730326 0xc2455485c3064a) (w 0x1c820e1c5b10e56 0x33433885c31352 0xd4428841c38386 0x13ac274861d0ab6))) (q (q (w 0x17a430d800103aa 0x106c30586070bbe 0x19c40b089bd0902 0x1d042f78ae101ca) (w 0x1bac39585150386 0x1924053817b0366 0x6644a9865b002e 0xa3412b80a504da)) (q (w 0x5fc4df40018d8a 0x20e1c0e5014f 0x5ec10e82270436 0xa3412b88450e62) (w 0x1a640fd86c505d6 0x11040aa400180fa 0x1be4317868102fe 0x192434c80470082))))) (q (q (q (q (w 0x57c2fa4155802e 0x75c2f385dd020e 0x3940aa41cb8366 0xec175828d0d16) (w 0x394053862e81cb 0x6640e5803b0082 0xa3400b86490d32 0x29e10e8225038a)) (q (w 0xa22072c0b1124d 0x87411280a70386 0x72c020862f0076 0x714072826d0332) (w 0x5c324828d04ae 0x190c33440a78d32 0x110439084d50682 0x1a2c1fd86811162))) (q (q (w 0x254c12b828d135a 0x1d04570881101ca 0x1be40538671025a 0x9b40cc81cb008e) (w 0x5ec0e2800101ca 0x1a6403e81fb05d6 0x95c14680170c92 0x105436289530cb6)) (q (w 0x8c40b87208003 0x39428a826d1242 0x1c5412b80f111fe 0x1c7421b872080fb) (w 0x20b432880e51242 0x1f44928289050e 0x438a83f70b22 0x6362828d04ae)))) (q (q (q (w 0x17643a0805f0b99 0x11c08385c30cd2 0x1c8437c892102e2 0x192420a84370872) (w 0x2fc32d80a5002e 0x29e5a485d880fb 0x2c2a083c0d10422 0x1c8422086f9014e)) (q (w 0x1f438a80d1020e 0x196c05280170c92 0x2134173407d817e 0x18bc338806f07d6) (w 0x5b40b0803b0df2 0x29c3ab8aa71616 0xb6406881070e42 0x1c84519867080df))) (q (q (w 0x11c0b881610df2 0x1caa083c1030202 0xb9c41082690352 0x29c080412d85e2) (w 0x4b433880cb02c2 0x196c00b864905b2 0x1b2096c0a5017e 0x18bc01d88bf0036)) (q (w 0xb640538167020a 0x32c18788210582 0x5c324890302c2 0x9b43f682e70ce2) (w 0x6e000869904d6 0x6a036c0a7020d 0x248200dc001025a 0x178c390800b00a6))))))) (q (q (q (q (q (q (w 0x283c33882e70936 0x286c03680c90196 0x5c32480a500fa 0x213a029c41505b2) (w 0x6a449087210936 0xbc4173882104e2 0x1bd437c407d882a 0x5840538105008e)) (q (w 0x3b403e412d8196 0x1924029812d0ce2 0x26aa029c2d9002e 0x9c449081a905d2) (w 0x196c13d80bf0e42 0x14e20a80531206 0xb9c41081a904e1 0x64c40e415585e2))) (q (q (w 0x59c17487210c5e 0x5543388839090a 0x5ee38a80170c92 0x29405f806f0cb5) (w 0x1824395841b02f6 0x34413b80a70be2 0x5c32480530e2a 0x1f438a405385b2)) (q (w 0x23c406480d10ce2 0xb6400b864904ee 0x5040bd841a80df 0x240c18780cb025a) (w 0x6ac0aa82710ce2 0x17c42ee86090e56 0x14c072868b00de 0x15dc2c0858304b6)))) (q (q (q (w 0x192434c82d90036 0x1bea00dc001002e 0x157c19285b9097e 0xecc2988821047a) (w 0x12bc138840f144a 0x1cac0d583450302 0x16042c1825b0d16 0x14e07285770afa)) (q (w 0x13f4088406f837e 0x1f40ec873080fb 0x1104341871501a2 0x44600b86490d02) (w 0x16cc3a089070b79 0x24cc13a84e90a6a 0x178438a874f0c32 0x4b60db820906da))) (q (q (w 0x241c55c86730e05 0x5c32489330ce2 0x171c39041418b62 0x13c439e85c9086e) (w 0x163426681b300be 0x17843a7814082ab 0x2042a4815503ae 0xacc3f6858d13ae)) (q (w 0x9b40cc826b1042 0x5c32486f9008e 0x5b4406862e8103 0x240c00b864902be) (w 0x5562da80a68283 0x106c1a680fb0e82 0x4142ec860513aa 0x3440f281b30282))))) (q (q (q (q (w 0x1cc426680810e2a 0x44437c8047025a 0x1bc34589ad07f6 0xacc3f680170c92) (w 0x14c135826d0332 0x39434c80010036 0xf3c2ae811480df 0x2060ed83790462)) (q (w 0x18bc33888cf0115 0x22e0af816d02c2 0x4ac2c68a070ea9 0x32c32287150ce2) (w 0x22c04080c901a2 0x13441c0812d0e62 0xcd419884d909ae 0xfec08884110df2))) (q (q (w 0x192413985150d16 0xb041598903002e 0x9ac410826d0332 0x1a64000801b00a6) (w 0x206395806f01ca 0x10441fd81bf0659 0x20402386f91112 0x1fb413680170c92)) (q (w 0x39434c801b00a6 0x115c005405380de 0x1bbc4d6406f86ce 0x1b439e803b014a) (w 0x58417182f90fe6 0x192451986710196 0x9ec32d8003002e 0x10dc1fb86d70e82)))) (q (q (q (w 0x163439881b70aee 0x16cc03640818d32 0x56a045c1b71526 0x19c43b9807b0936) (w 0x29404580c90196 0x664134826d1042 0x1cc404086f9025a 0x1a6418485770b1a)) (q (w 0x6c00080170c92 0x1d0413d865b096e 0x10dc1fb80530dae 0x32c171806c80f7) (w 0x126c5098671014a 0x1d0403d8a1b00de 0x10dc13d86d70cb6 0x400b86490d32))) (q (q (w 0x9e2036c3f700a6 0x19a43a7874100be 0x41c03dc5d90b86 0x16602c86688103) (w 0x1d04483858911f2 0x22e2e18721002e 0x196c04080c90196 0x1c8449080a5017e)) (q (w 0x20600b8649082a 0x2484045c08b0e41 0x32c06484150e42 0xc7a083c0170c92) (w 0x13e443380fb0aa6 0x1cc40d9836306ca 0x6a409681e5040a 0x9c42c082590332)))))) (q (q (q (q (q (w 0x1c84490826b0f32 0x5c3248047082a 0x44602f866881f7 0x23b208ac2790e82) (w 0x3ec481817100f6 0x20434186f9020e 0x105403687211242 0x400b86490d32)) (q (w 0x19a2036c0530036 0x1340d9874114da 0x1cac3a7860504f2 0xdb447687310bb2) (w 0x3440ec404d81a2 0x1c840b8804d0df2 0x3ee03e872a80f7 0x1be403d81078e62))) (q (q (w 0x1a643908171009a 0x41a095c0170c92 0x4ac00b8649035a 0x41e000806d0e2a) (w 0x1dcc55c85d11551 0x1cc425b83090ce2 0x4b600b864906da 0x12042c382c701b1)) (q (w 0x275420d87410366 0x1d3c30282e304f2 0x4b423b85d9014e 0xdb4398872b099a) (w 0x4ac08386f9008e 0x1c54068801b0d32 0x5c324800100da 0xcfc109896881b3)))) (q (q (q (w 0x10440a588c5063a 0x160c138846d0316 0x41e05f826b04b2 0x1cac3988505003d) (w 0x7940ed81b7046a 0x13431786f90082 0x1c84415815f0312 0x2fc1388199020e)) (q (w 0x34406c89030cb6 0x14c001806d0e2a 0x5c32486990036 0xb8c08a401b8002) (w 0x1764053872b0e9e 0x19c431780cb02ce 0x26aa00fc1770312 0x17643a7827900be))) (q (q (w 0x22c38a405382ea 0x192406480d10196 0x5c3248053002e 0x18bc39586690e42) (w 0x2b4c38140538e42 0x1c8400f890300a6 0x5c32480010cb6 0x13ec4d840538d32)) (q (w 0x254317406d899a 0x23b42b2803b0df2 0x32c0b580a7020a 0x1d0417482f50ce2) (w 0x196c00f873d0b86 0x171c16c80170c92 0x1a64000872100a6 0x19c40b3862e803f))))) (q (q (q (q (w 0x14e17482f500ca 0x20e4398806d05cd 0x14c1b6841b1552 0x28dc2f886f90c12) (w 0xb64053872b04ee 0x62c05f846d0296 0x192413d871501a2 0x128420b4053802e)) (q (w 0x81455487450442 0x11b4091892f119e 0x1ffc345408b841a 0x2245548127157e) (w 0x18c0338251119e 0x22c33881670c5e 0x11b40a581470646 0x2fc05380638316))) (q (q (w 0x192413d871501a2 0x196c00f8053002e 0x19e34c80011206 0x151c1d5808907e5) (w 0x120439885bd142e 0x106c51b805f036e 0xb8c395874104f2 0x22c3a786050ce2)) (q (w 0x19c03183230bb2 0x51c0a580d100a6 0x9ec236818b0e2a 0x240c32d80bf003e) (w 0x400b86490d32 0x161c1708730803f 0x14d411087e10b76 0x119c31740538b7a)))) (q (q (q (w 0x1d8402380410df2 0x127438a838f08d2 0x18e24084990926 0x53c0fc83d1010d) (w 0x176c05381b50bae 0x11dc474848b0912 0x1040b080cb0ec2 0x11a4578880480cf)) (q (w 0x131436b84c908a2 0x162421b85370b76 0x1cf4033871507ee 0x81c12282470c5e) (w 0x12dc03185bd00a6 0x58406586eb0e6e 0x11c2a240538462 0x170c43787610076))) (q (q (w 0xee3a080cb091a 0x102a033c437089d 0x1cc2043c4691492 0x20dc0cf873d05f2) (w 0x10dc0338087071e 0x1a0c490408987ee 0x26c006408b882a 0x3cc509800512be)) (q (w 0x23d450d842f01ca 0x2562c683f7002e 0x19c043819f071d 0x19a204dc3f7086e) (w 0x29c171807980f2 0x248403e86f911da 0x32c20a809b0e42 0x5c324867102c2))))))))) (q (q (q (q (q (q (q (q (w 0x36634c8001003e 0x41e02680fb0df1 0x2c242de41158d32 0x1c8402980630646) (w 0x36438a803b022a 0x192433881610196 0x1a64000801f002e 0x1be40d6807a80a7)) (q (w 0x16f203dc71506da 0x18c105838f0786 0x19c3a086d7010e 0x32c1398089086e) (w 0xfdc00b86490ce2 0x22c04080e481b3 0x1c8403580818df2 0x1cc40db807b01b2))) (q (q (w 0x1924338816100a6 0x1a64000801f002e 0x1be4052808a80a7 0x192405388ed0202) (w 0x13bc06d406b802e 0x1b5c04380630416 0x10dc033809b0e82 0xfdc03587210112)) (q (w 0x192433880cb04e6 0x11042644087802e 0x18bc03186f907d6 0x11dc0b38721008e) (w 0xec39880a7022a 0xb64043871500f6 0x19c4065816100a6 0x400b86490d32)))) (q (q (q (w 0x11243734053803e 0x18bc220898f08ce 0x41402380410df2 0x18e06882d9014e) (w 0x1a543aa88130cf9 0x16f42dd84a70a8e 0xd342da87410b0e 0x9e44ea84cd0366)) (q (w 0x29c395874f0c0a 0x1d8408284810bb2 0x18c07d86f9008e 0x1cc438a80d100a6) (w 0x1924000801f00f6 0x1caa031c699002e 0x131c2508aa90a96 0x1cc41c7846907ce))) (q (q (w 0x21e00b864900f6 0x6a40d580290119 0x56404e86c701f2 0xf7424f8391017a) (w 0x28f4270408980ee 0xb9c04881a900da 0x1cac26680890622 0x131c26484050806)) (q (w 0x9cc24f83dd00ee 0x1cc4029813b0036 0x18bc34c800100f6 0x192400f806302da) (w 0x16642dd406d802e 0x2aa417a80898b0e 0x117424a84c707de 0x1cc4029806d010e))))) (q (q (q (q (w 0x18bc34c800100f6 0x192400f806302da 0x5c40834063802e 0x1ec39880630e42) (w 0x5c32486990e2a 0x241a031c01f0002 0x10e407287950b86 0x1b6390814d0116)) (q (w 0x17643a7811104f1 0x2444334408791da 0x3240ad8435016a 0xbd42c48907010e) (w 0x1b437c85c30e82 0x192439081711242 0xfdc20a814d002e 0x2d407286828117))) (q (q (w 0x2c451f408d8062 0x56c0ab824b01b6 0x213c216858d011a 0x1bb2046c49b086e) (w 0x39c076868b01ca 0x18c045872b011a 0x7c000869900a6 0x12ec0f081ba80a7)) (q (w 0xce412a80e509de 0xfdc341829f1376 0x2a404a4063886e 0x1d040db84990e62) (w 0x29c3a782e31266 0x18c37c84090bb2 0x12dc21b81830ee6 0x5c32482730612)))) (q (q (q (w 0x1b42e1807880c7 0x19240318721032e 0xc4c0af813b002e 0x7c029801b0e56) (w 0x18e04286990002 0xb8c3a080870101 0x5fc390867100d6 0x1924031862f0326)) (q (w 0x1cac189815f002e 0x1a6400080530036 0x1b42e1805880c7 0x32c33887730306) (w 0x192418480630192 0x6c3958313002e 0xf5202cc00100a6 0x53c0c2873d046a))) (q (q (w 0x29c01d862f0bae 0x1c843b981ef0bb6 0x11c0268761020a 0x344398807d0df2) (w 0x1cac02c871500f6 0x7c029815f0626 0x1a6400083090036 0x81200fc0170c92)) (q (w 0x1194401403b854e 0x14e0708678809b 0x25da02cc4a3021d 0x1cc2358a271542) (w 0x1ae24a812480c7 0x1b60c5846d0989 0x2aa402580630e25 0x1e6220870680c7)))))) (q (q (q (q (q (w 0x1e7203dc04b1551 0x12c39e407d88d2 0xe0a040c3f70e26 0x11ac39e408586ae) (w 0x27043c1872a810f 0x3c0408063010e 0x1bdc03c86f70e0e 0x18c334871e80c7)) (q (w 0x201a03cc7130096 0x11344bb408193b6 0xecc490865d0cbe 0xb0c3bb85931212) (w 0x3c20a86691566 0x18e03c80630e3e 0x1e4c3c188c704e1 0xac1c240798586))) (q (q (w 0x6742994037806e 0x142c4e6805501fa 0xfa40178293049a 0xb5c151889880ab) (w 0xad43f34087912a 0x2361d985328117 0x140406a8257010d 0xbc18c89cd0ad6)) (q (w 0xd6428b409587d2 0x15542b6409b8a02 0x11fa04ec3e90266 0xe6c24b8aa10a6e) (w 0x2a62aa859f0722 0x15aa058c02f0e55 0xbac18682170152 0x16441f4802f165e)))) (q (q (q (w 0x8f418c82ba816b 0x2540fd80a881b3 0x16441f4802f0ad6 0x164405a80d9064a) (w 0x15f406a40958fb6 0xbbc24c881f0b7a 0x4c53540a98b22 0x2c404381ab0eba)) (q (w 0xbc0458095042e 0x26c05487db0b22 0x21e21e805507d2 0x274045c5050161) (w 0x21c17282eb125e 0x10f404d80550152 0x61a043c1a507d2 0xbc3844095848e))) (q (q (w 0x12d44ac836e8137 0x33c234810b12de 0xe441ca809b0882 0x276043800307d2) (w 0xdbc009850114b9 0x1c22e896f0826 0xcec220800307d2 0x2c61aa8ad68153)) (q (w 0x2d618a831b1391 0x85401280c1001d 0x21841be80b30a66 0x204405a856d0ad6) (w 0xf0c35b84c90306 0xbc00183e91322 0xcec05480b100aa 0x22c28b40258882))))) (q (q (q (q (w 0x26c1f48441004a 0x960318087013a 0x3a02ac86b001d 0x40074087808a) (w 0x26c0178273010e 0xf1c277400182c6 0x164421e80e91036 0xd9c219800a810f)) (q (w 0x22e2c8843d01e2 0x22c01780870d15 0x15aa000c0250002 0xeb41d784cb0636) (w 0xa140e280370aaa 0x16441c883e914c2 0x25242c180f10a72 0x149408b4037887a))) (q (q (w 0xb9459782eb125e 0x3c429c80370117 0x22a01bc39107d2 0x2494007408b8722) (w 0xffc21e88810116 0xdc1c980e907d2 0x1404398403789ca 0xbc398408b805e)) (q (w 0xca40158a60813b 0x121c4ad881b0b06 0x2cbc04e83590f1a 0x10f41f4808b012a) (w 0x3c407483928117 0x1f201bc0370116 0xcc07a407d8882 0x64404b8051096a)))) (q (q (q (w 0x11a4180807d0216 0xe442208913019e 0x23f40074051872a 0xbc02887088117) (w 0x30c1fd825480a3 0x42c0c884b50512 0x33c234830100fa 0x14404d84411226)) (q (w 0x41c88395006e 0xbc37c8063004a 0x964a9800e8003 0x1c5438480450035) (w 0xde00b86488037 0x271a022c1a7016d 0x14618f81d1110e 0x1c3204ac04b0289))) (q (q (w 0x124c04440978096 0x151c1af86468113 0x27617588448137 0x1be4338816b11d9) (w 0x2c615c814a8153 0x27aa05ac0e10cf5 0x2d44c140b78a8e 0x206040800e816b)) (q (w 0x2d605a80d71305 0x1b0a060c3f90965 0x184a061c00d0016 0x2a2067c5470952) (w 0x2c1e440d58196 0x118c23980c281af 0x98401f84ca81b3 0x412074c1930092))))))) (q (q (q (q (q (q (w 0xf8406140a18142 0x12c42a681e881e3 0x3d624c866105fa 0x1fe0618a7b00fd) (w 0x16aa07cc4910c01 0xb0400740fb972a 0x118c1ca8b9081fb 0x1d2c1e18612820f)) (q (w 0x2872085c5890952 0x102c18384a30eaa 0x3ec3b382011016 0x16241fb810b172a) (w 0x1a642c9804b0d22 0x37606e89f8821f 0x164c183807101f5 0x16242e386970d32))) (q (q (w 0x446276869081f7 0x3ee34d868f01f6 0x44208ac8c1001d 0x1a3c07d8693086e) (w 0x3ee34d868f021e 0x43e34784010d31 0x1ab408780f9155d 0x1a6207cc1110d1e)) (q (w 0x3e4550868f08d6 0xb1403440f98222 0xe540bb804d0132 0x24c0088060809b) (w 0x18613d800e8023 0x2852034c0bf001d 0x24e41b860108de 0x1f02087c0150d31)))) (q (q (q (w 0x1c4300811187ca 0x1a6c0398b1d0932 0x102208bc5c50d32 0x48e06582e3014e) (w 0x64c1fa864d0c4e 0x1a1c049868d0316 0x1a5c017807301f2 0x43c2e086330d32)) (q (w 0x24e08b868901f6 0x24e04984370d1d 0x1a4207cc0fb0d11 0x24e34c804b0126) (w 0x1a4c2e585c301f1 0x28ec2dc40938126 0x12b445640f98a86 0x43e12d800e81f7))) (q (q (w 0x129a058c0bf0161 0xa6400740bf85fe 0x4961f38ba8822f 0x3a093c19b001d) (w 0x9b4007412b84d2 0x4ce135800e825b 0x3a09dc2b3001d 0x2ec0074141857e)) (q (w 0x516137800e8177 0x3a0a3c271001d 0xa5c007414b84c6 0x55e0d0800e829f) (w 0x3a0adc28f001d 0x68c007416b84ae 0x5d60d4800e82e3 0x3a0bbc1ab001d))))) (q (q (q (q (w 0x1d24007417b859a 0x606438800e82ff 0x3a0c2c851001d 0x1f24007418790b2) (w 0x65e3f6800e8313 0x3a0cdc7d5001d 0x1edc007419d90f6 0x68e475800e8343)) (q (w 0x3a0d3c94b001d 0x258c00741a99272 0x6b64af800e8357 0x3a0dac681001d) (w 0x240c00741bb8ed6 0x70e490800e837f 0x3a0e2c563001d 0x1f1c00741cb9472))) (q (q (w 0x7564ed800e83a3 0x3a0ebc60f001d 0x2a3c00740a38146 0x77e322800e83b3) (w 0x3a0f2ca6b001d 0x79c00741e98f4e 0x78e0f1800e83cf 0x3a0f7c48f001d)) (q (w 0xc1400741f38cfe 0x7fe58a800e83f3 0x3a103c79f001d 0x52400742098f32) (w 0x83619e800e8293 0x3a0b2c165001d 0x235c0074211873a 0x866544800e842f)))) (q (q (q (w 0x3a10dc4af001d 0x1744007421d855e 0x89e1b0800e844b 0x3a117c321001d) (w 0xcc00742318bd6 0x8de328800e8067 0x3a11ec52b001d 0x97c00742458a2a)) (q (w 0x9e013800e8493 0x3a00bc017001d 0xdc007424b92e6 0x6e00d800e806f) (w 0x3a022c045001d 0x46c00740e581ca 0x146028800e8237 0x3a00fc01f001d))) (q (q (w 0x237c007407980f2 0x3e058800e84a7 0x244109810f0289 0x80c18882e70552) (w 0x1e4a048c0bd00ee 0xe141a584d30336 0x82c00181e100fe 0xe4407a80730932)) (q (w 0x10f433083c307ae 0x1fe54882fd0456 0x4d2058c3d701e1 0x16244a640bd88a6) (w 0xfdc21c88e281e3 0x43e24c8aae81eb 0x80e4f180af0725 0x952105ca270db5)))))) (q (q (q (q (q (w 0x276421f421387ee 0xfdc4a483710002 0x84c0434001887a 0x22cc10540018002) (w 0xed40438499144e 0x20a043c001087a 0x14b40ca81fb041e 0x1d0424c810f0986)) (q (w 0x4c00c83b90b8a 0x26ec345820310aa 0x164407b894901de 0x1f451383e1010e) (w 0x82c1fb843d0666 0x65426240138002 0x1c24884c107d6 0x10f407786e910aa))) (q (q (w 0x41fb859101ee 0xa5434540018026 0x10f41fb89490002 0x2abc33d4001810e) (w 0x3cc1e384308027 0x2a00cc43d00de 0xd6c21e843310c6 0x28742d68aa880fb)) (q (w 0x20e09881fd054a 0x20c22c8aa10185 0xca403e8429155e 0x15c42c489d90816) (w 0x26ec1fb843d0032 0x89a041c2130002 0x27640094087887a 0x126c51983f7087a)))) (q (q (q (w 0x1f2009c0870106 0x2b4205832901c2 0x84c1fb843d10aa 0x10a403683de8107) (w 0x4c2c4821300fa 0x10a4557843d0106 0xbb2036c21300fa 0x1b433d86c91226)) (q (w 0x2bc21e89e30b12 0x5e2036c0830026 0x1bc00c867b07d2 0x4c4f180af00da) (w 0x41fb843d0106 0xfdc21e840d0426 0x4e03186d88003 0x11ac06180f51551))) (q (q (w 0x66000846908ba 0x293c000846b0e55 0x1174234838f0032 0x16da000c00108d6) (w 0x662c485990946 0xeb42be80210289 0x1e8c42984dd0daa 0x28840ee4021831e)) (q (w 0x18e00089cb0a32 0x1b443798b670e41 0x1f62bb812c80db 0x15a2041c4990dc9) (w 0x892043c7fb0362 0x12c0b140af8306 0xfdc5928aa901df 0xe141ab85750af6))))) (q (q (q (q (w 0x11141c6850509fa 0x3ce19c8a5f0cca 0x11cc08e81170c29 0x35c28281cb0176) (w 0x3cc1b7803507f2 0xe141c684fd07ee 0x297c33284450672 0x58c2db807a806b)) (q (w 0x35c1ec83bf077a 0xfdc01a81cb074e 0x297c2ba857b07f2 0xd619c8445030e) (w 0x11f45c4851b0d45 0x2c1ec808480f7 0x2141068398810b 0x2814060857f01ae))) (q (q (w 0x8bc28280690fa6 0xfa403d40698672 0xe6419683830816 0x8bc282832b0726) (w 0x101a034c0690672 0x6ea03dc08507c6 0x1a2042c20d0afe 0x1414042833900f6)) (q (w 0x2ed414f86fa80d3 0x1c1203dc33900d2 0x15842718175129e 0xa7c2b9807b0b6e) (w 0x102c228844d176a 0x1a41cf840707f2 0xce4282822f010a 0x18bc119869880f7)))) (q (q (q (w 0x66400f80370db6 0xfb403d85f702e2 0xe7c50280a5080e 0x21403483f9176a) (w 0x1a62828339045e 0x35a00fc01f1261 0x1c8203dc3fb07f2 0x1a42208439012e)) (q (w 0x214025801e810b 0x7e034843902c6 0x306034843902c5 0x35e02582e91261) (w 0x16e42a1817d0409 0x2c6406b804b1262 0x15cc2bc8085003e 0x110437d80c10672))) (q (q (w 0x1a6060804b00d2 0x7c28281710bed 0x5d40a2401f80d2 0x21623a898480d3) (w 0x126409e80b10981 0xf7406340c1887a 0x149c18882290186 0x16bc5ce82170b2a)) (q (w 0x63c0c98b4d03ae 0x5d445485a8818f 0xc8c0c782e70a52 0x30a06bc18f0c62) (w 0xbf403f846f0a8e 0x1c2a03fc0010182 0x1c13e40c18002 0x1c43e0800d0016)))))))) (q (q (q (q (q (q (w 0xfa406085890932 0x1c2a060c43d00e6 0x10f403980c100fe 0x25407f82730002) (w 0x3ce169863c8183 0x12c31f87bf0231 0x3ce18484b701e6 0xfa403887c10c75)) (q (w 0x10f424c807300fe 0x1cea03fc0f3002a 0xd416e87a1020e 0x644418870b08d6) (w 0x30403f864b0f22 0x1fe1b884b704e6 0x10aa060c0130b82 0x16bc2b8857b0976))) (q (q (w 0x431e40f38b52 0x30207ac095002a 0x3061b883090a42 0x15e21e807300ad) (w 0x7ac29782fb063d 0xe1402d850b03da 0x12401c834b0012 0x29c455085a506d6)) (q (w 0x10f402b83d706a6 0x1405541078002 0xe14269838a800b 0xffc07b816500b6) (w 0x1401c81070012 0xf5c219804906d6 0x9cc060805706a6 0x3d407f807f0b62)))) (q (q (q (w 0x17040094005887a 0x2a8407985a30252 0xc241a983d7039e 0x1421e807f06e2) (w 0x11bc0c785ae8027 0x254002801300ae 0x11bc59e85ae800b 0x68405d86368027)) (q (w 0xe600a8191022e 0xb641718a910e15 0x199c0b08ba680af 0x31a02dc8d90eee) (w 0x165c28d8139066a 0x7440a481e70e6a 0x194c31581d70b5e 0x199c0b08167174e))) (q (q (w 0x294082815f031e 0x1bc404980470206 0x2cec301407f8c7a 0xa2c0c7801314e6) (w 0x16a4266823e8157 0x5642cb82ab0a9e 0xc4412888cf0476 0x10842138011079a)) (q (w 0x1dc04880ed084a 0x102431580e9024a 0x29cc0558471174e 0x1fc24d828b0026) (w 0x2940d0805b0e16 0x11c082810302be 0x63c31e86f10126 0x57c0c980a08023))))) (q (q (q (q (w 0x4631e8011040e 0x170419186310e0d 0x199c380870b0306 0x29c16c80571522) (w 0x63c04a80390022 0x5dc1a34011800a 0x1c04383802101ae 0x63c24d80130b82)) (q (w 0x199c0c188d90e16 0xe431e80110196 0xca2002c005012a 0x10dc1bf822700de) (w 0x15ec04a81dd0a32 0x1423581d70ae2 0x149c0614005831e 0x16ac1bf80ea8023))) (q (q (w 0x11ea009c46b05be 0x1af2010c3910736 0x26d201cc005005e 0x419486cb06b6) (w 0xd410c81b50376 0x10ec0c4811703e6 0x16ec37d403587ee 0x63c187847d089a)) (q (w 0x25e40bf824b00fa 0x2e401181d50242 0x2ec08b895d0006 0x6241d683f70876) (w 0xe0b1803503d2 0x3f409d80bd0145 0x6240f481d50652 0x2ec08b843b01ba)))) (q (q (q (w 0x8240c7847c8047 0xb40f089b5089a 0x269c08e87390322 0x10ec05d811701c2) (w 0xd60f48189075a 0xd401183450005 0x1e2001c1630312 0x7dc0494023838a)) (q (w 0xe00186fe80af 0x4fa00ac015002d 0x24a02dc18f1276 0x54001406f82e2) (w 0x504022400382c6 0x10ec01a8080802b 0xa01ac1170176 0x5c0c78035125a))) (q (q (w 0x44c05a404582c6 0xba40118677002a 0x25b402c88d30cbe 0x16c5ab80210186) (w 0x16240e2813f0b26 0x5c0c78035008a 0xc25b8163022e 0x562be81328007)) (q (w 0xe00b804b0005 0x8623984630015 0x18e444383bb0ad9 0x8e27d8a790a76) (w 0xe5a01ac0e303f1 0xe5a022c4ab094a 0x99c0ce40778a42 0x1c8c54f85190296)))))) (q (q (q (q (w 0x171438585910b96 0x66a03cc19b01de 0x1e60bd807916e6 0x2a4425181c300ed) (w 0x2bbc46989f30f26 0x2bdc20a81a900e2 0x238203bc07901de 0x1435c40798b26)) (q (w 0x170c371407d805e 0x27cc30b407d80fa 0x12c3708589060e 0x1a2a03fc68b0cf6) (w 0x1f603f86c900fa 0x1a2c19481dd0cc5 0x1b8203ec07d0c46 0x1f6345807d0096))) (q (q (w 0x18d203fc3e90161 0x162c05f40918006 0x11624d80448143 0x152a02cc58900b1) (w 0x110418040a38722 0x2c62c380ce8157 0x197a05ac2f3130d 0x5ac12440b98b26)) (q (w 0x2f62c480fa8177 0x15f40cb803b0029 0xee1208092802b 0x24a05fc2430125) (w 0x93404940c1824e 0x33e2838092818f 0x24a06bc5030125 0x8e404940dd829e)))) (q (q (q (w 0x38e0ab809281c3 0x24a074c15b0125 0x6f404940eb8372 0x3ce0e0809281df) (w 0x24a07ac1f10125 0x1f430f409383ea 0x2ce059856a80fb 0x10242b682510c5d)) (q (w 0xe3c32d83db0a7a 0x1b6c234845d08da 0x2d1a07bc46d02de 0x3ee0688a5705c6) (w 0x2aa207fc0950e55 0x1a542dd41078b62 0x6cc1a68481047a 0x275420d87550186))) (q (q (w 0x161c05b808904f2 0x19a455484cd0e42 0x1d3c30282d901fe 0x34420a85d9014e) (w 0x196a087c36d0e62 0x11dc0c6862f010a 0x2aec338854902ce 0x30c2348a751046)) (q (w 0xb6405b80890eaa 0x2aa413b87210b0e 0x10542f880ff0cd2 0x40c052836d0e62) (w 0x344087810502be 0x85808e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123709488275657),(1,1581209),(2,139103321989175),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,8117526754821082947724),(8,9335133495515099644110),(9,76472970819351584565690556),(10,138001058742420),(11,2064537),(12,140203706245335),(13,138552827977912),(15,132506520821961),(16,1139532216055480455),(17,77077913371533560258298049),(18,117110941868189),(19,968375087236694166),(23,139103321989303),(25,140200686051463),(26,1148536114761793689),(27,2064408),(28,1139534415145738326),(29,106114751766568),(30,1148541614467752086),(31,139103322218702),(34,1004420928095117408),(36,8302007728900203356305),(37,2072663),(38,542282119628050410523604418692),(39,1148556459619704967),(40,631422264937474721353859129478),(41,8523368657784918974599),(42,132504104657056),(43,8560118009300698333224),(44,1148549861811642583),(45,140204712763585),(47,77078319244939167470526503),(48,123709488275613),(49,9335137992516717682876),(51,1013430327111753888),(52,1031427680707649684),(53,9224385467181551575197),(54,8892339553205070921792),(55,15369281576),(56,1148557009375387855),(57,1139534415481471191),(58,1148541614736023735),(59,1139543211909767233),(60,140204712763580),(61,117112150016204),(62,9798992004),(63,123709689569481),(64,65289927318511757613498502),(65,9408852906269715587232),(66,71118809535988720699012589142789136409),(67,631425893670518148126872502461),(68,1148544913673773246),(69,1148550411030372535),(70,1135037413527888044),(72,12953042968),(73,8560118009300832550952),(74,16980295873),(75,139103255052384),(76,66196547657539709675143308),(77,1148544913069760719),(78,8523265057949247488175),(79,1085494519158989007),(80,140202430881951),(81,8892371100950639321293),(83,154485544902678),(84,693322591705857927135526854678),(85,1013427027905683616),(87,1085491218207932575),(88,1148557008704299215),(89,76171219038347235610198157),(90,9408965512754818982063),(91,1148544913673674942),(92,9408979014206577369281),(93,1107991623487553702),(94,1148550410560438431),(95,132503030833192),(96,11611185192),(97,131956026753228),(98,8892393607403165769904),(99,132504104607784),(103,132506789388328),(105,17047003262),(106,5679698671254388139101933648732185),(107,132506789404712),(108,1139542661952872654),(109,569520428339955512702639071392),(110,12953526312),(111,132503634845841),(112,132503030849576),(113,11074052136),(114,138552760508550),(116,12416639016),(117,100617059360808),(119,127005338427432),(120,9408839394920943370390),(121,127005875298344),(122,8560118009300832780328),(123,3122447372467843009831117880159802615551696918),(124,77078245480487479987011759),(125,572004985123102745),(126,12953559197),(127,15302574273),(131,16913399935),(133,9408979007059281985743),(134,9408924972111030132919),(135,46694245113440891534405134410137804825),(136,9335137992517187469517),(138,103366442500229),(141,1139543209829400753),(143,139654084345910),(145,38386088245114261773426705),(149,103366442500260),(151,1148550411634647175),(157,12953559227),(160,12953559213),(162,103366039732372),(163,103366442385556),(165,12685090965),(168,9408924968811891384480),(170,1265581320655265814),(177,1753174),(179,10330361345906179227665),(181,1499315),(185,10330505479785952755729),(186,15369347237),(192,1085473625417818272),(194,103366442164357),(198,12953559214),(199,16980123837),(205,16980091054),(207,8523409190731657134287),(209,1107991623957405846),(210,12953526455),(211,1148557009375445175),(212,140204713058477),(213,1148557009375387807),(214,1026939476592099475),(215,1139532216055480416),(223,12953559068),(225,15301615702),(227,9408879915221015519407),(228,1135025313866244228),(230,8892344072205713907872),(233,1049465172316979241),(236,1139534415213011097),(237,14508622630536774728990728),(238,1139534415213011140),(239,117108324352147),(241,16980287645),(242,101167352021140),(247,117111344242822),(255,9408979010356273111198),(256,1148557009710989532),(258,12483674284),(264,584376917884796161217611055268),(269,1062975421309165701),(270,139104395952302),(280,117110606332051),(282,1135039057156775977),(283,125907034955959),(286,1031448573240705197),(290,1031441425005691013),(293,138001058660500),(295,626466576952128180762808254664),(297,990910679573217437),(342,10330568530181138620424),(368,495452587550908438),(372,140200686117036),(387,9408979023553701093565),(436,963883583378350214),(438,3800421132487614603289),(442,1013430326977396884),(455,138553096519884),(459,1008926177124515936),(464,1148541613930717359),(466,1026935627428962436),(485,131957436235919),(495,17047617728),(516,10330505459994743455761),(527,864796144030818462),(547,8302007728900068868255),(548,8302021240249243664543),(571,10330568511489306730504),(595,1148553159608090783),(615,15436906723),(646,8892344074404938391697),(649,9408924972110560370847),(652,1139534415213011077),(657,10201260056),(667,9076811516241478590662),(682,1144045712428351662),(720,1130533811484336284),(734,140203706269886),(740,70427898945374174726889620),(745,3547447),(746,227052842434582),(751,3547417),(767,38385424085766414564270088),(772,3514711),(774,16107864129),(778,16913400000),(788,77078097884002595636502685),(792,1139543212245393585),(796,77077913371533560258347208),(807,17047716032),(814,9408979014206107541697),(816,77078356133924276428005582),(820,16913399905),(823,1148550411634614491),(825,9408924967162288283820),(826,9408979020803647135937),(834,9335160511064878801074),(846,138555042955495),(848,8523364137141049639047),(855,1148555359033942175),(875,9408852906269715611783),(893,17047716064),(910,9076770979996205637767),(929,28412966809682178847457300),(935,3383607),(936,2547993),(938,1031444175731146949),(943,154487692648470),(944,3468379716618840883208),(946,1396163717603188767),(947,140204713017564),(948,9408839395470833500310),(952,139104798736604),(953,1134995623226376222),(963,76171551115762211568467998),(977,1139543212245614780),(981,9408852893621573304462),(988,1139543211171750076),(999,999917329071923353),(1006,8892402627798036652237),(1007,77078282351455979733385390),(1010,76171219038349435975631020),(1027,972895731307806868),(1028,1085498367650930864),(1051,8892344072205848141984),(1052,1144052858179797087),(1065,1139548160853319868),(1104,1148550411030290604),(1108,1130533264211607716),(1111,631425893670432554441829171358),(1113,17047715905),(1114,8892344075504718643407),(1115,9408924968811891458255),(1129,1148557008100319422),(1139,981897982156210240),(1140,14508622639543973983731720),(1151,1135025315879510148),(1155,1135029716073299998),(1160,1148550411634589886),(1175,132504104681649),(1176,16913006689),(1177,1396146123605008409),(1178,623989487689483388551901184148),(1182,72845418376549429549342860),(1200,1139543212245352635),(1220,1148557009375371469),(1221,1067478469435760772),(1233,4990042280206309504225034221305990),(1242,9076770979996407218326),(1250,227054990180374),(1268,1148555360108077278),(1270,1148550411231813822),(1273,1148557009375502524),(1284,1148550410023714975),(1289,972894631594926228),(1322,4990042282019735149658621567631494),(1330,1148557009039925461),(1334,1148550411634647206),(1338,1130524467044843668),(1340,1148550411634647238),(1354,74357830281905344559308966),(1359,1139534415213011092),(1364,17047716080),(1375,8302034749398522790045),(1378,9408924968811890991249),(1394,16913006719),(1406,1148555360108077246),(1419,9408965512753543913644),(1429,1148557008704118973),(1442,238048428613654),(1478,16107962433),(1488,1040457422299799716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x41c2408b170e81 0x11a411e8a750836 0x11c0878103014a 0x1334042860901a2) (w 0x1a2042c36d0e62 0x6342db82e90afa 0xe842a3849d016e 0x1cc404280c31552)) (q (w 0x40c052837506da 0x1a740688047021e 0x24f2034c36d0e62 0x18bc29e82510166) (w 0x3dc204838f09f6 0x131c32d846908ba 0x29d2042c15f157e 0x1ac0268099003a))) (q (q (w 0x1024081865b014a 0xe3c317845d0086 0xf6c1f283ef00f6 0x19c436d8721010a) (w 0x760af87090e62 0x1caa026c0dd0035 0x1ee384806b803e 0x20e2042c0a30e55)) (q (w 0x60c1898761016e 0x11c39080d102be 0x1ec37c836d0e62 0x1c5400d81a50d8a) (w 0x19c204cc04d006e 0x127c32d876102c2 0x132c264846d0902 0x34438483db0132)))) (q (q (q (w 0x1ec37c80470e42 0x1c5400d81a50d8a 0xe3a04cc037009a 0x1d82042c709010a) (w 0x10240b680a70b6a 0x1434129862f0cb6 0x19bc22e83f90e82 0x3443848099010a)) (q (w 0xdb439880470e42 0x694362807b0df2 0x13401b87150036 0x1d840aa8104806f) (w 0x55400e408581a2 0x1c540688481091a 0x1254051838e8133 0x170c338801d093e))) (q (q (w 0x1cac07d88b30df6 0xdb439885b10e12 0x1d7c38a85c10e7a 0x134572401d8e2a) (w 0x284327401d803a 0x2ce06e831e8143 0x38605f80e10409 0xdb403480a30e61)) (q (w 0xe5437c86c50e2a 0x12c01c4069867e 0x1174061403980d2 0x28e1d385ae80d3) (w 0x3de1fb89a31369 0xa6014802d1369 0x24a016c06f03c9 0x1f2049c0f301ae))))) (q (q (q (q (w 0x21c05140f383be 0x128c1cb85210ace 0x164c2c389e90a76 0x128c1cb40878162) (w 0x2cac05880b900f2 0x170439180970e32 0x2e34368871f0e42 0xe5c32e87188147)) (q (w 0x28c02c809700b6 0x1b443908723012e 0x16638f8b8d0b82 0x162418388530e31) (w 0x28e04b80590b26 0x844082804700dd 0x19542bc857d02c2 0x78c28d87a310a6))) (q (q (w 0x29c37f871900da 0x63c18482e30196 0x2c61dd80c480db 0x86c07680e700f9) (w 0x2c42b88579086a 0x1e8c3188853035e 0x19ac0c787190a36 0x31604b83f700da)) (q (w 0x25c06287b90089 0x1bfc036866b031e 0x11602c80a30e46 0x46c18f82370e31) (w 0x11435f818f034a 0x1624183404580b2 0x114001864080db 0x28e2c48628808b)))) (q (q (q (w 0x5ac01980510505 0x2ea028c2ef034a 0x2ee0a0818d01d6 0x1bfa022c0450e41) (w 0x25c03883971312 0x14d417086be818b 0x31425180191142 0x312073c1a9012e)) (q (w 0x39c38d853b0032 0x1dc35f40c5812e 0x6ac33580c50196 0x3e203bc721012e) (w 0x1e42d3819b074e 0x133a03cc5930a42 0x1a1446982a112c2 0x128c4f481ff115e))) (q (q (w 0x190401a8079072e 0x1b440d581a900ee 0x25c2c480710b26 0x35c04340358e42) (w 0xa844f984ce80ef 0x69c0ff88af0b0a 0xe5c1fe84a311a6 0xd403b81ab00f2)) (q (w 0x25c2c980710b12 0x1b442e287210e46 0x6201ac059008a 0x1e40cd88e70a86) (w 0x27cc03680710b12 0x16c02cc6d3008b 0x1b6251867480b7 0x1f402c805b001a)))))) (q (q (q (q (q (w 0x19cc0ff405980e2 0x1e400384a30d0a 0x162426781ab0352 0x58c02c804500e2) (w 0x11601a85cb0096 0x1c02dc58900f1 0x164022853b0032 0x172c025816300e2)) (q (w 0x1b40054019806a 0x58c00c807100b6 0x128c00540458096 0x16244c480210402) (w 0x6402286cd00e2 0xd42e5804b02c6 0x8606082e88033 0x1bc02b802b01e9))) (q (q (w 0x24c406380dd0e56 0x4dc018815c8057 0x129c076859b01e2 0x1e1c48382f50146) (w 0x262c480090ce2 0xae01580cf0e55 0xcc362836d0121 0x58c395801f0df2)) (q (w 0x1c2449885c30012 0x17542ec40098056 0x1b140db80cb0152 0x7c048814d0066) (w 0x13c39887090e56 0xac02787310012 0xd400c89310b86 0xdc401180fe8013)))) (q (q (q (w 0x8e0d2801a803f 0x7c398836d0d8a 0x170c49881630122 0x1be200fc0350032) (w 0x1c2400f802b80d6 0xac384401f8032 0xc60a680d48057 0x5d42be81410289)) (q (w 0x16240a680bd0f0e 0x24cc3a88030808b 0x1cac07280450ce2 0x2443988371036e) (w 0x128c2118934808b 0x39404581a3004a 0x1b1417783f70b12 0x4343954025808a))) (q (q (w 0x1cac02f8932808b 0xc601885d90e9e 0x13e33889070a25 0x13c04883710061) (w 0xac01280450d8a 0x24c42e1801f0e12 0x7e00480350032 0x3740598021028d)) (q (w 0x38c21180f28043 0x128c1258935026a 0x63405e8673016a 0x8409d80fd0282) (w 0x374026858907ee 0x31c004870901ca 0xd400c8931003e 0x10ec0e487688013))))) (q (q (q (q (w 0x15e42be82108033 0x70c429851b0f46 0x12c2e586dd031e 0x2438580d30df6) (w 0x2a52004c0350b86 0x1d9a00fc0d701de 0x2e406c84a30022 0x25438387290cba)) (q (w 0x2439f86d90cd2 0xd42e185cb0b8e 0x2c006807c8013 0xfc1004007800e) (w 0x2424c858900e2 0x2e306804b02c6 0x1c2a006c4971169 0x1aea005c5c50016))) (q (q (w 0x463668005005e 0xf7c002802f023d 0x74c07040218012 0x42012c5670ad6) (w 0x1982005c0090016 0xfdc1ef80118216 0x12c0b1800b086e 0xa4047402b8012)) (q (w 0x7640d6819500fa 0x942aa822d0442 0x169c24d81430b2e 0x4440e683b10ee2) (w 0x93c4c583a51312 0xac031800d0eaa 0x42358a9f07ee 0x10dc03981dd0a32)))) (q (q (q (w 0x2402581630016 0x14c056807c801b 0x872012c43707ee 0x65406f856b0a7e) (w 0x165c5328021004a 0x132c0a1898b0b4e 0x130424d8a9f0026 0x340cf8755074a)) (q (w 0x1464000807307ee 0x2c235843703ba 0x36004804b02c6 0x10dc1fb80110041) (w 0x2402581630016 0x440c780628023 0x12c0b1800d0016 0x1d5436040118012))) (q (q (w 0x140178011033e 0x10dc0ee8073001a 0x12c0b1800b07ee 0x2fc2b740058012) (w 0x2952005c0cf0a3e 0x362c484990dae 0x2c2008c0050e11 0x201c10f8345011a)) (q (w 0x64084841f0606 0x166c0a983f70f9e 0x4e2c483c30b6e 0x7bc2e485a10289) (w 0x65406f856d0162 0x54c1dd86d70026 0x11b4041803d13da 0x166c2be8615116e))))))) (q (q (q (q (q (q (w 0x3429b83c30b6e 0x44000843707ee 0x193c00484990b12 0x1400b4013800a) (w 0x19c4562862e802f 0x174c2ef876502e6 0x24068841d0c16 0x58c1a7864f0c2a)) (q (w 0x6600287310026 0xab406689c50bb1 0x22a450487548043 0x2405082ff0d5e) (w 0x96002864f0c2a 0x10c00583ef0c5d 0x943388021008e 0x2445081750a3e))) (q (q (w 0xd3c008864f0c2a 0x14398801302c6 0x182c16c8b448017 0x11a41c7841d13da) (w 0x24068801908ba 0xd3c008864f0c2a 0x14398801302c6 0x1b14005872a8033)) (q (w 0x1caa005c0050032 0x11c05280e9005a 0x5a406680210e86 0x2c24084a10ce2) (w 0x148c1a780190d8a 0x193c00487310df2 0x4c0b18017000a 0x4403580050db6)))) (q (q (q (w 0xe3a005c0050c2a 0x4e27d809f0fba 0xda41dd82230fbd 0x4bc53c8a6d0026) (w 0x16f44f4866f09f6 0x10dc04d40138a76 0x2c009872a802f 0x1400486150c9e)) (q (w 0x127431c872a8027 0x193c00580130932 0x1ec00286150012 0x1f72005c0050c2a) (w 0x1437c401389f6 0x32c3d586708033 0x192436282e10192 0x2400580050e62))) (q (q (w 0x1455485350796 0xec0c6831e8043 0x16f42cd8549040a 0x1922012c0dd0b76) (w 0x542db4029800a 0x1b5c1e181ef0742 0xfdc21b8537001a 0x13400ac4990b12)) (q (w 0x2aa4005800901ba 0x16f2015c011000a 0x5401080db0626 0x12642c484370a6e) (w 0x440028aa90012 0x8600580030056 0xb6398836d0d89 0xc014802102c6))))) (q (q (q (q (w 0x6400580050056 0x16f41e1800c8043 0x12641fb84370a6e 0x162c1778023001b) (w 0x2aa400580090042 0x202010c011000a 0x940f782e90282 0x10dc29b86d701ba)) (q (w 0x2c004849907ee 0x2aa401085870022 0x14005804d000a 0x103450980688047) (w 0x14dc00b86d703de 0x161c24c83f7086e 0x5c01c872a802f 0x1455480110042))) (q (q (w 0xc01480090046 0x22406140258016 0x11b4007402b816e 0x11dc317865b00ca) (w 0xbd4179867102ce 0x57c012802b05d2 0x1b1408780d1020a 0x2c0018029008e)) (q (w 0x5c0b180230032 0x1455480110042 0x45403e400f8012 0x5ac0e3818d0462) (w 0x8400781a50066 0x2c0028aa90022 0x5e0c2805c801f 0x3406d83130029)))) (q (q (q (w 0x12642c484370a6e 0x36008800b0012 0x5600580050099 0x143624021801a) (w 0x141b686f88047 0x1401185230e62 0x58c00580030042 0x14942b5400d801a)) (q (w 0x52c191402187ca 0x104420584bd064a 0x11a41f2856b075e 0x15ec2cd8007125e) (w 0x19bc4888afd016e 0x10140a840258a76 0x4ac0a283130992 0x15ac4f482150afa))) (q (q (w 0x1c1ed849d0282 0x9417482470042 0x34337853b0022 0x36007800b0012) (w 0x20242b5851d03a5 0x2ec0c6892f0a86 0xf942c580510276 0x1d417789ed000e)) (q (w 0x3c004800b001a 0x14ec009872a8043 0x1d44f680070042 0x14004800d05de) (w 0x1a006c00f0016 0x11740034013839a 0x112441b80068043 0x9621b8183088e)))))) (q (q (q (q (q (w 0x19c40df81230c5d 0xa400c80050e82 0x64c006800b0006 0x37405983250306) (w 0x2c0078009018e 0x196c2ff86708057 0x6dc0b18061004a 0x243a08731005a)) (q (w 0x44011800f000a 0xc0148019008e 0x82012c00d0016 0x18bc509840d0092) (w 0x29c0808409014a 0x19c432d80cb02c2 0x2bc1fb843700c2 0x3c0028009009a))) (q (q (w 0x37400180290032 0x9401582d90016 0x4a010c0230022 0x4e21b883700ce) (w 0x5ac47f82450e55 0x9c38e80f6804b 0x441fb8437004a 0x14004801b0b22)) (q (w 0x860058021034a 0x14fc00f84cd0fc9 0x35c0c08327031a 0x5a00fc0dd018e) (w 0x5ac05d80930d42 0x196c31781230d8a 0x19c400f818b0326 0x1d0402680af0b1a)))) (q (q (q (w 0xa400c80050012 0x31c010800d0006 0x5e00580dd001e 0x34404280990039) (w 0x3c18484b702c6 0x11c004802109ca 0xc0148019002e 0x3400287410016)) (q (w 0x5c0098708802f 0x2400780550046 0x202007c0050016 0x1a8421b818d01ca) (w 0x6940b5801b013a 0x2c00487090042 0x48c0114013800a 0x1dcc32d862f0026))) (q (q (w 0x1d04007818b0326 0xa41848005096e 0x24006800b0006 0x117403f400d8032) (w 0x3e22084c9098a 0x3c24e8493000d 0x400a40078156 0x3e004800d0022)) (q (w 0x1cac0db8ba10e61 0x76c36288e90332 0x8d40d280cd0082 0xa400d87730c5e) (w 0xc1848005096e 0x34008800102c6 0x2c0c9815f001e 0x24003806b0012))))) (q (w 0xe002800d0022 0x110400180371551 0x2c00680110002 0x484b7000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h81
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u58 Z3063 58) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R u121 Z2109 121),Z3663⟩,⟨(R Z349 u69 69),Z1388,Z2382,(R Z4013 u62 62)⟩,⟨(R (R Z588 u28 28) u44 44),Z1599,Z2679,(R (R Z4116 u42 42) u50 50)⟩,⟨Z812,Z1864,(R u121 Z2943 121),Z812⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1159 85),Z2200,Z3861⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2418,(R Z4037 u26 26)⟩,⟨Z617,(R Z1655 u128 128),Z2793,(R Z4139 u62 62)⟩,⟨Z923,(R u101 Z1901 101),Z3193,Z923⟩⟩,⟨⟨Z158,Z1219,Z2260,Z3931⟩,⟨Z505,Z1538,(R Z2482 u128 128),(R Z4057 u50 50)⟩,⟨Z703,Z1756,Z2840,(R Z4167 u62 62)⟩,⟨Z971,(R u101 Z1995 101),(R u64 (R u60 Z3269 60) 64),Z971⟩⟩,⟨⟨Z191,Z1319,Z2359,(R Z3964 u26 26)⟩,⟨Z547,Z1571,(R Z2592 u122 122),Z4084⟩,⟨Z778,Z1809,Z2888,Z778⟩,⟨Z1019,Z2048,Z3508,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),Z2161,Z3722⟩,⟨Z395,Z1392,Z2395,Z4019⟩,⟨Z592,Z1606,Z2689,(R (R Z4122 u42 42) u62 62)⟩,⟨Z817,Z1868,(R u121 Z3037 121),Z817⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1169 85),Z2215,Z3903⟩,⟨Z470,(R u85 Z1487 85),Z2425,(R Z4041 u26 26)⟩,⟨Z651,(R u101 (R u65 Z1692 65) 101),Z2797,(R Z4144 u50 50)⟩,⟨Z927,(R u101 Z1934 101),(R (R Z3206 u122 122) u128 128),Z927⟩⟩,⟨⟨Z172,Z1224,(R Z2274 u124 124),(R Z3938 u62 62)⟩,⟨Z512,Z1542,(R Z2486 u128 128),Z4066⟩,⟨Z722,Z1761,Z2850,Z722⟩,⟨Z981,(R u101 Z1999 101),(R u64 (R u60 Z3282 60) 64),Z981⟩⟩,⟨⟨(R Z296 u69 69),(R Z1336 u122 122),Z2366,Z3971⟩,⟨Z554,Z1583,(R (R (R Z2616 u49 49) u52 52) u59 59),Z4096⟩,⟨Z783,Z1813,(R Z2907 u128 128),Z783⟩,⟨Z1031,Z2054,Z3515,Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1107 85),(R Z2168 u122 122),Z3758⟩,⟨Z403,Z1423,Z2409,Z4024⟩,⟨Z598,Z1637,(R u37 (R u21 Z2716 21) 37),Z4128⟩,⟨Z822,(R u101 Z1889 101),(R u121 Z3041 121),Z822⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2220,Z3917⟩,⟨Z495,Z1500,Z2429,(R Z4046 u26 26)⟩,⟨(R Z665 u69 69),Z1712,Z2803,(R Z4152 u62 62)⟩,⟨(R Z934 u81 81),(R u101 Z1938 101),Z3211,(R Z934 u81 81)⟩⟩,⟨⟨Z181,Z1228,(R u101 Z2310 101),Z3946⟩,⟨Z522,Z1546,Z2577,Z4070⟩,⟨Z751,Z1782,Z2855,Z751⟩,⟨(R Z986 u81 81),Z2027,Z3335,(R Z986 u81 81)⟩⟩,⟨⟨Z332,(R Z1340 u122 122),Z2371,(R Z3979 u62 62)⟩,⟨Z558,Z1587,Z2642,(R Z4103 u42 42)⟩,⟨Z790,Z1818,(R u121 Z2935 121),Z790⟩,⟨Z1037,Z2059,Z3578,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1112 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3784⟩,⟨(R u65 Z437 65),Z1432,Z2414,(R Z4032 u62 62)⟩,⟨Z612,Z1646,(R u101 (R u85 Z2746 85) 101),(R Z4133 u50 50)⟩,⟨Z883,(R u101 Z1894 101),(R u121 Z3143 121),Z883⟩⟩,⟨⟨Z139,Z1215,Z2251,Z3925⟩,⟨Z500,Z1532,(R Z2457 u44 44),Z4052⟩,⟨(R Z670 u69 69),Z1752,Z2830,(R Z4159 u62 62)⟩,⟨Z967,Z1957,(R Z3259 u128 128),Z967⟩⟩,⟨⟨Z187,(R u121 Z1268 121),Z2325,Z3957⟩,⟨Z543,Z1553,Z2586,Z4075⟩,⟨Z774,Z1799,(R u64 Z2867 64),Z774⟩,⟨(R (R Z1014 u28 28) u52 52),Z2043,Z3432,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z336,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2375,(R Z3995 u42 42)⟩,⟨Z562,Z1592,Z2646,(R Z4112 u62 62)⟩,⟨Z807,(R (R Z1844 u44 44) u52 52),(R u121 Z2939 121),Z807⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),Z3652,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),Z2154,Z3668⟩,⟨(R Z352 u69 69),Z1389,Z2388,Z4015⟩,⟨(R (R Z589 u28 28) u44 44),Z1600,Z2680,(R Z4117 u42 42)⟩,⟨Z813,Z1865,(R u121 Z2944 121),Z813⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),Z2203,Z3868⟩,⟨Z455,(R u85 Z1478 85),Z2420,(R Z4038 u26 26)⟩,⟨Z647,(R Z1656 u128 128),Z2794,Z4140⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z3194,Z924⟩⟩,⟨⟨Z159,Z1221,Z2262,(R Z3932 u50 50)⟩,⟨Z506,Z1539,Z2483,Z4061⟩,⟨Z709,Z1757,Z2841,Z709⟩,⟨Z972,(R u101 Z1996 101),(R u64 (R u60 Z3270 60) 64),Z972⟩⟩,⟨⟨Z284,Z1326,Z2361,Z3965⟩,⟨Z548,Z1572,(R Z2593 u122 122),Z4086⟩,⟨Z780,Z1810,Z2889,Z780⟩,⟨Z1026,Z2049,Z3510,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),(R Z2164 u122 122),Z3724⟩,⟨Z400,Z1393,Z2400,Z4021⟩,⟨Z593,(R Z1627 u28 28),Z2692,(R Z4123 u42 42)⟩,⟨Z819,Z1869,(R u121 Z3038 121),Z819⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1170 85),Z2217,(R Z3907 u42 42)⟩,⟨Z488,(R u85 Z1490 85),Z2426,(R (R Z4042 u26 26) u50 50)⟩,⟨Z657,(R u101 (R u65 Z1698 65) 101),Z2798,(R (R Z4146 u50 50) u62 62)⟩,⟨Z929,(R u101 Z1935 101),(R (R Z3207 u122 122) u128 128),Z929⟩⟩,⟨⟨Z173,Z1225,(R Z2275 u124 124),Z3939⟩,⟨Z518,Z1543,(R Z2487 u128 128),Z4067⟩,⟨Z723,Z1763,Z2851,Z723⟩,⟨Z982,(R u101 Z2000 101),(R u64 (R u60 Z3283 60) 64),Z982⟩⟩,⟨⟨(R Z297 u69 69),(R Z1337 u122 122),Z2367,Z3972⟩,⟨Z555,Z1584,(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z4099 u62 62)⟩,⟨Z784,Z1814,(R Z2909 u128 128),Z784⟩,⟨Z1034,Z2055,Z3524,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R Z2169 u122 122),Z3760⟩,⟨Z404,Z1425,Z2411,Z4025⟩,⟨Z604,Z1638,(R u101 (R u85 Z2736 85) 101),Z4129⟩,⟨Z823,(R u101 Z1890 101),(R u121 Z3132 121),Z823⟩⟩,⟨⟨(R u65 Z128 65),Z1199,Z2221,Z3922⟩,⟨Z497,Z1527,Z2430,(R (R Z4048 u26 26) u62 62)⟩,⟨(R Z666 u69 69),Z1749,Z2804,Z4153⟩,⟨Z936,(R u101 Z1939 101),(R u64 Z3220 64),Z936⟩⟩,⟨⟨Z182,Z1229,(R u101 Z2311 101),(R Z3950 u42 42)⟩,⟨Z531,Z1547,Z2579,(R Z4071 u50 50)⟩,⟨Z756,Z1796,Z2856,Z756⟩,⟨Z989,Z2029,Z3339,Z989⟩⟩,⟨⟨Z333,Z1341,Z2372,Z3980⟩,⟨Z559,Z1588,Z2643,Z4105⟩,⟨Z794,(R (R Z1839 u44 44) u52 52),(R u121 Z2936 121),Z794⟩,⟨Z1039,Z2060,Z3579,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1129,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3789⟩,⟨(R u65 Z440 65),Z1434,Z2415,Z4033⟩,⟨Z614,Z1649,Z2790,Z4134⟩,⟨Z920,(R u101 Z1895 101),(R u121 Z3144 121),Z920⟩⟩,⟨⟨Z141,Z1216,Z2253,Z3927⟩,⟨Z501,Z1533,Z2465,(R Z4054 u42 42)⟩,⟨Z671,Z1753,Z2837,Z4161⟩,⟨Z968,(R u101 Z1985 101),(R Z3260 u128 128),Z968⟩⟩,⟨⟨Z188,(R u121 Z1271 121),Z2329,(R Z3959 u62 62)⟩,⟨Z544,Z1559,(R Z2588 u122 122),(R Z4077 u62 62)⟩,⟨Z775,Z1800,(R u64 Z2868 64),Z775⟩,⟨(R (R Z1015 u28 28) u52 52),Z2045,Z3436,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z343,(R (R Z1366 u28 28) u59 59),Z2377,Z3999⟩,⟨Z563,Z1595,Z2674,Z4113⟩,⟨Z809,Z1846,(R u121 Z2940 121),Z809⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3654,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2156,Z3716⟩,⟨Z353,Z1390,Z2389,(R Z4017 u26 26)⟩,⟨(R (R Z590 u28 28) u44 44),Z1603,Z2685,(R Z4119 u42 42)⟩,⟨Z815,Z1866,(R (R u121 Z2945 121) u122 122),Z815⟩⟩,⟨⟨Z87,(R u85 Z1167 85),Z2205,Z3881⟩,⟨Z459,(R u85 Z1481 85),Z2421,(R (R Z4039 u26 26) u42 42)⟩,⟨Z648,(R Z1657 u128 128),Z2795,(R Z4141 u50 50)⟩,⟨Z925,(R u101 Z1932 101),Z3204,Z925⟩⟩,⟨⟨Z160,Z1222,Z2264,Z3935⟩,⟨Z507,Z1540,(R Z2484 u128 128),(R Z4063 u62 62)⟩,⟨Z719,Z1758,Z2842,Z719⟩,⟨Z979,(R u101 Z1997 101),(R u64 (R u60 Z3271 60) 64),Z979⟩⟩,⟨⟨Z287,Z1328,Z2362,Z3966⟩,⟨Z550,Z1580,Z2594,(R Z4088 u50 50)⟩,⟨Z781,Z1811,Z2897,Z781⟩,⟨Z1027,Z2051,Z3512,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1105 85),(R Z2166 u122 122),Z3752⟩,⟨Z401,Z1421,Z2401,Z4022⟩,⟨Z596,Z1634,(R Z2694 u124 124),Z4124⟩,⟨Z820,Z1870,(R u121 Z3039 121),Z820⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1171 85),Z2218,Z3909⟩,⟨Z489,(R u85 Z1493 85),Z2427,(R Z4043 u26 26)⟩,⟨Z660,(R u101 (R u65 Z1703 65) 101),Z2801,(R Z4147 u50 50)⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),(R Z3209 u122 122),(R Z930 u81 81)⟩⟩,⟨⟨Z175,Z1226,(R u101 Z2304 101),Z3943⟩,⟨Z519,Z1544,(R u121 Z2516 121),(R Z4068 u42 42)⟩,⟨Z724,Z1765,Z2852,Z724⟩,⟨(R Z983 u81 81),Z2009,Z3321,(R Z983 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1338 u122 122),Z2368,(R Z3973 u50 50)⟩,⟨Z556,Z1585,Z2626,(R Z4100 u62 62)⟩,⟨Z788,Z1815,(R Z2910 u128 128),Z788⟩,⟨Z1035,Z2056,Z3572,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1109 85),Z2170,Z3761⟩,⟨Z405,Z1426,Z2412,(R Z4026 u50 50)⟩,⟨Z609,Z1640,(R u101 (R u85 Z2742 85) 101),(R Z4131 u62 62)⟩,⟨Z824,(R u101 Z1891 101),(R u121 Z3137 121),Z824⟩⟩,⟨⟨(R u65 Z129 65),Z1201,Z2222,(R Z3923 u26 26)⟩,⟨Z498,Z1529,Z2434,(R Z4049 u26 26)⟩,⟨(R Z668 u69 69),Z1750,Z2806,Z4155⟩,⟨Z941,(R u101 Z1940 101),(R u64 Z3221 64),Z941⟩⟩,⟨⟨Z183,Z1231,(R u101 Z2316 101),Z3952⟩,⟨Z539,Z1550,Z2580,Z4072⟩,⟨Z771,Z1797,Z2858,Z771⟩,⟨(R (R Z1011 u28 28) u52 52),Z2030,Z3341,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z334,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2373,(R Z3983 u26 26)⟩,⟨Z560,Z1589,Z2644,(R Z4106 u50 50)⟩,⟨Z795,(R (R Z1842 u44 44) u52 52),(R u121 Z2937 121),Z795⟩,⟨Z1040,Z2061,Z3614,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3821⟩,⟨(R u65 Z443 65),Z1437,Z2416,(R Z4034 u26 26)⟩,⟨Z615,Z1653,Z2791,Z4136⟩,⟨Z921,(R u101 Z1896 101),(R u121 Z3150 121),Z921⟩⟩,⟨⟨Z149,Z1217,Z2254,(R Z3929 u42 42)⟩,⟨Z503,Z1536,Z2468,Z4055⟩,⟨Z698,Z1754,Z2838,(R Z4163 u62 62)⟩,⟨Z969,(R u101 Z1986 101),(R Z3261 u128 128),Z969⟩⟩,⟨⟨Z189,(R u121 Z1274 121),Z2356,Z3960⟩,⟨Z545,Z1565,(R Z2589 u122 122),Z4078⟩,⟨Z776,Z1801,(R u64 Z2879 64),Z776⟩,⟨Z1016,Z2046,Z3437,Z1016⟩⟩,⟨⟨Z344,(R (R Z1367 u25 25) u59 59),Z2379,(R Z4001 u50 50)⟩,⟨Z564,Z1597,Z2676,(R Z4114 u42 42)⟩,⟨Z810,Z1854,(R u121 Z2941 121),Z810⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3656,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1076,Z2158,Z3721⟩,⟨Z378,Z1391,Z2392,Z4018⟩,⟨(R (R Z591 u28 28) u44 44),Z1605,Z2686,(R Z4120 u42 42)⟩,⟨Z816,Z1867,(R u121 Z3036 121),Z816⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1168 85),Z2206,Z3900⟩,⟨Z460,(R u85 Z1482 85),Z2424,(R Z4040 u26 26)⟩,⟨Z650,(R Z1658 u128 128),Z2796,(R Z4143 u50 50)⟩,⟨Z926,(R u101 Z1933 101),(R (R Z3205 u122 122) u128 128),Z926⟩⟩,⟨⟨Z161,Z1223,Z2267,Z3936⟩,⟨Z510,Z1541,(R Z2485 u128 128),Z4064⟩,⟨Z720,Z1760,Z2849,Z720⟩,⟨Z980,(R u101 Z1998 101),(R u64 (R u60 Z3281 60) 64),Z980⟩⟩,⟨⟨Z288,Z1331,Z2365,(R Z3970 u42 42)⟩,⟨Z551,Z1582,(R (R (R Z2615 u49 49) u52 52) u59 59),Z4090⟩,⟨Z782,Z1812,(R Z2906 u128 128),Z782⟩,⟨Z1030,Z2052,Z3514,Z1030⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1106 85),(R Z2167 u122 122),Z3756⟩,⟨Z402,Z1422,Z2406,(R Z4023 u42 42)⟩,⟨Z597,Z1635,(R Z2697 u124 124),(R Z4125 u50 50)⟩,⟨Z821,(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121),Z821⟩⟩,⟨⟨(R u65 Z126 65),Z1180,Z2219,(R Z3916 u62 62)⟩,⟨Z492,Z1496,Z2428,(R Z4045 u26 26)⟩,⟨Z663,(R u101 (R u65 Z1704 65) 101),Z2802,Z4150⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),(R (R Z3210 u122 122) u128 128),(R Z932 u81 81)⟩⟩,⟨⟨Z176,Z1227,(R u101 Z2307 101),(R Z3944 u26 26)⟩,⟨Z521,Z1545,(R Z2537 u81 81),Z4069⟩,⟨Z744,Z1773,Z2854,Z744⟩,⟨(R Z985 u81 81),Z2011,Z3322,(R Z985 u81 81)⟩⟩,⟨⟨Z331,(R Z1339 u122 122),Z2369,Z3977⟩,⟨Z557,Z1586,Z2641,Z4102⟩,⟨Z789,Z1817,(R Z2911 u128 128),Z789⟩,⟨Z1036,Z2057,Z3577,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1111 85),Z2188,Z3763⟩,⟨(R u65 Z434 65),Z1431,Z2413,Z4030⟩,⟨Z610,Z1644,(R u101 (R u85 Z2745 85) 101),Z4132⟩,⟨Z825,(R u101 Z1892 101),(R u121 Z3138 121),Z825⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2250,Z3924⟩,⟨Z499,Z1530,Z2435,Z4050⟩,⟨(R Z669 u69 69),Z1751,Z2811,(R Z4158 u62 62)⟩,⟨Z945,(R u101 Z1941 101),(R Z3258 u128 128),Z945⟩⟩,⟨⟨Z184,(R u121 Z1265 121),(R u101 Z2317 101),(R Z3953 u50 50)⟩,⟨Z542,Z1551,Z2583,Z4074⟩,⟨Z772,Z1798,Z2859,Z772⟩,⟨(R (R Z1013 u28 28) u52 52),Z2042,Z3395,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z335,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2374,Z3987⟩,⟨Z561,Z1591,Z2645,Z4110⟩,⟨Z806,(R (R Z1843 u44 44) u52 52),(R u121 Z2938 121),Z806⟩,⟨Z1041,(R u121 Z2093 121),Z3616,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3830⟩,⟨(R u65 Z446 65),(R Z1445 u124 124),Z2417,(R Z4035 u26 26)⟩,⟨Z616,(R Z1654 u128 128),Z2792,Z4137⟩,⟨Z922,(R u101 Z1898 101),Z3155,Z922⟩⟩,⟨⟨Z155,Z1218,Z2256,Z3930⟩,⟨Z504,Z1537,Z2474,Z4056⟩,⟨Z700,Z1755,Z2839,Z4164⟩,⟨Z970,(R u101 Z1987 101),(R Z3262 u128 128),Z970⟩⟩,⟨⟨Z190,(R u121 Z1277 121),Z2358,Z3963⟩,⟨Z546,Z1566,(R Z2591 u122 122),(R Z4082 u42 42)⟩,⟨Z777,Z1808,Z2886,Z777⟩,⟨Z1018,Z2047,Z3439,Z1018⟩⟩,⟨⟨Z345,Z1384,Z2380,Z4009⟩,⟨Z565,Z1598,Z2677,(R Z4115 u42 42)⟩,⟨Z811,Z1855,(R u121 Z2942 121),Z811⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),Z3660,(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
