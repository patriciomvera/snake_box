import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723570810925) (lf 3416479) (lf 9518817198302440767492)) (node (lf 86321931657363) (lf 745549) (lf 117657408552976) (lf 86321931657363)) (node (lf 18144022437905) (lf 14967087323) (lf 126455112319016) (lf 18144022437905)) (node (lf 4094042157) (lf 132506789404841) (lf 16107110512) (lf 4094042157))) (node (node (lf 10134560903) (lf 106115691372719) (lf 3178801) (lf 10134560903)) (node (lf 87421443301523) (lf 14027432133) (lf 126454038577176) (lf 87421443301523)) (node (lf 88521357598865) (lf 123710025195735) (lf 12214796342) (lf 88521357598865)) (node (lf 35737416622121) (lf 132507192058063) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 92919001325701) (lf 1441187618913386528) (lf 3342673) (lf 92919001325701)) (node (lf 6715326495144419672198) (lf 62128917192721) (lf 10940039198) (lf 6715326495144419672198)) (node (lf 1351843) (lf 9371950412022486253726) (lf 983107) (lf 1351843)) (node (lf 132504104607917) (lf 9445818463007429755056) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 43432789794823) (lf 14430101703) (lf 3252619) (lf 43432789794823)) (node (lf 50029859676187) (lf 1810629) (lf 15033172003) (lf 50029859676187)) (node (lf 101716705222823) (lf 130857454854342) (lf 15033368672) (lf 101716705222823)) (node (lf 106115288719529) (lf 1720444884026638398) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1204359) (lf 103916332482716) (lf 3408153) (lf 1204359)) (node (lf 10537345173) (lf 1679555) (lf 85772107743256) (lf 10537345173)) (node (lf 53330676293663) (lf 68725987057693) (lf 1597492) (lf 53330676293663)) (node (lf 15906250925) (lf 893035) (lf 17046683772) (lf 15906250925))) (node (node (lf 11208351879) (lf 140200686117023) (lf 3506485) (lf 11208351879)) (node (lf 100615985504407) (lf 8707854109071898083468) (lf 10201563160) (lf 100615985504407)) (node (lf 123708011454623) (lf 140202833862871) (lf 117660629778496) (lf 123708011454623)) (node (lf 35737416572945) (lf 9372026984762365821102) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10268844169) (lf 9445602264933595545760) (lf 3318163) (lf 10268844169)) (node (lf 10330320810210796666888) (lf 14027448465) (lf 117658348077086) (lf 10330320810210796666888)) (node (lf 94569074278532) (lf 141302345474209) (lf 123159664394326) (lf 94569074278532)) (node (lf 132504104607889) (lf 991287) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 14430036103) (lf 3391869) (lf 7674566190327676371080)) (node (lf 837756402579759250) (lf 122609976533143) (lf 15436374118) (lf 837756402579759250)) (node (lf 8560081976655523119240) (lf 1071984270166769830) (lf 16107044964) (lf 8560081976655523119240)) (node (lf 105565532897448) (lf 140754602934462) (lf 105565532897448) (lf 105565532897448)))) (node (node (node (lf 1597587) (lf 35738356211743) (lf 3408159) (lf 1597587)) (node (lf 1237015) (lf 1794255) (lf 92369177608216) (lf 1237015)) (node (lf 53330676293661) (lf 15101304989) (lf 983092) (lf 53330676293661)) (node (lf 4228259887) (lf 68727060930661) (lf 4228259887) (lf 4228259887))) (node (node (lf 1122313) (lf 140200551833775) (lf 3408193) (lf 1122313)) (node (lf 118209782161559) (lf 14966972615) (lf 10469408796) (lf 118209782161559)) (node (lf 123705863938193) (lf 140202833862815) (lf 131954281152576) (lf 123705863938193)) (node (lf 91882494582086001678942224) (lf 13577312605488510992432) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 1155085) (lf 1614019) (lf 3391845) (lf 1155085)) (node (lf 101715631349909) (lf 14027432081) (lf 11275624488) (lf 101715631349909)) (node (lf 127005875314855) (lf 1153045214564843680) (lf 131955757547606) (lf 127005875314855)) (node (lf 169328347742228) (lf 843863) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 10134659219) (lf 8486466157489704943750) (lf 3506557) (lf 10134659219)) (node (lf 1302559) (lf 14430027926) (lf 1335416) (lf 1302559)) (node (lf 10994736881380318609442) (lf 66527500755045) (lf 131956831289446) (lf 10994736881380318609442)) (node (lf 35738222026805) (lf 141304358904001) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 10000375941) (lf 69823350956063) (lf 3244331) (lf 10000375941)) (node (lf 30238650343447) (lf 1053962173398220994) (lf 13087473688) (lf 30238650343447)) (node (lf 88521357631641) (lf 1826911) (lf 123157516910646) (lf 88521357631641)) (node (lf 12819226791) (lf 131957302050988) (lf 12819226791) (lf 12819226791))) (node (node (lf 10268778631) (lf 11806208975238779502624) (lf 3227973) (lf 10268778631)) (node (lf 100615985488007) (lf 14966972559) (lf 126454307012636) (lf 100615985488007)) (node (lf 123708011454617) (lf 140202699579599) (lf 15033983072) (lf 123708011454617)) (node (lf 132504104607919) (lf 9445818464107210014896) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 112709673787525) (lf 1679557) (lf 3285391) (lf 112709673787525)) (node (lf 828750302635278472) (lf 16175079633) (lf 12886237248) (lf 828750302635278472)) (node (lf 8486322024707295297670) (lf 1603338648727093284) (lf 15033204832) (lf 8486322024707295297670)) (node (lf 104465954168998) (lf 208915598770236) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 29139004465171) (lf 114362498449544) (lf 83572547584016) (lf 29139004465171)) (node (lf 18144022470681) (lf 8120885273) (lf 100066832859176) (lf 18144022470681)) (node (lf 1433763) (lf 62129454227497) (lf 16108052592) (lf 1433763)) (node (lf 35738221977629) (lf 141304291655872) (lf 35738221977629) (lf 35738221977629))))) (node (node (node (node (lf 1106053) (lf 68723570810909) (lf 3514795) (lf 1106053)) (node (lf 10268876947) (lf 745551) (lf 123154966773776) (lf 10268876947)) (node (lf 35736342749209) (lf 14967070875) (lf 11275272232) (lf 35736342749209)) (node (lf 3288702989) (lf 15638257833) (lf 139654083887216) (lf 3288702989))) (node (node (lf 11208302727) (lf 106115691372703) (lf 3391797) (lf 11208302727)) (node (lf 100615582834835) (lf 14832771277) (lf 15771828248) (lf 100615582834835)) (node (lf 106113677910169) (lf 140202833862875) (lf 12214829110) (lf 106113677910169)) (node (lf 62125695688745) (lf 140203907735759) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 10268778629) (lf 141300197744801) (lf 3178841) (lf 10268778629)) (node (lf 7895918115861830975622) (lf 12396716465226540220432) (lf 10603626526) (lf 7895918115861830975622)) (node (lf 1368227) (lf 1843297) (lf 1597560) (lf 1368227)) (node (lf 106114751733905) (lf 1040505) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 87420906365063) (lf 15503843527) (lf 3449251) (lf 87420906365063)) (node (lf 87421711769747) (lf 14832672917) (lf 15033720928) (lf 87421711769747)) (node (lf 128105521160359) (lf 130857454854310) (lf 15033401440) (lf 128105521160359)) (node (lf 106115288719513) (lf 140203773386943) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 1335431) (lf 1564735) (lf 3490073) (lf 1335431)) (node (lf 10268876933) (lf 1794253) (lf 86871619387416) (lf 10268876933)) (node (lf 35736342732825) (lf 15101305051) (lf 14362001460) (lf 35736342732825)) (node (lf 12684992677) (lf 1941739) (lf 12684992677) (lf 12684992677))) (node (node (lf 11208417415) (lf 105015911309471) (lf 3522869) (lf 11208417415)) (node (lf 118208171548823) (lf 14027448519) (lf 139648178307096) (lf 118208171548823)) (node (lf 88521223381137) (lf 123710025162911) (lf 123158187999296) (lf 88521223381137)) (node (lf 62126769446953) (lf 9372022478413690945710) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 11342585993) (lf 9445602264933327044768) (lf 3408225) (lf 11342585993)) (node (lf 88520954929301) (lf 132506252353743) (lf 123155906297886) (lf 88520954929301)) (node (lf 100617059377319) (lf 1153045214564942032) (lf 14362116182) (lf 100617059377319)) (node (lf 8855234388183685070992) (lf 1040487) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674638247921714299016) (lf 15503777927) (lf 3416479) (lf 7674638247921714299016)) (node (lf 85837127663781805736280084) (lf 14899929286) (lf 1925283) (lf 85837127663781805736280084)) (node (lf 8560118005452542083208) (lf 130857387475110) (lf 983140) (lf 8560118005452542083208)) (node (lf 105565532897432) (lf 1153061708313116862) (lf 105565532897432) (lf 105565532897432)))) (node (node (node (lf 873787397950718084) (lf 69823350956087) (lf 3408169) (lf 873787397950718084)) (node (lf 17044108140563) (lf 1925327) (lf 10200973336) (lf 17044108140563)) (node (lf 35736342700049) (lf 123709890863261) (lf 17046683700) (lf 35736342700049)) (node (lf 7449468967) (lf 68727060930605) (lf 7449468967) (lf 7449468967))) (node (node (lf 22541666230281) (lf 140200551833759) (lf 3440961) (lf 22541666230281)) (node (lf 100615985488019) (lf 16040714439) (lf 105563585773596) (lf 100615985488019)) (node (lf 123708011454621) (lf 140202699612375) (lf 12885884992) (lf 123708011454621)) (node (lf 106114751783081) (lf 13577312604388730732592) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 15944059559941) (lf 1630403) (lf 3424613) (lf 15944059559941)) (node (lf 720660063086346376) (lf 132506252353741) (lf 1335348) (lf 720660063086346376)) (node (lf 127005875298439) (lf 1153045214430625952) (lf 14362280022) (lf 127005875298439)) (node (lf 1387141674136010772) (lf 843831) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 10403111059) (lf 14027382981) (lf 3539325) (lf 10403111059)) (node (lf 86441664234464075638292494) (lf 122060220711062) (lf 1335420) (lf 86441664234464075638292494)) (node (lf 1433773) (lf 57731273498665) (lf 15436021862) (lf 1433773)) (node (lf 68723839311931) (lf 141304358772929) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 11074183301) (lf 96114251522628260181950494) (lf 3260715) (lf 11074183301)) (node (lf 47830836387863) (lf 5436448837) (lf 117657945423896) (lf 47830836387863)) (node (lf 88521357631633) (lf 53332690001951) (lf 126456051843126) (lf 88521357631633)) (node (lf 11745419407) (lf 130307833036972) (lf 11745419407) (lf 11745419407))) (node (node (lf 11342520455) (lf 1441187619047702560) (lf 3293515) (lf 11342520455)) (node (lf 118208171532423) (lf 1712209) (lf 10469965852) (lf 118208171532423)) (node (lf 123708011454609) (lf 122609976598687) (lf 1597540) (lf 123708011454609)) (node (lf 106114751766697) (lf 8892402629997261095088) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 112710479126669) (lf 13758931077) (lf 3408241) (lf 112710479126669)) (node (lf 828750302635262088) (lf 15101206673) (lf 1597603) (lf 828750302635262088)) (node (lf 1384489) (lf 13134568226422339960868) (lf 126458870415456) (lf 1384489)) (node (lf 104465954168982) (lf 208915598639164) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 29139004497941) (lf 127556637982856) (lf 85771570872336) (lf 29139004497941)) (node (lf 18144022470673) (lf 8120967193) (lf 13087604776) (lf 18144022470673)) (node (lf 1532079) (lf 66527500738601) (lf 983147) (lf 1532079)) (node (lf 68723839311925) (lf 3227907) (lf 68723839311925) (lf 68723839311925))))) (node (node (node (node (lf 1335429) (lf 106115557187741) (lf 3547567) (lf 1335429)) (node (lf 10537312403) (lf 12175328519692063703106) (lf 131951059927056) (lf 10537312403)) (node (lf 53328528793625) (lf 122060556427418) (lf 139649252048936) (lf 53328528793625)) (node (lf 7315267629) (lf 16175145129) (lf 1015928) (lf 7315267629))) (node (node (lf 13355786375) (lf 140200686117047) (lf 3424565) (lf 13355786375)) (node (lf 118207768879251) (lf 15906513101) (lf 131951596797976) (lf 118207768879251)) (node (lf 123705863954585) (lf 123710025195679) (lf 139650191573046) (lf 123705863954585)) (node (lf 35737416605737) (lf 140203773452495) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 11342520453) (lf 7121298999747529801888) (lf 3342681) (lf 11342520453)) (node (lf 7896026205551422750854) (lf 15101206735) (lf 100066161770526) (lf 7896026205551422750854)) (node (lf 55528894308389) (lf 6510321745) (lf 1597564) (lf 55528894308389)) (node (lf 132504104607913) (lf 991335) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 927837191354310790) (lf 13893165191) (lf 3187075) (lf 927837191354310790)) (node (lf 120407194837147) (lf 14765555860) (lf 1335396) (lf 120407194837147)) (node (lf 6789194545579406164104) (lf 1071984270166769830) (lf 139653010145376) (lf 6789194545579406164104)) (node (lf 101717107875993) (lf 140754603065566) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1597575) (lf 35738356244511) (lf 3490077) (lf 1597575)) (node (lf 10537312389) (lf 1925325) (lf 10200834072) (lf 10537312389)) (node (lf 35736342732817) (lf 14832853149) (lf 15033172020) (lf 35736342732817)) (node (lf 15906218149) (lf 1958123) (lf 15906218149) (lf 15906218149))) (node (node (lf 13355901063) (lf 140200551866551) (lf 3277119) (lf 13355901063)) (node (lf 100615582834823) (lf 14966989007) (lf 86871887822876) (lf 100615582834823)) (node (lf 106113677893785) (lf 140202833862863) (lf 12885721152) (lf 106113677893785)) (node (lf 62125695639569) (lf 1974385) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 11342651529) (lf 9445602263833815416992) (lf 3490145) (lf 11342651529)) (node (lf 84122774184073) (lf 15101206733) (lf 10604183582) (lf 84122774184073)) (node (lf 127005338443943) (lf 1013431976714698912) (lf 126458199326806) (lf 127005338443943)) (node (lf 169328817643556) (lf 1040471) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 7674638256168252850312) (lf 127008023109831) (lf 3441021) (lf 7674638256168252850312)) (node (lf 85837127663781805736280076) (lf 122060220711062) (lf 16107462768) (lf 85837127663781805736280076)) (node (lf 8560118009301034123400) (lf 1908841) (lf 17046683748) (lf 8560118009301034123400)) (node (lf 105565532782744) (lf 140203706269886) (lf 105565532782744) (lf 105565532782744)))) (node (node (node (lf 10000343173) (lf 35738356146207) (lf 3424553) (lf 10000343173)) (node (lf 30238247673875) (lf 1794243) (lf 100065759117336) (lf 30238247673875)) (node (lf 53330676293657) (lf 14832738461) (lf 13087719478) (lf 53330676293657)) (node (lf 11879702671) (lf 68726792429613) (lf 11879702671) (lf 11879702671))) (node (node (lf 9731907719) (lf 9371810785588751483038) (lf 3522881) (lf 9731907719)) (node (lf 118208171532435) (lf 13893165199) (lf 117658213859356) (lf 118208171532435)) (node (lf 106113677861009) (lf 122610245099679) (lf 139650862661696) (lf 106113677861009)) (node (lf 97318524493969) (lf 141303419314353) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 9887797121270329483268) (lf 1613893) (lf 3457381) (lf 9887797121270329483268)) (node (lf 828750302635278484) (lf 123709085556881) (lf 12214255651) (lf 828750302635278484)) (node (lf 6715398561535624495238) (lf 1603340847951945796) (lf 14362312790) (lf 6715398561535624495238)) (node (lf 1499191) (lf 712759) (lf 1499191) (lf 1499191))) (node (node (lf 84672462880915) (lf 14027366537) (lf 3383707) (lf 84672462880915)) (node (lf 88521357615255) (lf 8120967255) (lf 17046683683) (lf 88521357615255)) (node (lf 1417379) (lf 66528037642343) (lf 15436054630) (lf 1417379)) (node (lf 68723570860085) (lf 141303419248833) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13221666949) (lf 106115691405495) (lf 3309867) (lf 13221666949)) (node (lf 30238247673863) (lf 7315529805) (lf 123155503644696) (lf 30238247673863)) (node (lf 106113677910173) (lf 53332689936415) (lf 15772074038) (lf 106113677910173)) (node (lf 16040452263) (lf 1957999) (lf 16040452263) (lf 16040452263))) (node (node (lf 84122371432581) (lf 11806208975238779502624) (lf 3342667) (lf 84122371432581)) (node (lf 118209782210711) (lf 62128917192783) (lf 10469998620) (lf 118209782210711)) (node (lf 7084274890716363292816) (lf 140202699579551) (lf 15436636262) (lf 7084274890716363292816)) (node (lf 97318390276241) (lf 9445818464107209818288) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 112711552868493) (lf 1613957) (lf 3441009) (lf 112711552868493)) (node (lf 1269787) (lf 16174948497) (lf 14362001443) (lf 1269787)) (node (lf 10920940892388331929636) (lf 1892455) (lf 15772418144) (lf 10920940892388331929636)) (node (lf 101167352037526) (lf 1711436585126035516) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 29138736029701) (lf 127557309087880) (lf 86871082516496) (lf 29138736029701)) (node (lf 35736342749213) (lf 189124053745688) (lf 117659019165736) (lf 35736342749213)) (node (lf 1532067) (lf 66528037642281) (lf 1925240) (lf 1532067)) (node (lf 68723839311917) (lf 3252619) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 1597573) (lf 106115557073053) (lf 3326221) (lf 1597573)) (node (lf 86321931657349) (lf 1695949) (lf 9664659472) (lf 86321931657349)) (node (lf 53328528793617) (lf 1810525) (lf 12214255668) (lf 53328528793617)) (node (lf 12685025453) (lf 131957033582760) (lf 17046683768) (lf 12685025453))) (node (node (lf 10134610055) (lf 140200686117039) (lf 3473717) (lf 10134610055)) (node (lf 87421443301511) (lf 14832738501) (lf 10201530392) (lf 87421443301511)) (node (lf 123705863954577) (lf 123710025162959) (lf 13087801408) (lf 123705863954577)) (node (lf 62126769446957) (lf 8855513644349823500462) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 92919001391241) (lf 9445602264933595545776) (lf 3359067) (lf 92919001391241)) (node (lf 1253401) (lf 16174948559) (lf 13087522846) (lf 1253401)) (node (lf 95119098552453) (lf 12986944728738600452128) (lf 17047249022) (lf 95119098552453)) (node (lf 132503030800529) (lf 991319) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 26939175837705) (lf 15503909063) (lf 3375485) (lf 26939175837705)) (node (lf 120407060603027) (lf 1761367) (lf 15435874339) (lf 120407060603027)) (node (lf 8560118009301034123428) (lf 127558852591782) (lf 15435874404) (lf 8560118009301034123428)) (node (lf 106115288604825) (lf 140754603065534) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1335443) (lf 69823350956091) (lf 3522845) (lf 1335443)) (node (lf 702645114753925252) (lf 1695939) (lf 10939990040) (lf 702645114753925252)) (node (lf 53328528777233) (lf 15101305037) (lf 15435874356) (lf 53328528777233)) (node (lf 15906349229) (lf 1941613) (lf 15906349229) (lf 15906349229))) (node (node (lf 13356032135) (lf 105015642808479) (lf 3350935) (lf 13356032135)) (node (lf 118207768879239) (lf 16040730831) (lf 10940022812) (lf 118207768879239)) (node (lf 123705863938201) (lf 123710025097375) (lf 126456722931776) (lf 123705863938201)) (node (lf 62126769446929) (lf 13577312605488510992464) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 6198790635083801870468) (lf 565315) (lf 3514795) (lf 6198790635083801870468)) (node (lf 101715094462601) (lf 16174948557) (lf 139648580960286) (lf 101715094462601)) (node (lf 100616656707719) (lf 1153045214564941984) (lf 15772336214) (lf 100616656707719)) (node (lf 169328817643540) (lf 1040439) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 7674638256168252833928) (lf 127008023044231) (lf 3473789) (lf 7674638256168252833928)) (node (lf 85837127663781805736230924) (lf 14899929238) (lf 983075) (lf 85837127663781805736230924)) (node (lf 8560118009301034107016) (lf 62129454243941) (lf 15772467302) (lf 8560118009301034107016)) (node (lf 4228341787) (lf 141304358904033) (lf 4228341787) (lf 4228341787)))) (node (node (node (lf 13221568645) (lf 69823350956079) (lf 3162411) (lf 13221568645)) (node (lf 17044108140551) (lf 1925339) (lf 105563317338136) (lf 17044108140551)) (node (lf 53330676293649) (lf 1008927827197264028) (lf 117659958689846) (lf 53330676293649)) (node (lf 16040468655) (lf 132507057627309) (lf 16040468655) (lf 16040468655))) (node (node (lf 92919001325703) (lf 1581121) (lf 3547567) (lf 92919001325703)) (node (lf 118209782145171) (lf 16040845519) (lf 123155772080156) (lf 118209782145171)) (node (lf 123705863905425) (lf 140202699612319) (lf 14362894422) (lf 123705863905425)) (node (lf 132503030849705) (lf 9445818464107210014928) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 86321394720901) (lf 1459208065340948484) (lf 3539301) (lf 86321394720901)) (node (lf 828746454143238280) (lf 132505178579089) (lf 12215148598) (lf 828746454143238280)) (node (lf 8486285992611741450374) (lf 1603340847951945764) (lf 139652339056726) (lf 8486285992611741450374)) (node (lf 855785096552431766) (lf 208915598770268) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1220629) (lf 127557309087940) (lf 3539327) (lf 1220629)) (node (lf 1318945) (lf 6510272537) (lf 17046986878) (lf 1318945)) (node (lf 1532077) (lf 66528037642341) (lf 139653412798566) (lf 1532077)) (node (lf 35738221977645) (lf 141304291786944) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1105927) (lf 140200686117051) (lf 3326251) (lf 1105927)) (node (lf 47830836371463) (lf 5436448781) (lf 10201366552) (lf 47830836371463)) (node (lf 123705863954589) (lf 69825498701855) (lf 131953610063926) (lf 123705863954589)) (node (lf 1450033) (lf 140203907735783) (lf 1450033) (lf 1450033))) (node (node (lf 9731907717) (lf 1441187619047604256) (lf 3178833) (lf 9731907717)) (node (lf 118209782145159) (lf 62128917192781) (lf 139648446742556) (lf 118209782145159)) (node (lf 8265006124671624773776) (lf 9371954918371161129118) (lf 16107724912) (lf 8265006124671624773776)) (node (lf 132503030833321) (lf 9445818464106941382832) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 112711552966797) (lf 13758931077) (lf 3482023) (lf 112711552966797)) (node (lf 32437673631771) (lf 132506252353681) (lf 14362632278) (lf 32437673631771)) (node (lf 10920940892388331913224) (lf 128108608413863) (lf 131956428636256) (lf 10920940892388331913224)) (node (lf 104465886920854) (lf 2089087) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 29139004465157) (lf 127557309071496) (lf 105562780467216) (lf 29139004465157)) (node (lf 53328528793629) (lf 1558297154291458074) (lf 123156577386536) (lf 53328528793629)) (node (lf 1053944579064430754) (lf 16175145191) (lf 17047576702) (lf 1053944579064430754)) (node (lf 68723839311901) (lf 3350935) (lf 68723839311901) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def p2506352 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162e07e82110475 0x87e10f822702fd 0xbaa228c46b08a1 0x11ac234458d8672) (w 0xbba2c8c44b0b1f 0x98417645938156 0x49406c4595864e 0x166609180d88b2f)) (q (w 0x158426681290a65 0x167623584308b37 0x167e29981e70a05 0x10922d0c2d90695) (w 0xe7c1f3442588c6 0x169611981da8b47 0x1244133815106cd 0x169e24a84a10936))) (q (q (w 0x108a226c44f0899 0xe0c2d345a98b3a 0xbc22d3c4a10922 0x167c25345ab84ce) (w 0xbce13482f28b5b 0x10940e945af867a 0x5fa11cc2390866 0x96417244338376)) (q (w 0x16ce16c83528b63 0x10ea201c4030819 0x5c4142841d0892 0x10761348012881b) (w 0xffe0b883ff083d 0x164a20fc3cd0b0d 0x464069443b867a 0x164e04484b08893)))) (q (q (q (w 0x16d613d82a104f9 0x4a235c46b0845 0xbc22a1c4f10a86 0x21417245b784d2) (w 0x75a2dcc259062a 0x8b40bf45bb8296 0x1076129841c8b7b 0x16fe2a481390a51)) (q (w 0x5aa2e0c1c502dd 0xd422e1c1410286 0x772092c1250662 0xa9c14c45c582a2) (w 0xd441a982b10602 0x39e0738304854f 0x131e26084c70025 0x135a2e3c30901dd))) (q (q (w 0x11b22e4c14303ba 0x172e1ed8425884a 0xc241ed45cd83a6 0x174618a85b08b9f) (w 0xd1a2e9c04901a5 0x12406c45d5821e 0x16762ce84688baf 0x21c06d45d98476)) (q (w 0xf6c20284728bb7 0x177e2e581cc8bbb 0x10522f0c2030612 0xf6a20ac45d08c6) (w 0x57222ec40108d2 0x17641ed415d828a 0x17662d4823a88d3 0x6241db45e3839e))))) (q (q (q (q (w 0xede1db839b077e 0x9042f2c59d07b1 0x67c12045e783f6 0xff41fd80008bd3) (w 0xefc152839a8003 0x5340bf43fb8772 0xff6202842a829b 0xf72202c41902e1)) (q (w 0x39418244198b3a 0x8941f340e5866e 0x17762ee8434866f 0x10062008423039d) (w 0x38e04280e300e9 0x1a2211c429039d 0x17640e6403d807a 0x17ae1c883d68bb3))) (q (q (w 0x90201ec0570079 0x80c25945ed8352 0x17be195834c8967 0x17c60ff810b0481) (w 0x11cc21b842b03a1 0xefc15283b88857 0x66e0cd8064854b 0x10322f9c2db04f1)) (q (w 0xe1a06fc0df01c2 0x38613c827b05b2 0x8d60b981770469 0x9240cb81870395) (w 0xc8417541978496 0x17d605b82f08397 0xfa22fbc0b70a85 0x5fa2fcc2250652)))) (q (q (q (w 0xfa2102c205040e 0xbc0ee42078662 0x6640ab45fb805a 0xbc40ee81db0bf6) (w 0xb341a945fb8162 0x114e23184528bfb 0x17ec231c0b10b91 0x176e02185da8bf7)) (q (w 0x11522ffc39107b1 0x5406a445588be 0x8940ec445f81b2 0x17e61f985f88c03) (w 0xbba118c2310b79 0x6a424245bd8652 0x10dc21a44858356 0x118e0ea8462886b))) (q (q (w 0x8260b9817b0411 0x8f61c884190479 0x11fe23f81ad0a61 0xfa220fc3c7083d) (w 0xa40cd46038416 0x66e1c683aa8053 0xe9a138c25304e1 0x50c0aa43a7871a)) (q (w 0x5660a1815882ab 0xea20abc14302ad 0xe2c1cc438d871a 0xe2e1c5839a8733) (w 0x95a0a0c1410291 0x2ec2d74149849e 0xf6095803c849f 0x17ea12bc251054d)))))) (q (q (q (q (q (w 0x105c0b842a783aa 0x5c620d81708737 0xbfa142c43d0509 0x102a17fc475088e) (w 0x10dc20743a9889e 0xe6e232839a8757 0x5c2205c4610871 0x10bc203417188b2)) (q (w 0xa3e1478012880f 0x4a128c2510025 0xa24009425384a6 0xa5614a80128513) (w 0x4a207c4fb0025 0x149c00944178a76 0x10be2a280128837 0x4a21bc5470025))) (q (q (w 0x14dc00944398a7e 0x111e28a8012887b 0x4a227c53d0025 0x14e400944598932) (w 0x4e284801288c3 0xa62008c0110531 0x1c14c446589b6 0x360068298800f)) (q (w 0x103a14cc4eb08c9 0x139420b440f89a2 0x106e26c841a882f 0x10da217c4f3085d) (w 0x13b421c443789ee 0x10f626f843c8873 0x113a223c4d7088d 0x123c22c444f89d2)))) (q (q (q (w 0x1186271846088b3 0x742009c4d30025 0x5140e641d1828a 0x7e40fd84bc88cb) (w 0x1266235846488eb 0x1c00680110a85 0x11441ab44bd8afa 0x2b4051854288a3)) (q (w 0x11cc1fe81cc89a3 0x135e0a2839107b2 0x9f226dc23103b5 0x15c2272c2d9070a) (w 0x12c21b8c37106ee 0xeca275c1fb03fe 0xb040af83b3882a 0x92a20ac1ad0066))) (q (q (w 0x25400044fb844e 0xaf415f8284812b 0x14260d58240850b 0xdf61be83790ad5) (w 0xbba28ac3330979 0x9842c64527817a 0xcec19a84bc8a6f 0x15c01f806e8a73)) (q (w 0x25604e809480af 0xbca04ec2670971 0xcec17642f38176 0x2d405d85428a77) (w 0x14f605f85f68177 0xbaa29fc0bd05e1 0xe241eb454584ce 0x6060c083dc8713))))) (q (q (q (q (w 0x5221ebc1f307b5 0xe7c1df41498536 0xa0c14082c28537 0xdfc13383608503) (w 0x83411d4283873e 0x6140c041f383e6 0x61605e81de8303 0x15416184070881)) (q (w 0x441294055853e 0xb0e10f83e6853f 0x10f21edc39f06c5 0x153c0088007001a) (w 0x1106032806a880f 0xbba10dc42d0435 0x2fc178442d8a7a 0x96413c454784d2))) (q (q (w 0xccc01084bd059e 0x9a429b82eb05e2 0x17de21a823a8b5f 0x17ee05d853905d9) (w 0xb0e1f881c10585 0xb0c1bf839f0549 0x9f2302c3f1073e 0x18261bf860784ce)) (q (w 0x182e16382cf0979 0x11a2306c21308d1 0x8ea307c30903fe 0x98c1b446118bca) (w 0xea406446138742 0x9be13782f08c2b 0xa7e1308269053d 0x15e4008800d0871)))) (q (q (q (w 0x186612d827e8c2f 0xe4c20cc4190481 0xcec175439383fa 0xd413e461b84c2) (w 0x9f400b82768c3b 0x188601082788c3f 0xeda311c2d104f1 0xccc17543b78746)) (q (w 0xe7c1bf83608c4b 0x18a60fd83d88c4f 0xd42315c08b01b5 0x9c2316c32f058a) (w 0xb8c13c462f8562 0x18ce05880d48c63 0xd1a161c39f0585 0x2c417745918b22))) (q (q (w 0x18de05882f08c6b 0xfa231cc0a701b1 0xb641e0463b8462 0x7f40c082408c7b) (w 0x18fe16c83508303 0xb92320c1fb09ad 0xd32321c08d04ba 0xf92098c13105b6)) (q (w 0x1340f44645873e 0xfaa0f4c0d301aa 0x35a323c3a3065a 0xfbc1034649809a) (w 0x115e1fe84568c97 0x174a326c26105e1 0x104c0af45d38242 0x1636136858c8c9f))))))) (q (q (q (q (q (q (w 0xb6175802d05dd 0xe322dbc0af0b6d 0x40c11d4651856e 0xabc1f546538422) (w 0x98417542ad855a 0x1956021827887d7 0xda61c1826706d1 0x9f232bc2c7077d)) (q (w 0x44411d426384c6 0x196e10581de8cb3 0x9fa32ec08b01ad 0xe406c465f85b2) (w 0x16c2331c0ad0cc3 0x199e0458665861e 0x5e00b801d01ad 0xcfa00ec0250c6d))) (q (q (w 0x13406c46698516 0xfe01f82788cd7 0xfbc14382cb076d 0x6ce0d984328597) (w 0x9fc159802504e1 0x4422c43b784ee 0x10ce2518007001a 0x19b616282cd0019)) (q (w 0x15e62bc80070c2d 0x6e00d801502c9 0x8ea0b2c2030b9d 0x2c42d545cf81fa) (w 0x139e1e284e68c2f 0x7406c466f84ce 0xfc41cf83fa8ce3 0x195e1d1865687f7)))) (q (q (q (w 0x16aa339c3c709dd 0xf2426a4675814a 0x13bc33984dd0162 0x4dc16f835089ab) (w 0x123426a85aa8cef 0x13bc33984dd05f6 0xbaa246c4ef09ce 0x19bc27a84d58652)) (q (w 0x13bc33984dd0786 0xb2a246c48d09c2 0x44430742cb8526 0x69e0d3839289bb) (w 0x121a1c9c28d0c09 0x150a270c5030096 0xbc2273c5030076 0x115c1ac44ef80e2))) (q (q (w 0xf1c1e8857286b3 0xc44099835287a3 0x10da22bc3f505b2 0x36a27ac0af014a) (w 0xf2429246058272 0xf2428b460f8786 0xf542a9466f878e 0x19bc33cc5210ce7)) (q (w 0x11f408784ac8cf7 0x3fc083847a821f 0x8a4103410f821e 0x2d605a82ee840f) (w 0xfa23dc2670395 0x123406f403f84ba 0x6246800081bf 0x10121ffc48d07fd))))) (q (q (q (q (w 0x12341cd4405891a 0x5c624681708737 0x252206c48d0819 0x21c2a14095891a) (w 0x97413d447d8102 0x12b6180833e891b 0x19f628181450bb1 0x15ac33e815106d1)) (q (w 0xf3c2a985730a42 0xe741e683cb0786 0x42418f821907c2 0xda42fb847686d3) (w 0x11821b4c1090432 0x15740088007001a 0x11de05b82ee87c3 0x17de1e183c50aed))) (q (q (w 0xfb20a6c1430299 0x22c172467d8462 0x5413c467f84ba 0x1472340c25d05ca) (w 0x2c40ee451d8792 0x36403880da8d07 0x15be1e2856e8d0b 0xa4c14682f90865)) (q (w 0x22c302428d852e 0xd4a14bc0430527 0xf1c2be44338276 0x18ce0f186328c0b) (w 0x1a1e052808301ad 0x165a344c0b101b1 0x7dc1ff45978152 0x2ac17641f183e2)))) (q (q (q (w 0x1a2e05881de83ef 0x17ba146c28d0af9 0x2cc071468d8622 0xca42a2856e8d1f) (w 0x15f42ae83c30afe 0x15f417d828d0a9e 0x16ac2b7428d8946 0x18142a7828d0162)) (q (w 0xa362be851d0afa 0x74a0afc03302bd 0x9da251c14503f2 0x9da28ec37f05b2) (w 0x8940ed454f86fe 0x54c1b3455d83c6 0x8840a1817e82a7 0xa340ed81dd043a))) (q (q (w 0x15f609785b28adf 0x101206ac1e301a9 0xfa22bfc20d042a 0x78c30043e9844a) (w 0x87e146821e8c0b 0x95a0bfc28d02fd 0xa341024257851a 0x8c61468230840b)) (q (w 0x1a26dc28d09b5 0xa340064007851a 0x461468010801b 0xa7a161c28d0585) (w 0xa3431d429f851a 0x6ce14681b28c77 0xfea336c28d0cd9 0xa3433e43fb851a)))))) (q (q (q (q (q (w 0x536146814c8cfb 0x113a146c605088d 0x18160038011001a 0x1400581430519) (w 0x7ec1ee428d801e 0x139602684e48d23 0x5fa1adc39106b5 0xf92115c22f0456)) (q (w 0x8be13882b10566 0xac616c8385077d 0xace110821d02fd 0x2ce05c80b30a85) (w 0x2e6166825b04f1 0x28605080a70a85 0xcb419183130979 0xc4e16f8352814f))) (q (q (w 0x8f2197c32f0979 0xbc0ac423d835e 0x6e0ac801a8d27 0x1a56191832d0979) (w 0x9ec13f82ab04e1 0x1a5e15a82788557 0xd4a34cc65704e1 0xb3c1e042d385a6)) (q (w 0x4b4102824c8783 0x6f40da817e849b 0x6f61d083be836b 0x5b21d0c0390a85) (w 0x15620d9c5c30366 0x6ca2e1c55f06ee 0x5360f3804d029a 0xdd62b483750acd)))) (q (q (q (w 0xe820dec2c70379 0xdcc1ab43a18086 0x81e1f9820686af 0x5321b9c11f0d19) (w 0xc94197414d8706 0x15a631880da865f 0x13da318c1e509b5 0xdd21edc14307b6)) (q (w 0x8c40ec437186e2 0x74623581d086eb 0x178a0b8c1710435 0xb6c13f421b8432) (w 0x1a6e04285428d1b 0x1a224fc145093d 0xabc006469d80c6 0x20c21c42a18542))) (q (q (w 0x1a7e17c8458855f 0xd2a350c071011d 0xcc32746a3859a 0x68411f464f835a) (w 0x8fe1c783568343 0x6820dec37f0379 0x12413f41a1842e 0xd5e04482e4842f)) (q (w 0x98a157c08b055d 0x22c21b42638592 0x6cc10e81d88d4b 0x9fc01282768367) (w 0x8760fc85ce804b 0x173e16382cf000d 0x11920afc1ad02bd 0x1a9e12085a98b52))))) (q (q (q (q (w 0x168a354c11103f2 0x1842355c22507e2 0xca42a2461183f6 0x1976021865c8d5b) (w 0x184608182190c21 0xd3218ec31d068d 0x1aa2192c3250616 0xde41d846a98356)) (q (w 0xbc0aa43798722 0x16ea0aac36306c2 0xc8c1f443b183c2 0x1abe1e185568b77) (w 0x14721f5c32707d5 0x15e43028251053e 0x18160068011000e 0xd82072c30d01c9))) (q (q (w 0x942136c3a504da 0x1b21d2c0bf016e 0x2dc03a46b18276 0x1ad622983548d67) (w 0x1ad635a846d07b1 0xda235bc1f906d1 0x1c406146b983f6 0x1aee08985ec8187)) (q (w 0x137c133814306cd 0xdae0a1836a86cf 0x163c1ec81fb09a5 0xe440d5837908b6) (w 0xe0c20b84ed081e 0x2c002800f06fe 0x1af41e383668d7b 0x2c002800f0836)))) (q (q (q (w 0x1af61ce84f309d2 0x134a1b5c26706d5 0x105c276840f0c82 0x13cc1b1837f0706) (w 0x106c0a184e90d7a 0xf140058005001e 0xce414c441b89e2 0xb1414c44d38666)) (q (w 0xd3c1a8830b061e 0x17f618785fc8d7b 0x1af419683230532 0xf0c27b46bd87e6) (w 0x123c20d828d09ef 0x2c00780050a86 0x614260428d87a6 0x3c1098219088e))) (q (q (w 0x82c0a1800b000a 0x6160f184628287 0xd5a231c20309ad 0x80c26984af062a) (w 0x105c15b84d7071a 0xdac2a28013081e 0xa3421e84e9029a 0xbec17a848f0836)) (q (w 0x3c0ba83ad0a86 0x5f40bc800b000a 0x134c328414d89e6 0x13a412c836b0a8a) (w 0xbec17a828d087a 0x5e40058005001e 0x5361d6814d09e2 0x1ad20bac31105c9)))))))) (q (q (q (q (q (q (q (w 0x9020bcc2550722 0x150a0bec1af0226 0x3c0028357878e 0x4e434f436b8016) (w 0xc3c1858298871b 0x138c1c686bc881f 0x105e1e2844e871b 0x53427183290a8a)) (q (w 0x142a1836b087a 0x150c27b800b001e 0x536005800f000a 0x17ba1b5c32b0a4d) (w 0xbec22c444f85b6 0x12be1e18542891f 0xbc405883c9088d 0x123c2a1814d04a6))) (q (q (w 0x10dc19483e10a86 0xa241478295095e 0x53412982eb029a 0x123c1e38406891f) (w 0x53414a8289051e 0xa241478295097a 0xc9c016428f829a 0x123e190802c864f)) (q (w 0x10ce1fa82df0865 0x130605180ad0879 0x134e2bc8007051d 0x13ce166866d0022) (w 0x17b201ac0350d39 0xcd41774117822e 0x149e0fd85d889ef 0x1a2bcc26f0bed)))) (q (q (q (w 0xbba2f6c315061a 0x99c2fb46518642 0xb4e18782d28cdb 0x74e03d820303a5) (w 0x1a760ff810d0481 0x1472338c1e30ce1 0x185c153451d84ce 0x192434386a48d3f)) (q (w 0x151c058869f009a 0xbd425585570c1e 0x161a324c58705f6 0x33c246469f85ea) (w 0x99c1bf85ab09ea 0x123617d8586819f 0x33c27ac5f70b0d 0x155c324848d0956))) (q (q (w 0x2240ba40cf8d3e 0x1236188834c82eb 0xf0214dc3ef0535 0xa4418b43c1872e) (w 0x9840034649850e 0x10c069429f853e 0x8642344087810e 0x65e0cb83e68433)) (q (w 0xf2189c1370625 0xf602182c90d2e 0xd52164c003011d 0xab41a8435586de) (w 0x4b427d824c855b 0x9d613a82e4849b 0x141a27dc3f10c89 0xf141e4850f0c2e))))) (q (q (q (q (w 0x175616085d48a0f 0x9e2176c29f05d9 0xa1c33446458072 0x1a5e05b81dc8cd3) (w 0x144a34fc651053d 0x164c22445138786 0x141c28844498962 0xb2600482c88963)) (q (w 0x8a611482250181 0x141e12e83a50b55 0xd22c9c0ab0b31 0x107c357403585a2) (w 0x97c02c82a88d4b 0x24c04b80008d7b 0x854106839a8127 0x54e1358152812f))) (q (q (w 0x13b2106c28f0871 0x121423f4439829a 0x121617a84fe88ff 0x16ac35fc3c709f9) (w 0x7942e246c18a06 0x1b160d4869c8d87 0x10c4363c4990ad5 0x48424381a90482)) (q (w 0x130a364c1fb01ee 0x11260ff81fb0892 0xdfc2b586410b01 0x130e1e3851102a6) (w 0x1b2e041808b0a85 0x4a119c2330c95 0x13ac22480e30086 0xdfc13d401383f6)))) (q (q (q (w 0x11261298251041a 0x9fa275c6c90a21 0x1a72325c259059e 0x12d424081a90b52) (w 0xf1c2d4c50b0a96 0x20c07180130ba6 0x2a42d580f10012 0x34c08c85a88027)) (q (w 0x7ec04580430ba6 0x54c21e45a98a16 0x19042a8837f0b52 0x16ac1e3850b0a96) (w 0x1a9a009c0130152 0x150c07184bb021a 0x34c24380430352 0x130c0fd86cb0ba6))) (q (q (w 0x154c288856b09d6 0x4e05485ab0026 0x4c071c6c30d81 0xa7420640138152) (w 0x90411d83dd0322 0x13a2086c18107ae 0x534276828d0506 0x8a42de84e2829b)) (q (w 0x3c0a680c705f6 0xbd41c6414d8016 0x14005814d09be 0x12f20a6c21f001e) (w 0x10e20a9c30b061e 0x2c4260418187b6 0x88611083b0843f 0x113a114c30f0d45)))))) (q (q (q (q (q (w 0x2b4338429d824e 0xec62bc86a4871b 0x4321ebc2990c09 0x654032410d8712) (w 0xa6a0cac06f00d2 0xfbc092429b8586 0x94c31b8446824b 0x17c1cb82a88713)) (q (w 0x5ec1d3867c80bf 0x2bc23043a782ee 0x16c01a43db814a 0x16e30a8428806b) (w 0x190a12bc2570cbd 0x8940cb440d8622 0x113e1bf8270832f 0x6ca260c0af0cc1))) (q (q (w 0xe5420c41b382a2 0x4920fec1a503fa 0x12c4285412585b2 0xe5617d82f50926) (w 0x168220cc3c70a15 0x6bc34e449387de 0x130e09a85d68963 0x106435683950a19)) (q (w 0x18721cac5130a1e 0xe54288426b84d6 0xe541e28510872b 0x97e12f82e4872b) (w 0x16ca03ac0dd00e9 0x16ea06ec3f50252 0x47c246441987e6 0xa6414f44e98662)))) (q (q (q (w 0xb641bf829a89d7 0xc8c19684068537 0x123c193800c89db 0x142e17c8554864f) (w 0x9ea286c3390a29 0xc3c12f450f8a0e 0x9be057826e8a23 0x83201cc0390c71)) (q (w 0x322289c08d010a 0x186c2f641018202 0xbcc05a820d0c86 0x14561e4858085e7) (w 0x8322bcc2f90aa1 0x16a633a82670c8a 0x9da2e9c33305dd 0xbec25245d784ca))) (q (q (w 0x15c2302c55f0b02 0x154405885ab078a 0x147c2c0860505ea 0xa9a2b8c55f0a2a) (w 0x19ac22f820d0cea 0x352153c0b10982 0x9e2157c663055e 0x9fa302c02f0046)) (q (w 0x1a0400a8267070e 0x974166830f0a22 0x2fc05b820c8a23 0x17e41e185828c2b) (w 0xe0c0d945798af2 0x15e42c041b383c2 0x28c10645798a3e 0x78c33182af052e))))) (q (q (q (q (w 0x15e425242978272 0x145428f8571052e 0xabe194863a852f 0x14561bf82670c3d) (w 0x17da28fc3c50ae9 0x1a28ac2d90a2a 0x145419485bb0452 0x153228ac3f507d6)) (q (w 0xf022b8c3c7078a 0x113c05c43c18382 0xa1c00180430cbe 0xe4c13840b984b6) (w 0xc3c06e86810682 0xfd4143828b0452 0x1454001800505b2 0x16ec323800684b7))) (q (q (w 0x96c35283f5044a 0x75a12dc2970a2a 0x1a92011c0230042 0x191a28ac3f50b76) (w 0x145420386a5044a 0x101e14b83f5078e 0x2dc1d2825304ed 0x94413b43a5817e)) (q (w 0x194414f800d0022 0x17d21d2c3eb074a 0x3228ac0b70d3e 0x123e05f848f0b2a) (w 0xe9428a837f082d 0x16821d2c48f05b2 0xfac14c840f0642 0xa5c1fa8407074a)))) (q (q (q (w 0xdfc1b3429984b6 0x96404782e486cf 0x3c0c28457061e 0xdfc2de85f6874b) (w 0xf0415785f6880f 0x16ac1d283f5080e 0x2fc05b8288855f 0x1a8205fc3a5055e)) (q (w 0x115c2fe86650272 0x72435842af87ea 0xf0426d819a8393 0xe142e282210562) (w 0xa1c1fa81e1038a 0x55c0ce83368443 0x3c110839303be 0xd04112808f0592))) (q (q (w 0x17f433280dd0272 0xabc22b8229061e 0xa64143828b017e 0x23e14b83f504b6) (w 0x2fe051808301a9 0x190a0cec2f90a91 0xecc0af4221860e 0x514228415f835a)) (q (w 0x8a605584c4835b 0x96e29486410aa9 0x95a14cc58f0bfd 0x40c10d425785b2) (w 0x63e0c7838a8437 0x97e00385ed04bd 0x9ec1b282a104f9 0xabe04485d08543))))))) (q (q (q (q (q (q (w 0xa82158c0ab0a75 0x134a150c0210056 0x18a219bc011001a 0x7ec0e683fd08e6) (w 0x7460e8864e839b 0xf641b2c425039d 0xb541918336874b 0xb5609d8353069e)) (q (w 0xd52109c2130bc5 0x974155435384aa 0xece151867e8557 0xf0617786430c29) (w 0xac21fec0b10ab9 0x7ec1ca42b184c2 0x103e03885bc880f 0x16ca20bc3770a95))) (q (q (w 0x4e416c83f50ad2 0x8941f982ac884b 0x18c40cb42ad865a 0xc3c33382d5043e) (w 0x92c2dd8187066e 0x8941f982ad0492 0x23c1d686af03c6 0x8dc2df854909be)) (q (w 0xe0c13141878aa6 0x1ec1ca41978096 0x926034805101de 0x9e2125c5090a05) (w 0x65c15a857306a6 0x12ec2b585810492 0x92425884868493 0x10d41d584530496)))) (q (q (q (w 0x54c1ee847308da 0x15ac1c8834d060e 0x12ec08581ff0b02 0x10c425842498a66) (w 0x14cc25d81ff0532 0x196c10e4263890e 0x9742a1839500e6 0x9fc1358151060a)) (q (w 0xe0c2908153097a 0x10c41258653032e 0x15ac33286950532 0x65e299810b03fe) (w 0x10b4135c3d10aa5 0x14840a982e504ba 0x7fc14c84310ca6 0x11bc1ec42ad8a66))) (q (q (w 0x7fc1c8835508aa 0x994130822e856b 0x95417282790692 0x65c2b982ad056a) (w 0x9241318127099a 0x199434a8581094e 0x161429984bb0ad6 0x8be14c8430832f)) (q (w 0x9262b5804b0496 0x92424385e50961 0x42c0ff856b0722 0x98a0ffc5330976) (w 0x129c0ff819705b6 0x65e2c285810ad6 0x121c299822f02f9 0x199434a83110262))))) (q (q (q (q (w 0x129c2998197080e 0x4c62c285810ad6 0x16ec13984d50cf1 0x54c25e82e50696) (w 0x65e1f986650d2a 0xfa40ffc3d50a41 0xfcc0cb83eb0aa6 0x4c609886650d2a)) (q (w 0x7420cbc2c509e5 0x6bc2f341d1828a 0x19542d4422f8226 0xbdc2a9424984ce) (w 0xc242c881648497 0x996321869a84c7 0x124a139c3ef0b45 0x21414442ad8652))) (q (q (w 0x5cc22042b58c86 0x99c1e2852e858b 0xb5629982cd0d02 0xa24277840f0cd9) (w 0x151c29984d905aa 0xf2c2b942898cca 0x99c2fc85f705ab 0x17e427a866509de)) (q (w 0xbde33284ef04ce 0xd4e2a1840d0975 0x10341e185f9097d 0x151c1a9808f051e) (w 0x14140d985f686a7 0x17e400a856d09ae 0x9741ca82e50406 0xd4c2a3808f051e)))) (q (q (q (w 0x6ce2fc8586811f 0x6cc04785f90b11 0x1a040e58196811f 0x72e1e1808e8367) (w 0x23c147c26705a9 0xb640d9408f8396 0x72c2a1808f0d02 0xbdc28a408f8a8e)) (q (w 0x129a047c08f001e 0x72e2c384cd0436 0x1dc04184750bee 0x99c33282890b72) (w 0x11dc2fa85150652 0x23c1b5800f072a 0x6d416283988437 0xe9c00a80190d7a))) (q (q (w 0x10e41068511027a 0xab41e08635069a 0x151c1b583290d5a 0xb3410d808f07d6) (w 0x19b434041b58cca 0xb340da83c3086e 0x1842162c5470436 0x6425382a9071e)) (q (w 0x161426685430cfe 0xe540da82c50b0e 0xb3412c86650512 0x86c047854706d6) (w 0xed41d383f6836b 0xd3413f813d00d6 0xfdc1a742898696 0xb6416d83a7027a)))))) (q (q (q (q (q (w 0x3a40bd80650512 0xc8418280150032 0x19fc12e800705ca 0x151c1b58005081a) (w 0x6d410d808f07d6 0x106c1c4845880cb 0xab42578436811f 0x151c032817b841a)) (q (w 0xeb419b40658436 0xd7423d821b87ae 0x1961f581b500ca 0x11ec28d83c90ae5) (w 0xf2428d41b580ca 0x86a162c0650513 0x15ca0dac3eb036a 0x8410642c5858a))) (q (q (w 0x99c0d9807104f2 0x1994162851d0b56 0x6ce0da82cd04b2 0x9a40dac62105e1) (w 0x6240f5801a858b 0x17bc1cc812902e6 0x6428880c10552 0x194038820d0cfe)) (q (w 0xb1433281b306ba 0x161a00dc2cd04b2 0x6c2de83c50796 0xa34129401b8366) (w 0x7ae063867f0106 0x1482154c3c50365 0xaa4162c587079e 0x6e00d82ad00ca)))) (q (q (q (w 0x1a8407a8305000d 0x3d600d83eb05de 0xa3c29982070b0d 0x16042438391045e) (w 0xf142b58585094e 0x3d607a834d05b2 0x30432884eb05e1 0x194103c3eb064e)) (q (w 0x1944008428f8036 0xaa600d80710b2a 0xcac17580f50729 0x6cc154828f053a) (w 0x139406680e081eb 0x7ac106825105e2 0x19fc00d835d064e 0x6cc063828d0106))) (q (q (w 0x83416c8372819b 0x190c0428327040e 0x6c03280cd01ea 0xb9412e817a80cb) (w 0x19600d8065064e 0xc8417780730609 0x6c1f580650022 0x54c1e2821a8037)) (q (w 0x6c185830f07d6 0xf9412183ec8037 0x1ce19983e480cb 0x91a066c5db043d) (w 0x154a070c3f10372 0x1aac2b840f58792 0x19bc29485530aa2 0xa8c18b417b8aa6))))) (q (q (q (q (w 0x6e610184008367 0x7ae00682c70bad 0x7ae0f582cf0049 0x191a093c1270699) (w 0x6c35f420787de 0xa52121c4850437 0xc3419980e7005a 0x13e430b8500805b)) (q (w 0xbec24883c9078a 0x90c27e821b09fe 0x86e0f380e78a06 0x129425481fb0a11) (w 0xf0c2554243892e 0xa361e284a084a3 0x145a0f3c1e70b81 0x173c13c40f581ea))) (q (q (w 0x5be0b780e6851f 0xa5622483670419 0x29605280af0a85 0x39a01cc1230071) (w 0xc7c1314037806e 0x80c18483dc84c7 0xaa620e82f0853b 0x61622381850711)) (q (w 0x61400580af0551 0x1a1c15442ad8d0e 0x2be057800b0553 0xa520b5c16b01cd) (w 0x13ea14ac2e70cea 0xe4c1f042cd8672 0xfc41cf8073059a 0x1340f342cd89c6)))) (q (q (q (w 0x63417c849d02aa 0xfc41cf837f0772 0x15840a684e30586 0x8941668549044e) (w 0x5361f8839f07ce 0x55619d833507c1 0x90410781a507fd 0x6860d081f10476)) (q (w 0x129a0cec19d0ac1 0x15920d2c4bb0216 0x7c617d81e78036 0x65a107c38501cd) (w 0xca4276419785b2 0x55619581548477 0x97a01ac11b0069 0xb7c0e4408d811a))) (q (q (w 0x38611380e08237 0x39a0ddc1bb01cd 0x51c07341bf837e 0x70e0e180e6828f) (w 0x39a0e2c1c501cd 0xe0c07341c98702 0x7860f080e6844f 0x39a0e3c1c701cd)) (q (w 0x58407341b7836e 0x11e02380e682c3 0x39a025c04b01cd 0x104073404d809a) (w 0xee01d80e68083 0x39a0f2c1e501cd 0x52c073416382c6 0x5460a880e68297))))))))) (q (q (q (q (q (q (q (q (w 0x39a022c04501cd 0x59c073414f829e 0x5b60b680e682cf 0x55a073c16901cd) (w 0x56c1c3415782b6 0x13e0ad804e82d3 0x5b20adc15b03d9 0x13413d41ed838a)) (q (w 0x134107827a84bf 0x93610d824c8587 0xf1c1e483890879 0x10f41e48184859b) (w 0x61420d82cc830b 0xd820c2c543078e 0x8341cf818104a6 0x94c29f4181886e))) (q (q (w 0x18340a184c7088e 0x50e21784690432 0x6c23082fb0a85 0x812129c18508b2) (w 0x17240eb82450296 0x7540f080bd0446 0x8340e481808447 0x94c1ab843c8303)) (q (w 0x7b60f081ec841b 0x17b405481c7027d 0x19740b6865f01b6 0x7b412e81e50cfe) (w 0x794026816a838f 0xb3616c8606848b 0x5ac0ec81470565 0x79434142b383c2)))) (q (q (q (w 0xb7e0a7820c85b7 0x5fa17bc2d70775 0xbb20bfc1bf036e 0x6de148828709e2) (w 0x35c23e82690c6d 0xbb60f2804d0162 0xaaa15ec2bd0639 0x83c13e42ab8006)) (q (w 0x7ec0e5430d809a 0x78430041cb8b0a 0x104149431782a2 0x364056820c8527) (w 0x8c10640ad8d0a 0xdc1064023815a 0x204106431d815a 0x4b4319845f071a))) (q (q (w 0x83218fc0b103c6 0xe440d64321810a 0xc9e01b80ae835b 0x1462195c0830419) (w 0xc84172433b8792 0xf0c2b243218a8e 0x190c2f68537069b 0xbc430a833a86a7)) (q (w 0xbe42a48353075a 0x1c4172433b85f6 0x1141f084610602 0x9ec16782c70076) (w 0x18941f0407184ee 0x9641e185650a6e 0xc04172435384ce 0x8402783e1002a))))) (q (q (q (q (w 0x1c416782c705ba 0x99c1a9827704f6 0x561bf85ab0a8a 0x54027c3c50ab5) (w 0xbec06382f90a92 0x1c62f68642802b 0x107419d80150abd 0x14dc03884e30b72)) (q (w 0xb2180c2f90a92 0xf82016c53700e2 0x152429b802d0602 0xf82180c4e305f2) (w 0xcee271802d0a6e 0xcec1a9c3c70a91 0xc0424e80890ba2 0x84610885e28603))) (q (q (w 0x158a180c3010ac1 0x135c2ac433b8406 0x5342af83558ac6 0xd5e25b833b0a56) (w 0xe3c241819f05ed 0x7341cf86c50482 0x51424c855f0862 0x174c1f085590c82)) (q (w 0x158c1e485190162 0xd5c07e858d0676 0x158421d84cb096e 0x15820e6c56106a6) (w 0x73417bc55b078a 0x51429341cd8602 0xd7c34585590416 0xf2428c80b105e2)))) (q (q (q (w 0x158c027835701fa 0x132c0e68301096e 0xe542b083530876 0x7360f285a481fb) (w 0x99c1ed825d04bd 0xd4c02782270b56 0xb5c03543538ac2 0x3f607e835280d7)) (q (w 0xb5e11382670a1d 0xf2428c8353809e 0x13a1abc56109c6 0x1584027c55f029a) (w 0x89430a81da829b 0xf2428c835f83c2 0xd5c022814d075a 0xd520a6c52b0ac2))) (q (q (w 0x14ac2b0804f0676 0x9a401082f0809f 0x12dc02783948677 0x1272027c301029a) (w 0xd4a00ac0fd002a 0xe4411784830096 0x542af855909c6 0x3f424e83c90a32)) (q (w 0xe542b18561009e 0x5362d582f6802b 0x102423584a30ab1 0xc40a680910192) (w 0xe5424e807b0216 0x182417b4091896e 0x536284855f05ba 0x10c40a686bb0905)))))) (q (q (q (q (q (w 0x2442ac84a308d6 0x541ca807b03f2 0xc0425b804f0216 0x12740ce80fd093a) (w 0x15841a6801581fa 0xc00e80ae809f 0x86c193401d83c6 0xacc0a040038006)) (q (w 0x5440b6816b0376 0x18ac0564091844e 0x76c0cc8156815f 0x5b205bc0b70d2e) (w 0x57207ec1510392 0x5360d183790326 0x7720aec0a30ab9 0xac0ab416b829e))) (q (q (w 0x7140e083750ade 0x784112824701c2 0x83c0a781ec82af 0x52c0ec41938076) (w 0x38610480e08333 0x4e4149815d0045 0x8320cec1e1044a 0x1e0038011001a)) (q (w 0x3c002800b0419 0x78c149831c800b 0x65a005c139017e 0x361a8834f0616) (w 0x341968323000d 0x104106400f8bfa 0x6340b74011806e 0x51c16f40378312)))) (q (q (q (w 0x794344404183ba 0x136c020816e817f 0x55c0cc82048083 0x174c0034147844a) (w 0x2b20abc2b10156 0x4bc02681e50bb6 0x6261e28288815b 0x1340ae80b10081)) (q (w 0x95c212404183c2 0x83c026821b0272 0x16342da83368333 0x99c113804d0c4a) (w 0x440bf80fc8347 0x7740ec80a3045a 0xd8a008c15103ca 0x28e0e4839f02a2))) (q (q (w 0xfc4039826d000d 0x1140c04073873e 0xa94039403b8076 0x7141f8839f0392) (w 0x3f60fd85de80e7 0x2c4026865d0551 0xf2424a417f83ca 0x62431a828c8303)) (q (w 0x70600d804f05f6 0x17a20e4c2fb009d 0x15140e041ed8862 0x10742dc829e8383) (w 0x1429b8071005a 0x8261e48522840b 0x61204ec3c50139 0xca40e441858116))))) (q (q (q (q (w 0xabc003421b8382 0x8b60e083390666 0x174415a85470301 0xccc0038315045a) (w 0x60600281c10672 0x20c04585b704a5 0xccc2d88006845b 0x62212bc1c10672)) (q (w 0x9b600281a302fe 0x9b41e483c50b4d 0x134325426d85ce 0xccc0038289841e) (w 0xa32149c1c10672 0x964167827704ce 0x1c1368293041e 0x9b60e083390666))) (q (q (w 0x82610486170a3d 0xa4e0a2835908c9 0x90214fc1450bc1 0x6cc10b847f0bba) (w 0x274184822d04ae 0x5a40c480b105e2 0xabc12c82090652 0x70419c8333000e)) (q (w 0x9241d9820c8367 0x8b612c826f0cea 0x6cc29684d70a61 0xccc003822d0412) (w 0x12ca0d9c1c10672 0xf142b3424983f6 0xbc404e829f04af 0x1c15781890162)))) (q (q (q (w 0x8240e083390666 0xa7e133854e813b 0x9640d982cf013a 0xccc00382af0492) (w 0x27610481c10672 0x1224218830908b9 0x125c0fd81810486 0x606136809d0952)) (q (w 0x964167829f0519 0x70419c8333000e 0x276136809d0302 0xccc003822d0a3d) (w 0x148a0c0c1c10672 0xe4c1fe857507a6 0xccc003809d0302 0x60600281c10672))) (q (q (w 0x1c11684d704ad 0x6ce0e083390666 0x6cc10183c50971 0x1c14b82af045a) (w 0x6ce0e083390666 0x6cc1c983fd0311 0x1c04e826d0302 0x140e083390666)) (q (w 0x178403884888303 0x12542d5849f0c2a 0x9b41e283c90942 0x6040e083390952) (w 0x6241c9828c8313 0xccc0038181013a 0x27600281c10672 0x65406980590655))))))) (q (q (q (q (q (q (w 0xb4413c826905d2 0x964157810f0092 0xce41998007067a 0x83202cc0f70382) (w 0x23417882790042 0x122416882050b72 0x41c07f825908f2 0xcf404e80590916)) (q (w 0x70419c8333000e 0x1a82010c21b072a 0x1141518275056a 0x16ac13d82770542) (w 0x166002825904ce 0x8400a409d844e 0x84200ac1c10652 0x15aa010c07b03f2))) (q (q (w 0x12f2083c57306de 0x14dc01682650ba2 0x161c087c0050b5e 0x161418484bb060e) (w 0x5840cd82a48303 0x77c0ed814b02c6 0x151c347854282c3 0x133432183cf0a42)) (q (w 0x12ec18381810d72 0x14820b1c5850612 0x174429e80770422 0x81401684bd05e2) (w 0xda408485870a6e 0xb542c34181800a 0x2ec19e85ab0313 0x190c0c084cd05e6)))) (q (q (q (w 0xc240fd84bb02c6 0x76a0b1c3070b0a 0x13a0c0c0050456 0x8320b1c1630036) (w 0x1342ed84c10d0a 0x1a5c02284e6832b 0x6ce00281510122 0x15cc29085070641)) (q (w 0xc1c32183cb079e 0x15842c283090976 0x47411141c1800a 0xc2411084ba823b) (w 0x15ca0efc5610b0a 0x12f404e820987a6 0x148410dc537005a 0x58c29981df06be))) (q (q (w 0x15842c283090976 0x77e00281c10b0e 0x1614184810f0975 0x161c0ef83070ac2) (w 0x188c24341df8382 0x514129815f0676 0xdf42dc82590722 0x81401684bd0ad6)) (q (w 0x16041a285370c86 0x161418484bb060e 0x129c0ef810f000a 0x7042c383090976) (w 0x6c18385610b0a 0x70626b856a82bf 0xc0c25e41df8406 0x16aa110c64d05de))))) (q (q (q (q (w 0xf4c2b9867f014a 0xc2425d831f0a42 0x57c18385610b0a 0x57e00d81630a66) (w 0x15ac1c883650539 0x58e2c2820300f6 0x16042b084a70976 0x2f40dd81808447)) (q (w 0x16208ec1e1023a 0x15141138539066a 0x163404e800680b3 0x161c1048005005a) (w 0xbaa04ec223079e 0x6ee2c3850d040a 0x151c28983cb0ba2 0x14840f081b30ae6))) (q (q (w 0x59204ec223013a 0x1ec2c2820306ca 0x5962b084a70976 0x6ce0fa82010809) (w 0x14dc0168315000d 0x161c087c005021e 0x7d60b2809d079e 0x7841f88073028d)) (q (w 0x1c42164073800a 0xa3a0a3c2870cd2 0x11412e829104c2 0x214359404580e2) (w 0x11429e85430442 0x4740398193028e 0x2740b281f50a42 0x183410d858680e7)))) (q (q (q (w 0x4540af858503f6 0x15840398533094e 0x58c2534085800a 0xf2c0dd409d8b02) (w 0x5f427082d70ae6 0x144c23985d1086a 0x7ec1c885470d22 0x12ec04285850a42)) (q (w 0x14cc0af8581013a 0x129c2b0856b00e6 0x82c0b04085800a 0x16141fc853909ba) (w 0x2f402c82ef0c9a 0x1adc10984cd0a42 0x158404281150b0e 0x1ec039853303f2))) (q (q (w 0x24c0b84059894e 0x19c02980c9012a 0x10141cd84210362 0x3bc0c881ef0306) (w 0x102420185f101d6 0x13740dc84230862 0x1ec02c83df0b0a 0x15042bd815f03f2)) (q (w 0x15840398533022a 0x14e04283ad094e 0x13342a3868f0285 0x7ec30682190a42) (w 0x11408785870b0a 0x57c04280530976 0x15840398533022a 0x118c2c24045894e)))))) (q (q (q (q (q (w 0x11425d80538ad6 0x4141a340598b02 0xc6429c8149099a 0x1f42a2835b0ba2) (w 0x10ac2b9845300ee 0x57c2f583cb08da 0x6d406040678ad6 0x14f42dc825905a2)) (q (w 0xbac0388007067a 0x814016853705e2 0x6cc20580670b0e 0x112c22d8487029a) (w 0x6b426b84150826 0xdf40a285850722 0x129c2bd80590ad6 0x142c080450ac2))) (q (q (w 0x80c2e581d2805b 0x12ec2b581450b0a 0x11602284a702be 0x151c30d80710419) (w 0x1c405d40598d1e 0xf2c2b985ab0c36 0x994359854280cf 0x193411084ad00e2)) (q (w 0x1ce2a3814705de 0xb5203ec6b90b09 0x1c412e82c7053e 0xf3c29080730a7a) (w 0x114087858700ce 0x16c0e7402d805a 0x8c2022c20300f6 0x1414d405b800a)))) (q (q (q (w 0x216002841c80cf 0x42020c0050081 0x141264011800a 0x24600280908127) (w 0x5fa04ac00509b5 0xcc0804005800a 0x11604c80448067 0x98a016c01b0059)) (q (w 0x64052409981fe 0x70c261806f01b6 0xaec1608487026a 0x117c1064019809a) (w 0xe605581230072 0xebc18c839d00c9 0x36c225845b068e 0x15ac04583910532))) (q (q (w 0xc0838687041a 0x2642c38019009a 0x642c984cd01fe 0x14cc0af859f009a) (w 0x77c2c08203005a 0x1332001c5810976 0x6401c85870132 0x14cc2c0859f0346)) (q (w 0x160200cc02d0cea 0x1614001801903be 0x1a42001c5610976 0xe442c580198b3a) (w 0x161c21d8585099a 0x16040af856b0796 0xe62b9802d03f2 0x1482032c339036d))))) (q (q (q (q (w 0x12ec0018039000a 0x14c2c04005805a 0x7da002c4bb000a 0x161c35b84cd0a72) (w 0x13411381a30b6a 0x15aa01cc267005a 0xc00280390d52 0xe2c084bb0ac2)) (q (w 0xa002c1e3054d 0x17403540038036 0x2fc04a813f037e 0x56201cc0b103ca) (w 0x62402080e10b5e 0x83c0e2804d02da 0xb400180c70b5a 0xf4c29040418a66))) (q (q (w 0x150a02ec57300a7 0x2c400e865d016e 0x14cc016805d03c6 0x6fc1dd40418082) (w 0x52c0c0819b072e 0x2ac10781e505b6 0x10c40d0405d8562 0x15ac17e8499088a)) (q (w 0xb4063857b05ce 0x17425d81f90222 0x148427b860b097a 0x133405582b107a6) (w 0xb4001858706d2 0x17625d81f90ae6 0x2d416786190a85 0x83c19e824f02ae)))) (q (q (q (w 0xe425e406b809a 0xb6c03285d30052 0x1ac1e985210162 0x15cc0168003009a) (w 0x1584020805d046e 0x87404b84428053 0x11740fe843105fa 0x57c173856b0b0a)) (q (w 0x7e401680c70af6 0x10ec26684bb0222 0xb4020805d0052 0x185c16240298ac2) (w 0x189c01680290073 0x6c001802904ce 0xc09681948007 0xb406385ad005a))) (q (q (w 0x19042b540298a66 0x24a02ec5850083 0xbb4029406587e2 0x14a035c02d0006) (w 0xb40018533063e 0x1604035805d0ae6 0x16d42fd40538ae6 0x7a40438081010a)) (q (w 0xb400181190156 0xb1c130830c80d7 0x148402c800280df 0x2c40398587079e) (w 0xc2c383cf0a42 0xc029810f005a 0x11ec0cb40538036 0x1ac266807d0ac2)))))))) (q (q (q (q (q (q (q (w 0xa413e8587046e 0x89c02681a30c2e 0xa60298267005a 0xc09680050589) (w 0xabc25e4005805a 0xc002858d0c4a 0xe0298267005a 0x1602002c6410b09)) (q (w 0xc299802900ba 0xb401c80528007 0xe02980030506 0x1a32003c30f000d) (w 0xb612a80298096 0x92a01cc01b0abd 0x107c2a9404b8006 0xcbc09340538006))) (q (q (w 0x176001867280b3 0x12c253406b8a42 0x78401d80908097 0x1dc0e884868077) (w 0xc5c09d856b06fa 0x1604253800f0262 0x15841f9806b0ae6 0x1ce29980530096)) (q (w 0x96413b816903c1 0x1f634a862f03b6 0x30c03e83f307d1 0x65c09481330592) (w 0xfcc20c800f0262 0xd74001804b0ac2 0x1484299822500e6 0x13a2039c05300ba)))) (q (q (q (w 0xe441d2407d832e 0x7ec098856b00ee 0x1cc02985810b0a 0x54a039c04b0ac2) (w 0x166c1fa80dd0c5a 0x1cc078804b0ac2 0x1a4c13e40818a66 0x1484022803101ce)) (q (w 0xb842d0404581f2 0x91c112819b056e 0x5cc0c6804503c2 0xedc12c838b031e) (w 0x12ec2c28081099a 0x7141df863d08ae 0x12c2b083f505b2 0xc039820f0a66))) (q (q (w 0x5440b34045894e 0x6341ea852103c2 0x16841a0828b0716 0x11403381bd02a6) (w 0x20410781c50c7a 0xc2a9807307ea 0x116299804b0ac2 0x10cc00682b902a5)) (q (w 0xc4243811b0276 0x10a41d480c90066 0x3e4022814503a6 0x115c2b584bb00f6) (w 0x12c2b083f50b0a 0x14cc04084cd0136 0x1cc25380030aa6 0x115411f83bc801b))))) (q (q (q (q (w 0x8e42b98427033e 0xdfc10781450946 0xc4424940338416 0xa61078028808b) (w 0xe8c10380330595 0x1ec00681f9034a 0x129c2b582d90976 0x1584039805307de)) (q (w 0xdfc31740338096 0x324018827f0be6 0xb2425184290752 0x964332809b0052) (w 0xcc434a84cd027a 0x3c01981530b42 0xb642b5805307de 0x69403d804b0ac2))) (q (q (w 0x1cc00185530976 0xa6253800d046e 0x1814107815b03ad 0x150c197825903d6) (w 0x1a3c24683250166 0x178c290820b081a 0xb640fd82370426 0x72c08f858700e6)) (q (w 0x15840148585001a 0x99433240318096 0x121c1888059006a 0x129c0e580310226) (w 0x158416c8029001a 0x762018c0730096 0x94302820f02b6 0x17c132852100b6)))) (q (q (q (w 0x1a5412c866507aa 0xb640188311008a 0xc2a9804b0ac2 0xa4006823700e6) (w 0x199434a8044801b 0x1dc029804b0ac2 0x360398029001a 0x166406d808b0141)) (q (w 0xb042c840298246 0x12ec2438309053a 0x3407b812d026a 0xaec03484868063) (w 0x171c1a385d500a2 0x11cc23883ab089a 0x9c18480ff053a 0x1dc04480c50976))) (q (q (w 0x36c05780d90d0a 0x13341c8831b0062 0x154c00680290ad6 0x14cc2c0804d0006) (w 0x9e006859f0b0a 0xee2018c1c500c9 0x7141cf83fb006e 0xb8c182403387e2)) (q (w 0xbc07480d70586 0xf8c0ac80090056 0x62c1dc8247044a 0xaac0a08177006e) (w 0xc14484bd0066 0x195c026816f02da 0x3841f8820f038a 0xa4029800d0062)))))) (q (q (q (q (q (w 0x342cf8027009a 0x7042c040098a66 0x9aa004c0090b0a 0x1aac0ff40278006) (w 0x154c0048053004e 0x8a004c5330006 0x78c0ae82250bb6 0x4b4029805d0a42)) (q (w 0x342c282030976 0x612004c0090a66 0x9e03180238106 0x1a3c04483a101a5) (w 0x732014c1190152 0x6ac353402b8152 0x12ec08881f90056 0x14c00680290ad6))) (q (q (w 0xc6c266806b0012 0xbe2c080030aa6 0xafc14280df05fd 0xaf41a3821507fe) (w 0x10d4226821d03e6 0x69c239846708e2 0x62018c309053a 0x6bc33f8241060e)) (q (w 0x4ac06b848709a2 0x150401884bb0112 0xac266802f0af6 0x1340f280af01ee) (w 0x1ac2c2839103f6 0x1604006800900a6 0x242b580050ad6 0x5ac01140058b02)))) (q (q (q (w 0xaac268801981ae 0x13400881e5041e 0x14029806b0006 0x9c0364011801a) (w 0x9e054812101a6 0xae0fc81450b99 0xfc324844f042d 0xbe16e867f04ba)) (q (w 0x15423983ab01d9 0xc60798061021a 0x83401884d100e9 0x400f809f005e) (w 0xac03b807900fe 0x25c1a3843f0502 0x9c266831b0afe 0x121c0cf804905ba))) (q (q (w 0x112c36286590482 0x7f422e84310822 0x12ec08881f90612 0x154c1a1857b0a82) (w 0x2400683ad0006 0x142c2856b0022 0x1b1c008400180d6 0x7e004858503f6)) (q (w 0xb7402b84d101a5 0x121c0cf812b0092 0x7c21881170482 0x22401484cd0212) (w 0x442c2800103f6 0x140358009001a 0x161f9800e8003 0x260f2804d0031))))) (q (q (q (q (w 0xc1c1a486030479 0x1344333867f0d2a 0xf342c385850012 0x3dc09b81f9090e) (w 0x2c057856b0a66 0x16040f280030aa6 0x158405684bb009a 0x26006806b0002)) (q (w 0x502005c3f50331 0x53c12281d7046a 0x35c00585970046 0x197c03581e5002e) (w 0x42b0800d009a 0x1a62005c009041e 0xfbc04a816b037e 0x79400180e30016))) (q (q (w 0xb64186820f00d6 0x42b0800d0012 0x2c12e84d08017 0x24026820f0cbe) (w 0x42b0800d00d6 0xb4c34a86768013 0x2e243813707de 0x16142c081df0011)) (q (w 0x10429940118976 0x5c0978004802f 0x442c2858100a6 0x3400085610012) (w 0x54c1d183e48023 0x14c16c83ef0696 0x5e00085610022 0x34411c820b03b5)))) (q (q (q (w 0x3ec0a2866500ee 0x1a5405c84d103f2 0x6a40358003002e 0x133400481390a66) (w 0x15840298011024a 0x15ac00684bb0002 0x14c00883ef001e 0x3400580010ac2)) (q (w 0x42b080530022 0x15f4053863e8007 0x441f78003025e 0x34000856100a6) (w 0x4dc02380ae8003 0x9dc01282708007 0x145c00a85248013 0x15dc00a854c8017))) (q (q (w 0x162400a8554801b 0x132400a84ce801f 0x14d400a85288023 0x152400a8564802f) (w 0x7e34b803a8033 0x9623d81970c0d 0x9e2b680150a95 0x160a014c1f10aad)) (q (w 0x2015c551002a 0x39403e402f85f6 0xce00a81e68063 0x158c000801b0a15) (w 0x5425a4035805e 0x54400f4037897e 0xf0c000401f83c2 0xfe1e280008077))))))) (q (q (q (q (q (q (w 0x155a020c3c90001 0x104005801f062e 0x7e00080170002 0xec00f803f0019) (w 0x7e00082f90002 0x201fc20b04e5 0x5e4013404585f2 0xcc18882e5082e)) (q (w 0xbc000803b006e 0x11401a801f03f6 0x124a023c07b00ee 0xc442ab86650476) (w 0xec01b80330056 0x1140178001008e 0xbc027807b00ee 0xb2c1858006808f))) (q (q (w 0x1202003c20f0926 0xddc11786b5005a 0x6c0fd80010722 0xd4016c227004e) (w 0x6400d8551003e 0x114000803b005e 0xcc4003804b8ae2 0x6400d85570022)) (q (w 0x11401d8001005e 0x2412c823a80a3 0xb6416580070146 0x12c003c01b041e) (w 0x155c02880210016 0x11401d80190036 0x7c0858001005e 0x1c01685508013)))) (q (q (q (w 0x132408182110016 0x155c00081fb0062 0x400d85710036 0xec00c8009006e) (w 0xbc00f8045008e 0xa2003c0350002 0xcc33d40098466 0x400883430012)) (q (w 0x26000803b0056 0x5142b8803f0bb1 0x5ec0fd8103004e 0xac1a180290066) (w 0x1c01a80090002 0x190401340098076 0x118c01340118002 0x5c0028133096a))) (q (q (w 0xd401480330022 0xd0c000803b000e 0xbe400081c90012 0x5412840058002) (w 0x1600280010936 0x14003c3c70001 0x260fd8298800b 0x87c0658613038d)) (q (w 0x185c05781dd0aa2 0x460a881e5009a 0x153200cc36d000a 0x6400fc55b0036) (w 0xdc430b854a8033 0x41bb83ad000a 0x19fa00cc67b0032 0x1bc14a8155095a))))) (q (q (q (q (w 0x541378545059a 0x64002804d0002 0x66002836d0512 0x7c00c80390aa1) (w 0x152c02680248033 0xeb41b680050b86 0x7e00c800106ee 0x400c83770acd)) (q (w 0x28c3574019803e 0x15442a6867b0002 0x542fb401f8036 0x7e00f804e8043) (w 0xc25a84b10901 0x95433d817503ca 0x240fd84310d6a 0x152c2aa80050722))) (q (q (w 0x67407a4003809e 0xec2ab80030a52 0x7c00c8005009e 0x140a882da8007) (w 0x400a800d0c1e 0x12001c0030076 0xf1c001400d8c2e 0x4c26440038002)) (q (w 0x8a42d540138a2e 0x7b2009c0130c2e 0x544008816d0012 0x424013800b03ca) (w 0x40fd80130d72 0x260028227009a 0x9bc12f825d0529 0x1554113804d04ce)))) (q (q (q (w 0xd7400180050012 0x41ae800305ea 0xd7417a80028013 0xf2400440038002) (w 0x342ab40098002 0xc0058017062e 0xec00480010082 0x2600085710007)) (q (w 0x2400080030041 0x400a860e8007 0x19fc35980848013 0x18d419f84ad0606) (w 0x1a3c046808e8017 0x13dc19d864d03aa 0x2c4063811901a6 0xbc4326800a801b))) (q (q (w 0x400a80050162 0x541d880228017 0x4600280b10002 0x34002400b8016) (w 0xaa005c0090016 0x3c0138463019e 0x400a82e70006 0x542b2800b006e)) (q (w 0x4401d800105ce 0x2da005c01b0012 0x14021820d0cea 0x7432e82ad0006) (w 0x2c400581e303aa 0x1554004c009000a 0x36004854a8017 0x152a007c0090cf5)))))) (q (q (q (w 0x45c218846b08ca 0x2c0fd80090006 0x97401e80708023 0x22402480d3043e) (w 0x1400884810256 0x4600484b5001e 0x4b40f180cd01a9 0x14294800f0112)) (q (w 0x13c0048011096a 0x7ec14980028023 0x2c0ba82550a96 0xd0c0c38529096a) (w 0x24002800f0022 0x152c0a280fc801f 0x2c00480030612 0xc4c2404011801e))) (q (q (w 0x3f41f786c5060e 0x51424c86a50862 0x400185510a96 0x13c005800f0406) (w 0x1600280090022 0x8dc002825b0a95 0x1a92002c0090006 0x46004800102f6)) (q (w 0x1400884d70a95 0x3c10180090006 0x1600083c70016 0x4002837b0019) (w 0x1ca80070006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2506352 : (runProg 5 (evenMask 217) (s2506352,get4 s2506352 0) p2506352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1518,Z3331,(R (R u1 Z18 1) u5 5)⟩,⟨Z486,(R u37 Z1875 37),Z3908,Z486⟩,⟨Z782,(R u101 Z2304 101),Z4027,Z782⟩,⟨(R u21 Z1078 21),Z2680,(R Z4162 u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1584,Z3545,(R u65 Z116 65)⟩,⟨Z539,(R u101 Z1932 101),Z3933,Z539⟩,⟨Z808,Z2409,(R Z4062 u124 124),Z808⟩,⟨Z1187,Z2838,Z1187,Z1187⟩⟩,⟨⟨Z181,(R (R Z1632 u28 28) u64 64),Z3696,Z181⟩,⟨Z559,Z2031,Z3962,Z559⟩,⟨(R u85 (R u65 Z862 65) 85),Z2434,(R Z4097 u124 124),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1223,Z2911,Z1223,Z1223⟩⟩,⟨⟨Z318,(R u100 Z1796 100),Z3854,Z318⟩,⟨Z622,(R u122 (R u106 Z2160 106) 122),Z3999,Z622⟩,⟨Z1020,(R (R Z2641 u113 113) u123 123),(R Z4138 u124 124),Z1020⟩,⟨Z1425,(R (R Z3235 u61 61) u64 64),Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1551 u90 90) u126 126),Z3433,(R u65 Z25 65)⟩,⟨(R u106 Z498 106),(R u101 Z1890 101),Z3918,(R u106 Z498 106)⟩,⟨Z787,Z2345,(R Z4037 u90 90),Z787⟩,⟨(R u85 Z1106 85),(R u37 (R u21 Z2710 21) 37),(R Z4167 u126 126),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1589,Z3569,(R u65 Z126 65)⟩,⟨Z544,Z1957,(R Z3938 u126 126),Z544⟩,⟨Z813,Z2414,Z4069,Z813⟩,⟨Z1199,Z2856,Z1199,Z1199⟩⟩,⟨⟨(R u100 Z185 100),Z1655,Z3756,(R u100 Z185 100)⟩,⟨(R Z586 u28 28),(R u100 Z2044 100),Z3971,(R Z586 u28 28)⟩,⟨(R (R Z934 u90 90) u114 114),Z2477,Z4124,(R (R Z934 u90 90) u114 114)⟩,⟨Z1228,(R u59 (R u57 Z3003 57) 59),Z1228,Z1228⟩⟩,⟨⟨Z401,(R u100 Z1800 100),Z3874,Z401⟩,⟨(R Z665 u69 69),Z2214,Z4004,(R Z665 u69 69)⟩,⟨Z1038,(R Z2645 u123 123),(R Z4144 u114 114),Z1038⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z3260 u123 123) u125 125),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1559,Z3462,(R u65 Z32 65)⟩,⟨Z512,(R u101 Z1895 101),Z3922,Z512⟩,⟨Z793,(R u106 Z2368 106),(R (R Z4047 u90 90) u124 124),Z793⟩,⟨(R u21 Z1131 21),Z2764,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1597,Z3615,Z141⟩,⟨Z548,(R u101 Z1995 101),(R Z3944 u90 90),Z548⟩,⟨Z818,Z2418,Z4075,Z818⟩,⟨Z1205,(R Z2881 u64 64),Z1205,Z1205⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1692 65) 101),Z3776,Z247⟩,⟨Z603,(R u100 Z2050 100),Z3982,Z603⟩,⟨Z971,(R Z2486 u108 108),Z4129,Z971⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u59 (R u57 Z3013 57) 59),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z1817,Z3878,(R u65 Z434 65)⟩,⟨Z724,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z4012 u124 124),Z724⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2649,Z4150,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1501,Z3299,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1563,Z3521,(R u65 Z66 65)⟩,⟨Z518,(R u101 (R Z1904 u69 69) 101),Z3927,Z518⟩,⟨Z804,Z2382,Z4056,Z804⟩,⟨(R u85 Z1166 85),(R (R Z2801 u114 114) u126 126),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1627 u28 28),Z3635,(R u100 Z176 100)⟩,⟨Z555,(R u101 Z1999 101),Z3954,Z555⟩,⟨Z822,Z2425,Z4086,Z822⟩,⟨Z1217,Z2907,Z1217,Z1217⟩⟩,⟨⟨Z286,(R u106 (R u100 Z1749 100) 106),Z3823,Z286⟩,⟨(R Z616 u108 108),(R u100 Z2054 100),Z3988,(R Z616 u108 108)⟩,⟨Z988,(R (R Z2565 u49 49) u58 58),(R Z4133 u114 114),Z988⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z465,(R (R u100 Z1866 100) u108 108),Z3895,Z465⟩,⟨Z778,(R u44 Z2233 44),Z4018,Z778⟩,⟨(R u85 Z1065 85),Z2660,Z4155,(R u85 Z1065 85)⟩,⟨Z1512,(R (R Z3313 u124 124) u126 126),Z1512,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1519,Z3337,(R u65 Z19 65)⟩,⟨(R u106 Z489 106),(R u37 Z1879 37),Z3909,(R u106 Z489 106)⟩,⟨Z783,(R u101 Z2317 101),(R Z4031 u124 124),Z783⟩,⟨(R u21 Z1079 21),(R u100 Z2683 100),Z4164,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1585,Z3564,(R u65 Z117 65)⟩,⟨Z541,(R u101 Z1933 101),Z3935,Z541⟩,⟨Z809,Z2411,(R Z4063 u126 126),Z809⟩,⟨Z1189,Z2840,Z1189,Z1189⟩⟩,⟨⟨(R u100 Z182 100),Z1642,Z3725,(R u100 Z182 100)⟩,⟨Z560,(R Z2034 u36 36),(R Z3964 u90 90),Z560⟩,⟨(R u85 (R u65 Z868 65) 85),Z2435,(R Z4098 u124 124),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1225,(R u59 (R u57 Z3000 57) 59),Z1225,Z1225⟩⟩,⟨⟨Z331,(R u100 Z1797 100),Z3861,Z331⟩,⟨Z645,(R u106 Z2161 106),Z4000,Z645⟩,⟨Z1024,(R (R Z2642 u113 113) u123 123),(R Z4139 u126 126),Z1024⟩,⟨Z1426,Z3257,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1553,Z3437,(R u65 Z26 65)⟩,⟨(R u106 Z500 106),(R u101 Z1891 101),Z3919,(R u106 Z500 106)⟩,⟨Z789,(R u106 Z2356 106),(R Z4040 u90 90),Z789⟩,⟨(R u85 Z1107 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1591,Z3570,(R u65 Z128 65)⟩,⟨Z545,(R u101 Z1985 101),Z3939,Z545⟩,⟨Z814,Z2415,Z4070,Z814⟩,⟨Z1200,Z2858,Z1200,Z1200⟩⟩,⟨⟨(R u100 Z186 100),Z1657,Z3759,(R u100 Z186 100)⟩,⟨Z592,Z2045,Z3972,Z592⟩,⟨Z967,(R Z2482 u108 108),(R Z4125 u114 114),Z967⟩,⟨Z1231,(R u59 (R u57 Z3010 57) 59),Z1231,Z1231⟩⟩,⟨⟨Z402,(R u100 Z1801 100),Z3875,Z402⟩,⟨Z694,(R (R (R Z2217 u105 105) u108 108) u123 123),Z4008,Z694⟩,⟨Z1039,(R (R Z2646 u113 113) u123 123),(R (R Z4145 u114 114) u124 124),Z1039⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z3261 u125 125),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1560,Z3509,(R (R u65 Z34 65) u69 69)⟩,⟨Z513,(R u101 Z1896 101),(R Z3923 u90 90),Z513⟩,⟨Z794,Z2370,(R Z4049 u90 90),Z794⟩,⟨(R u21 Z1142 21),Z2768,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z158,Z1598,Z3616,Z158⟩,⟨Z550,(R u101 Z1996 101),Z3946,Z550⟩,⟨Z819,Z2420,(R Z4076 u124 124),Z819⟩,⟨Z1213,(R Z2885 u64 64),Z1213,Z1213⟩⟩,⟨⟨Z258,(R u101 (R u65 Z1698 65) 101),Z3778,Z258⟩,⟨(R Z613 u108 108),Z2051,(R Z3984 u90 90),(R Z613 u108 108)⟩,⟨Z982,(R Z2487 u108 108),(R Z4130 u124 124),Z982⟩,⟨(R (R Z1314 u28 28) u58 58),(R u59 (R u57 Z3014 57) 59),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z1845 100),Z3879,(R u65 Z443 65)⟩,⟨Z746,(R (R Z2221 u108 108) u123 123),(R Z4014 u126 126),Z746⟩,⟨(R u85 Z1060 85),Z2651,(R Z4151 u124 124),(R u85 Z1060 85)⟩,⟨Z1504,Z3300,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1579,Z3522,(R u65 Z69 65)⟩,⟨Z519,(R u37 Z1906 37),Z3930,Z519⟩,⟨Z805,Z2389,Z4058,Z805⟩,⟨(R u85 Z1167 85),(R (R Z2804 u114 114) u126 126),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1629 u28 28) u64 64),Z3668,(R u100 Z177 100)⟩,⟨Z556,Z2011,(R Z3958 u124 124),Z556⟩,⟨Z823,Z2426,(R Z4088 u114 114),Z823⟩,⟨Z1219,Z2908,Z1219,Z1219⟩⟩,⟨⟨Z288,(R u100 Z1751 100),Z3827,Z288⟩,⟨(R Z617 u108 108),(R u100 Z2055 100),Z3992,(R Z617 u108 108)⟩,⟨Z989,(R Z2567 u58 58),Z4134,Z989⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z471,(R (R u100 Z1868 100) u108 108),Z3896,Z471⟩,⟨Z779,(R u44 Z2242 44),Z4021,Z779⟩,⟨(R u85 Z1066 85),Z2662,(R Z4156 u124 124),(R u85 Z1066 85)⟩,⟨Z1513,Z3321,Z1513,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1529,Z3339,(R u65 Z22 65)⟩,⟨(R u106 Z492 106),(R u37 (R Z1888 u5 5) 37),Z3914,(R u106 Z492 106)⟩,⟨Z784,(R (R Z2325 u105 105) u125 125),Z4033,Z784⟩,⟨(R u21 Z1080 21),(R u100 Z2692 100),(R (R Z4165 u124 124) u126 126),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1586,Z3566,(R u65 Z118 65)⟩,⟨Z542,(R u101 Z1934 101),Z3936,Z542⟩,⟨Z810,Z2412,Z4064,Z810⟩,⟨Z1193,Z2849,Z1193,Z1193⟩⟩,⟨⟨(R u100 Z183 100),Z1653,Z3732,(R u100 Z183 100)⟩,⟨Z564,(R u100 Z2042 100),Z3965,Z564⟩,⟨Z898,(R u44 Z2446 44),(R Z4100 u126 126),Z898⟩,⟨Z1226,(R u59 (R u57 Z3001 57) 59),Z1226,Z1226⟩⟩,⟨⟨(R Z352 u69 69),(R u100 Z1798 100),Z3866,(R Z352 u69 69)⟩,⟨Z648,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R Z4002 u114 114),Z648⟩,⟨Z1036,(R Z2643 u113 113),Z4140,Z1036⟩,⟨Z1428,(R (R Z3258 u123 123) u125 125),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1556,Z3456,(R u65 Z27 65)⟩,⟨(R u106 Z503 106),(R u101 Z1892 101),Z3920,(R u106 Z503 106)⟩,⟨Z791,(R u106 Z2362 106),(R Z4041 u90 90),Z791⟩,⟨(R u85 Z1109 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1592,Z3610,(R u65 Z129 65)⟩,⟨Z546,(R u101 Z1986 101),Z3940,Z546⟩,⟨Z815,Z2416,(R Z4071 u114 114),Z815⟩,⟨Z1201,Z2859,Z1201,Z1201⟩⟩,⟨⟨(R u100 Z187 100),Z1658,Z3762,(R u100 Z187 100)⟩,⟨Z593,(R u100 Z2048 100),(R Z3978 u124 124),Z593⟩,⟨Z969,(R Z2483 u108 108),Z4126,Z969⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u59 (R u57 Z3011 57) 59),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z404,Z1808,Z3876,Z404⟩,⟨Z695,(R (R Z2218 u105 105) u108 108),Z4010,Z695⟩,⟨Z1040,Z2647,(R Z4147 u114 114),Z1040⟩,⟨(R (R Z1446 u90 90) u124 124),(R (R Z3263 u123 123) u125 125),(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1561,Z3510,(R u65 Z63 65)⟩,⟨Z515,(R u101 Z1898 101),Z3924,Z515⟩,⟨Z796,(R u106 Z2373 106),Z4052,Z796⟩,⟨(R u85 Z1158 85),Z2771,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1603,Z3619,(R u100 Z174 100)⟩,⟨Z551,(R u101 Z1997 101),Z3951,Z551⟩,⟨Z820,Z2421,Z4078,Z820⟩,⟨Z1214,Z2903,Z1214,Z1214⟩⟩,⟨⟨(R Z270 u5 5),Z1712,Z3780,(R Z270 u5 5)⟩,⟨(R Z614 u108 108),Z2052,Z3985,(R Z614 u108 108)⟩,⟨Z983,(R (R Z2562 u49 49) u58 58),(R Z4131 u126 126),Z983⟩,⟨Z1341,(R u59 (R u57 Z3015 57) 59),Z1341,Z1341⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u100 Z1857 100),Z3881,(R (R Z455 u89 89) u105 105)⟩,⟨Z751,(R u44 Z2229 44),Z4015,Z751⟩,⟨(R u85 Z1061 85),Z2652,(R Z4152 u126 126),(R u85 Z1061 85)⟩,⟨Z1507,Z3310,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1580,Z3524,(R u65 Z70 65)⟩,⟨Z520,(R u37 Z1908 37),Z3931,Z520⟩,⟨Z806,Z2391,Z4060,Z806⟩,⟨(R u85 Z1168 85),Z2806,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z178,(R Z1630 u64 64),Z3670,Z178⟩,⟨Z557,Z2019,(R Z3959 u126 126),Z557⟩,⟨Z824,Z2427,Z4090,Z824⟩,⟨Z1220,Z2909,Z1220,Z1220⟩⟩,⟨⟨Z289,(R u106 (R u100 Z1753 100) 106),Z3828,Z289⟩,⟨Z618,(R u100 Z2056 100),Z3997,Z618⟩,⟨(R Z1011 u28 28),Z2594,Z4136,(R Z1011 u28 28)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z3184 u58 58) u64 64),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z473,(R (R u100 Z1869 100) u108 108),Z3897,Z473⟩,⟨Z780,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z4024,Z780⟩,⟨(R u85 Z1069 85),Z2665,(R Z4157 u124 124),(R u85 Z1069 85)⟩,⟨Z1515,Z3322,Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1540,Z3380,(R u65 Z23 65)⟩,⟨Z496,(R u101 Z1889 101),(R Z3915 u124 124),Z496⟩,⟨Z786,Z2329,(R Z4034 u90 90),Z786⟩,⟨(R u85 Z1104 85),(R (R Z2695 u114 114) u124 124),(R Z4166 u124 124),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1588,Z3568,(R u65 Z125 65)⟩,⟨Z543,(R u101 Z1936 101),(R Z3937 u124 124),Z543⟩,⟨Z812,Z2413,Z4066,Z812⟩,⟨Z1197,Z2855,Z1197,Z1197⟩⟩,⟨⟨Z184,Z1654,Z3733,Z184⟩,⟨Z565,(R u100 Z2043 100),Z3968,Z565⟩,⟨Z921,(R Z2459 u64 64),Z4102,Z921⟩,⟨Z1227,(R u59 (R u57 Z3002 57) 59),Z1227,Z1227⟩⟩,⟨⟨Z365,(R u100 Z1799 100),Z3873,Z365⟩,⟨Z651,Z2170,Z4003,Z651⟩,⟨Z1037,(R (R Z2644 u113 113) u123 123),(R Z4141 u114 114),Z1037⟩,⟨Z1437,(R (R Z3259 u123 123) u125 125),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1557,Z3458,(R u65 Z31 65)⟩,⟨(R Z506 u90 90),(R u101 Z1894 101),Z3921,(R Z506 u90 90)⟩,⟨Z792,(R u106 Z2366 106),(R Z4043 u90 90),Z792⟩,⟨(R u85 Z1111 85),Z2753,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1596,Z3613,(R u65 Z130 65)⟩,⟨Z547,(R u101 Z1987 101),Z3942,Z547⟩,⟨Z816,Z2417,Z4072,Z816⟩,⟨Z1202,(R Z2880 u64 64),Z1202,Z1202⟩⟩,⟨⟨Z188,(R u37 (R u1 Z1666 1) 37),Z3763,Z188⟩,⟨Z599,(R u100 Z2049 100),Z3980,Z599⟩,⟨Z970,(R Z2484 u108 108),Z4128,Z970⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u59 (R u57 Z3012 57) 59),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z405,Z1811,Z3877,Z405⟩,⟨Z697,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z4011 u124 124),Z697⟩,⟨Z1041,Z2648,Z4149,Z1041⟩,⟨(R u21 Z1461 21),Z3298,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1562,Z3517,(R u65 Z65 65)⟩,⟨Z517,(R u101 Z1901 101),Z3925,Z517⟩,⟨Z797,(R Z2379 u126 126),Z4055,Z797⟩,⟨(R u85 Z1159 85),Z2795,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z175,Z1606,Z3620,Z175⟩,⟨Z554,(R u101 Z1998 101),Z3952,Z554⟩,⟨Z821,Z2424,Z4084,Z821⟩,⟨Z1215,Z2906,Z1215,Z1215⟩⟩,⟨⟨Z284,(R (R Z1734 u36 36) u42 42),Z3783,Z284⟩,⟨(R Z615 u108 108),Z2053,Z3986,(R Z615 u108 108)⟩,⟨Z985,(R (R Z2563 u49 49) u58 58),Z4132,Z985⟩,⟨(R Z1388 u89 89),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨Z459,(R (R u100 Z1865 100) u108 108),Z3886,Z459⟩,⟨Z777,(R u44 Z2230 44),Z4016,Z777⟩,⟨(R u85 Z1062 85),Z2658,Z4153,(R u85 Z1062 85)⟩,⟨Z1511,(R (R Z3312 u124 124) u126 126),Z1511,Z1511⟩⟩⟩,⟨⟨⟨Z88,Z1583,Z3525,Z88⟩,⟨Z530,(R u37 Z1909 37),(R Z3932 u114 114),Z530⟩,⟨Z807,Z2392,Z4061,Z807⟩,⟨Z1182,Z2837,Z1182,Z1182⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1631 u28 28) u64 64),Z3689,(R u100 Z180 100)⟩,⟨Z558,Z2025,Z3960,Z558⟩,⟨Z827,Z2432,Z4096,Z827⟩,⟨Z1221,Z2910,Z1221,Z1221⟩⟩,⟨⟨Z293,(R u106 Z1756 106),Z3830,Z293⟩,⟨Z621,Z2057,Z3998,Z621⟩,⟨(R Z1015 u28 28),Z2630,Z4137,(R Z1015 u28 28)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3211,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z476,(R (R u100 Z1870 100) u108 108),Z3903,Z476⟩,⟨Z781,(R (R Z2299 u41 41) u61 61),Z4025,Z781⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2679 100),Z4161,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1516,Z3328,Z1516,Z1516⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2506352 ok2506352)
