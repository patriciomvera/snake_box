import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490067) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 12214632502) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588751548590) (lf 140202833862875)) (node (node (lf 42333143965709) (lf 3490133) (lf 42333143965709) (lf 42333143965709)) (node (lf 26940786663461) (lf 17046683748) (lf 26940786663461) (lf 26940786663461)) (lf 1794255) (lf 843877)) (node (node (lf 99516339626117) (lf 9664225296) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833321) (lf 14698586323) (lf 958515)) (node (node (lf 10404369013426366930962) (lf 11274616867) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026781) (lf 14967087323) (lf 17114833147))) (node (node (node (lf 2483200005) (lf 3522847) (lf 2483200005) (lf 2483200005)) (node (lf 88521223381137) (lf 139650862661696) (lf 88521223381137) (lf 88521223381137)) (lf 680003) (lf 9371954918371161129118)) (node (node (lf 113811198828687) (lf 3490145) (lf 113811198828687) (lf 113811198828687)) (lf 1417379) (lf 15906611405) (lf 68727060930605)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 121510330671253) (lf 2023635)) (node (node (lf 18143888236565) (lf 15033720928) (lf 18143888236565) (lf 18143888236565)) (lf 139100906021045) (lf 68725987057749) (lf 9445872513900345000124))) (node (node (node (lf 1543626759) (lf 3522869) (lf 1543626759) (lf 1543626759)) (node (lf 811043) (lf 16913031292) (lf 811043) (lf 811043)) (lf 12027736546106338197510) (lf 141302345490593)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 14966972559) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 92369446043676) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503578646) (lf 135804653068487) (lf 8389566517)) (node (node (lf 8117414155484147122316) (lf 105564391079976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244535) (lf 139103322218709) (lf 9445881521099197104318))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (node (lf 810742502000967812) (lf 15772336214) (lf 810742502000967812) (lf 810742502000967812)) (lf 14564335813) (lf 6778560549)) (node (node (lf 46732801122309) (lf 3506557) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 16174948557) (lf 141303419363565)) (node (node (lf 10330320810210796666888) (lf 92369580261406) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148088985) (lf 5973385241) (lf 7986667575)) (node (node (lf 8191075032088930599054) (lf 13087703092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405471) (lf 53332690034775) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 138550679928886) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047702576) (lf 123710025162911)) (node (node (lf 112710479126669) (lf 3490135) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 138553901154406) (lf 3288670245) (lf 3288670245)) (lf 1053962173398220994) (lf 827433)) (node (node (lf 6641530511650192507012) (lf 123154966773776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607889) (lf 14698569875) (lf 1007699)) (node (node (lf 102814874558611) (lf 12214255651) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 14967070931) (lf 17114816699))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938193) (lf 14362894422) (lf 123705863938193) (lf 123705863938193)) (lf 1728707) (lf 53332690051105)) (node (node (lf 927837191354310790) (lf 3342691) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925295) (lf 5436465223) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 117657945423896) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 9003002018649834406036) (lf 2056371)) (node (node (lf 51129237020685) (lf 15436374118) (lf 51129237020685) (lf 51129237020685)) (lf 139101174472877) (lf 68725718556749) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 1859747) (lf 123159530176596) (lf 1859747) (lf 1859747)) (lf 15503909063) (lf 9445746397716005191888)) (node (node (lf 15944596496403) (lf 3391859) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 118208171532423) (lf 10469531676) (lf 118208171532423) (lf 118208171532423)) (lf 12819292311) (lf 9076798002144061571222) (lf 16980549845)) (node (node (lf 86441664369572614550798350) (lf 117659019165736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356211743) (lf 139103322218653) (lf 141304359002337))) (node (node (node (lf 11342520455) (lf 3195211) (lf 11342520455) (lf 11342520455)) (node (lf 56628540137479) (lf 15033204832) (lf 56628540137479) (lf 56628540137479)) (lf 114362498449544) (lf 6912794663)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 16175079633) (lf 141303419363505)) (node (node (lf 10330573015638421438472) (lf 10603749406) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 100067639099544) (lf 14564384981) (lf 16577781975)) (node (node (lf 1318945) (lf 12080414772) (lf 1318945) (lf 1318945)) (lf 140200686117047) (lf 69825498701911) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 116561118134336) (lf 88521357631641) (lf 88521357631641)) (lf 12953575585) (lf 140202699612375)) (node (node (lf 25840603766799) (lf 3244381) (lf 25840603766799) (lf 25840603766799)) (node (lf 11342766217) (lf 16912449643) (lf 11342766217) (lf 11342766217)) (lf 7315529805) (lf 909419)) (node (node (lf 17044108140563) (lf 139647641436176) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497287824) (lf 51133264076821) (lf 111830139851395718072385586)) (node (node (lf 120407194820755) (lf 1597475) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311917) (lf 16846119067) (lf 14020088513050675216444))) (node (node (node (lf 13221601413) (lf 3260715) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454609) (lf 1597540) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 12986944728738600517664)) (node (node (lf 7674638256168252850312) (lf 3359079) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 7449862223) (lf 1135037413930401964)) (node (node (lf 100615582834835) (lf 10201423896) (lf 100615582834835) (lf 100615582834835)) (lf 11363716799950764785684) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 88521223397525) (lf 16107044899) (lf 88521223397525) (lf 88521223397525)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 14093884496544365527102))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 55528894275589) (lf 15772319828) (lf 55528894275589) (lf 55528894275589)) (lf 118211393151111) (lf 9445746397715736690848)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 12396716473473078771788) (lf 9372022478413690945710)) (node (node (lf 7895918115861830975622) (lf 123155772080156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953510069) (lf 1777753) (lf 1040503)) (node (node (lf 122606352326811) (lf 11275165736) (lf 122606352326811) (lf 122606352326811)) (lf 69823350956063) (lf 139103053652125) (lf 141304358772929))) (node (node (node (lf 10268778629) (lf 3342667) (lf 10268778629) (lf 10268778629)) (node (lf 127004935774343) (lf 131956428636256) (lf 127004935774343) (lf 127004935774343)) (lf 647245) (lf 131407143297191)) (node (node (lf 117108525670547) (lf 83572547584016) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 1728595) (lf 1153054011731837104)) (node (node (lf 10268893321) (lf 123155906297886) (lf 10268893321) (lf 10268893321)) (lf 12819341499) (lf 14564384921) (lf 974937)) (node (node (lf 53328528793629) (lf 138550545711156) (lf 53328528793629) (lf 53328528793629)) (lf 105015911309471) (lf 69825498701855) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 9445602264933595480224) (lf 122609976598687)) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 792726454291169416) (lf 138554572243056) (lf 792726454291169416) (lf 792726454291169416)) (lf 15906513101) (lf 1958123)) (node (node (lf 30238650343447) (lf 10939990040) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 102762974726246480931749908) (lf 2007251)) (node (node (lf 981886983952629915) (lf 14228414548) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810909) (lf 53332555816989) (lf 141304224522429))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1335331) (lf 1597547) (lf 1335331) (lf 1335331)) (lf 14295801989) (lf 141302345490653)) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7315234853) (lf 14966972615) (lf 69826438094895)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (lf 9002857884217955877012) (lf 103367511405016791359471638) (lf 958549)) (node (node (lf 103914654638229) (lf 17046683683) (lf 103914654638229) (lf 103914654638229)) (lf 9298023808194401697948) (lf 139103053766869) (lf 140203773386943))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 14564253893) (lf 7315693667)) (node (node (lf 46730922074117) (lf 3375485) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 14027448465) (lf 7584210993)) (node (node (lf 1253401) (lf 138548935098396) (lf 1253401) (lf 1253401)) (lf 12953510041) (lf 53332287348761) (lf 8523800679)) (node (node (lf 122606218076311) (lf 139649252048936) (lf 122606218076311) (lf 122606218076311)) (lf 69823216672799) (lf 9298167940976811278492) (lf 141303419248833))) (node (node (node (lf 11342585993) (lf 3277139) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 876644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1679555) (lf 1108012517094375590)) (node (node (lf 117108525703317) (lf 92368640737296) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 6107619411) (lf 1153054011597390000)) (node (node (lf 7969714099905612644488) (lf 15771877406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845856923) (lf 15101272217) (lf 8389615707)) (node (node (lf 35736342749201) (lf 13087719478) (lf 35736342749201) (lf 35736342749201)) (lf 140200551833775) (lf 69825364418591) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 9371810785588751483038) (lf 123710025195679)) (node (node (lf 86321394720901) (lf 3539285) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751782949) (lf 15435915366) (lf 2751782949) (lf 2751782949)) (lf 1925327) (lf 925799)) (node (node (lf 117108525670533) (lf 13087408144) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607917) (lf 14295916691) (lf 1007735)) (node (node (lf 87421711769747) (lf 11275624488) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311931) (lf 14832853203) (lf 16980599003))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893785) (lf 14227767363) (lf 106113677893785) (lf 106113677893785)) (lf 811075) (lf 9371950412022486253726)) (node (node (lf 783713206245908614) (lf 3514795) (lf 783713206245908614) (lf 783713206245908614)) (lf 1532077) (lf 14832738445) (lf 68726792429613)) (node (node (lf 30238650327059) (lf 10201096216) (lf 30238650327059) (lf 30238650327059)) (lf 12550856883) (lf 134704470204565) (lf 2023603)) (node (node (lf 51129237069845) (lf 819235) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021021) (lf 53332555767837) (lf 9445872513899808129212))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (lf 14430101703) (lf 123709890961569)) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (lf 12684992653) (lf 16040714383) (lf 140203907735759)) (node (node (lf 118208171532435) (lf 98966515908636) (lf 118208171532435) (lf 118208171532435)) (lf 11437512780695877238806) (lf 122609976533143) (lf 7852564565)) (node (node (lf 8117414157133615890572) (lf 11274838056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356244511) (lf 123709890928797) (lf 9445881518900173848766))) (node (node (node (lf 9740061023700435124228) (lf 3227975) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (lf 14027366537) (lf 107598678076771388835266596)) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226767) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 10330573015638421454868) (lf 98966650126366) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12953395353) (lf 6510288921) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117051) (lf 69825498701915) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 139650191573046) (lf 53328528744465) (lf 53328528744465)) (lf 1441187619047702560) (lf 140202833862863)) (node (node (lf 112710479093893) (lf 3539287) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 139653412798566) (lf 3288670217) (lf 3288670217)) (lf 1679437) (lf 925737)) (node (node (lf 7822122132367603810436) (lf 9664495632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7084346957107568115856) (lf 1744981) (lf 1007667)) (node (node (lf 120407060603027) (lf 12215148598) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977629) (lf 16846151899) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454621) (lf 15033172035) (lf 123708011454621) (lf 123708011454621)) (lf 1859779) (lf 53332690018337)) (node (node (lf 82209907429036952849072140) (lf 3424613) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532067) (lf 6376005711) (lf 132507057627309)) (node (node (lf 47832446984199) (lf 123155503644696) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 85835946946058649289785356) (lf 1925155) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 68725718556701) (lf 14093884496544902529118))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 14227898452) (lf 1351717) (lf 1351717)) (lf 14430036103) (lf 8302034753247350751392)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 13087506460) (lf 118209782210711) (lf 118209782210711)) (lf 12282290327) (lf 9076770979996205891734) (lf 16980549813)) (node (node (lf 86441664369572614550765582) (lf 123156577386536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956087) (lf 139103053717709) (lf 141304359002305))) (node (node (node (lf 84122371432581) (lf 3244363) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118760544960648) (lf 61029808136231)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 15101206673) (lf 141303419347153)) (node (node (lf 10268893333) (lf 13087522846) (lf 10268893333) (lf 10268893333)) (lf 105565331456152) (lf 119311441764505) (lf 16577781943)) (node (node (lf 18144022470681) (lf 126455917625396) (lf 18144022470681) (lf 18144022470681)) (lf 106115691307167) (lf 53332690001951) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 88521357631633) (lf 117660629778496) (lf 88521357631633) (lf 88521357631633)) (lf 12953559201) (lf 122610245099679)) (node (node (lf 43432789811215) (lf 3277149) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653541) (lf 16913358972) (lf 11879653541) (lf 11879653541)) (lf 7315628109) (lf 876643)) (node (node (lf 30238247673875) (lf 85772107743256) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827363070096) (lf 102762974726248130400632900) (lf 2023669)) (node (node (lf 120409073901723) (lf 1335363) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311901) (lf 9224371956933029675162) (lf 14020088509751603462204))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 15435874371) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11953940561512599404548) (lf 12986944728738600452128)) (node (node (lf 7674638256168252833928) (lf 3178857) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 14027448519) (lf 1957999)) (node (node (lf 118207768879251) (lf 15771828248) (lf 118207768879251) (lf 118207768879251)) (lf 11363716796102272647188) (lf 103367511432038939215151174) (lf 2007157)) (node (node (lf 103914654638235) (lf 16107462768) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 123709890978005) (lf 14093884494345342271550))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 131955623329876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127008023044231) (lf 9445746396616225063072)) (node (node (lf 15944596496389) (lf 3449251) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 12396716465226540220432) (lf 1974385)) (node (node (lf 7896026205551489900690) (lf 10469802012) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12282405033) (lf 5973401685) (lf 974951)) (node (node (lf 88521357582479) (lf 15771959336) (lf 88521357582479) (lf 88521357582479)) (lf 69823216705591) (lf 9298167940976811344076) (lf 141304224686305))) (node (node (node (lf 11342520453) (lf 3178833) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (lf 745551) (lf 1108016365720846534)) (node (node (lf 117110136283283) (lf 86871082516496) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 88520954912905) (lf 10604019742) (lf 88520954912905) (lf 88520954912905)) (lf 12685107355) (lf 15101272277) (lf 7919796312)) (node (node (lf 18144022437905) (lf 139650057355316) (lf 18144022437905) (lf 18144022437905)) (lf 140200551866551) (lf 69825364451415) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3522845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954585) (lf 15772155968) (lf 123705863954585) (lf 123705863954585)) (lf 1597507) (lf 140202699579551)) (node (node (lf 113810124972175) (lf 3375457) (lf 113810124972175) (lf 113810124972175)) (node (lf 385069) (lf 139654083887216) (lf 385069) (lf 385069)) (lf 14832738501) (lf 1925347)) (node (node (lf 47830836387863) (lf 92369177608216) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 102762974726248130400518164) (lf 2007219)) (node (node (lf 981886983818403986) (lf 14362001443) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 68725718605909) (lf 139104127525053))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 16107044931) (lf 303139) (lf 303139)) (lf 117111747289221) (lf 123710025212065)) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 100615582834823) (lf 86871887822876) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 103367511432038939215052822) (lf 958517)) (node (node (lf 121506840682637) (lf 17046986878) (lf 121506840682637) (lf 121506840682637)) (lf 9298023808194401632412) (lf 121510733455517) (lf 9445881521099734106334))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 14362116182) (lf 99517413499013) (lf 99517413499013)) (lf 13356277897) (lf 6778806309)) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 132506252353743) (lf 7584194641)) (node (node (lf 48929945346069) (lf 139648446742556) (lf 48929945346069) (lf 48929945346069)) (lf 12282306713) (lf 5973401625) (lf 8523800663)) (node (node (lf 105014031999119) (lf 100067638165556) (lf 105014031999119) (lf 105014031999119)) (lf 69823216607263) (lf 9298154428528259072156) (lf 1157564759124345024))) (node (node (node (lf 11342651529) (lf 3375445) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 1925220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794253) (lf 1108016365720617126)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (lf 97318524493969) (lf 5839151123) (lf 974965)) (node (node (lf 1269787) (lf 131951999451166) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 6376104027) (lf 8389615675)) (node (node (lf 53328528793617) (lf 116560447045686) (lf 53328528793617) (lf 53328528793617)) (lf 140200551833759) (lf 69825364353055) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3195157) (lf 286739) (lf 286739)) (node (lf 35736342732817) (lf 15772074038) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 123710025162959)) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670247) (lf 15772467302) (lf 3288670247) (lf 3288670247)) (lf 1794243) (lf 843817)) (node (node (lf 117110136348821) (lf 116557896908816) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 14698602707) (lf 974931)) (node (node (lf 102815008792731) (lf 12080021539) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 16846135515) (lf 16980598971))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938201) (lf 14228676692) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 1843297)) (node (node (lf 927828394321764486) (lf 3539297) (lf 927828394321764486) (lf 927828394321764486)) (lf 1925293) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 47832446984211) (lf 13087473688) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 9003002018649834406084) (lf 2056419)) (node (node (lf 51129505521685) (lf 1335396) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472885) (lf 53332555702301) (lf 9335178535360133824700))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (lf 15503843527) (lf 141302345474257)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 100066027552796) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503480342) (lf 9076798002144061571270) (lf 7852564533)) (node (node (lf 1302559) (lf 13087604776) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 139103322218701) (lf 9408965512754617893054))) (node (node (node (lf 9731907719) (lf 3293511) (lf 9731907719) (lf 9731907719)) (node (lf 56628540153895) (lf 138552827412566) (lf 56628540153895) (lf 56628540153895)) (lf 118761216065732) (lf 1892455)) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 123709085556881) (lf 132507192107185)) (node (node (lf 10330573011789929414664) (lf 100066161770526) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105565331554472) (lf 12691792317210438565912) (lf 17114783959)) (node (node (lf 8191210140627843072142) (lf 117659824472116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372719) (lf 53332690034719) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 12885450816) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 123710025097375)) (node (node (lf 918828891648401540) (lf 3211609) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11342766245) (lf 16107044971) (lf 11342766245) (lf 11342766245)) (lf 5436448837) (lf 1621357445350457384)) (node (node (lf 7822230218758660702340) (lf 126453501706256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8855301943827497320616) (lf 51133264076883) (lf 811059)) (node (node (lf 120409073885339) (lf 12885426211) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311925) (lf 14967070875) (lf 14020088513050675347548))) (node (node (node (lf 10000375941) (lf 3195179) (lf 10000375941) (lf 10000375941)) (node (lf 123705863905425) (lf 15033983072) (lf 123705863905425) (lf 123705863905425)) (lf 1613893) (lf 53332555800609)) (node (node (lf 7674566190327676371080) (lf 3457381) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925307) (lf 7449747535) (lf 139104127393965)) (node (node (lf 84023517438318590189256710) (lf 10201366552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 1859763)) (node (node (lf 85837127663781805736280084) (lf 1335403) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996946589) (lf 68725718491165) (lf 14093884496544902529086))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 55528894308389) (lf 126458065109076) (lf 55528894308389) (lf 55528894308389)) (lf 15503777927) (lf 9445746397716005191840)) (node (node (lf 46730922074131) (lf 3506547) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 53331750395921) (lf 8855513644349823500462)) (node (node (lf 118209782145159) (lf 116558702215196) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 9076798002144061472918) (lf 16443416757)) (node (node (lf 88521357615255) (lf 11275108392) (lf 88521357615255) (lf 88521357615255)) (lf 35738356146207) (lf 121510330736797) (lf 141304358904033))) (node (node (node (lf 9731907717) (lf 3260747) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 118761216065672) (lf 108203214782563297027211302)) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 16174948497) (lf 132507057660081)) (node (node (lf 88520954929289) (lf 116558836432926) (lf 88520954929289) (lf 88520954929289)) (lf 4228358203) (lf 15101272279) (lf 16577650871)) (node (node (lf 18144022470673) (lf 15772057652) (lf 18144022470673) (lf 18144022470673)) (lf 140200686117039) (lf 69825498701903) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (lf 106115557105825) (lf 140202699612319)) (node (node (lf 87420906365063) (lf 3342685) (lf 87420906365063) (lf 87420906365063)) (node (lf 11342749833) (lf 17046683755) (lf 11342749833) (lf 11342749833)) (lf 14027432133) (lf 1007723)) (node (node (lf 47830433718291) (lf 86871619387416) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 102762974726248130400632852) (lf 2056437)) (node (node (lf 837756402579759250) (lf 1597603) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538661785629) (lf 1810525) (lf 139105067049149))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 15436636262) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14295867589) (lf 12986944728738332016672)) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 14966989007) (lf 69826572574767)) (node (node (lf 87421443301511) (lf 131951596797976) (lf 87421443301511) (lf 87421443301511)) (lf 11363716799950764670996) (lf 103366625961301253300994070) (lf 1024117)) (node (node (lf 121506840682651) (lf 16912449571) (lf 121506840682651) (lf 121506840682651)) (lf 7084401006900703232156) (lf 139103322218715) (lf 141304358887647))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 138552693194836) (lf 99517413531813) (lf 99517413531813)) (lf 8486466157489704943750) (lf 106993846205060452603936802)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 7449468943) (lf 15101206735) (lf 7584211053)) (node (node (lf 7896026205551489900678) (lf 126454307012636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282405017) (lf 48934106603545) (lf 974935)) (node (node (lf 105014166282391) (lf 131952670539816) (lf 105014166282391) (lf 105014166282391)) (lf 34638307647519) (lf 8265136760400524181660) (lf 141304224686273))) (node (node (node (lf 92919001391241) (lf 3211601) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875298439) (lf 139653010145376) (lf 127005875298439) (lf 127005875298439)) (lf 12175328519692063703106) (lf 1108016365720846502)) (node (node (lf 86321931657349) (lf 9663963152) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446957) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 10805780629) (lf 126454441230366) (lf 10805780629) (lf 10805780629)) (lf 12819325083) (lf 123709622493337) (lf 2056315)) (node (node (lf 35736342749209) (lf 105565330604086) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 69825364451359) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954577) (lf 131954281152576) (lf 123705863954577) (lf 123705863954577)) (lf 565315) (lf 140202699514015)) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (node (lf 10994736881380318609442) (lf 139654889193596) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15906480325) (lf 2056427)) (node (node (lf 30238247673863) (lf 98966247473176) (lf 30238247673863) (lf 30238247673863)) (lf 12282405043) (lf 121510599237781) (lf 2056439)) (node (node (lf 981886983952621714) (lf 14362632278) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472891) (lf 68725718605853) (lf 9445872513900345131228))) (node (node (node (lf 1543577607) (lf 3473717) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (lf 954875284410613892) (lf 123710025179297)) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 13893165199) (lf 140203907735783)) (node (node (lf 118207768879239) (lf 10469269532) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579116744491030) (lf 103367511432038389123694614) (lf 8389566565)) (node (node (lf 8117288054694580748428) (lf 98967321215016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298023808193998979228) (lf 139103053766813) (lf 9445881521099734106302))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 22541666164743) (lf 22541666164743)) (node (lf 774711505958748292) (lf 126458199326806) (lf 774711505958748292) (lf 774711505958748292)) (lf 14564335815) (lf 7315693637)) (node (node (lf 29139004465157) (lf 3416479) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 123709085573265) (lf 7584194609)) (node (node (lf 48930482233367) (lf 10603487262) (lf 48930482233367) (lf 48930482233367)) (lf 12953493673) (lf 6510288981) (lf 8523800631)) (node (node (lf 122606218043535) (lf 105565196386356) (lf 122606218043535) (lf 122606218043535)) (lf 96114251527134608856825886) (lf 9298167940976408625308) (lf 1157564759124213952))) (node (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 16107044964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1925325) (lf 9076870067985174806694)) (node (node (lf 117108257235077) (lf 100065222246416) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 1007733)) (node (node (lf 32437673631771) (lf 138549069316126) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 6241869907) (lf 8523833435)) (node (node (lf 53330676293663) (lf 117659958689846) (lf 53330676293663) (lf 53330676293663)) (lf 140200551768223) (lf 105784551419033653416149022) (lf 3211529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779502624) (lf 140202833862871)) (node (node (lf 95118293082253) (lf 3424599) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782921) (lf 131956831289446) (lf 2751782921) (lf 2751782921)) (lf 1925339) (lf 925797)) (node (node (lf 117110136283269) (lf 117657408552976) (lf 117110136283269) (lf 117110136283269)) (lf 132503030800529) (lf 14430134419) (lf 974899)) (node (node (lf 120407194837147) (lf 12080930868) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 14832853147) (lf 17114816731))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893777) (lf 14362001475) (lf 106113677893777) (lf 106113677893777)) (lf 1630403) (lf 53332690051161)) (node (node (lf 927837190414786694) (lf 3195235) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532079) (lf 1695823) (lf 139104396091597)) (node (node (lf 30238650327047) (lf 116558433779736) (lf 30238650327047) (lf 30238650327047)) (lf 12550824083) (lf 8117540287063797563540) (lf 2056403)) (node (node (lf 51131384602653) (lf 15435874339) (lf 51131384602653) (lf 51131384602653)) (lf 106115557073053) (lf 68725987057693) (lf 9445872510601273245884))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 117661971955796) (lf 1466531) (lf 1466531)) (lf 13893165191) (lf 141302345474209)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 1712209) (lf 132507191861423)) (node (node (lf 100615985488007) (lf 105563585773596) (lf 100615985488007) (lf 100615985488007)) (lf 12819292327) (lf 8191327264458147414166) (lf 7852433461)) (node (node (lf 86441664369572614550798358) (lf 116559507521576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 123709890863261) (lf 141304359002353))) (node (node (node (lf 10268778631) (lf 3162443) (lf 10268778631) (lf 10268778631)) (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (lf 972891882010476680) (lf 7449927719)) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452239) (lf 132505178579089) (lf 141303419363537)) (node (node (lf 10330573015638421454856) (lf 105563719991326) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105565331554456) (lf 123709622509781) (lf 17114783927)) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372703) (lf 53332690001999) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 53330676293649) (lf 13087801408) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913386528) (lf 140202833862815)) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879653543) (lf 16108052592) (lf 11879653543) (lf 11879653543)) (lf 6241787981) (lf 893035)) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 48933972369429) (lf 679987)) (node (node (lf 102815008776339) (lf 12886237248) (lf 102815008776339) (lf 102815008776339)) (lf 35738221912093) (lf 14698569883) (lf 14020088513050675347516))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454617) (lf 819267) (lf 123708011454617) (lf 123708011454617)) (lf 55531042086981) (lf 12986944728738600517712)) (node (node (lf 7674638247921714299016) (lf 3539301) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1053944579064430754) (lf 7449731143) (lf 1080994218401956012)) (node (node (lf 87421443301523) (lf 126454038577176) (lf 87421443301523) (lf 87421443301523)) (lf 11363716799950764785700) (lf 9003002018649834291348) (lf 1728691)) (node (node (lf 85837127663781805736280076) (lf 1925283) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 14093884496544902398014))) (node (node (node (lf 10134610055) (lf 3277119) (lf 10134610055) (lf 10134610055)) (node (lf 55528894341157) (lf 14227955796) (lf 55528894341157) (lf 55528894341157)) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 29139004465171) (lf 3539315) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 62128917192721) (lf 9372026984762365821102)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 105014166282395) (lf 126455112319016) (lf 105014166282395) (lf 105014166282395)) (lf 69823350956079) (lf 139103053717661) (lf 141304358904001))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 15772418144) (lf 127005875314855) (lf 127005875314855)) (lf 118761216049288) (lf 131407143526599)) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 132506252353681) (lf 1153054011731837136)) (node (node (lf 10805780631) (lf 117658348077086) (lf 10805780631) (lf 10805780631)) (lf 94905178124558541550665754) (lf 123709622509721) (lf 1144050110474928310)) (node (node (lf 35736342749213) (lf 131953475846196) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117023) (lf 53332689936415) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 12885721152) (lf 88521357598865) (lf 88521357598865)) (lf 12953460897) (lf 140202699579599)) (node (node (lf 113809185431687) (lf 3211615) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653513) (lf 17047576702) (lf 11879653513) (lf 11879653513)) (lf 14832771277) (lf 1941739)) (node (node (lf 17044108140551) (lf 10200834072) (lf 17044108140551) (lf 17044108140551)) (lf 3959857203) (lf 102762974708232082422267924) (lf 2007267)) (node (node (lf 981871590655615122) (lf 14227767331) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810925) (lf 53332555817045) (lf 141304224653533))) (node (node (node (lf 13221798021) (lf 3375413) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 1925187) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13758931077) (lf 12986944727638820388896)) (node (node (lf 1543675923) (lf 3260777) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 16040730831) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (lf 12148056213) (lf 103367511432038939215151126) (lf 958565)) (node (node (lf 121506572230805) (lf 16912769148) (lf 121506572230805) (lf 121506572230805)) (lf 9298023808194401697964) (lf 123709890977949) (lf 141304358887615))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 139652204838996) (lf 95119098552453) (lf 95119098552453)) (lf 14027382981) (lf 1053968771877191842)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 16174948559) (lf 7584211025)) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953510057) (lf 6510288983) (lf 974903)) (node (node (lf 122606352326807) (lf 138549740404776) (lf 122606352326807) (lf 122606352326807)) (lf 69823216672815) (lf 9298167940976811344028) (lf 141304224555201))) (node (node (node (lf 10268844169) (lf 3227987) (lf 10268844169) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 15435874404) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1695949) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 10939924496) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 5704933395) (lf 1153054011731607728)) (node (node (lf 10805780617) (lf 10604077086) (lf 10805780617) (lf 10805780617)) (lf 12550824091) (lf 14564368537) (lf 8523849851)) (node (node (lf 53328528793625) (lf 12214362166) (lf 53328528793625) (lf 53328528793625)) (lf 105015642808479) (lf 69825364418639) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 138551351017536) (lf 123708011454623) (lf 123708011454623)) (lf 581699) (lf 8265145767599913156766)) (node (node (lf 113810124955783) (lf 3440993) (lf 113810124955783) (lf 113810124955783)) (lf 1433773) (lf 13758931085) (lf 1941613)) (node (node (lf 47830433718279) (lf 100065759117336) (lf 47830433718279) (lf 47830433718279)) (lf 12550840499) (lf 134705007206597) (lf 2023651)) (node (node (lf 1286173) (lf 15033172003) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 53332555767885) (lf 9445872513900345131196))) (node (node (node (lf 4764803079) (lf 3506485) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 16912449603) (lf 417827) (lf 417827)) (lf 1630279) (lf 123710025113761)) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (lf 11611185293) (lf 16040845519) (lf 132507192058063)) (node (node (lf 118209782161559) (lf 10940022812) (lf 118209782161559) (lf 118209782161559)) (lf 11437512784544503578662) (lf 122609976631495) (lf 8389566549)) (node (node (lf 8117414157133615939732) (lf 100066832859176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 123709890928845) (lf 9445881521099733975230))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 22541666164741) (lf 22541666164741)) (node (lf 810740302977712260) (lf 14362173526) (lf 810740302977712260) (lf 810740302977712260)) (lf 14027382921) (lf 7315693605)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 11745419407) (lf 15101206733) (lf 7583965233)) (node (node (lf 48930482233365) (lf 10940039198) (lf 48930482233365) (lf 48930482233365)) (lf 12953493657) (lf 53332287332377) (lf 7986798647)) (node (node (lf 122608365592727) (lf 12080144436) (lf 122608365592727) (lf 122608365592727)) (lf 106115691405495) (lf 1826911) (lf 1157563658807279808))) (node (node (node (lf 15944059559941) (lf 3424597) (lf 15944059559941) (lf 15944059559941)) (node (lf 1384489) (lf 16912449636) (lf 1384489) (lf 1384489)) (lf 1695939) (lf 7584145509)) (node (node (lf 117110136316053) (lf 105562780467216) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607919) (lf 14430150867) (lf 958547)) (node (node (lf 50029859676187) (lf 139648580960286) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 6376087635) (lf 8523833403)) (node (node (lf 18143888220177) (lf 123157516910646) (lf 18143888220177) (lf 18143888220177)) (lf 7084410014100092207262) (lf 123710025195735) (lf 3457297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7e0f783c90815 0x2a864fe855713fd 0x2922551c7390ee5 0x2962552ca470aae) (w 0x2a96552855d0aa6 0x2a9e40888d3113d 0xf64554c7770f5d 0x13cc29b4aab8eba)) (q (w 0x1e343848512955b 0xf8c1f682ae955f 0x1c1438487ae87c7 0x2ac63e8865287db) (w 0x14d629d87050a69 0x14ee40687fb110a 0x1e8a046c49f0119 0x14d23d1c7a70e2a))) (q (q (w 0xcc23d3c5eb0ab2 0x2ace18a874701b6 0x2ad63b286170a89 0x210a55bc8e71109) (w 0xd044068ab991ce 0x2aee06d831502c6 0x236a55ec5f11555 0x2b0644e8abf91ba)) (q (w 0x127e24f849b0381 0x19d2173c2e7014d 0x2ba561c7230e5a 0x25e244808f012e) (w 0x2be39087270f75 0x6c60d880bd0329 0x6f40e183730339 0x1ebc3858340958b)))) (q (q (q (w 0x1fdc4758849158f 0x2b2644388890fea 0x2b2e30686030911 0x2b36383870f0a6d) (w 0x149e29787190a4d 0x1e74297c7270a51 0xc541a04acf8e92 0x1e72569c12915a3)) (q (w 0x152256ac7490f02 0x2b6609c8ad78eca 0x236456dc8e711c9 0x17e43c887af15bb) (w 0xce256fc7770eb6 0x4d400d4ae1852a 0x4a429c4ae3825e 0x151c390854c95cb))) (q (q (w 0x153630284430a8f 0x41c573c4390a55 0x2bae06a833095d3 0x1e723d3c11b0f4d) (w 0xfac1574aed8e3a 0x1cd43b943e187c2 0x1e043e587a095df 0x2bce07f852895e3)) (q (w 0x2bd644288e710f5 0x21a257bc8dd10a9 0x8644b84af991ae 0x13a43244afb845e) (w 0x2bfe3c087a095fb 0x2c061d2874b15e1 0x2394581c8e71135 0x14cc57a8516960b))))) (q (q (q (q (w 0x2c1e27987390aa6 0x231e3fd88c70e21 0xaba584c5570c69 0x15dc5244b0b87fa) (w 0x234c41d4b0d8af2 0x15e42b88a58961f 0x2c4e22580589623 0x1dca58acab9106d)) (q (w 0x237443e4b178e76 0x1dca58cc89d10fb 0xd6c4fa4b1b8aae 0xd8c4df4b1d9382) (w 0x248258ecb1d06b2 0x2c7448f891b06ae 0x22165818884963f 0x20da581c843067d))) (q (q (w 0x9bc33c4b218ff6 0x24a448d84490ed2 0x2282591c91f125e 0x2bdc41c48a19146) (w 0x2c0a203c407164b 0x152a581c3331642 0x234c43f4b278892 0x2cae30485489653)) (q (w 0x1492596c7090f55 0x15e453a4b2f886a 0x2cce3bb87ac9663 0x2bca59ac7810f3d) (w 0x112c2a34af38e9a 0x2ce61e587ae966f 0x1dca583c755160d 0x181c59b4b3b8e02)))) (q (q (q (w 0x2cfe4738852967b 0x29a25a0c7c915fd 0x13a42364b438d02 0x2d1e39c8518968b) (w 0x25325a4cab910a5 0x149a5a5c94301fe 0x13a43294b4d886a 0x2d4618a8332969f)) (q (w 0xcb25a9c3bf0819 0x2062196c3350e02 0x1d2452543358fee 0x226443748198f42) (w 0x2d5614e84751066 0xea434c86c5055d 0x112c00d4b57873a 0x2d6e3a487a096b3))) (q (q (w 0x1e825aec7370ee5 0x2d863a58b5f874a 0x20d228dc7390a35 0x152a41ac29d0fe2) (w 0x13fc2944b638e32 0xc543ab8b0296cb 0x2d9e3ab87729607 0x2da61d8874b0f41)) (q (w 0x2b625b5c785055d 0xd844f24ad98c36 0x8440bc4b6d9392 0x2dc639d8b6696df) (w 0x2d2c07b80f913c5 0x2dce3a485289697 0x8444b04b758b9e 0x26f41ad89da96ef)))))) (q (q (q (q (q (w 0xd841aa89be96f3 0x12542364b7996f2 0x237441c4b7b88d6 0x2dfe35387a296fb) (w 0x228c41f4b818ba2 0x152a5c2c8811707 0x3c42934b878896 0x24b25c4c4350b9a)) (q (w 0x2e3649a8b8b8d0e 0x2e3e137876b0cf5 0x23925c8c3f3055d 0x2e4e2068b3f967e) (w 0x24b25cac8a31101 0x8bc4ee4b978cc6 0x109c5ac4b9993ce 0x29641178a1296b3))) (q (q (w 0x8941118a149737 0x89410889708447 0x2e7e2a98772973b 0x17fc59b4ba18e72) (w 0x86c2e0864c9747 0x2e9e1128178974b 0x22c25d4c6090a8d 0x1df43d748b191ce)) (q (w 0x2eae3c185928efb 0x19225d6c7551741 0x20cc14e4baf8b8a 0x1d242e08b409067) (w 0x86c30786509763 0x2ed62c3864c9767 0x1b425dbc5c916d1 0x1f6437b4bb98976)))) (q (q (q (w 0x2ef624e86ee9777 0x12e42c0849b0911 0x164a5dfc6510ca6 0x14da5e0c5090316) (w 0x1fcc4224bc387da 0x2d4418a88390682 0x6a5e2c7570e76 0x4cc4b5c95f12d6)) (q (w 0x25ba5e3c139027a 0x2f1c4ce8a2915c6 0x2f1e2ab853495c7 0x237a5e4cb490815) (w 0x1e441988bcb961e 0x1d0406a85a70732 0x2f3e5e58790979b 0x169c3c84bd1865a))) (q (q (w 0x16162c2873097a7 0x5e25eac5cd1699 0x2b743c74bd780ee 0xcfc55c88d897b3) (w 0x1ddc1e5875d0f22 0x2f761e5833e97b7 0xcfa5efc8530815 0x2f863ae83cb1792)) (q (w 0x102c57bcaf711b5 0x14f43fc888a97c7 0x17342934be59096 0x2fa65e7832e97cf) (w 0x24525f5c70f0661 0x2be445e4bed83fa 0x221a5f7c6bb08ea 0xf44206488791a6))))) (q (q (q (q (w 0x1e043dd4bf183fa 0x23ac469884697e7 0x2fd63d7833f108f 0x20bc5fbc8d10fcd) (w 0xebc1574bf9800e 0x2fdc4354bfb8742 0x1e425fbc475000e 0x1e423f9c7f311b6)) (q (w 0xc5419748db9582 0x1d6c2f485329583 0x61c2de859297fb 0x300618a833e97ff) (w 0xecc1574c038eba 0x2c143d74c058746 0x1fbe3f887ee980f 0x18ba3f8c3230e61))) (q (q (w 0x2af42f888ed1142 0x222645188889813 0xf2c6014c0b9092 0x30361e58bf49807) (w 0x1452607c7830e61 0x30463a385a301be 0x2fd2609c7770f21 0x1ddc3ae85f107b2)) (q (w 0x305e46c8790982b 0x1e4260ccb190c61 0x2c942054c1b97c6 0x122260fc331183b) (w 0x1bdc37884b30d56 0x236c3184c21884e 0x1bdc15e86ee91b7 0x309644286309847)))) (q (q (q (w 0x2b4a613cc0b0a69 0x308c3584ad38ec2 0xa3c13b4c298dde 0x1e241574c2b85ae) (w 0x2bde57b878e985b 0x702605cc0b0685 0x1fe440a4c2f818e 0x30c606b8942902b)) (q (w 0x1452594cb2911bd 0x237c44087910e12 0x20ec41f87f50fee 0x1fa43f380068fef) (w 0x1fa639f87f68fcf 0x1c3c3fa887f0a29 0x1fa43c8833111be 0x126435847f58e7e))) (q (q (w 0x59a3fbc6f10dee 0xe343fa483b80c2 0x220641a88c290ff 0x212a43fc0db10fd) (w 0x9b4157484b8ff2 0x1fe63fc88409867 0x1e32420cbf90539 0x1fa41984bf98d3e)) (q (w 0x21fc1c6870b0fd3 0x1fa243fc0db0e7e 0x20bc14e4c358e7e 0x1e345948514905f) (w 0x30de39f87030e0a 0xaba435c86b08e9 0x1fc21cfc3ad073e 0xa3c15782770f0a))))))) (q (q (q (q (q (q (w 0x91437b8c2305ae 0x1fc60c38592875b 0x203a61cc7870c2a 0xcca41cc83911ba) (w 0x2f7261dc74701b6 0xf6455d4bdd8eba 0x30c261ec75d0232 0x1c2c3d74c3181b6)) (q (w 0x310643e880e987f 0x1f863f187e1000d 0x18c23f1c855081d 0xfa43de4c438b46) (w 0x30b634e8c2c988b 0x311e28a8c4102c5 0x312611d823f1875 0x312e3c386150f89))) (q (q (w 0xdea408c8d31021 0x30945fe4c4d8646 0x1e043de4c258bd2 0x30ae1228c2a989f) (w 0xcf61a287070679 0x25921a2c5a31289 0xf144404c518236 0x1eac3d782d30d76)) (q (w 0x314e1fd87c49103 0x1fee3fd88430685 0x1e42421cbc91801 0xcc262ac3310e16) (w 0x7925c1c8131706 0xc943984c57821e 0x60c0624c598a06 0x316e281832501e2)))) (q (q (q (w 0x270262ec3f50f89 0x315262fc9f504de 0x31563a088e1107e 0x3032035c06b0159) (w 0x1d405840ad8eba 0x31862e78528981b 0x1d041cc80df0fd1 0x318e1e48c008fd3)) (q (w 0x1522632cc1d065d 0xddc3984c6789fe 0xe5c3c74c6986f2 0x2be444b46a18d42) (w 0x20c035489788ea 0xede1b983b680d7 0x303257cc78918b9 0xa8c1de4c0d860e))) (q (q (w 0x2c5419843b98772 0x3176304864a877b 0x1fa2635c4ff0a55 0xf443d747e98b56) (w 0x12643784c6d8bf2 0x2640584c6f8dee 0x31ce2d5851498e3 0x5f60be817f16a9)) (q (w 0x5fe14f82a30805 0x151263ac6050a89 0x152a63bc5050bfe 0x1db40a28c798a0e) (w 0xfa430387be98f7 0xe9c1574c7d8eda 0x183c3df439b8736 0x31fe2fc8aaa874f))))) (q (q (q (q (w 0x1714640c4df0ca5 0x22ae46988aa9907 0x258a472cb2111c9 0x2b2e4f089ed1596) (w 0x1942590c6090ca1 0x1932642c4db0c0a 0x5f2643c5ff0b6e 0x17e44be40918122)) (q (w 0x22b20beca65153a 0x6141bd48ad918a 0x322e344892c9913 0x31f2646c56718cd) (w 0x1f42364c7d8fa2 0x1cd439c8a54991f 0xd3402982769923 0x13433c4c9385ba))) (q (q (w 0x325e04e81e4992b 0x19f264cc0ff0a55 0x13fc64c4c9b8ed2 0x12643294c9d8e9a) (w 0x328627486f6993f 0x1a047c4a5011d 0x1d8c33a47ef8fde 0x329630385469947)) (q (w 0x3112653c7690cf1 0x29f2622c7150e26 0x32ae3458ca98d12 0x32b6503812912f5) (w 0x31b2657c0950161 0xf4456f4cb18eb6 0x2e461fc8b9095bf 0xeea659c5ab0f21)))) (q (q (q (w 0x113423643bb854e 0x2b5a65bc4e9196b 0x222429e4cb98c0e 0x217c42e4cbb91da) (w 0x32f661687bc90bb 0x54e0aa801102a5 0x14a20aac6891349 0x1a244f44cbf8b82)) (q (w 0xea41ce82ae9983 0x331634289ea9987 0x2aa2410c85f1041 0x1ddc6364bd997b2) (w 0x1efc3628c2c98db 0xe4c4aa4cc78f86 0xefc3df4cc99512 0x31b41e88b929997))) (q (q (w 0x2be45858cc6999b 0x2822585c7630d7a 0x1efa4bec97d0252 0x333e61682af07ea) (w 0x1f063e0871d0f85 0x9723e1c5f91551 0xb9a017c02f057e 0xc404642e78986)) (q (w 0x130e1228c92811b 0x9e2017c243005d 0x91c1944279848a 0x1b4634c86d08653) (w 0x1b3222ac42708a9 0x10ac32b46cd8d32 0x10f6212843c8caf 0x9da2a6c56d0a99)))))) (q (q (q (q (q (w 0x91413e4277848a 0x9ee122827a84fb 0x1aba367c6990d9d 0x1a5c35846af8d2e) (w 0x976121825c8d63 0x98212fc24304bd 0x1a645dc42618486 0x324e2b58c9c9773)) (q (w 0x9aa352c68f0d49 0x108427e426b847a 0x10ce20e843289fb 0x1aea220c41f0881) (w 0x1a4c32a46bb8d22 0x94e11d82528cab 0x2cf2349c73b16a1 0x8840354b3d8ada))) (q (q (w 0x2d463a68c9880d7 0x2ce264cc7510f5d 0x1cec5814b398eba 0x31ce39f8c729607) (w 0x1f0a636c75b18d9 0x1d7456447c38eb6 0x2efe2128bbe9593 0x2fd2610c2a51841)) (q (w 0x1d6c6664bf58eba 0x33363a88772993b 0x1a04bc015012d 0x1f9400347ed8fda) (w 0x1e3f580068fcb 0xa7205cc8010171 0x20c414e47eb905a 0xdbe426836e853b)))) (q (q (q (w 0x11d2400c86708e9 0x21b423a482d90d2 0x213643784749063 0x13f223ac87108e9) (w 0x21e427e486790ee 0x21a6454865489fb 0x1c4232ac8a70ca9 0x232c388486d9192)) (q (w 0x21c6467871090df 0x2072388c8cd0e21 0x2374436481d91ce 0x1ffe46287fe90db) (w 0x204a437c8d310dd 0x228c40f48139146 0x2e645180b8903f 0xdba40dc85f1035))) (q (q (w 0x2354413436f90be 0x200646a8800904f 0x1f92402c8d71009 0x235c3f547e591ae) (w 0x20b646b882c8fd7 0x208a32ac8d70ca9 0x2344431482391a2 0x218e468886690bf)) (q (w 0x1a433c8c1116d 0x230414e40079182 0x20c64608830853b 0x2182404c8991011) (w 0x226443248619132 0x1fb644c87ec90cb 0x205a426c8991099 0x11fc00d481790a2))))) (q (q (q (q (w 0x10a6214801a88ff 0x6a212c4250035 0x28e400d48519322 0x106e20d801a90ef) (w 0x6a213c4270035 0x11e400d442b8856 0x1216242801a88f3 0x6a43cc9c50035)) (q (w 0x289400d48999462 0x229e507801a9147 0x6a454ca410035 0x28f400d48b7948a) (w 0x2316514801a9183 0x6a464c9f90035 0x249400d48cb946a 0x233e516801a919b))) (q (q (w 0x6a468c9e10035 0x252c00d48d39206 0x6600c84888037 0x122246ac9950911) (w 0x54244400f801e 0x12264d788d4802b 0x214232bc2490cad 0x26b443b48518472)) (q (w 0x106e4c9841a90ef 0x21a2215c2490855 0x90432a48698482 0x21e64c188788cab) (w 0x228a44cc9a51131 0x263c45348a39332 0x22a64db88a8914f 0x230245bc9bb116d)))) (q (q (q (w 0x267446248c19366 0x23264c588c8918b 0x2332465c9a91195 0x268446748cd9232) (w 0x23464c388d0919f 0x6a469c8f711a5 0x2404b401b927e 0x540078428812f)) (q (w 0x140c05786c311ab 0x235c30588d491af 0x140c28086970d4e 0x1d242e08529159e) (w 0x235e0338cb691ab 0x237628184390851 0x1d242e085290a4e 0xe2c1c6895891cf))) (q (q (w 0x4ec098842491ef 0xf2409483409207 0x9bc3b58678924b 0x264642583409297) (w 0xf6463f899591de 0x26b63aa8129062a 0x2716300860b0029 0x1abc4f0c2c50f41)) (q (w 0x149c24e872713f3 0x170456787490a52 0x28961ec8ad2941f 0x28a607680fd10f1) (w 0x28b639c87371495 0xffa518c6bd0de1 0x1e045f987bf05ca 0xf441e48a0a946b)))))))) (q (q (q (q (q (q (q (w 0x27bc34389e89473 0x2a043438a9a947b 0x28043438a069483 0x29fc3438a98948b) (w 0x292c3438a52959f 0x1a043438a8699a3 0xe341c9894299a7 0x27e64fc879c99ab)) (q (w 0x335e39a873714fd 0x182c66cc4db0c91 0x2bcc281842499b7 0x1cec4f44cdd8a4e) (w 0x12744fc4cdf8e6e 0x1d2456a87810a4a 0x2440e54ce18b82 0x2460e58093038e))) (q (q (w 0x24e18a83bd15a5 0x4c443c41cb8792 0x9bc33a43bd8276 0x1eb2672c6bd19c7) (w 0xbc0e14ce78d66 0x13dc27a8bf699d3 0x1e8415e8b6a89eb 0x1c2c61a42bd8f46)) (q (w 0x1e043df44f78fea 0x2dae08987e68feb 0x152a3bec5e30ef9 0x34c0b44bf78e4e) (w 0x33ae2f28630986b 0x1e82676c31f1911 0x28b43b94cef8eea 0x184c2828bfe99e3)))) (q (q (q (w 0x50c0624bff8f06 0x60c1908cf38a0e 0xc6c1a04cf581de 0x178e2f1863099ef) (w 0x33e63b2861b0fe9 0x33aa67dc7650fe9 0x4440b145978b2e 0x12843574ceb819a)) (q (w 0x1c3c382834099fb 0x203443e8ab90a2a 0x33fe08c8163101e 0x33ea680c7850f41) (w 0x340e3e5861b07de 0x178a403c007100d 0x15a429445e38b32 0x106a683c1051a0b))) (q (q (w 0x14a2684c0f3020e 0x1d2c2e78d0b820a 0x343e25087a09a1b 0x2cba688c4431569) (w 0x43c2a44d138b96 0x3c00a88b69a2b 0x1b40594d17952e 0x1f2c3fa406d8106)) (q (w 0x1960328cae8107 0x59a657c4cb0c6d 0x2daa02ec05d022e 0x15a468a411d823a) (w 0x13fc11e823f0686 0x34560a688b696d7 0x71a68cc149166d 0x2b6c56348219042))))) (q (q (q (q (w 0x2b1e452889b1096 0x1a3c34a878f1521 0xf7414e884e9523 0x31c294436d86da) (w 0x213e30c854687bb 0x1f1268dc77b0f21 0x1d345744d1d8eca 0x108420e851295d3)) (q (w 0x34863e58b349a3f 0x348e19c831d06d5 0x21ca692c4510029 0x1512269c4d31002) (w 0x1522439c7690892 0x2fca693c4ff0ad2 0x1f1c67d4d298f8e 0x5340a288a89a57))) (q (q (w 0x34be1c18d1a9a5b 0x5a2073c80701cd 0x13d2403c05f01b2 0x347c28a851b085e) (w 0x2a2c2248ca6885f 0x329e35e86f689eb 0x34c63a583a51669 0x224c06680c90b61)) (q (w 0x33643588310fce 0x28fc51d87d51419 0x224e27f8d049063 0x34ce19c87290f41) (w 0x1eaa69ac74b074a 0x326234ac6950d22 0x34ca69bc3c50efe 0x1d3452a4d338e96)))) (q (q (q (w 0x34ee22486729a73 0x12b43d54d3d8d7a 0x341a2f6c5ed0c6a 0x1092683c74d09fe) (w 0xf0c2054d3f806e 0x3cc44c43838706 0x152c57485290896 0x34121e1c4ff0ad2)) (q (w 0x341627f8163018e 0x3c00c80151131 0x1f1435e87de9a83 0x15a459347df8f7e) (w 0x1d2c69c4d4389fe 0x1d9435e867a9a73 0x33a66748d229a8b 0x288a69fc2431a7d))) (q (q (w 0x4641a14d479a4e 0x14ac24d85d89a93 0x35363618bf29a97 0xebc6a7c6a91669) (w 0x10942954d518e96 0x341408783c29aa7 0x1f1c57f4d058e9a 0x642134aff8e96)) (q (w 0x12342488aae9aab 0x213445c86a4891b 0x2abe46186ba8923 0x13b403680651131) (w 0x18d4263846c80cb 0x109444f85df0092 0x2ba429485450176 0x15a41e185251022)))))) (q (q (q (q (q (w 0x26943a684ff1a0a 0x17467588408787 0x217440a8383100e 0x2d5244fc2f105da) (w 0x165c697848d0956 0x229447186370c62 0xbc4176889f1106 0x130c2a7448d8b42)) (q (w 0x25cc30d85978f8a 0x1c943958a7f091a 0x1af437b86730f8e 0x268c53c827f1a8a) (w 0x12361758769145e 0x1234441cccd1501 0xbdc48584ed091b 0xf0c5258a2d1956))) (q (q (w 0x29dc3b48449142e 0x227e34485630d0a 0x33ac1e683911081 0x103c1c1880700ba) (w 0x229442e8815081a 0x2fea02ec5a10c62 0x1f1c57f8c4f05ba 0x186c4b9805d14fe)) (q (w 0x1c9439585970bbe 0x9fc6a286bd0ce6 0x268c53c8a7b134a 0x227c4418769145e) (w 0x158c1e18a2d1496 0x29dc22487691956 0xe0e3448a170d0a 0x43c3188aa702cd)))) (q (q (q (w 0x15a42a2854b0bbe 0x123452543cd89fe 0x242c27683cd145a 0x32ac2b1828b05ee) (w 0x1a1453b84490ed2 0x13b4485448d8d12 0xf3402d806108da 0xefc3de43cd8ad2)) (q (w 0x217453f840d0f8e 0x18c44b988a500ba 0x1cac2cb85df0c36 0x351435e86730e4a) (w 0x28bc4d18a7904fe 0x28b452588830ed2 0xe0c2ca848d079a 0x1da46558563142e))) (q (q (w 0x1a243428a770892 0x184400a827680bb 0x135c14f859706a2 0x31bc3fb87250e56) (w 0x1af458086730dee 0x11243b487cf1a8a 0x1c941f187bc8707 0x1af41c186730606)) (q (w 0x220c22487690f9e 0x158c13f83c3145a 0x11243b48a7b134a 0x354463785d28707) (w 0x1eec1f185810606 0x1af433987250f7a 0xf3451688830f9e 0x189402e83830b2a))))) (q (q (q (q (w 0x29ec4d28cab0ac6 0x1a1453b84490ed2 0xc24032405d8d12 0x285c4b9890b19ea) (w 0x8340fb820b12a6 0x1a2402e81e90406 0x1af433a405d9956 0x1b04139867480cb)) (q (w 0xf0e3e38d508707 0x1741e6c68914b5 0x3c00a88c480bb 0x19ca246ca610032) (w 0x112435e854f0e56 0x201e39287c48fef 0x35143fb86730986 0x130e22487690d7a))) (q (q (w 0x1db4225814d0a95 0x210621a84668fef 0x1ec63d987030f61 0x2b6c1a0870b1671) (w 0xf8c66347b39572 0xf8c65e48838f9e 0x227e3e7830305fe 0x131265ecadb0f5d)) (q (w 0x1af46374ceb89ae 0x1f3c35e889f1a0b 0x15a427f88729a5f 0x3566224846c9aaf) (w 0x1e325f1cbe31825 0x21f455f85130cba 0x12ae25586308cbb 0x33ec5f982e5199d)))) (q (q (q (w 0x1b0433d478d9aa2 0x2fec354879e999f 0x5469f4d5b855e 0x357639286749a7f) (w 0x1eec6afc7250ce5 0x169c1c98c1a9ac3 0x2bde57b840a9837 0x358e35f84450cf5)) (q (w 0x345e54b80191a2d 0x33fa6b2c75d0f59 0x16843184cff81ae 0xc0c17f82ae9acf) (w 0x35466a883e29ad3 0x2a9e0b48aa70c69 0x35ae2a7872b0cf1 0x35526b6c5a11411))) (q (q (w 0x23026aac4430896 0x35be5478019002a 0x35c64298ab90681 0x19ea3d9c75d0f65) (w 0x35ce2248d570f6a 0x2b1a6bac0f3084d 0x13fc5744ac78eba 0x35e621b846e9aef)) (q (w 0x15126bdc4490a8d 0x11aa6bec4430c32 0x1eca6bfcb7b087a 0xb8413b47b38796) (w 0x18d26c0c6790ce6 0x1a6c32b4d83958e 0x11b401584648caf 0x361e21e84649b0b))))))) (q (q (q (q (q (q (w 0x14526c4c0f30a55 0x1b3258cc6311632 0x33ec5f98d8b85ca 0x3636024846699f7) (w 0x363e225814d0a8d 0x1eaa6c8c5070851 0x30a2582c631160a 0x172c56a4d938d86)) (q (w 0xf241a04d958d4e 0x12ac31b4d978232 0xf1c133833e8957 0x1c0c3b942678ebe) (w 0x366e179840e9b33 0x3516224826f1a89 0x34f26cec6110a89 0x1c1432e4d3d8eca))) (q (q (w 0x215432ec7730e06 0x197632e889c9b3f 0x28cc6d0c7530ee5 0x10c406c851a9b47) (w 0x36961c6878e8863 0x16cc05d800f084d 0x154292852b0b7e 0x177423d85d69b4f)) (q (w 0x177634089cc8baf 0x15746214da9939e 0x19426d5c2071887 0x36be3068dad89aa) (w 0x78c0f082e3014d 0x36ce43688e89b63 0x21e26dac4b908a9 0x1a1c4e64db780ce)))) (q (q (q (w 0x1d9c6274db993aa 0x4bc09a88789b77 0x36fe274846e9b7b 0x149a6e0c7d30f39) (w 0x1af444f4dc38b82 0x4e45954dc58ec6 0x12c64a4b2b8ade 0x371e0998878992b)) (q (w 0x221631888850a6d 0x149a6e4c13f0a91 0x19c413d4dcb8872 0x313a338c05705c2) (w 0x19c2144dcd8f96 0x374621c825c9b9f 0x374e07480f510f1 0x152a6b3c55f1acd))) (q (q (w 0x37442934dd589fe 0x41c07988789ba3 0x37662b1891a9baf 0x376e1d585cf15e1) (w 0x3742603cc070c61 0x17043d14dd18ae6 0x377e27486f89bbb 0x19426f0c7351999)) (q (w 0x37962b68de389d2 0x379e11e823f067d 0x1dca6f4c1210a71 0x15845514deb8eaa) (w 0x37be3438a3a9bdb 0x37ce3ec8df1945e 0x14926fac687145d 0x3540b14df78872))))) (q (q (q (q (w 0x37ee10681629bf3 0x14f26fecd090a51 0x106a6ffc5f91592 0x17e465d4e01817a) (w 0x108420f812918da 0x15546f44cbb8ec2 0x15563b08421083e 0x37c6088b850661)) (q (w 0x1f02701c73b0aba 0x3f47004e058d8a 0x381e2a887729c03 0x1dca704ce010a52) (w 0x38365118e0b8aba 0x161c2c7873b1c12 0xd7c4ef4e0f8eae 0x1d247064e0f9c1e))) (q (q (w 0x28fc7078e118e66 0x1cd47054e0f8eae 0x351c060841a9c27 0x155c2938a270872) (w 0x288c7008aef0aa2 0x351e38987571c26 0x1d5c7098e091445 0x161c7078d470e6a)) (q (w 0x19326a3c58f0b1a 0x8bc2c3858d0af2 0x383e2ba8af29c13 0x351c5158df31c11) (w 0x15843b94d4793ee 0x38563ab8dec9c13 0x34243a685730a51 0x161c2c78e151446)))) (q (q (q (w 0x3866060814e9c2f 0x386e274856d0c91 0x289c51786871476 0x145c43d8ab70aaa) (w 0x1074210856101b6 0xd408445558e76 0x163c2948525017a 0x37a4513487b8b0e)) (q (w 0x37ac5134e1d8ace 0x37aa70fc5510ace 0x1a045174e218ab6 0x372e0818dca9c47) (w 0x355c711ce231465 0x288c7108e25944e 0x385c4ef873b1bda 0x248c4fb87570b1a))) (q (q (w 0x1c4c2944e179a8e 0x53c0818e278a92 0x163c0c3818b0836 0x21ee43d85870b1a) (w 0x28ac2b18b7113ed 0x38a66a389231c2e 0x158c715c75715dd 0xd7434589c29c5b)) (q (w 0x38c65518a229c5f 0x1d2c3d08e2f1061 0x277c7168a3f074a 0x10142c385911c52) (w 0x248c70b8a2b13ee 0x157458b4d479a8e 0x28fc3ab8e109c2f 0x38a639c8e0a9c23)))))) (q (q (q (q (q (w 0x38ce3ab8e2f9446 0x38d63b98737145d 0x1d5c2948e378aa2 0x38ee2b187729c73) (w 0x277c4918e3d8e76 0x38cc71c8d091c02 0x38443ab85870b1e 0x38ce3ab8e349c23)) (q (w 0x2bf271fc73716cd 0x1f4c5178e3f0aa2 0x277a720c5870b1a 0x1ce439d8a231bfa) (w 0x28ac7208df09c87 0x14a2708ca3f1c22 0x39162c3858f1c02 0x2f7a708ce1113ed))) (q (q (w 0x290c3bb83cb118e 0x192c32481e90f9a 0xe3418a84230842 0x1a1c51d84e91c8f) (w 0x1cd43ab8551145e 0x161c2c687731c93 0x384439a89f70eae 0x3842725cd47141a)) (q (w 0x39364fb875715de 0x1124727c6811465 0x15442a98a270a8a 0x1d345178a231c9a) (w 0x163c3898e4b13be 0x195c6344e4b8b1a 0x1a0c51d4c69832a 0x31a4112864b09d2)))) (q (q (q (w 0x151406084491466 0x288c2a98a270a92 0x16342c785511c8a 0x1cd43ab87730b0e) (w 0x154470c854898d3 0x248c7108a271c56 0x16342c789f718d2 0x31a67258e110e6a)) (q (w 0x151451184391b4d 0x264c2a885610a92 0x38845138773146e 0x16342c784811246) (w 0x384439a89f70eae 0x31a40c8841b1c96 0x38662ba8e449b4f 0x289c70c8b9f1445))) (q (q (w 0x163c6348da71656 0x384439a89f70eae 0x107c5724c699c96 0x16ac5f14ae58842) (w 0x7a411289490726 0x192c27487da9b4f 0xf2c6d38e4d8c9a 0x154c51387651486)) (q (w 0x38645118e2b0aa2 0x1e2c50685870b1a 0x15846d14e198e6a 0x21ea728c7351b47) (w 0x39445118e1f1bfa 0x248c7108a270ed2 0x27dc7258c691c32 0x384439a85870b1e))))) (q (q (q (q (w 0x10e420d487b9a8e 0x149c38985490182 0x16342c7856b1c8a 0x289a634ce010b0e) (w 0x38b44918c691636 0x21ec5158e131446 0x27dc3ab8e110e6a 0x31a62ab8e2a90f7)) (q (w 0x2d9a6a3c5571c65 0x1d2471c4dfd8aae 0x386622286729c23 0x28ba70fc7630d92) (w 0xd84716c9c30d12 0x1d8c35e87ba9c73 0x392e6a389f69c8b 0x222a728caef147d))) (q (q (w 0x15ac56c48219042 0x2f9c0074e5389fe 0x28dc20d81970872 0x39562248e2297cf) (w 0x34445f380c10a96 0x380427f87651ca6 0xe344638c1697cf 0x305e2118421062a)) (q (w 0x12fc51d84b51851 0x30400c86870a8e 0x126c20d8d55145e 0x305c4ef8b5115d2) (w 0x1e2c39a87770fba 0x13fc3ab8a371326 0x16545068be71486 0x1a043b48a3296a3)))) (q (q (q (w 0x106c6aa80c10a96 0x172c2958439145e 0x264c5a88a3f0e92 0x2d4670084ff146e) (w 0x106c6aa80c10a95 0x149c3898439086a 0x13fc7008b510a52 0x38cc2a8855d1446)) (q (w 0x264c5158e4b144e 0x2d4643d89f7146e 0x391c20d86050031 0x28dc2748439086a) (w 0x28fc51786871476 0x149c4ef87330e92 0x13fc7008e0f0a52 0x2d9a5f3c56f0eae))) (q (q (w 0x22c5624e578e72 0x106c0cb800f0117 0x86c0cb4ac5946e 0x2c5c4ef4e59844a) (w 0x192c26f800e9cb7 0x15bc09c86090a9a 0x181426a864a9cbb 0x65c07a8ac49cbf)) (q (w 0x397c51b841b1cba 0x1da469d4ac58ade 0x397603d8e2c9a77 0x2b1405e80c102f2) (w 0x1a9c6f84ac58ade 0x28ca320c6410f46 0x1da451d8e618d06 0x19242a487d31cc7))))))))) (q (q (q (q (q (q (q (q (w 0x369c26f8a3f0c82 0x32e42a68a430032 0x30c06083730792 0x86c72c819912d2) (w 0x288c39c8ac5044a 0x190651b856f17ce 0x4a4210841f1bfd 0x107c410853c958b)) (q (w 0x2bfc51d48218842 0xe4c17c89df147e 0x212c54f840d15a6 0x288a5f3c3c910ba) (w 0x369e2a88553169a 0x239c4ef8e49147d 0x15442a98a231c1e 0x2f9c2ef888b0a72))) (q (q (w 0x4a441085f91486 0x2f406183730792 0x25240cc890112d2 0x894116821b1cb2) (w 0x10844c9841f03d2 0x1904513875702f6 0x2f9e26d80189043 0x3040bc807b06c9)) (q (w 0x264c21c841b19ba 0x20842ba8e010a4e 0x27dc43d8a0d16a2 0x20845d08a229043) (w 0x1d5c43d8641144e 0x19065a889f7141a 0x1d5c2a885751c61 0x1b0c30587c09043)))) (q (q (q (w 0x66400c83751743 0x2bd468f4cdd832e 0x1ce43ab855315ca 0x30c060854895cb) (w 0x181c3b286511cb2 0x2ecc4b48ae5144e 0x64007841a95cb 0x28dc24b84db15eb)) (q (w 0x16fc2e18cdc9a3f 0x1f345d98ae51446 0x277a572c595146e 0x1cd43bb8c171c72) (w 0x1d5c2ca85c1147e 0x208468f8ae51486 0x283443d8b510c82 0x2e145a34c1793ee))) (q (q (w 0x37c1c58b478662 0x1ce420e8421062a 0x2cac5cf8a26970b 0x337639c87130e32) (w 0x337419c82591c59 0xddc1b98b8513be 0x1d5c4a481970336 0x110c6c24cdd8836)) (q (w 0x1ce43b98553144e 0x106c66e85c7001e 0x347c3ab8595146e 0x8144804cdd9042) (w 0x11bc1c9807717c6 0x171c24d8a3f1292 0x289c2a680190b8a 0x337406087730aa6))))) (q (q (q (q (w 0xf2c60b8a230e72 0x28dc68f8ae51486 0x2d4432088210b2a 0x21ec4fb8757141a) (w 0x170451148219be2 0x2b9639a8739147e 0x288c07d8b8513bd 0x6dc700841b1292)) (q (w 0x19042ca8821017a 0x289a07dc9f7141a 0xcc20dbc5530a9a 0x1a244e1464181be) (w 0x2d465b889de9043 0x38b260bc7690a95 0x3ee07d8cdd86c6 0x2c9a68fc3ab0f45))) (q (q (w 0x2d9c4fb4b278ed2 0x28bc1ae88209bff 0x38063ec8dee9043 0x1f0271cc44908d5) (w 0x53a724c6c30c3a 0x355c59380c103b2 0x3ec3408a330ad2 0x173c3d24e6589fe)) (q (w 0x39945114e678e92 0x39967108ded144e 0x27dc07d89230eae 0x28bc41089df0e76) (w 0x361e6c28d869043 0x377c274856d0d4e 0x2f4081841a9cd3 0x28bc39a8e649cd7)))) (q (q (q (w 0x27dc3ab80fb1246 0x39b63e683a69ccb 0x288a732ce65147d 0x38fc2a885611a1a) (w 0x30c4fb8923145e 0x1d5c2ad8e349cdf 0x289c2b68cb89ce3 0x159c7184e739ce2)) (q (w 0x1da47304e318aa2 0x182471885491cc3 0x39d63ab8e71144e 0x2f9a721cae51c85) (w 0x1f4c3ce86490d4e 0x17046d18a2297cf 0x1c743b48e4317ce 0x28dc3048e310a92))) (q (q (w 0x1c044c8888a97cf 0x156c7108de90242 0x39d451d8be7144e 0x107c7398a430796) (w 0x30406187570842 0x6dc67f49918e96 0x16542e080191446 0x28dc3cf87a10942)) (q (w 0x2f9c3e98dee97cf 0xdcc1bc8a2f0e6e 0x26444b481990792 0x8043a580c113ee) (w 0x3ec73789231292 0x21ec4108a0d1cca 0x264671989f686f3 0x248c1bc8a2b0ac6)))))) (q (q (q (q (q (w 0x1d5c71e437981f6 0x1d2470e852897cf 0x2aec4248a231112 0xf240fa81191b2e) (w 0x107c0c185c912d2 0xc5406180bd0842 0x288c2b38b729577 0x6b428b8a270b2a)) (q (w 0x2adc19a8b951bd2 0x3541988837107e 0x2aec4a482010716 0x5ec20e8421083e) (w 0x6b618a80c3017a 0x288c55dc749197d 0x28ac0d685510ac2 0xde44ef873b17ce))) (q (q (w 0x248c3ab80bd0186 0x208450689f701f6 0x17046fb40c39cca 0x289c0d6c4ff0e92) (w 0x15442b0855b1446 0x2dce2b98df686f3 0x368e27f8e71144d 0x106c3a485c116e6)) (q (w 0xce412c836a96e7 0xde439c8dfe84b3 0x248c5b98a231246 0x106c73289f701f6) (w 0x158c72b43798186 0x342412c4b739246 0x37a63fc833084b3 0xddc1b982591cb5)))) (q (q (q (w 0x1d5c43d819f0336 0x288c3a489230ac6 0x106c1bc8a2b16e6 0x27dc07d88210186) (w 0x388451340c39cca 0x173c6d18e1084b3 0x288c06189491cd6 0x39941bc8a2b16e6)) (q (w 0x30e4fb80fb1246 0x1e04463875d1485 0x3ee21184210eea 0x3d40e1802702f1) (w 0xdde26e8650804f 0x198c19987f9115d 0x152425c854a86f3 0x107c3b085389043))) (q (q (w 0x85c5eb487b8842 0x22be41b8330842f 0x2dce18a81190681 0x10843a380df168d) (w 0x126c2954b47883a 0x352c2944da38a52 0x37fe18380b29a97 0x2a7a708cd710815)) (q (w 0x1ddc59c4e1d90a6 0x2b4c3b08be49c87 0x25a451383c90252 0x108420f860f0c0e) (w 0x36cc7214e5b8bbe 0x396c521875d0eee 0xc5421184210bbe 0x1dd46654e658e82))))) (q (q (q (q (w 0x107c090853c9997 0xf645b94e6b8842 0x289c30489691cdf 0x21c4444884b1cd6) (w 0x108418a87410e22 0x177c3bb875d0846 0x151402a85488e23 0x39ce24e86ae9cd7)) (q (w 0x524228c4510a8d 0x17140cb80151ceb 0x212273bc0110b92 0x365c1e481c7103e) (w 0x12d400a4e798232 0x39f6029854a9cf7 0x21b273fc2150c99 0x138c00a4e818eea))) (q (q (w 0x1934329858d096a 0x396409a81e49d07 0x362c3df4e858022 0x17a47214d8b8f76) (w 0xc543a083309d0f 0x2c1e5838a229d13 0xd02745c38b0661 0x1d246894b3b9676)) (q (w 0x3a3e27f85691d1b 0x1dca719c5631c65 0x325c1574e918dfa 0xf8651b899307c2) (w 0x325e3c285910335 0x3a4e3a480f918c1 0x28fa74ac4ff0ad6 0x135c2374e979c56)))) (q (q (q (w 0x3a6e2258b7a9d33 0x13fc09e8b271c45 0x1d5c0618e2f0ad6 0x161c2944e9d93ee) (w 0x351c5134e9f8b1e 0x248a6a3c9f71d3a 0x1ce47104e339c66 0x1d246f68a229d3b)) (q (w 0x27dc6a38e329d43 0x38ce73889229a8f 0x66c1da858f1c1e 0x1e843ce8373058a) (w 0x10143a485c1192e 0x3a8e3e98df09ce3 0x27dc06180111ce2 0x37a2738cd471456))) (q (q (w 0x21ec491888b01aa 0x193408781350aa2 0x2742c6821f03ca 0x1cec0cd819507d6) (w 0xdf41b98cc3062a 0x1f5c5af87a113be 0x17043a48e71141a 0x28ac4fb8a371326)) (q (w 0x4464b89491a8e 0x154c72b409d8186 0x27dc04e8a2307d7 0xfae1f589f6813b) (w 0x194c326849d1cf5 0x19c0bc487b8f3a 0x2b144b481351117 0x1f245068a430796))))))) (q (q (q (q (q (q (w 0x370c393887b0fae 0x15d407c8e9f0a52 0x8941f58a230e92 0x27dc3ab80c3146e) (w 0x351c515809d0b92 0xfae39387a0813b 0x2764fb809d1c65 0x193c2a784991a49)) (q (w 0x16440ce86090292 0x4438e87270f0a 0x18142528014833b 0x4342aa81c30b1a) (w 0x1e844ef87491446 0xeac3d1819d176e 0x4451b85c90456 0x4363eb89230012))) (q (q (w 0x6762c68609032d 0x106424c86ed0d5d 0xdcc1ba864f0f46 0x65c0cd821f0546) (w 0x15544ef45918fae 0x1e8443dca230e96 0xf8432683a90ace 0x1f5c0a4821f0326)) (q (w 0x1e843a4887a8327 0x16440c9819506e6 0x440ce8c970fae 0xdd404f81e48327) (w 0x65c0cd80150292 0x161c73b86430b8a 0x4340ce819307c3 0x4364918011146e)))) (q (q (q (w 0x64e008819d07c1 0xdcc7508ea30f41 0x64c0088c970336 0x39047314193946e) (w 0x440ce8e311cd6 0x1d5c49181930b1e 0x289c3ab8e308327 0x351c51589f7013a)) (q (w 0x13fc7308e6a87c3 0x1f4c51d8e151446 0x39aa2c8ca271456 0x288a321c71d0e4e) (w 0x277c3d085550e92 0x17243268bb70366 0x248c1f086430b22 0x28ac04e8a270326))) (q (q (w 0x64e4fb80c31a8e 0x207c38588ed1671 0x7d41e481c71cf2 0x181c4b48a430232) (w 0x28340c985df0c12 0x30c0bd8923021a 0x351c51589f70eae 0x3a0a086c09d144e)) (q (w 0x327c3d141938fa6 0x17240c98df087c3 0x28dc2c6819d1cb2 0x19320c9c56f0022) (w 0x2cda2aac7d7045e 0x4342b7813d0326 0x28ac061809d144e 0x4f45d1409d9a8e))))) (q (q (q (q (w 0x86c726410d8ade 0x10143d48cbb12d2 0x64e2c3858d147e 0x252454f8b491249) (w 0x164610d822512d2 0x164432687cd1be1 0x2bcc4ef8315071a 0x290c3b985531446)) (q (w 0x28fc39a87570326 0x381c2c3858d0b1e 0x1cd43ab810d144e 0x1544715410d947e) (w 0x21ee100840a8327 0x39ac562c7691c45 0x248c7108a270326 0x1cd42c7858d021a))) (q (q (w 0x2f245b9410d947e 0x170c68389df071a 0x25a40cb83c903ea 0x2cde3048d188b1f) (w 0x15442b08a230b1e 0x388451387570022 0x1cd43ab87730e6a 0x67407b89de8b1f)) (q (w 0x112c0bc85471cca 0x15e40338011027a 0x290c5bd89c481ef 0x15409a89691976) (w 0x2ede2bc8067146e 0x5e406380ff160d 0x177c73289df176e 0x15e4033841d083e)))) (q (q (q (w 0x27c5bd8014883b 0x66c1ba8e8500a2 0x2eb451180f9032e 0x10742bc8067146e) (w 0x4472c80f7144e 0xa6204fc58f1246 0xcbc204824b05d6 0x211455c8b7d10a6)) (q (w 0xc541c68ad306ca 0xf2420287350656 0x11b42748a3a8337 0x277c1b089c30d16) (w 0x14c09a89690336 0x289c04f817900aa 0x3964033857901ee 0x4451f858f1246))) (q (q (w 0x351c515809d021a 0xcc204fc9f70186 0x16345da40f7862a 0x193426f89c4821b) (w 0x4320cdc7d11562 0x440cb810d9be6 0x351c515809f141a 0x346412c43758186)) (q (w 0x248c39a837503b2 0x28fc04f8a0d19ba 0x28ea0ecc0c3013a 0x28bc3438e0115fa) (w 0x54c0cb819d0b0e 0x337400881d9043e 0x351c515809f141a 0x2e8c12c41d98186)))))) (q (q (q (q (q (w 0x1cd471043758e6a 0x289c0ce8d18883b 0x7641ba8197083a 0x283466e89230022) (w 0x28ac04e8a3f013e 0x9620cec0c31a8e 0x288a0ecc735166e 0x171c4ef8d071c12)) (q (w 0x151c52180150e22 0x289c2258b3d0a9a 0x1d5c51b8375083a 0x96666e89230e6a) (w 0x1c441bac4df0c95 0x66c4ef80151486 0x28dc2e18d071cbe 0x1584728419b8456))) (q (q (w 0x1c463038de48b1f 0x1d5c0cd858f1445 0x15846f0419b947e 0x54c086819a8b1f) (w 0x9641158cdd1246 0x28fc04f8a0d033a 0x27dc6a38a2b013a 0x337449181d90186)) (q (w 0x27451f809f141a 0x27e0618d471456 0x27404f85511d2d 0x3a74511409d93ee) (w 0x27e2b68573144e 0x248a061c1f50815 0x2bca04fc09f0af2 0x289c2a98a2311ba)))) (q (q (q (w 0x13a44c988d71ab2 0xc8428380c4821b 0x11ba075c13301d6 0x28cc4e1807b021a) (w 0x27c27486810d12 0x2e8c00a410d945e 0x12423641538a9a 0x10d422581530337)) (q (w 0x13fc29485251a12 0x288c51384e90e9a 0x43449185610ab6 0x14a2086c09f146e) (w 0x43471f41538a06 0x2d9a086c9f7145e 0x6764fb810d15ca 0x76651b801515e9))) (q (q (w 0x289a12cc2d90de9 0xd8449148dd9aae 0x289a569ca230ac2 0x1ec6ab89230ab6) (w 0x11146148b450c72 0x7643408a330d7e 0x2b4c2e085b30b7e 0x2b4e5178a3709d2)) (q (w 0x672572c3cb17c5 0x38b4086809f15a6 0x67609e8450821b 0x2eaa228c60d0c95) (w 0x4346f84ad38bfe 0x2bd63eb8b5e821b 0x2bf64fb810d16a1 0x2c1e2ff860503b1))))) (q (q (q (q (w 0x376a59ec3cb0811 0x1e1c2c94b518e92 0x12dc3e04b5f8c02 0x11147114ba3896a) (w 0x18e42ad88dc976b 0x1afc03d8c291246 0x1a043448a331386 0x28dc5da846d145e)) (q (w 0x16fc2d981d90b82 0x283246ecdf51476 0x8941178949170a 0x2d1e1cc8b46946f) (w 0x17142e38a3f1292 0x361420d4bb58b2a 0x6dc221813d0266 0x2d1c4a485b703b2))) (q (q (w 0x248c2a98a27147e 0x288c5da85950ac2 0x19425dbc31511ba 0x2e143028a0d0fae) (w 0x17242da894903b2 0x248c51b8bb5176e 0x288c2a98561144e 0x23762ca831511ba)) (q (w 0x16d451bc4d503b1 0x16dc0ec4b85892e 0x16545a3894909aa 0x2d1e5c28a3f092e) (w 0x2d1c51185b3146d 0x237618a88dd092e 0x38b4221807b08d9 0x28341c58591144e)))) (q (q (q (w 0x1d5c112822f1292 0x389251bc9df062a 0x192c51b89230ab6 0x28de4ef88dd09aa) (w 0x2d1e0948be51449 0x18144b48a43144e 0x28dc2ef860d0c16 0x277c3ab8421083e)) (q (w 0x108420f8b46946f 0x19c2374b478eae 0x10d407e80ed0836 0x180c0ec8da709be) (w 0x43451b89df11ba 0x156c49189f7013e 0x8bc6404b8595fa 0x180450681d90fa2))) (q (q (w 0x25a45a38a431cb6 0x23742ad8923170a 0x43457e8a3713be 0x2d1e2ef89f7013e) (w 0x10843bb8db31555 0x28fa5c2c7570846 0x290c0ec8b851d1e 0x182430385ff12d2)) (q (w 0xc542ef8b47144e 0x2bf451b89df0e76 0x2d1e4fb809f021a 0x126429287270f39) (w 0x2eaa5c2c749092a 0x289a5d5c1d90a02 0x248c242855b0c86 0xe644a480f901e2)))))))) (q (q (q (q (q (q (q (w 0x231c06388370662 0x1c543ba85291bee 0x10844c985010b26 0x2832321c73b0846) (w 0x138c72386491c02 0x1cec3ab86871476 0x2d1c32181d9145e 0xc5457e88dd146e)) (q (w 0x1d5c04f810d13be 0x1642321c09d13ee 0x192c4a48a0d0716 0x248c26f80f90aaa) (w 0xc543ab855b1b4e 0x3a3c513459191ba 0x190c51f8bab0b22 0x237404e8a37168e))) (q (q (w 0x27c08689df15fa 0xf641a0459193ee 0x21b44b4810f108a 0x1c743ba8b2b0a92) (w 0x14145af85931486 0x1d5c04e84230842 0x277c46e873b062a 0x289c4fb809f021a)) (q (w 0x288c2b089230aa6 0x11b2321cafd0b22 0x13542218e5f02da 0x237432181d9036e) (w 0x27dc04f810d13be 0x15844918553144e 0x2c1c57e85911446 0x16445118553144e)))) (q (q (q (w 0x112433d410d95fa 0x3954236416d8ed2 0x137c2a98a27013e 0x2bf42c88a23021a) (w 0x288c2b089231cba 0x188a04fcafd0b22 0x854325410d8436 0xf2c1a041b78b8e)) (q (w 0x190e2828e6a8b23 0x2c9a46ec38d065d 0x43c1a049698a0e 0x2bf62af887e946f) (w 0x2c1e2f483cb1591 0x1e32595c4d70ded 0x173c292478d8f8e 0x28ac2b18e34968f))) (q (q (w 0x2eae4fb8757013e 0x102a5dac44508d9 0x12d42334bb7840e 0x2f2609e854700ce) (w 0x3f4076852108fe 0x19c23f4be58886 0x12d4391846d018a 0x325e22185470a96)) (q (w 0x327e09e81330835 0x2f942958439192e 0x15442ab8a2709fe 0x16e42e581d91322) (w 0x28ac04e89930e92 0x26465d58923013e 0x10e464f8b271c9d 0x2eac491852b145e))))) (q (q (q (q (w 0x155c51384ff0aa2 0x11aa4c9c09f1456 0x148420d80670896 0x2eac49180fd01da) (w 0x28ac2ab8a270aa2 0x112c20d4be5813e 0x27464f854b018a 0x28ca64bcbab1246)) (q (w 0x325c03886811c72 0x28bc389871b0a3e 0x289c27f8be51326 0x27c51585510aae) (w 0x1d5c3b98bab1246 0x264451f873513ee 0x26462f586308a3f 0x38ba4c9cba30de9))) (q (q (w 0x1d5c04f8a2b0a3e 0x1c6c64b451f93ee 0x147c29385290872 0x64c4fb4be589fe) (w 0x2e1c20d4c97947e 0x2f9407e80ed193e 0x13fc64b8bab1246 0x27dc3ab8e131446)) (q (w 0x2b1404f8a2b147e 0x106c6fe8a268837 0x27c5158a3f0e6a 0x392c515441b93ee) (w 0x2f845214a3f813e 0x2834308837d041e 0x98c1b185930f42 0x19cc33d85050e2e)))) (q (q (q (w 0x1b8c37581d91202 0x11246ac84d709da 0x28ec353807b0ae2 0x270c51986870ed2) (w 0x21b434486810eea 0x28ac04e84230842 0x2eac4918757013e 0x28fc513841b0a3e)) (q (w 0x2764fb83150e6e 0x98c593810f0685 0x1b8c0ec867b0a0a 0x15c42248d5909ae) (w 0x1a1c51d86a700f6 0x248c3ab86891386 0x27dc18a841b1756 0x289c3b4809d108a))) (q (q (w 0x383204ece4f147e 0x27c51587c715aa 0x27dc20d851f0eae 0x27c7058a2a83b3) (w 0x81c5ef49018eae 0x1e944a480fb0716 0x27c51587491d2a 0x106c28f8bab1246)) (q (w 0x27dc18a8a3f144e 0x1d5c04f8a2b1c1a 0x2740ec8a430796 0x2402562c9f70e6e) (w 0x307a480c9f70e6e 0x14a44a480c7040e 0x1d242b584ff1d2a 0x2b141be89011446)))))) (q (q (q (q (q (w 0x248c04f8a2b0796 0x289c20d851f1756 0x290c4fb8315147e 0x76639b809d03b2) (w 0x1e7406380fb115d 0x1d242b584ff0a52 0xeac4a48e031446 0x283441887a306fa)) (q (w 0x28ac21086d303b2 0x147c5d58923013e 0x28fc513841b0f16 0x2744fb83150e6e) (w 0x27e3a48b64813b 0x2d9204ec09d1bdd 0x270a07dc0ff0ad6 0x2744ef868906c2))) (q (q (w 0x2765178bab1246 0x15220ecc3bf069d 0x1cec5cf441b8a0a 0x20c63aa8b168a3f) (w 0x1db41a748af8aae 0x25263aa8b1a9203 0x13a44efc07b08dd 0x17043a4852493ef)) (q (w 0x17043e48ad4941b 0x28fe1ad8e2c9457 0x319a562c47b0c41 0x182c6a64b658eda) (w 0x28fe51f809c970f 0xd3a5d5c76718a5 0x248a5efc76707f6 0x38b25f2ca3f1bda)))) (q (q (q (w 0x28cc6fa8a3b1a8a 0x1d443a98a271486 0x28ee04e8e370eaa 0x11946c2849d0879) (w 0x11dc26d8d9298a7 0x2b341a14c678f9a 0x3c00c88a2992f 0x33b264fca51002a)) (q (w 0x114c6c84cbb87ea 0x33763b485470a92 0x2f845ed862917e9 0x1b3a314c3cb0eee) (w 0x13422a42db85b6 0x1b3e232846f0976 0x168c60881f11831 0x33b63b186729833))) (q (q (w 0x3426249857b08e9 0x19ea692c7691a85 0x23ca6a1c6bd0ec6 0x2fb26a3c20f03fa) (w 0x1bec1a04bed841a 0x3843f74d4d8e02 0x644664d9181a2 0x364e499800f002a)) (q (w 0x2b4e2da850515a5 0x369e26a84df0029 0xd026d9cb911b75 0x2ae40908761159a) (w 0xdc41574dbb956e 0x376e3d0879d058a 0x35be547800f1add 0x37e26f4c5570c61))))) (q (q (q (q (w 0x14146ce4def83d6 0xe645e94d9d8eca 0x1d547144bd38eee 0x4fc2b785469be3) (w 0x2cbe2df8b2e9be7 0x1e4a6fac72b0e2e 0x2df41cb832f0572 0x17a45e14e01957e)) (q (w 0x8fc46e4e038796 0xe3460e88dd8476 0x102260ec9850e82 0x1d0446e4e0d90a6) (w 0x1dcc37e8cb091bb 0x23b63a8888911da 0x23b429b86ff0ee5 0x23b62fc855b0ea2))) (q (q (w 0x236a711c6811345 0x257246dc5a70726 0x15a46bb4e258296 0x37ce3038df29aef) (w 0x102a714ce23134d 0x1ce410083931b3e 0x23b26cfc5ab0ac2 0x2d744d148ed8236)) (q (w 0x38be0f7840a9c5b 0x1bca718c57715d1 0x1a244d14e3389d2 0xd4c71bc9811c6b) (w 0x217e42f88be9c73 0x2c245fc59517f1 0x14da5fcc4ef045a 0x1840b44b2d965a)))) (q (q (q (w 0x64007885080c3 0x13540074e41938a 0x194432685c50b6a 0x181c3fa4e479356) (w 0x379c4dc83bf0eca 0x1d5c11f823d17ba 0x393634389a29c97 0x39463e98e4f9362)) (q (w 0x21425d2c60f1749 0x3c72ac0150032 0x396e1b08e369cb3 0x392c1a181211335) (w 0x392e3ab823f047a 0x262472d8e15122d 0x1a465b4e5d9c72 0x26044d389b110a2))) (q (q (w 0x1a24340868701e6 0x13fc6bb89a3197e 0x32fa730c5730e96 0x58c29b80c709e2) (w 0x194c32481e90bbe 0x13a472744f18b82 0x266c2ad812109e2 0x1d5c3a585731cc2)) (q (w 0x392c42488891026 0x262472d89171ca2 0x13c672e89971c72 0x2634344835d1301) (w 0x38b2278c9a309e2 0x158c71c89890eae 0x13c6278899f122e 0x379c4ae83bf19f1))))))) (q (q (q (q (q (q (w 0x392e11f823d1a92 0x397635e8763189d 0x2142278ce5b09e1 0x34946bb813d0266) (w 0x15744cd8917132e 0x2f72730c5570ac6 0x266a731c23f047a 0xd0c4dc81211c96)) (q (w 0x392e11f823d17ba 0x26ac30986191cb1 0x39c62ad87729ccb 0x1cd43ab8e5b122e) (w 0x38e44c484f1136a 0x26e43bb80ac9cb7 0x8fc11e85df0c0e 0x38e44c484f1136a))) (q (q (w 0x38a2056ce5b1336 0x267c4cb80ad1aae 0x245c3b985630ac2 0x13c44da87350eae) (w 0x396c4cd8e391312 0x267c73087729cef 0x13c44da87350eae 0x13c67148e391312)) (q (w 0x4f439583611b01 0x38a43b485470a8a 0x39dc72d899b0ade 0x112471c84f1015a) (w 0x2b672d899b1c52 0x2632278c26d199d 0x2b671b80ad06ba 0x2602667cb671311)))) (q (q (q (w 0xe344c6868906c6 0x268c19780ad130a 0x26143a0823b047e 0x39626c0cb7d015a) (w 0x38e64d585cd0b76 0x2b44c287410ee5 0x245c730c55b1cb7 0x23744c24e779b02)) (q (w 0x1b0c59548dd815a 0x9c422686789657 0x1445a28e4e9cf3 0x5e405e80fd10a2) (w 0x183c03d81e303ca 0x15442ab899f0436 0x300c4dc8365162e 0x265c0568985131a))) (q (q (w 0x379c1df8e61122e 0xd0c094895d021e 0x8f473b88451312 0xd8c71b4051847e) (w 0x398448b80511bcf 0x1441ad8e3680a3 0x396a028ce61122e 0x2d3a028c0510aa6)) (q (w 0x154c7164b4f8af2 0x32be2cf8cae9cb7 0xdf449e85c90f41 0x8fc199832f01be) (w 0x2b44c287470476 0x39de2e787a09cc3 0x2c6c4cf85751749 0x1444da8c031372))))) (q (q (q (q (w 0x261439d8e5b132e 0xd0c094895d015a 0x39625d2c23f047a 0x19345c2860d0c06) (w 0x26ac2ba85c10ca6 0x3a0e3628cc29cf7 0x267c742c5571c59 0x2e944c682191cf6)) (q (w 0x8f41a1812912ba 0x26d472d8997047e 0x2c6c4cf421980a2 0x1444da87d7174b) (w 0x3a5e05689850e76 0x5e2638c2fb18e1 0x1f245d24e9d80f6 0x3a5c4c68c031372))) (q (q (w 0x1444da823d0432 0x245c05689850e76 0x3946728899e8433 0x1444da87730aae) (w 0x3a5e05689850e76 0x15d42e083eb197d 0x3a5c5d283eb8e92 0x1a4c19780c706fa)) (q (w 0x8fc10c884516fa 0x26d472d89970476 0x2b44c2873b00a2 0x198c4d14219922e) (w 0x194a331c42d0d3e 0x8bc2aa8693896a 0xe2c24e898d002a 0x1e0c428893d141a)))) (q (q (q (w 0x3f407c80ed0e4e 0xdf41f58ddd0f42 0x1d2405689851356 0x27e21f5c5c10aea) (w 0xf4420545558f06 0x18044d58e409bbb 0x39043538e4e9c83 0x2e446d987f5097e)) (q (w 0x1d9c5a08ad5058a 0x17043a489ab0472 0x39ee10d8e7a9c83 0x7e432984eb11e9) (w 0x39ec4ae8ddd03d2 0xd644c68e411372 0xfac1978b7d10aa 0x3a144cf85750b82))) (q (q (w 0x1444da823b047e 0x261439d8e5b132e 0x8644c48917015a 0x1a2c1ad89809cb7) (w 0x1444da87d31362 0x396c10c8989122e 0x86624785b080a3 0x261439d80511749)) (q (w 0x1cec7384051815a 0x14405689850b63 0x13a42b9865280a3 0x12a43848bfc974b) (w 0x1d540284e5b8bda 0x30760568c1c80a3 0x31860638c611279 0x2dae5b5861b12b9)))))) (q (q (q (q (q (w 0x267a73dc5a109ed 0x269c2ae8d5909d2 0x38dc3408b1700de 0x261409e813310a2) (w 0x1d5c028899b015a 0x2c9c4d3406f9312 0x266c0378e858d02 0x9c72a406f80a2)) (q (w 0x26ac2e482250bfe 0x3a12013c0511336 0x1a1c4d8806f027e 0x268c38c80511336) (w 0x3962037c749132e 0x4cc4b44e559356 0x26243ab83429cb3 0x8fc11e810f027e))) (q (q (w 0x265a742c0511336 0xf840134e419c82 0x15242e482250c0a 0x37c38e8727127a) (w 0x266c1f589971cc2 0xcbc1be833300a2 0x2b44c2873b0476 0x15744cb4027847e)) (q (w 0x267c49e8e950ee6 0x2df419780270716 0x8f43ab8c01108a 0x1444cd823b047e) (w 0xf8605689850e76 0x24f42ae8e95132d 0xcbc013838b133e 0x1444cd823b047e)))) (q (q (q (w 0x9e05689850e76 0x3a4c49e838b176d 0x26142ae899709fe 0x3a5e028899b015a) (w 0x23d44ae84ef1641 0x102c0f4820503de 0x266c05689850716 0x8945a748f580a2)) (q (w 0x24f4751c5c91d43 0x215474b899f11ea 0x2634716802716fa 0x9e0378e4f1bce) (w 0x185c6ed84971ca9 0x1eec3088c2307f2 0x1e0435e8e5d1b66 0x1d443a989b9134e))) (q (q (w 0x266c3b689ab0472 0xf844c4802700a2 0x379c4c68e4f00de 0x20fc4508c42804f) (w 0x172c197893d132e 0x2cd43ce837d180a 0x267c72a81fd0d4e 0x185c308895d0d8a)) (q (w 0x1e0467c8c4f0c0e 0x26ac11c823f0eca 0x1cec028899b0476 0xf862ef80ad130a) (w 0x2df417582070fc5 0x174419786f9127a 0x1e7c3ce837d092e 0x261439d823b047e))))) (q (q (w 0xc2a1fcc6a7015a 0x139c16b87a30576 0x19c41d68c6f092e 0x152c1a7835b00ae) (w 0xfe439287270e52 0x39943b6899f0d4e 0xf2c4ae89890c12 0x26ac1f089b907a2)) (w 0x393c03780511336 0x379c4c68027077e 0x75b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,77380587480699206432702499),(23,11275640973),(40,712739),(46,815204864639705113),(48,84628054184646193696636945),(50,9408947495606859612326),(53,7674552683927042113669),(54,7674638256169058181253),(55,1139545410395906083),(65,9408979023552426025150),(69,4462669916623847844076646281920645),(70,108313439240333),(71,1067447680156934276),(72,26125523834744210752942738446213621525698821931025),(73,287228385538451353318900097044),(75,38884340957047103400135936313234882695),(78,1491011),(79,9335043411976740577428),(86,1482787),(87,1153061708313116883),(92,129660319644891343849947155),(97,11806208975238779363353),(102,1382790497486574173689316830798016512346079236),(115,1703885830509216145507382959587332),(117,968373436022988947),(123,11363716799950899027988),(125,9003002018100078354585),(134,628941550262556261794629034137),(142,119988322814686348131360772),(169,9003002018649833898131),(170,1335337),(182,130857387614374),(190,9372081014208897974367),(191,1144019871287582878),(201,14563647543),(205,972891882010108039),(206,8191327264457945718919),(214,9335065929974877429893),(216,837758051981418645),(219,68010268680583500598075549),(229,287228385649131817761157406740),(236,9076622340864584368191),(267,7969709596305985274001),(268,105181121517887267174752284),(273,725165861937872960),(297,10773348923201055662084),(300,77380144857966262831538351),(302,94569275629700),(303,98967322140804),(304,98967590576260),(307,11437445232199360462895),(309,10847144907794660253702),(315,819750800968704134),(316,1035927981531660455),(317,1035923583082487942),(318,1035927981531652230),(334,14794766160564486242338),(350,5192923329947815094563755007525026),(365,1144046262788145329),(371,131401304367238),(404,837769598330101906),(406,1387141674136010772),(410,3514653),(414,1396149973036613654),(418,6715317457704702353462),(438,2555846072693576652367855465283614),(439,130870721258093759498174490),(442,8302034753247350726816),(443,77379554490087314904318097),(444,2353026939601072224699008168525844),(449,9076883578784056795311),(461,8633945525139679756445),(463,8633927506343123763357),(467,77380661420849020926410911),(470,77380587512259038642618403),(475,9298023808193998979227),(476,1135012671898681500),(477,9298023808193663434908),(478,6752265019837868179496),(481,1148557009375109293),(486,14362001449),(494,9003002018649834405909),(497,9408893426020367302818),(501,77380587521264588629188643),(502,1720444882952806462),(515,11400380605617169367072),(525,9076798003793396162710),(526,8389320729),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,3791284592382776944835789979695616435442204676),(536,102762421323925919113617413),(537,1459221259950268420),(542,116561924366468),(544,1468229558850871302),(552,68010194893607205894095007),(554,1035945575865442438),(570,15053020595190753755202),(572,923326993851793540),(575,932334193106534532),(578,986377388634980484),(580,119860593524899),(582,981902380337037398),(584,2271899778577775274351287710793772),(591,7564052382712138514580),(597,12986944727638820380704),(609,9408924972110560551080),(617,277330608654923736974124138512),(632,9076883578782177681577),(634,9371963921168879042662),(635,37782326460230224746815508),(638,14757800630218742456338),(653,12544200349672429617172),(655,64877025206325),(659,990910679573102740),(663,9261364524272049627284),(666,12617996333166656798742),(669,10367493556174091501590),(675,999917878962077846),(678,123709488226454),(682,77380587606847829453791436),(706,74357940935342691024781490),(711,69827377668121),(712,93696437024588977114857494),(715,42374213577183544972411760654457045159),(728,64877024944153),(747,1135030266232471708),(750,11275132968),(753,106390158035981287140098077),(758,7748752016770491319457928652120096),(788,2576175539736011218851536233185318),(800,93091568137790504300855325),(801,9076798003793396162695),(810,1769970735361318978),(811,1884387),(814,106692315789482540342640725),(817,107603142589665839719677987),(824,131404995559591),(841,77379554494593114159308960),(842,1720444884563615838),(848,114852565098911132782338093),(850,13429734148748914294828),(855,131957301805228),(856,138554371571884),(861,13503521126143398363182),(870,1080995317645164718),(871,8818579613909079687364),(872,1144045712428351662),(904,9445881516150522306720),(958,14093884494344469831742),(966,42374274424413263064541129182150934687),(977,1153060608667254972),(979,12618009843414641926169),(984,1720444884026638398),(985,15237582613718174720022),(992,1153061708313116862),(993,14093884498192089202719),(1007,5172638446277916354218360879710398),(1008,14351864145614343290884),(1010,14499438098204019703812),(1011,14647012050793696116740),(1012,4612082381927397867549),(1013,14499618255385133416482),(1014,14942159955973048942596),(1015,15089733908562725355524),(1016,75566055071195379098968221),(1017,15385147574505182036028),(1018,9445881522749001416894),(1019,972895731106373767),(1020,3547445),(1021,15237542059880044871702),(1023,3481873),(1024,14352044320389790793794),(1026,3219733),(1027,9408947493957323702462),(1028,3318037),(1032,3449113),(1033,3514649),(1034,3547417),(1035,3350811),(1036,77380587633858429953278036),(1037,3547421),(1038,3383583),(1039,3514655),(1040,9076770979996205965462),(1041,3252517),(1043,3186983),(1046,14499618272979467206722),(1047,14610298719827390726178),(1048,5906292789),(1049,14905446625006743552034),(1050,15089914065743839068194),(1052,2531609),(1053,84628054184646193696653329),(1056,7969952820926124441736),(1057,292173496603584993958035767328),(1059,3137847),(1061,3547447),(1062,14942340130748496445506),(1063,7969961827575153287318),(1064,80273342496803),(1070,3547457),(1071,3006791),(1072,3318085),(1073,14647120165776485146642),(1074,3318087),(1075,3285353),(1076,1837524729771876418),(1077,14610298737421724516418),(1078,126035018231867610875183154),(1079,127243944051482240049889330),(1080,130568490055422470280331314),(1081,1040453574210543826),(1083,80273342496875),(1084,756685010740740136),(1085,11806208975238779346969),(1086,3416405),(1087,37782326460230225082359833),(1088,4259615216634865394156568640973637368391499810),(1089,631423777865834847792350462114),(1090,2393564522011669832017055712542742),(1091,3449175),(1092,3514711),(1093,7969714099905612644487),(1097,1098999269787607188),(1099,12950091770787864870978),(1100,80273342496868),(1103,631423777865852868787929751714),(1104,3514721),(1105,954843394345042004),(1107,864771401797632064),(1108,1134987379439861884),(1109,3449189),(1110,3481957),(1111,6510272565),(1112,3383655),(1115,1143994578694602878),(1119,14020592970635370512500),(1120,1080944183911415920),(1122,963850593599782998),(1123,124826092412252981700476978),(1124,819735405523927094),(1125,1035908187637710950),(1126,684627416702812184),(1127,1008886589873487968),(1128,810728206269186100),(1129,657604719426961424),(1130,5192928284428313607168195896295572),(1131,8892371098751481356423),(1133,2535603292888472296341775363342365),(1134,169333179818019),(1138,3137845),(1139,76472860098353092971626630),(1142,572004985794191385),(1146,6491004971314731289791703638368285),(1147,1134992872366907445),(1152,7932955736241568268438),(1153,7268841412844082880644),(1170,93696104843584061894443039),(1188,7785422935),(1189,1040455772025577641),(1204,1040450275608019091),(1205,711649014467035166),(1214,9297978755151536250903),(1224,106389051208817217095598111),(1225,633902378027517763353822347440),(1226,14130737419306098114582),(1238,4686035992508094652447),(1250,9408893443614701092999),(1263,972891881876037785),(1264,77380587633871627382128813),(1275,8892344072204572762265),(1276,77380587633871627583455436),(1286,9335065929974743187652),(1287,77380587588825184338616468),(1298,11437553330685045284895),(1300,7859069664260307075112),(1301,1148557009039925461),(1302,1736821),(1304,9445881516151260635312),(1306,5192928284428498061084938158391454),(1307,11437661434119002185778),(1308,1144014365272825887),(1309,1777731),(1310,16107601972),(1311,1253443),(1312,17047617662),(1314,16107618358),(1352,1711506404651393084),(1359,11806208974138932191261),(1360,1008923976489705526),(1361,7919566933),(1362,123159665344601),(1363,240188780625111979652970348552),(1364,14093884498194169839678),(1365,14093884498192558907423),(1366,103367511432038939215175702),(1367,15053047628335000698926),(1368,77077323026176458423279776),(1369,11363577188362450542617),(1370,9408812373322977894598),(1371,3383639),(1372,3383607),(1373,9335065929974743187604),(1374,14093884498192760234015),(1375,3416445),(1376,11363716799950899028004),(1377,130857387319462),(1378,9371954918370355814558),(1379,13023973324872827199510),(1380,12655038443398636167190),(1381,8302039248048467902494),(1382,12617996333166656643094),(1383,16913399932),(1384,11437512784544503603222),(1385,1139534415481462938),(1386,9445881522748330311893),(1387,9408839395470833500310),(1388,9408812373322977501337),(1389,3383679),(1390,3137917),(1391,314474553190408551085539557407),(1392,73751411787513494880026761),(1393,689133764974657566),(1394,314474553190408538990576066592),(1395,9002984002601855647877),(1396,972894631594729605),(1397,93091568025196665124397081),(1398,9445872512251077689564),(1399,8389574744),(1400,9408979022452780179644),(1401,8117540287063797440665),(1402,76473782561664168978030773),(1403,309521886338974364513270726688),(1404,9408947493956987871391),(1405,869283249036984350),(1406,37782510945685360687357977),(1407,9408979020803512697013),(1408,1148557007965921461),(1409,2287643992259098345492),(1410,2576168112700718175857000131002400),(1411,103670074941846170930438166),(1412,12986944728738264907808),(1413,5192928280801277920932169986097311),(1414,119307280056404),(1415,3449141),(1416,119307280056406),(1417,7932847631706153353351),(1418,2548021),(1419,7919566901),(1420,2352999702804366491168061698342932),(1421,64878971461719),(1422,84116934934568),(1423,35187996295192),(1424,77379554463065167451390111),(1425,68309917077839400690581528),(1426,2629941),(1427,1040450275608510614),(1428,3121493),(1429,1153061708514320560),(1430,7748727257969558001869394706882582),(1431,9003024536647971258573),(1432,1144033612632408160),(1433,14093884498194169970750),(1434,9445881522748867313852),(1435,1013428677843869831),(1436,14093884496543291547703),(1437,11437512798838624542742),(1438,11806488200064943972400),(1439,3137857),(1440,9408979022453115945148),(1441,15033229408),(1442,1085491219751551112),(1443,76473561074627897156206749),(1444,2629943),(1445,689132662241525788),(1446,990910679573176468),(1447,9445818456959310102681),(1448,1148557007496159389),(1449,1441256888481480736),(1450,2150158270771006118241827568320546),(1451,77078356138432821710004386),(1452,968383332164452484),(1453,9445872513898734330044),(1454,7919673432),(1455,9408852908469007302810),(1456,9445872513898734166197),(1457,9076901584935490994326),(1458,8191327264458348617878),(1459,7785349175),(1460,9445872513898734067869),(1461,6288178400908924340946831310872606),(1462,963854438668599336),(1463,65287861030954679275782280),(1464,5906030645),(1465,93696104730988573517668377),(1466,9335025395928627650708),(1467,6198831174628346757150),(1468,84116263829544),(1469,118761014739080),(1470,3416373),(1471,9445872508950931939516),(1472,9445872508949925167261),(1473,10367592619970448998420),(1474,77380587498748243787522253),(1475,77380661434359820882550991),(1476,972894631258988691),(1477,10201473048),(1478,16107372568),(1479,1071983718196240553),(1480,9408893424920318804130),(1481,1724914395571945504),(1482,3514709),(1483,881459251432467179377820729368),(1484,6641553030194527731764),(1485,7895931627206777421888),(1486,725165861937872926),(1487,64878971379797),(1488,9445881516150522241214),(1489,1153061706366836926),(1490,9445818456959310536864),(1491,68010047053911997807755400),(1492,8302007728899599098006),(1493,9408965508355497320607),(1494,712789),(1495,77380587521269540660576461),(1496,1148557008301629628),(1497,77380661308242536426627225),(1498,1040450275138723976),(1499,11806353092076257116189),(1500,1144045712428294318),(1501,8892402623948336406704),(1502,9445818464105330745541),(1503,633896030576569881606447734944),(1504,9224371956933029240979),(1505,7748727257969557929808502066757654),(1506,2287643992258964013076),(1507,12618009847264073793558),(1508,65289927291495658212761735),(1509,3121461),(1510,37783433305389451108917273),(1511,11400650854583918886972),(1512,309521886338902304169849552916),(1513,114852638899398225428914205),(1514,972894631258988692),(1515,7969714099905612644497),(1516,2576175541550174941234547688718396),(1517,2576175539735826751410799137669158),(1518,11437553318590417354790),(1519,9408663734191356371094),(1520,38385793119740276106379296),(1521,314474553190408538990710325280),(1522,7919542339),(1523,53330005368857),(1524,309521886338902304169849667620),(1525,11363716812595618291732),(1526,711652310518341665),(1527,2271904730338006202848682145497134),(1528,11806488217657465503775),(1529,9445881522749001547998),(1530,38387896201690914952200230),(1531,9261373529272213880982),(1532,72846082459332233862955144),(1533,9335106447525834768546),(1534,103367843486943064869191750),(1535,1139531116677685405),(1536,11437512784544503603238),(1537,11437553318590417379366),(1538,9335106447525364908189),(1539,2576168112700238546999185020272672),(1540,314474552489432276835339001887),(1541,12654997889560707645462),(1542,72845455238512379174199438),(1543,76473634987712128990462130),(1544,102762273731957281459183645),(1545,14020097521899197399100),(1546,38388006895662307465281567),(1547,8523368657784919343254),(1548,240188780625134525140777033757),(1549,309521886338924824917369421853),(1550,562985691710251040),(1551,287221736446443471758726266900),(1552,77380144857956366622785709),(1553,1153054011731607725),(1554,314466089824209518745889587232),(1555,11474298200596664598550),(1556,77380550699847784580382924),(1557,100067437764742),(1558,1148555905367113890),(1559,8117414155484147056661),(1560,810733700538114069),(1561,70730683680981960566825122),(1562,84628054144112147782762501),(1563,37783322674486047780020244),(1564,9408830389920510238877),(1565,11363577184513824161817),(1566,314463369482712331315556114457),(1567,14093884494344268267571),(1568,2793753),(1570,9445881518350417797303),(1571,2352987321590326626475598363672596),(1572,1387155418031349785),(1573,9408947493956786569375),(1574,9224227824150620070042),(1575,9445881522749001547966),(1576,6715326459403781218327),(1577,1067471873171390662),(1578,15790975927630359339028),(1579,8191210140627843006487),(1580,75566940623001156706558099),(1581,7859137221553789517971),(1582,68010194893611054251901087),(1583,8523260544995784310824),(1584,626471412323351733492840103957),(1585,93696104744499372399837215),(1586,287221736446443471758726299680),(1587,9408974517204825153743),(1588,68725987008567),(1589,9002984003701568995476),(1590,14093884498192089227295),(1591,1153054011731583152),(1592,62870599741582824055120008),(1593,102763306749625409193877524),(1594,74357239914028594649227462),(1595,9076811514592278274246),(1596,9076770979995400192147),(1597,972895730301067411),(1598,9408965501208202059959),(1599,14093884498192089145375),(1600,9445746396616225038496),(1601,9445872500154570481824),(1602,77380144799408473029337248),(1603,77379554476576516559077533),(1604,75564874335441879278280861),(1605,10200883224),(1606,9076811516241478590614),(1607,534852968419571580972435554436),(1608,16913170549),(1609,968391031027835033),(1610,1108012517093875847),(1611,6937351642940008283642415102083094),(1612,1720444884831944766),(1613,8781690634858913120422),(1614,38388006850631808615448607),(1615,981901280825409620),(1616,1153054011731746992),(1617,1148548762367180966),(1618,9408852906269715513494),(1619,9445881516150924902576),(1620,16107044905),(1621,1966121),(1622,8855256897381701705751),(1623,106389641527145573804253216),(1624,14093884496542821785631),(1625,114852565098911130903347229),(1626,1040450275138142343),(1627,8892371098751481217159),(1628,9408852906269715611798),(1629,77078245219249011094184093),(1630,15237582629114894598206),(1631,76473561115161943271424148),(1632,12080021545),(1633,9335106449725394895010),(1634,126455917215785),(1635,633902378211998707192077582498),(1636,9298194926832661831741),(1637,9445881518899099295807),(1638,8523776088),(1639,100063343476771),(1640,16107864148),(1641,16108011621),(1642,810733703222796349),(1643,2064501),(1644,77380144799411771899838671),(1645,77380661380305079072653519),(1646,69823657410009289765077124),(1647,1474677),(1648,633902378470248622275396542674),(1649,9076870067985174683817),(1650,77078097884011393944314025),(1651,14094388902452215595070),(1652,40545916476978538768645344258031812756),(1653,8892402622299001897102),(1654,1148548762367180998),(1655,9445872510600199241851),(1656,14228045912),(1657,7932901679850289528979),(1658,968373436358566035),(1659,11437512784544503349267),(1661,5192928284428498142170624588177614),(1662,131957301944492),(1663,19275672138467954986321925487148113945),(1664,9445872510600199241915),(1665,1148557007630377119),(1666,9445881516150924878000),(1667,990910129817165981),(1668,123314455468334038047637570),(1669,73752592536779443454517405),(1670,9335025395928627847325),(1671,77380587633871627382005948),(1672,1148536666665402575),(1673,9335151498367663227085),(1674,76774722469722402436710526),(1675,1144034165945630846),(1676,999917878961758343),(1677,14020088509750529458235),(1678,9408965508355497582782),(1679,9445872506202152771741),(1680,9408979022453853921468),(1681,604172774547398091968487817364),(1682,127008023158934),(1683,1108007568553975958),(1684,9408979023553701462238),(1685,9408979020803647135934),(1686,9298127387684947132540),(1687,631423777865834852740958265506),(1688,9445881522748330090677),(1689,77380587498732848476881044),(1690,77380587498735597255950484),(1691,1720444882952659003),(1692,134702322122836),(1693,130857387704535),(1694,1148550411634622679),(1695,70730204155725630730969234),(1696,1053962173398220900),(1697,1148550411634393254),(1698,9408924972110090526889),(1699,711647912471830561),(1700,93696104699460626340372505),(1701,5111771402567281864138860839272596),(1702,1396180210076278806),(1703,77380661434358721370620077),(1704,5192928284428313647687946682671266),(1705,4949442797771027124376360593703044),(1706,70730204196258027511496836),(1707,127008492937429),(1708,1040450275608494216),(1709,42540427933790804815610302520303665314),(1710,1130538762374013094),(1711,1130538762374013126),(1712,77380661402830224773333190),(1713,1108018014988132518),(1714,14093884496544365264951),(1715,106390084249006641368006681),(1716,8892384591956164354210),(1717,74357461301979076122427542),(1718,9297978721614351212598),(1719,1080983771162443888),(1720,11843341154166113714198),(1721,77682892857730032702496934),(1722,64382642513860942950875268),(1723,118211795656837),(1724,972891882479747205),(1725,1040453574210543766),(1726,9076770979996205965471),(1727,972894081033240708),(1728,229258443071523),(1729,2576106208444387255837448571453462),(1730,118761216065669),(1731,972894081704886470),(1732,73752444949314404689027219),(1733,633902378359595187678180262094),(1734,7969930297429825085575),(1735,999917878961954951),(1736,123615801299355078483943430),(1737,981897982155882520),(1738,9445881522748665798861),(1739,93696104744499372198453273),(1740,8255340632),(1741,11806208974138261110801),(1742,1148538315999994054),(1743,37782658488101757654376473),(1744,7785472088),(1745,9002984002601856114836),(1746,114852565098911132446892085),(1747,1053966022494265479),(1748,15436415016),(1749,12986944728738130567197),(1750,9445746397715736682656),(1751,9445746394416597434527),(1752,549707643026093256057979797638),(1753,633902378470239620021729198242),(1754,1035950524204638342),(1755,6198795139782940852264),(1756,16107503656),(1757,124825059259460919809728537),(1758,6198822165229935296552),(1759,1085491219751534728),(1760,76473782561672966145056988),(1761,9335065929974743072916),(1762,77077913385045457242562722),(1763,64985961599428849659052072),(1764,74357129233564152391721113),(1765,990910679572783237),(1766,9408979023553499766974),(1767,7785255666367503343748),(1768,68010194880076613185478804),(1769,6198813158030546354216),(1770,9076770979996407218326),(1771,7859128219301800099880),(1772,756688306792243240),(1773,5192923331761572821935160869372066),(1774,11806488200064943783967),(1775,1153054011597529264),(1776,8523849816),(1777,9445818456959444779168),(1778,9445818456959444770976),(1779,12953264163),(1780,12986944728738600509472),(1781,7785349207),(1782,7919542297),(1783,84628054238688839737745430),(1784,6510272597),(1785,9408852905718818726041),(1786,1022440824968487117),(1787,9003002018649834406021),(1788,84628054238689389493559318),(1789,84628386437726844896854036),(1790,63778184683575),(1791,72845455238512378637287560),(1792,126035128903311656718057517),(1793,63477573697286618671671713373337608214),(1794,9445881516150320775343),(1795,14563590260),(1796,64878971363353),(1797,64878971461717),(1798,1855518784765788208),(1799,8302025742199402438809),(1800,292173496603584993957834391574),(1801,68727396376661),(1802,5704704025),(1803,64877696294965),(1804,1108016365720846543),(1805,9445818456959444811991),(1806,15200409883701489688605),(1807,140203236540623),(1808,7785340953),(1809,843811),(1810,968374535332323358),(1811,549711876332749477534313398420),(1812,1884195),(1813,8389328951),(1814,7919566883),(1815,11806208975238779363357),(1816,959382181498790021),(1817,1085498367919530160),(1818,335907),(1819,1376291),(1820,995412629462949923),(1821,64878971461657),(1822,64877696032793),(1823,6778716215),(1824,77380661434348272116989987),(1825,14093884498192558989367),(1826,9445881521099398504670),(1827,633901772974240077088220553251),(1828,9445881516149314142367),(1829,767600204943975068495520227353),(1830,925731),(1831,1966115),(1832,141304223498275),(1833,1148536116774953113),(1834,119860593524771),(1835,5906276407),(1836,1040450275608043667),(1837,520009949623907065356184682592640187359264),(1838,9445881522748665946302),(1839,8302025743849005637792),(1840,762648444787428120964436238371),(1841,1396185707835744291),(1843,9335178530960543547549),(1844,633901773564549397699542696112),(1845,9076798002144061571207),(1846,77078245480487479248666783),(1847,93696437024583479422345241),(1848,64878971379737),(1849,131957301747884),(1850,8191327264457945768071),(1851,77380587633871625771253917),(1852,1108012517094137991),(1853,37782510927670961842331668),(1854,74356907868128918665224327),(1855,77379554490089514531545245),(1856,126039777491838627939500082),(1857,631425893486041697988612956322),(1858,170434571198499),(1859,115457101809195093984813111),(1860,11363757332347545362452),(1861,93091568047714663261249556),(1862,1139529467276443853),(1863,139102651064525),(1864,8255357016),(1865,9335025395928627650713),(1866,1139528917520195737),(1867,6490997536116052337856846410268707),(1868,1085486271345229960),(1869,972895730770444423),(1870,7969754636150751019156),(1871,9002997515050206584980),(1872,9445818456959310078105),(1873,9445872508951267090585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e41f0c7511c59 0x9c1df8e4f1a56 0xfe6028899b075a 0x15744cf821b1c8d) (w 0x265c02b885107f2 0x1cbc27f8507069e 0x25744c4876d0a92 0x151c4dc83d10796)) (q (w 0x9c1df83ad1a56 0x1444cd8de7131a 0x3a0473040279c9e 0x9041f589970a1e) (w 0x8ec5be832f0666 0x8fc05689850e76 0xfae27f8ae6875b 0xeb44cf855d132e))) (q (q (w 0xccc06380511336 0x261411f873b16fa 0x1d5c3b9823b015a 0x3a144c48851108a) (w 0x9c09f813d0266 0x1cec028899b00de 0x266c2b880ad130a 0x157c3b9402780a2)) (q (w 0x17242e7899f132e 0x1be05689850e76 0x269c4c0844909e1 0x1a04344876d1362) (w 0x2ae472589890d0e 0x3014197898d106e 0x8e411f837d0756 0x1444cd823b1356)))) (q (q (q (w 0x261401389170e76 0xde21d6c9a3015a 0x32fc29280c7085a 0x267c4cb84ff0e92) (w 0x38b42a885630ac2 0x268c1d687a30d3e 0x90411d823f00de 0x245c39d80511336)) (q (w 0x1be0568985004e 0xdf44cb87491ced 0x8ec11f832f1892 0xde605689850e76) (w 0x26c435486bd1b65 0xeb64d582391c9a 0x158c2b08e41133d 0xeb61d6879c87f3))) (q (q (w 0x1d5c4c487490b9e 0x26e43c08753134e 0xeb44d344e78ea2 0x36c28a85950ea6) (w 0x265c05689850e76 0x20fc5ca870509ce 0x26e43c0837907f2 0x245c3ab89890ea2)) (q (w 0x33947274379804e 0x38d44c083790e2e 0x1d4c4c489b9134e 0x1bc3a787570ea2) (w 0x26c46a2898080df 0x1444cd86870d12 0xeb635487a286f3 0xfe635384e30df1))))) (q (q (q (q (w 0x355408480bb0a95 0x17046fb8cbf1a26 0x1dcc2a88561132e 0x1444cd89ab0472) (w 0x9c48b806f0e76 0x1c743a880ad130a 0x8e63c187270e2a 0x1d440568e3d1309)) (q (w 0x1494331879c89cf 0x265c27f87490b82 0x266c12085510ac2 0xccc41e88ad00a2) (w 0x8e411d823f0e76 0x24f406a84e7133e 0x245c056898500de 0x1cec3a88773004e))) (q (q (w 0x21ea11cc0ad130a 0x262463e898d0716 0x181c3fa83bf1606 0xccc5be8855047a) (w 0x245c037893d01aa 0x261411f873b004e 0x266c3b2823b015a 0x8e44dc878100a2)) (q (w 0x269c69289968473 0x1dcc38287531822 0x158c1018163021e 0x204c5ca8239133e) (w 0x24f406a8333107e 0x8fc013891700de 0x1cec028899b0476 0x2c9a013c0ad130a)))) (q (q (q (w 0x13bc328406f8ae2 0x159c65f4239845a 0x31c4cb84ff0e92 0x8ec11f83331892) (w 0x261439d80511336 0xeac5c044f1815a 0x9e01389b48ba3 0x103c35982eb0de1)) (q (w 0x189c316869f0f56 0x1ddc60987730f1e 0x26141c6873b0ea2 0x215441b8adb015a) (w 0x23743fc88e316fa 0x34947144663804e 0x245c4cb8e850fc7 0x266c3b985630aba))) (q (q (w 0x2b44c2873b00a2 0x245c7428d24907b 0x21ee028899b0ac6 0xde64d383791345) (w 0x1d5c456c7531312 0x26060568985162e 0x103c35982eb18dd 0x10fc0fe87530cda)) (q (w 0x25744d386111caa 0x21ec6938d110a96 0x265c7428e5309fe 0x15442b1855d122e) (w 0x198c4dc87651302 0x1444cd8241047a 0x2ae40568985071a 0x2df442a88371162)))))) (q (q (q (q (q (w 0x1e42331c02711ba 0x7a42ca8c1d1996 0x1d943038de50c92 0xe3439d80511336) (w 0x1fe447180ad130a 0x267c274802711ba 0x3894692466d8cc6 0x22442d788f507a2)) (q (w 0x14342be899710c6 0x1e3c46389890926 0x1d443bb8e631826 0x266c1208005047e) (w 0x26141c6873b00a2 0x215441b8ab9015a 0x23743fc88e316fa 0x1544331899f004e))) (q (q (w 0x26e2002ce23134e 0x162a880050cda 0x2c5c4c087511371 0x160568985000a) (w 0x90602887111335 0x1af4286cda1134d 0x26e43b2873b0f7a 0x2614028899b07c2)) (q (w 0xfa4667457d815a 0x198e05689850e76 0x266c3a98d3d134d 0x15f4392877300a2) (w 0x1cec1f089b90cc6 0x144c680ad130a 0x269c3a9883c87c3 0x245c6c0884510f6)))) (q (q (q (w 0x15744cb80270ac6 0x16cc72a457d87c2 0x138c72a46638b7e 0x321432686530bfe) (w 0x1444cd83e10aa2 0x24f41cc8be88cdb 0x37942ff8e550b8e 0x26e43bb866d0b2a)) (q (w 0x8ec11f8241190a 0x261439d80511336 0xf842a88027015a 0x1bba120c57d133e) (w 0x1eac3c786b30d3e 0x181c4dc87510eee 0x13a4028899b0bbe 0x1fe4471883715b6))) (q (q (w 0x8ac49e8399065e 0x26342be899f0482 0x1cec11d8027000a 0x19b611f80ad130a) (w 0x35242a2876d1311 0x269c33187530886 0x2ae43368d570c92 0xcbc27484ff106e)) (q (w 0x25742b08399132e 0x8ac10f8917127a 0x15f44cf8241045e 0x266c11d823f047a) (w 0x2b44c2873b00a2 0x1544002898d004e 0x333a002ce4f07c2 0x1cec028899b027e))))) (q (q (q (q (w 0x2c5a013c0ad130a 0x1d4c1bc42418ea2 0x1dcc45689b886f3 0x245c4cf84e716e2) (w 0x1444cd85710ada 0x154405689850e76 0x267c3ec8e4e87c3 0x31822bec00509ce)) (q (w 0xd8c48b46638e92 0x1f8c4cb457d8afa 0x3942336c0511336 0x214c46e89b51d2e) (w 0x211455c83d116fa 0x4e4742802712ba 0xf8400280511336 0x267c1128e9c804f))) (q (q (w 0x24f474a89970aba 0x23743b9838b136a 0x8ec11f8837065e 0xf8439d80511336) (w 0x9c05689850ea2 0x2622013c57d131a 0x9c55c8bdd06b6 0x15f44c6823f047a)) (q (w 0x18241e8895c804f 0x1d244da87dd1552 0x177c25c8e390a52 0x26243b685490a96) (w 0x8f455c8adb17ba 0x1ea41f08005047e 0x37b44cb84ff131a 0x1c46028899b0ea2)))) (q (q (q (w 0x26d42b184f1133d 0x1cec41b88dd0ee6 0x26d2278c0ad130a 0xf440fa8c1d16ea) (w 0x2f744c4814b12ba 0x13fc2788ab90e22 0x37b406a8997127a 0x8f40638027122e)) (q (w 0xf84028899b047e 0x26142be898d0ea2 0x28344da4027815a 0xf440fa8439183a) (w 0x52c0a2895d10a2 0x265c27f83e10fee 0x1444cd87511bda 0x139c4cb899f0fc6))) (q (q (w 0x2f744c487511bda 0x1cec19988371572 0x261411e823f0476 0x139e028899b015a) (w 0x139c278c35b122d 0x20dc55c8bdd1312 0x15f44c680270666 0x1cec11d823f047a)) (q (w 0x37b2013c0ad130a 0xde601389b906f2 0x26e43b28d730009 0x9bc028899b004e) (w 0x1cec2868379132e 0x393a1bcc0ad130a 0xde42b1899f0f9a 0x13c401389b9000a))))))) (q (q (q (q (q (q (w 0x1a0c22489a686f3 0x20dc55c8e85194a 0x26d44d8898d11ba 0x267c3e487cd0fa2) (w 0x14028899b0aba 0x245c01389b907c2 0xde44c487571bda 0x2624056898516e2)) (q (w 0xe2c33144e786f2 0x8ec11f832f0666 0x2b44c283e10e76 0x266c273899709fe) (w 0x143e5898d00a2 0x2daa11dc0271372 0x8ec41b8ab918c6 0x1411e87cb131a))) (q (q (w 0x266c01389b90eca 0x1d5c056898500a2 0x139c4cb83791312 0xd0c087866c80a3) (w 0x8fc11e88371572 0x139c1bc89890eae 0x26343e78e4e815b 0x1444da80ad11ba)) (q (w 0x38dc01389b9000a 0x9e51f8922800b 0x1952028c42310d1 0x15b459b40ad8846) (w 0x8f63e38e5c8477 0x37d207dc74d01f5 0x15c472c423f8ae6 0xf863ea85d086f3)))) (q (q (q (w 0x336a273c57911ad 0x1d8c67244f18f9a 0x15f624b8b848a1b 0x2bd22e8c56d1cbd) (w 0x1a3c68446558e96 0x19b62b988e68cc7 0x319a388c7611249 0x1d045e947e38906)) (q (w 0x21463e688d4907b 0x306a434c7c919c1 0x1d8c697487b840e 0x22b63b28cfa9123) (w 0x356a458c7cf1aa1 0x1d942cb48d58e96 0x197639e865c8b2f 0x2cb246bc761192d))) (q (q (w 0x1d8c3ef48dd8eb6 0x239e3e98e688fbf 0xc4a47ac75d1c05 0x19ea188c311053e) (w 0x2242189c6770e3e 0x1d943c6467788fa 0x11ac01a8d7e8cf7 0x1a143448a768f1b)) (q (w 0x242c340890c9123 0x248e05d8c78922f 0x1bdc36380191a7d 0x974357829308c2) (w 0x14b41578037093a 0x1e0c12182c10a52 0x1e8c34e87270f0a 0x4141d88b691a66))))) (q (q (q (q (w 0x2fca149c7490b9e 0x12743d1469d8f92 0x2ae455b88d6924b 0x1e445948c7291af) (w 0x24f639f870b0e1e 0x1cc24aeca7b1a81 0x1e8a4c0c7810ece 0x19221d7c6a9075e)) (q (w 0x194a4c2c4e90ae6 0x13a42b985c30456 0x4cc45b49898fb2 0x1a244ec498d827a) (w 0x266e0838d74932f 0x14b44cfc4590a51 0x200c07149a39336 0x2a3a071c0050fc2))) (q (q (w 0x26ae53d89a78d0e 0x26c62f885eb14cd 0x26c44b785e912fd 0x1d443ab8a0a9363) (w 0x1d543ab89fc936b 0x28fe36587c49373 0x2bd609a812f119d 0xc541c687410c51)) (q (w 0x1a4e349864c8c53 0x13f2506c5671419 0x8246cd457f8afe 0xc546b884089607) (w 0x4b2594c3cb0eba 0x4b61a0833f0086 0x2cb6024804d0a8d 0x2c304814319b9)))) (q (q (q (w 0x112463b4b37802e 0x4a419e4b6b8ed2 0x28e4564433d87b2 0x17cc2fb8b549473) (w 0x137400745f3800a 0x1cac29645f789ca 0x123c3184b858e2e 0x14440448f8c6a)) (q (w 0x1f8600287e09103 0x1f92003c005000d 0x143f747e5800a 0x1f9e00287e68fdf) (w 0x20ca3f6c0050fd9 0x140484833800a 0x20d600288348123 0x1faa417c005105d))) (q (q (w 0x1414e47eb800a 0x10be002842e853b 0x3325aac00516a9 0x1407340cd800a) (w 0xdb6002836c81cf 0x364208ec0050239 0x160430f4005800a 0x30e1e880c297a7)) (q (w 0x25525eec707187d 0x10e42354c1b9d2a 0x2f740fe8c1e983b 0xf442f887af0dfa) (w 0x1fb4415826a987f 0x49c16886671887 0x17c43d98c03016e 0x27c4fd4c039572)))))) (q (q (q (q (q (w 0x249a624c5511542 0x31241ad8929013e 0x110c6c9409f8aa2 0x13fc74685b908da) (w 0x280a624c929124e 0x3564630ca010d02 0x131c624835b1542 0x189404f85950c66)) (q (w 0x2822550c55d0aa2 0x1bda624c93706b6 0x1ec49a86f30f2e 0xa5c31984c70dae) (w 0x312404f8aa10b2a 0x27e2ae86b30c4a 0x364c497844f18f5 0x10e42dc8681119a))) (q (q (w 0x1fdc2958529125a 0x249c3a484ff1d1a 0x27a14bc91f1252 0x9c58b89491806) (w 0x1ebc37e8aa90f62 0x8413f80c70be2 0x102c42d88a110a6 0x38f40fe83d1187e)) (q (w 0x72402087ee813f 0x3740d180cf038e 0x71c02081c88347 0x86406880050302) (w 0x200440b888f0346 0x18d424784ad08ea 0x214c40e86910c62 0xcba020c85b1142)))) (q (q (q (w 0x1ebc37e809f161e 0x27e1e885f117ba 0x7f404f88570815 0x1604310409f87a2) (w 0x152c0d1c4b90303 0x13fc3a48d270a52 0x271c4df813f0eda 0x25242ae8c031392)) (q (w 0x7143d489d71236 0x154401380c70c4a 0x15240d18528838f 0x13fc2a5876d09fe) (w 0x68e3a48a5b0eda 0x68a0e4c55d1495 0x18940e48a5b027e 0x28042a882970aa2))) (q (q (w 0xa0c6008a7f0aba 0x1040e3824d1292 0x7f40e287a9004e 0x1bf43be8aa90f62) (w 0xf442f887af0efe 0x844298ab9018e 0x21545be832f1c7a 0x2f740fe809f0816)) (q (w 0xf442f887af0dfa 0x102a020c751187e 0x10404fc8ef10ba 0x2092020c1fd07a2) (w 0x233a0d1c2530fda 0x29bc00c800f002a 0x1a9c27086ee838f 0x8662ab8bfc8393))))) (q (q (q (q (w 0x8f414bc681125d 0x24b448c89331162 0x89e1138418895b 0x24b425686871269) (w 0x1db40a28548895b 0x126c49246d78a0e 0x1dfe7418dcc8efb 0xa43cbc49708cd)) (q (w 0x205e21a8da31bee 0x20763a887531515 0x216e06d80d51299 0x22c6117856f0ca5) (w 0x2d92492c2451865 0x223c2d74aa1827e 0x840d148019002 0xed20d1c32f0662))) (q (q (w 0x38a447c29f054e 0x178443540e3816e 0x2e443e24b0f8bce 0xd045a48a9e8f8b) (w 0xe2c3204b658792 0x15dc29346418e8e 0x119a5fec43901fa 0x300e21c85270052)) (q (w 0xc543b081210681 0x2a3c18289d29867 0x1232547c6870d12 0x1a642a98c3f9a76) (w 0x1a6c243848308fa 0x1a6427486ee8aa7 0x2a3c53d4c498d2e 0x319e3b58ce2951f)))) (q (q (q (w 0x1a6433a80570ce5 0x36c0b24c738d36 0x31e64098dee82cb 0x11f434c855b187d) (w 0x11f634d84870906 0x1ef2243c2310ca5 0x48429a4c3f8ec6 0x325e3b18dcc98fb)) (q (w 0x19d265fc0ed084d 0xa3e34d8699051e 0xd2c21c8cbf02f1 0x13b4537846f045a) (w 0x1124530855700ee 0xa3c185830d04ee 0xa9433a8c730ce6 0x1a6c15489af0d32))) (q (q (w 0x11f44998551151e 0x274a147c55314a2 0x315a4e9ca7b0d12 0x2ca44bc86390c8e) (w 0x3b41c689ad0a52 0xd84549842713da 0x36fc05387d30872 0xaa44d783071892)) (q (w 0x286c2a882eb0906 0x1ec2ab8a6f151e 0x1c84389844d134e 0x2a5c15482ad0802) (w 0x2a3c3b58a050ec6 0x274c2a98a5114f6 0x1da4530847d1266 0x13ac18742ad851e)))))))) (q (q (q (q (q (q (q (w 0x1ec1568b4508da 0x29842ab8a6f13a6 0x11f4499828f0ed2 0x154454782a9054a) (w 0x2a4c6f08a96851f 0x13bc37787d30f9a 0xc3414786970d32 0x2a3c15482a50616)) (q (w 0xc3e5ae8a7a855b 0x10061478a970ea2 0x2a4c23ec7351635 0x298437787550f8e) (w 0x1a642008d3b09da 0xc2c186869b0d2e 0x29bc54782a9054a 0x2f421342a5855a))) (q (q (w 0x2b6c64c42a9806a 0x10343b988530dfa 0x3a421342ad8ea2 0x886110817901ea) (w 0xc2e34d869918cd 0xa3e3ab828f061d 0x2812186c4ff1419 0xa3e152828f0616)) (q (w 0x2a14152c68114f5 0x2c94204428f851e 0x1adc00286628617 0xcc43c78c1304d2) (w 0x2afc60087ad1672 0x215455c8adb16fa 0xf2c18a840910a6 0xe343bb87470eb2)))) (q (q (q (w 0x15c403b846c800b 0x120e106840c8803 0x39f22a9c1390a8d 0x168457e464780ae) (w 0x1ade3bb878e8cc7 0x2c1c56689950f61 0x17a42ac81210796 0x24ce56689948eb3)) (q (w 0x9361268745065d 0xcba4bcc5e918f9 0x159c3254995862e 0x26be2e189a78c12) (w 0x3172449c7491125 0x13ac32549d38ada 0x45408f87ee93db 0x1dec1c3878e822b))) (q (q (w 0x1dee275864e823f 0x281613587eb1051 0x28363eb85c91a3d 0xa3c34b86991c65) (w 0x1c42147c9ab14de 0x1a5e2f58129159a 0x10246008281065d 0xa0642e884b0ff2)) (q (w 0x1e09680071015 0xc3a096c5711d39 0xa3c53085570eaa 0x1a6c1528a851a76) (w 0x1f243fa428f8d32 0xc3e1a88a00854b 0x119234cc7d3169d 0x137c6b7469b89d2))))) (q (q (q (q (w 0x26ae3008d929017 0x247449b84ad1271 0x286e13a8678895b 0xd3a02cc09500b1) (w 0x166c4354a518ece 0xe1c4ca459b8b52 0x6a40d280aa8b53 0x6a62bc8de28157)) (q (w 0x28524cac21b1275 0x20a530c7d30faa 0x231a041c76707d2 0x49405c48c7862e) (w 0x1d9c1f487be8173 0x10cc430882494df 0x1d8c365869c8867 0x4960928cf690c3))) (q (q (w 0x1a7435e86c91add 0xa3c1f14a7b8ec6 0xabe14782ae87c7 0x2efa04bc28f012d) (w 0xa3c6024a85851e 0xe7e147839e951f 0x30a21cdc28f0735 0xa3c5854a93851e)) (q (w 0x2bf61478b90952f 0x2fea585c28f1985 0xa3c0074b25851e 0xaf614782bc801f) (w 0x6200ac28f0029 0xa3c4e24019851e 0x19ee147867a938b 0x235244fc28f113d)))) (q (q (q (w 0xa3c44148d5851e 0x2ce61478d689107 0x35525c8c28f1b89 0xa3c6ed4bbf851e) (w 0x30161478db297f7 0x17da614c28f1b4d 0xa3c3e245f7851e 0x249614789248f8b)) (q (w 0x2452147c28f0efd 0x1dfe57d892b043e 0x20ca57dc00f11a1 0x1af46764c49878e) (w 0x3c00c88c898af 0x319e00c88a898bb 0x3c00c80151195 0x16d42e28a7b18e7))) (q (q (w 0x1f443e78a7094f7 0x6400a8afa98fb 0x3c00c88789987 0x333e1fe8e049997) (w 0xff41574cdb964a 0x1c8c18f8a3499c3 0x1e4e1c68792863f 0x2a4a671c70b065d)) (q (w 0x546334ce58d7a 0x15e474e4c67801e 0x68c159840899ef 0xe4c4a04cf9865e) (w 0x338e671879099f7 0x34262bc807b1689 0x37fa4fbc57913ed 0x2472689c22d09de)))))) (q (q (q (q (q (w 0x30c6618891301be 0x28fa68fc0db1259 0x254251fc76307fa 0x25024cacb9d132a) (w 0x336c57f4b7796ee 0x1c443c4cdb8f8e 0xbf418082ae9a57 0x34fe08d8dee9a5f)) (q (w 0x6fc0438185055d 0x27b26a0ca8f0386 0xfc415749ed8af2 0x12b449043f187ee) (w 0x313c25f861e895b 0x5400d4d518fea 0x2d4a6aac00f0032 0x15e42354b5385d6))) (q (q (w 0x93c1974d5b80f6 0x15e45eb424f8712 0x2f5e4a088f9044a 0x35a635e83010de1) (w 0x3172665c0151995 0xf7c1574c5d802a 0x35ce167826a9ae3 0x1b3e18286cf1941)) (q (w 0x35c257acaf512e1 0x15e44454d7187ca 0x1ad635a87ac9117 0x1b405982bf04c1) (w 0x2ce03c84eb0532 0x19d215fcb390831 0x30b465d4d758d82 0x1b2c6ae4cbb855e)))) (q (q (q (w 0x35761368763147e 0x1e326c0c6c70de9 0x4bc4b94d91889a 0x4343244d9b9132) (w 0x11dc23d84990ca6 0x2512086c9f90f3a 0x62077c8c901de 0x1eb26d3c5b70b8e)) (q (w 0xbbc2064db385a2 0x37162e48e7e85df 0x373636487630d39 0x330a6edc5810ba9) (w 0x11526f1c5b50b8a 0x379e235846f0966 0xdb26f7c6b30625 0x2a144fb42cf859e))) (q (q (w 0xd3a1b6c4e91a12 0x138c32943f787ee 0x37fe27086f89beb 0x377a701c5c71b25) (w 0x16ac4894e0598a6 0x37be21f8dee9c47 0xcc4199838904a5 0x164618a85908713)) (q (w 0xaba1e0c3c11891 0xd3c39683231aea 0x58a191c76b07e2 0x187462e4c49901a) (w 0x302c29b4e258c2a 0x38a622286789817 0x1e043de84bf0fe9 0x20ee105883a9c5b))))) (q (q (q (q (w 0xc4a030c20b00c1 0x1aa41f1420b8d7e 0x38d63c187a09c67 0x145a644cc89055d) (w 0x1aa457e4e378cc2 0x87c4b04e39847a 0x8f47198b349c83 0x392e35f86f69c8f)) (q (w 0x1af411e8e330de1 0x322c48d4e339722 0x393e3448a689c9b 0x5544c14e519396) (w 0x39666558db89cab 0x29c472ec68714d1 0x265e4cb8a809cbf 0x325a730c6891501))) (q (q (w 0x1b2c33a4c978d96 0x399634489bc9cc7 0xd8c48c4e6993d2 0x39fe34388989cfb) (w 0xf8c64b4e819182 0x322264bcb0b0752 0x32263b5834f04e6 0x3282741c3571401)) (q (w 0x2dc45224e858d82 0x29f43418a769d2f 0x3a963438a169d3b 0x285a105c4450415) (w 0x3aa650c8ea78d02 0x398a6b4c6a91ad1 0x24963b182af124a 0x392a731cea51439)))) (q (q (q (w 0x1a46c84e4b89ae 0x3aae2de87a09b23 0x3ab635e86bf1a2d 0xaba644c3f11911) (w 0xe0c3d18eaf8d52 0x3ac63d087250f0a 0x1c6438a818d0b25 0x386635f8e18831b)) (q (w 0xecc759c6c51809 0x1b1c3774eb5951e 0x3ae659f8bdc9d6f 0x3aee1e58be10816) (w 0xd3a75ec20112a1 0x16f43d24ebf826e 0x98c6f74ec18f06 0x33861fa8ce09bdf))) (q (q (w 0x1c943c28383055d 0x30143658a8e9d87 0x1b3462743b38766 0x3b1e30686489d8b) (w 0x12644fc4ec989aa 0x3b3611286529d97 0xed2762ce2d1d89 0x3b2c3ce4ecf86e2)) (q (w 0xfde13983f69d97 0x307a768c3150c81 0x1dac1fb4eb99d72 0x2df45ee833087ef) (w 0x1024429885515b6 0xf2c18583309da7 0x15b45b54ed5862a 0x2a862b58aa096d7))))))) (q (q (q (q (q (q (w 0x2e1a0d6c5670359 0x1f4c1fc4b878f92 0x3a8e3e98ea287f3 0x26ba092c7610249) (w 0x8b44f649af842a 0x344e03a8d1293db 0x3da2c8c75d0b21 0x1dac1c140f78e76)) (q (w 0x19ee30d867a8707 0x35aa3e2c7670f89 0x9c0714d6b8ed2 0x25e62ac897881c7) (w 0x2e2350c7410d41 0x1d1412740b98636 0xc6e1cf8cba849f 0x1e4a65dc7411b49))) (q (q (w 0x15e41b647938e82 0x36963e78e3286db 0x380275ac7c71d69 0x1d344d14e018e82) (w 0x24f62d5893c9347 0x302a18fc31d063d 0x1d0c2174c0b8ec2 0x28e619d8a38885f)) (q (w 0x2202059c2290165 0x7b404846958d2a 0x7b63aa847c8123 0x1d6205cc4fb0171) (w 0x1ea451c47598eba 0x1fd44308bfa9103 0x187430a8d929473 0xfd61fa88d49daf)))) (q (q (q (w 0x235630185b50c91 0x19ca76cc21b1b5d 0x1e147574edb8966 0x1bda3c2c7a10f46) (w 0x432363c4d70d8e 0xd3a757c7830b6a 0x11b2394c71d0e52 0x217c35d4edd80ce)) (q (w 0x137c26a800e9dbf 0x343e6878b349dc3 0x36b23fdc7fb1019 0x3ae42054ee38c16) (w 0x81c10689129d73 0x246c06b89409dcb 0x3b9e06f894481af 0x120e2418dbb10a5))) (q (q (w 0x18044e2801915f5 0x212c2c84afb8c16 0x36a64488da89dd3 0x2752775c68514d5) (w 0x29c2776c6830d0a 0x272a777c9cb0d16 0x23544ae4ef19292 0x16d4301864c91ab)) (q (w 0x114626a84509de7 0x2bf277ac44d084d 0x35a63e3823d1ad2 0x24966978c211249) (w 0x14366b482490a19 0x2a046b4c6811515 0x27a434089ea9def 0x3bee5a18a6a9df3))))) (q (q (q (q (w 0x24b277ec21b06d9 0x1a044a94297852e 0x2c9468082ae9dff 0x1a044d44d018e96) (w 0x1af46514f01934a 0x3c0e12282491376 0x5400c800f0855 0x3a766698e9c9e0b)) (q (w 0x3c1e39287170f41 0x3c264a9868712ad 0x26cc785c6871349 0x27bc34189ea9e1b) (w 0x3c463008d6e9e1f 0x1e7229dc53b02c5 0x13743254f138f06 0x16e42e58cca9e2b))) (q (q (w 0x3c42818b749e2f 0x38b61f48e2c9e33 0x1bda78dcc9715e1 0xcc2934f1d8d82) (w 0x1e044f08ad48067 0x337c3b949e18e92 0x3c862ab87551e3f 0x79273bce771225)) (q (w 0x327a791c60d0136 0x14a2792c5b50b8a 0x156c78f4f278212 0x3cae7268f298eaa) (w 0x2612796c2d9055d 0x3bd20ebcba503ae 0x1cbc192894b1bee 0x172c6aa494b8e5a)))) (q (q (q (w 0x17244a64ef58b72 0xe3c4194f2f8b82 0x1c9c6e043818702 0x28e2419c6a71d1a) (w 0x1e043b187c90c1e 0x2e343e98ba49473 0x2eb449385c103d2 0x3cc67948b8c9b83)) (q (w 0xf441a781d71229 0x252c2ef8eb9077e 0x3ac41be8573130a 0x1dac48c8f310fa6) (w 0x1cec3a4891f04de 0x37045d689270b82 0x75e7958f29123a 0x75c49c850d1719))) (q (q (w 0x3ca4490891f1e56 0x14361e88eb883af 0x1cec0eb89491255 0x247c1ab8f29123a) (w 0x2cea0ebcf2b1e52 0x156c09087611572 0x156c3b08f1e9297 0x37bc46e4b3b83ae)) (q (w 0x2adc56d897911ae 0x1eba4bcc5e90242 0x1eba6e0c84b11de 0x24c477837d19de) (w 0xcec1b340939096 0x320c6c9436783ae 0x1dfc6d78ef30f5f 0x33be3eb8625122a)))))) (q (q (q (q (q (w 0x28942fc83d90125 0x24e43b9855119de 0x1d843eb85c11e36 0x2eb449387491232) (w 0x2cec48e873b03ae 0x11c5e3409386ce 0xd9e3b0812b0686 0x24ac512c55716e1)) (q (w 0x75c59d891d0126 0xdf41c58e768127 0x34bc1fc41d78e92 0x1cac4cf8b849677) (w 0x1cec3ad8772933f 0x12bc27c84d2970b 0x2f1c41d853711ba 0x13e62f4855b0eb6))) (q (q (w 0x173c3c185010fe1 0x20ee3ad8bc28fe3 0x365a46ec80d02cd 0x3ad45c04bc3862a) (w 0x2641fe82e8978f 0x3504365826d05f6 0x1cb470f40998426 0xbee0908c508427)) (q (w 0x187a1fec55b1061 0x28e2628c47708f6 0x172c6614a398b82 0x1c746af4cef8b72) (w 0x2e165c2891c9a83 0x9c3f0880301c9 0x3ca45c289388fc3 0x364c70c8b8c9007)))) (q (q (q (w 0x1c843958501086a 0x155c4958abb1b86 0x24c06388030aa2 0x200e7948bad124e) (w 0x247204cc5cf0131 0x2e167948755162e 0x24643e48851141d 0x357c2ab892a9abf)) (q (w 0x249c4018b850aa2 0x2eb404980c71e52 0x3b407e88ce8127 0x125425b80149007) (w 0x1f4c2e08b4e892b 0x2abe41a8aae970b 0x2532126c30b0499 0x14044c0430b844a))) (q (q (w 0x365e07685289abf 0xce26f7c7671c59 0x16e44fc4e2d84ba 0x20c1f48c511aa2) (w 0x31463c087490ece 0x1d242dc85010a49 0x230607688c09cef 0x58a758c26511ad)) (q (w 0x48418a82650ff6 0x19a46a48e8284cb 0x2ae455b87a7159a 0x34fc4068eed19a6) (w 0x24d43aa811b0bd6 0xe5416747fb950e 0x2ae407b8c330686 0x58c407880d16fa))))) (q (q (q (q (w 0x3543aa8121062a 0x281c1ab8eec859f 0x1ea454387fb059e 0x2d444ab8203151a) (w 0x391a3fdc935143a 0x1e9c4b94c97992e 0x2ae455b83430cd2 0x80c0b1880d0d02)) (q (w 0xbec18a875501aa 0x20e407b47a78676 0x1e9c77f483982c6 0xf545024cd396a2) (w 0x235c1ca838506ce 0x20e455c8ab71b76 0x7c469f80d5101a 0x2a0c4ba89550bd6))) (q (q (w 0x334c19d82fb062a 0x14d21b3c89116a2 0x20dc55b88d70cd2 0xf561b38296870b) (w 0xb3c541868114f1 0x2d4477f42cf8406 0x2d443d482cf12aa 0x16e45784669838a)) (q (w 0x1b0c5858d931507 0x334e48c87490d8a 0x19a46698ed70f81 0xf566ca83d507de) (w 0x25ca334c3631b51 0x2d5c3e04cd38d02 0x332c78b861515e2 0xfbc7248d950e92)))) (q (q (q (w 0x2bc42dc895c96af 0x260a69fcd950e92 0x1a044d24d499cfa 0x3aa433483d49c8f) (w 0x19a63408e8287ab 0x177633486850bb9 0x19a66a8828f1505 0x16e43cd89930c3d)) (q (w 0xfa433449938f82 0x177450189a90ece 0xf5431287490a62 0x333c3b38e248cd3) (w 0x2a0e1f78b0b051e 0xd6421481091aa5 0x317400a800f0032 0x1d245418af10b72))) (q (q (w 0xfbc7248b511b2a 0x262c6af84889aa7 0x39246a982470492 0xcac3a4866907de) (w 0xf5675483d51b2a 0x14dc56686ff0661 0x203c4068b7d156e 0x13b4058466982c6)) (q (w 0x46c06a86688163 0x19a60948eb08237 0x4a46198c791091 0x3541018264959b) (w 0x2454094838484cb 0xe161b380f7125e 0x31c1c285dd1405 0x1c842ef84610a5a))))))))) (q (q (q (q (q (q (q (q (w 0x1f044c98c050dee 0x2c2c1f186c5051e 0xdf431287490a62 0x7c408d43858752) (w 0xe144af89190bd6 0x1d5420287fb060a 0x177208dc57706fa 0x2cac6398d930f4e)) (q (w 0x16e420287fb060a 0x1d2408d8af10b96 0xd9c2ee411b8aee 0x15dc5a889551226) (w 0x2ce41c2411b8236 0x1d9c1b44367873a 0x16e435483e31aa2 0x1d241b38af11a42))) (q (q (w 0x395431285310656 0x15dc08d84050ff6 0x1ea47818c968237 0x2b342bb893486cf) (w 0x354462883bf140e 0x26cc4bd8f1b0b72 0x46c3b1836712ae 0x2d4431287490a62)) (q (w 0x35541328d928237 0x2a0c667861518e6 0x9961f78e491616 0x2bc42dc868518e5) (w 0x1d245ab857704ca 0x39246ca875516a2 0x364a132ce5507de 0x18546aa8369859e)))) (q (q (q (w 0x10145858a83199e 0xfbc72481c50f52 0x3bd41b48c5c870b 0xe1457883570b72) (w 0x1ea4202874906c6 0x39246ca81c516a2 0xb3c73e436987de 0x122428089811316)) (q (w 0xda41238249127e 0x1d246ca8e4904ca 0x7145a887a9080a 0x309c388426587de) (w 0x3be2167c3150252 0xda63a48367074a 0x1b143e086c70c3d 0xd74716438585fe))) (q (q (w 0x27a2230cd210d52 0x65c00584610d02 0x1c8c1c282af06f6 0x1e0429883e31aa2) (w 0x14b63128d210d52 0x91c0068461130d 0xabc0cb837a8bbb 0x27ac23083850016)) (q (w 0x354439183670a5a 0x1aa43c085dd07c6 0x147429886251a42 0x2d441b48af10b72) (w 0xd9c77c437b8e92 0x31c23043858e92 0x19a44068ae902c6 0x1a044b989cd03ee))))) (q (q (q (q (w 0xd741af84ad05f6 0x35443908723070a 0x2bc42dc878b07c6 0x18941b48d210d52) (w 0xbee19d87490a62 0x17741ae86891bad 0xbec0098987134a 0x273a17dc3690e92)) (q (w 0x27ac53b835d0d12 0xbee3a4836705f6 0x25cc1ae868912c1 0xbee17d85eb12c6) (w 0xd9e1b3876718c1 0x35441f4898b07c5 0x16e435482fb06ce 0xdec1b48af11a42))) (q (q (w 0xbee31287490a62 0x330c1578615199d 0xe941d4839d130e 0x2d5a1b3c3ef1c92) (w 0x330c244835d0d12 0xd9c5788d3f0b72 0xfbc3a48d951c92 0xd7434489d486cf)) (q (w 0xd9e1b389ef14fa 0xda655c8ab70d2d 0xa3e1d483e3051d 0x92424485010e61) (w 0xe2c4a2437b848e 0xa8c1ff438593ea 0x235c62443a9853e 0x27e424e852687c7)))) (q (q (q (w 0x11863c0874915aa 0x2e12256c0190211 0x3c256451d845e 0x14b625f86f4895b) (w 0xe745858b391b01 0x17763008e44873b 0x340230fc61d199d 0x1d9c5c3837b1d66)) (q (w 0x1e042e083af0e92 0x2c2c3c246699b2a 0x1e1626b846c8d2f 0x3bec586844500f6) (w 0x16e42e581c68f4f 0x235e7428ef68ff7 0xca400880bf0cd9 0x1d243c185010e62))) (q (q (w 0xca606a80f6817f 0x3c9a05fc76f017d 0x12242b989890a02 0xc142e0874907f2) (w 0x1dbe28e800d002e 0x24fe42889c5197d 0x24fc51082cf12fd 0x27dc5fe843f086a)) (q (w 0x177c2b98efd1a12 0x26aa167c5c1130a 0xb3c4c5c9391b2a 0x2d7a167c5c1130a) (w 0x330c1da850106e6 0x8946ca8b4113c2 0x1d2448e89f3170a 0xf740e543b58b82)))))) (q (q (q (q (q (w 0x256c4bf85010716 0x10d449f8a211a2e 0x86c68489f717fa 0x17043a48b85044a) (w 0xb3c2a889851316 0x72e1da8cdf0b82 0x2bf46c986010fe9 0x247c6ca89e10ece)) (q (w 0x282a167c5c11272 0x2ff421a893f06b6 0x15d44c28d0913ee 0x72e2e081cb059e) (w 0x214430081b90959 0x17043a48d951682 0x328436288d6859f 0x17041d78d0105fa))) (q (q (w 0x14040ba8528876b 0xf762b9821b0c46 0xc1c15e8a8f0465 0x26ec6508d0905fa) (w 0x13c476484bf0972 0x1d242b98ba5130a 0x8bc55842bd8b82 0x109429244ad8aea)) (q (w 0x3b42be8489002a 0x194c757872701fa 0x15d4117810d141e 0x1a4a086c5c10e92) (w 0x12b22bec575045e 0x1e042e087491d96 0x192410f8622895b 0x11840ba86528feb)))) (q (q (q (w 0x1d243c08ecb0aea 0x135432441758b82 0x422428c57308c3 0x15f408648d78176) (w 0x137c324410d8b82 0x136c763498b8ae6 0x26ae24484289327 0x26ee26d860d0ca1)) (q (w 0x34024f7c60b1b99 0x8bc1b649f7875e 0xbee1b382fa941f 0x2d721b3c61512b9) (w 0x169431b46158eaa 0x1036176840c8b4b 0x373a069c0d30229 0x2a0e29481790a06))) (q (q (w 0x46e1ea82650235 0x2a0a132c6d305f5 0x109217dc57717fa 0xbec2938135025e) (w 0x1821eacbfd0aee 0x38cc08d40d381a6 0x26943698a8104ca 0x24cc41d411b942e)) (q (w 0x9961ec81291592 0x302c4bc828711b9 0x1dcc38086ff1b52 0x1d541af892d0242) (w 0xa1e18785e9139a 0xa1c101835f1259 0x20c44f4829312a6 0x394430a8a170236))))) (q (q (q (q (w 0x392430f83f48237 0x15dc76e42878f02 0xfd60fe8990861f 0xb442578edf0881) (w 0x2f7419f82190cd6 0xf2c09583ed0f62 0xcfe2f4875511ea 0x134c5aa838f1605)) (q (w 0x19ae3aa8e5a8c3f 0x254c07c85cf07a9 0x7f4103892d12e6 0x26943a481e9041a) (w 0xa1c1b38cda9077 0xda470e4367934a 0x3014500836712e6 0x2bfc4fb837d0d8a))) (q (q (w 0xfd21b3c3c3134a 0x25cc50083691136 0x25743618287180a 0x254c1b385950b72) (w 0x20c44f482930786 0x46c30a89a51b2a 0x2adc56d833e86d3 0xa145fa433f9572)) (q (w 0xab44a487010dfa 0xc4a1e1c5e90796 0x9cc39581471346 0x36a41c183f70d82) (w 0xd5449688ed12e6 0x280418e89a513ee 0x27a44e6883b0786 0x217c22043f59062)))) (q (q (q (w 0x221416986bb008a 0x1a145828c99184a 0x2b6c4a486fd0dfe 0x18c44ae889b094e) (w 0xfd42ca85b90b96 0x20ec1b48a810bd2 0x1b4c3aa8615139a 0xbac725411b8236)) (q (w 0xfd61e7840c86d3 0x1d5408d8b5d14d1 0x103621a81c68237 0x396408d85571ca1) (w 0x107c21085328237 0x102c17a83c0883f 0x132c2d242f5881e 0x1d545ae89cc8997))) (q (q (w 0x134a42fc5571063 0x19ac23a84f901a6 0x80c2f1848f0c6a 0x285a069c5e90aae) (w 0x155c3aa87d516ba 0xcb227cc6250236 0x39620d2c1a7034a 0x17c61a41a789f2)) (q (w 0x4141d88ce880bf 0x185227cc5cf0e92 0xd54500466b8aae 0x1d5441d83c31e3e) (w 0x2a040d3885f0aae 0x19ac312811b0f8e 0x2b6c40880d2910b 0x187c4298857156e))))))) (q (q (q (q (q (q (w 0xbdc15683c5079e 0x155c2f18b0909a6 0x230a069c20d0bd2 0x1eac29b86bb022a) (w 0x17c4a486fd0dfe 0x205455b8adb07ea 0x34c452889b10ba 0x8342f485570eaa)) (q (w 0x221c10c405f8d0a 0x2c242f684a911d6 0x34e2f485570eaa 0x2b6c29984af0f55) (w 0x1bfc069889b156e 0x155c3aa89490dfa 0x17e106805f0bd2 0xabc13a825b1131))) (q (q (w 0x6140c1834f07ee 0xbc0e081cf039a 0x2804691876b063a 0xf0c08283b109f2) (w 0x254c2e78da90126 0x834476897300be 0x155c3a48885125a 0x29e40d3840510be)) (q (w 0x2a043698a2f134a 0x19ac312811b0f8e 0xe3c178840e805f 0x252434286fd0d2a) (w 0x229444d885d15b6 0x155c3aa8207091e 0x322202fc4710bd2 0x43c3b5831d1d86)))) (q (q (q (w 0x14dc50089730562 0xec41e18cb10d2a 0x36a434286fd0dfe 0x2b6c58b894913d2) (w 0x20ec247889b156e 0xbc238805f12a6 0x1b4c3e38a810bd2 0x189408d85570eaa)) (q (w 0x19ac4d281a710be 0xb4c35d402f9cb2 0x17e38483ed0f56 0x37a2069c0f90a4d) (w 0x230208ac5e10b32 0xf1c177411b81fa 0x61642682f50702 0x6120d3c4d91769))) (q (q (w 0x166406641858996 0x18c424785350952 0x13342d240cd8c6a 0x1ff403180cd161e) (w 0x7406487e70fca 0x155c08a818480c7 0x20aa064c33b013a 0x336135844110ca)) (q (w 0xfc03184fb01cd 0x58c29b8535003a 0x3be200ec41f02ce 0x140c6cb403f915e) (w 0x11b4237844d084a 0x3c342bb807b17fa 0x3bdc19f8c6080c7 0x39e34186650aae))))) (q (q (q (q (w 0x1a0401783611259 0xbc1ae8a16822b 0x120a10cc68102cf 0x25cc17585eb0792) (w 0x16e44ae82871656 0x155c4d2895306ce 0x28043e38d950526 0x96e10c81150d02)) (q (w 0x226c2f48b070039 0x29e40738a81101a 0x48434085570eaa 0xbc13f8bad0f16) (w 0x96c08a82190656 0x39e3328c611e42 0x155c3aa8b5d02cd 0x2d7453b41159e42))) (q (q (w 0x20620b3c5570eaa 0x37a45ae837d0b2a 0x2eb4429889b0816 0x24b210cc5570eaa) (w 0x155c3aa836116ba 0xa1e790802f04b7 0xefc2ef8dbb0431 0x1e043e3823d1c8a)) (q (w 0x1a4400e42198aae 0x1d645638ac9101a 0x4842f483cb12f2 0x743358a80803b) (w 0x2eb43c581670432 0xbc13f85570eaa 0x19ac50041678656 0x39c08a828702ce)))) (q (q (q (w 0x199474e40e79e42 0x8663358a7c82cf 0x2adc29b86ff1291 0xa1e09085570eaa) (w 0xf244a9809912e5 0x1324241890b0192 0x18d406386df099e 0x214c406889b1bf6)) (q (w 0x4840178557050e 0x33204cc68714f2 0xd0c29c83c7008e 0x2ae438086ff1a9a) (w 0x155c3aa8949156e 0x11e090802f04fe 0x1ab419c821312b9 0x1fc418d8e6704aa))) (q (q (w 0x6146fd8953018e 0x11c429880d1136 0x17ac4b98d5d164a 0x2642ef85e70bc2) (w 0x1e0410c868714f2 0x2e34090801d1482 0x3a74786866506c2 0x1d543a48bad0f16)) (q (w 0xcac017827f0aae 0x3c840738115148a 0x19ac496401d813a 0x83412d8f20808f) (w 0x7600e802f022a 0x2664fb82fd1e39 0x740178353007d 0xfc1ad8092807f)))))) (q (q (q (q (q (w 0x741a9802f003a 0x1b1c311401d805e 0x2c0417f821f0f06 0x156c30a402f96c2) (w 0x3262bb80d2807f 0x20ca066ce411381 0x34e2b985c10e92 0x1192073c5011871)) (q (w 0x25ea026c46f009a 0x3bea08acd6f1d92 0x24fc1ee4185803a 0x26146848bfd0972) (w 0x15d45c2898f01a6 0x17043a485310a3a 0x36a414b801d14c2 0x12b40864213830a))) (q (q (w 0x84c74e410d8fae 0xd5c05f86228427 0x1dbc34b82cf054e 0x170432b87490a62) (w 0x2fe25f821f1b52 0x26145d28ca106ba 0x5646d483050ae6 0x170400e8a610426)) (q (w 0x58a109cea9030a 0x3a7210cc55b0242 0xe2c71742138426 0x1f4c15e81ca84ab) (w 0x96e3e983b48397 0x41c46641cb8396 0x26146da8d08850f 0xab422383dc855b)))) (q (q (q (w 0x17043a489851a12 0xab2169cb850fa6 0x34c4c282d3138a 0x170474e82970fa6) (w 0x6166d48531030a 0xab626b84e1001d 0x34c2748ec911a9 0xb4e3e985c10ae6)) (q (w 0x96e15e825b059d 0xb4c4b988ed1dee 0x1f4c2b98985174a 0x3bec3408f010b82) (w 0x84c2028da9003a 0x84e74e818502b2 0x5d215ec60b1e21 0xbc05f41758f92))) (q (q (w 0x15cc4c28ba51942 0x14c474e83050d2e 0x17044d48da90e92 0x29ac3eb818502b2) (w 0x2a2a05fc01d0426 0x5644d48da904b6 0x26142b980bf030a 0x3a743e985c1174a)) (q (w 0x96e00e821314d6 0x25d44c9860318e5 0x2614069825b11da 0x170474e87d30ae6) (w 0x28640c2801d14d6 0x233a05fc213017e 0x31320c2c80302a6 0x1b8c789421387be))))) (q (q (q (q (w 0x11b418981c70dce 0x614226827116f6 0x2c3403d87fb17fa 0x397c72887490f4e) (w 0x96e1e5894a830b 0x29a40c2803f1255 0x7605f801d175a 0x1ea40ba8f030395)) (q (w 0xfe0ac801d017e 0x261468484b907b9 0x17043a487d3170a 0x1cac3908e78830b) (w 0x38642448b248397 0x14041b58d330706 0x2aec6e887210e56 0x17041d780d30ae6))) (q (q (w 0xa9c4fb42cf8fa6 0x13a404c42d38556 0xd8446640998fa6 0x370c28181cb0872) (w 0xa62177c5731576 0x135443482db066e 0x1a40e5846d0626 0x233404c844d04e2)) (q (w 0x3fc07981071232 0xb6e2b985c105de 0x19b41228e2906f5 0x1c9c39581cb086a) (w 0x1d2455d8dc30e42 0x109c5a242ef8ae6 0x139c33680ed02e6 0x395472c87d3174a)))) (q (q (q (w 0x5ce2e08bfd0ae6 0x14c428e803f0309 0x2fc00e809302e6 0x243c343890a807f) (w 0x3c241c58c1f040a 0xd6c52283cb062a 0x5d42758e631482 0xfc0318a3d021a)) (q (w 0x5cc17780c701f2 0x1d24298809319be 0xfe00e85c1017e 0xb5c189844d1335) (w 0xbc36082cf0dee 0x2e944c284e913ee 0x395472c81730fa6 0x2d744d2402f8b82))) (q (q (w 0x156c2e087550132 0x14c401f802f05b6 0x2902031c0bf003a 0x226412d81cb10d2) (w 0x1d5410c8b5d101a 0x3cc063855b0ae6 0xd747318201020e 0xbbc08280631e12)) (q (w 0xfc298802f05b6 0x291204cc0bf003a 0xbc031809906a6 0x2fc298801d007e) (w 0xbe05b87e0803b 0xfe1c5820718c9 0x18e4ec83cb137d 0xcba04cc5f904c9)))))))) (q (q (q (q (q (q (q (w 0x20a412887eb06fe 0x93c3a2826b1886 0x300409283410256 0x2de18a884b0ff2) (w 0x151205fc13f00dd 0xaba083c6070ada 0x1e241c186731842 0x2e4461f87250f0e)) (q (w 0x4361f487cf0d7a 0x4ae6b587b90625 0x355a0b9c38d15ed 0x1ccc3b941758c0e) (w 0x8663a98b16830b 0x99627f85670a89 0x1512135cb3f0f59 0xf440b942cf8e32))) (q (q (w 0x3614212417383ea 0xbbe3a88e3c85b7 0x58a178cbeb0a29 0x1f8217ac55f01b6) (w 0x1f9c435859b0b3a 0x16cc325431b804e 0x183478a433f8c06 0xdee3ae8e6e86cf)) (q (w 0x6521c0c7c91159 0x73406083730366 0xb040d88038871f 0x117c21382a3058e) (w 0x151473586af08ae 0xe3c3d087a30e26 0x3b2a01cc0c1039a 0x16d43c181b189d2)))) (q (q (q (w 0x13a40c28eca8583 0x2eb400e89270ab6 0x6162da87830eaa 0x294c5b586831499) (w 0x193410d8185148e 0xe3e2da864909d2 0x24a2160c7490581 0x299a1d7c7391c12)) (q (w 0xebc3a78751074e 0x16d40d88648874f 0x15241d341b18f06 0x1c642c981cd039e) (w 0xb041c781b10e26 0x19243c1821b030a 0x106a0c2c5b50c9a 0xa841d781b18072))) (q (q (w 0x164c0d987a30d5e 0x11ec4fc87130e32 0x8cc2748783175a 0x1934202864909d6) (w 0x29721c7c1850b6a 0x26744dc8a670766 0x1d4c3a881b315a6 0x296c3438a62874f)) (q (w 0x164c15081b1075f 0x1e843d187190d5e 0x8cc1c7874f074e 0x614326878308f6) (w 0x192427584e9175a 0x6520d8c4050b6a 0xaae06080390556 0xaac2a487131d95))))) (q (q (q (q (w 0x11ec2828ad30557 0x192427481850f06 0xe3e2da864d044a 0x296a1d3c68b1391) (w 0x298c5d683b38d0e 0xe3c27483b5975a 0x6c62da86490362 0x192427482ab0c99)) (q (w 0xe438985488557 0x8ac0d9898f0f42 0xed42828ad30556 0x19343c1847b0362) (w 0x16d432484e9030a 0x284400e8a128073 0x13a41608cd0830b 0xe62da86490072))) (q (q (w 0x291a0d8c6811495 0x6c452680930ada 0x1e0c2da8b690072 0x291a0d9c0390ae6) (w 0xb0601c82ab8ae6 0x7a40ff877b1209 0x2c5c4f1438f924e 0x15441608755003a)) (q (w 0x96c42942c18072 0x293212dc3cb0816 0x295c51f83c38362 0x292a12dc01d04b6) (w 0xfd64e383dd8d12 0xdf412d89fb06a6 0x1e8400e8999164a 0x1e0c2da878b1a72)))) (q (q (q (w 0x295c43083c284b7 0x25b220fc01d11da 0x2c941c7841f04b6 0x744cc8927129a) (w 0x1e8432a81850366 0x16d43c582c11a72 0x1cdc66641b38f06 0xe40d982aa84b7)) (q (w 0xe42bc80390ada 0x8240fa88f28367 0x259c0f988fe8557 0x15b401c42ab8556) (w 0x2792160c7d70bfe 0x107e4f1838f975a 0x296c220c68114b9 0x117e3428a5c88af))) (q (q (w 0x745268685138d 0x2722241c093175a 0x1804537445f88be 0x12a65d688a2891f) (w 0x4c4ce84ad803a 0x2722257c017001a 0x132e1ab84c9879a 0xd6424142c18582)) (q (w 0x16d45b082c106ae 0x132a160c7d70f06 0x156c5ae4483975a 0x292c3aa801d124e) (w 0x1a244e344cd803a 0x134e2218544899f 0x159c0d681091575 0x1a4c24444d989fe)))))) (q (q (q (q (q (w 0x17041d5822b0efa 0x26642b3830d09b2 0x13663eb8017133a 0x1fdc5df8c7b0849) (w 0x159c18681ad1d1e 0xfd426482c109fe 0xb04266835109b2 0x11863028460899b)) (q (w 0x902266c3570999 0x120c26644d98ac2 0x13363a88a668907 0x134e302856d09a5) (w 0x10a227cc4150f45 0x134c6c786d71b0a 0x1db42b684d50886 0xf6c35a44fb8c0a))) (q (q (w 0x15b43028dac87b7 0x10945df869a8a3b 0x5400c800f1ade 0x13e41fc45398ada) (w 0x320c53e84f98d4e 0x1a2c34485390b8a 0x39622ccc56d0fae 0x332c2e28c8309f2)) (q (w 0x1f5c72a84fb0b32 0x120c2b683570582 0x2eb464f42c186b2 0x1cac33e4483891a) (w 0x151227cc7690a8a 0x1d9434e459b8e56 0x17863428a4c8b4b 0x6424484250619)))) (q (q (q (w 0x13942fb8c9f002a 0xdde302837689cb 0xe22f1c71315d9 0x1c4c16745e78bfe) (w 0x12242cc8cca859f 0x15bc2f3851d1906 0x2efc6ad822f0fae 0x5400c8489084a)) (q (w 0x15bc2f38c83001e 0x16663eb822f0a3a 0x53a083c765020d 0x1da459385450c12) (w 0x13a46b745eb8ada 0x15b42f3868308ca 0x16642f588cb0fae 0x2efc212847f0582))) (q (q (w 0x17ae3eb856d0bce 0x17b639c873b13c5 0x18142fbcb2d08d9 0x17ac30acc29002a) (w 0x1f5c2b685e7177e 0x153410f814e8bd7 0x187e00984890a3a 0x2efc2f586150851)) (q (w 0x179c2cc82c10c3e 0x2dea2f5c7d70ada 0x1856225856d0092 0x1e7230fc71d17ed) (w 0x314c30f85e316c6 0x3a3c2e2844b0c2a 0x178e2b687d709be 0x30ec55982b70121))))) (q (q (q (q (w 0x21144248b7d103e 0x34d4468831506f6 0x6c121811907b2 0x22dc451896b11a6) (w 0x11e446688c910ee 0x8ac2ef810b0bc6 0x137c324821f0462 0x122c2e28e8f1906)) (q (w 0xb0404e87d70bd6 0x3c085c56d0b32 0x240a742b78032 0x18822f5c10b0bc7) (w 0x18562a3854b0b12 0x3640b4801f0a35 0x227443e88a5102a 0x3662dd80e6803f))) (q (q (w 0x39e364844f19d9 0x146e0a681450849 0xa92194c3990651 0x10ba152c7650c0e) (w 0x10c40b18169007a 0x1c6c3978da2807b 0x10c63828772885f 0x141c19281450189)) (q (w 0x1c8c39785448c3f 0x109c21485448c63 0x19565d689fa8c6b 0x180c0d9466b93fa) (w 0x19b665e88528367 0x10233ec40b0dfa 0xe34020469d8716 0x54605d81508d5b)))) (q (q (q (w 0x1abe5d6801d1491 0x112412282490cf1 0x330a36fc99d0ed2 0x130c371c6170c22) (w 0x119432382da8dcf 0x11243b483790ae2 0x279400e841e85b7 0x1d662db84888e03)) (q (w 0x1dbe30380af020d 0x1dee12482451935 0x1d623d3c56f0ca1 0x1d3419c47598b8e) (w 0xe341c989871696 0x228c121824706fa 0x1eae0098017001a 0x17f23dcc4931001))) (q (q (w 0x181c2d245fd912e 0xf2c1358b3c8b4b 0xa641ad82eb1192 0x3c0c4c1877700f6) (w 0x1eac44c8f0d0d12 0x90c009800d002e 0x9ae36f8755048a 0x23244af876b1d7d)) (q (w 0x5c1df83cb07a2 0x914009800d048e 0x1d545cf826a848f 0x5c45387350dbe) (w 0x9ae4d48013001a 0x9ac4db84ad0dbd 0x4c00680170d66 0x11243bd426b9352))))))) (q (q (q (q (q (w 0x86c74389a08ef7 0x31c429817915b6 0x3b54204895f021e 0x23441c689ad1652) (w 0x1ec14c836105d6 0x26dc39a82450486 0x3400b8013095a 0x1eac0aa88788f57)) (q (w 0x5c009877b133a 0x5564d48247001a 0x12b44db87351c0d 0x1d4400680170026) (w 0x19d43b588c902aa 0x914009800d002e 0x26a43bd899d0492 0x55465188b682ab))) (q (q (w 0x92412289a904d6 0x4c0068017114e 0x91e48c8e4702ab 0x1a124c5c706e9) (w 0x38618a80d101c2 0x782096c12d06c9 0x7862a38db1097a 0x9ae12386851a91)) (q (w 0x1e9a1bac5bf1901 0x26a2256c7d10c0e 0x30dc3b944bd8dbe 0x170c293477b8e6a) (w 0x1eae3038c8c8f4f 0x19323f3c21f1641 0x16cc32647f1892e 0x20360a58bde8ffb)))) (q (q (q (w 0x2ea2408c4eb13a5 0x257240ac56f0272 0xe3470848198d0e 0x1d2c4c04829862a) (w 0x1ce4666431d863a 0x20ce3a685249057 0x1e9a41dc3fd1199 0x181473547a78aea)) (q (w 0x21862ff8e6a90af 0x33b2432c1f91939 0x1c943c38789124a 0x1e263e68e450d7a) (w 0x121a434c7c90071 0x14aa243c7d909de 0x1a0452d486b81fa 0x4c409d88c490ef))) (q (q (w 0x2df455f8ce2910b 0xbdc0fc840e910f 0x229610f8dae912f 0x106a019c0370065) (w 0xe3463240378c26 0xbcc1e048ad8e82 0x12ec25f854685e7 0x23060a28d148783)) (q (w 0x23562e685bb001d 0x23763b4844f18e9 0x13fc2ff85b31c4d 0x23ce3a68d8891d7) (w 0x37aa47ac5bf1be9 0x140c47948ff8e6a 0x24962b9864a91e7 0x70e0de83b70385))))) (q (q (w 0xede1c98205081d 0x1a6a499c5ff0835 0x10e4435493f8892 0x252e2b1893890d7) (w 0x30724afc5bb0a51 0x1124037898d02e2 0x299c2a88d6909fe 0x2a042ae8a570aae)) (w 0x1719296 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2576175535806559587752570792615984),(3,3456776133339973017135667135255494038388785156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16980287575),(15,106691098178264085825789957),(19,548888),(23,25388475337674377253666820),(25,990910679572848773),(27,9076784491345179041942),(28,9445872500154973249752),(30,462830544142514292049294672050548166041620),(31,287231407963689860433635999773),(32,4685909879624235917343),(35,83569393983512),(38,118761216049287),(40,224307217989731),(44,59847953106111429574983815),(46,815204864639705113),(47,7748786679091443709134187568717902),(48,84628386437713650757304337),(49,9371765736939972976680),(50,9408947495606859612326),(53,7674552683927042113669),(54,7674638256169058181253),(55,1040449725516685462),(65,1148557008100139191),(69,4462669916623847844076646281920645),(70,108313439240333),(71,1067447680156934276),(72,389300641935232441916208542080267184160785),(73,1139537711398584407),(75,4422080338314117699579800034803847),(76,4686004467862606372895),(78,1491011),(79,1724914395572043808),(85,673467491848248150193405566990),(86,216060880781411),(87,1153061708313116883),(88,8892123365033083256968),(89,68008718973915880806916241),(91,39553203948530946810815529063941601174741299085352),(92,15827698258648691277843),(95,1040449725516931225),(97,11806488200064943775769),(100,990909029164490905),(102,8301791526421677801502),(105,1139543211977121997),(107,6198808653876867432469),(108,1148538315798208669),(112,3456776133340358392823772636031943663874646022),(113,15717068780757343856017412),(115,1148544913740849359),(117,968373436022988947),(119,55012803184930330922893340),(123,1387141674270367764),(125,990910129817165977),(131,1148541614467727558),(133,76776124611458376238514308),(134,77078097884011391729721506),(138,5192891137763879513681250902474782),(141,8855396506223854534768),(142,14647012062339038109700),(143,14020088509751603191861),(146,1396163717401862163),(149,77077544364577448055324822),(150,532372252047480599141411897492),(168,7895918115861831000198),(169,9003002018649833898131),(170,105564056264806),(178,84628054382816122173046792),(179,1966183),(182,130857387614374),(184,139646433239129),(185,2576175541550101118205813579833369),(186,1148544913673740501),(190,9372081014208897974367),(191,1144019871287582878),(192,9371954918371362455710),(194,1139528366354497600),(198,9039904516195933970589),(201,14563647543),(205,972891882010108039),(206,8191327264457945718919),(209,419247151880939454853230208444748456411142),(210,11363613213309903577117),(211,1040450275071107208),(212,9445818456959444320409),(214,1139534415213011077),(216,14227923028),(217,9445872500154771431508),(219,68010268680583500598075549),(225,5111711971772587458231506138464396),(227,1008926177124515936),(228,1153060609002946765),(229,127007754363015),(235,5192923331760428754422200556494872),(236,9076622340864584368191),(240,4503229787093308596941964618891398),(246,8389402711),(261,132506654990502),(265,9224241334949502181530),(267,7969709596305985274001),(268,6912933941),(272,4381493223491685054086858595696774),(273,725165861937872960),(275,77378373754336014173970577),(284,77380144799411771630887057),(285,123709487833223),(286,1148557009375518910),(287,124809670992077),(288,8523546677),(291,12886237208),(292,8302034751047588905117),(294,250083535267882063511752671273),(295,11363649248705133297709),(297,10773348923201055662084),(298,11806208975238309601309),(300,77380144857966262831538351),(301,8523653208),(302,94569275629700),(303,98967322140804),(304,98967590576260),(306,9076811516241478590662),(307,11437445232199360462895),(309,10939588632),(315,819750800968704134),(316,1035927981531660455),(317,1035923583082487942),(318,1035927981531652230),(320,71946858883413538964472055771764768809),(323,64381978300462753186365464),(327,77078356160951919358484642),(329,1153060607123431581),(331,15436283928),(334,1806001728584532012),(338,1148557008301646014),(340,7342691439533838475398),(341,864777999537676313),(342,132505782591621),(343,102266259734690),(347,628950012817080541043446350017),(350,9408920465212465315952),(351,633898145016045481903791554720),(352,139103321989303),(359,1103503968993730758),(361,9445872508950931792053),(365,69823399128566812112076953),(371,131401304367238),(375,69825498357785),(376,6896781871368011104488712401494036),(377,122105418783589787157012497),(378,84628386424209449414762518),(381,604181237950387025266483576980),(389,8301989684811255152668),(390,1139534415213011140),(391,959381083128012935),(392,1080969475564830864),(393,130857387475110),(397,20771337599837721755763337266649415684),(398,9408979012556504359093),(399,633902378470167539337812926622),(401,596756921153919078720158818454),(404,11363757329598631878681),(406,1387141674136010772),(410,3514653),(414,11437553330685045162015),(415,68010158000121807321170079),(418,6715317457704702353462),(435,68010194893606652984156305),(436,1153054011261837361),(438,9445818456955887550617),(439,130870721258093759498174490),(442,9445746394417000456352),(443,77379554463065167384281233),(444,127008022667411),(445,11437553313092724842521),(448,631425893449107672498691563726),(449,1085494518957400239),(450,7084369465202650300469),(452,51181200588555842052574401777100816388),(455,117659824463924),(461,869298643609600157),(462,5192923329041194462796328870584482),(463,851279847053607069),(467,117659019386966),(468,864796144030818462),(470,9445872508950931800237),(471,16107880534),(473,14362222678),(474,16107880533),(475,11806479192864883712017),(476,1135012671898681500),(477,9298023808193663434908),(478,6752265019837868179496),(480,1076479072627450006),(481,15436775508),(486,14362001449),(490,604181237950387025266886254740),(493,115457101795695841719476255),(494,14227767337),(496,1139543210634780829),(497,1906764406486337136400096171311124),(501,9002984003701568602245),(502,1720444882952806462),(504,860288145685758111),(506,14228455508),(507,8523220018653901873302),(508,1139543211977056432),(510,5838905369),(512,968388282382753937),(515,11400380605617169367072),(518,8265123246852460290144),(525,9076798003793396162710),(526,8389320729),(527,117661972725812),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,972894631259168916),(536,7785349203),(537,1319609671501783044),(542,116561924366468),(544,126458199318614),(552,8302025743848468381855),(554,1035945575865442438),(555,15436791894),(559,126458199867478),(560,9445746396616225120463),(570,15053020595190753755202),(572,923326993851793540),(574,68727396376663),(575,932334193106534532),(577,981902380739707084),(578,986377388634980484),(579,8892344074404938391697),(580,119860593524899),(582,981902380337037398),(583,77380661420837475651690679),(584,2271899778577775274351287710793772),(586,1076480171736342663),(591,7564052382712138514580),(596,954843394345042007),(597,12986944727638820380704),(598,77077323003654061233012889),(599,16980295843),(606,10939580502),(609,9408924972110560551080),(612,14362673238),(613,117660697682006),(614,139652338999382),(615,116559507660884),(617,1108009217821393103),(620,69824693051417),(626,626465669999504546960073957460),(627,1085494518890045575),(632,9408924968811891458255),(634,9371963921168879042662),(635,37782326460230224746815508),(636,71939609662750368669941926),(637,1013428127551381666),(638,14757800630218742456338),(646,2576153250165031459983562205552660),(653,7932987261437885997188),(654,1153045214095073440),(655,64877025206325),(659,990910679573102740),(662,77380144848951916751347888),(663,9261364524272049627284),(666,12617996333166656798742),(668,68010121102126211715580016),(669,232759326963731751916120752148),(675,999917878962077846),(678,123709488226454),(681,8191327264457341788313),(682,77380587606847829453791436),(702,77379554481078466382405785),(703,14757823148216879308818),(706,74357940935342691024781490),(711,69827377668121),(712,11437553318590417379350),(715,5172633490890096238072543470485671),(716,1139534415212847257),(717,9076820523440800456902),(722,1148557009174143191),(724,11363757363134139375652),(728,64877024944153),(744,1013430876867518624),(747,1135030266232471708),(750,77380661420846272550281435),(752,126458064961577),(753,6715326495144419672197),(755,9445872500154771898583),(757,42208120872938807399801497296911392914),(758,14228553845),(761,2576128491667288936085707345477676),(763,8191327264458013196423),(766,2150173131189928875084353894891550),(778,5152341173534668555024111376777366),(783,968374535534575763),(788,38388006895667805359087654),(792,999917878962077875),(794,609133602681357510002217107588),(800,11363577191111095369757),(801,9076798003793396162695),(803,9076770979996205637767),(810,116560447070262),(811,1884387),(814,13023964321523876692053),(817,4612122914324849532953),(820,633902378470253125874822340789),(821,117661972742198),(822,11843381719552337100862),(824,131404995559591),(827,9408924972109419520162),(829,77078356138419626764943519),(830,314472437607126708736328433696),(841,9445746396616225054880),(842,63473212966842433723142138420552802348),(843,633901773675301922483341738146),(844,9335137992517052792985),(845,1085491219751551172),(846,4685909879623765975069),(848,14020088513050473570349),(850,13429734148748914294828),(854,4686035998006323879967),(855,139103254085719),(856,138554371571884),(858,115457101795695841719599151),(859,14020097521899197530172),(861,13503521126143398363182),(867,1153054009650970799),(870,1080995317645164718),(871,42540184495352216104079571086353113257),(872,1144045712428351662),(875,999917878961954963),(879,15503482966),(881,9408843898519966613556),(883,631422266339539869742293909556),(896,139102583685172),(904,11437373174605322534943),(916,1130507972356915350),(940,1013431426018992285),(951,9445881514501254865094),(957,4612172457770585071636),(958,1153060606586691772),(959,869283245211238424),(962,1085486271345246344),(964,77077913371531361771659426),(966,972894081033347208),(969,14020088505352482988085),(971,8154433770812364849288),(977,1153060608667254972),(979,8301994207652605010068),(981,9408947486809692741782),(983,5192923324204827137579403676155928),(984,1720444884026638398),(985,15237582613718174720022),(988,2211045119104011747347490360803356),(992,1153061708313116862),(993,14093884498192089202719),(994,77078245444448234050519202),(1007,631425591586592153365460287678),(1008,25388475337673277540712452),(1009,1148556459619655887),(1010,1769950938648330244),(1011,77379554463065167451660447),(1012,4612082381927397867549),(1013,1769972931565568044),(1014,1823994134176776196),(1015,1842008532686258180),(1016,77379554490087315038904480),(1017,15385147574505182036028),(1018,348491351279994077998798832915197543850145),(1019,972895731106373767),(1020,3547445),(1021,9335061429123894853728),(1022,77379554490088964776173728),(1023,3481873),(1024,2150173130585465956269840052797468),(1025,8265100695865148883040),(1026,3219733),(1027,9408947493957323702462),(1028,3318037),(1029,8855450585157538005104),(1030,9408807852129016660127),(1032,8302025743295558443153),(1033,3514649),(1034,1013428126947205273),(1035,73752444949314405293146245),(1036,119860593524849),(1037,3547421),(1038,17047535735),(1039,3514655),(1040,9076770979996205965462),(1041,3252517),(1043,3186983),(1044,309520675531379683284700364822),(1045,8523546709),(1046,14499618272979467206722),(1047,1783483730447679532),(1048,92364883025960),(1049,8117540287063797563573),(1050,1842030525603495980),(1052,217895582830901704302031716372),(1053,5608467797629437927477),(1054,14020097521897922011165),(1056,7969952820926124441736),(1057,292173496603584993958035767328),(1059,3137847),(1061,3547447),(1062,14942340130748496445506),(1063,7969961827575153287318),(1064,9445746397716005167311),(1067,74357239914028594649227399),(1069,954848886466486293),(1070,3547457),(1071,92365487005736),(1072,74357239927539943622721671),(1073,14647120165776485146642),(1074,38388006850631808615440401),(1075,3285353),(1076,9408979012007554146520),(1077,9002984002601855688837),(1078,126035018231867610875183154),(1079,127243944051482240049889330),(1080,130568490055422470280331314),(1081,1040453574210543826),(1083,14362140758),(1084,756685010740740136),(1085,37783433390982034291671069),(1086,3416405),(1087,37782326460230225082359833),(1088,103670074928323276749135894),(1089,77078097884006443927306402),(1090,7896030706402270937174),(1091,126035128903311657187844132),(1092,3514711),(1093,8301755493232384573575),(1095,864795044384989340),(1096,1884201),(1097,1139531666433941652),(1099,11806208974137992667153),(1100,80273342496868),(1103,77078097884015240020369570),(1104,3514721),(1105,954843394345042004),(1106,9445746394416597704863),(1107,864771401797632064),(1108,1134987379439861884),(1109,3449189),(1110,37781330218939061262123040),(1111,6510272565),(1112,77379554481079565961142425),(1115,1143994578694602878),(1119,14020592970635370512500),(1120,9371914363979785339006),(1122,963850593599782998),(1123,1022575349041176426090307477557),(1124,819735405523927094),(1125,1035908187637710950),(1126,684627416702812184),(1127,1008886589873487968),(1128,810728206269186100),(1129,657604719426961424),(1130,995412629462950021),(1131,6641530511650326749316),(1133,2535603292888472296341775363342365),(1134,8523409190731657134287),(1138,3137845),(1139,76473450434696951191093424),(1141,68010158000122907168260244),(1142,572004985794191385),(1145,972894630655205523),(1146,77380144799408472895103136),(1147,1134992872366907445),(1151,8389328983),(1152,7932955736241568268438),(1153,7268841412844082880644),(1163,15436218384),(1169,9076770979995400183955),(1170,8302034753247149424800),(1177,9076811514592278274198),(1182,37782178872753091688767508),(1183,8892371098751481864388),(1188,7785422935),(1198,119860593524836),(1199,73752555643291296035217556),(1204,1040450275608019091),(1214,9297978755151536250903),(1218,9445818456959444811989),(1220,1085491219550183581),(1221,9445746397716005167309),(1226,725163659088871452),(1227,17047027838),(1229,7859209291242790887558),(1231,9003033546046249164948),(1233,66498779337645340180627590),(1235,68010194889106355112902815),(1237,65894242622850078675615876),(1238,4686035992508094652447),(1239,8302003224201131188381),(1240,1144031963700273247),(1242,17047142519),(1244,14362787959),(1245,77380144799408472492081311),(1250,1148541615004549255),(1257,8302025743298779676831),(1263,972891881876037785),(1264,9445881522747256512685),(1270,1013431976714248337),(1271,1148557008704381135),(1275,77380587593326032837787810),(1276,77380587633871627583455436),(1282,262474118076930293647676858374),(1286,1139540463197888669),(1287,9445818456957498237081),(1293,9076838540037124972679),(1298,53332152868917),(1300,7859069664260307075112),(1301,1148557009039925461),(1302,1736821),(1304,9445881516151260635312),(1306,5192928284428498061084938158391454),(1307,11437661434119002185778),(1308,631425893596686128687390933151),(1309,1777731),(1310,16107601972),(1312,17047617662),(1314,16107618358),(1320,9408695262138332397718),(1328,1157564208629153856),(1341,631425892895669319290288210022),(1346,77379554463061318557016224),(1351,1139514621251829917),(1352,1711506404651393084),(1353,9445868005352512553164),(1355,633902378027486230457500319903),(1359,11806208974138932191261),(1360,999917329071923353),(1361,7919566933),(1362,123159665344601),(1363,240188780625111979652970348552),(1364,14093884498194169839678),(1365,14093884498192558907423),(1366,103367511432038939215175702),(1367,277332120402588641210264829996),(1368,77077323026176458423279776),(1370,9408812373322977894598),(1371,3383639),(1372,3383607),(1373,9335065929974743187604),(1374,14093884498192760234015),(1375,3416445),(1376,11363716799950899028004),(1377,130857387319462),(1378,9371954918370355814558),(1380,12655038443398636167190),(1381,8302039248048467902494),(1383,16913399932),(1384,11437512784544503603222),(1386,9445881522748330311893),(1387,9408839395470833500310),(1388,9408812373322977501337),(1389,3383679),(1390,3137917),(1391,314474553190408551085539557407),(1392,73751411787513494880026761),(1393,689133764974657566),(1394,314474553190408538990576066592),(1395,9002984002601855647877),(1396,972894631594729605),(1397,93091568025196665124397081),(1399,8389574744),(1401,8117540287063797440665),(1402,8264830478786853863454),(1403,309521886338974364513270726688),(1404,9408947493956987871391),(1405,9408852910117267865652),(1406,1148522920622260386),(1408,1148557007965921461),(1411,103670074941846170930438166),(1413,1139516821281816738),(1414,119307280056404),(1416,119307280056406),(1417,7932847631706153353351),(1418,2548021),(1419,7919566901),(1420,2352999702804366491168061698342932),(1421,64878971461719),(1422,84116934934568),(1423,35187996295192),(1424,77379554463065167451390111),(1425,68309917077839400690581528),(1426,1139514621721690274),(1427,1040450275608510614),(1428,38385793119740276307787798),(1430,999917878961578119),(1431,9003024536647971258573),(1432,1144033612632408160),(1433,14093884498194169970750),(1434,9445881522748867313852),(1435,8523409190731656716435),(1436,1085473625552068770),(1437,76473450434691451887886498),(1440,9408979022453115945148),(1441,15033229408),(1442,1085491219751551112),(1443,76473561074627897156206749),(1444,2629943),(1445,689132662241525788),(1446,990910679573176468),(1447,9445818456959310102681),(1448,1148557007496159389),(1449,1441256895997812768),(1450,262470492037476332793191841836),(1452,968383332164452484),(1453,9445872513898734330044),(1454,7919673432),(1458,292173496529775496914805170198),(1459,7785349175),(1461,127008694296791),(1462,963854438668599336),(1463,65287861030954679275782280),(1464,5906030645),(1465,93696104730988573517668377),(1466,9335025395928627650708),(1467,6198831172421740118044),(1468,84116263829544),(1469,118761014739080),(1470,3416373),(1471,9445872508950931939516),(1472,9445872508949925167261),(1473,10367592619970448998420),(1474,9335137992516583030937),(1475,9408979023553701355727),(1476,972894631258988691),(1477,10201473048),(1478,16107372568),(1479,1071983718196240553),(1480,9408924972108614082722),(1481,1724914395571945504),(1482,3514709),(1483,881459251432467179377820729368),(1484,6641553030194527731764),(1485,7895931627206777421888),(1486,725165861937872926),(1488,9445881516150522241214),(1489,1153061706366836926),(1490,9445818456959310536864),(1491,68010047053911997807755400),(1493,9408965508355497320607),(1494,712789),(1495,77380587521269540660576461),(1496,1148557008301629628),(1497,77380661308242536426627225),(1499,11806353092076257116189),(1500,1144045712428294318),(1501,8892402623948336406704),(1502,9445818464105330745541),(1503,8043748802220791185540),(1504,9224371956933029240979),(1505,93696104744499372399779865),(1506,2287643992258964013076),(1507,633902378470253114877692625053),(1508,65289927291495658212761735),(1509,3121461),(1510,37783433305389451108917273),(1511,11400650854583918886972),(1512,309521886338902304169849552916),(1513,8265145769249180598430),(1514,972894631258988692),(1515,557123798208224245995716968464),(1516,2576175541550174941234547688718396),(1517,2576175539735826751410799137669158),(1518,1720444882952634419),(1520,38385793119740276106379296),(1521,314474553190408538990710325280),(1522,7919542339),(1523,53330005368857),(1524,309521886338902304169849667620),(1526,711652310518341665),(1527,2271904730338006202848682145497134),(1528,11806488217657465503775),(1529,9445881522749001547998),(1532,72846082459332233862955144),(1533,633901773896676362166604251298),(1534,120960574496901),(1535,1139531116677685405),(1536,11437512784544503603238),(1537,8117540287063663362181),(1539,2576168112700238546999185020272672),(1540,314474552489432276835339001887),(1542,72845455238512379174199438),(1543,76473634987712128990462130),(1544,102762273731957281459183645),(1545,14020097521899197399100),(1546,38388006895662307465281567),(1547,8523368657784919343254),(1548,240188780625134525140777033757),(1549,76473044561290229835415580),(1551,287221736446443471758726266900),(1552,77380144857956366622785709),(1553,1153054011731607725),(1556,123709689569415),(1557,100067437764742),(1558,1148555905367113890),(1559,8117414155484147056661),(1560,810733705034899477),(1565,11363577184513824161817),(1566,314463369482712331315556114457),(1568,2793753),(1570,9445881518350417797303),(1571,2352987321590326626475598363672596),(1573,9408947493956786569375),(1575,9445881522749001547966),(1577,1067471873171390662),(1578,15790975927630359339028),(1579,1148550411634622662),(1580,75566940623001156706558099),(1581,7859137221553789517971),(1583,8523260544995784310824),(1584,15436529718),(1585,93696104744499372399837215),(1586,287221736446443471758726299680),(1587,1135026966690889852),(1588,68725987008567),(1589,9002984003701568995476),(1590,14093884498192089227295),(1591,1153054011731583152),(1592,62870599741582824055120008),(1593,1035947774888738918),(1595,9076811514592278274246),(1597,972895730301067411),(1598,1157565304919687264),(1599,14093884498192089145375),(1601,9445872500154570481824),(1602,77380144799408473029337248),(1603,77379554476576516559077533),(1605,10200883224),(1606,9076811516241478590614),(1607,534852968419571580972435554436),(1608,16913170549),(1609,968391031027835033),(1610,1108012517093875847),(1611,633902378470266645471005515938),(1612,1720444884831944766),(1614,38388006850631808615448607),(1615,981901280825409620),(1616,1153054011731746992),(1618,9408852906269715513494),(1619,9445881516150924902576),(1620,16107044905),(1621,1966121),(1622,8855256897381701705751),(1623,106389641527145573804253216),(1624,14093884496542821785631),(1625,114852565098911130903347229),(1626,1040450275138142343),(1627,8892371098751481217159),(1628,9408852906269715611798),(1629,14020088513050138124341),(1632,12080021545),(1633,981897982156111924),(1634,126455917215785),(1635,633902378211998707192077582498),(1636,9298194926832661831741),(1637,981897982156013608),(1638,8523776088),(1640,16107864148),(1641,10604044318),(1642,810733703222796349),(1643,2064501),(1644,77380144799411771899838671),(1646,69823657410009289765077124),(1647,1474677),(1648,1148522919883980959),(1650,77380661429853471804883148),(1651,14094388902452215595070),(1653,8892402622299001897102),(1655,9335047913926496256052),(1656,14228045912),(1657,7932901679850289528979),(1658,968373436358566035),(1659,8301796029477522948244),(1660,29233467219286267020100236437038163127508077264902),(1661,6198808639032118452264),(1662,131957301944492),(1663,19275672138467954986321925487148113945),(1665,1148557007630377119),(1666,9445881516150924878000),(1667,990910129817165981),(1668,1085491218543354009),(1669,73752592536779443454517405),(1670,9335025395928627847325),(1671,77380661434362020106969276),(1672,1148536666665402575),(1673,8892344046363163631756),(1675,1144034165945630846),(1676,999917878961758343),(1677,14020088509750529458235),(1678,9408965508355497582782),(1679,684602124646391829),(1682,127008023158934),(1683,1108007568553975958),(1684,9408979023553701462238),(1685,6198795139782940868648),(1686,9298127387684947132540),(1687,1085469776657326242),(1688,9445881522748330090677),(1691,1720444882952659003),(1692,134702322122836),(1693,130857387704535),(1694,1148550411634622679),(1696,138004683088070),(1697,1148550411634393254),(1698,9408924972110090526889),(1699,711647912471830561),(1701,5111771402567281864138860839272596),(1702,1396180210076278806),(1703,77380661434358721370620077),(1707,127008492937429),(1708,1040450275608494216),(1712,77380661402830224773333190),(1713,1108018014988132518),(1714,14093884496544365264951),(1715,106390084249006641368006681),(1717,8523395679381877997718),(1718,9297978721614351212598),(1719,1080983771162443888),(1720,869299743725289634),(1721,10847144917140509089798),(1722,9076883578784056729766),(1723,118211795656837),(1724,972891882479747205),(1725,1040453574210543766),(1726,9076770979996205965471),(1727,972894081033240708),(1729,2576106208444387255837448571453462),(1730,118761216065669),(1731,972894081704886470),(1733,633902378359595187678180262094),(1734,7969930297429825085575),(1736,8523368656132900036743),(1737,981897982155882520),(1738,9445881522748665798861),(1740,8255340632),(1741,5645383803774993989662),(1742,1148538315999994054),(1743,37782658488101757654376473),(1744,7785472088),(1745,9002984002601856114836),(1746,9408979020804250935458),(1747,1013431426018943123),(1748,1884328),(1749,12986944728738130567197),(1753,115457101795695838296924199),(1754,1035950524204638342),(1755,6198795139782940852264),(1756,16107503656),(1758,6198822165229935296552),(1759,1085491219751534728),(1760,11474446838078146068542),(1762,77380587521269540660175005),(1763,64985961599428849659052072),(1764,74357129233564152391721113),(1765,990910679572783237),(1767,7785255666367503343748),(1769,6198813158030546354216),(1770,9076770979996407218326),(1771,7859128219301800099880),(1772,756688306792243240),(1773,8265145769249046364316),(1774,11806488200064943783967),(1775,1153054011597529264),(1776,8523849816),(1777,9335065932723052249140),(1778,9445818456959444770976),(1779,8486475169086804394118),(1781,7785349207),(1782,7919542297),(1783,9445881522746383933623),(1784,6510272597),(1785,9408852905718818726041),(1786,77380144799410672119685280),(1787,9003002018649834406021),(1788,84628054238689389493559318),(1790,63778184683575),(1791,1153054011597365424),(1792,15385147558008279416877),(1793,68010231796101449700802584),(1794,633898146196754209407130714288),(1795,14563590260),(1796,64878971363353),(1797,64878971461717),(1798,1855518784765788208),(1799,8302025742199402438809),(1800,292173496603584993957834391574),(1801,68727396376661),(1802,5704704025),(1803,64877696294965),(1804,1108018014988288207),(1805,9445818456959444811991),(1807,140203236540623),(1808,7785340953),(1809,5756068766866458976280),(1813,8389328951),(1816,959382181498790021),(1818,9445872510600199495868),(1819,841834289289466077568756391956),(1820,77078356138431724748464290),(1821,64878971461657),(1822,64877696032793),(1823,6778716215),(1825,14093884498192558989367),(1826,9445881521099398504670),(1829,1153054011261837488),(1830,11275534360),(1831,15033172009),(1832,15033761888),(1833,1148536116774953113),(1834,1376419),(1835,5906276407),(1836,1966248),(1838,15033311328),(1839,16107962464),(1840,17046683689),(1841,16107700288),(1842,98967321616436),(1843,9335178530960543547549),(1844,12080971828),(1845,9076798002144061571207),(1846,77078245480487479248666783),(1848,64878971379737),(1849,131957301747884),(1850,8191327264457945768071),(1851,1139531116745236676),(1853,37782510927670961842331668),(1854,106114214813720),(1855,80273342496881),(1856,131951194325124),(1860,11363757332347545362452),(1861,93091568047714663261249556),(1862,1139529467276443853),(1863,139102651064525),(1864,8255357016),(1865,9335025395928627650713),(1866,1139528917520195737),(1867,131953609867317),(1868,1085486271345229960),(1869,972895730770444423),(1870,1966310),(1871,9002997515050206584980),(1872,9445818456959310078105),(1873,1139543211976663193),(1874,12885827648),(1875,12885745728),(1876,15436611648),(1877,77380587633871626173907101),(1878,8892407130847169839230),(1882,77078356138405333248000157),(1883,9445818463005819134127),(1884,2576153250165031468994611160285204),(1885,38386863053417298511839264),(1886,8264843959344669401113),(1888,9335151509363181977757),(1889,626473529050466815860840693922),(1890,633902378470275652120437309614),(1894,77379554481080115716661401),(1895,7084410015749225414812),(1896,11363577191111229612061),(1897,2576153250165031468994611160416276),(1898,314471831225602389870454898708),(1900,9445746394416597426329),(1901,9076870067985174896847),(1904,123709689569413),(1905,9445881507353825239200),(1906,702645111263600673),(1907,6715317451105015078933),(1908,15975452360722967076886),(1909,126458870366249),(1911,131956429095008),(1912,1008898683293065256),(1915,17047535742),(1916,15436513332),(1917,15436873824),(1919,10469826588),(1920,1884323),(1921,132506654630014),(1922,124809201172684),(1923,1153060608063275196),(1924,16107405340),(1925,1335409),(1926,1966243),(1927,131956831846452),(1931,9335047913926496157736),(1932,1139529467276009619),(1933,77078356151939224357576866),(1937,68009715161141307633746065),(1938,9335065932723455115348),(1939,40545916536407217510681386156855279748),(1942,860289795288826018),(1943,1139534415614607388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24923d3c0f90f4d 0x3cc29449258b86 0x307a4a5c74d0a06 0x25ae18a820101aa) (w 0xc6c72184b10f59 0x84067804315b6 0x307c70885ad10a6 0x2f84572840b115a)) (q (w 0x25ac3ae8777062a 0xc6e1c987410796 0x37fa4bcc7cd194d 0x4cc2a549818d56) (w 0x11dc24085d8931b 0x2efc221800e9323 0x12d424b8cc29327 0x2d2c2944a3f8b02))) (q (q (w 0x29be28585950b4e 0x22a541c8470679 0x5e2045c47b0b8e 0xf445f14ab381ea) (w 0x219617b8864958f 0x2b3609e813311a1 0x152a569c1d50ca1 0x3a3c69386131326)) (q (w 0x214a576c14b09fe 0x50c31a4af18f66 0x42257fccdd0292 0x37d46614b038012) (w 0x2c162f38c851bc6 0x2c2626d84e31985 0x3232587c55b1999 0x1b42595c76d0296)))) (q (q (q (w 0x2cf637c86ef05fe 0x19cc33a80571855 0x2e4468286e680af 0x27cc13f8cc5130e) (w 0x1fca373cbad13ca 0x3123f9c8550e06 0x10d46614327864e 0x13fc46e893f16d6)) (q (w 0x27ca59fc5671df2 0x24743718563199a 0x3564232807b086a 0x2b325abc4491aae) (w 0x158c6664acd97fa 0x27cc566891d16bf 0x2d5c2708a3f0dc6 0x3be47348d57164e))) (q (q (w 0x2b3627f8a3d19be 0x2b325abce2b13e1 0x2cfc51e4acd8ad2 0x149a566cacd13ce) (w 0x15ac2a24b3f88c6 0x135c51e4b6189fe 0x2da62248ef896c7 0x3be25cfc5710a8a)) (q (w 0x2e7e3808b9f0ed2 0x2e7a5d4c76d1b91 0x125c6618583147e 0x10c428a4b9f96c6) (w 0x80c31b889d10fa 0x15745cf891d1862 0x278c2f689e71286 0x330c6778de30b7a))))) (q (q (q (q (w 0x125c2ca84c716c6 0x106c22e854e8407 0x157457789f088bb 0x2d8e10189e313ce) (w 0x7dc31b865d13d1 0x276c22e814b12c6 0x1d3c3aa875713ca 0x1654263891d16c6)) (q (w 0x279c2ae89f1147e 0x125c2e9858313c6 0x2fc4ed445d8406 0x1d543ab89eb13ca) (w 0x15c45d449eb8ea6 0x2e7e1ad8e6896c7 0x2ab4011804501c5 0x2adc28a85130a66))) (q (q (w 0x18bc44e889b10fa 0x3c3a011c4f30bd2 0x346403781e109da 0x258c09c82110ae2) (w 0x131c0118c0913ca 0x27c439a8a3f0b2a 0x67c2c389e70aba 0x2e7c4ed89eb02b2)) (q (w 0x125c2e9858308ba 0x8e4f182030bae 0x11742b88b691b39 0x27cc10184970ba6) (w 0x8e4f1838f0046 0x8e01184e91479 0x125c2d984d51985 0x23fc4f840458046)))) (q (q (q (w 0x1144f385570406 0x8e0118acd13ca 0x2ad2022c7cf1c89 0x12dc25980af815e) (w 0x7861e58d6481c7 0x3912101c6eb0f49 0x1f1c35e81c90dc6 0x7263808a3d0f02)) (q (w 0x28f46848e0b13cd 0x39a456685ed13c6 0x27cc3a887010892 0x1e821c7cef90392) (w 0x247222ec7a50dc2 0x17b44f1838f1c12 0x27cc3a88701159a 0xe020e4cef90392))) (q (q (w 0x1c46e743818c0e 0x12ce07688d0871f 0x34a2279c4771589 0xc2411345138eca) (w 0x1b0c30b8512844f 0x144e56689e28613 0x14ce2ab855d13ca 0x160e32880230c99)) (q (w 0x353a2e9c7651105 0x1f543b285d3051e 0x18be2298c168baf 0x2dba370c0f9174d) (w 0x330a371c9431696 0x1f6447a47a58b7e 0x27ae0088b029137 0xaa629282a90b25)))))) (q (q (q (q (q (w 0x28fe2ff86051985 0x1ada556c7150b25 0x1e1c6c546b78e6a 0x2b163e38d94956f) (w 0x1efc5fd82e517e5 0x8a43254b038f02 0x1d243e38b0296d3 0xb8e17180a896df)) (q (w 0x34923d2c5b30f49 0x222a5cfc4390a36 0x4c4451488b827a 0xaec7964ba78276) (w 0x141c0a742bb86e2 0x1d943038545194a 0x1c5c38980649753 0x13363aa84cc80cb))) (q (q (w 0x2ed649480d5129d 0x286a46dc20711b5 0x16125dfc76b089a 0xe4c4a645098a12) (w 0x114c50d45859422 0x141460744538ed6 0x2f7e0fa893a9437 0x2fae4938bad1251)) (q (w 0x271c5facbad1391 0x24240fc897097ef 0x1fa406f893c97f7 0x108421188c6927b) (w 0x1aec45e882d0fd6 0xb3436c8493056a 0x32ec54884b10af6 0x32643d684091826)))) (q (q (q (w 0x1fe456d885511c6 0x1e2c3a8883716fa 0x10861c687770e6a 0x140c07681910189) (w 0x10e421a84251996 0x1b4c56e86948847 0x265c3ed87771826 0xb9c33987251756)) (q (w 0x275c2ca834703ca 0x86c76c860d08a2 0x1dac33284051576 0x1d1422284a704ea) (w 0xd544de838b139a 0x7961378577042e 0xb9e07680fd08fd 0x5e462d807108fd))) (q (q (w 0x15dc4b08b771282 0x135423244a785ce 0x149c253819f1322 0x742bb844505ce) (w 0x332a253cd251392 0x272a34ac5b30b7e 0x15dc293869508fa 0x11f600e89d70eaa)) (q (w 0x25040bc8c5b1a55 0x28a42bb896116ee 0x109419284228d77 0x28a44b0847d0872) (w 0x11f61058e588847 0x1cd472c84e71de1 0x34944e4801d13ae 0x34944e4847d0846))))) (q (q (q (q (w 0x1014123891b138e 0xa1e079828688fb 0x233a36cc2f7076d 0x109434d87551636) (w 0x2c6c7284745884e 0x1a241878a7d09d2 0x1d54226827f0d16 0x1b8c4b147eb8e6a)) (q (w 0x39b2371c393071a 0x1e444cb877507f6 0x6245ec7351826 0x16542938451086a) (w 0x3b444c8e51117a 0x22f42ca8bfd1132 0xe34728821b0aee 0x86c19f48bd9cd2))) (q (q (w 0x1a2472888bd118f 0x9fc42a8abf1292 0x2d3245ec7350aee 0x114444c895d01da) (w 0x242a56ec57717fa 0x254c4ae86d91e46 0xcfc56e85c30b7e 0x1c446946d98aee)) (q (w 0x3e462d8179042e 0x1c446848d38aee 0xe3466a86e318b6 0x1a6c74046e38aee) (w 0x1c421388cf084a 0x316c4698179041e 0x234e0f4857701f2 0x2b76102868912a5)))) (q (q (q (w 0x1dc56e86891215 0x81c5a281c695bb 0x109c23c84851d02 0x3b407e82e70036) (w 0x7a44698add02f2 0x109423542e78aee 0x2f8c4cb48d3884e 0x29c0f383bf07f6)) (q (w 0x161c29587170706 0x11bc15685010b02 0x3f410b843904fe 0x2ff42ca8577026e) (w 0x155c77743fb8e6a 0x1d5439a83fb0ee6 0x3f40bc821b04fe 0x26441fdc577026e))) (q (q (w 0x3f45fe81790436 0x71437185770f16 0x11ba56ec1370a16 0x6458dc43509c2) (w 0x352c38b8cab1c32 0x3140bc81910436 0x234c28180ed064a 0x4dc2bb878b15ba)) (q (w 0x10140ac82470ed6 0xb9c45e840e95bb 0x91c3b583550dc6 0x4dc285840502b2) (w 0xbac18883cd038a 0x128c24b84a10592 0x85c69284350a4e 0x1c413f825f00ce))))))) (q (q (q (q (q (q (w 0x316c1dc857702f2 0x63c157878b06aa 0xc941fb8503018a 0x10140ac8247026e) (w 0x352c34486d88623 0x135c38b8347117a 0xc4400c8e190416 0xb9c56e8cab02ee)) (q (w 0x31462d8191079a 0x4428180ed064a 0xd5469285770f16 0x564123876b026e) (w 0x11142354177880a 0x1d1421c807107f6 0x5dc39a85771956 0xd543f586e305ce))) (q (q (w 0x91c09b850b038a 0x34941e6840502b2 0x2042f94177826e 0xac440d81e5035e) (w 0xabc47183cf078a 0x5ec0c78c1317c6 0x814062859513b2 0x21e42948d4b0f9a)) (q (w 0x1cb43958a9311f2 0x85c0cf84390e2e 0x396470c86bf09ae 0x1aec23b8481094e) (w 0xe343aa84231452 0x272413982750e82 0xd6c4e8847d137a 0x1dac692835502ee)))) (q (q (q (w 0x15dc0e2878b0a16 0x5641238027026e 0x28b45b34081880a 0xdda09bc01d0ab6) (w 0x3c0c4d941778462 0x646780818f9e16 0xb6461641af8f52 0x1eaa0f2c9791c8a)) (q (w 0x35cc1a142178eca 0xad43c742d98682 0x3272173c3910812 0x1f2c6f7431183de) (w 0xe462e08f2486ef 0x22121dcc5c10ff5 0x182459543c5827e 0xfde3008868879f))) (q (q (w 0x3b62143c0ff050d 0x16fc4c543fb8af2 0x11f63ec8a0e8847 0x12b2251c573165d) (w 0x1e1c24744a7845e 0x11862b68460891f 0x218208fc741023d 0x87440844ad8a0a)) (q (w 0x17ce283898c843b 0x23aa35dc56d127d 0x185c07146d98ace 0x1b862ba86e081c7) (w 0x19a2371c7cb192d 0x1d2451c46698f8e 0x1a5e3ea86968e8b 0x43204cc75b0131))))) (q (q (q (q (w 0x1374272410d8ece 0x22e005808a89cb 0x2ba3d5c76915fd 0xe6449e40af8c2e) (w 0x5962b081648fd7 0x3b0a348c691155d 0x1f541ce47fb8e3a 0x14e62448538873b)) (q (w 0x221a122c24505b5 0x4841f142db8e82 0x17e382805e87c7 0x3820b9c74102e5) (w 0x1d8405b40e1804e 0x20460788b4c816f 0x25d240dc4df1af1 0x1a0453f486199a6))) (q (q (w 0x13a44bc48699512 0x221e32f892c910b 0x6a2046c08d0385 0x177245ec7d9045e) (w 0x2d3a2eec7cd0f0e 0x23ae11788bd0b02 0x24f63b38afd198d 0x24fe53f868913ad)) (q (w 0x25e24c5cbbd1525 0xb5c33a498d9722 0x26ce3b18725185a 0x3a02507c4db0989) (w 0xa7c1dd4a39801e 0x2abe3e68bb28777 0x1de63bc857b0f21 0x1f9c3048ee10f55)))) (q (q (q (w 0x2c0a56ecb6b0ada 0x2bfe30387c9059e 0x2cae27184db12b9 0x292a578caf11bb9) (w 0x2eae52d8b2f975a 0xa8c15386cd0f89 0x28445d68a128d9b 0x1d041cc8aea8f8b)) (q (w 0x4cc09e88ce95d7 0x192c26d87da9767 0x339c3794bbd8d26 0x2bdc429869f15b6) (w 0x301639a87770816 0x8041e5809f03c1 0x54e07881529813 0x1fc630487f11641))) (q (q (w 0x29745d6801d1499 0x302e5c08e9c9643 0xe8c74e8b3b1b51 0x31ca1d1c9a91816) (w 0x17242f383a308c2 0x1f4c74e43a39642 0xe8e590856d0746 0x2cee4eb801d138d)) (q (w 0x307a3fec6030ff9 0x1c45594c0b862a 0x119424d8d869567 0x305e5428dbe981f) (w 0x264a60ec5c31b95 0x16dc2c94c258492 0x15c46bd4c27830e 0x30b630d81391857)))))) (q (q (q (q (q (w 0x1002619c7cf194d 0x16cc70744018892 0x1cac2a54c358a02 0x30e61b0893e986f) (w 0x15bc09985071971 0x1bec2f48536987f 0x111c23645378dfe 0x17a62748aae888f)) (q (w 0x1ac237fc07b1cd1 0x160a252c2c7094a 0x23d63e688f515f6 0x278c37f843508dd) (w 0x18f44f28cc3175a 0x181c31f86010c16 0x308c0f2463d93ce 0x1af42ee87c11612))) (q (q (w 0x79677c87cd130e 0xeda37fc7cd1309 0x10ec29342f985f2 0x10ee2d58ae4876f) (w 0x88622580770441 0x2e923e0c4e11af1 0x3782557c7d9043e 0x24c4f88afb8ab6)) (q (w 0x96a584c9f302b2 0x27a456689e30ac2 0x2c264f98b0913ca 0x2de2468c0e911a1) (w 0x3304584891d0676 0x310e6f589e49613 0x2792095c4490255 0x156c4f389e302ea)))) (q (q (q (w 0x310a624c5630ac2 0x7244f887351a8a 0xcec5bc891d1892 0x399451e8b0904fe) (w 0x7244f849e993d2 0x27a64f48ef89613 0x1d9c0a5861b1a4d 0xafe3ea82be9887)) (q (w 0x2d5a624cb6713b5 0x14cc4f489db0392 0x38ac4ed453393ce 0x2d5e2f68c4893cf) (w 0x30ca047c2c7011d 0x15d447a42c7860a 0x15bc2c148f58a66 0x278c5d689e50c0e))) (q (q (w 0x160e29987cd11ea 0x18942c1863d03c9 0x335421d41e58a66 0x278c2f68b090877) (w 0x27cc4f489db159a 0x250c0f489dd03ca 0x2bc22c1c533044a 0x4a42fc89f119aa)) (q (w 0x258c2c189e50e02 0x276c0f4821b044a 0x7944f989e90a66 0x13a4325458393ba) (w 0x15d456d8aa90bbe 0x102c2ca89e310a6 0x14cc3ab8ae50876 0x27cc4f489db0796))))) (q (q (q (q (w 0x335439a894303ca 0x21425981788877 0xcfc3258cc303ba 0x25429985750f4a) (w 0x2ee437940858136 0x5e40168d59011e 0x27942b788150272 0x303404289e3175a)) (q (w 0x344c03a830718e2 0x8144b188fb09de 0x794299843b03de 0x15bc582402d9286) (w 0x21629987010fa6 0x16dc51f8c251a11 0xb429989870b8e 0x2342047c08513e2))) (q (q (w 0x150c22581791566 0x13a4684807b0c96 0x27c40168533011e 0x1c3c388408f810a) (w 0x2204477853d1096 0x177c565810f1c86 0x24945ea8cf7087e 0x276c3ab84e91a12)) (q (w 0x278c0f289f313d2 0x23c4f28bad1696 0x27c4016819f0a66 0xb64ee8583010a) (w 0x14cc2ba856f083d 0x2140168e68810b 0x2162cd8d3a805b 0x2d5a047c5610a25)))) (q (q (q (w 0x24740478acd13d2 0x279c4f8408f805a 0x27a44f2855b0e02 0xb6016891d011e) (w 0x278c047c5611c55 0x1bda04ac9e5159a 0x1e9404dc6c3113e 0xb43ec89870046)) (q (w 0x136c04d40238a66 0x14cc01687d9130e 0x330c33b8ef88137 0x8c04d86ff0c02) (w 0xb44f98533130e 0x8c3b18ef88047 0x1e2477c402393e6 0x278c5d689e50c0e))) (q (q (w 0x1b9c4de8533130e 0x1f644f9802313c6 0x258a011c533005a 0x156c04c89e3155e) (w 0x276c0168533175a 0x27c404a802313d2 0x26e4f489db0392 0x258c2b988a50f49)) (q (w 0x2eb42ad809913c6 0x276c299802d0fb2 0x254011809b13d2 0x27a44ed81c913e2) (w 0x1f641b68e688047 0x189401684051732 0x8e011891d0a66 0x128424d86bb1679)))))))) (q (q (q (q (q (q (q (w 0x8e0118a3c805b 0x249204ac5c316d1 0x2ada04dc60f042a 0x3a4460341c98902) (w 0x7961ce879e83bb 0x320c1fb8ee30905 0x12641fb848c86db 0x28ac2b986530d26)) (q (w 0xaec37a439d8b82 0x8a20fc6a70f46 0xe6407b435f86be 0x33fa259c0df0877) (w 0x144e39a85610b56 0x1b3a299c4e91319 0x18ec20f458389d2 0x27bc722848d0c7e))) (q (q (w 0x267411e85dd0d7a 0x101c198441f8f02 0x101e06f83150716 0x166e2da85c50919) (w 0x12321d2c3a50045 0x1bba2f6c6010c16 0x136c34984bf117e 0x12b442b80148c7b)) (q (w 0x11242b68084895b 0x1f4c5d740858ed2 0x48c09387e08c7f 0x22b460f8e110042) (w 0x1b9e1e483150d9f 0xa0c2888e0104a5 0x1fb46318773104a 0x215406881271572)))) (q (q (q (w 0x307c708802110a6 0x1cd43ab88ad0816 0x3832068c3c9062a 0xd040368ab905d6) (w 0x222c08781331132 0x1d5c19d812d09d6 0x1b618a832b080a 0xbac14280b31399)) (q (w 0x242c631840904c6 0x2ae442a895314d2 0x2df40f781fd03f2 0x1d5c07b8c1f106e) (w 0xf2418a832b0e6a 0x1d5c06886e68167 0x1d41b242858e6a 0x242c2b7851182f2))) (q (q (w 0x7a40fe81f914d2 0x169c70046e7880a 0x85c1418a690346 0x2ae45be8a8118c6) (w 0x214c42a8a4b0636 0x22b420580d1050a 0x46452d892d0dce 0x43c09181270252)) (q (w 0x1d5c19d8a2f14f2 0xf2418a832b0e6a 0x392068c0b3018e 0x296c0ab8bad016a) (w 0xa64404805300da 0x94c03a882502f2 0xa241598551139a 0x1dcc125802105d6))))) (q (q (q (q (w 0x29a44858ac10812 0x254c5be8853125a 0x7a40fa81fd03f2 0x38445b288451572) (w 0x2cc06380d10682 0x1d5c19d81c50792 0x366a036c3150e6a 0x15d44b98135183a)) (q (w 0xd9203acbad1496 0x292c07c807519ee 0xcac202833b175a 0x2ce09c812c80eb) (w 0x3d4074823b1131 0xcec03a8a5b0166 0x1b44b9832b080a 0x3e47058a4a80eb))) (q (q (w 0x7459740b38eae 0x29a4059812c81a3 0xcec39a821100ea 0x25cc09c832b080a) (w 0x1fa203ac38d00da 0x2a047298a4b0aba 0x1cd42d3820715ca 0xe340368973062a)) (q (w 0x2a02059c07512a6 0x11246098e9d0bd2 0x12cc2d587f911c6 0x205403a89530e6a) (w 0x15bc1c6806d12e6 0x109a093c0b314d2 0x205407680fd0476 0x55c10d851082af)))) (q (q (q (w 0x2a0418d82051216 0x15bc0938a4b042e 0x1d44a980b314d2 0xcec4d28a790272) (w 0x1b44b9832b080a 0x57c3b9406d871a 0x38444228b7d1d12 0x1d5c39a83cb0b22)) (q (w 0x382203ac38d062a 0x18344ae40b38eae 0x1d5452d41278c06 0x68e1ad8e5882af) (w 0x12c45aa86b50921 0x11aa10bcaa90f5a 0x18bc7404283973e 0xace2df83b6850b))) (q (q (w 0x29521a0c13d0c5d 0x202a1dbca65175a 0x147432686530bfe 0x17a62d085148a23) (w 0x2f6235ac10315cd 0x36c73d46e78eee 0xb7616e827c8e03 0x170474784611add)) (q (w 0x309a3c4c7d70bce 0x1c8c67947a58c06 0x50c07881831a4e 0x1c4c6be88d48307) (w 0x60c74086b51b96 0x60e2b484ff1a32 0x294a35acde11531 0x2f045ac47e1975a)))))) (q (q (q (q (q (w 0x243a3f4c7870c22 0x2bfa404c65109d6 0x1124303856d14f6 0x3c341fe89ef14c6) (w 0x3962405c7630cca 0x15b40838ba90396 0xcec786844915ba 0x170c32641cb82b2)) (q (w 0x7fc40448258456 0x20fc4098df903d2 0x15cc41289570652 0x20e41cc895683ff) (w 0x2ac406381e90456 0x137c21a85bf0a4e 0x294c2b981ff057a 0x298c090855b175a))) (q (q (w 0x31f44058a990396 0x72e74e8be714e2 0x7fe1fe878914c5 0x2b74715855b14c5) (w 0x20dc55c837b12f6 0x26b44bd47899e1a 0x137c6b78a630ffa 0x170c32986930a22)) (q (w 0x1e2457589570456 0x2a6c18a81ff1532 0x7a464186b483ff 0x18144bd8539187a) (w 0x2eb45318add16d6 0x3c340ff8a530ac2 0x211c55545119536 0x16c4531469386f6)))) (q (q (q (w 0x1a4c4bd86090d6b 0x177c3ab87d71532 0x15cc3f08a628f13 0x30a432847e18ada) (w 0x141c61e814f03d2 0x2dac2a3854512f6 0x298c3b4844915ba 0x7fc5298561175a)) (q (w 0x56419d8f0d0a22 0x294a0ffca9b0fc2 0x1ad439d8d570166 0x2a6c3ab81ff0f12) (w 0x7fc71e8a7083ff 0x72e3ab8e9d0396 0x3a720ffc3631cb1 0x1d5c70945119a4a))) (q (q (w 0x72c0ff89348d6b 0x7fe3ab8e168397 0x4cc08d83eb1d01 0x106a08dc571027a) (w 0x2f3a1f5c7650c22 0x1cec25983990b56 0x1e262df8b4c8967 0x2a1a3f0c57901fe)) (q (w 0xd7472c48098d02 0x20966ab8e9c9017 0x72e0e5880b0045 0x353201ec4ab0079) (w 0xf642f886fd1b82 0x12ae08c875716be 0x8a1aec35d0045 0x1c1458b46fd86a2))))) (q (q (q (q (w 0x3962405c55d1832 0x72e0e58a0706ae 0x11ba41cc56915d9 0x15b426f82b30052) (w 0x51474042b38872 0x11246c24857829a 0x110c30284c49103 0x24e42b08a56898b)) (q (w 0x244c2b0894c9117 0x24dc2b08a54913f 0x15b44408da8914b 0xd3a45fc35709d2) (w 0xc0c4c048d18e36 0x23d65d683f48607 0x23ee45f83570992 0x24762ad8561148d))) (q (q (w 0x19dc22a49438ee6 0x16fc5578c030c46 0x11ec47d85730846 0x3427487d908ee) (w 0x3a47dc8bf0012 0x1f641f4848f1742 0x149c0148dbe92c7 0x10e42b9800f0b66)) (q (w 0x2636222869a930f 0x12ec32884170ded 0x2427487d91b6a 0x15cc21c8987131a) (w 0x261e27485731b0a 0x26f632885810ca5 0x23ac4edc94317d5 0x277639a84cd0fb2)))) (q (q (q (w 0x1cd4266822f13b5 0x194425c8d8493b7 0x1f644ee800f13b6 0xb041db896309d2) (w 0x299c5d68a5693bb 0x27742a88de113c7 0x23ec4b18987076e 0x22fe0e582c1117e)) (q (w 0x278c47dc91d1bc1 0x26724b1c2c1076e 0x25324c3c999175a 0x2faa4eec94f175a) (w 0x120a4f2c35912c6 0x27941f4848f1742 0x1a1446549e58fb2 0x14cc21285831996))) (q (q (w 0x2e8424480150032 0x123e3ec83e9091e 0x10942c1c42708c9 0x13a424480150032) (w 0x1afc6d449e78ae6 0x392c43449e99526 0x107449f87d9060a 0x24fe4f289e70582)) (q (w 0x13a43ec82c113d1 0x27c6340892c93d3 0xc1423e8e4b052d 0x1f644f3893f13d2) (w 0x19c4647493f93ca 0xd44793427584ea 0x19e403e87170022 0x2562338c76b08da))))))) (q (q (q (q (q (q (w 0x156c29d80d5083a 0x148c062810f1c9a 0x8c1928c591b7e 0x19bc4d1848500fa) (w 0xa84338843f089a 0x7a428089890d62 0x16342c585df137a 0x2a4c13a876b130a)) (q (w 0x16cc24383570582 0x13a42b987d911d6 0x9d420b8dde84eb 0x1f642748573137a) (w 0x2cf414f86b084eb 0xb0454982750da2 0x15cc24784e90fb2 0x132c4f2893f0902))) (q (q (w 0x160a13ac8bf0396 0x121e0a681450a36 0x5400c842508c9 0x13ec24389331326) (w 0x12f2247c76d0ada 0xd5c24789830d0a 0x264a247c53109d2 0x15b40a28c7b1266)) (q (w 0x123c13a44bd8eda 0x260a13ac8bf0396 0x1b7c4d483570d0a 0xd5c6d4448f8a62) (w 0x109402589008997 0x1aec6ac8c7b0e5e 0x35c42658449164e 0x15b427487d90606)))) (q (q (q (w 0x51423c453b891e 0x123e247853b029a 0x293229dc5730f11 0x258a2c1ca5d175a) (w 0x14ec5f585830a66 0x193a337c1310176 0x15cc24d83b713b6 0x14cc65b84690c46)) (q (w 0x11dc27487d90582 0x15cc420446988f6 0x15402484690b06 0x13a43378479028e) (w 0x8bc1a888d680ab 0x15cc4c483750a76 0x24746d044698fb2 0x1cd409d8beb0937))) (q (q (w 0x126a327c2c1076e 0x2fac16083b70e6a 0x15432784790262 0x156234898708d2) (w 0xedc39a849b0b05 0x261c4b186770582 0x11a41ac8bea88d3 0x9ec1708c4488d3)) (q (w 0xd5c33b8a510946 0x27ac00b83250a06 0x188c1f483510212 0xdd429d8aaf045e) (w 0x15cc4c484230b7e 0x11ec247805508d2 0x1f6445f827508ee 0xae419640558396))))) (q (q (q (q (w 0x2f3213ac3970d6e 0x9ee71e87070e06 0x10a215cceff12a9 0x1d34294894b0066) (w 0xb8661c89368067 0x12321a8c55b15dd 0x7721cbc20b1a4a 0x26c44b7856303ee)) (q (w 0x108e52c8a671252 0x108c4c985690a95 0xd241a38397103a 0xf9c1df801d06b2) (w 0x16541ef8b391302 0x1e0c393871d0f46 0x1f546b886a90f3e 0x188426b852c868f))) (q (q (w 0x11a64c9854e872f 0x25b44d881f7180d 0x108c5d686af14ae 0x11a45f584cd154a) (w 0xf9c1df83590692 0x1dd43c18347072e 0xf9c3cf871d0e4e 0x16541ef8b391302)) (q (w 0x1f546b886a90f46 0x158c2ae8926868f 0xd641cbcb170693 0xf9e37e80551ca2) (w 0xd3475685810a9d 0x133427a8d3b0892 0xf9c3a88753103a 0x1c4c38b87190e92)))) (q (q (q (w 0x2ce44c08055068e 0x35c435487a307be 0xd1e1ab81cb0faa 0xd1a1a6c3571ca9) (w 0xd1e1f2834d1616 0x29621efc02908fd 0x1db441c43e58d5e 0x13345528b1687cf)) (q (w 0x1882211c6e51a76 0xd2c2a7858d03a2 0x106426484490cf2 0x1c643a48e190846) (w 0xd5c34b87a31e0e 0xcac049876b0faa 0x9044cb41d186b2 0x10643768c0f0aa2))) (q (q (w 0x1f541ab85d5036a 0x6d635384490b0e 0x173c1f380c1032d 0x265a0cbc5871a4a) (w 0xd2c5938551199a 0x1e7c38b87190cf2 0x1cec2248197036a 0x65e3b587d506ae)) (q (w 0xf944948b5f14cd 0x1cec10981d1032e 0x65e19583590126 0x52c26689431251) (w 0x376c11a858703ce 0x3c12f41b58baa 0x6d40dd85bd0592 0x1d242768bbf014e)))))) (q (q (q (q (q (w 0x1e8c3cf86f90e2e 0xabc72586a90606 0x24c0cb8b39057e 0xd5c39d832b06b2) (w 0x1a244ae40a78faa 0x1fec70c83031996 0x1dac05387250f06 0xd5c37e80550996)) (q (w 0x29e0e587d5068e 0x74c02784ed0149 0x1cb417486f7069e 0xe0c36082731c96) (w 0xa9c15f8da90ed6 0xd1c1ab80a705fe 0x1322052c1cb0faa 0xc4c1ac84490126))) (q (q (w 0x36a419586c104e6 0x34452d40a79616 0x72c05380a4832f 0x158452440a58dfa) (w 0xd341ab80a4814f 0x6d6331891e814b 0x23f20ddc6131b25 0x10d466541d183f2)) (q (w 0x79e3048dc483a7 0xa12109cd85090d 0x16dc007423590ae 0x2f2c609425f8b8e) (w 0xa162748c1684e7 0x194a153c1f50a19 0xab215fc9bd1c06 0xb266c28df70b02)))) (q (q (q (w 0x1ac2174c487164d 0x3cc19c42ff858a 0x125423643478642 0x2da1a5c46b0626) (w 0x2afc3c942cb8596 0x164402180e0869b 0x10460988e31096 0x1d1c3ae83cb0c52)) (q (w 0x12c45f740e1871a 0x2eb400e896c8707 0xa0618a828087cf 0xa6c176824d0d49) (w 0x12c44268bef1172 0x390c3d6857b0926 0x23bc6098a911976 0x1d743bb828111c6))) (q (q (w 0xe3418a833b013a 0x4e4427424d8e82 0x1066280895e85db 0x32d2126c3cb0499) (w 0x1e2c1264423992a 0x97c6d38426849b 0x11a67708d8484bf 0x275a243c00f1355)) (q (w 0x14c1a5449599f6 0x12544e040538092 0x284c1c9894e8697 0x6400a8a38892b) (w 0x78642381e08937 0x25aa243c015090d 0xdfc60f44cb8716 0x13941c8865286ff))))) (q (q (q (q (w 0x1fc2118c23102ee 0x198c52344e5843e 0x1514309814e89eb 0x2f4212450d964e) (w 0x2f62928df70b26 0x7863bb81e10b21 0x20a2296c4df0935 0x2f2c744457b8792)) (q (w 0x3541cc87410f1e 0x38c56983c08bab 0xf0630383810b4a 0x193e4b9860914b5) (w 0x20a20a9c5c302a5 0xf2c60f466f8796 0x30a42234671862a 0x10e46f344478936))) (q (q (w 0x1abe2e78dca8d53 0x14a20e4c7650391 0x1e0c2dc87490552 0x1b462ae8ccc8553) (w 0x332a372cf1716b5 0x26ec66546ed8c22 0x258406687fd1136 0x11ec2aa40cd880a)) (q (w 0x12ec5f9447b8b72 0x15563b28617156a 0x2784292828f1ce5 0x155478b86e515aa) (w 0x1d244e4876509fe 0x260c3e58781003a 0x119c09e8d2a8aab 0x36a23bacdd50be6)))) (q (q (q (w 0x125c5fe47898892 0x17cc3ba813d10f2 0x246c21a87891baa 0x18446658e2b0ac6) (w 0x1dd64ec876513ae 0x1dd43c4cd571b51 0x13fc68889d90aaa 0x7b44e4477593b2)) (q (w 0x15544eb87750ff7 0x175c6dc455593b2 0x2c043a584a11bb6 0x1f2c31289831a62) (w 0x175c0ff80228baf 0x37c44e486b513ae 0x67c4ec8555138e 0x15562a88e5683ff))) (q (q (w 0x15a44e481ed1675 0x7fe0ff8555138e 0x2d444e3855d1cad 0x175e2a88d108aab) (w 0x271a3bacaef13ad 0x1d5c3ba855d0f12 0x2f523bac9410aaa 0x15744e3882981f2)) (q (w 0x1d5c3b988398aa2 0x332c2aa89d70e6a 0x210471d891a9083 0x1d5c3ba86170c22) (w 0x25042aa89d70e6a 0x17342b488108eeb 0x27640ff87749023 0x344446a8bfc8eeb))))))))) (q (q (q (q (q (q (q (q (w 0x1fea420c4ff0ad6 0x25042aa89d70eea 0x2fda0ffc9d903fe 0x155668189c9003a) (w 0x1b9435386ed17ed 0x1f2c4c1828f0f46 0xddc0418e590f02 0x275a147c5950ece)) (q (w 0x1b964df828f03da 0x31ec40883eb1325 0x1fdc6e58879028a 0x2724376c4ff0ad2) (w 0x16844a089c70dca 0x165414789d70b4e 0x1bb2147c9bf1306 0x43472c46e59306))) (q (q (w 0x260c3b98753139e 0x1bb64e3855d0e6a 0x10c462347758dca 0x7dc2ae873501b6) (w 0x11d465789d48863 0x17bc2f2810d113a 0x17a458c89cf10fa 0x1dcc3f787050ea6)) (q (w 0x10c40fb81170222 0x260c4e889c301b6 0x26fa088c55d0e6a 0x310c37641178eea) (w 0x273c08689d48863 0x1dcc31b87530db6 0x44406d801f0ef6 0x7dc2ae87351306)))) (q (q (q (w 0x4462028b1e803f 0x332a00fc01f0df9 0x15a42e685bb1a22 0x7c4e381f789fe) (w 0x45c21889610222 0x396200fc28f137e 0xeac3088ccb1702 0x275c3e583770106)) (q (w 0x8a00fc9bf003e 0x12844e38d311016 0x15544b087cb0b96 0x202c74789c6822f) (w 0x332c08b8b010046 0x15542ef861112c2 0x1bf2041c3770106 0x275c1ac891b04f6))) (q (q (w 0x26fc00f89410106 0x20e42f89c8803f 0x7e4ec81ff003e 0x36a208bc6d31cb1) (w 0x45c4ea89830a66 0x7e00f89cb13b2 0x22f4475863d0c45 0x23a448d8abf045e)) (q (w 0x71404c8c7f0ab6 0x1cd43bb8573019a 0x27245d68b3b138e 0x26fc3ec801f0f52) (w 0x332a04cc6d300aa 0x1ea44de8653005a 0x2643ec84e90ada 0x74c35d402d803e))))) (q (q (q (q (w 0x1a544c28da90bfe 0x332c20b83f8819b 0x271c28989d70bce 0x1f9c4b083d9019a) (w 0x2643ec84e90ada 0x1b4c02a89bf003e 0x2504117891b03d2 0x1f2016c02d0456)) (q (w 0x8bc6c2846d165a 0x32140bb86050886 0x13a404c856d005a 0x158c415402d8fb2) (w 0x20ac4e34099803e 0x246c2b1801f0f12 0x272c041802d1396 0x20c4e540cd805a))) (q (q (w 0x36146e34117805a 0x15c4221819d0a8e 0x33626b80cd022e 0x45e43c83791b51) (w 0x15c46c2846d00ce 0x5de06684b909ae 0x13fc2b482131041 0x26fc04c876d138e)) (q (w 0x25840bb891b0956 0xb44e589830c32 0x33425c84d7003e 0x26601689cb0106) (w 0xba2066c44305d9 0x4f443c41779102 0x36a40e9cd2506f2 0x271c48d8bfd03ff)))) (q (q (q (w 0xa3e2b18b5c8427 0x272c3a889cd0426 0x1e22109c01f005a 0x2643d482130302) (w 0x271c00f802d038a 0x20e01689cb0106 0x20c109c7390da1 0x20e00f802d1396)) (q (w 0x7c01682131395 0xdde6f0801e85db 0x19c0c380c510f1 0x5e466587190e36) (w 0x3e46de843505f6 0x260c2bb8bfd0192 0x184c68c80bc8193 0x3a3c4498ccb0f06))) (q (q (w 0x1d244e484ff0ad2 0x260c4eb8b3b1e2e 0x34946d44187938e 0x158c48d813905f7) (w 0x61c1bb85571392 0x272c04c808312c2 0xb617689c7005a 0x2c5419440839cb2)) (q (w 0x50c2a3409996e6 0x10c62218bc8882f 0x11a223ac5511999 0x11346d4451396d6) (w 0x149c514806716f6 0xd922aac577086a 0x21e22f2c179077a 0x13fc6d188171246)))))) (q (q (q (q (q (w 0x1cec03184ca8bdf 0x8c48d87651282 0x375c514892301e2 0x1e5a031cc7b137e) (w 0x10d42f785250092 0x34443b28ccb1baa 0x15a46ce84ff0ad2 0x41608280228a4b)) (q (w 0x1ef22f7c4e30c7d 0x13da12cc6c504b2 0x186466544f7871a 0xc8619080228c6f) (w 0x19243038e211391 0x1d54678463d8f9a 0x1b6e5168b0e8da3 0x38a376c6871495))) (q (q (w 0x3492071c4a70fa2 0x3fc01144a7827a 0xce619c802281ff 0x8a084c32b0211) (w 0x3cc01141018202 0xcde19b802281e7 0x8a38cc74b0045 0xd84011474b8e9a)) (q (w 0x1d36570802286c3 0x8a1a9c3530045 0xe84011435586aa 0xd9619583648743) (w 0x8a130c32b04c1 0x2bcc01143b18762 0xe7e1cf80228eeb 0x8a3cbcc930045)))) (q (q (q (w 0x343401147cb964a 0x1fee67a80228fdf 0x8a40bcd390045 0x2ba4011467b8cf6) (w 0x21366838022908f 0x8a427ce0f0045 0x35dc01140eb81d6 0x22e6718802290af)) (q (w 0x8a07dc0fb0045 0xa4c01148bf9346 0x23ae4cd80228527 0x8a447c32b111d) (w 0xcac618431f863e 0x3be077802291fb 0x3b3a334c6690045 0xb4c01149018656))) (q (q (w 0x24fe4fb802285a7 0x235a049c32b0125 0xcac09648d78656 0x250e4a58022825b) (w 0x8a0e1c32b0385 0x17401148339066 0x23ce479802280bb 0x23218ec31d0045)) (q (w 0xa1c011408d8656 0x252e19589ea850f 0x8a4afcc350045 0xd1c01142e185c2) (w 0xce0198022868f 0x8a3f0c7e10045 0xcac2f240239a16 0x17964dc87728657))))) (q (q (q (q (w 0xb8a4b1c1290af5 0x2d141d742e383b6 0x24a423e84c892d7 0x260652383af0ac2) (w 0x26e44c08aa3148d 0x2aa425885fc9303 0x26022fec7770f5a 0x23121d3c3a706ae)) (q (w 0x1520a3c1470282 0xd721d3c981074e 0x26e44e48987962e 0x165c189499b80aa) (w 0x1b245c787250e56 0x165e227861701ce 0x181c5d48b2d088d 0x12ec23b83c10bce))) (q (q (w 0x16943e4856d0702 0xbe44854381854a 0xf0626a852c85f3 0x662223c56d1ab1) (w 0x2dac0e441998b0e 0x181c3288de50782 0x12ee30d85528393 0x1da42a2872b1c3d)) (q (w 0x15a4688452d8892 0x5d474e455389fe 0x2bdc32f88ac82eb 0x1ddc39e83cb062a) (w 0x1a0450c8587871a 0x43c07886d8915b 0x285c18d866f12a6 0x7a443488ad14f2)))) (q (q (q (w 0x192c1548ef70fb2 0x17fc4a186ff130a 0x264c3ab84850b66 0x318478084350896) (w 0x15b42238dbf08da 0x25ca36cc4e909fe 0x1d408c8953135e 0xf2c036892d0996)) (q (w 0x1a4c496406d8e6a 0x192445889730bbe 0x1b450b87d90fce 0x132e30386fe80db) (w 0x250c36b806d1401 0x226459686d8915b 0x22b4500806d10ae 0x2a044c287d314fe))) (q (q (w 0x22c62b684e90996 0x8cc60283071b51 0xf4445f8c1d071a 0x1fdc4b982651132) (w 0x22c41e78b630eda 0x7a453f8a17115a 0x192c40e87d30fb2 0x13fc2b68d57130a)) (q (w 0x132c54089a509d2 0x36a44ef829684cb 0x285c1c682a7115b 0x1ccc0368a0100aa) (w 0x29fc41986bb018e 0x34c21a853b0946 0x18142ff864f12ba 0x14c454082650bbe))))))) (q (q (q (q (q (q (w 0x13a436984ff0ada 0x3c423c406d8996 0x1a0450c42659b96 0xacc23c89230892) (w 0x1fdc3b68a17131e 0x193e27f856d0a76 0x1124005848f1d39 0x14ec3b6856d1246)) (q (w 0x300c63b83c0891f 0x1b4c74e48b18ada 0x39fc4588449131f 0x1fdc3b680550da6) (w 0x12f24d1c56d09fe 0x123e4d18017091e 0xa5a4d1c3cf10c1 0x3bdc2ef89a3054e))) (q (q (w 0x31c076873311ee 0x14ec251864f1022 0x12f430384491d1e 0x5c4a186d718f6) (w 0x193e24784ff0ada 0x193c1598f0108f1 0xace2b684ff0fee 0x112434d8c030469)) (q (w 0x137c32784ff0ada 0x193211ac2b3086a 0x13ac36682330fb6 0xa40ca846f09d2) (w 0x1c5429385ff0b26 0x37dc21c81ad001e 0xf3c0068c1d17fa 0x13fc3b684d30ada)))) (q (q (q (w 0xa611a864f091e 0x22640cac6811195 0x13fc3fb8029035b 0x14e2014c64f0ada) (w 0xa45b582b39032 0x13fc3b684d3046a 0x7a43378a188053 0x26143258a8b0fb2)) (q (w 0x1d5c2b684e90996 0xa45b58a030bfe 0xaa40878a891d3a 0x12b463b841b117e) (w 0x17fc4d484ff0ada 0x2d1474e423596d6 0x14a405e8b2d0896 0x26a411a87130e3a))) (q (q (w 0x13fc2b68b6b0bfe 0x2ec2fb88ca846b 0x110c60187130a52 0x135430288dd09a6) (w 0x123e27f856d0a9a 0xe3474e89891431 0x2df421d80f712aa 0x87c4d3443b908a)) (q (w 0x16441ec8a1912ea 0x22b2256c75715a2 0x3234304897506f6 0x280c21d84ad021e) (w 0x3a3c54484df0052 0x31c2b684351066 0x13fc25187130a76 0x2a2c26581748053))))) (q (q (q (q (w 0x8d415940298052 0xa60148175891e 0x2ec23380491d01 0x1aec69284491162) (w 0x14ec25187130052 0x15b40ba84df086a 0x36346ea402989fe 0x59e0b3802882eb)) (q (w 0xa40b3868100d9 0x29fc1ec80988053 0x2a044b98953125a 0x2baa036cc610d02) (w 0x59e18a837b162a 0x377a11ac7e51119 0x21a221dc7d9060a 0xaac75383cb180a))) (q (q (w 0x13143748ef7052e 0x8cc1dd86510146 0x1d341be82ff0876 0x18c40088b4500f2) (w 0x134c3a782cf00da 0x181427f88dd0286 0x170c4c9855309aa 0x153409980bb0ada)) (q (w 0x5c25e85b30032 0x1e2401485c10b7e 0x16fc2d980190c0a 0x237425e8c610052) (w 0x16cc00c856d002e 0x1b627f80290b7e 0xaae5448cc915c9 0xaac50c835d0f11)))) (q (q (q (w 0x1cf40f583d90132 0x29dc5018975125e 0x1b454489551516 0x12f42e185c10b2a) (w 0x4cc0a188dd0aa6 0x5c30284d30e9e 0x16cc00c854d0ada 0x3a7427f80290b7e)) (q (w 0x13fc2b6801911ba 0x1b601485bf0b66 0x14842338b2d07bd 0xaae0e58a1c83d7) (w 0x15b424d88dd1d39 0xa42df85b309fe 0x232c02486d88777 0x26a40f5852b0872))) (q (q (w 0xeec274806d0052 0x181416788dd0a9a 0x134c3b6856d0886 0x66c0a743df89fe) (w 0x15341dd84e900da 0x134c3b6856d0886 0x2b9c23f419b89fe 0x110c16784ff03d6)) (q (w 0x66c11d8f0103d7 0xa403684e90c0a 0xeec2b684ff11ba 0x67413581ea8337) (w 0x18141ef819b02b2 0x13a403680290ada 0x16cc2df82b30776 0x17144c940298052)))))) (q (q (q (q (q (w 0x1f643f3406d8b6a 0x292a0cdc56d09d2 0x23d20f5ca530cfe 0x4dc49383bb88fa) (w 0xf7e523813799a2 0x15b428e8c83193d 0x153428385ea88fb 0x15b42cc89ef11ba)) (q (w 0x15b426f8d84891f 0xe5404844ad8892 0x21245be881f01ee 0x293c42d837b108a) (w 0xf644a681191446 0xd7403e84668123 0x4404883a50efa 0x19242ef84ad0216))) (q (q (w 0x2bfc24584df14ae 0x8ac2478391193e 0x25b4118890508fa 0x15b456e844916d6) (w 0x1da43eb833b1332 0xf7c2cc8927149a 0x141c211814e80fb 0x137c2a385450e56)) (q (w 0x23ec3b4856d0892 0x2460ac8a4d0676 0x1d943c386110f75 0xd0e18a83428463) (w 0x11246c889231145 0x6c452688810ed2 0x13a4715855111f6 0x127a1c8c4ab1492)))) (q (q (q (w 0x2c9c1be85850182 0x228c2ef850715e2 0x1aec6c380690122 0x29344408449088e) (w 0x101447d81b10722 0x38ac2a8811903ea 0x25b42558a4909d2 0x50c4b4409187ea)) (q (w 0x64c6bf80691146 0xe4652688fb0892 0x11b415685050a19 0x2c00480730326) (w 0xcec0ac839119a2 0x293447d84490ed2 0x33420c9ca4b099e 0x2460d881930122))) (q (q (w 0x147464180390935 0x158441540398ada 0x28840148a110327 0x44c16c43918c0e) (w 0x1cfc1cc8cb28227 0xe563a883da85b3 0xbc21edcb8302c5 0xbc63a38b7d10fa)) (q (w 0x19c2b8813d02f1 0x3d4074847887eb 0xc541c58e1081d3 0x32ec24986a481eb) (w 0x11f61c687410f22 0x318a245c2ad08dd 0xcc2256ca9f1692 0xc541c680e104e6))))) (q (q (q (q (w 0xe3442140e18b42 0x313c15d86f084e7 0x284c1b184c88577 0x298c35e8440897b) (w 0x328452c444194b6 0x11044c389290ac6 0x298c50987cf060a 0x110626484bd1372)) (q (w 0x298c4ce810d08bd 0x11041ab84411426 0x125c2ec44419426 0x12f63a98e3c88bf) (w 0x121a262c5c107c9 0x201a243c5030a02 0x1ef2265c61d0e3e 0x3adc3e544cf95fa))) (q (q (w 0x217c4e544d38f32 0x14365d68b3a89d7 0x2e8229cc4e91249 0x8545de45858f9a) (w 0x1ddc65889610c1a 0x39622ecc9c10f52 0xe345bc45eb89e2 0x7e4131840b067a)) (q (w 0xc4c42e884b07a2 0x12e46d488ef12c2 0x2ef42ec860d097e 0x143411285eb13b2) (w 0x170c01489c9003a 0x39c448d45d99382 0x1cd43aa85d90bef 0x176601489c90a1a)))) (q (q (q (w 0xcf44df83bd17ad 0x212c07c806b04c6 0x36a4477891b0626 0x12e44ec8c6d11da) (w 0x17ac4b084bf0982 0x137411483670c96 0x14344e085d911f2 0x170c0cf80291392)) (q (w 0xbac602406b8106 0x8a63aa831107a2 0x258410d83511235 0x14343aa81e90452) (w 0x25840f782288623 0xd2c188864b0c1a 0x13c44ec80831382 0x272400e850d09b6))) (q (q (w 0x396403589410052 0x9dc040891a8623 0x2bbc4b080a10ab6 0x276431c8adf141e) (w 0xd2c3f1898b0096 0x26345a2820b1382 0x743aa8083088a 0xa44e4850d0e6a)) (q (w 0x136c188859500d6 0x12e72c8da90d7e 0x1ae01488311391 0xcac16180770119) (w 0x16344af81bd037e 0x89432580c90c46 0x13a460e80f90f4e 0x74035855b1236)))))))) (q (q (q (q (q (q (w 0x12c34a80291392 0x8a2035c7a90106 0x272428681ef09d2 0x17da046c9410052) (w 0x1cd43aa833f0436 0xd2c04689610a1a 0x1ac01489c9003a 0x246a035c0831382)) (q (w 0x23fc2ad808d8aaa 0x1a54286806b1996 0x13a401489c90096 0x332c31e808c80d7) (w 0x276427486ff0c02 0x2724286873500d6 0x396402586950052 0x1d5428687351c0e))) (q (q (w 0x13ac025c0291392 0x23632f89cc80d7 0x272c2d3838d05b6 0x4fc17d40a18096) (w 0x28442a8a9f137e 0x1e4c48d8e5312c2 0x12c4e585a704f6 0xe344ec806b1392)) (q (w 0x332a050c01f1382 0x2a8430b861117aa 0x1ac4e4856b01f2 0x1e442ca86e48193) (w 0x246c2b187730e06 0x102c1e489bf0192 0x272402589cb03fa 0xe344ec873500d6)))) (q (q (q (w 0x2844a0801f1382 0x310c4df40c990aa 0x394c48d85631c56 0x12c4e580c912c2) (w 0x3264ec806b1392 0x1c0c197808d1975 0xe3439a87730e0e 0x3245be801f1382)) (q (w 0x246c42081fe811b 0x12c4e5808d0ac6 0x25044ec806b1392 0x190c242408d8142) (w 0x16ec30887871782 0x246c41c88411996 0x260c2a885630bae 0x1d9427f804b1396))) (q (q (w 0x18da050c06b1392 0x378404640c98c26 0x324550812c8453 0x1ab44b08b770272) (w 0x3e441c80831382 0x250411485631236 0x12c4e5808d107a 0x36a2046c06b1392)) (q (w 0x22e443c42298ed2 0x272427f813d0266 0x8a441042c380d6 0x368c20c8ccb0586) (w 0x272427f80ff0ad6 0x8a6046874b00d6 0x26fc4b0810f16c9 0x27645508e5315ae))))) (q (q (q (q (w 0x304c2c0870b0e06 0x25041a58d4b0f22 0x1cd43c589c10452 0x15ac53780ff01f6) (w 0x12c4e5808d0e96 0x20c03589c909fe 0x246c2b183768453 0xb0e02589cb0452)) (q (w 0x33344ec81f71099 0x23439a806b1392 0x272c114891b0ac6 0x36643c8408d8096) (w 0x2344a0834b0b4e 0x8a448d85630586 0x1cd43c5804b1396 0x273c2ef8d56811b))) (q (q (w 0x1c0c3a989c111b6 0x272c6f08773003e 0x1cd403589c90096 0x1ac3c489c8803f) (w 0x36a444081d283ef 0x7dc2ef8633098e 0x246c04189c1040e 0x169c00f85510ac6)) (q (w 0x1ac4e4804b1396 0x7e04688e11142 0x3244e083d112c1 0x177c41c80831552) (w 0x2840fb891b13b2 0x12c4e587730ac6 0x2b6c39a806b1392 0x7c4a0808d11b2)))) (q (q (q (w 0x235463d8878811b 0x15a437287f70892 0x26fc4e7859709fe 0x1d443ab875313b2) (w 0x272400f8941011a 0x1cec745401f80d6 0x3a340648788811b 0x7c4eb84ff0ad2)) (q (w 0x246a050c06b1392 0x333442b856303fe 0x1cdc05089610d3a 0x25042a989d9139a) (w 0x12c4e585cf1e2e 0x7c4eb806b1392 0x3762050c0831382 0x272c34e8ccd01f6))) (q (q (w 0x1cdc04189c10096 0x1ac4e480a1139a 0x264c30882a883a7 0x1d244c185250896) (w 0x15a400f89d71d1a 0x7de03589c909fe 0x158c4a08e951235 0x12c4e58ccd03a6)) (q (w 0x273439b801f13ae 0x7dc4ec806b1392 0x110c03188788097 0x258406481871a32) (w 0x2844498df70096 0x20c2b48e8d1382 0x13fc00f89d70e92 0x7e285806b1392)))))) (q (q (q (q (q (w 0x3d2025c3c10c91 0x27a031c3c90252 0x271a035cc6d07a2 0x2702041c01f0326) (w 0x1f4c70d409f85da 0x30040218ad08143 0x61e1e58bb68193 0x303a041c0831235)) (q (w 0x16dc665899309aa 0x15c400f89830b8e 0x13a433f89d483a7 0x2dac4e785ff0c96) (w 0x21e40458ccb139a 0x17442b881390266 0x22e6e9822503a6 0x15c40458ab3022d))) (q (q (w 0x19c6bf408b844a 0x7c04580090896 0x1384122408b8ae2 0x34f430b872b1e0a) (w 0x15c42618d9d1a86 0x84c4ec41178892 0x7c4e38e59022e 0x35fa045c08b1396)) (q (w 0x15c400f85f31b6e 0x2e0412c8a8e83a7 0x332c0fbc4e10d4e 0x22e0458da883ff) (w 0x2762114c4c31b51 0x1e040ff42a98326 0x1d944c183090f8e 0x359c2ef822883ff)))) (q (q (q (w 0x8344e685a10cba 0x270410989d90abe 0xb600f89c7005a 0x275c0ff86110451) (w 0x271c10989d9005a 0xb6045891b003e 0x172405086070551 0x22c48d801f138e)) (q (w 0x2762050c02d1396 0x246c00f89c70b1e 0x22e05089d70116 0x332c4c986c3015d) (w 0x1f3432485c70b6e 0x15b4274808b0c0e 0x39644c1802d1396 0xb600f89c717ea))) (q (q (w 0x22e00f8bad138d 0x1c243208bcb05b1 0x31545ca85190e1e 0x112444081d28143) (w 0x22c4e48da90ed2 0x22c4e4856d0106 0x181c114408389d2 0x22c4e4808313b2)) (q (w 0x145408b80d68107 0x33343828da913b2 0x27244e687430ee6 0xb44a085a30116) (w 0x272c00f89c70aba 0x130c4ec40af8106 0x36ac66685df1b52 0x25044e68743113a))))) (q (q (q (w 0x157404589c9005a 0x2ba016c01f138e 0x20c4e5802d10fa 0x7e00f89c7013e) (w 0x181c3e483f70095 0x7c72c402d8ada 0x12e2e28b7e803f 0xe042e286c90935)) (q (w 0x239a041c02d0b4a 0x265c77b83050892 0x3c31a408b8052 0x18fc00c8489002a) (w 0x22c3b286070612 0x1f5c2b685e709d2 0x22c0418a408117 0x1f5c19d856d0bce))) (q (q (w 0x7452b408b82b2 0x27e0458a67175a 0x142c057cbad074d 0x3c6c3418b2081af) (w 0x11044c085c10e92 0x45e202833b133a 0x45c06b801d026d 0xdb2045c08b013e)) (q (w 0x1f5c4938579045e 0x24a45cd839c813f 0x189406b809f003a 0x364a04fc7d7080a) (w 0x20c27483090c7e 0x16642b686070bce 0x41c09f0fae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2576175535806559587752570792615984),(3,3456776133339973017135667135255494038388785156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16980287575),(15,1376296),(17,73752592536779443454320692),(19,548888),(20,15101255893),(22,9408979020254092689623),(23,25388475337674377253666820),(25,544758907138882669340208971828),(27,9076784491345179041942),(28,77380587588825184741286048),(30,3925393985485532187203847015520147696536199188),(31,287231407963689860433635999773),(32,4685909879624235917343),(34,9408965510005369061569),(35,83569393983512),(37,9445872508951267483836),(38,118761216049287),(40,224307217989731),(41,8523377665533124206727),(42,123708011634800),(43,9076870067985174675633),(44,59847953106111429574983815),(46,436896446344929305),(47,945896811412502722554310058062),(48,84628386437713650757304337),(49,292180145806250819761696137245),(50,1148552611329007782),(53,38388006850631809420754975),(54,9335065932723656384674),(55,1040449725516685462),(58,38388006751547119590645782),(62,76472860080327695318810679),(64,69823325219966388360159297),(65,9408979012005607686168),(66,1071983720008499415),(69,9335065917324519727129),(70,11363487112521276694548),(71,68725181440025),(72,64077754475566205757743129),(73,1139537709519003701),(74,68010268680586249578455185),(75,4422080338314117699579800034803847),(76,309520675420667692544063414297),(77,9408852904619977990301),(78,1491011),(80,20771540421459993519117905638614867988),(82,1144053406526529648),(83,1008922871206715417),(85,673467491848248150193405566990),(86,216060880781411),(87,1013427578131193941),(88,8892123365033083256968),(89,63777379115033),(91,4828255632155160073100154185134072239816556584),(92,15827698258648691277843),(94,340322912878049595222113151707322227269766),(95,1040449725516931225),(97,11806488200064943775769),(100,11437512784544503603207),(102,972895730904850585),(104,16979361879),(105,1139543211977121997),(107,123709421002837),(108,1148538315798208669),(112,21104030021517404679707631406633361432),(113,77077323008161510090875033),(115,1148544913740849359),(116,7563894739682481840262),(117,968358592548855860),(119,55011622525754514354896924),(121,117107988783156),(122,292173496603562474858977927190),(123,1387141674270367764),(125,990910129816936500),(127,117108257234996),(128,86321663090740),(130,117108525670452),(131,1148541614467727558),(132,5756068780064155664437),(133,76776124611458376238514308),(134,9408924972108614131874),(136,106106496286744),(137,51513548157273642575244132079219400710),(138,5192891137763879513681250902474782),(141,73753330402038788383760496),(142,14647012062339038109700),(143,1711436585125765173),(146,1396163717401862163),(147,1013432525396369508),(149,9408879927316113047702),(150,532372252047390523300372447285),(163,7896030709700805820502),(168,7895918115861831000198),(169,9003024536647970824339),(170,105564056264806),(171,14362271844),(178,10330559516384411435016),(179,38388006706510022328950809),(182,130857387614374),(184,139646433239129),(185,314474553411841525468658655257),(186,609131789255725618004038811783),(187,69823436044574059931295906),(190,9372081014208897974367),(191,1144019871287582878),(192,9371954918371362455710),(193,8855437072709656502429),(194,1139528366354497600),(195,96718751479049958212427805),(198,9039904516195933970589),(199,15503483006),(200,1335422),(201,8523522073),(202,1035908187637710949),(203,16980295780),(204,995397782834741403),(205,1085491219684401311),(206,8191327264457945718919),(209,16107626649),(210,11363613213309903577117),(211,1040450275071107208),(212,9445818456959444320409),(214,126453636186244),(215,2089123),(216,14227923028),(217,9445872500154771431508),(218,450656118093146690296769593397),(219,68010268680583500598075549),(221,67405547471320955692974104),(225,5111711971772292256281481385705525),(227,1008926177124515936),(228,9445881507353825304736),(229,16107708528),(232,6715263396914370191391),(235,5192923331760428754422200556494872),(236,9076622340864584368191),(238,314472436869256960633098190880),(240,38388006954214600514904086),(242,42540427933790804815619321815931297954),(243,77380587521266242058182813),(245,131955623256148),(246,8389402711),(251,5192928284428645743150858201481373),(257,636377653975247134263221035196),(261,132506654990502),(265,8523620437),(267,285857938298936282707408083334315654616395251412582444),(268,6912933941),(270,1013430876867125393),(272,534855084076622375872529350801),(273,725165861937872960),(275,77380144655278989489971345),(280,1153061708313092311),(282,1553778156534546436),(284,77380144799411771630887057),(285,123709487833223),(286,1148557009375518910),(287,124809670992077),(288,8523546677),(290,8523364151436378431641),(291,12886237208),(292,8302034751047588905117),(294,314474553042879622396837797929),(295,11363649248705133297709),(297,10773348923201055662084),(298,11806208975238309601309),(300,633902378359595188228338614447),(301,8523653208),(302,94569275629700),(303,68010231742054406217244806),(304,94569074032693),(306,544758907139062813325907894406),(307,11437445232199360462895),(309,10939588632),(313,309520675531379683284700413984),(314,114859316629765052390809620),(315,819750800968704134),(316,1035927981531660455),(317,563003283292266521),(318,1035927981531652230),(320,8782575547291691768124030245576745),(321,571993588077164204258500034696),(322,77380144799408471955210376),(323,959348643239198744),(327,64877964828697),(329,1153060607123234868),(331,15436283928),(334,1806001728584532012),(338,1148557008301646014),(339,2576153250165031459983562138394644),(341,16107044928),(342,132505782591621),(343,102266259734690),(345,1013429777355882700),(347,628950012817080541043446350017),(348,15436316700),(349,5192928284428498146678623201370274),(350,9408920465212465315952),(351,5192853996842175082208334248607768),(352,139103321989303),(355,9408924972109620846761),(356,604187585180118107064603558021),(357,39553070138615071318836463084618319788577432862759),(359,1103503968993730758),(361,9445872508950931791924),(365,15385147558008749203492),(366,1035932929870848134),(368,138546787024920),(369,927846536733384838),(371,940931148534693700615275003949),(372,571993588077150698957176062084),(375,69825498357785),(376,126033911292098154500366356),(377,122105418783589787157012497),(378,84628386424209449414762518),(380,96719378794475644867059741),(383,138554371571901),(385,1153054009516892333),(388,1148557009375387855),(389,8301989684811255152668),(390,1139534415213011140),(391,959381083128012935),(393,130857387475110),(397,314474552821352054828417941533),(398,9408979012556504358964),(399,633902378470167539337678536756),(400,12013690932),(401,596756921153919078720158818454),(403,7748474768760792842387),(404,11363757329598631878681),(406,1387141674136010772),(410,3514653),(411,11074183220),(412,9002857882567748780084),(415,68010158000121807321170079),(416,8523368657784918974599),(417,11437512780696078565398),(418,6715317457704702353462),(419,9002970478055991173172),(420,116558433886297),(422,15385147566806989807669),(425,12282306612),(426,12282175540),(430,12953395252),(431,12953264180),(432,11342651444),(434,105565331456053),(436,1153054011261837361),(439,130870721258093759498174490),(442,9445746394417000456352),(444,127008022667411),(445,11437553313092724842521),(447,287221736446438968159098896404),(448,631425893449107672498221531288),(449,2271904730338006225373277352116270),(450,7084369465202650300469),(452,51181200588555842052574401777100816388),(455,950348592085876873),(456,8302039254096587259929),(458,14093884496544566468639),(459,954846691805896757),(461,869298643609600157),(463,851275997957562420),(464,139100906020916),(465,1139537164662710374),(466,139101174472756),(467,1013427578131193942),(468,864796144030818462),(470,9445872508950931800237),(471,16107880534),(472,139100905775156),(473,14362222678),(474,16107880533),(475,138552828133500),(476,1139532216055480416),(477,8892344070005348048983),(480,131956496613585),(481,15436775508),(482,824242854582845526),(486,14362001449),(487,1013428127954034847),(490,604181237950387025266886254740),(493,2352977409606350870395089460576276),(494,14227767337),(495,76472860089345346040922167),(496,1139543210634780829),(497,232759326963664201220714864660),(498,139103255052384),(499,139098824826910),(501,1148538315999994006),(502,1720444882952806462),(504,860288145685758111),(506,968361891083747463),(507,1148557008301678808),(508,1139543211977056432),(509,1153045213557809305),(510,5838905369),(512,1040449725382467729),(515,2352969983477604496554597858672669),(518,8265123246852460290144),(523,8191327264457341788307),(524,9002997515050206601364),(525,9076798003793396162710),(526,8389320729),(527,5192928284428313634194741529944150),(528,93394205601230858849075253),(529,9076838540038333137031),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,972894631259168916),(536,7969961827575019020423),(537,1319609671501783044),(541,1085497267669442729),(542,116561924366468),(544,1148535560240545856),(547,1040455223410819208),(552,8302025743848468381855),(553,1040455773166428295),(554,1035945575865442438),(555,15436791894),(558,76473782561672966346342588),(559,9298167940976811319452),(560,1153045214430683343),(564,1013429777422925957),(570,14563663988),(572,923326993851793540),(573,9445872510601541673173),(574,7708216907519667890909367100678188),(575,932334193106534532),(577,981902380739707084),(578,986377388634980484),(579,117112150016204),(581,8892312547007180898437),(582,981902380337037398),(583,626467483646488384835385999518),(584,2271899778577775274351287710793772),(586,7896071240446439505981),(589,131956026753228),(591,7564052382712138514580),(593,1099002018432434381),(594,16913375373),(595,1040449725718012039),(596,954843394345042007),(597,572010482681241625),(598,292173496529775498564542390301),(599,16980295843),(601,4612235504314862706717),(605,9408812373322172194969),(606,56631358824473),(610,1139532216122646624),(612,14362673238),(613,9408911459111648346271),(614,17047404663),(615,633902378359595186575514108066),(617,5132046388157585925557391514157108),(620,69824693051417),(626,77379554463065167250333855),(627,1085494518890045575),(633,1144037465621373086),(634,529902414494705247877689942041),(635,37782326460230225082359828),(636,71939609662750368669941926),(637,1013428127551381666),(638,14757800630218742456338),(644,74357940935342691024519315),(648,131955825483926),(649,8523409190731657035909),(653,7932987261437885997188),(654,1153045214095073440),(655,64877025206325),(659,990910679573102740),(662,9408879931166081867983),(663,9261364524272049627284),(665,9408924972110761697442),(666,12617996333166656798742),(667,103367843577020005286076438),(668,8892344075504248422557),(669,123709353992340),(675,999917878962077846),(678,123709488226454),(681,140202162692303),(701,309520675531348156986387849238),(702,77379554481078466382405785),(703,14757823148216879308818),(705,126458200227942),(706,1148550411231813822),(707,38388006913682203868569632),(712,11437553318590417379350),(716,1139534415212847257),(717,9335065932723589333078),(722,1148557009174143191),(724,11363757363134139375652),(728,64877024944153),(745,77077913330993465621053602),(746,37783433354930146722947097),(750,1148550411634614491),(752,126458064961577),(753,6715326495144419672197),(754,117659958935640),(755,9445872500154771898583),(756,841837009926003066741801500692),(758,9408852910117939150934),(759,9335137992517187469517),(761,9076770979995400216723),(766,4259615217133325877717608864581077478777798686),(778,5152341173534668555024111376777366),(783,968374535534575763),(788,38388006895667805359087654),(791,8523368657784918950023),(800,11363577191111095369757),(803,9076770979996205637767),(810,116560447070262),(811,1884387),(814,13023964321523876692053),(817,4612122914324849532953),(820,77078356138425126470737972),(821,117661972742198),(822,11843381719552337100862),(824,314471831225602389870454767636),(827,9408924972109419520162),(829,77078356138419625489850420),(830,314472437607126708736328433696),(840,33854018585804027250196524),(841,38388006882151508784439321),(843,76473561187221734990135458),(844,9335137992517052792985),(846,4685909879623765975069),(848,14020088513050473570349),(852,69521204585168447445450885),(854,4686035998006323879967),(855,1139529467276009605),(856,138554371571884),(858,68725986992183),(859,1711437685778645052),(861,1085494518890553540),(867,1153054009650970799),(871,93546884657310669365354282719576020282072308971175960),(872,14227800151),(875,999917878961954963),(877,116556756082713),(879,15503482966),(880,8301994186211859808392),(881,77078356151944722653913250),(883,314474553264303625318252920892),(886,14228004948),(894,12953509940),(895,9408924968812025708757),(896,37782510927670961842331673),(904,11437373174605322534943),(908,16980549684),(916,1130507972356915350),(930,77078356093389130196861087),(933,16443416628),(940,1013431426018992285),(951,9445881514501254865094),(954,8117540287063797211188),(956,14020088509750731038780),(957,4612172457770585071636),(958,1153060606586691772),(959,869283245211238424),(962,1085486271345246344),(966,972894081033347208),(971,968391031027605556),(977,1153060608667254972),(978,9224385467181551575197),(979,1013427027301343385),(981,69823657410009289765150852),(983,5192923324204827137579403676155928),(984,1720444884026638398),(985,15237582613718174720022),(988,2211045119104011747347490360803356),(992,1085486271210520709),(993,14093884498192089202719),(994,117661972824128),(997,1139514621251829812),(1007,631425591586592153365460287678),(1008,1013427027905290292),(1009,1148556459619655887),(1011,77379554463065167451660447),(1012,631415919036265032420110344324),(1013,562998337637621789),(1014,1823994134176776196),(1015,9335025395928627650612),(1016,77379554463065167250063519),(1017,11843372710703680684092),(1018,348491351279994077998798832915197543850145),(1019,972895731106373767),(1020,3547445),(1021,968361341596360756),(1022,77379554476576516424859807),(1023,3481873),(1024,2150173130585465956269840052797468),(1025,8265100695865148883040),(1026,3219733),(1028,131956831289445),(1029,3579091735397427044381),(1030,9408807852129016660127),(1032,968391031631618195),(1033,3514649),(1034,1013428126947205273),(1035,134698496589876),(1037,1013428677172592773),(1038,17047535735),(1040,9076770979996205965462),(1041,3252517),(1042,131956295262421),(1043,3186983),(1044,972894631258988697),(1046,14499618272979467206722),(1047,1783483730447679532),(1049,8117540287063797563444),(1050,1842030525603495980),(1053,5608467797629437927477),(1059,972894631594336308),(1061,3547447),(1063,8302025742199402209332),(1064,9445746397716005167311),(1067,118211795263540),(1069,954848886466486293),(1070,3547457),(1072,15436333086),(1073,14647120165776485146642),(1074,38388006850631808145678353),(1075,3285353),(1076,16913318012),(1077,9002984002601855688837),(1078,126035018231867610875183154),(1079,127243944051482240049889330),(1080,130568490055422470280331314),(1081,1040453574210543826),(1083,14362140758),(1085,37783433390982034291671069),(1086,3416405),(1087,37782326460230225082359833),(1088,1040450275608494213),(1089,77078097884006443927306402),(1090,1148550411634614448),(1091,83570198880280),(1092,3514711),(1093,1144030863786229849),(1095,864795044049289269),(1096,1884201),(1097,1139531666433941652),(1099,11806208974137992667153),(1100,80273342496868),(1101,72846082639509208333557920),(1103,954848893110788124),(1104,3514721),(1105,954843394345042004),(1106,1135023664531472473),(1107,864771401797632064),(1108,1134987379439861884),(1109,3449189),(1111,6510272565),(1115,1143994578694602878),(1118,1085491220154163353),(1119,66498779337645338905329716),(1120,9371914363979785339006),(1122,963850593599782998),(1123,68010158000121807321161881),(1124,819735405523927094),(1125,1035908187637710950),(1126,684627416702812184),(1127,1008886589873487968),(1128,9076901570639692087446),(1129,7969723103255637049476),(1130,995412629462950021),(1131,5756068781163868618805),(1134,8523409190731657134287),(1138,3137845),(1139,76473450434696951191093424),(1141,7859209280796557885492),(1145,972894630654926900),(1150,702645110458195989),(1152,7084410015748688412725),(1153,7268841412844082880644),(1163,15436218384),(1166,117661971980313),(1169,9076770979995400183955),(1177,9076811514592278274198),(1182,77380661380303427321823394),(1183,77380587593326032367927348),(1185,990910679572701236),(1188,7785422935),(1189,702645114753835061),(1198,119860593524836),(1199,1013430326977044532),(1201,309520676343049933326802747423),(1205,8302007728349843095638),(1212,9408924972110761820336),(1214,9297978755151536250903),(1218,9445818456959444811989),(1220,1085491219550183581),(1221,9445868005352512553157),(1223,1884273),(1224,1135030266232430748),(1225,981902929958592674),(1226,725163659088871452),(1229,68009973429042745405259816),(1231,9003033546046249164948),(1238,4686035992508094652447),(1241,77078282337941328869294242),(1242,17047142519),(1244,14362787959),(1246,9445746396066469249184),(1250,1148541615004549255),(1257,8302025743298779676831),(1262,117661972529180),(1265,139652339761278),(1270,1013431976714248337),(1271,1148557008704381135),(1272,10201391128),(1276,77380587633871627583455436),(1282,262474118076930293647676858374),(1286,1139540463197888669),(1287,72846562295392469364818062),(1293,76473634987712128990503090),(1298,53332152868917),(1304,9445881516151260635312),(1306,5192928284428498061084938158391454),(1307,11437661434119002185778),(1309,1777731),(1312,17047617662),(1314,16107618358),(1328,1157564208629153856),(1345,14130777965446639697951),(1346,77379554463061318557016224),(1351,1139514621251829917),(1353,9445868005352512553164),(1355,633902378027486230457500319903),(1359,11806208974138932191261),(1360,999917329071923353),(1361,7919566933),(1362,123159665344601),(1363,240188780625111979652970348552),(1365,14093884498192558907423),(1366,9039904516195934159002),(1367,8892344074404737065119),(1372,3383607),(1373,9335065929974743187604),(1374,14093884498192760234015),(1375,3416445),(1376,11363716799950899028004),(1377,130857387319462),(1378,1148557009375371469),(1379,314474553190408538990575878175),(1380,12655038443398636167190),(1383,16913399932),(1384,11437512784544503603222),(1387,9408839395470833500310),(1388,9408812373322977501337),(1389,3383679),(1393,689133764974657566),(1394,314474553190408538990576066592),(1400,314465182133594509408584589334),(1402,8264830478786853863454),(1403,309521886338974364513270726688),(1404,9408947493956987871391),(1405,69827377684505),(1409,633902378470275654318923940002),(1411,103670074941846170930438166),(1414,119307280056404),(1415,69826773704729),(1416,119307280056406),(1417,7932847631706153353351),(1419,7919566901),(1420,2352999702804366491168061698342932),(1421,1085486271747956872),(1422,84116934934568),(1423,35187996295192),(1424,139103657705574),(1425,68309917077839400690581528),(1427,1040450275608510614),(1428,38385793119740276307787798),(1429,1085491219885858916),(1432,1144033612632408160),(1433,14093884498194169970750),(1434,9445881522748867313852),(1435,8523409190731656716435),(1438,633902075796053849198806286529),(1439,8117540287063730061449),(1440,9408979022453115945148),(1441,15033229408),(1442,1085491219751551112),(1443,76473561074627897156206749),(1447,9445818456959310102681),(1449,1441256895997812768),(1452,968383332164452484),(1454,7919673432),(1456,9076798001594171441305),(1458,292173496529775496914805170198),(1459,7785349175),(1461,127008694296791),(1462,963854438668599336),(1463,631425893670518139329705582754),(1464,5906030645),(1466,9335025395928627650708),(1469,118761014739080),(1470,3416373),(1474,9335137992516583030937),(1475,9408979023553701355727),(1476,972894631258988691),(1477,10201473048),(1478,16107372568),(1480,9408924972108614082722),(1481,1724914395571945504),(1482,3514709),(1483,881459251432467179377820729368),(1486,725165861937872926),(1487,8523364153084907806882),(1489,1153061706366836926),(1490,9445818456959310536864),(1491,7822243730107432730708),(1493,14363033700),(1494,712789),(1496,1148557008301629628),(1497,8265109703064537825376),(1498,7895909108658213396501),(1499,11806353092076257116189),(1501,8892402623948336406704),(1504,9224371956933029240979),(1505,93696104744499372399779865),(1506,2287643992258964013076),(1507,633902378470253114877692625053),(1511,11400650854583918886972),(1512,309521886338902304169849552916),(1513,8265145769249180598430),(1514,972894631258988692),(1517,2576175539735826751410799137669158),(1518,1720444882952634419),(1519,5829873724570430832665),(1520,38385793119740276106379296),(1521,314474553190408538990710325280),(1522,7919542339),(1523,53330005368857),(1524,309521886338902304169849667620),(1525,117661972496408),(1526,711652310518341665),(1528,11806488217657465503775),(1532,72846082459332233862955144),(1533,8264852992934283845665),(1534,120960574496901),(1535,1139531116677685405),(1536,11437512784544503603238),(1538,40047212550011432054119468881708285984),(1540,314473646274561299195126587417),(1541,287221736446443472858439221268),(1543,995414279133462726),(1544,102762273731957281459183645),(1545,14020097521899197399100),(1546,38388006895662307465281567),(1549,76473044561290229835415580),(1550,1013428677709635717),(1551,287221736446443471758726266900),(1552,77380144857956366622785709),(1553,1153054011731607725),(1557,1040453574142926998),(1558,1148544913002193049),(1559,8117414155484147056661),(1561,9408924972109620846768),(1563,9076820520142198325398),(1565,11363577184513824161817),(1567,1148541614467260563),(1568,2793753),(1573,9408947493956786569375),(1577,1067471873171390662),(1579,1148550411634622662),(1583,8523260544995784310824),(1584,15436529718),(1586,287221736446443471758726299680),(1587,1135026966690889852),(1588,68725987008567),(1589,9002984003701568995476),(1591,1153054011731583152),(1593,1035947774888738918),(1597,972895730301067411),(1601,9445872500154570481824),(1603,77379554476576516559077533),(1605,10200883224),(1608,16913170549),(1612,1720444884831944766),(1616,1153054011731746992),(1618,9408852906269715513494),(1620,16107044905),(1621,1966121),(1622,8855256897381701705751),(1627,8892371098751481217159),(1629,14020088513050138124341),(1638,8523776088),(1640,16107864148),(1643,2064501),(1644,77380144799411771899838671),(1646,69823657410009289765077124),(1648,1148522919883980959),(1650,77380661429853471804883148),(1653,8892402622299001897102),(1656,14228045912),(1657,7932901679850289528979),(1660,29233467219286267020100236437038163127508077264902),(1662,131957301944492),(1671,77380661434362020106969276),(1672,1148536666665402575),(1675,1144034165945630846),(1676,999917878961758343),(1677,14020088509750529458235),(1678,9408965508355497582782),(1679,684602124646391829),(1682,127008023158934),(1683,1108007568553975958),(1686,9298127387684947132540),(1687,1085469776657326242),(1691,1720444882952659003),(1694,1148550411634622679),(1696,138004683088070),(1697,1148550411634393254),(1699,711647912471830561),(1701,5111771402567281864138860839272596),(1707,127008492937429),(1708,1040450275608494216),(1712,77380661402830224773333190),(1713,1108018014988132518),(1715,106390084249006641368006681),(1717,8523395679381877997718),(1718,9297978721614351212598),(1722,9076883578784056729766),(1727,972894081033240708),(1729,2576106208444387255837448571453462),(1730,118761216065669),(1731,972894081704886470),(1737,981897982155882520),(1742,1148538315999994054),(1743,37782658488101757654376473),(1744,7785472088),(1745,9002984002601856114836),(1746,9408979020804250935458),(1753,115457101795695838296924199),(1754,1035950524204638342),(1759,1085491219751534728),(1765,990910679572783237),(1770,9076770979996407218326),(1774,11806488200064943783967),(1775,1153054011597529264),(1776,8523849816),(1778,9445818456959444770976),(1781,7785349207),(1782,7919542297),(1785,9408852905718818726041),(1787,9003002018649834406021),(1790,63778184683575),(1794,633898146196754209407130714288),(1796,64878971363353),(1800,292173496603584993957834391574),(1801,68727396376661),(1802,5704704025),(1803,64877696294965),(1804,1108018014988288207),(1805,9445818456959444811991),(1807,140203236540623),(1808,7785340953),(1809,5756068766866458976280),(1813,8389328951),(1818,9445872510600199495868),(1819,841834289289466077568756391956),(1820,77078356138431724748464290),(1823,6778716215),(1826,9445881521099398504670),(1829,1153054011261837488),(1830,11275534360),(1831,15033172009),(1832,15033761888),(1833,1148536116774953113),(1838,15033311328),(1839,16107962464),(1840,17046683689),(1841,16107700288),(1843,9335178530960543547549),(1845,9076798002144061571207),(1848,64878971379737),(1850,8191327264457945768071),(1851,1139531116745236676),(1854,106114214813720),(1856,131951194325124),(1860,11363757332347545362452),(1863,139102651064525),(1865,9335025395928627650713),(1867,131953609867317),(1868,1085486271345229960),(1869,972895730770444423),(1870,1966310),(1871,9002997515050206584980),(1872,9445818456959310078105),(1873,1139543211976663193),(1874,12885827648),(1876,15436611648),(1877,77380587633871626173907101),(1878,8892407130847169839230),(1882,77078356138405333248000157),(1884,2576153250165031468994611160285204),(1885,38386863053417298511839264),(1886,8264843959344669401113),(1888,9335151509363181977757),(1890,633902378470275652120437309614),(1894,77379554481080115716661401),(1896,11363577191111229612061),(1897,2576153250165031468994611160416276),(1898,314471831225602389870454898708),(1901,9076870067985174896847),(1906,702645111263600673),(1907,6715317451105015078933),(1908,15975452360722967076886),(1909,126458870366249),(1915,17047535742),(1917,15436873824),(1920,1884323),(1923,1153060608063275196),(1924,16107405340),(1932,1139529467276009619),(1943,1139534415614607388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f45c2847b1a2d 0x2eb452b85c10e92 0x16641178a671906 0x22c04189391662) (w 0x20e3eb86250676 0x15f45c2847b0935 0x15e41178c830b82 0xeec668408b8fae)) (q (w 0x22e06b808b148e 0x35c045874907bd 0x24a400e8bea8117 0x14743d7408b8116) (w 0x151204fc56d0bce 0x1e8c38e87270c76 0x16644f840d78f3e 0x10543be41178116))) (q (q (w 0x1f5c35d86a71bbe 0x24bc2478d93171a 0x179c04f821f022e 0xcec04585990ada) (w 0x1124629408b8fae 0x15b426f8029013f 0x45c3538e9c822f 0x15b42f382b6822f)) (q (w 0x110c62941378fae 0xa42b6813709aa 0x7fe00585e283a7 0x20c3d4811703a5) (w 0x2cc341807c822f 0x5c0f282ab0e76 0x35c08583a50f2a 0x11843f382cf03fe)))) (q (q (q (w 0x13542a686050a3a 0x1f5c202833b0886 0x22c0ac80830f52 0x1f608b856d0052) (w 0x2ae41bd80b312d9 0x216c39d80f7106e 0x17143d1837d074a 0x283403e813709ca)) (q (w 0x1f5c014856d022e 0x1f604580830f52 0x22c04186db074d 0x74264408b80fa) (w 0x3282059c08b00fa 0x1a0459040d7860a 0x12e46a081970217 0x12fc06b89f900fa))) (q (q (w 0x1f5c3a4847710a2 0x194a06bc08b0b82 0x1f5c23d83c10fea 0x45e2b987490b82) (w 0x188c3c184130f41 0x45c4c28aaf174a 0x20c3d487d701ae 0x22c3a485c100fa)) (q (w 0xd8c00f407d8166 0x216c47e89268107 0x2ce25b8eda8117 0x18e3b081ef00c5) (w 0x1e04762888f0f41 0x1e7c67e87a081af 0x2b6c6d98c00822f 0x4de1eb875d1572))))) (q (q (q (q (w 0x15cc29d833f1b25 0x7961a98e4c83a7 0x39320e9c45103a5 0x15b40bb422986ae) (w 0x1a24591872b09d2 0x24a4332833b1232 0x24d4109892b175a 0x23c20bbc92d052e)) (q (w 0x13a405586f3060e 0x21d472684d1065a 0x20b432f892b1002 0x1a7c24984910c4e) (w 0x326465d8c130ef2 0x216456d8abf0ffe 0x1ae4204885310aa 0x9c14d82cd05aa))) (q (q (w 0x24d43bb87351262 0xdba055c6b3071a 0x32ec57b88e30342 0xc5c2d4808d110e) (w 0x6920d0c38d0e6a 0x32ec609847d0cbe 0x23a442e8abf0816 0x12c445d8c9911de)) (q (w 0x24c40d08691106a 0x10841c687770e6a 0x18ac29c892a8343 0x7a456d8c990bbe) (w 0x221c65d8af711b2 0xa6e1c687770e6a 0xb6c205862d0b5d 0x326447788e910ba)))) (q (q (q (w 0x11c423984b1112a 0xa6c2d48691106a 0x1cd449881a11226 0xe3449389350eee) (w 0x1d4458b84210156 0x237c4558b968343 0xaa620482e7056a 0x1de424984b11001)) (q (w 0x2afc16d8c991976 0xaa4429885515b6 0x244c2e18527085a 0x1ddc39a8931004e) (w 0xaa6495838d124e 0x16742d683831931 0x7bc4298ac715b6 0xe343bb873504aa))) (q (q (w 0x1c3406382a8856b 0x244c14d832f065a 0xfc448a86ad056a 0x246405581a10562) (w 0x10841c687351262 0x7943a88b170aa2 0x248449a8177124e 0x27c41df80270452)) (q (w 0x16341b881be8157 0x12fc1728d930806 0x13bc04480950de6 0x7e40bf88f10386) (w 0x2260f48921038a 0x22448a84e903a5 0x69449580c71226 0x221c2ca862d065a)))))) (q (q (q (q (q (w 0x304c17581e90d3e 0x2afc204840b1976 0x1eb447788e910ba 0xe3421085510156) (w 0x249c4f881e5162e 0x1e2c1df893502ee 0x1ea411489210e6a 0x2265c587510eee)) (q (w 0x112449589491251 0x9bc6978d43110a 0xa5c39a89191c9a 0x24d4044893907e6) (w 0x16843bd40899716 0x2ae0f6892a812b 0x27ea0bbcd6d13f5 0x1124083417f868a))) (q (q (w 0x6863448baa820f 0x69603e82c113f9 0xf6a0e1c2f110a9 0x1e720e9c74701b6) (w 0x2820f2c7810f92 0x17b437f40a181be 0xe82114c5c1158a 0x32845028d2f049e)) (q (w 0x1ec402186b305a2 0x1ecc5be8d3717ba 0x1a2434084c915b6 0x102c75d885310aa) (w 0x1f4c4ce8a5f06fa 0x296c0d28a130796 0x1a0470c8b20849f 0x1c743c1848d0537)))) (q (q (q (w 0x177c1278f070f42 0x2e94069898503d2 0x1f4c3a485c114b6 0x8a64fe822914ce) (w 0x2c8422284751b0d 0x11dc52d87370d02 0x7a154c50b09b6 0xad64fe82b186b6)) (q (w 0x253c1c58a9f112e 0x25bc11689071d46 0xd84264422d8436 0x166a116c855045a) (w 0x2d3c6418d870972 0x15e41168b850352 0x42a0d4c7d309d2 0x1f4c2cd8699083e))) (q (q (w 0x27bc085422d94b6 0x3ae2116ca5b045a 0x213c2ef80c70716 0x291c26289851576) (w 0x25bc1e882a903de 0x1cdc3e9862507f6 0x3a8c4a7857914b6 0x2c82154c22d14ce)) (q (w 0x93c4fe86810ed6 0x19243d081e90bbe 0x1c84154859b0d32 0x296c3e987130e3a) (w 0x8b4533857909d2 0x291c1ad8228849f 0x1bdc69782d30c82 0x2b6c5ee87b10d66))))) (q (q (q (q (w 0x26746ee88530992 0x3a8c4a781a916fa 0x1f4c32485df03d2 0x25bc1e884e90af2) (w 0x8b453386990436 0xe2c38c87a08353 0x188c3c181a906fa 0x166c34c86490436)) (q (w 0x253c2bc84e90fa6 0xa6a0d4c22d1d46 0x93c0d482a90e56 0x1a1c22041a994b6) (w 0x29aa116ca5b14ce 0xab4233424f8d02 0xaa6344801e8537 0x7c15bc6891131))) (q (q (w 0xb3636f88d28587 0x7a0eec5f103b9 0xde416642d186c2 0x112166c5710a62) (w 0xb5630b80e70e4a 0x28c41638499038e 0x1f3c11889a11722 0x2542163ce510d7a)) (q (w 0x2640f983e3185e 0xf945398a590eaa 0xb641b1892a85b3 0x14d421f8d4304c6) (w 0xd7456888491112 0xefc3aa8689003e 0x27fc52c89710252 0xf9417f84a507d2)))) (q (q (q (w 0x13b448486bd0de2 0xfbc5e985df1866 0x1e1c022858d058e 0x2e443e78e4b038e) (w 0x3942022c9a10cee 0x156c495812986c6 0x29a41638a59008a 0x30cc5d181c6808b)) (q (w 0x1e1c4d08b9118de 0x1af43b180450f7a 0xb2c60040458f9e 0x2d4c63742cb9096) (w 0x1b040b642d98f7a 0xb9e5bd81c685b7 0x1cac2c4838f1c32 0x184c0e342ed9342))) (q (q (w 0x186c3dd42f18c32 0x102a17dc7810eca 0x15bc07142ff871a 0x1604250848c81c7) (w 0xbe010802e8623 0x54a195c5731839 0x1e9c5d3433d8ae6 0x4c409d801b1206)) (q (w 0x4ee66b8dea8037 0xd1610081ef1229 0xd161a28bdf1225 0x2fb44b881f51255) (w 0x81c0fe893a8697 0x3b9475e892a86a3 0xf145d6801a86b7 0xd866a38bfa8037))))))) (q (q (q (q (q (q (w 0x24221b1cbad1189 0x24aa1b3c8f1041a 0x2772107c209041e 0x29d21b6c94f003a) (w 0x5642b1888b0052 0x18840c08e3486df 0x7761e881dc86ef 0x343a025c7d30095)) (q (w 0x7433543838f02 0x15c4469439d93fa 0x1b7c78043a180f6 0x10941ddc531074b) (w 0xb0403e88c8877b 0xb0c358843a878b 0x10d421282a11d02 0x2bec46242a1878a))) (q (q (w 0xa8412383bd07af 0x6bc21242a1884a 0xa8400e89b6835f 0xef446281af116e) (w 0xef446284a9084a 0xa861d28424835f 0x10941548e7d048d 0x1d6c5ae42479132)) (q (w 0xa8412385590322 0x6bc46784251132 0x22a41dd84ae8323 0x6bc37181ac835f) (w 0x91e4548e810e92 0xbbc1ae805d003d 0x91c45b83c5119e 0xb0a123c8a9003a)))) (q (q (q (w 0x23140d782a18742 0x91c6c982a9803a 0x6bc23c848508fe 0xaa445442479152) (w 0xb0e00e88a88553 0x16c2ef84c7154d 0x31cc4698d5708ca 0x31ac06388990d02)) (q (w 0x11e4242847f084e 0x23342b1820d0e92 0xc3446781af0552 0x22a40c88247114e) (w 0x23142b482c3118a 0xa8424142478586 0x11fc23c8485048e 0x34f40ca42a1835e))) (q (q (w 0x120c740842b1132 0x11fc23c8485048e 0x13644514195835e 0x65445b8247119a) (w 0xa846c941958542 0x11e4242847f0ac2 0xaa612388a3035e 0xf02027c04f05c5)) (q (w 0x5c0d742c389d2 0xb8e3a58346835f 0x332186c6070bd9 0x186473a40cd8ae2) (w 0x51e0a58146868f 0xd9a178c60905e1 0x1d5c568420f841e 0xdd62b9837486cf))))) (q (q (q (q (w 0x10c2011c74b0045 0x1d6412f43a18ae2 0xeee30b852c84bf 0x7221dec57710d5) (w 0x1d5c1a141c98ada 0xf0639f85e88687 0x1b6a019c2430065 0x1d5c0644243803a)) (q (w 0xe66f280388193 0x239a1e2c767099d 0x15c411043db8052 0xf7e2af87008443) (w 0x5ca04cc7570131 0x1d844b141738eee 0xaee3e382ba87c7 0x2f21f7c79b09a5))) (q (q (w 0xe6405040bd8a02 0x7763a881dc8143 0x7a1f8c7511809 0x95c00f43018602) (w 0xc16182801e84af 0x7a1abc357003d 0xc1c00f435d86ba 0xbf617e801e860f)) (q (w 0x7a03cc079003d 0x1a400f407b80f6 0xd4e1a9801e80d3 0x7a136c26d003d) (w 0x9bc00f427184e2 0x1ce039801e84df 0x7a148c291003d 0xa5400f428d851a)))) (q (q (q (w 0x7e14c801e852b 0x9da13cc27f04f1 0x9fc12e427784fe 0xa6613f836a84bb) (w 0xf213fc27f06c9 0x1a3c10b403d8abe 0x1d5c1238cf0842f 0x23340c988a286cb)) (q (w 0xc7445b82470542 0x10a421583651192 0xaa44548195035e 0x15b41618464832b) (w 0xa866d088ca848f 0x11aa154c26f0cf1 0xd962b8831d80f6 0x1da43398de11d59))) (q (q (w 0x3a0421586811196 0x22642428479084e 0x91c0e38563032a 0x233423c847f090a) (w 0xdae0c8842706ca 0x564135808302a9 0x109c62b81ac82ab 0xc720d6ce810856)) (q (w 0x6440aa84270aee 0xdac241426b856e 0xaa63b582a8863b 0xc721b3c3d906cd) (w 0x55423c848508fe 0xdaa0aac26b056e 0x9ae15b8531074a 0x1af40c784270ce5)))))) (q (q (q (q (q (w 0x63e45b842b1d02 0x20ea15bc7411999 0xc7613588c502aa 0xa821b5c763031d) (w 0x1cd40c88e810d76 0xa44514191832a 0x6440aa88cd0ac2 0xa861b588b68323)) (q (w 0xf5a1b1c26b06c5 0x6540aa88cd04d6 0x65634088cb0542 0x9bc00f426b9132) (w 0xc1c11b42a1860e 0xe961fe8a6486d7 0x24da1ebce2114c9 0x1a2466b83d70562))) (q (q (w 0x1cc69643d794fe 0x2e7c2b48d2508d6 0x21a44db83d70892 0x111a1ebca7f0d12) (w 0x1d4467843f389d2 0x22940b686bd153a 0x112433c872b017e 0x21a41eb83b70ed6)) (q (w 0x1d2c19c43d7959e 0xf5e13783d687f7 0x21540b4840f0516 0x2a2441f8b7d1026) (w 0x2c5c3838753011a 0x23606a838b0402 0x5a62a784590a91 0xa2e3c183ab1d55)))) (q (q (q (w 0xabe18082fd055d 0x1ea1d5c38d1d11 0x1aa2201c17904fe 0x11b2209c0090aee) (w 0x1f1c5e3441580f6 0x291c304896c883f 0x24dc00e8926884b 0x40c078826a884f)) (q (w 0x16cc2df8d928207 0x10b6160891e8857 0x27fa218cd8504d5 0xd9e087813f06ce) (w 0x9544a88a8f0381 0x9b438b8697142a 0x1a24359816d0ce6 0x32643bb8a730f62))) (q (q (w 0x16341ec885311de 0x2ae442585df0302 0xd9c2a28a6913fe 0x141401a8031027e) (w 0x135c156846b0c2a 0x7143d4888100e2 0x11243b485711342 0xbb466e40359cbe)) (q (w 0x397c01a8bb300de 0x26843b4844906f2 0x220477d40358ae2 0x31ec0a6826b06cf) (w 0x3c645558a72829b 0x5842ef80d512a2 0x292428381f30a8a 0x1e40b2814f1212))))) (q (q (q (q (w 0x1a24236805b00d2 0x2124425881311de 0x43c495897106f6 0x524218405b93fe) (w 0x29a40a6805b0286 0x32c18c833280b7 0x160405d85268197 0x1a403981c7119e)) (q (w 0x119423584e109ae 0x53e6ce81c68177 0x25c43498a750aa6 0x10d428d82f113fe) (w 0x11242ef80bb0872 0x1a2477d8d2510e6 0x296427f89a10aa2 0x15845248a690ab6))) (q (q (w 0x23cc46740bb8ac6 0x148c30f416190ae 0x264c2c5858d0e62 0x233c6ea8657064a) (w 0x10d428d8b9f02d2 0x1fdc3b689a10872 0x23546e5416589fe 0x7ce6ce82e682d3)) (q (w 0x26844678b5900d2 0x156c52c855302d2 0x15442b085631492 0x2f5420c81c685cf) (w 0xb9a18cc74b020a 0x156c52c88111c9e 0x1fa2173c5611492 0x154c0b48d9d0b76)))) (q (q (q (w 0xccc17381c68667 0x156c5248a590aa6 0xb9e2a889a10ac2 0x26841998553038d) (w 0x10ee2268efa8863 0x19d40df86cb0735 0x1c441318a150446 0x6fe18a89a10686)) (q (w 0xe3465d865f1581 0x1c2472f8045142a 0x2df455f88890a7a 0x27fc0df88451092) (w 0x3142ef810f0262 0x6b422a818b1782 0x1cdc4d0843f0876 0x29cc52c875514d2))) (q (q (w 0xc640b4843107ca 0x25c42dd8787090e 0x1c6c38b871301b2 0x3e45ea81c70832) (w 0x397c62b824e8263 0x106438b813114d2 0x4c607c8bd5038e 0x2e720c5c0831429)) (q (w 0x3bea0d6c1e907c6 0x7141f18361034e 0x4d4097826a837f 0x5e40df8af4826b) (w 0x62c15889ff035a 0x3a6472f418b80f6 0x3e403d818b0872 0x1a241f28a7314b2)))))))) (q (q (q (q (q (q (q (w 0x3e45ea843114d2 0x393c16841318262 0xb9c49581310317 0xeec0f941318aa2) (w 0x1a0c03d8a6b0892 0x154453881ad8d16 0x4c455282e71256 0x6260c48326837f)) (q (w 0xabc37987b50df1 0x9ac2838ad70312 0x3a421b849d1766 0x2dec270844b08de) (w 0x17ca074c07b1342 0x2ecc13583eb1326 0x10520c4c7651342 0x3bea0f9c993055a))) (q (q (w 0x6240f98d9d0892 0x2a940df80e91342 0x1544173892b0262 0x105426b81c68313) (w 0x62409e844b07d6 0xb9c495855101d2 0x6260df8131154a 0x135c2f9838f08d9)) (q (w 0x26840e389931a22 0x112477541f38eca 0x13841b38bb28447 0x88c6a18eea849f) (w 0x6fc0988aa50312 0x151c1768efa8313 0x93c3b285f30a96 0x3472074c0e90446)))) (q (q (q (w 0x4fc13e82dd0d8a 0x18443c386470892 0x7cc2828d9d07d6 0x1d940df818901d2) (w 0x24ac2a88131154a 0xf2460540e985ce 0x71c30b85468263 0x6261f589a11326)) (q (w 0xe3c0c487c116b1 0x2b6409c84bb0a0e 0x142c2a889a1154a 0x11341388312837f) (w 0x63c09780c483e7 0x1cac6a583bd1d3e 0x1ea403286751586 0x31635e81f30ec6))) (q (q (w 0x264423784e1090d 0x63c1ea8439077a 0x88e03d812f02de 0x140c0c784390915) (w 0x9cc1df8c4b1a96 0xb44111817903d2 0x7cc03d87630f52 0x63e06282630d7a)) (q (w 0x100c484804f0161 0xefc13981e9040a 0x15c58d81c71896 0x63c38b874b1c32) (w 0x7cc40180c504c6 0xf94539808113fe 0x6fc524807b1ca6 0x15444d08e5f0d7a))))) (q (q (q (q (w 0x25c420280e912a2 0x29ac3b88e4f0ec6 0xac44ff404f9686 0x29644a882d100c6) (w 0x2ecc21c836480af 0x15c77d8d250892 0x15e074804f1c9e 0x37c158813113fd)) (q (w 0x13c0f78e4f0e8e 0x15c52480e912a2 0xe2c168404f8316 0x393c0748951009e) (w 0x397c0228efa809f 0x9f2027c04f142a 0x393c03d40578c8e 0x62e22482828163))) (q (q (w 0x10d4419845f08cd 0x13fc6ce81c71d1e 0x195c284418f8aa6 0xee41908d4b0892) (w 0x112c45f8b5911d6 0x26843a58847031e 0x63e2a984ff0eca 0x154c21a845b029d)) (q (w 0x112c0248dd4829f 0x2ec72f41bf82c2 0x93e027892b0447 0x224c13ecdf711ad) (w 0x1d2474783b90312 0x3a42a8824f14e6 0x6262a984ff009e 0x63c034814f02c1)))) (q (q (q (w 0x3a607485510312 0x1d940c7814f037d 0x3a672780e8829f 0x3a40c4c55b14b1) (w 0x24ac053804f1256 0x50c467404f809e 0x1032053cd190a8e 0x23ac1908cf31d3e)) (q (w 0x29c46781610886 0x215c3a589a11a32 0x63e0b2816081d3 0x2854534868906b9) (w 0xa2c46b8892837f 0x1ddc539874914c2 0xdec42588ef1932 0x5644ff81ff07b2))) (q (q (w 0x355c2ef8d25142a 0x2ec53941ff92e2 0x71c0c081ff014a 0x16c27084d705e2) (w 0x34942248d570ed2 0x5640278a750aa2 0x285436985611492 0x534410405b837e)) (q (w 0x26840e3899309ae 0x3bea0a6c76d0aa2 0x16e0c48e5f00b6 0x3bea0dfc68500f5) (w 0x4a450a41ff9a4a 0xd8202dc05b1256 0x1a241584129860e 0x264c3c2424f94d2)))))) (q (q (q (q (q (w 0xb420e3c9a1038e 0x1bc09c8971006a 0x356427081c70a0a 0x15443448e5f1df6) (w 0xd6534804f14ea 0x32ec0878ee911c5 0x31c32f81790507 0xe341d58ac103d2)) (q (w 0x1a0416884210b0e 0xf9453987770d12 0xf2c5348737006a 0x29d42a8824f13fe) (w 0x63a01ac05b009e 0xdda0c7c4ff0fee 0x135c2dc87830406 0x2bc46ac837d038e))) (q (q (w 0xbc40878a7112e2 0x21cc6928e5d0bbe 0x29d47478b4314d6 0x27fc27f874b009e) (w 0x29242ad8a59031e 0xd6c2a8892b0ac2 0x7ca0e3c03500b6 0x29a477d81950d12)) (q (w 0x2f8c35985951286 0x1ddc39a83931812 0x25441ad81c714e6 0x63c4ff83cb10ae) (w 0x1584524855b14b2 0x29d42a880351256 0x35620cac05b009e 0x296427f8873096a)))) (q (q (q (w 0x29240ca83190ab6 0x154401a892b0ac2 0x92c00f41959df6 0xbc405341c784c6) (w 0x2ffc74786af1326 0xd2c1ad807514e6 0x29d42a889a102ba 0x29240ca805b009e)) (q (w 0x1d601a892b0ac2 0x15845248d571df5 0x3bea053c0351256 0x233c3598e4f03e6) (w 0x23bc78c86af0f62 0x2f0c07a884b12a2 0x177c17889710232 0x1d742a88e8f014e))) (q (q (w 0x16c0278a750796 0x24ac2b08a49032a 0x29ca03ac075006a 0x24ac0ca80750446) (w 0x88c0ca4075806a 0x29e53980351256 0x3a3c0a681651ced 0x15442b08a4909fe)) (q (w 0x1d44ff80351256 0x5365c987ac80eb 0x62405380751cbd 0xa5201ac0351256) (w 0xee203ac3390532 0x2f8c5398e5f07de 0x29d41e589a10696 0x29a439b805b009e))))) (q (q (q (q (w 0x3a2053c37d0b2a 0xc8403a80a705e2 0x118c21a894301e6 0x215c3a58161119e) (w 0xd402d84050aa2 0x56c70840758676 0x29e18a83cb0ce2 0xe2c4a88f1914e5)) (q (w 0x1e410780a7071a 0x154401588cf1c9e 0x13c53a8751006a 0x1d439d892b00b6) (w 0x25443a48b468057 0x15441c6838b14e6 0xa2403c40e980b6 0x57c1078bc51652))) (q (q (w 0xac07480a702ba 0xd449580750e76 0x29d41e5875109fe 0xd4058805b009e) (w 0x233c0a281fe8057 0xac4ff8e4f00e6 0x1a14034402b806a 0xac024862f14d6)) (q (w 0xae01a855109fe 0x2924024c5611255 0x16e01a80670056 0x233c1bc81bf14d5) (w 0x12402d803500e2 0x24aa024c02b1492 0x1ec01a405b8ab6 0x12452c805b1c9e)))) (q (q (q (w 0x1d5402dc7730093 0x14c41f28a730e6a 0x99c1658cf880eb 0xa040648409024a) (w 0x21743aa83c7062a 0x29aa058c7f91096 0x29c453a8a15058e 0x1f2c24b825881d3)) (q (w 0x1e0435383830f3a 0x63458141258e32 0x18442de8bff146a 0x4c0d741458eca) (w 0x95c00f415b801a 0x3aa418280730ba6 0x1af40f9415d9122 0x1b04136816c82bf))) (q (q (w 0x5961368d7482c3 0xffc1d48371022d 0x17142da82b2822f 0x6363028cd88313) (w 0x205427c82df0145 0x283c2b78239033a 0x27ea051c605089e 0x656508807d0582)) (q (w 0x1e040718df3022d 0xb3c2d2818905ca 0x15b465281d50c0e 0x1e2c0ad802d00da) (w 0x24f2016c1c9054a 0x1afc04240e3875a 0x5bc20d40858c0a 0x2d646df84370bb6))))))) (q (q (q (q (q (q (w 0x1d94303841500f6 0x89461f84e90ada 0x264c361876e822f 0x386c2e385b718ce) (w 0x26ca0adc15b0c0e 0x5be35e89791846 0x3c00c80150639 0x16143df8787035f)) (q (w 0x9aa0dfc7650c0e 0x3e00c8015001e 0xc146198c6f09b6 0x1bd200ac6bd0bba) (w 0xc7200cc4e30d56 0x10ba0eac00d0026 0x752084c3250212 0x183400741d5802e))) (q (q (w 0x16cc16141ff8ffa 0x80e2b986510c9a 0x182c107c601001d 0x3a111c3750406) (w 0x14744de86530942 0x10440df42398ada 0x75430385d30606 0x7fc25f8622837f)) (q (w 0x226c32889bd1526 0x95e03a8a58849f 0x256212cc125001d 0x642046c937011a) (w 0x64600b800d0026 0x3a133c42d126d 0x1f1c184814503ee 0x368450141458f02)))) (q (q (q (w 0xac4140c73b03ef 0x5163b28144852b 0xe2214acb710529 0x145c2cf80250866) (w 0x86449740258a2a 0x18442de80e2854b 0xc2420f8eb5001e 0x38e54489550f8e)) (q (w 0x2c5c38387530c82 0x304407142b383aa 0x2e5458b87050ea6 0x198c15981d5107e) (w 0x38e1408e9d054a 0x38c140cda11431 0x86453540e38e76 0x2dc414a80e3054b))) (q (q (w 0xa562ae804e81c7 0x1f2401640e381c6 0x10540368116805b 0x13a43e68e1b0ca2) (w 0x15b430381d51d3a 0xb0c4e942b381c6 0xb2e1848188858f 0xb2c504815b0119)) (q (w 0x23630387cd1c36 0x1654046887f052d 0x2dc430387cd1c36 0xa0407182b31d3a) (w 0x45c328408d8e76 0x386c165856d09d2 0xa5c08bc6070f9a 0x158407181d51d3a))))) (q (q (q (q (w 0x21da046c3c3011a 0x234071c583175a 0xc7c50d408d8786 0x49432b800f0c22) (w 0x19ec38c83090f8e 0xd4c1c0415b8eca 0x644046815b005a 0x1ce46d08a86805b)) (q (w 0x36845444191852a 0x7da0eac2950e72 0x75471582950e72 0x6440ad8353052a) (w 0xd8a0adc08d131e 0x64600b800d0026 0x23c630415b82b6 0x45c1a9829710d2))) (q (q (w 0xb40c8808d1d3a 0xb61e180e302b6 0x280a046cc910ee5 0x3182047c7530eae) (w 0xb41ab829516e2 0x2bc0df81c881c7 0xb474e87cf01c6 0x2a945b840e38786)) (q (w 0x8bc1428b44822f 0x26620adc07b0af2 0x38c1ae41918322 0x2dec24d402d805a) (w 0x1ec2b88d9d0776 0xa5474b40e38892 0x1d8c095834e837f 0x30ec71b80248257)))) (q (q (q (w 0x1c1c3828b7d10fa 0x58c3b98e5f101e 0x2e3406d812b021e 0xaa4396880d0696) (w 0xa5439c81bf04de 0xb473180e30892 0x4ae4dc8b16804b 0x10a2012c0250769)) (q (w 0x3294234850700a6 0x15b45b58449020e 0x58e1618652820f 0x6440168107075d) (w 0x9601281bf975a 0xb620a0c141069d 0xbec0078c6f0252 0x1e0418487c70462))) (q (q (w 0x38e415d8b348253 0x72635e87630f8e 0x70a0eacb7118bd 0x4a41c28ee702fe) (w 0x64450489ff028a 0x9bc14a876316e2 0xb401286bd02da 0xb346ce82ac8253)) (q (w 0x57c03d8571048a 0x1cac22486bd02da 0x6d44ff41459a7a 0x1ad470a892a82ff) (w 0x5b4137812902fe 0xb401281450d7a 0x9435e816d03aa 0x722094c295005a)))))) (q (q (q (q (q (w 0xedc095826f00ca 0x5fe14a802d0322 0x4ac15881ed1251 0x940bf82570cc6) (w 0x284a095c129052a 0xa54094812b0da2 0x39c271800e8253 0x181c722872502de)) (q (w 0x62073c5dd0f9a 0x1eec1e2830d0602 0x1d8c13786750e4a 0x24a200cc7cd0d7a) (w 0x1dcc4ee8ea1123a 0x25bc0fc84070622 0x338448383bf0c16 0xbac18387bd0f76))) (q (q (w 0x22140b78c230dde 0x1af439c876309d2 0x644fe89b90f9a 0x9409480e7175a) (w 0x39c3e28191005a 0xb40c880250252 0x941ab8a44804b 0x3a094c29516e2)) (q (w 0x1af43e7823105aa 0x44406d80948257 0x3694637812b076e 0x1f3c378869f0322) (w 0x4a402283050d7a 0x2dc414a8025005a 0x41c0574045852a 0xb40c88025008a)))) (q (q (q (w 0x941a98a44804b 0x494118800e808b 0x282204ac3090f8e 0x51402240af87ae) (w 0x4040774111805a 0x25141cf828d0672 0x177c3ef83bf1b3e 0x1cb4500865d1ace)) (q (w 0x34f413687250e2e 0x8340bb815f02da 0xd4c4fa89ff123e 0x1af404a80af0222) (w 0xb43b18191008a 0x7a022c295004a 0xa5455140ef84e2 0x3582022c0450eae))) (q (q (w 0xd4c2f241018ec6 0x11414a80250e72 0x41a022c02506ba 0x112083c02d0322) (w 0x2e1c12c4111837e 0x1ec49441258f9a 0x33c42a8891d08de 0x1f8c00784e31316)) (q (w 0x1f3407389b9024a 0x44435e85dd0032 0x9401687630322 0x3344012c045175a) (w 0x4465b889fa808b 0x11435e826f02d9 0x4460128111005a 0x44452388af1491))))) (q (q (q (q (w 0x5141a44111804a 0x1140888aa50253 0x446012802d1492 0x41c48e82b1124d) (w 0xabc6104107804a 0x183c57c8a970202 0x1f342ee86bd0ec6 0x105418582848203)) (q (w 0x249c274807b00c6 0x1544083891d13f6 0x1d54080896d162e 0x39c00a8a471422) (w 0x64408880450f9a 0x23200ac025005a 0xd4c4fd8757012a 0x1d8c00a80450d7a))) (q (q (w 0x4a40128191005a 0x940c880e71492 0x291a046c02d008a 0x256012808d0da2) (w 0x1ec092898b08dd 0x17743e6892709d2 0x2542a88aa5123a 0x5402286bd011a)) (q (w 0x6440168763004a 0x1942012ccab002b 0xfdc64182c3061a 0x3cbc766402d8f92) (w 0x8f453f4045929a 0x5434480251122 0x2c5c3f9840e811b 0xe3439c81fd0b42)))) (q (q (q (w 0x1a244a48a5a812b 0x34f439580be820f 0x1ce408340bf925a 0x28641ac892e820f) (w 0x4360868a168223 0x25ca092c8910029 0x25427b8d1f185a 0x72204ac5a10d12)) (q (w 0x64453f8d3d0e2e 0x4a600a8689004a 0x4a404a805d017d 0x14c4500812514d2) (w 0xa5400a8689004a 0x2540ab8772812b 0xa5400a86890e72 0x18462083c0812b))) (q (q (w 0x89c3b9890d0e0a 0x44406d83df06fa 0x1bf404687eb12aa 0x43450c87cf07d2) (w 0x6443d480e91402 0x1a1439c80250da6 0x18614a80150d12 0x280c50c8b170df9)) (q (w 0x1d5414a80150d0a 0x9436980610882 0x2340868a00811b 0x1a240128191012a) (w 0xd7c496408d802a 0xa545b3808c812b 0x39c52d408d8e72 0x1a240468bad024a))))))))) (q (q (q (q (q (q (q (q (w 0x23601280150322 0x285a05fc3871a35 0x4a45004095812a 0x1a2452d80150d12) (w 0x1ce45d68b67002a 0x2fa2073c125052a 0x13b420040e9871a 0x3a402e890b125a)) (q (w 0xbdc3b987070e06 0x1ce4012853100c2 0xa243448125052a 0x39c2d08015011a) (w 0x184083801480c3 0x393c14a80e71c56 0xbac4424061802a 0x22440308025011a))) (q (q (w 0xf7400a4025802a 0x16e40074015804a 0x2b141848b6f004b 0x50c13540618eca) (w 0x34009826a811b 0x158c015400d802e 0x5e41280148027 0xccc5ac8b891325)) (q (w 0x342a9856902d2 0x39e08e83428057 0x22fc19085091a95 0x195c5ac88eb0056) (w 0x15a442b8e6b0a8a 0x1d2c03084ff0eca 0x7f42bd4107801a 0x3aa44308c61021e)))) (q (q (q (w 0x21a404787651a4e 0x5477d801700c2 0x2ec58b410d801a 0x57418e8133052e) (w 0x15a46938e6b00ae 0x4342028883053e 0x21a404784ff0eca 0x3400b801500c2)) (q (w 0x15e00a8017020e 0xae015827b0571 0x1d942b48545052e 0x54030886909fe) (w 0x18677d8017001a 0x41c00a80571ca6 0x546ab8017002a 0x545508060802f))) (q (q (w 0xd4c00a8d57002e 0x5e00a8029002e 0x5400b8d571121 0x15e07e8154802f) (w 0x13fc2b580ff1b45 0x3a3c49b40618e96 0x3a740718b8c8177 0x3f603d8b1a81c7)) (q (w 0x197c1a641078ad6 0x41c00a410d90aa 0x5c30b8611001e 0x11942248296820f) (w 0x41c2b4843509c2 0x1844007801501c6 0x1192071c0170c2e 0x224427081078892))))) (q (q (q (q (w 0x15ac088c4351956 0x185c308800f002a 0x38e0718c8b002e 0xd444a381f112cd) (w 0x2cfc13288d6823b 0x11940298073092e 0x15a42248d2508d6 0x1192029c00d086a)) (q (w 0x3a7427088690056 0x15a4747843500a6 0x185c308800f002a 0xae0718159002e) (w 0x5401585690221 0x5c30b8611001e 0x2d640ba826a8057 0x20cc479810508be))) (q (q (w 0x215c74784351b46 0x1d94015874b0ad2 0x3c303801509fe 0x3400b86170c22) (w 0x138408382a48057 0xac21a8569009e 0x185c308800f0c0e 0x14a027c015002e)) (q (w 0x13c5388efb035a 0x15a430b8611001e 0x5400b86070056 0x5c3038e4e809f) (w 0x53a027c04f0056 0xac2b4804f0632 0x5400b86070c2e 0xae12980ca802f)))) (q (q (q (w 0xdfa027c9b5162d 0x1bec5b240cb862e 0xe2c18a81310232 0x184c00740e381aa) (w 0x255407c892e820f 0x44616b827881f3 0x102a08cc3a314d5 0x13a44e941258cda)) (q (w 0x4ae56d8b328253 0x1414499871d0f49 0xa9c37d867c8267 0x634007414587a2) (w 0x53e3e985ef0bce 0x249a0aac27d0a51 0x4cc16341579c46 0x3a220aec1390267))) (q (q (w 0x3a0b6c741179e 0xa6a0b7c5cd0b76 0x1cc21c84810886 0xdc007416982d2) (w 0x5d6322846e806f 0x15b42a68933001d 0x5fe0068a8e82ef 0x11fa0c8c00d0851)) (q (w 0x344c941ad801a 0x6fe0068cdc836b 0x1d120e1c00d0645 0x3434b41d5801a) (w 0x7de00683d483e3 0x13ea113c00d127d 0x343d54231801a 0x94e006838e848b)))))) (q (q (q (q (q (w 0xba2110c00d0441 0x342994259801a 0x2f600680bc84cb 0xfba036c00d00d9) (w 0x345ac426d801a 0x6e006801a84fb 0x62a0e4c00d0391 0x34157418b801a)) (q (w 0x6600680188503 0xf6a006c00d0201 0x1f4c2f383f9036a 0x1b460741018ada) (w 0xa3622485128513 0xc5406780dd000d 0x212c3fc83ab000f 0x2f6c0f788e304d2))) (q (q (w 0xe2c1e5831b1826 0x33e3a0875f062a 0x1052051c6bf0145 0x3762b884d70886) (w 0x82c4258a370c29 0x305455e826311de 0xf643ae84490ed2 0x11dc26b8d86852b)) (q (w 0x6b61a381ac8537 0x61a152c5bf001d 0x8842a541878716 0x280c1e789748443) (w 0x38454442af94d6 0x14ba159ca8b149a 0xb0c04d42b98e2a 0x15cc111824e8137)))) (q (q (q (w 0x1e3a127c7d909d2 0xaee3bb8c130f72 0x19d20e1c26f0385 0x9bc6a18065133e) (w 0x15a032c7670d7a 0xbcc207405781da 0x88a076c38d05fe 0x16ac05042c78fa2)) (q (w 0x1f640ad40a18e82 0xb2e0f7806a82b7 0xc6a167c2050635 0xb5649c891f1262) (w 0x1a6039806904d5 0x296216cc33f001d 0x156402442dd89ea 0x2454356893685cb))) (q (q (w 0x1194026845485cf 0x20bc50280e6809b 0x2a22073c33b013a 0x744a742e99642) (w 0x69450942ed92b2 0x6560ca8a54834b 0x282a0d2c1a514c9 0x2a72160c07d0582)) (q (w 0xbce29889e3003a 0x99e133807d126d 0x282a17bc44114cd 0x297217dc9fd002e) (w 0x299217fca8b002e 0x17a181ca9d002e 0x17e431857f08e6 0x1cec08f87b9017d))))) (q (q (q (q (w 0x25bc00b897e817f 0x288400b8a12823f 0x296400b8a748613 0x159c2e0814e8617) (w 0x297c00b8a948623 0x289c00b8a42862f 0xc6e1ce8a088633 0x9aa0c2c185143d)) (q (w 0x172c012431d88a6 0x2a2408c8954804b 0x6960d28a588233 0x29d218fc1951491) (w 0xc0c0d280170582 0x11b428380688583 0x2dac16183910a8a 0xc8622487690ada))) (q (q (w 0xc8e5b582c3088d 0xc9e540801714b5 0x694199c029063d 0xce62b180490ac2) (w 0xd0e17480291499 0x25b4224814b0a8d 0x154448e842513f6 0xd2e2b180490ac2)) (q (w 0xd36452802914c9 0x25d21a8c36f14cd 0xd6e50c8a6b0336 0x2a6a1b0c7d30071) (w 0x294a1b1ca63002e 0x62c51143678052 0x1d4463d8be500d2 0x28ec51383190892)))) (q (q (q (w 0x3a04ec09d1466 0x355c30c861300a6 0xdf424f889e80a7 0x29c00780c101c6) (w 0x237459389fb12da 0x248c63d8b370412 0x1e403489050a0e 0x2dac12382c3088e)) (q (w 0xd0c3b484490052 0x158c2b080490672 0x1cec3a882410aa2 0x5c1a88b708413) (w 0xbea18cc209048f 0x288418c833986ae 0x230218cc209002e 0x34946ab85690592))) (q (q (w 0x38dc61d42c98892 0x21f43b987070e0a 0x36c39d880f16fa 0xdf42ca845c86df) (w 0x1c141988b1906e3 0x83458b873b0e0e 0xdc4205437781b6 0x2e544508855007a)) (q (w 0xefc1bb883f16fa 0x43c6b5834f0bbe 0x295c06d836f05ea 0x1c5c396872b0592) (w 0xc4c52083270e4a 0x91c17d826f0552 0xc0c18b8319041a 0x5c224876906a2))))))) (q (q (q (q (q (q (w 0x13a01ec20905fe 0xb0c223806918f6 0xf453a856d16d6 0x82417f83510892) (w 0x11344b5403d802e 0xcac19e826b00d2 0x25ba027c5730e92 0x177c00781450366)) (q (w 0x1f4c4c280d31ac6 0x27f4531826f0ed6 0x80452d80a70d0e 0x13c1b68bb50716) (w 0x9042b0891d098a 0x1d4417781a514b2 0xf45328a5d0e76 0x298c3438326814f))) (q (q (w 0x543a481c901a7 0x2ed4098414594ce 0x13c0f4837d023e 0x1240168bb103aa) (w 0xbec5b885510ac6 0x299c00a822d028a 0xf452e8a65014e 0x1b24265403d8e76)) (q (w 0x40c032404f9c3e 0x9bc105815f02de 0x26e06c809a80cb 0x96201ec3fd0079) (w 0xb0c23482a90e56 0x1240148b6b13f6 0x11242a885630ac2 0x62c03988c0814f)))) (q (q (q (w 0x292a081cd250ad2 0x12434481458052 0xf412085630ac2 0x6ce34483268317) (w 0x62e01e818b0a62 0xba404983cd0079 0xf60c583a50316 0x544f1418b897a)) (q (w 0x7560248b168393 0xc7a104c7530052 0x652104c2090326 0xf940d28bad003a) (w 0xc22104c209032b 0x65429882090582 0x52c10a8132832b 0x51402441338ada))) (q (q (w 0x1a040c58753162e 0x1a040cb8193007a 0xa45114209807a 0xa452b420d944e) (w 0x35a116c01714ea 0x128c0dc87211202 0x19241868ac50a76 0x1f2401682c50586)) (q (w 0x299c0f28b4107ee 0x743a484c50ae6 0x37b411681c907ca 0x62c0ca84050412) (w 0xb601e87530cca 0x15cc101837503fd 0xa42d88a6481af 0x29cc01e875314aa))))) (q (q (q (q (w 0x62e0c9802d0316 0xb40c585b10605 0x253a016c03d0ea6 0xf649d895500a6) (w 0xb2083c619020d 0x6562b1818b856e 0x6e64ad8017129d 0xce42b18e2b0059)) (q (w 0x34a0e4c1950612 0x19616e8a6700ca 0x19400b810314ad 0x7243318be705f6) (w 0x9ec31282ff0372 0x295a032c195005a 0x3640074103802a 0x7b40324195809e))) (q (q (w 0x1962b18219005a 0x299c3e8821f01ad 0x726116810314b2 0x18240f2c4690489) (w 0x7fe5b5856d0892 0x142c00a8a7514ce 0xbfc184811f0392 0x80e4c48a128393)) (q (w 0x62e032818b0391 0x284a104c35b14b9 0x39a10cca591336 0x60a073c0010006) (w 0x25d452e8a4d0c12 0xa452d418392aa 0x1a1c5258687048b 0x15840328049048f)))) (q (q (q (w 0x29741578a4c84f7 0xb0613d818a855f 0x21c427e80030225 0x22cc43380ad104e) (w 0x17a001c68d116a 0xa7443888c301ce 0x1a8c32c8835105e 0x4dc2fe83d30006)) (q (w 0x124c2ce8ab915b6 0x17540b688370ff2 0x27439d83990652 0xe18a87770ea2) (w 0x2474508819b12d9 0x80c01e405f8ac2 0x194024805f0052 0x284c02a89fc807b))) (q (q (w 0x82401e8003014e 0x158402482c10556 0x1940e4802d0316 0x10940f2896c8007) (w 0xa45b584490ada 0x121c3d2800e815b 0x15cc29d84510572 0x9ec15540e78b86)) (q (w 0xc06a818b007a 0xf6014805e8007 0x284c4b7821f049d 0x1584024803d148e) (w 0x47c0cd8a74807b 0x86415b80170612 0x1e2c34182ab007a 0xff4032802d0006)))))) (q (q (q (q (q (w 0xa40c98a4e8007 0x29b41fe8a5f062e 0xaa001c0650006 0x208c43688630002) (w 0x1a1c41a882f00a2 0x1a840c98395017e 0x17ec5be8abf11de 0x264422884b0bea)) (q (w 0xc541ec837b0d26 0x63bb87510e76 0xae50a835713fd 0x40158193048d) (w 0x2740018065005a 0xf61828bba8003 0x14650c83211425 0x12435984e9007a))) (q (q (w 0x212c47787731666 0x1d4439d83d906f6 0x27f401489fa80bf 0x27f40538de08133) (w 0xac02880551406 0xb400082ab00be 0x752000c00300ca 0xa4508402b8ea2)) (q (w 0x1acc01e80519426 0x212c47781931666 0x13a43a883d906f6 0x26402a8050807b) (w 0xac01e819300bf 0xb400086830556 0xeca000c00300ca 0x1d5c7048003845a)))) (q (q (q (w 0xae19c80650e76 0xa42b684491c09 0xbdc18284e90fb2 0xc2c184802b0556) (w 0xd443b9402b80ca 0x1a0c17b8017007b 0x401582ff0ea6 0x158452740018e76)) (q (w 0x297c18b80291bc2 0x194016800114da 0x854073400187fa 0x24ec00689568057) (w 0x532053c95b12aa 0x5cc1e886d50dba 0x2fe3bb875103ea 0x25bc5da802b148d))) (q (q (w 0x60c056c0c7015a 0xff4000802d017e 0xc36980d501b6 0xe06d83fd00ca) (w 0x2afc2fa85fb0575 0xf4442a868f024a 0x1cec0fa80c302e6 0x1d4406a80db071a)) (q (w 0xac52640bf8eee 0x31c056897512aa 0x14ec18686fe815b 0x40c1b185c314ce) (w 0x2b405f81b9045a 0x194016809d0006 0x36c06383fd0002 0xac4b7400381aa))))) (q (q (q (q (w 0x2760638029176a 0x8540a5824902ed 0x25b44fd856d0eda 0x2444a68a47084a) (w 0x2fc06a809d015b 0x41fe80db041a 0xc9a04ec02d00ca 0xc04e80db8d02)) (q (w 0x3784185400387fa 0x19401680030092 0x83415d400387fa 0x17d42fd8561157e) (w 0xa9c12088550d1e 0xe3439d80c302e6 0x13a458d82d8813b 0x35c22880690fb6))) (q (q (w 0x170c015821501e2 0xa42b9894f12de 0x1ea4202878b015a 0x85a073c4d9013a) (w 0x2afc19682750cbe 0x32c2fa8adb16fa 0x2b1c42988550926 0x30c0b983d1054e)) (q (w 0x1ddc3a8838d0e76 0xff412240c38402 0x51c0e788d08197 0x180c2c9833f0a52) (w 0xae400784870872 0x2f2089c53b0a4e 0x2f61a787290e36 0x4de0aa81cd1559)))) (q (q (q (w 0x2f418083bf07e1 0x3c24381370386 0x67c4a5876b04de 0x80458b85510c96) (w 0xff400180e7071a 0x1d4401680650002 0x4240ec83f0817b 0x19d403986e9028e)) (q (w 0x192405e823f1636 0x298c274820b0226 0x1dac0cf80cb0d0e 0xa44b782af04de) (w 0x2c5c2a880990186 0xe3439d82010ce2 0xc07384d9041a 0x1d4401680650002))) (q (q (w 0x4241a740bd87fa 0xefc58d8073028e 0x177c3018125001e 0x16cc15240738ea2) (w 0x82c03980bd0213 0x1dac065868714c6 0x67c3bb82af04de 0x2643a88b170aa2)) (q (w 0xe3439d82010ce2 0x39c061802912de 0xff426c820d00ca 0x21dc01680010006) (w 0x5da039c3fd0052 0x52c034826b1036 0x25b43b686d71a32 0x2640398a47084a)))))))) (q (q (q (q (q (q (w 0x8043388b170aa2 0x30c3a8838d0e76 0x1364106806501ce 0xb4000800307fa) (w 0x1cc0248de080e7 0x422039c02d00ca 0x34a05ec6ff0fc6 0x1cc032830b0052)) (q (w 0x183c05e80cb87fa 0x299c016878b023e 0x1cc032830b0052 0x10d418640e787fa) (w 0x1f8c05e8019009a 0x662b9802909d2 0x39c07182fb0196 0xb43c5802914ce))) (q (q (w 0x1941fe80730616 0x295a026c0010402 0x13400a888b0fd6 0x34a026c073005a) (w 0x7d409882fb0032 0xe3439d809b12de 0x66014878b14ce 0x11240878c370551)) (q (w 0x2c5c383881d03a6 0x1db4099897f03ea 0x38542b6859505f6 0x222c52b8a6709ee) (w 0x1340dc8019002a 0xff400180730616 0xb40328001071a 0xe01483cc8003)))) (q (q (q (w 0x200cc68b0555 0xd2c2f0404d8006 0x1faa032c751162e 0x30c03240738ac2) (w 0x8043388073041a 0x1961c6873b01aa 0x83405680bf0139 0x196312806509b2)) (q (w 0x291c4b6819b0031 0x17a00cc0651422 0x1cc00c81670dda 0xe9c509407380ca) (w 0x1340c98018813b 0x17a00cc02d0002 0x379202fc0650d16 0x177c34582ab0fb2))) (q (q (w 0x2534115805f0d26 0x19404e80731422 0xb400080190326 0x158c0244019809a) (w 0xb400c8de1009b 0x200cc02d15f6 0x1cec71080190366 0x2f44330892c8003)) (q (w 0x244c04581570142 0x5c49c87770e76 0x66c4908029124e 0x361404640198002) (w 0x4a42db81b50a8e 0x8ec00c8215036e 0x66274856d0c12 0x1544908345158d))))) (q (q (q (q (w 0x244c0ab84b3123e 0x245449387770e76 0x161c48f402d8002 0x1a44788c7b03f2) (w 0x24bc22483f300f2 0x24d400c89150ada 0x1a0400080171272 0xafa02fc001125a)) (q (w 0x1963ec822b0a3a 0x64016805f1242 0x15b401480171272 0x66000893509d2) (w 0xe6449080651225 0x15b42748019071a 0xa5a00cc001126a 0x384c493802d80a6))) (q (q (w 0x1e2c3a882e700a7 0x6449580171272 0x4016405f8002 0x24e43a88052805b) (w 0x644958001002e 0xc5414a40538002 0x5c49c8357123e 0xa5c00089151256)) (q (w 0x6449a80010ad2 0x14c000805f1242 0x14c109892680a7 0x6449580171272) (w 0xb449440198002 0x6449440538002 0x8c448f40198002 0x22c0a78ed50312)))) (q (q (q (w 0x24e439d81e70c12 0x1f4c2b68029002e 0x17e000810105d6 0x8cc76985df0071) (w 0xf44014873b0116 0x5c49c8921122a 0x12c00740398002 0x179c2e4817f031a)) (q (w 0x17c01c40658fa6 0xc1c03289130716 0x40449082eb05fa 0x24dc133856d0fa6) (w 0xb41cb40398002 0x24e402089150ea2 0xe4000892b002e 0x449489350032))) (q (q (w 0x17e1a48ccc805b 0x24ac49c873b00a6 0x5c00c89350072 0x552029c0011252) (w 0x1d246928e4b004a 0x249c14b84ff0ad2 0x17c448980659016 0x1ce00080171272)) (q (w 0xa2c0f886c7001d 0xf843ea87490b9e 0x2454039805f0117 0x248418287d500a6) (w 0x5c49c873b005a 0x6401c892b126e 0xb60008929126a 0x14c48a85f100c9)))))) (q (q (q (q (w 0xe2c49083050faa 0x24dc00b89391226 0x24d400c80391256 0x14e01680011252) (w 0x1e0c76086eb03ad 0x9f423684d7001e 0x1d240b48f1900d2 0x333449385510176)) (q (w 0x5c49c873b0426 0x401c892b126e 0xd245b8405f86fa 0xc14052808b123e) (w 0xb4029805f1242 0x6449b80391256 0x44948017126a 0xb60008b8a8033))) (q (q (w 0x18641a3841704d5 0x16e40128439036a 0x13fc2b488930a56 0xb400c40398e92) (w 0xb619281408033 0x36fc65b843904d5 0xb2029c57300d2 0xb63b5826f0112)) (q (w 0x1e40d38b1b001d 0xb3c0f488f1067e 0x13a43d4893105aa 0x14c016891f0ae6) (w 0x24c49b853117d6 0x93a016c0010032 0x3c4015405f8efe 0x17c490802d1226)))) (q (q (w 0x2fac0298093038a 0x449580190a62 0x1e413082a08057 0xd140de88f1010e) (w 0x54406081e903f2 0xf441c681250856 0xc94490820b069e 0x1543b5826f0112)) (q (w 0x24542fc89ad123e 0x14c00580110056 0x1d54298892b17d6 0x24c49b87770da6) (w 0x24dc0f680010032 0x2e00080190126 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10200981529),(1,123709353017385),(2,2576175535806559587752570792615984),(3,3456776133339973017135667245935961229827940358),(5,8892371058613333434408),(6,9408924972110761418792),(7,14631420108),(9,1008924528325894169),(10,2089172),(11,2089175),(12,83568655507496),(13,8301859076023881072668),(14,16980287575),(15,792724804889280552),(17,8117540287063797243956),(18,139103053717710),(19,548888),(20,15101255893),(23,25388807397082652425232390),(25,66498890031601887407554612),(26,123154429902937),(27,74356907868126720044556438),(28,9335020892328597643412),(30,9371513507876472274969),(31,287231407963689860433635999773),(32,4685909879624235917343),(34,5192923324204753332589809369776156),(35,83569393983512),(36,15033172057),(37,1139543211977056444),(38,15033114649),(39,1148544912465576095),(40,1013415475046678592),(41,8892371098751279972392),(42,123708011634800),(43,117108257235078),(44,59847953106111429574983815),(45,123153222107232),(46,436896446344929305),(47,5111763975229130019286477411958808),(48,968391031631585332),(49,3210026233041367851037),(52,9799016488),(53,38388006850631809420754975),(54,1139534415615680711),(55,1040449725516685462),(58,15033172055),(60,9731907624),(61,10268778536),(62,139103321989175),(64,69823325219966388360159297),(65,12953264168),(66,1085494518890553551),(71,15436529783),(72,64077754475566205757743129),(73,1139537709519003701),(74,54979876782104),(75,4422080338314117699579800034803847),(76,1013409977488539702),(77,1148541614333091997),(78,1013427578130317376),(79,8744797141213935993040),(81,77380144826435018595885209),(83,557120170434470060053269561372),(85,1008889887804022808),(87,1135034108012314664),(88,71946818293842180115027956176467173423),(89,1108012517094465743),(91,4828255632155160073100154185134072239816556584),(92,15827698258648691277843),(94,9408974517204221149397),(98,23295492566926867831344634442811722224935090946088),(100,1396149973036736519),(102,118211392823449),(103,1416267478904515298865522804540664009594216472),(104,16979361879),(107,1153045213960470687),(108,1148538315798208669),(109,8456560726),(110,1085485721589063720),(112,21104030021517404679707631406633361432),(116,309521886338902306918628737060),(117,968358592548855860),(118,8194885799283260360115628999442449),(119,8523188485757311442984),(121,117107988783156),(122,292173496603562474858977927190),(123,1387141674270367764),(124,8486461622547485261848),(125,990910129816936500),(126,8892303538159262834728),(127,117108257234996),(128,1139543211977138352),(129,14228111444),(130,117108525670452),(131,122609976574111),(133,139103657705573),(134,97020909165006562919882789),(136,1035927981732978729),(138,5192891137763879513681250902474782),(139,1008923978502692917),(140,1035896090862026780),(141,73753330402038788383760496),(142,864778000343506977),(143,86869875015710),(146,314473646569839811512922243104),(147,1013432525396369508),(148,8892344074404871012511),(149,15237582630764162170942),(150,532372252047390523300372447285),(152,287221736372633977464543240212),(154,87421443301508),(157,16912154711),(162,123709487349844),(167,76473450434700800018809047),(169,9003024536647970824339),(173,1085491218207678504),(174,557139516568461730043227512985),(175,1148550411633877032),(176,1085494518219137064),(177,9445746396616359346336),(178,9076883578784056729640),(180,72845750593612278712541224),(183,121510330744989),(184,139646433239129),(186,9482639885313399881864),(187,1108009217821343894),(190,9372081014208897974367),(192,9371954918371362455710),(194,963875881695739968),(195,96718751479049957876867101),(196,1139534415615680718),(199,67707815860250106464567348),(200,116008275722372),(201,8523522073),(202,77077544355573547268300957),(203,16980295780),(204,995397782834741403),(206,8191327264457945718919),(208,14363033641),(209,16107626649),(210,963838496421363776),(211,1040450275071107208),(212,76473450434696397474938945),(214,7969961827572535935108),(215,119860593524789),(216,14227923028),(217,8456421417),(220,85770363387932),(221,67405547471320955692974104),(223,8523395679932774531204),(227,792708303892570149),(229,16107708528),(232,6715263396914370191391),(238,38386973855494324541980703),(240,38388006954214600514904086),(245,131955623256148),(246,8389402711),(249,130857386958888),(251,73752592523239504091488404),(255,127008694263967),(261,132506654990502),(263,1148541615004565708),(265,8523620437),(270,1013430876867125393),(272,609131789255712079164589916305),(273,1153061707440627872),(275,9445872508950931685428),(276,76473450434696401502257238),(282,1553778156534546436),(284,9445800442560465469600),(286,1148557009375518910),(288,8523546677),(289,139096744452121),(290,123709353132118),(294,314474553042879622396837797929),(297,116008745582729),(298,11806208975238309601309),(299,15034138720),(300,69823436044574059931295876),(301,8523653208),(302,94569074032681),(303,8302030241950000717958),(306,1148550411634614465),(309,9798992004),(310,76473450416678704055296052),(312,127004801294376),(313,309520675531379683284700413984),(315,819750800901324841),(316,1035927981531652137),(319,105565330513961),(320,132503634845736),(321,373896279871193124455749967925),(322,77380144799408471955210376),(323,959348643239198744),(324,76472860120872743933214928),(326,1040455223477985413),(327,64877964828697),(328,11208302632),(329,1153060607123234868),(331,15436283928),(332,105565331324969),(333,1085486271680864454),(341,16107044928),(342,132505782591621),(344,12282175528),(345,2832537683058850481831433104009055359927230488),(346,963854438668615720),(348,1130524467246309524),(350,9408920465212465315952),(355,1148541614333370528),(357,38388006850631809420746781),(358,8523364120095464931460),(360,10268082216),(361,9445872508950931791924),(365,1085494518219137190),(368,138546787024920),(369,959370085729984564),(370,123151275712537),(372,126458199507046),(374,963887428715642908),(376,1004420928095117408),(377,139646433460311),(380,96719378794475644867059741),(383,126452293746774),(386,132504104607784),(387,132503030603816),(389,123153758814294),(391,959381083128012935),(392,9335137992517187461333),(397,117659959001142),(398,8523413693779380682884),(401,127008694263944),(403,8456536150),(405,123709353599109),(409,8302003175265346945088),(410,3514653),(411,11074183220),(416,8523368657784918974599),(417,1035951617675673684),(419,972895730904850567),(422,9298172406636978315350),(425,12281348136),(426,12282175540),(430,12952436776),(431,12953264180),(432,9335137992517187461280),(433,131949851967574),(434,968382784690397224),(435,1080987620056367188),(436,1153054011261837361),(437,596754805865798661694964334632),(444,127008022667411),(464,968387732492722311),(469,11363757335096324431892),(472,139100905775156),(473,14362222678),(475,138552828133500),(486,14362001449),(497,37782141889190203077427231),(498,139103255052384),(499,139098824826910),(502,1720444882952806462),(504,4888575750733817389389743219245088),(505,1085494518890553480),(506,968361891083747463),(509,7859159749997756579892),(513,534848132125961283850170695733),(521,8486466161334908158085),(522,972891882010124328),(526,8389320729),(528,93394205601230858849075253),(529,9076838540038333137031),(530,8302039252440206442526),(531,684615318920396824),(533,8302030245798761136152),(542,116561924366468),(555,15436791894),(564,1013429777422925957),(579,117112150016204),(582,981902380337037398),(586,7896071240446439505981),(591,7564052382712138514580),(595,1040449725718012039),(597,572010482681241625),(598,292173496529775498564542390301),(601,4612235504314862706717),(614,17047404663),(627,1085494518890045575),(633,1144037465621373086),(648,131955825483926),(655,64877025206325),(659,990910679573102740),(667,103367843577020005286076438),(669,123709353992340),(675,999917878962077846),(678,123709488226454),(705,126458200227942),(707,38388006913682203868569632),(712,11437553318590417379350),(750,1148550411634614491),(755,9445872500154771898583),(761,9076770979995400216723),(778,5152341173534668555024111376777366),(788,38388006895667805359087654),(810,116560447070262),(820,77078356138425126470737972),(821,117661972742198),(824,314471831225602389870454767636),(846,4685909879623765975069),(854,4686035998006323879967),(855,1139529467276009605),(859,1711437685778645052),(861,1085494518890553540),(871,93546884657310669365354282719576020282072308971175960),(880,8301994186211859808392),(883,314474553264303625318252920892),(933,16443416628),(954,8117540287063797211188),(966,972894081033347208),(971,968391031027605556),(985,15237582613718174720022),(993,14093884498192089202719),(994,117661972824128),(1008,1013427027905290292),(1009,1148556459619655887),(1014,1823994134176776196),(1015,9335025395928627650612),(1016,77379554463065167250063519),(1021,968361341596360756),(1026,3219733),(1028,131956831289445),(1034,1013428126947205273),(1035,134698496589876),(1038,17047535735),(1044,972894631258988697),(1059,972894631594336308),(1061,3547447),(1067,118211795263540),(1070,3547457),(1072,15436333086),(1074,38388006850631808145678353),(1076,16913318012),(1079,127243944051482240049889330),(1081,1040453574210543826),(1085,37783433390982034291671069),(1088,1040450275608494213),(1090,1148550411634614448),(1096,1884201),(1111,6510272565),(1118,1085491220154163353),(1123,68010158000121807321161881),(1138,3137845),(1163,15436218384),(1166,117661971980313),(1169,9076770979995400183955),(1185,990910679572701236),(1188,7785422935),(1198,119860593524836),(1199,1013430326977044532),(1214,9297978755151536250903),(1221,9445868005352512553157),(1226,725163659088871452),(1238,4686035992508094652447),(1242,17047142519),(1244,14362787959),(1250,1148541615004549255),(1262,117661972529180),(1270,1013431976714248337),(1272,10201391128),(1287,72846562295392469364818062),(1298,53332152868917),(1312,17047617662),(1314,16107618358),(1345,14130777965446639697951),(1346,77379554463061318557016224),(1353,9445868005352512553164),(1372,3383607),(1374,14093884498192760234015),(1376,11363716799950899028004),(1380,12655038443398636167190),(1383,16913399932),(1393,689133764974657566),(1394,314474553190408538990576066592),(1405,69827377684505),(1411,103670074941846170930438166),(1414,119307280056404),(1415,69826773704729),(1416,119307280056406),(1417,7932847631706153353351),(1419,7919566901),(1422,84116934934568),(1423,35187996295192),(1424,139103657705574),(1427,1040450275608510614),(1429,1085491219885858916),(1433,14093884498194169970750),(1438,633902075796053849198806286529),(1442,1085491219751551112),(1454,7919673432),(1456,9076798001594171441305),(1458,292173496529775496914805170198),(1459,7785349175),(1461,127008694296791),(1462,963854438668599336),(1464,5906030645),(1466,9335025395928627650708),(1469,118761014739080),(1470,3416373),(1476,972894631258988691),(1477,10201473048),(1478,16107372568),(1494,712789),(1499,11806353092076257116189),(1517,2576175539735826751410799137669158),(1520,38385793119740276106379296),(1528,11806488217657465503775),(1532,72846082459332233862955144),(1534,120960574496901),(1543,995414279133462726),(1549,76473044561290229835415580),(1551,287221736446443471758726266900),(1557,1040453574142926998),(1573,9408947493956786569375),(1584,15436529718),(1586,287221736446443471758726299680),(1588,68725987008567),(1597,972895730301067411),(1603,77379554476576516559077533),(1605,10200883224),(1620,16107044905),(1621,1966121),(1622,8855256897381701705751),(1629,14020088513050138124341),(1638,8523776088),(1640,16107864148),(1643,2064501),(1650,77380661429853471804883148),(1653,8892402622299001897102),(1656,14228045912),(1676,999917878961758343),(1682,127008023158934),(1701,5111771402567281864138860839272596),(1707,127008492937429),(1708,1040450275608494216),(1713,1108018014988132518),(1727,972894081033240708),(1729,2576106208444387255837448571453462),(1730,118761216065669),(1731,972894081704886470),(1737,981897982155882520),(1754,1035950524204638342),(1759,1085491219751534728),(1775,1153054011597529264),(1776,8523849816),(1790,63778184683575),(1803,64877696294965),(1804,1108018014988288207),(1805,9445818456959444811991),(1807,140203236540623),(1808,7785340953),(1813,8389328951),(1823,6778716215),(1831,15033172009),(1839,16107962464),(1840,17046683689),(1841,16107700288),(1843,9335178530960543547549),(1848,64878971379737),(1863,139102651064525),(1865,9335025395928627650713),(1869,972895730770444423),(1870,1966310),(1873,1139543211976663193),(1874,12885827648),(1876,15436611648),(1885,38386863053417298511839264),(1896,11363577191111229612061),(1898,314471831225602389870454898708),(1915,17047535742),(1917,15436873824),(1924,16107405340),(1932,1139529467276009619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x88c1838b890465 0x15cc02987e3001e 0x1f340068265110a 0x54055800d8bba) (w 0x24c49b800b1272 0x27c2005c0010032 0x4005892f0002 0x109a005c001171a)) (q (w 0x322c0054011975a 0x2e15880018002 0x2b8c4028b6501c9 0x5e44468251021e) (w 0x7a42b2832f0662 0xf2c2c38e2b0842 0xe3400785dd14ce 0x284c21c8445016a))) (q (q (w 0x2d14029831500ae 0x26e4273815b1b7e 0x1cec12b8a5b13fa 0x142c03d800b02b2) (w 0x660008b1101fa 0xb34178818117f9 0x129c6ab83f301ba 0xae000807b002e)) (q (w 0x95c114801914c9 0x2c4400580fd0056 0x237c35b40198002 0x196c32f850f10de) (w 0x1084015c32f0662 0x1ddc1c683cb1c56 0x291c533809d062a 0x1cec12b8a5b13fa)))) (q (q (q (w 0x16a016c015136a 0x1cec016805b87e6 0x544da800100f6 0x692016c00b0032) (w 0x19612b8a650352 0x1ec39d802d00b6 0x6400a89b50002 0x11a46bf40198016)) (q (w 0x29c42248b6b0052 0x1ec588801914c6 0xc1c5fc40198002 0xe340158e2a805b) (w 0xc5439d87770842 0xbac76a402b8796 0x46408080df0716 0x2864526802b10d2))) (q (q (w 0x23c501815b0052 0xbfc52e8a77150e 0x439d801914d6 0x1ec19140198016) (w 0x472f8a5b0057 0x29dc00c86870da6 0x200cc0190d0e 0x15d4463405b8106)) (q (w 0x1ac01681d080e7 0x2c03989650152 0x14a4389871702ca 0x1114281800f0b66) (w 0x2d1407e805300ae 0x15d403d84e709d2 0x74057838d0002 0x281a035c01900ea))))) (q (q (q (q (w 0x1ae000806b0562 0x14c403582b10cd5 0x2035c0190002 0x2da035c06b163a) (w 0x197c65d88e30162 0x9c39d897312ee 0x1ce1c6800102b2 0x15d4029812f0805)) (q (w 0x1cc043c0010436 0x108407b8ac1018e 0x1cec3bb838d135a 0x101419d801900ea) (w 0x23bc1f640898796 0x1644564853d1096 0x10fc043897d02fa 0x1ec2738b4500ae))) (q (q (w 0xcec3d487550a62 0x10140008575003a 0x6403a80890796 0x15c04389668113) (w 0x26b400084e702b6 0x1d4044805b143e 0x6400e806b0676 0x10143ed80d68113)) (q (w 0x22e000821b0f52 0x2a644d6897b0556 0x6403a801d0112 0xa0c201408980d6) (w 0x86c2a880c70cbe 0x25b471580f71582 0x1ddc4d6838d0842 0xcec5d680010e76)))) (q (q (q (w 0xf9a046c3cb080a 0x11414280630436 0x2c3403d84e9168a 0x14c404683b70fa6) (w 0x640008075175a 0x1140ad87c4808b 0x1ac0448a531496 0x403a8bad0a62)) (q (w 0xac452240458032 0x2b02035c0010da6 0xe34045842100e6 0x1d439d8777135a) (w 0x2b3c1e58019003a 0x6400e86d300d6 0x40418ea480d7 0x1b4c668804500d6))) (q (q (w 0x11600c8bad008a 0x1af427480fd1525 0x15d40058a0b0f9a 0x2035c1030002) (w 0x1ac50380738346 0x139c02b808680d7 0x2a401640878002 0x1c5c0fc81651222)) (q (w 0x25fc29483e30e26 0x121c2ee85b305e6 0x3f402b8445001e 0x15d403d84e7168a) (w 0x21c0008bad0206 0xcec2028bad0206 0x114081801d00d6 0xb600c8075175a)))))) (q (q (q (q (q (w 0x6ac076807f0fd9 0x243c0bd82050172 0x16419a885503c6 0x113441f8b7d0f6e) (w 0x3dc01d827103e6 0x9c063805702d6 0x2a641c68a8d02b2 0xee000807b003a)) (q (w 0x15d45fe843902e9 0x4d401d817880ff 0x26c06b80a700fe 0x15d40e2821b0c1e) (w 0x6403a8bad0206 0xee000807b1536 0x20a448782bd13d9 0xf8c78481f90b86))) (q (q (w 0xec656897b16ca 0x1ac18a833b0aea 0x2a641c68a9b0eaa 0x114081801d005a) (w 0x640008075175a 0xee3698a44805b 0xbe2035c6d300e5 0x11345be805910aa)) (q (w 0x31c02b80f704e2 0x3c2403f813502f2 0x15d410d809b01ae 0x1b4c03d838d0d0e) (w 0x69c10740598002 0x170c414890b13da 0x18c1f18f0903f2 0x290403d805912e6)))) (q (q (q (w 0x1b4c00e8acf0d0e 0x42ba806b0076 0x1140168bad0206 0xb1a016c01900ea) (w 0x1774007403b845e 0x2d1407e8a21088a 0x42ba807b02b6 0x398a02ccbad0206)) (q (w 0x1640008a410076 0x2eb40228103005a 0x25b2016c01900ea 0x89410d89dd00c6) (w 0xee5d685310002 0x4d41d580c70805 0xf2c4ba84210436 0x160c2ba82e9135a))) (q (q (w 0x280c20280010a62 0x2f44e28db4808b 0x11b420980451516 0x15d459084e901fa) (w 0x1d4298802d0b06 0x3a74000807b0032 0x2862022c02d0016 0x401680450106)) (q (w 0x11615a8000805b 0x129c1b284390599 0x11402cc07b0892 0xb439d89490002) (w 0x22bc01640458cca 0xcbc017833080c7 0xbe00081590e76 0x1b9a035cb710089))))) (q (q (q (q (w 0x1ce2c3865f0c56 0x8f403fc68706c5 0x1a043ca5b14ce 0x307c4298ab90192) (w 0x71404383bf176e 0x40ac80270e76 0xe2c1038757062a 0x7c1b58402810f)) (q (w 0x43c063824b06c6 0x4c401f868704c6 0x47c1e484ad16ca 0x67c103838b010e) (w 0x199401686250e76 0x1d5c18a833b080a 0x296c03d8577008a 0x121a00fc00100b2))) (q (q (w 0x20a4749872b1c3e 0x299c2bb801f0372 0x6ba00fc00100b2 0x9cc1df804f1896) (w 0x1d5c31280c504c6 0x15dc07e8763008a 0x40af80570d7a 0x19940168207033e)) (q (w 0x954086803e809f 0x169c027811f0792 0xc54332802d0e76 0x2994343836314ce) (w 0x402c8a5b003e 0x1114675403f808a 0x100c24681db03be 0x15dc0ca821101b2)))) (q (q (q (w 0x1b3a027c6bd0002 0x13c08f81fd0792 0x3f402b803f0372 0xe34343836302be) (w 0x299c52d801f14ca 0x199401681590e76 0xc5419d84050a16 0x1642bb80450eae)) (q (w 0xb439d89490002 0x2ae4003401f8cca 0x2f8433888530086 0xe2c34e818701ea) (w 0x564013873b040e 0xf2c3ab83150002 0x6440598422800f 0x1abc390872b090e))) (q (q (w 0xbb44148e931e32 0xfe000857714ca 0xe342108073065d 0x1ac52d8007007e) (w 0xc54332802d0e76 0xf2c00080590eae 0x1146fe8045003e 0x7e332802d0e76)) (q (w 0x2c7c3328a250059 0xfe0008159003e 0x7c00080591425 0x7e0008083007e) (w 0x19940168625022d 0x1574668403f803e 0xc9c2ae8b5c8087 0x14c43ab801514ae))))))) (q (q (q (q (q (q (w 0x1994016801f007e 0xdf40e0894c808b 0x25b450880410d3a 0x6042c68cf10aba) (w 0x141459388730272 0x5431280dd055a 0x2dec6c3878d0eae 0x15c403d8d7f0062)) (q (w 0xfc000844906ca 0x114332802d003e 0xc40218b708063 0x20c00f8665005a) (w 0x33401b40318002 0x385a01bc5710272 0xc415889fb136a 0x1994016801f002a))) (q (q (w 0x18044ae401f8002 0x3a7405e80fd0fc6 0x7b412b8ef70d02 0x18c0008577003e) (w 0x7400f8869003a 0xc406d82fe8063 0x14842014031803e 0x49c10d81350c96)) (q (w 0x104c6df80fd09d2 0x26b474e88610d02 0x95c016807b0aee 0x400f803103da) (w 0x4041801f18c2 0xac400e801f10d2 0xc600f84570002 0x7b40168bad0361)))) (q (q (q (w 0x2a1420a403f8062 0x294c3e984e91b7e 0xf94586803b0d06 0x2eb418d87c5115e) (w 0x7c01f83b705d2 0xee000807b0062 0xfe0188a250ca9 0x95c5d6815b03d5)) (q (w 0xc4000803f005a 0xb600082b10076 0x1cec07481c717b5 0xc61c683150eee) (w 0xb600f802d08ad 0x13fc4348e9312a5 0x292c016801f0002 0xb400085710d02))) (q (q (w 0x2a2460d8a4c8077 0x7c00082130076 0xb42988007005a 0xfe00f88688077) (w 0x5c40e8035162d 0x403d802d003e 0x47518e9c8083 0xfc0208953003e)) (q (w 0xb429880190d02 0x8d42b240438076 0x48c33880df0042 0x2d940f78c6504d2) (w 0x10c1c58241095a 0x40ac80270e76 0xc5400f8017103a 0x14c401d80190796))))) (q (q (q (q (w 0x5744bd4021805a 0x4a2021c5c91d46 0x24ec4ab881500da 0x7c01f8efb0086) (w 0x14c400c8b110d06 0x10e0008995005a 0xd9c212821b06c1 0x116014853112da)) (q (w 0x243c2a681890439 0x1644080810f12f6 0x3b5455c820505d6 0x3b4406f88370ce2) (w 0x401f8041008a 0x14c400c86830e76 0x84021838b005a 0x3aa400f8c610076))) (q (q (w 0x23940174021803e 0x9a433381e11666 0xbe1e58315071a 0x4e4108812d0001) (w 0xacc4ba895501f2 0x18a43568007005e 0x40ac873b01c2 0xb400b881d0a62)) (q (w 0x1e010878b003e 0x403d803516e1 0xd60a2802c805f 0x7e42a18221122d) (w 0xfc4325853f0a82 0xb400f84e9082a 0xee0008225071a 0xec3ed8c8702c5)))) (q (q (q (w 0xb400b8001044a 0xc42ca89530f16 0xbc01a800505d6 0xf2c0ac802700f6) (w 0x14c400c8b110d02 0x4aa01ac001005a 0x95425688530cce 0x7c00b881d006a)) (q (w 0x14c400c83cb071a 0x97c0944035805a 0xd9c68c8815019a 0x14c4212896d129a) (w 0x4a4430403b8052 0x255a01fc02d003e 0x25ec3f88115190e 0xc42ca803f0fb6))) (q (q (w 0x265401d800505d6 0x1e2c00b8159004e 0x14c400c8b110d06 0xbc000807b005a) (w 0x4a42ca80ce800b 0x25b41b38a4f0436 0xbc01480050966 0x1ddc0008159004e)) (q (w 0xb429880190d06 0x31840108007006a 0x3bdc00f8ea9003e 0x16c0168017003e) (w 0x12d40c040058016 0x355c21c8bfd08ce 0x19c00040078892 0x18543b48a768017)))))) (q (q (q (q (q (w 0x112c2a3846d096a 0x143428689002e 0x660058001027a 0x1c4135837914ed) (w 0x1434286890002 0x1c41bc826a803f 0x8414682cc8043 0xb613f8004804f)) (q (w 0x1852017c8910009 0x1124615846d096a 0x400c801f005e 0x2c74d4019802e) (w 0x2c01388908017 0x4fc3b6800502ee 0x11245bd401f8002 0xdc005802f0042))) (q (q (w 0x4fc3b6801f0032 0x42b8802d0002 0x13cc21e83a08017 0x4f425381bf0c2a) (w 0x11243b485710012 0x41ac800a8013 0xf642ae8d828033 0x292c08781fb0be2)) (q (w 0x28041938a6912e6 0x131c27686151216 0x8400388810536 0xde4224800904d6) (w 0x5c298802f0ed2 0x72c34480010ae2 0x1e00580050d16 0x2cf4004c4e7004d)))) (q (q (q (w 0x1f6427486050472 0x7e2b8822f117a 0x72c00f8019000d 0x5c00280010d16) (w 0x3a3c01c40078016 0xdc1298b7a8017 0x1da41bc844900de 0x1c09c8571005e)) (q (w 0x6c37040078002 0x66000832b00ee 0x143448007032d 0x1a240038a5a8037) (w 0x86457801f800a 0x285a013c7cd19c9 0x2a0412689ad00be 0x13a402b853b004e))) (q (q (w 0x1a2c655889109ce 0x1a2400d8a7f0d0a 0x95c00f8159000a 0xb600080070042) (w 0xb2c485801912a5 0x14ec0138a8110ca 0x13a4040805712e6 0xe34655889109ce)) (q (w 0xb45008055142e 0x29fc00f802104ae 0x1a2c00380010036 0x296a000c0050d12) (w 0x542668a4b0a3e 0x1400386890002 0x113c2f9826a8003 0x399a002c7690682))))) (q (q (q (q (w 0x2d9a003c0010762 0x158c0908b070a6e 0x1fbc39783fa8033 0x6e00081050762) (w 0x4142e782b9000d 0xd9c53140078002 0x862ad8e2a803f 0x63a013c00106a9)) (q (w 0xb600085690052 0x8c3fd81ad02dd 0x42017c00109fe 0x18e437b403198d2) (w 0x9dc16f82d7141e 0x136c27384450416 0x408240358d7e 0xe600080f2806f))) (q (q (w 0x1d2a01dc001066d 0x43ba403f8002 0x10e0008b6c8083 0x205a022c0010f2d) (w 0x4423404f8002 0x15e00080ea80ab 0x3ea02dc00110ad 0x4149405f8002)) (q (w 0x1ae000866880c7 0x89a036c00105a5 0x44a140718002 0x176000805c80e7) (w 0xb8203bc001050d 0x4171407b8002 0xce00080328103 0x8a041c0010fc1)))) (q (q (q (w 0x44af40238002 0x22600080fe810f 0xd7a045c00104d9 0x4168408d8002) (w 0x24e000835c811f 0xfea04dc00106a5 0x404a409d8002 0x60008060812b)) (q (w 0x2b92030ca830f85 0x1cfc2d5839303de 0x1d603a830a8143 0x115a052c55d0091) (w 0x1cac27f86eb0846 0x2dd400380330e42 0x173c01b80630036 0x44414f8096800f))) (q (q (w 0x19c589823704f2 0x974040401b87ea 0x15c0cc82a306e6 0x130400d403380be) (w 0xcc135813d033a 0x4044805b09ae 0x23c2dc80250003 0xce332801b80be)) (q (w 0x1544003801b052d 0x154400040078cca 0x2d8425a898a8003 0x22443b486bf089e) (w 0x1ea42e7816f0fba 0x6e02f808f008a 0x25d2019c56b0065 0x17c2ca800103ba)))))))) (q (q (q (q (q (q (q (w 0x16c0024001823a 0x15ac27f8001000b 0x17c01285b9011e 0x40028a188003) (w 0x15ac27f80250066 0x16046ab400180be 0x6c0008d4b1122 0x22402f856b011e)) (q (w 0x3ba000c4ff007e 0x14a413580690076 0x3562002c03f00e6 0x9426b8d630522) (w 0x214c5f882eb000a 0x1da4593810f0f66 0x247c27f8007125e 0x333402d85510be2))) (q (q (w 0x2454490892d0e6e 0xda45f840058532 0x244c42e802302de 0x2af443d88ef052e) (w 0x1403d87dd0eee 0xf2c39b8ccd0aa2 0x247c490892d122a 0x627f87a90002)) (q (w 0x24d408d8d251011 0x601f800114fa 0x10a002ce19001d 0x1e4948a5b0d12) (w 0x1245ae40018002 0x1d44000801b94d2 0x8e344808e8003 0x4019c9271496)))) (q (q (q (w 0x12ac12d8a008003 0xdc5ae8972806f 0x25ba01dc7510026 0x25b2021c9fd0956) (w 0x10c01d89fb0956 0x63a8801b0002 0xee2a88169005d 0x16c2b48d1904d5)) (q (w 0x244c01d8b5c8087 0x21ec047892d126a 0x1ec3bb8cd70796 0x1bc01789548077) (w 0x4e42b584ff00b6 0x21ec01d82990d0a 0x1d4403d8cd70eee 0x224005402f8796))) (q (q (w 0x10c1a381ba8077 0x15a4747803900ee 0xbe017803b0016 0xbc5008023123d) (w 0x2482003c0070066 0x1e0038a170046 0x10a017ccd70ee5 0x2c7478039020e)) (q (w 0x1c3a88013005e 0x158c678400b8002 0x400387510016 0x296c0268b5c8017) (w 0x400387510016 0x26a000c7510036 0x1a2404d400780ba 0x1c013892d0017))))) (q (q (q (q (w 0x96a000c001000f 0x4009ca690092 0xce02d826a8003 0x45c5868b011d) (w 0xee36985108073 0x10e4b98e3f12c9 0x10c0a481430065 0xe402680370076)) (q (w 0x43698cd10002 0x1d4400d80010766 0x1d44003801a8003 0x29466640018002) (w 0x1dca000c0010e72 0x2003c739014a 0x1a2404a401b8126 0x6c000840500ba))) (q (q (w 0xc2000c01b1c9e 0x61200dc001011e 0x845d685310032 0x24b200cc0010036) (w 0x26c48f401b811e 0x29fa00cc019011e 0x2d74068403196ba 0x64172875b0062)) (q (w 0xb946f040338002 0x6601980010032 0x9dc04e829f04b9 0x135c019c30f0116) (w 0x154012820b088a 0xde39087230a52 0x1cac28084350009 0xca002c0410a4e)))) (q (q (q (w 0x386426b872d1b0a 0x14012820b088a 0x7403d4005806e 0x1d6c01840258002) (w 0x94018c2e5003a 0x6429881a10002 0x155c00040198002 0x6600c80259bc2)) (q (w 0x6404680310021 0xeda012c0250002 0x23400885310486 0x4601280010032) (w 0x254012c6890125 0x4008841d080a 0x65c53f40018032 0x600080128023))) (q (q (w 0x386a009c5610289 0x1f4c2b684e90512 0x62403640198622 0x40400c82810c0a) (w 0x29f400087d31122 0x3aea00cc66514b6 0x7a416d837d04c6 0x194c038804b0bbe)) (q (w 0x28c0c4895d029e 0x4c2f3892d1656 0x1f450b87d30aa2 0x91400040318002) (w 0x6453b803119e2 0x6652d8a7d0eba 0x400980271259 0x2804312802c8063)))))) (q (q (q (q (q (w 0x4018875119e2 0x29fc52d80191402 0x6429880108033 0x24b4342808e8033) (w 0x29dc2b78008805b 0x29f4000892d005a 0x4c6f0400994b6 0x2452d80190002)) (q (w 0xb66f080188013 0x98c1058083001d 0x2eb4525808700c2 0xd44ae40318002) (w 0x22401f808303ee 0xc44b9821b010e 0xcec1e5868514ee 0x6c496809514fa))) (q (q (w 0x240008bad1496 0x9c50040198032 0xb200cc92d0032 0x2600480190ab6) (w 0x23c00080291251 0x24a200cc0090d12 0x303c038402d80ca 0xc6274844902c2)) (q (w 0x24d414b87d30ada 0x1ec00c8001011e 0xb60168a628067 0xb400486890065) (w 0x22016c0010c4a 0xdf424f40238046 0x177c05081251226 0x2c9c439891f0182)))) (q (q (q (w 0x31ec49183d103f2 0x364c48a88f10a0e 0x11240ff807900d2 0x21435d8b6b0ed2) (w 0x414b856d07e6 0x24a401687770ea2 0x640118927126a 0x2200cc0090d12)) (q (w 0x644908025804a 0xa401840198046 0x15441a683430fa6 0x40c98b5d0d02) (w 0x1d4400c81590012 0x62016c0090d12 0xa404840318326 0x64000802d0062))) (q (q (w 0x31ec395831c805b 0x15b4146844904b2 0xa404c8a4d09d2 0x1a0400c80010326) (w 0xcca016c02d0012 0x27c52640338c4a 0x154401484e91bbe 0xc1401980011bc2)) (q (w 0x64c00080510fb2 0x6400486810d12 0x2474666402d805a 0x640008a650452) (w 0xcec01680090e6e 0x16541008ae48067 0x54c039894f092a 0x291c01f857300a6))))) (q (q (q (q (w 0x1a043448a5d0062 0x2439b80190002 0x940168a130066 0x2400589fc804b) (w 0x7a005c02d004a 0x2c00c80010326 0x11141488b448017 0x14c039842b0416)) (q (w 0x23c49382970ae6 0x660058001175a 0x1cdc00c8b0f0015 0x1a2400440198012) (w 0x2c3c49a40198032 0x2c00487370046 0x2e34180098032 0x296c496802b14ed))) (q (q (w 0x2c00080090d0e 0x22005c0090d16 0x7e52d80198d0e 0x4009802919e1) (w 0x1d4400580090d0e 0x640084001803e 0x6a005c0010a62 0x1a1c005800115f6)) (q (w 0x6004868b0012 0x5c00880210035 0x45008a81064e 0x24a400b89388013) (w 0x4e000808f0017 0x2a004c6810011 0x26c004400b8002 0x40c01580068013)))) (q (q (q (w 0x2a2c00580590002 0x44da8a670012 0x2a0439b89b5007a 0x23c49c40078002) (w 0x1cdc0038e710002 0x1e0008a81136a 0x155c03a800d1719 0x244978015003a)) (q (w 0x7466b87730002 0x5c4dc808f002a 0xc9a009c0070026 0x3200cc001051e) (w 0x1fc00b80150452 0x5644dc80190616 0xbfc00380170026 0x2600083270012))) (q (q (w 0x3600e855b005d 0x5c4dc80130012 0x1e04d8007002a 0x9c0b88e3f1415) (w 0x4540893914ea 0x4600b80108013 0x1ec00b86650215 0x2242bb80048027)) (q (w 0x1c531892914ba 0x13c00b8013003a 0x16004801100f6 0xc9a004c0010205) (w 0x1a008c00103da 0x403a80110d12 0x2a002c009000a 0x9c002400b804e))))))) (q (q (q (w 0x1403a800b008e 0x473040058002 0x6cc003400b800e 0x1f8c00740118002) (w 0x7465580870106 0x1c00580050022 0x1600480071916 0x13402e801d0275)) (q (w 0x1c7278007000a 0xe00180068013 0xc01489b90019 0x1a001c009000a) (w 0x1466b8e21079a 0x24001806b0052 0x40c0038ca90016 0x142c003868b0002))) (q (w 0x400a800a8003 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h92 h100 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3408,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,(R Z4057 u114 114),Z789,Z789⟩,Z1601,Z2411⟩,⟨⟨Z262,Z3713,Z262,Z262⟩,⟨Z990,(R Z4147 u114 114),Z990,Z990⟩,(R u101 Z1895 101),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z502,Z3904,Z502,Z502⟩,Z1221,(R u121 Z2096 121),(R u57 Z2918 57)⟩,⟨⟨(R Z643 u5 5),Z3981,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1503,(R u101 Z2304 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z814,Z4078,Z814,Z814⟩,(R u37 (R u1 Z1677 1) 37),Z2432⟩,⟨⟨Z346,Z3762,Z346,Z346⟩,(R u85 Z1061 85),(R u101 Z1939 101),Z2768⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R u121 Z1271 121),Z2161,(R u121 Z2937 121)⟩,⟨⟨Z672,Z4000,Z672,Z672⟩,Z1533,Z2341,Z3207⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4100,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1788 u36 36),Z2471⟩,⟨⟨(R u65 Z443 65),Z3823,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z2839⟩,⟨⟨Z550,Z3943,Z550,Z550⟩,(R Z1364 u28 28),Z2213,(R u57 Z2953 57)⟩,⟨⟨Z722,Z4019,Z722,Z722⟩,Z1554,Z2367,Z3261⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,⟨(R Z934 u114 114),Z4128,(R Z934 u114 114),(R Z934 u114 114)⟩,(R u100 Z1855 100),(R u52 Z2557 52)⟩,⟨⟨Z479,Z3878,Z479,Z479⟩,(R u85 Z1168 85),(R u100 Z2049 100),Z2887⟩,⟨⟨(R Z586 u28 28),Z3963,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1434 92),(R u60 Z2239 60),(R u57 Z3015 57)⟩,⟨⟨Z772,Z4037,Z772,Z772⟩,Z1582,Z2383,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4063,Z794,Z794⟩,(R (R Z1628 u28 28) u64 64),Z2415⟩,⟨⟨Z288,Z3722,Z288,Z288⟩,⟨(R u52 Z1002 52),Z4152,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u101 (R Z1904 u69 69) 101),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,Z1228,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z650,Z3985,Z650,Z650⟩,Z1511,(R u101 Z2313 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z818,Z4084,Z818,Z818⟩,(R u101 (R u65 Z1703 65) 101),Z2439⟩,⟨⟨(R Z352 u69 69),Z3774,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z2794⟩,⟨⟨Z531,Z3930,Z531,Z531⟩,Z1282,Z2166,(R u121 Z2941 121)⟩,⟨⟨Z689,Z4004,Z689,Z689⟩,Z1541,Z2346,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4115,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u100 Z1799 100),Z2482⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,Z1128,Z2019,Z2849⟩,⟨⟨Z556,Z3947,Z556,Z556⟩,(R u92 Z1373 92),Z2219,(R u121 Z2978 121)⟩,⟨⟨Z748,Z4024,Z748,Z748⟩,Z1559,Z2371,Z3293⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3663,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z956,(R Z4133 u114 114),Z956,Z956⟩,(R (R u100 Z1867 100) u116 116),(R u52 Z2604 52)⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,Z1180,(R u100 Z2054 100),Z2894⟩,⟨⟨(R Z591 u28 28),Z3967,(R Z591 u28 28),(R Z591 u28 28)⟩,(R (R u92 Z1444 92) u124 124),(R u100 Z2251 100),(R u121 Z3039 121)⟩,⟨⟨Z777,(R Z4042 u114 114),Z777,Z777⟩,Z1586,Z2388,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,Z4068,Z804,Z804⟩,(R u92 Z1638 92),Z2420⟩,⟨⟨Z308,Z3745,Z308,Z308⟩,⟨(R u92 Z1023 92),Z4158,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z513,Z3917,Z513,Z513⟩,Z1233,Z2130,(R u57 Z2929 57)⟩,⟨⟨Z657,Z3990,Z657,Z657⟩,Z1515,(R u101 Z2322 101),(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z823,(R Z4088 u114 114),Z823,Z823⟩,Z1732,(R Z2458 u64 64)⟩,⟨⟨Z404,Z3784,Z404,Z404⟩,Z1076,(R u37 Z1972 37),(R Z2804 u114 114)⟩,⟨⟨Z541,Z3934,Z541,Z541⟩,(R Z1311 u28 28),Z2170,(R u121 Z2945 121)⟩,⟨⟨Z698,Z4009,Z698,Z698⟩,Z1545,Z2354,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z903,Z4119,Z903,Z903⟩,Z1809,Z2486⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R u21 Z1142 21),(R Z2032 u36 36),Z2858⟩,⟨⟨Z560,Z3952,Z560,Z560⟩,(R u92 Z1421 92),Z2223,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z754,Z4028,Z754,Z754⟩,Z1563,Z2375,Z3300⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3670,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z972,Z4137,Z972,Z972⟩,(R u37 Z1873 37),Z2639⟩,⟨⟨Z492,Z3895,Z492,Z492⟩,Z1193,Z2064,(R Z2907 u116 116)⟩,⟨⟨(R u92 Z599 92),Z3972,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u85 Z1475 85),(R u100 Z2258 100),(R u60 (R u52 Z3060 52) 60)⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,Z1591,Z2392,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,Z4072,Z809,Z809⟩,Z1656,Z2426⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R Z1038 u116 116),Z4163,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z518,Z3921,Z518,Z518⟩,(R u57 Z1245 57),Z2142,(R u121 Z2933 121)⟩,⟨⟨(R Z668 u69 69),Z3996,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1519,Z2333,Z3200⟩⟩,⟨⟨⟨Z87,Z3564,Z87,Z87⟩,⟨Z830,Z4093,Z830,Z830⟩,(R u100 Z1753 100),Z2464⟩,⟨⟨Z429,Z3816,Z429,Z429⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z2826⟩,⟨⟨Z545,Z3939,Z545,Z545⟩,Z1339,Z2194,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z709,Z4015,Z709,Z709⟩,Z1549,Z2361,Z3257⟩⟩,⟨⟨⟨Z139,Z3617,Z139,Z139⟩,⟨Z923,Z4124,Z923,Z923⟩,(R u100 Z1846 100),(R u52 Z2542 52)⟩,⟨⟨Z474,Z3873,Z474,Z474⟩,(R u85 Z1157 85),(R u100 Z2044 100),(R u52 Z2866 52)⟩,⟨⟨Z565,Z3959,Z565,Z565⟩,(R u92 Z1426 92),Z2230,(R u57 Z3010 57)⟩,⟨⟨Z763,Z4033,Z763,Z763⟩,Z1572,Z2379,Z3310⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3703,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z984,(R Z4142 u114 114),Z984,Z984⟩,(R u101 Z1890 101),(R Z2644 u116 116)⟩,⟨⟨Z498,Z3900,Z498,Z498⟩,Z1202,(R u57 Z2076 57),(R Z2911 u116 116)⟩,⟨⟨Z613,Z3976,Z613,Z613⟩,(R u85 Z1493 85),(R u100 Z2267 100),(R u57 Z3111 57)⟩,⟨⟨Z785,Z4052,Z785,Z785⟩,Z1597,Z2401,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z4058,Z790,Z790⟩,Z1603,Z2412⟩,⟨⟨Z284,Z3715,Z284,Z284⟩,⟨(R u52 Z993 52),Z4148,(R u52 Z993 52),(R u52 Z993 52)⟩,(R u101 Z1896 101),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z503,Z3905,Z503,Z503⟩,Z1223,(R u121 Z2100 121),(R u57 Z2919 57)⟩,⟨⟨Z645,Z3982,Z645,Z645⟩,Z1504,(R u101 Z2307 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z815,Z4081,Z815,Z815⟩,(R u37 (R u1 Z1678 1) 37),Z2434⟩,⟨⟨(R Z347 u69 69),Z3763,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1940 101),Z2771⟩,⟨⟨Z524,Z3926,Z524,Z524⟩,(R u121 Z1274 121),Z2163,(R u121 Z2938 121)⟩,⟨⟨Z678,(R Z4001 u114 114),Z678,Z678⟩,Z1536,Z2342,Z3208⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4101,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u100 Z1796 100),Z2474⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z2840⟩,⟨⟨Z551,Z3944,Z551,Z551⟩,(R Z1365 u28 28),Z2214,(R u57 Z2954 57)⟩,⟨⟨Z723,Z4020,Z723,Z723⟩,Z1556,Z2368,Z3262⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3645,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z936,Z4129,Z936,Z936⟩,(R u100 Z1857 100),Z2566⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,(R u85 Z1169 85),Z2051,Z2888⟩,⟨⟨(R Z588 u28 28),Z3964,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 Z1437 92),(R u60 Z2242 60),(R u121 Z3036 121)⟩,⟨⟨Z773,Z4039,Z773,Z773⟩,Z1583,Z2385,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4064,Z795,Z795⟩,(R (R Z1629 u28 28) u64 64),Z2416⟩,⟨⟨Z291,Z3724,Z291,Z291⟩,⟨(R u52 Z1008 52),Z4153,(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z1905,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z507,(R Z3910 u114 114),Z507,Z507⟩,Z1229,Z2117,(R u57 Z2925 57)⟩,⟨⟨Z651,Z3986,Z651,Z651⟩,Z1512,(R u101 Z2316 101),Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z819,Z4085,Z819,Z819⟩,(R u101 (R u65 Z1704 65) 101),Z2442⟩,⟨⟨Z377,Z3778,Z377,Z377⟩,(R u85 Z1069 85),(R u37 Z1960 37),Z2795⟩,⟨⟨Z532,Z3931,Z532,Z532⟩,Z1288,Z2167,(R u121 Z2942 121)⟩,⟨⟨Z692,Z4006,Z692,Z692⟩,Z1542,Z2348,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,(R Z4116 u114 114),Z883,Z883⟩,(R u100 Z1800 100),Z2483⟩,⟨⟨Z462,Z3837,Z462,Z462⟩,(R u21 Z1130 21),Z2025,Z2850⟩,⟨⟨Z557,Z3948,Z557,Z557⟩,(R u92 Z1375 92),Z2220,(R u121 Z2979 121)⟩,⟨⟨Z749,Z4025,Z749,Z749⟩,Z1560,Z2372,Z3294⟩⟩,⟨⟨⟨Z178,Z3665,Z178,Z178⟩,⟨Z959,Z4134,Z959,Z959⟩,(R (R u100 Z1868 100) u116 116),Z2613⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,Z1182,(R u100 Z2055 100),Z2899⟩,⟨⟨(R u92 Z594 92),Z3968,(R u92 Z594 92),(R u92 Z594 92)⟩,(R (R u92 Z1445 92) u124 124),Z2253,(R u121 Z3040 121)⟩,⟨⟨Z778,Z4043,Z778,Z778⟩,Z1587,Z2389,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,Z4069,Z805,Z805⟩,(R u92 Z1644 92),Z2421⟩,⟨⟨Z309,Z3746,Z309,Z309⟩,⟨(R u92 Z1026 92),Z4159,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z515,Z3918,Z515,Z515⟩,Z1234,Z2138,(R u121 Z2930 121)⟩,⟨⟨Z660,Z3991,Z660,Z660⟩,Z1516,Z2325,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z824,Z4089,Z824,Z824⟩,(R Z1735 u36 36),(R Z2459 u64 64)⟩,⟨⟨Z405,Z3793,Z405,Z405⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z2806⟩,⟨⟨Z542,Z3935,Z542,Z542⟩,(R Z1312 u28 28),Z2191,Z2946⟩,⟨⟨Z700,Z4010,Z700,Z700⟩,Z1546,Z2356,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4120,Z906,Z906⟩,Z1811,Z2487⟩,⟨⟨Z470,Z3861,Z470,Z470⟩,(R u21 Z1144 21),(R Z2034 u36 36),Z2859⟩,⟨⟨Z561,(R Z3953 u114 114),Z561,Z561⟩,(R u92 Z1422 92),(R u60 Z2226 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z755,Z4029,Z755,Z755⟩,Z1566,Z2376,Z3304⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3689,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z980,Z4139,Z980,Z980⟩,(R u37 Z1879 37),(R Z2641 u116 116)⟩,⟨⟨Z495,Z3897,Z495,Z495⟩,Z1196,(R u57 Z2067 57),(R Z2908 u116 116)⟩,⟨⟨Z602,(R Z3973 u114 114),Z602,Z602⟩,(R u85 Z1481 85),(R u100 Z2260 100),(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩,⟨⟨Z782,Z4049,Z782,Z782⟩,Z1592,Z2394,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3458,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z810,Z4074,Z810,Z810⟩,Z1659,Z2427⟩,⟨⟨Z335,Z3758,Z335,Z335⟩,⟨(R u21 Z1044 21),Z4164,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1936 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z519,Z3922,Z519,Z519⟩,(R u57 Z1251 57),Z2143,(R u121 Z2934 121)⟩,⟨⟨(R Z669 u69 69),Z3997,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,Z2335,Z3204⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨(R u21 (R u1 Z836 1) 21),Z4095,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1756,Z2465⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z2829⟩,⟨⟨Z546,Z3940,Z546,Z546⟩,Z1341,Z2195,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z712,Z4016,Z712,Z712⟩,Z1550,Z2362,Z3258⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z926,(R Z4125 u114 114),Z926,Z926⟩,(R u100 Z1848 100),(R u52 Z2545 52)⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,(R u85 Z1159 85),Z2045,(R u52 Z2871 52)⟩,⟨⟨Z569,Z3960,Z569,Z569⟩,(R u92 Z1428 92),(R u60 Z2233 60),(R u57 Z3011 57)⟩,⟨⟨Z767,Z4034,Z767,Z767⟩,Z1573,Z2380,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3707,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z985,(R Z4143 u114 114),Z985,Z985⟩,(R u101 Z1891 101),(R Z2645 u116 116)⟩,⟨⟨Z499,Z3901,Z499,Z499⟩,Z1214,(R u57 Z2080 57),(R u57 Z2914 57)⟩,⟨⟨Z618,Z3977,Z618,Z618⟩,Z1496,(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨⟨Z786,Z4054,Z786,Z786⟩,Z1598,Z2402,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z4060,Z791,Z791⟩,Z1606,Z2413⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,⟨(R u52 Z996 52),Z4149,(R u52 Z996 52),(R u52 Z996 52)⟩,(R u101 Z1898 101),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z504,Z3907,Z504,Z504⟩,Z1226,(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨Z647,Z3983,Z647,Z647⟩,Z1506,(R u101 Z2310 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z816,Z4082,Z816,Z816⟩,(R u101 (R u65 Z1692 65) 101),Z2435⟩,⟨⟨(R Z348 u69 69),Z3764,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1941 101),Z2776⟩,⟨⟨Z528,Z3927,Z528,Z528⟩,(R u121 Z1277 121),Z2164,(R u121 Z2939 121)⟩,⟨⟨Z684,(R Z4002 u114 114),Z684,Z684⟩,Z1539,Z2344,Z3209⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4102,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u100 Z1797 100),Z2475⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,(R u85 Z1111 85),Z2009,Z2841⟩,⟨⟨Z554,Z3945,Z554,Z554⟩,(R Z1366 u28 28),Z2217,(R u57 Z2955 57)⟩,⟨⟨Z724,Z4021,Z724,Z724⟩,Z1557,Z2369,Z3263⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3649,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z945,Z4131,Z945,Z945⟩,(R (R u100 Z1865 100) u116 116),Z2594⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,(R u85 Z1170 85),Z2052,Z2889⟩,⟨⟨(R Z589 u28 28),Z3965,(R Z589 u28 28),(R Z589 u28 28)⟩,(R (R u92 Z1442 92) u124 124),(R Z2245 u36 36),(R u121 Z3037 121)⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1584,Z2386,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4065,Z796,Z796⟩,(R (R Z1631 u28 28) u64 64),Z2417⟩,⟨⟨(R Z296 u69 69),Z3726,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u92 Z1017 92),Z4154,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u37 Z1906 37),(R u52 (R Z2670 u36 36) 52)⟩,⟨⟨Z509,Z3911,Z509,Z509⟩,Z1230,Z2118,(R u57 Z2927 57)⟩,⟨⟨Z654,Z3987,Z654,Z654⟩,Z1513,(R u101 Z2317 101),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z821,Z4086,Z821,Z821⟩,Z1712,Z2448⟩,⟨⟨Z401,Z3780,Z401,Z401⟩,(R u85 Z1073 85),(R u37 Z1961 37),Z2799⟩,⟨⟨Z534,(R Z3932 u114 114),Z534,Z534⟩,(R Z1309 u28 28),Z2168,(R u121 Z2943 121)⟩,⟨⟨Z694,Z4007,Z694,Z694⟩,Z1543,Z2349,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z898,Z4117,Z898,Z898⟩,(R u100 Z1801 100),Z2484⟩,⟨⟨Z463,Z3840,Z463,Z463⟩,(R u21 Z1133 21),Z2026,Z2855⟩,⟨⟨Z558,Z3950,Z558,Z558⟩,Z1384,Z2221,(R u121 Z2982 121)⟩,⟨⟨Z751,(R Z4026 u114 114),Z751,Z751⟩,Z1561,Z2373,Z3298⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3666,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z969,Z4135,Z969,Z969⟩,(R (R u100 Z1869 100) u116 116),Z2620⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,Z1187,(R u100 Z2056 100),Z2901⟩,⟨⟨Z596,Z3970,Z596,Z596⟩,(R u21 Z1449 21),(R u100 Z2254 100),(R u121 Z3041 121)⟩,⟨⟨Z779,Z4045,Z779,Z779⟩,Z1588,Z2390,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z807,Z4070,Z807,Z807⟩,Z1646,Z2424⟩,⟨⟨Z331,Z3749,Z331,Z331⟩,⟨(R u92 Z1029 92),Z4160,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,(R u57 Z1239 57),Z2140,(R u121 Z2931 121)⟩,⟨⟨(R Z665 u69 69),Z3992,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1517,Z2329,Z3194⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z825,Z4090,Z825,Z825⟩,(R u100 Z1749 100),(R Z2460 u64 64)⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z2815⟩,⟨⟨Z543,Z3936,Z543,Z543⟩,(R Z1314 u28 28),Z2192,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z701,Z4013,Z701,Z701⟩,Z1547,Z2358,Z3245⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,Z4122,Z920,Z920⟩,Z1817,Z2511⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,(R u21 Z1145 21),(R u100 Z2042 100),(R u52 Z2860 52)⟩,⟨⟨Z563,Z3954,Z563,Z563⟩,(R u92 Z1423 92),Z2227,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z756,Z4030,Z756,Z756⟩,Z1570,Z2377,Z3305⟩⟩,⟨⟨⟨Z184,Z3690,Z184,Z184⟩,⟨Z982,Z4140,Z982,Z982⟩,(R u37 (R Z1888 u5 5) 37),(R Z2642 u116 116)⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,Z1197,(R u57 Z2070 57),Z2909⟩,⟨⟨(R u92 Z603 92),Z3974,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u85 Z1487 85),Z2262,Z3105⟩,⟨⟨Z783,Z4050,Z783,Z783⟩,Z1595,Z2398,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z812,Z4075,Z812,Z812⟩,(R u37 (R u1 Z1666 1) 37),Z2428⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4167,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1937 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z520,Z3923,Z520,Z520⟩,(R u121 Z1265 121),Z2156,(R u121 Z2935 121)⟩,⟨⟨(R Z670 u69 69),Z3998,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1530,Z2339,Z3205⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4096,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1763 u114 114),Z2468⟩,⟨⟨(R u65 Z437 65),Z3820,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R u101 Z1997 101),Z2837⟩,⟨⟨Z547,Z3941,Z547,Z547⟩,(R Z1362 u28 28),Z2196,(R u57 Z2951 57)⟩,⟨⟨Z719,Z4017,Z719,Z719⟩,Z1552,Z2365,Z3259⟩⟩,⟨⟨⟨Z149,Z3619,Z149,Z149⟩,⟨(R Z932 u114 114),Z4126,(R Z932 u114 114),(R Z932 u114 114)⟩,(R u100 Z1849 100),(R u52 Z2553 52)⟩,⟨⟨Z476,Z3875,Z476,Z476⟩,(R u85 Z1166 85),Z2046,(R u52 Z2872 52)⟩,⟨⟨Z572,Z3961,Z572,Z572⟩,(R u92 Z1431 92),(R u60 Z2235 60),(R u57 Z3012 57)⟩,⟨⟨Z768,Z4035,Z768,Z768⟩,Z1577,Z2381,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z188,Z3708,Z188,Z188⟩,⟨Z988,(R Z4144 u114 114),Z988,Z988⟩,(R u101 Z1892 101),Z2646⟩,⟨⟨Z500,Z3902,Z500,Z500⟩,Z1215,Z2086,(R u57 Z2915 57)⟩,⟨⟨Z621,Z3979,Z621,Z621⟩,Z1500,(R u37 Z2281 37),(R u57 Z3117 57)⟩,⟨⟨Z787,Z4055,Z787,Z787⟩,Z1599,Z2404,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z793,Z4061,Z793,Z793⟩,(R Z1627 u28 28),Z2414⟩,⟨⟨Z287,Z3719,Z287,Z287⟩,⟨(R u52 Z999 52),Z4150,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u101 Z1901 101),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z505,Z3908,Z505,Z505⟩,Z1227,(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨Z648,Z3984,Z648,Z648⟩,Z1507,(R u101 Z2311 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z817,Z4083,Z817,Z817⟩,(R u101 (R u65 Z1698 65) 101),Z2436⟩,⟨⟨(R Z349 u69 69),Z3767,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1066 85),Z1958,Z2793⟩,⟨⟨Z529,Z3929,Z529,Z529⟩,(R u121 Z1280 121),Z2165,(R u121 Z2940 121)⟩,⟨⟨Z687,Z4003,Z687,Z687⟩,Z1540,Z2345,Z3210⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4114,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1798 100),Z2477⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,(R u85 Z1112 85),Z2011,Z2842⟩,⟨⟨Z555,Z3946,Z555,Z555⟩,(R u92 Z1372 92),Z2218,(R u57 Z2956 57)⟩,⟨⟨Z747,Z4023,Z747,Z747⟩,Z1558,Z2370,Z3292⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3661,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z954,Z4132,Z954,Z954⟩,(R u100 Z1866 100),(R u52 Z2601 52)⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,(R u85 Z1171 85),Z2053,Z2893⟩,⟨⟨(R Z590 u28 28),Z3966,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R u92 Z1443 92) u124 124),Z2250,(R u121 Z3038 121)⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1585,Z2387,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z4066,Z797,Z797⟩,(R (R Z1632 u28 28) u64 64),Z2418⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u92 Z1020 92),Z4155,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z512,Z3914,Z512,Z512⟩,Z1232,Z2121,(R u57 Z2928 57)⟩,⟨⟨Z656,Z3988,Z656,Z656⟩,Z1514,(R u101 Z2320 101),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z822,(R Z4087 u114 114),Z822,Z822⟩,Z1729,(R Z2456 u64 64)⟩,⟨⟨Z402,Z3783,Z402,Z402⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R Z2802 u114 114)⟩,⟨⟨Z539,Z3933,Z539,Z539⟩,(R Z1310 u28 28),Z2169,(R u121 Z2944 121)⟩,⟨⟨Z695,Z4008,Z695,Z695⟩,Z1544,Z2351,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3610,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z901,Z4118,Z901,Z901⟩,Z1808,Z2485⟩,⟨⟨Z465,Z3841,Z465,Z465⟩,(R u21 Z1140 21),Z2031,Z2856⟩,⟨⟨Z559,Z3951,Z559,Z559⟩,Z1393,Z2222,Z2999⟩,⟨⟨Z753,Z4027,Z753,Z753⟩,Z1562,Z2374,Z3299⟩⟩,⟨⟨⟨Z181,Z3668,Z181,Z181⟩,⟨Z971,Z4136,Z971,Z971⟩,(R (R u100 Z1870 100) u116 116),Z2632⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,Z1191,Z2057,(R Z2906 u116 116)⟩,⟨⟨(R u92 Z597 92),Z3971,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1470,Z2256,(R Z3050 u124 124)⟩,⟨⟨Z780,Z4046,Z780,Z780⟩,Z1589,Z2391,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R Z4071 u114 114),Z808,Z808⟩,(R u92 Z1649 92),Z2425⟩,⟨⟨Z333,Z3752,Z333,Z333⟩,⟨(R u92 Z1032 92),Z4161,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z517,Z3920,Z517,Z517⟩,(R u57 Z1242 57),Z2141,(R u121 Z2932 121)⟩,⟨⟨(R Z666 u69 69),Z3995,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1518,Z2330,Z3198⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z827,Z4092,Z827,Z827⟩,(R u100 Z1751 100),(R Z2461 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3797,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z2823⟩,⟨⟨Z544,Z3938,Z544,Z544⟩,(R u92 Z1328 92),Z2193,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z704,Z4014,Z704,Z704⟩,Z1548,Z2359,Z3246⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,Z4123,Z921,Z921⟩,(R u100 Z1845 100),(R Z2537 u114 114)⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u85 Z1156 85),(R u100 Z2043 100),(R u52 Z2865 52)⟩,⟨⟨Z564,Z3957,Z564,Z564⟩,(R u92 Z1425 92),(R u60 Z2229 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z757,Z4032,Z757,Z757⟩,Z1571,Z2378,Z3306⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3701,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z983,(R Z4141 u114 114),Z983,Z983⟩,(R u101 Z1889 101),(R Z2643 u116 116)⟩,⟨⟨Z497,Z3899,Z497,Z497⟩,Z1199,(R u57 Z2074 57),(R Z2910 u116 116)⟩,⟨⟨(R u92 Z608 92),Z3975,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u85 Z1490 85),(R u100 Z2264 100),(R u57 Z3106 57)⟩,⟨⟨Z784,Z4051,Z784,Z784⟩,Z1596,Z2399,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,Z4077,Z813,Z813⟩,(R u37 (R u1 Z1672 1) 37),Z2430⟩,⟨⟨Z344,Z3760,Z344,Z344⟩,(R u85 Z1060 85),(R u101 Z1938 101),Z2753⟩,⟨⟨Z521,Z3924,Z521,Z521⟩,(R u121 Z1268 121),Z2160,(R u121 Z2936 121)⟩,⟨⟨Z671,Z3999,Z671,Z671⟩,Z1532,Z2340,Z3206⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4099,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1765,Z2470⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z2838⟩,⟨⟨Z548,Z3942,Z548,Z548⟩,(R Z1363 u28 28),Z2207,(R u57 Z2952 57)⟩,⟨⟨Z720,Z4018,Z720,Z720⟩,Z1553,Z2366,Z3260⟩⟩,⟨⟨⟨Z155,Z3620,Z155,Z155⟩,⟨(R Z933 u114 114),Z4127,(R Z933 u114 114),(R Z933 u114 114)⟩,(R u100 Z1851 100),(R u52 Z2554 52)⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R u85 Z1167 85),(R u100 Z2048 100),(R u52 Z2878 52)⟩,⟨⟨Z578,Z3962,Z578,Z578⟩,(R u92 Z1432 92),Z2236,(R u57 Z3014 57)⟩,⟨⟨Z769,Z4036,Z769,Z769⟩,Z1580,Z2382,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z258,Z3710,Z258,Z258⟩,⟨Z989,(R Z4146 u114 114),Z989,Z989⟩,(R u101 Z1894 101),(R u52 Z2648 52)⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,Z1217,(R u121 Z2093 121),(R u57 Z2917 57)⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,Z1501,(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨⟨Z788,Z4056,Z788,Z788⟩,Z1600,Z2409,Z3395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
