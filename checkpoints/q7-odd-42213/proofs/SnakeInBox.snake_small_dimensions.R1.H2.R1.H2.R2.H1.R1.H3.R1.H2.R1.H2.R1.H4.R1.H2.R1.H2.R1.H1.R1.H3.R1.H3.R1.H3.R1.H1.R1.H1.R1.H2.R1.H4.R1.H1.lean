import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2635110 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472885) (lf 66527500755017) (lf 16644243576)) (node (lf 14161207443) (lf 127008023044231) (lf 141303419363537) (lf 117659824472116)) (node (lf 7084274890716363292816) (lf 14295916691) (lf 141304358887647) (lf 126459138850916)) (node (lf 97318524493969) (lf 1826911) (lf 3227975) (lf 97318524493969))) (node (node (lf 10000343173) (lf 140200686117023) (lf 132506789388489) (lf 11275583518)) (node (lf 117110136348821) (lf 8560262138234951729288) (lf 1728691) (lf 136351656640566)) (node (lf 1368103) (lf 122610110882003) (lf 141304358904033) (lf 1368103)) (node (lf 1482805) (lf 140202833862863) (lf 3359079) (lf 1482805))) (node (node (lf 13356032135) (lf 1614019) (lf 132507057823949) (lf 15033720928)) (node (lf 118209782145171) (lf 15906480325) (lf 17114783959) (lf 15302418532)) (node (lf 15637749897) (lf 136904298930391) (lf 3252619) (lf 15637749897)) (node (lf 12282405017) (lf 1585320401457250336) (lf 3383707) (lf 12282405017))) (node (node (lf 918828892453707908) (lf 1630279) (lf 140203907735783) (lf 14362673238)) (node (lf 8191075032088930599054) (lf 62128917192781) (lf 9372081034554964132026) (lf 15772319828)) (node (lf 3288719399) (lf 16846151899) (lf 3244331) (lf 3288719399)) (node (lf 16711491737) (lf 13208364209916567142438) (lf 1335448) (lf 16711491737)))) (node (node (node (lf 1597573) (lf 1564735) (lf 66528037642313) (lf 10940022812)) (node (lf 1220629) (lf 1646665) (lf 9445818464107210014896) (lf 12080472116)) (node (lf 1351843) (lf 8043744303020015894674) (lf 9445881521099734106302) (lf 138553766936676)) (node (lf 132503030833321) (lf 53332690001999) (lf 3195211) (lf 132503030833321))) (node (node (lf 11074117765) (lf 105015642808479) (lf 128108474212521) (lf 117658348077086)) (node (lf 47832446984211) (lf 1695949) (lf 991317) (lf 116561118134336)) (node (lf 127005338443943) (lf 122609976533143) (lf 141304224751809) (lf 127005338443943)) (node (lf 846776247694688404) (lf 140202699612319) (lf 3285391) (lf 846776247694688404))) (node (node (lf 110511187370119) (lf 1613893) (lf 139104127590605) (lf 16107462768)) (node (lf 88520954929301) (lf 7449731143) (lf 16577650871) (lf 16644595832)) (node (lf 1532077) (lf 136903762043033) (lf 3514795) (lf 1532077)) (node (lf 12282306713) (lf 8634112179769926238370) (lf 10201726992) (lf 12282306713))) (node (node (lf 113810124972175) (lf 56630687948871) (lf 140203907735727) (lf 1376363)) (node (lf 53328528793629) (lf 123709085573321) (lf 139105067180221) (lf 123159664394326)) (node (lf 91277957943850287122137102) (lf 15101288661) (lf 3506485) (lf 91277957943850287122137102)) (node (lf 12819325083) (lf 131407143297191) (lf 12886147136) (lf 12819325083)))) (node (node (node (lf 1335443) (lf 69823350956087) (lf 128108608659625) (lf 13087506460)) (node (lf 117108257235091) (lf 12101532530700077023240) (lf 9445818463007429755056) (lf 138550545711156)) (node (lf 1351717) (lf 14295802005) (lf 9408965512754617893054) (lf 139653412798566)) (node (lf 132504104607889) (lf 53332689936415) (lf 3490135) (lf 132504104607889))) (node (node (lf 13221798021) (lf 7084410014100092207262) (lf 136904835670185) (lf 12080021539)) (node (lf 87421443301523) (lf 1794255) (lf 1024053) (lf 15772155968)) (node (lf 127005875298439) (lf 9076770979996205891734) (lf 141303419248833) (lf 127005875298439)) (node (lf 12282388647) (lf 140202699514015) (lf 3375481) (lf 12282388647))) (node (node (lf 110511187370117) (lf 125908377215173) (lf 9298240007368015970476) (lf 17046986878)) (node (lf 981886983952629915) (lf 14966972615) (lf 17249018073) (lf 117661166649416)) (node (lf 1053944579064430754) (lf 119311307448473) (lf 3211535) (lf 1053944579064430754)) (node (lf 12953493657) (lf 1062977070778040484) (lf 105562780467216) (lf 12953493657))) (node (node (lf 7674638247921714299016) (lf 127007486189767) (lf 131407143362735) (lf 16912810108)) (node (lf 53330676293661) (lf 132505178595473) (lf 2089087) (lf 136353804124246)) (node (lf 12819226791) (lf 15101239501) (lf 3522871) (lf 12819226791)) (node (lf 9224227824150620029082) (lf 9076843046387410583718) (lf 14228324436) (lf 9224227824150620029082)))) (node (node (node (lf 4630585349) (lf 140200686117051) (lf 136904835915977) (lf 131951865233436)) (node (lf 117108525703317) (lf 119311039013061) (lf 2056419) (lf 117659958689846)) (node (lf 125905424130181) (lf 188022797295638) (lf 141304359002305) (lf 139654083887216)) (node (lf 12148170899) (lf 123710025195735) (lf 3473761) (lf 12148170899))) (node (node (lf 13355786375) (lf 1441187619047604256) (lf 1958123) (lf 1597603)) (node (lf 118208171548823) (lf 14027432133) (lf 17114800375) (lf 13423370312)) (node (lf 92919941079177) (lf 119311441764553) (lf 3162371) (lf 92919941079177)) (node (lf 105015642742935) (lf 1843297) (lf 3539321) (lf 105015642742935))) (node (node (lf 110512261177481) (lf 125907840311429) (lf 62129856897103) (lf 1376323)) (node (lf 10537312397) (lf 16040714383) (lf 16980598971) (lf 136352864600136)) (node (lf 12684992677) (lf 136903761928345) (lf 3522845) (lf 12684992677)) (node (lf 16711590041) (lf 1892455) (lf 138548129792016) (lf 16711590041))) (node (node (lf 10134659219) (lf 127007083520135) (lf 1974385) (lf 12080144436)) (node (lf 106113677910169) (lf 132506252353737) (lf 1720444884026638398) (lf 131956428636256)) (node (lf 1450033) (lf 14295867549) (lf 3473729) (lf 1450033)) (node (lf 35738221912093) (lf 62129454243941) (lf 15436284006) (lf 35738221912093))))) (node (node (node (node (lf 1106053) (lf 139101174472877) (lf 66528037642341) (lf 16912679036)) (node (lf 12013756563) (lf 7896134315035445444742) (lf 141303419347153) (lf 123157382692916)) (node (lf 8265006124671624773784) (lf 14698602707) (lf 140204578824415) (lf 15772450916)) (node (lf 132503030849705) (lf 53332690034775) (lf 3375433) (lf 132503030849705))) (node (node (lf 11074084997) (lf 105015911309471) (lf 132506789388457) (lf 98966650126366)) (node (lf 117110136283269) (lf 8560262142083443769480) (lf 1126035161941164210) (lf 138550679928886)) (node (lf 56628540203047) (lf 122610110881991) (lf 141304358904001) (lf 56628540203047)) (node (lf 1387141674136010772) (lf 123710025097375) (lf 3424615) (lf 1387141674136010772))) (node (node (lf 1122313) (lf 1630403) (lf 132507057823917) (lf 15302156388)) (node (lf 118208171532423) (lf 1941709) (lf 17114783927) (lf 15436636262)) (node (lf 8560081976655523119240) (lf 123709622509721) (lf 3260675) (lf 8560081976655523119240)) (node (lf 16711606453) (lf 193520556703776) (lf 3441023) (lf 16711606453))) (node (node (lf 9961593097067841052678) (lf 47834058006599) (lf 132507192058063) (lf 15033761888)) (node (lf 8191210140627843072142) (lf 62128917192777) (lf 2072701) (lf 136353669906516)) (node (lf 4228259887) (lf 14967070875) (lf 3309867) (lf 4228259887)) (node (lf 864791196094234776) (lf 131407277777095) (lf 1376408) (lf 864791196094234776)))) (node (node (node (lf 1204359) (lf 35738356244535) (lf 132506789404901) (lf 11275567132)) (node (lf 29139004465171) (lf 57729796874311) (lf 8892402629997261095088) (lf 15772057652)) (node (lf 1368227) (lf 1744981) (lf 9445881521099733975230) (lf 139653278580836)) (node (lf 132504104607917) (lf 69825498701911) (lf 3293515) (lf 132504104607917))) (node (node (lf 13221601413) (lf 140200551833775) (lf 136905372803273) (lf 136350046027806)) (node (lf 47832447049751) (lf 1679555) (lf 991285) (lf 123158187999296)) (node (lf 127005875314855) (lf 9076798002144061571270) (lf 141304224686273) (lf 127005875314855)) (node (lf 1499191) (lf 140202699579599) (lf 3457393) (lf 1499191))) (node (node (lf 110512261111943) (lf 55531042054213) (lf 139104127590573) (lf 16643981347)) (node (lf 10268893333) (lf 14027448519) (lf 2039929) (lf 16913031292)) (node (lf 1925293) (lf 123709622493385) (lf 3547567) (lf 1925293)) (node (lf 16711606441) (lf 1876069) (lf 85771570872336) (lf 16711606441))) (node (node (lf 113810124955783) (lf 56630687883271) (lf 132507191861423) (lf 1925288)) (node (lf 53328528793617) (lf 132505178595529) (lf 17249050861) (lf 125358687682646)) (node (lf 11879702695) (lf 16980386011) (lf 3522869) (lf 11879702695)) (node (lf 16845889723) (lf 9076870068535266394310) (lf 1245251) (lf 16845889723)))) (node (node (node (lf 1597587) (lf 69823350956063) (lf 136905372803303) (lf 109961632350236)) (node (lf 117108525670547) (lf 12101532530700077006856) (lf 2056439) (lf 139650057355316)) (node (lf 10773348923200854310916) (lf 972894631594852500) (lf 141304359002361) (lf 16643981419)) (node (lf 8855301943827497320616) (lf 69825498701855) (lf 3318163) (lf 8855301943827497320616))) (node (node (lf 2617434119) (lf 9371810785588751548590) (lf 9150666052579048063144) (lf 12080930868)) (node (lf 118207768879251) (lf 1794243) (lf 827477) (lf 131954281152576)) (node (lf 6715398561535624495238) (lf 9076798002144061472918) (lf 9482770506746634698944) (lf 6715398561535624495238)) (node (lf 12282388631) (lf 9371954918371161194702) (lf 3424633) (lf 12282388631))) (node (node (lf 110512261111941) (lf 117111478853765) (lf 9298226494919463764140) (lf 12080971828)) (node (lf 981886983818403986) (lf 16040714439) (lf 1153058410315186392) (lf 125357748158536)) (node (lf 11879686309) (lf 136903762026649) (lf 3293455) (lf 11879686309)) (node (lf 16711688373) (lf 1044961022799544484) (lf 125353990062096) (lf 16711688373))) (node (node (lf 7674638256168252850316) (lf 113812943986823) (lf 8855513644349823500462) (lf 17047027838)) (node (lf 53330676293649) (lf 123709085556937) (lf 210015244632158) (lf 125359358771296)) (node (lf 16040452263) (lf 16980386005) (lf 3375425) (lf 16040452263)) (node (lf 1548349) (lf 9076870068535266164902) (lf 14362542166) (lf 1548349)))) (node (node (node (lf 2483134469) (lf 140200686117047) (lf 136904835915945) (lf 136349911810076)) (node (lf 117108257235077) (lf 8560262142083443769540) (lf 2056403) (lf 123157516910646)) (node (lf 125906229502117) (lf 188022327394326) (lf 141304358969585) (lf 138555109113976)) (node (lf 12550856883) (lf 123710025162959) (lf 3490145) (lf 12550856883))) (node (node (lf 13355835527) (lf 1441187618913386528) (lf 1925347) (lf 13423108168)) (node (lf 118207768879239) (lf 1712333) (lf 16712130791) (lf 14228676692)) (node (lf 11879653543) (lf 136903762043093) (lf 3187075) (lf 11879653543)) (node (lf 9076653868811560468630) (lf 193520556818512) (lf 3219847) (lf 9076653868811560468630))) (node (node (lf 110512261243017) (lf 125908377182341) (lf 62129856897071) (lf 1597608)) (node (lf 86441664369572614550765582) (lf 1712209) (lf 17114816731) (lf 123159530176596)) (node (lf 15906218149) (lf 1827035) (lf 3522847) (lf 15906218149)) (node (lf 12953395353) (lf 61029808136231) (lf 10470227996) (lf 12953395353))) (node (node (lf 12013707411) (lf 127008023109831) (lf 13577312605488242360368) (lf 13087703092)) (node (lf 106113677910161) (lf 132505178546321) (lf 1720444884026638398) (lf 136354475212896)) (node (lf 62126769446959) (lf 16980287645) (lf 3506497) (lf 62126769446959)) (node (lf 68723570810909) (lf 66527500755045) (lf 1245291) (lf 68723570810909))))) (node (node (node (node (lf 1204357) (lf 139100905971885) (lf 62129454227529) (lf 17046896766)) (node (lf 14161240211) (lf 8486430125394151096454) (lf 132507057660081) (lf 125356405981236)) (node (lf 303139) (lf 14430134419) (lf 140204578824383) (lf 131956697071716)) (node (lf 132504104607919) (lf 69825498701915) (lf 3424585) (lf 132504104607919))) (node (node (lf 13221568645) (lf 140200551866551) (lf 136904835899593) (lf 105563719991326)) (node (lf 6641530511650192507012) (lf 8560262142083443753096) (lf 1024121) (lf 13087801408)) (node (lf 56628540137479) (lf 119311441649815) (lf 141304224751857) (lf 56628540137479)) (node (lf 12685058213) (lf 140202699612375) (lf 3457383) (lf 12685058213))) (node (node (lf 1188959098322862084) (lf 1728707) (lf 139104396091565) (lf 15436374118)) (node (lf 118209782145159) (lf 1679501) (lf 16577781975) (lf 16107724912)) (node (lf 10994736881380318609442) (lf 136903762043081) (lf 3293443) (lf 10994736881380318609442)) (node (lf 12953510057) (lf 9445746397715736690848) (lf 3473791) (lf 12953510057))) (node (node (lf 9961593105863934074886) (lf 56630687899719) (lf 132507192058031) (lf 15302197348)) (node (lf 1318945) (lf 53331750363153) (lf 17249050875) (lf 138552693194836)) (node (lf 7449485359) (lf 14698569883) (lf 3522863) (lf 7449485359)) (node (lf 12819341499) (lf 128108608413863) (lf 12080840756) (lf 12819341499)))) (node (node (node (lf 1335431) (lf 35738356211759) (lf 136904835916005) (lf 98966515908636)) (node (lf 29139004465157) (lf 12101532530700077023300) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 1466531) (lf 117112149942421) (lf 9445881521099197104318) (lf 131956831289446)) (node (lf 132504104607913) (lf 53332690001951) (lf 3359063) (lf 132504104607913))) (node (node (lf 11074183301) (lf 140200551833759) (lf 136905372803241) (lf 1376291)) (node (lf 47832446984199) (lf 1794253) (lf 1024101) (lf 125357211287616)) (node (lf 127004935774343) (lf 8191327264458147414166) (lf 141303956250849) (lf 127004935774343)) (node (lf 170428463505446) (lf 122609976598687) (lf 3482023) (lf 170428463505446))) (node (node (lf 92918464454789) (lf 117111747322053) (lf 130307497500845) (lf 16644333688)) (node (lf 10805780631) (lf 14966989007) (lf 25233924200) (lf 17047249022)) (node (lf 1532079) (lf 136904298930389) (lf 3383707) (lf 1532079)) (node (lf 16711606425) (lf 128108474425541) (lf 86871082516496) (lf 16711606425))) (node (node (lf 113811198828687) (lf 98531217785703672605851654) (lf 140203773452495) (lf 16107503728)) (node (lf 53330676293663) (lf 114912858284177) (lf 16980484285) (lf 126458199326806)) (node (lf 12819243183) (lf 16980336853) (lf 3359031) (lf 12819243183)) (node (lf 12550824091) (lf 9076870068535266394278) (lf 1597592) (lf 12550824091)))) (node (node (node (lf 873787397950718084) (lf 69823216672799) (lf 132506789404873) (lf 116558702215196)) (node (lf 117110136283283) (lf 114912455614661) (lf 2023651) (lf 13087719478)) (node (lf 125905692598437) (lf 1761367) (lf 141304359002353) (lf 16644923512)) (node (lf 12282405043) (lf 69825364418639) (lf 3375457) (lf 12282405043))) (node (node (lf 10134560903) (lf 1581121) (lf 909419) (lf 12215148598)) (node (lf 87421443301511) (lf 1053962173398220994) (lf 827445) (lf 136352327729216)) (node (lf 97318121824421) (lf 9076798001593970114710) (lf 9482770504547611443392) (lf 97318121824421)) (node (lf 12819292327) (lf 8265145767599913156766) (lf 3449251) (lf 12819292327))) (node (node (lf 92919001391241) (lf 125907571875973) (lf 1957999) (lf 12215189558)) (node (lf 1286173) (lf 13893165199) (lf 17114833147) (lf 126457259802696)) (node (lf 12685025453) (lf 136904298930377) (lf 3178773) (lf 12685025453)) (node (lf 12148088985) (lf 1062975421309026468) (lf 126453501706256) (lf 12148088985))) (node (node (lf 7674638256168252850312) (lf 127008023060679) (lf 9372026984762365821102) (lf 100067638165556)) (node (lf 88521357631641) (lf 132505178579145) (lf 210015244632126) (lf 126458870415456)) (node (lf 16040583343) (lf 15101239453) (lf 3408193) (lf 16040583343)) (node (lf 35738222026781) (lf 9076870067985174806694) (lf 15033630816) (lf 35738222026781)))) (node (node (node (lf 4630683653) (lf 106115691307167) (lf 128108608430249) (lf 139648446742556)) (node (lf 117110136316053) (lf 7969930299079227113608) (lf 2056371) (lf 125356540198966)) (node (lf 125906229436549) (lf 1540282755446259734) (lf 141304358969569) (lf 139654620758136)) (node (lf 12282388627) (lf 140202833862871) (lf 3514795) (lf 12282388627))) (node (node (lf 11208417415) (lf 9445602264933595480224) (lf 2056427) (lf 14228414548)) (node (lf 118209782161559) (lf 15906513101) (lf 16712130775) (lf 14362894422)) (node (lf 11879653541) (lf 119311441764505) (lf 3195139) (lf 11879653541)) (node (lf 12953510069) (lf 1585320401457250336) (lf 3416479) (lf 12953510069))) (node (node (lf 6198790635083801870468) (lf 7822338331541218279556) (lf 69826572574799) (lf 13423149128)) (node (lf 105014166282391) (lf 53331750412361) (lf 17114816699) (lf 125358553464916)) (node (lf 12684992653) (lf 1794259) (lf 3227941) (lf 12684992653)) (node (lf 16711688361) (lf 1612349146718330950) (lf 10604445726) (lf 16711688361))) (node (node (lf 14161191059) (lf 118211393151111) (lf 13577312604388730732592) (lf 109963242962996)) (node (lf 123708011454623) (lf 14430150867) (lf 141304358985967) (lf 138553498501216)) (node (lf 62126769446957) (lf 1135030266031145164) (lf 3522881) (lf 62126769446957)) (node (lf 139101174472891) (lf 66528037642343) (lf 1925272) (lf 139101174472891))))) (node (node (node (node (lf 1335429) (lf 9298023808194401632412) (lf 66527500738633) (lf 86871887822876)) (node (lf 7748434236364146507923) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 126455917625396)) (node (lf 319523) (lf 14698569875) (lf 9445881521099734106334) (lf 136354743648356)) (node (lf 132503030849681) (lf 53332690034719) (lf 3490121) (lf 132503030849681))) (node (node (lf 10000375941) (lf 140200551866527) (lf 136904835899561) (lf 13087522846)) (node (lf 1237015) (lf 12175328519692063703106) (lf 991333) (lf 109964048269376)) (node (lf 10847144907794593103878) (lf 118211661586583) (lf 141304224751841) (lf 10847144907794593103878)) (node (lf 12148056213) (lf 122610245099679) (lf 3244399) (lf 12148056213))) (node (node (lf 110510650499207) (lf 1859779) (lf 132507057627309) (lf 1925283)) (node (lf 6715326495144419672198) (lf 6375989319) (lf 16577781943) (lf 16643981379)) (node (lf 1433773) (lf 119311441666201) (lf 3449251) (lf 1433773)) (node (lf 16711688375) (lf 15504023779) (lf 3539327) (lf 16711688375))) (node (node (lf 96217938927759) (lf 47833655336967) (lf 140203907735759) (lf 15436415078)) (node (lf 35736342749213) (lf 62128917192721) (lf 16980599021) (lf 139652204838996)) (node (lf 7449468967) (lf 16846119067) (lf 3391797) (lf 7449468967)) (node (lf 16845873339) (lf 127008828350631) (lf 12215058486) (lf 16845873339)))) (node (node (node (lf 1597575) (lf 35738356211743) (lf 128108608659657) (lf 105563585773596)) (node (lf 10182981046450943836164) (lf 12101532526851584983048) (lf 9445818464106941382832) (lf 136351522422836)) (node (lf 1859747) (lf 14564368581) (lf 9445881518900173848766) (lf 136354877866086)) (node (lf 132503030800529) (lf 69825498701903) (lf 3424599) (lf 132503030800529))) (node (node (lf 13221666949) (lf 140200551768223) (lf 132506789159081) (lf 1376419)) (node (lf 10256777031044682629126) (lf 1695939) (lf 1024085) (lf 126456722931776)) (node (lf 127005875364007) (lf 9076798002144061571222) (lf 141303956250817) (lf 127005875364007)) (node (lf 170428463505430) (lf 140202699579551) (lf 3252619) (lf 170428463505430))) (node (node (lf 110510650499205) (lf 125907840344261) (lf 8855504637150434525356) (lf 16912769148)) (node (lf 7969714099905612644488) (lf 16040730831) (lf 17249018089) (lf 116561655005256)) (node (lf 1925295) (lf 136903762026697) (lf 3211529) (lf 1925295)) (node (lf 12953493673) (lf 1062977070778040516) (lf 11275468816) (lf 12953493673))) (node (node (lf 7674566190327676371080) (lf 118211393167559) (lf 140203773452463) (lf 16644374648)) (node (lf 53328528777233) (lf 132506252353743) (lf 1153060609606910140) (lf 15772336214)) (node (lf 16040468655) (lf 14698586269) (lf 3506487) (lf 16040468655)) (node (lf 16845856923) (lf 8781695141208057757862) (lf 13423018056) (lf 16845856923)))) (node (node (node (lf 1409359877) (lf 106115691405471) (lf 132506789404841) (lf 125354795368476)) (node (lf 99516339658901) (lf 114912455614601) (lf 2023635) (lf 116560447045686)) (node (lf 125906229469349) (lf 188022797295686) (lf 141304359002337) (lf 136355548954736)) (node (lf 12550840499) (lf 69825364418591) (lf 3440993) (lf 12550840499))) (node (node (lf 11208302727) (lf 1441187619047702560) (lf 1941739) (lf 12886237248)) (node (lf 100615985504407) (lf 7315497029) (lf 696373) (lf 139650862661696)) (node (lf 11342766245) (lf 123709622509781) (lf 9482761497348356702400) (lf 11342766245)) (node (lf 12282290327) (lf 9371954918371161129118) (lf 3506553) (lf 12282290327))) (node (node (lf 110511187435657) (lf 125908377247941) (lf 69826572574823) (lf 12886278208)) (node (lf 10478020867438799912972) (lf 16040845519) (lf 16980599003) (lf 131954818023496)) (node (lf 11879686285) (lf 136904298930329) (lf 3277079) (lf 11879686285)) (node (lf 16711590057) (lf 1062977070777794724) (lf 136349106503696) (lf 16711590057))) (node (node (lf 1543675923) (lf 118210990497927) (lf 9372022478413690945710) (lf 105565196386356)) (node (lf 88521357598865) (lf 114912724066449) (lf 210015244501054) (lf 15772418144)) (node (lf 16040452239) (lf 16980287693) (lf 3440961) (lf 16040452239)) (node (lf 35738221977629) (lf 1908841) (lf 15302066276) (lf 35738221977629)))) (node (node (node (lf 9463472261) (lf 140200686117039) (lf 136905372803301) (lf 10940039198)) (node (lf 117108525670533) (lf 8560226109437932765320) (lf 1859795) (lf 131953610063926)) (node (lf 6641602578041397330052) (lf 1540282755446259734) (lf 141304358969537) (lf 139654889193596)) (node (lf 6863008549520194945170) (lf 123710025162911) (lf 3539297) (lf 6863008549520194945170))) (node (node (lf 13355901063) (lf 581699) (lf 139104396091621) (lf 14362632278)) (node (lf 100615985488019) (lf 1679557) (lf 17114783975) (lf 15033983072)) (node (lf 11342749833) (lf 123709622509769) (lf 3227907) (lf 11342749833)) (node (lf 12282405033) (lf 193520556818464) (lf 3359103) (lf 12282405033))) (node (node (lf 95117487743109) (lf 8412634141899923931268) (lf 110620845065368920025317422) (lf 14228455508)) (node (lf 7010483411371519295630) (lf 53331750395977) (lf 16846119099) (lf 126458065109076)) (node (lf 15906349229) (lf 2056411) (lf 3227943) (lf 15906349229)) (node (lf 16711688345) (lf 1612349146718330918) (lf 1245219) (lf 16711688345))) (node (node (lf 12013723795) (lf 127007486173319) (lf 141303419363565) (lf 116560312827956)) (node (lf 88521223381137) (lf 14698586323) (lf 141304358953199) (lf 139653010145376)) (node (lf 62126769446929) (lf 1135030266031079580) (lf 3547567) (lf 62126769446929)) (node (lf 139100906021045) (lf 62129454243913) (lf 16107372656) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c86073820f046d 0x542391c265062d 0x5210cc219043e 0xcaa10fc04900a2) (w 0x1632392c4c10756 0x17042b647278b82 0x1cae22b84f48e53 0x1cb624b849b0a0d)) (q (w 0x163c2a385c309ed 0x1cbe05581ae8a8f 0x2e4398c4c1065d 0x1cd62e085be8e67) (w 0x2c605880b50029 0xe5c39bc5470631 0x125c19947398156 0xe6c137832d865a))) (q (q (w 0x1cee12983128667 0x78432b473d8146 0x10fc342473f8d6a 0x1aaa3a0c68d0d22) (w 0x195a355c5290a4e 0x5423a1c1d503a2 0x1b3a10bc217043a 0x1b8a10ec35306b2)) (q (w 0x87610e86d906a2 0x18042f7834f0be1 0x77c39f421d843a 0x1b3c0ed866e8d9f) (w 0x17042ca473f8e7e 0xf043a3c5bf0e8b 0x7540ec866e8e93 0x1d3628984d28e97)))) (q (q (q (w 0xf3a3a7c5950781 0xd443544751887e 0x10a41e747538d4e 0x1d5e3a2858c8eab) (w 0x15ec2cdc59d0b35 0x1d6e13a83308eb3 0x178c2f481dd0c01 0x73c2f4475d8e7e)) (q (w 0x1a3a3afc7430bc6 0x1d2e3a5865303c2 0xcb23b0c4d509dd 0x84427b476384ee) (w 0x1d9e2e085728ecb 0x18523b4c7290ae5 0x194a30ac60d013a 0x194a3b5c65f013a))) (q (q (w 0x1d0e3a1867703b6 0x1db6349809d0dcd 0xa9c2b185930b15 0x25400a476f828a) (w 0x1dce13b80148ee3 0x1cca3bac0f901c5 0x26433f4733875e 0xad204bc615012e)) (q (w 0x19d230ac36f06f2 0x19523bbc6530392 0x1ddc0ea81c18382 0xa8415c82a28eef) (w 0x159e2de85668ef3 0x16f632686c90029 0x1b2632e81e10db1 0x1dee1a383590de1))))) (q (q (q (q (w 0x1dec36c83490da1 0x17fc20185f68da3 0x1df611281508ef7 0x1dca2dfc7670b7d) (w 0x16d42d947678486 0x16823b9c5770b67 0x78433945a18b82 0x158e2b181448b83)) (q (w 0x1dfe1ad82bf0569 0x16542a6858d0631 0x187c31380148a9b 0x2e405d80b30b1b) (w 0x1af405886288c3f 0x8da058c61f0c7e 0x28c3b8461f8ed2 0xa9401181a88c4f))) (q (q (w 0x9341bb82bb040e 0xbfc18082b5002a 0xd7c25142078942 0x93400a82b50332) (w 0x189c103831304a6 0x93415d82a4840f 0xbfc18082b5043e 0x114c2458532843f)) (q (w 0xd6c1b6835f0a22 0x9341288295056a 0x87e121821f0626 0xa5604d80910029) (w 0x33a10fc243043e 0x96c18944a180ae 0xa543bf83128c4f 0x128a14ac2fd065e)))) (q (q (q (w 0xa54059819f09ca 0x8440d6429585fa 0x18a62b9823689cb 0x187e108861f0359) (w 0xeca3b8c4b10c05 0x38c06f82d106c6 0x42c138821e81bf 0x87e1f483e50082)) (q (w 0x128a1b1c25107a5 0x72c2f143b389be 0x53430a82068eff 0x1792103c133028e) (w 0x3c430f47818962 0x17a430281f70f07 0x1e0430185290a26 0x81a3c2c5e50242))) (q (q (w 0x42c0e981d70386 0x1dfc2f34207869e 0xd3c26987850f0f 0x9c430a85db040e) (w 0xf9402084bb0486 0x1812103c5fd07ce 0x14a428985e90f06 0x1dfc2f384d30ee2)) (q (w 0x14a430146158242 0x18540fb81fb0bd2 0x17941f284bb09a6 0xdec3b885e483f7) (w 0xc5a0fdc1fb0bb6 0x15262b785490b22 0x1646108838b035a 0x170c2c7c5b50b1d)))))) (q (q (q (q (q (w 0x1e0e0eb85e28c2b 0x16d42c241fb83f6 0x1e1614885970b0b 0x1e2609085910f0d) (w 0x180c09981d70f01 0x143c26a81b502e2 0x12ec3c486050a0e 0x135428347818216)) (q (w 0x13443c0875c8f13 0x56c22847818996 0x5423c5c3cf07a6 0x15b2102c1ff040a) (w 0x96c3c5456d8e8a 0xa0c16887808e8b 0x81c0fd833b0be6 0xfa402082610486))) (q (q (w 0x81e1c5831683f7 0xf423c0c449079d 0x7a4119478d8892 0x160a119c0e301c2) (w 0x664043478f8e52 0x1e460cd84a2810f 0x128a3c1c7830bc9 0x12dc2f8479389ae)) (q (w 0x17c425b87828f2b 0x1d6411b41fb83f6 0xb8c1e14783877e 0xb2c22382b48f2f) (w 0x111e121848f0912 0x134a3ccc757077d 0x134a191c50f0646 0x12c433f479b8676)))) (q (q (q (w 0x5ac09d81328f3b 0x5ae26e81508277 0x22c3c59d0b0d 0x198229fc5410a7e) (w 0xc0c1d945418b22 0x1646018811e8767 0x5422b8c54b0ae1 0x152c2b5459d8252)) (q (w 0x5162b081448a97 0x16642b0c5ad0b55 0x16ae0eb86708ad7 0x67a3cfc4b70ca5) (w 0x112c1e840838106 0x14ec29c80008f43 0x12dc2d586908a73 0x5ae21e816a8a77))) (q (q (w 0x16ae1c58799040d 0x4ea3ccc4d50a11 0x75c339413b8216 0x1e9612d83d28f47) (w 0x1a8a3d3c22d0a21 0x1d5c1e047a98962 0x12c43384757863a 0x19841c586728f57)) (q (w 0x1ebe0e586708f5b 0x1d2a3d8c7590785 0x1ed60fd87b38996 0xf3a3dbc1cd03f5) (w 0x1646224878d0b22 0x1408f825d07a5 0xad426b84a3033e 0xc0c15a478d8b22))))) (q (q (q (q (w 0xa322c8c5910f1a 0xb8c27284050f1e 0x19b433986650496 0x197c36486550cae) (w 0x5340a782950b22 0x14942898133028e 0x9ec26981e103be 0x132c08581210692)) (q (w 0x10412182610976 0x6840fd83e707ca 0x1952125c7b70f6a 0x15403a42958a82) (w 0xf9e0f081fa80ab 0x1edc1308121052a 0x85439c45418496 0x1aa625b86a88b23))) (q (q (w 0x7ec26585410d9d 0x144c1f386728a83 0xf9c3c485c087cf 0x92c14182d10a82) (w 0xfa402082430976 0x98414a424b83f6 0x134c0f085130ce6 0x9d41f284bb06b2)) (q (w 0x4840fd87b70496 0x53c0b8821f0d52 0x77c09d8133028e 0x92c1ac84d303c2) (w 0xf9402084bb0216 0x1edc3da81fb0772 0x7ec0f086708277 0xa0a09dc4b10276)))) (q (q (q (w 0xbf4197414f86b2 0x7bc0f684a283f7 0x4ee09d87b483df 0x4ca02ac18f00a9) (w 0x53c269421f83c2 0x90c191850f05a2 0x5c40e6821e829f 0x10408585c1029e)) (q (w 0xa0c1aa8662829f 0xc8c28782d109a6 0x42c0998171043f 0x1a0a125c0410486) (w 0x12bc3ce42958962 0x180c2698295069a 0xd54269432389aa 0xc8c28382d10506))) (q (q (w 0xf9409d824b03ae 0x10412183e90976 0x1b6a191c13b0bea 0xd043418355896e) (w 0x75c191879b09a6 0xfa41f284bb0496 0x6d410f424b8276 0x90c25d824b0256)) (q (w 0x4ec1f483e50082 0x92e25d84d2843f 0xfa40a7821f0c09 0xf420a7c4bb07ca) (w 0x1c7a10fc3d30582 0x4ec37f85270962 0x1e8c3494323829e 0xbf418943238646))))))) (q (q (q (q (q (q (w 0x14740eb866287cf 0xa5409d814f0646 0xc8c28e85130dfa 0x1d20a7c13b029e) (w 0x115c279406780ce 0xc8e2da85c2852b 0xfc227dc61509f5 0x150625d840d078e)) (q (w 0xcc22dac39b0655 0x13240608615860a 0x1b2616984748d53 0x168a367c3c707d9) (w 0x16b42d243238646 0xbbc1cd83c48b47 0x16b619b81fa8b4b 0x5c40dc803d0265))) (q (q (w 0x1c7e21f84ee8373 0xbf439cc09d0625 0x8ae115877c8f1b 0x1cc22dfc5bf09f1) (w 0x79c251477d873a 0x15f62bf857c8f1f 0xf3a3cec16b0a11 0x5423d1c441049e)) (q (w 0xfaa3dac20303fa 0x15fc2ad47b7878e 0x544113850a8ab7 0x124c28747b982d6) (w 0x42c0dc450d8a1a 0x67e086819e8373 0x11da21ec43d09c1 0x90c14344778872)))) (q (q (q (w 0x11ce21c8472850f 0xf22142c2430509 0x90c14143c9848e 0xc2612283088507) (w 0x97a12ec24104b9 0xcfc199425f8482 0x4ce08581328667 0x113a23ac43908e9)) (q (w 0x10dc228444f886e 0x10de21b845288a3 0x1e6a08fc109023d 0x7b40414453897a) (w 0x7b619e878c8107 0x49a21cc4390d91 0x8fc1364107820e 0x8fe21a845e824f))) (q (q (w 0x111a082c1050225 0x151400041138296 0x9b629e80008297 0x5a2000c5430001) (w 0x162415341698aca 0xa9e2c582a6888f 0x5a222fc57f0ab1 0x16ec13641698afe)) (q (w 0x111e2dd844684db 0x157a270c5af0ab9 0x16bc2c0450f8b5e 0x62d480008a7b) (w 0x52a2a1c5930aa5 0x164c153414b8b26 0xabe1578014854f 0x52122c2450029))))) (q (q (q (q (w 0x90c00a42418482 0x91e12380148487 0x52155c2ab0029 0x196c00a42b38566) (w 0x154e36080148a8b 0x522acc6b90029 0x1a9400a455d8d76 0x159636580148abf)) (q (w 0x522bfc6cd0029 0x1af400a45818d8a 0x162e34a80148b13 0x522c9c6c30029) (w 0x1afc00a45a98bda 0x16ee33d80148b5f 0xad200ac6110029 0x18e415a40138026))) (q (q (w 0x2600482b48bdb 0x17b2007c00f0569 0x43c1e442b58c8e 0x20e08680828793) (w 0x1512086c10f048d 0x190c2a942478c5e 0x154e31d85588a8b 0x157a2acc63d0ab9)) (q (w 0x193c2b2455d8c6e 0x1596328857e8abf 0x16222bfc6490b01 0x18d42c545818c7e) (w 0x162e32285928b13 0x16ba2c9c5e10b51 0x18cc2dd45a98c82 0x5630480148b5f)))) (q (q (q (w 0xbe421082510549 0x3c00985bc8b77 0x1cba2f6c7150012 0x131c1f84611841e) (w 0x6ba31dc12b0c73 0x8da31ec5c70ae2 0x26c123463f8ee6 0x10bc15146418122)) (q (w 0x994343464385f2 0x118424446458cfa 0x5d41184647882e 0x192626a87890a16) (w 0x194634684570d0d 0x196e34684030d09 0x19ee20184090da5 0x1a561fd84030e19))) (q (q (w 0x1a9625284a70e11 0x1ae625384ab0d09 0x142a35dc3390625 0xe1427b46bd89aa) (w 0x1b0624d83308d7f 0xefa361c747077d 0xebc35e46c5870a 0xe4c27c46c98982)) (q (w 0x9cc14e46cb842a 0x1e3613787248d9b 0x1e6e1bb836d0bd9 0x1eee1d683a70bd9) (w 0x15723dec45707b9 0x1efe004800f0026 0x1d8a3e0c2e10785 0x1cd427b40c38186)))))) (q (q (q (q (q (w 0x1f0e1d6832c8ec7 0x1f1626282750655 0x1af23e3c5150f11 0x19406d47c9845a) (w 0x36e222821680cb 0x90210bc27507d5 0x3c2a247cb8062 0x1d6a3e6c0090026)) (q (w 0x1f2a3e7c2fd0672 0x1dcc26647cb8212 0x1ac43df47738476 0x1efe22287608d63) (w 0x17662e5837b0bb1 0x12423e8c0130485 0xfb206dc23d01b6 0x160211ec465025e))) (q (q (w 0x1bbc0098009001e 0x1f4e2be82368ddf 0x8e23c2c7850785 0x1ca40d747d58b7e) (w 0x61410c879c8faf 0x36a3cec5230316 0x14ac0c882fb01f6 0xce417e87c481b7)) (q (w 0x64622a84f281f7 0x1f1620a82750545 0x1f6617582f50bd9 0x1f6e18982bf04bd) (w 0x13da3eec4d909dd 0x111427747df8d86 0x1f2a277c151040a 0x2412f47e1801e)))) (q (q (q (w 0xa9a3f1c313057e 0xefa1c2c38f070a 0x144c3b047598eb2 0x62c0c281508fcb) (w 0x9bc13b87d0830b 0x1f463eb85728317 0x1cf23f3c0950485 0x8443eb47e985fa)) (q (w 0xfac0b981328fd7 0xb34151413387e2 0xf2621d83c88fdb 0x9615180250535) (w 0x11ca21dc0950625 0xb0c3f247ef82ea 0x1fce1af843c8fe3 0x13ca3fac3050489))) (q (q (w 0x134a3a3c3bf0e8e 0x6a228dc4b90a36 0xb3c23a47f78622 0xa3416383c08ff3) (w 0xe9419542c785ba 0x118420a83ea8ff7 0x53e0a783ec8ffb 0x1ffe25c84f107d6)) (q (w 0xf8e1f182d30509 0xc4a400c59b0b6d 0x182401c25106a2 0x7e0398075003e) (w 0x19920c8c1910915 0xb541434805896a 0x199425a8652900f 0xb1406c80609013))))) (q (q (q (q (w 0x1bc03a8157004e 0x1862538664804f 0x197a06cc4a50ce1 0x129433741578952) (w 0x202e2618798858b 0x1e72406c4a90cdd 0x141a3cec4bf08c2 0xb1433843e387c6)) (q (w 0x20461bd860a901f 0xf022a6c54d077d 0x1c9c39148139002 0x11f6173847c902b) (w 0x197a40bc0490489 0xb441424819896e 0x207622b84f89037 0x15ae23d856b0785))) (q (q (w 0x207e32e84010ccd 0x194a410c3fd0cd9 0x46c1e848238956 0x102433648258886) (w 0xfac09d83ec904f 0x1c8c22b84fa8277 0x3b41c683c089f7 0x20ae13082069053)) (q (w 0xf3a416c3c707a1 0xc62417c40d078e 0xbf41984831814e 0x28c04a82469067) (w 0x20de16d848c906b 0x4ea41cc2650639 0x20ee25d840d078e 0x142a41ec4b90d79)))) (q (q (q (w 0x314419451f8a3e 0x21061c1854c907f 0x1962421c3c70945 0x8442a3484583c2) (w 0x21142f548478716 0x2126234850c908b 0xfaa425c1d50cb1 0x12fc236884d84e2)) (q (w 0x12fc2308506909f 0x12ac425867890a3 0xbf419e87328cf3 0x85e26282168e67) (w 0xe8623383a10a19 0xcc2147c043051d 0x56c08f484b898a 0x1d6e262875a90a7))) (q (q (w 0x143242ac2510625 0x17aa42bc4670762 0x211436345eb8cf2 0xb4419845eb8bd6) (w 0xcec1974679865e 0x3dc2504845897a 0x146e215851a8943 0xc4a41ec5131079)) (q (w 0x9ec3924859857e 0x1f463e8823690b7 0x1cba42ec0ed077d 0x134a2a4c20f0a92) (w 0x92a42fc4bb0826 0x844395424b881a 0xcac01f832e90c3 0x9f613e832c90c7)))))))) (q (q (q (q (q (q (q (w 0x219610780ed0471 0x12f417e833b10c5 0xb34181800e90cf 0xa8c3bc8331065a) (w 0xdc01e84bd068a 0xd0429684d290d3 0x10fc1e8486b897a 0x21be12e83d290db)) (q (w 0x47a438c03d0661 0x1fbc2854873889a 0x21d625c87ef8a0e 0x1aea43bc38b0ec9) (w 0x133235dc25105fa 0xe7c06148798b62 0xe7e0c684908187 0x9f23eec43f0fb9))) (q (q (w 0xc0442a427d8176 0x21f61e383d290f7 0x21fe16682cf0a19 0x1142440c211035d) (w 0xc143ad488382be 0x4cc43483f0910b 0x21a620c8275097a 0x6ba443c21109e9)) (q (w 0x1d2427c4889814e 0x21a61e388689117 0x1222446c2eb091d 0xa6a447c491059e) (w 0x9bc175842104a2 0x11ae23584889123 0xa72449c0f1046d 0x2ec1968049059a)))) (q (q (q (w 0x225e233848e912b 0xcaa313c09b0c4d 0x21fc2464899850a 0x7dc078862890ff) (w 0x226e181832e8c53 0xf3a44ec49f079d 0x127c429c3d310a6 0x21ee048887a913f)) (q (w 0xa92450c4c90375 0x13240fd48a380b6 0x1e9e26187a683f7 0x1562027c04f0539) (w 0x1b8400780090026 0xcbc14087f48dc3 0xfaa3fac4c5065a 0x13143e748a5897e))) (q (q (w 0x1e4626387908f9f 0x229e23084bf07e5 0x47a1a6c34d09a5 0xf3c0ac88a98062) (w 0x18ea455c3d102b3 0x102426648ad878e 0x3c0098592915f 0x21a458c5fd0012)) (q (w 0x34a459c301012a 0xbcc00741e983d2 0x102438648b585d2 0x8ac405470d8802) (w 0x130418187fa9017 0x7a60f480e08ff7 0x11ca456c4111159 0xc62239c17705b2))))) (q (q (q (q (w 0x78431648b78716 0x1cae2e3872a9173 0xefa3c2c2e30f09 0xd4c39c48bb8726) (w 0x1fa619c87e8917b 0x1b3a45fc0e7046d 0x14f42d346cf825e 0x18b60ea862c8a7b)) (q (w 0x1e62460c11b0f41 0x177a3ccc461097e 0x3cc1e1462d8c5a 0xb0412e48c385ce) (w 0x231e1c584f2918b 0xa0a172c2e50785 0x119c44648c985a6 0x232e15e83ce911b))) (q (q (w 0x22da466c30f105d 0x6040334847908e 0x60626386ce80cf 0x192a367c2db0781) (w 0x22e42ef464b8956 0x221605988848bbf 0x192a45cc03104b9 0x177e31686310bbe)) (q (w 0x30a316c2fd1089 0x14543cc40c3867e 0x192e1a8887a8c63 0x16ea3ccc3471109) (w 0x12ec09d45bb8696 0x147e25c851e8277 0x20fa422c4bb1085 0xce4448483f8992)))) (q (q (q (w 0xfe61fc87bc90f7 0xfbe1f7849507e5 0xfce2e983fb0ba9 0x1f822e9c0790c29) (w 0x145c3c445d58026 0x185615f88b88a2f 0x130c3e447bd87a2 0xf7e0b283de8f93)) (q (w 0x128a381c7030f99 0x1f9a3e6c4d50986 0x12b438347e18146 0x1c1420386d68fcf) (w 0x13f4251467b8cf6 0x129437e44ff89fe 0x173407786068dfb 0x3a407585ca910b))) (q (q (w 0x144c3c44885910a 0xa563a482949123 0x6bc0d68033015d 0xd401c832c8067) (w 0x13e129804e815f 0x22e625e852509a5 0x229cc5df0a71 0x177c13640018bbe)) (q (w 0x14fe2ef853e84db 0x158a0a5c5df0295 0x177c0a245638bbe 0x177e2ef876e828b) (w 0x1dbe0bc82db0921 0x1bc2467c093048d 0x17ca468c601067a 0x2346468833b06a6)))))) (q (q (q (q (q (w 0x234e109839309ed 0x1c1a46ac4b10e35 0x1f4c2e348d7896a 0x1f4e076821311a6) (w 0x234e0ad81530915 0x1c42448c4b91121 0x16a2388c4b90976 0x1bdc0098009001e)) (q (w 0x1bde11a875e8b53 0x17da46cc4a90be1 0x1cbc2ee48db894e 0x82410d82210bce) (w 0x237615d829c8e5f 0x237e12688590042 0x34a2cec10b0b39 0x7ea069c08506ca))) (q (q (w 0x98c18b41fb817a 0xa041f84395872a 0x238e262812d11c3 0x83c0d787690e41) (w 0x239620583ec8ed3 0xa32345c4ab0d15 0x12fc28448e784ca 0xf4445483ce91d3)) (q (w 0x23ae05483189153 0x8e4476c7630ae5 0x16e42b881ac91df 0xd1c02b82a291e3) (w 0x9ac056831a91e7 0x21c6020887091eb 0x19aa22dc45b0bbd 0x1c8a47bc5fd03c2)))) (q (q (q (w 0xe2c46385c30b1e 0xc4c04c837e918f 0x1d663ac823a91f3 0xf0a47dc03b0509) (w 0x1d8c2d842df85be 0x82411b4763899a 0x19ac0ea85fc91fb 0x17f647b87150d16)) (q (w 0x155a31fc63f0999 0x91a000c0330002 0x7dc0d14033823a 0x19ae37b85e48aaf) (w 0x229a345c13107e1 0x10841eb4715882a 0x2a418d48a7887e 0xf1c23088e48153))) (q (q (w 0x102c1e7431b897e 0x23de225811e91cb 0x1a34472c3c711c9 0x23fe34286870e82) (w 0x54210cc5fd0431 0x17f43a241518bfa 0x1e2e2fe878a8e8b 0x1ed2115c5fd0455)) (q (w 0x17f410247b58bfa 0x1ee62fe87b8840b 0x3a004c5fd0011 0x17f4009400f8bfa) (w 0x36e2fe80da8027 0x1f8a277c5fd09dd 0x17f40c247e38bfa 0x1e762fe879c830b))))) (q (q (q (q (w 0x202a0c5c5fd0315 0x17f4434480b8bfa 0x22d62fe88b490d3 0x16722eac5fd0ba9) (w 0x242d7459d8bfa 0x240610685628bfb 0x240e00480130b11 0x17f2482c0130abd)) (q (w 0x91a2fec013001e 0x2122483c0090026 0x7a40714849845e 0x21f2035c0b500d6) (w 0x3c48240b58822 0x10fc1eb41e98012 0x11cc071487d8846 0x241628a866c88e7))) (q (q (w 0x3d607a80f70b95 0x3d430380ff0b99 0x60c0c4815081eb 0x8a4111815081ff) (w 0x8a633585e88447 0x19ae1d483b10d61 0x24009800f0029 0x241e00789069213)) (q (w 0x542481c00f1205 0x191418b490b83e2 0x191608a87a0862f 0xb92232c46507d9) (w 0x108c1e842e581e6 0xafc12e47a1887e 0x231e22b88c6921b 0xf4c1e8802f1189)))) (q (q (q (w 0x147e110851e918b 0x134a487c17b0471 0xf5a28ec4b90a3a 0x1e82488c441049e) (w 0x89c07f47a1878e 0xa9416582869227 0x11541f749158542 0x246624a83d2922f)) (q (w 0x245a42ec38d10b9 0xb9c23d491784c2 0x11f60bf847c88f7 0x2072480c20b1201) (w 0x112c3b0491b8426 0x15b62b683ba923b 0x8ca48fc3570789 0x8ce23882d705b2))) (q (q (w 0x5d40bb80df0a81 0x1af206fc47502e6 0x5de26a850905ae 0x4ca06fc23301bd) (w 0x24743dc45099192 0x8be35e822f040a 0x19a35ec4450431 0x3f4310405980b2)) (q (w 0xf3c47b83d280cf 0x18c435e848881fb 0xf4a35ec79d08c2 0xfc212ac255023a) (w 0x1154244403d807a 0x175417584908f3b 0xf3c26b8185049e 0x1c7c3ee849907a2))))))) (q (q (q (q (q (q (w 0x11bc1f645d5887e 0x1e8608b87a08f73 0x1792464c1db0bc1 0x12dc34748f7896e) (w 0x17fc2ea85f6923b 0x154a2eac5e10bde 0x24860098009001e 0x1c02491c3fb0ccd)) (q (w 0x1ee2382c70507fa 0x167625f81510b3a 0x5423c0c24f0f01 0x118c42647b9844e) (w 0x249617585fc909b 0xf4414c81530921 0x22ac38f42999152 0x149421f8493092a))) (q (q (w 0xa641e748ab883e 0xc08f4299883e 0x22a40a983d0924f 0x24a6090891682a7) (w 0xf3a495c7350ec9 0x149438f84990f7a 0x20b23dec41f087e 0xea4483482d8816)) (q (w 0x37e06f883a925b 0x602497c25d01f9 0x116422d493188de 0x2dc23987a688b3) (w 0xd94184445b845a 0x1e440f88085810a 0xcf40fd419b8336 0x7ee210891083e3)))) (q (q (q (w 0x213211ec4c70479 0x138c47f4365882a 0x148e29186bc88e7 0x8ca035c00b00d5) (w 0x10d422c423388da 0xf7e09183de886b 0x178a035c2b100d5 0x1af63cf845983b2)) (q (w 0x13ba117c22f0c91 0x78447b4649844e 0x1af43cfc1d70d7a 0x7840e585e68d7b) (w 0xe5e1cb891a8f4f 0x1432426c6bd1239 0x2236233888d1226 0x8fa47bc6bd0c01))) (q (q (w 0x754337453d8a7a 0x1af635e884d11ee 0x8ba426c0f10bb5 0xc6a117c5130972) (w 0x1ffa47bc63102e2 0x23fe1e3840d08da 0x162488c16d0a19 0x149442f405985f6)) (q (w 0x1d3625c874c90bf 0x1992489c9230cc9 0x197248ec65d080e 0x24a427c4827904e) (w 0x1c9c1c5820711e2 0x1af2491c5b10e6a 0x84432a46bd8952 0xf1c0ac882c9253))))) (q (q (q (q (w 0x24ce13c824282b3 0x3fe07f81130b39 0x44e34283fb0d0d 0x4d4323459d8956) (w 0x10fc41685150636 0x17dc1fd85f8826b 0x101c1fd86d48c8f 0x1b4c2008700926b)) (q (w 0x240864935926a 0x1c1249bc00f0026 0xff434346958d2a 0x24e625587058d1a) (w 0x1b5636b83fd0da9 0xd3236bc34f09a5 0x10fc14c493b8a4e 0xa661e3885f0a4a))) (q (q (w 0x1b5c49ec4eb079d 0xddc483493f84a2 0x94433e494186da 0x12ac35c84730cfe) (w 0xdec2ac4943894e 0x44003800d0c12 0x25161bd85da8c13 0x251e1b683771161)) (q (w 0xd8a071c06901c5 0x15324a4c3c7081e 0x166c1df454d8716 0x1af41b986e29297) (w 0x253e255867e929b 0x25461b683771211 0x17f24a9c4ab0ced 0x4643d2495586ee)))) (q (q (q (w 0x90c31d4957878e 0x7e42b1463b821a 0x12ac2f2495983ea 0x256c3d3860092b7) (w 0xdcc32f47a78bc6 0x12ec20c86d692bb 0x258643b860492bf 0x5de3978177128d)) (q (w 0x1cbe2f284ab0c01 0x17c449d841b0bc5 0x251249dc4bb0d7a 0x20ac2a0496383ee) (w 0x170c2c784b50bee 0x171c2b884e50242 0x24ec2fa85e910ee 0x20ae3d385e50e5e))) (q (q (w 0x20ac43bc1dd0bc5 0x11b44a3482b8e5e 0x1af42f883811122 0x17dc18780b4928f) (w 0x258c0d18111096a 0xefa4b2c41b0e9a 0xdec2ed896781e2 0x17c42b4859b12d3)) (q (w 0x25940f145698d7a 0x17940d585e90ad2 0x18144a386bd0be2 0x1e9c49d85f51056) (w 0x15a639788770e5e 0xad400780130481 0x19ba3d3c25b04ae 0xb8c409482b838a)))))) (q (q (q (q (q (w 0xdec3064813915e 0x1b3e2ca86ce90ef 0x24ee35e837b0dc5 0x1c5a4b2c3730cc5) (w 0xdec30e496b8956 0x25be1d8889092db 0x23a4aac36d12a9 0x23e2f585390aaa)) (q (w 0x81a29cc77f0e5d 0x139427c8121122e 0xe2c39487270e6a 0x10142fb44e58422) (w 0x7400b80df0526 0x259c1e0808f01ca 0x177427285830b2a 0x29c05680ab00ee))) (q (q (w 0x106c0ee85e9108e 0xb8c302838b062a 0x1af42f883730bea 0x14e42f185e70bfe) (w 0x25a200bc72f0ad2 0x1dfc2f384e50b2a 0x10644af85290bd2 0x17d41c580170bde)) (q (w 0x1af42f8872f06e6 0x139431440178c0a 0xdec2ed875d0422 0x5c20985390bce) (w 0xdcc2fa84cb0bca 0x181435e85f10e5e 0x17c428c8176802f 0xc6200ec4bf0d7a)))) (q (q (q (w 0x5f40a2853f015a 0x8dc11d820b041a 0x167c2ca857d0e4e 0x23404580f10782) (w 0x17ac4b1837b0bb6 0x251c3bf85e70bf6 0x17d42ff82e30bca 0x257c2f7856906e6)) (q (w 0x17c439780170a26 0x15b400e40778d7a 0x17fc17180770bd2 0x17bc1b985f5128e) (w 0x1cbc00b851312be 0x1e0a00ec6bd0be2 0x176c2f481f701e2 0x18c41bd85230412))) (q (q (w 0x251c2f0801d0826 0x5c39783730bea 0x5e2f286bd0be2 0x1ae200ec17f0b9d) (w 0x2ac39b407784b6 0x12ac2de408f842a 0x1a840e4866e81bf 0x108444e885482ef)) (q (w 0x412149c43f04a2 0x215c4a0401b8036 0x20dc1de41058442 0x21fc1da431989da) (w 0xed6286836d09da 0x56621f840b02b1 0x6140a884690769 0x80c0fe86330432))))) (q (q (q (q (w 0x1c7c35c41858402 0xc541dc818509aa 0x7f40e7806083fb 0xee40c284d50e3e) (w 0xc3c1e74185862a 0xed40c1865683fb 0x1a9a100c469062a 0x165421087271072)) (q (w 0x8040b683190912 0xee425386ad087e 0xdec30780e9071a 0x81423486250156) (w 0x80635986370cee 0x23dc101c4a70d59 0x18dc10282010d5e 0x80a100c6770d66))) (q (q (w 0x1acc10084d50e3e 0x17f40e781048403 0x8841bb885706da 0x1a340e7866c820b) (w 0xf52082c1050433 0x89c42b42218fee 0x184218cc4ef0d62 0xbfc25143b58e52)) (q (w 0x11140aa848c877b 0x5241184155859a 0x119c4b74405828e 0x111621586d68827) (w 0x11a642f843f1199 0x132c277c74b0bc5 0x14e61b688b08a47 0x130c40581550f11)))) (q (q (q (w 0xec4424415588ce 0x63423587b48987 0x143e28785a688d7 0x29229fc70d0da9) (w 0xad4122455580f2 0xbbc1d183c48ad3 0x41608281848747 0x61642b84c30f71)) (q (w 0x7a2b6c3b11259 0x4122c1c147030e 0x212418c410588f2 0x11e4100836d0cd6) (w 0x41431b837709aa 0x130c32441058342 0x2504100c4d510ae 0x18bc33986530c42))) (q (q (w 0xb2429e81268633 0x6b410383db02ce 0x22dc10880ad09f2 0xdec30b41278716) (w 0x1cd409341ad81e2 0x16da093c7290e4e 0x74441142c99296 0x7a1edc6570bc6)) (q (w 0x19ca039c07302ba 0xed42ca415d8ec2 0x25040aa885d0caa 0x12ac31786730632) (w 0x2544100860682ab 0x3c430e860d0c12 0x57218cc37b01da 0x13ca0aac43f02aa))))))))) (q (q (q (q (q (q (q (q (w 0x16cc26683f70f3a 0x16542cb81790e6a 0x5761c583bf0eb2 0x1b4178818700e5) (w 0x254430385d9040a 0x3c4079860d0c12 0x7cc0ae80e501da 0xddc1bd86bd09c6)) (q (w 0x9441f5881e80db 0xfdc2d583cf04c2 0x165c22a85b3099a 0x5761c583bf0e8e) (w 0x1a408d858302a1 0x181c2ec822105e2 0x3cc306860912a2 0x57407280ed01e2))) (q (q (w 0x1f742498499093a 0x12ac0aa806d0e3e 0x138c1ed837b06ee 0x198c030843f0d7a) (w 0xefc074862080db 0x176c07785c882ab 0x177c1058654830f 0x18840be82e10f92)) (q (w 0x1964334866d0ce6 0x3c4408416382c6 0xb86036866c8443 0x11bc474817107d9) (w 0x208433383c7097e 0xb24266417187ee 0x208c1028171093b 0xf0a261c4d50c5e)))) (q (q (q (w 0x58c279c5b70b36 0x5c43b9863f099a 0xe0c1c68823040a 0x135426183810712) (w 0x184036862f0ce6 0x5720b1c1f307b6 0x1ce42768497093e 0x9441a884ab0ca6)) (q (w 0x178c1c588130cba 0x884170806102c6 0x5bc488415d87b6 0x3dc2f141638326) (w 0xf0c16d8163003e 0x188407883b100d2 0x25042e7885d0c16 0x230c225844906f6))) (q (q (w 0x166c11a86730ec2 0x18403684cd0b6e 0x7e170815d07b6 0x199c1e3884f1281) (w 0xfdc3398821104e 0x7e030806d003e 0x576110838b0939 0x195422a84c707d5)) (q (w 0x9c42ca84e50e8e 0xf1c1c58941077e 0x208441386670442 0xf6c00f815d07ee) (w 0x7e331806d00c2 0x8ec11b817d1201 0x5761e3893c80db 0x102c1e381530321))))) (q (q (q (q (w 0x103c1524153887e 0x199c128815c82c7 0x5be1fb815d904e 0x5c617b82ed120d) (w 0x5720c8c49f07a9 0x24143d6415d9042 0xc541e183bf05c6 0x16dc2cd83b9003e)) (q (w 0xe0c1df4193899a 0x64e0c9865c84e3 0xb861dc8905003d 0x44404485570ed9) (w 0x8d429a88a70526 0x5a2044c35104a2 0x240421a817b0246 0x18c0fc81f512b2))) (q (q (w 0x199c32a88f500da 0x1544152840f08b6 0x111c02b80f702e2 0x19a431085cf054e) (w 0x1f0446185eb0afa 0x22426a851505c2 0xe041c58389071a 0x9441a8836d0592)) (q (w 0x132c35e82710326 0xf6c03083b9003e 0x16c439385b90a96 0x18e26685b70b36) (w 0x199c3b281c102a5 0x1c9c03087230ce6 0x7c26582350a6a 0xf6c2d887350772)))) (q (q (q (w 0x16dc2cd83c105b6 0x1eb4170865d099a 0x1972044c31505c2 0x16dc2cd80890f2e) (w 0xdec30c4089899a 0xa40c883128247 0x15c00a806f004e 0x181c176806b00d2)) (q (w 0xdec27589510bb2 0x145409188c301ea 0xe041c5838d12da 0x9441a8864b0592) (w 0x7c27180630112 0x166c1ed80610772 0x1332013c4cd0b6e 0x9c2f1402989e6))) (q (q (w 0x1dda013c3db0442 0xefc2ca84ab09ca 0x9c1fb8289103e 0xee400f85150ce6) (w 0x15e1ed860b01e2 0xd4414984ab0ed5 0x18435e80570cba 0x20840b7405786f6)) (q (w 0x1841dc801f00ae 0x1eb202bc5e3004e 0xfdc02b815d0a2a 0x7c18a8061004e) (w 0x12ac346401f8772 0x15e0e886b8804f 0x1a4a031c1d50c45 0x3c44b6406f83aa)))))) (q (q (q (q (q (w 0x41433b40898d6e 0x15c35e80890632 0x22207ac4ab093a 0x127402b80f50a2a) (w 0x41c287823e8113 0x2b40b38723072a 0x8443f588f109f2 0x16c439a87270406)) (q (w 0x22423c8057099a 0x9341b686b081eb 0xbec02a82a500d2 0xdec30780ef0ba2) (w 0x1a9c3a9805b085e 0x39407a81270c4a 0x1af4044808f093a 0x15c26685b1003e))) (q (q (w 0x15c101408988f2 0x3d62558776811f 0x75434640898112 0x41e0ea867c820b) (w 0x243a0a9c1d50c65 0xa9c0368959041a 0x59e25386d282bb 0x19da04bc4ab012d)) (q (w 0x5a607884ab03aa 0x48c0b7c2e30775 0x7c02b808902d2 0x127426685b70b36) (w 0x1a9c41884a08113 0x5a404e895282d3 0x3bc3a986250ba2 0x16c439380f101d2)))) (q (q (q (w 0x20c40674169899a 0x7c0b3835100b6 0x1c9c35e8169012e 0x39402b84cd0b62) (w 0xe7a02bc089093a 0x76c00f40898a56 0x7c0ea8953012f 0x5a624e80f102cf)) (q (w 0x119c0c78515091d 0x25442ec861d05e2 0x5c621184e306f6 0x8442558923062d) (w 0x7540b380f302e2 0x16c4393801f0846 0x5a41448057099a 0x7543064171893a))) (q (q (w 0x12ac0b781048323 0x16dc2cd801f02e2 0x228a0b7c0f5099a 0x224353875304a2) (w 0xa920b8c423087e 0x12ac33e41938852 0xd4402d81928383 0x184c16d819384a2)) (q (w 0x24220e8c37b0776 0x64c17b836d05da 0x742101c6130b96 0x16dc2cd801f02d2) (w 0x15e0b78057099a 0x5a60ea81db0ced 0x7c25381d50d09 0x1dbc3b9416f8956))))) (q (q (q (q (w 0x145438f81f30786 0x13320e8c43f09aa 0x5a434981d11002 0x4120b4c42303aa) (w 0x12ac0b4802905c6 0x15c1c5801f02de 0x153c054826c82d3 0xa341488019008a)) (q (w 0x662f5826511ea 0x3c4022c37b0321 0x7c25587430153 0x12ac037416982d2) (w 0x75444685fc80df 0xdb40a9842f0a2a 0x18e1bb8063020e 0x572083c1d50d11))) (q (q (w 0x41c02281538f82 0x17ac00f8063020a 0xe341c183890702 0x16e42be816900ae) (w 0x59c26685b70b36 0x59c25580a90956 0xe2c00f806f003e 0x8a2022c0f500ae)) (q (w 0x54a02bc0450956 0x14e2031c5eb04e2 0x178428a83770402 0x17fc031894480df) (w 0x179424e838900de 0x16e42be85fb0bba 0x16dc2cd85b1076a 0x12ac0228057099a)))) (q (q (q (w 0x18c078894480c7 0x36a031c04500ae 0xdec0c380590f6a 0x1662f080e5085e) (w 0x16c439a806312c1 0x15e0228057099a 0x179c00f81bf0bc9 0x116255804500ae)) (q (w 0x15e2148251053d 0xd8a031c4ab0d0d 0xbd429c406f8852 0x175421f808908d6) (w 0x14ac04b86470bde 0x23241fd83fd07b2 0x7c022840107ee 0x9e1fe80268153))) (q (q (w 0x157406dc36d001d 0x192c04d82eb05ea 0x1ab4353829302e2 0x9c05485e90ea6) (w 0x10041fd801f0d7a 0x5c2fc40a9808a 0x25e054809701eb 0x192c12889330541)) (q (w 0x2a64ab835100b6 0x100c20486ad0d4e 0x254a082c63707ee 0x24940c94097812e) (w 0x12ac089867d06da 0x11420083d9003e 0x114013895b06ee 0x18c09a86b8804f))))))) (q (q (q (q (q (q (w 0x4240544107803e 0x102433e41359292 0x18cc32d868d0152 0x41c054c0630956) (w 0xfdc00f802701ea 0x1b3c0c94027808a 0x1a4c33e838b024e 0x7c25586750226)) (q (w 0x10041fe83d9012e 0x41e013895b008a 0xf042c7828b040d 0x13943b285950b86) (w 0x1a4c343838b1286 0x1af423c84ab0cea 0x9c04b804507ee 0x41c07a80a9020e))) (q (q (w 0x9e02283f7003e 0x45c2f78251114d 0x7542fb409783aa 0xfec00f80970153) (w 0x1ab204bc0450802 0x73c3534107839e 0x45c43e82510227 0x10041fd801f020e)) (q (w 0x25c0134127808a 0x59e0e786ae82a7 0x2a20b4c1d50bf1 0x1e8400f80a9894e) (w 0x54c013801f02d2 0x5be0e786b282a7 0x414359417187fa 0x5c60b88166820b)))) (q (q (q (w 0x44a083c4a7020d 0x45c4a4816f0812 0x7543bd411382e2 0x17fa0b7c045003e) (w 0x7540c3c5f907fa 0x17fa0c8c01f008a 0x7542f741d183aa 0x7464a481d10812)) (q (w 0x7c0b781170322 0x9e0138153008a 0x7020a9c59d0089 0x1ac20b7c0450802) (w 0x76c1bb836d05d6 0xbec44241918326 0x17a402c808906f6 0xfdc031816f0322))) (q (q (w 0x7c0a9843f008a 0x164093816680b3 0x254a02cc027003e 0x7c3af801703b6) (w 0xec403405980b2 0x16c17d80550546 0x24d432383f306a2 0xdec101403b87ee)) (q (w 0x18c200895b003e 0x394079803b01e2 0xc5400f8045004e 0x25c0b4403b80b2) (w 0x21da01dc01f0076 0x9c02c80f10956 0x1643d080a880b3 0x3a01dc01f0076))))) (q (q (q (q (w 0xa84165828706ee 0xd4402d819306da 0x5c449c405984a2 0x18e01d8045003e) (w 0x7c0478107002d 0x102430c408f80c6 0x76c08240978c26 0x18c0478113002e)) (q (w 0x18e01d8045003e 0x1a5429f8059030d 0x100c091408f87ee 0x25a054c0f1035a) (w 0xfdc054813506f6 0x9c031808f01e2 0xc5400f80450076 0x1dec08b81d0804f))) (q (q (w 0xec0478027002e 0x9e022801f062a 0x24007810d079d 0xaec16780130f4e) (w 0x14ac044848906da 0x5a01dc43f031a 0x2412240638392 0x7c0df86b88113)) (q (w 0x100433e408f804e 0x10042f740978d0e 0x12ac04b40a98bf2 0x1644ad40f3808a) (w 0x1141fb831501e6 0x7c0df801f011e 0x7c0138063004e 0x7e00f8027037e)))) (q (q (q (w 0x195a013c3730cc6 0xe414d404580ce 0x7dc45f4063854a 0xbac17a800880cf) (w 0x3ce1b986f2811f 0x12ac2fa81d50d05 0x7e1b9801f004e 0x50a013c13f0549)) (q (w 0x96c1ea4105834e 0x14ac35a4107823a 0x116433741138a4a 0x19ca091c809003e) (w 0x10741f841279252 0xcdc195414384ea 0x118c3db415385fa 0x5a6012824082cf))) (q (q (w 0xaa417a847711a5 0x7843d5416f828e 0x12c43d941718f66 0x64640a874e830f) (w 0x19820d6c1b707d9 0x19fa0e0c6f103c2 0x7c32f41d18d7a 0x80e35e85588403)) (q (w 0x71c4154207803e 0x8fe137832a8443 0x16f20e2c1c512b9 0xb4c246426d8952) (w 0xe6c19f823e84e3 0x88425481c4847f 0x88635e865e838b 0xfd2145c6bd0dc1)))))) (q (q (q (q (q (w 0xa36262832b093e 0x1b8a148c0bb048d 0x12ac2d7429f896e 0xb86254894e85b7) (w 0x31a176c4930d81 0x117427c42f78006 0x10a41eb4317871e 0xffc473431984a2)) (q (w 0x11b413d88a48707 0xf1c20683ea871f 0x91419543958976 0x784123439f8486) (w 0xf6e47682368777 0xf4a1f9c1f70fa5 0x12d436e43fb881a 0x1af400f86da881f))) (q (q (w 0x42c08783f0886b 0xeac1d285fc888f 0xa6c43881688897 0x9d42628799068e) (w 0x1a0400f81d082d3 0x116620f885283a3 0x3400380110775 0x117625885ae88b7)) (q (w 0x1512235c427048d 0x116c2f04477896a 0x10fc416445b8c9a 0x12360d785888913) (w 0x91a249c4a50c9d 0x206c198449d83aa 0xbf426480bd03e2 0x127431944a1867a)))) (q (q (q (w 0x3400380110956 0x1512006c5e108b6 0xa140a9445b895a 0xa161658284893b) (w 0x43e0878109043d 0x16b210fc4a50b79 0x73c12344c3873a 0xac41cc849c89cb)) (q (w 0xdc41b482b4893b 0x12f41a0832a856b 0x17b2279c26d09db 0xacc25483bb8776) (w 0xdcc2ac82ab055e 0xabc15988b1001a 0x87a27cc00d0556 0x34122824309da))) (q (q (w 0x87a276c4f90abe 0x15c4440421f897a 0x2f42c487650b8e 0xd0c10f8331014e) (w 0xe041ce85651162 0xacc27c855f09da 0x91415582af0486 0x9b42ac44ed801a)) (q (w 0xcc427cc33d0692 0x143e00682450486 0xdec295c4a90ab1 0x12f42de84a50abe) (w 0x22c448480b10a1e 0x13b42d480ed01e2 0x3415582af0566 0x8442b244ed862a))))) (q (q (q (q (w 0x143e26484c10b12 0xcd227cc4f91161 0x14d62c680b1075e 0x13ca257c4af0ab1) (w 0xe740a98559048a 0x13ce260800d0486 0x15c405380bd0919 0x22bc1c085b9066a)) (q (w 0x90c0f085bd1026 0x164c260800d048a 0x13cc2d484ed048e 0x3415982ab055e) (w 0xd14218874c891b 0x91c246892104da 0x3415982ab055e 0x540fb85ae84db))) (q (q (w 0x164c00ac37b03da 0x8dc120826d0ab2 0x114a246c00d09da 0x204c2a945398a26) (w 0x50c09c82a08a7b 0x162c381833906c6 0xff42018921048e 0x43426688af07ee)) (q (w 0xabc12182410566 0x1564260800d0556 0x32c1d780c68273 0xcac19883130366) (w 0x128c09c85ed0676 0x15dc2d9826d0ab2 0x904159810d091a 0x91415582af0486)))) (q (q (q (w 0x32e26a84c1001a 0xcc41c083470a79 0x91412180bd066a 0xfdc3c54139801a) (w 0x50e2d98703099a 0x32c136c4a50abd 0x31c0f6837c87fb 0x13041958331075e)) (q (w 0x1c0c235878a86fb 0x43419d85590966 0x11e415982ab055e 0xdf2201c00d0482) (w 0x90c12084030386 0x17b406584f3048a 0xaac15982af07fa 0xcec257437d801a))) (q (q (w 0x157c1be845c87fb 0x2e42c940cb8196 0x83c2c683af066a 0x3426082450486) (w 0x4e42c9437d8196 0x13cc2d4837d0b12 0x3415982ab055e 0x100e2de84ed0982)) (q (w 0x100a235c1950f99 0x1624235855f07fa 0x34086824506fa 0x165c256814287fb) (w 0x70c1c085bd077e 0x11ac2af83fd0656 0x904086837d0b12 0x130427682450486)))))))) (q (q (q (q (q (q (q (w 0xaac15784f30b52 0x117423c800d0566 0x163410785888287 0x82428986c9039a) (w 0x1624107853486fb 0x90c1be85bd0272 0x13042768315048a 0xaac15784f30b52)) (q (w 0x157c065800d0566 0x13e2065c5930286 0x3415982af0556 0x15641b9826c8273) (w 0x2e41db83bb0952 0x32c12282430662 0xacc15782ab1162 0x14aa0a1c139001a))) (q (q (w 0x171c2be8237002a 0x162c2af881d002b 0x12f4262821f0b7a 0x13b412083810286) (w 0xaac45880cb0aca 0x50e00682b3055e 0x162c10fc63d1039 0x132426280a70b12)) (q (w 0x90c09c832b065a 0x32c2b2800d048a 0x54430437d8286 0x13b412084a50abe) (w 0xacc15782ab1162 0x560658565001a 0x2c41a183930b51 0x90c1598335073e)))) (q (q (q (w 0xc5412282ab055e 0x5425e85ec873f 0x132426285890b16 0x15940a1837d073e) (w 0xabc15588b10196 0xcc200ac00d0566 0x143c10980b10272 0x32c2b288b1002a)) (q (w 0xaac15782430566 0x5618a800d048a 0xfc41f5817308e9 0x5427286b08163) (w 0x3415582b3055e 0x77435840cb85b6 0xabc06585ed002a 0x91c00682ab0566))) (q (q (w 0x32e20c8132802b 0x4e62de820704d9 0x164a065c4bb0195 0xd4c47c414383c2) (w 0x4e40a18246840f 0xabc15580150dde 0x229209cc00d0566 0x126426d84dd01fe)) (q (w 0x14844288461082e 0x128c1b3801281ff 0x7ba0a1c3c704f6 0xef2109c8b30602) (w 0x1af4371426d89b6 0xa6c465878a85b7 0xe7e04d831286fb 0x218c05986270219))))) (q (q (q (q (w 0x127c24a833d065e 0x59e13d81668777 0xf3a1dec251113d 0xef442a43bf8882) (w 0xe9e1d3889a877b 0x1d5a1fec4b50e15 0x1e9a1c4c38905ba 0x1fd4198835b05a2)) (q (w 0xcaa198c4c505fa 0x100e26283eb05ae 0x117616982d70659 0x16d201ec03d0265) (w 0x10ea235c4c504f6 0xe6444d443b8602 0xfee1e383fa8733 0x1812129c253073d))) (q (q (w 0x10ac45c448d8b82 0x53c1ca4345868a 0xa1a0a7c3c70e22 0x58e001805102c6) (w 0xe5615482b106fd 0x62e0c5826f0011 0x1d2c2f2449986da 0xb3415d85fc895f)) (q (w 0x2cc2d744b386b6 0x1ecc2f244e58176 0x13ce292844489db 0x29227cc7b1046d) (w 0x15543ed40a58006 0x14d625286908a1f 0xd84251453d83a2 0x1ee03c807b065e)))) (q (q (q (w 0xd7c198807f0945 0x131417e807b0626 0x13140b3407b878e 0x59e22088e480ff) (w 0x1fc2fe83318f4e 0x238c4ab85af00f6 0x10241e386530d1a 0xfdc319867d012e)) (q (w 0x9d4259829a812f 0x255429a454581f6 0x1514382887b0a9f 0x1ae41fb809704a2) (w 0x11ce2398534812f 0x1004203830f861e 0x25c19c867d0812 0x1006002807a812f))) (q (q (w 0x128c23a814d033d 0xd8422583f5107e 0xbf443888630502 0x194a1b0c2ad098a) (w 0x96c189802d016a 0x18cc20083610b5e 0x194a05ac3c705fa 0xb0c1e783618822)) (q (w 0xf1c05a85fd0f4e 0x9ec1b08402816b 0x2d61e382fd016a 0x2d605a833d0bc9) (w 0x11e41ec83cb061d 0x1e9c239430f816a 0xf641e5830f00f6 0x255c2d7807f08f2)))))) (q (q (q (q (q (w 0xf1c05a840b11c6 0x1cc205ac6530c66 0x4f4245430f8896 0x12943a0413d87a2) (w 0xf2c22e82cb027a 0xcb41dd865308f2 0x4f612d84e5067a 0x19dc0bc80f111dd)) (q (w 0xdec01d848b0c1a 0x85425286910e82 0xb3433a86830c46 0x13241c0839b075a) (w 0x153c33c845d027a 0xcf4272830f0d26 0x96c23c83cb05fa 0xcaa01dc65304ae))) (q (q (w 0xe7a09ec2fd067a 0x1ae4170825b05fa 0x744259832d09ca 0xb842f2833d0596) (w 0x2554170436183a2 0x1cb4392436186c2 0x12bc1b08534873f 0xb3c165839e86c3)) (q (w 0xcec17e832a873f 0xdb417043cb897a 0xa6a200c4ed0d1e 0xce41bb82510316) (w 0x744319840105c2 0x7461b084ed0d1e 0x7460e884290ca5 0x1f1a028c051102d)))) (q (q (q (w 0xd8623383ab0982 0x13b434781d10d71 0x1fe205807e83a3 0x222a200c3150a79) (w 0xa044254407842a 0x12c13980568813 0xbf403b831280af 0x12bc272809b067a)) (q (w 0x12941bb869080ef 0x1dc19e82fd061e 0x194c211803a861f 0x1a1c04b83dd0ca2) (w 0x188a01dc6b9016a 0x19dc10482150eea 0x21e2225c86109ea 0x3a414a44738b42))) (q (q (w 0xeb4341862305c6 0x112a14ac3810736 0xb541ee85a30b8a 0x194414a832d04c2) (w 0x194a14ac6870d1a 0x10fc01d83cf0846 0x11cc35c84a50d22 0xa5424a832d04c2)) (q (w 0xbf433c84c90cea 0x19f41bd860d0a9e 0x2d4252869103a2 0x25c18786930d72) (w 0x1d8a01dc33d00ee 0xe041d68623042a 0x19e426486750076 0x1dc19e82fd0a9e))))) (q (q (q (q (w 0x1d2c1878693012e 0x18b403c82428077 0x179203bc3cb10ce 0x2c052403b8076) (w 0x29626d87ee812f 0xfe205ac17508e9 0x180a0e8c91b0646 0x1a2a14ac67103c2)) (q (w 0x19c213cc4c704f2 0x2d41f6430f837e 0x131c0cd81b50456 0x21e0db80868647) (w 0x4bc0c081750375 0x1e8c1914175898e 0xb4c0f280130506 0xf1c26386390376))) (q (q (w 0x524008800b032a 0x20418283010936 0xd9400941e5860e 0xb0412e832388a2) (w 0x7fc0d283d307a2 0x141e384c70336 0xc14180849b0292 0x7941f6419b860e)) (q (w 0xf1c263819b036a 0x4c3d182828337 0x6ec16984390182 0x137c005863907da) (w 0x66c251816b03d6 0x4426383c7032a 0xc8a0d2c149029a 0x23141e983d10582)))) (q (q (q (w 0x6940438095034e 0x128c0f784d909be 0xf1c26381490336 0xb141874087832a) (w 0x4bc0a888c10386 0x21c00883c70256 0xf4422180b48257 0x128c0a881a70a0a)) (q (w 0x1e403e81750376 0xb4c0438011032a 0xf1c09583ed0c72 0x57c0d4407d898e) (w 0x4a0afc11b07a2 0x128c3f9878109ae 0x5d406080810506 0x1f40af81511262))) (q (q (w 0x4ac31c83ed05a6 0x131c0058011010e 0x1e3a008c195078e 0xac40d481510612) (w 0xf4414188c50886 0x1f6001811d04aa 0x11d421f890d079d 0xfb401f827f02ea)) (q (w 0x131c13c81310c72 0x4410183c7032a 0x11c414186388103 0x6a4102812f0302) (w 0xc08e8255118a 0x2060ca83c70102 0x6a422881ff02a1 0xf44462825902be))))))) (q (q (q (q (q (q (w 0x47412a807d07a6 0x60408581310486 0xf1c26383ed07d6 0x242a03ec011032a) (w 0x11bc1158085040a 0x230404087cd09aa 0x20603e8195078e 0xbc46282790481)) (q (w 0xf1c08d815f07a6 0xc22042c011032a 0x6ec0f584a306ba 0x131c0988639007e) (w 0x21e0088195078e 0x21c095c63b048d 0x21e04281510022 0x118c251835d0011))) (q (q (w 0x9640d4845103ce 0x9541e983d1118a 0x131c0a88087023a 0x20403e8195078e) (w 0x9541414081810a 0x5d431c803f0486 0xf1c040812f08e2 0x3403e8011032a)) (q (w 0x1e9c1df800e80fb 0x6ec0f584a305fe 0x6541f48283007e 0xf1c11e882502a2) (w 0x118c263807d001a 0xf4c3d282408103 0x4744568246810f 0x2041f88131010e)))) (q (q (q (w 0x1f400683c70022 0x4740434081898e 0xfb41f581310486 0x1f40068011078e) (w 0x4e42bf4181898e 0x696043811d0337 0x46c0af830d07a5 0x10e4282822b0946)) (q (w 0x18e401f81750376 0x6541e381a50262 0x131c03e800d0022 0x954095407d8302) (w 0x60403e808104f2 0x1f600883c7001a 0x4404381170065 0x6fc1234081878e))) (q (q (w 0x2060088081000e 0x21e26382810d15 0x240ff846308a1 0x1f2c12c81a907a2) (w 0xbe1e38241005e 0xecc017803307a5 0x111c097808502a2 0x131c1f888ad07d6)) (q (w 0x21c0408011032a 0x1142017c3c700fa 0x128c097846509d2 0x241d9830302a2) (w 0xf4446282590352 0x214121811d07a6 0x2040088195098e 0x9ec13a83c7010e))))) (q (q (q (q (w 0x21ba008c07d005e 0x440038109021e 0x21c040802f04ea 0x10f2003c3c700fa) (w 0x7ac22684490456 0xc0c3c94011855a 0x1044206880c805f 0x1c208865f000e)) (q (w 0xfc05f82428067 0x47408d82230376 0x7c06c407d832a 0x1044206866f0103) (w 0x10443308033000e 0xb0c0044085800e 0x34205fc10706be 0x441ea837900fa))) (q (q (w 0x22840a1836704ae 0x90c06088b30426 0x9ec17e84a3017e 0xf9401980850502) (w 0x340ca83c7098e 0xebc0684011800e 0xd9c1bb8379087a 0x10f41bd80d08067)) (q (w 0xcc00983ab075a 0x22cc109833506ce 0xbf425180110182 0xce26383c7032a) (w 0x220a00ac0150afd 0x41c0d484e70586 0x140c05a407d823a 0xcd41fa88a105ae)))) (q (q (q (w 0x21626380c50262 0x5203ec0a300f9 0x128c042807d0066 0x6541e384c705fa) (w 0x4600880070816 0x1c20880810cc1 0x1044206866f0022 0x7c3304011800e)) (q (w 0x11b4136800e802b 0x104400881568067 0x1044206866f000e 0x1af42f84007800e) (w 0x1f63d383ce8023 0x25a040c0170cc1 0x21617f831306de 0x1e9c03e887307f5))) (q (q (w 0xaba051c40d078e 0x241a048c0910136 0x47a04dc36906e2 0x185424440b582c6) (w 0x53a05fc43f11ca 0x130426140d1881a 0x4262088956820f 0x4d2068c3d901a1)) (q (w 0x14543df410f8852 0x4761d5839e8237 0x162095c27b0805 0x42c0b44059821e) (w 0x43e13183888217 0x59a097c4a50c05 0x240cd4131849e 0x50e1c98406826b)))))) (q (q (q (q (q (w 0x53e260839d10c5 0x57e35e801f0dbd 0x21aa0b1c2010ce1 0x4741e241678856) (w 0x5d60e984ec82d3 0x4ca0c0c4a90e35 0x14ec0c041338506 0x6560ea86708303)) (q (w 0xd0c05983050ef9 0x6961c087648167 0xd8a0d4c4cf07c5 0x6d624f889f0046) (w 0xdf40ad82bd0169 0x2d61fd882f0f16 0x6ee0a8816b0f21 0xf020e9c4d50a6d))) (q (q (w 0x5941f041e585ba 0x1004347416182c2 0xec170416589da 0x13b434781650d02) (w 0x29615880a48077 0xb220b2c2d511f5 0x102c41241e781da 0x12dc01d41eb878e)) (q (w 0x7fe258803a83df 0x1b92100c1dd0cd9 0xe9405241818302 0x80e21284d2814b) (w 0x1162109c1dd1031 0x94442a8363005a 0x2014111c34f0856 0x14bc2228495092e)))) (q (q (q (w 0x68410081dd0426 0x1184068417582ea 0x7740ba865c81a3 0x776258829482eb) (w 0xa6a0bac17512d5 0x5d410c420184e6 0x84e255803a82eb 0x30606280c10335)) (q (w 0x84a062c2c3086d 0x73c10941bd837a 0x7160e284a50ce2 0xaba0e7c1950c05) (w 0x57c37642138042 0x86621a86e882bf 0x1ea211ec1d70ca9 0xec20683c70c8a))) (q (q (w 0x95c228426383ae 0x10341e383fb07a2 0x9ce0eb81fe84db 0xb0c03e42798d46) (w 0x238c09c807b1206 0xb4c13c80170d32 0x12ec09b854107da 0x78431a840d078e)) (q (w 0x426084869f03ae 0x4241e884eb04d9 0x98c125840d078e 0x42425b86968213) (w 0x1ea2084c1d70076 0x75c01d81090a4a 0x47c13641098496 0xa0401e8408826f))))) (q (q (q (q (w 0x42608486548273 0xcec34c823d002d 0x22a2084c10906a6 0x1a5a131c475028e) (w 0x9e411e810903de 0xa6405f41098caa 0x1c0ff40bf88d2 0xb0c41741ff8f5e)) (q (w 0x10341e3874504b6 0x9b622888a8847b 0x8ac19084d10a15 0x12ec49881bb02d6) (w 0x8820b5c40d078e 0x6dc22e41bb8396 0x6ee0dd810884f3 0x22a213fc1cb0cc1))) (q (q (w 0x4ac23a814709d6 0x72c19d845305fa 0x4ae1e3840d000e 0x1c0ff801704fd) (w 0x9fc29c812a84ff 0xf1c09d81bb039a 0x4ae08481ff081a 0x7fc09581cb017d)) (q (w 0x1ef205fc109000e 0x4ae00381cb02b2 0x1f2c0ce83051089 0x4ee20683c7010e) (w 0x198a0acc3410cc5 0x47c224800906d6 0xfec003882f02b6 0xcb20cec1ff04f6)))) (q (q (q (w 0x5ac1258501036e 0x103425d83eb07e2 0x56413c416b878e 0xfc41f5816b0162) (w 0x20bc1fd815b033a 0x103400683c70976 0x10e40a3826c82d7 0xc9c00484ff005e)) (q (w 0x6cc0db854104f6 0x10341e384bb0496 0x5640d680c1000e 0xf1c25d80c104b2) (w 0x14ca060c16b081a 0x22017c02f0732 0x149c331419d84b2 0x128c4548149087a))) (q (q (w 0x66c12e83050582 0x6c401787a7033a 0x1c0e380870496 0xfb410b80c102d6) (w 0x12ec1f5827b0ffe 0xbe0ac83c7081a 0x51c17684fd0871 0xf1c1e888a90276)) (q (w 0x21e1258007081a 0x9b405881470871 0xb0433185270a3a 0x564125845d010e) (w 0x12ec0b580c1005e 0x2fc003840d078e 0x7fc084402f8212 0x21c0e68080810f)))))))))) (q (q (q (w 0xbe0848007005e 0x217c14c81fd0255 0x1c20683c7087e 0xd74422400783fe) (w 0x1c017408189be 0x1e08481cb0212 0xea017c52703b9 0x1a740eb8087896a)) (q (w 0x1954058c1cb000e 0x2c40038804817f 0x1e05f81c30076 0x2c6231827b07dd) (w 0x1fe205fc1c30075 0x5cc01b82a30902 0x1c0d585410196 0x75c01d4037878e))) (w 0xed42ca88288183 0x197 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759922768338584451925302886404),(3,16711999542),(4,119860593524869),(6,163),(7,119860593524871),(8,1736856),(9,119860593524883),(10,1139528367764471929),(11,1139537711398584407),(12,6937396204550514225566989421043728),(13,1315106069726666765),(14,756683909819277361),(15,139102516093015),(18,8560262142083443769477),(19,70125667467947571225632933),(20,544992736026689568),(23,141303956119605),(25,5172623587672345500868573914349703),(27,349852481234502708293579104501910333866152),(29,1474612),(30,609136625549358428175966994583),(34,1013402285940146206),(39,65289853509024612403519621),(40,7785431311701242953865),(42,72845455238512379174199438),(43,69218862422775455957721223),(44,626467786025512740781800366233),(48,15302197369),(49,8560262142083443753095),(50,389327891109150983242244042177918649106438),(51,11806208975238309601309),(53,67103020661321796974485639),(54,1000352269977598010409483690016),(55,8449626716386238996644),(57,515044718533180521813973803150),(59,75263823593770421912248452),(61,4685803661178187157829537433280644),(62,71335183677961896652873934),(63,1085494519158989007),(64,9187519006130059042994),(65,100067639189659),(66,66196658576715274691739783),(67,1474661),(68,65894242622850079749456006),(71,1085487370991116421),(72,7859245309593845407878),(75,810733705035423879),(77,123709354000552),(81,41376907172466382389112919395623305348),(82,77380661402831324217827543),(84,1035937875659530345),(87,999917878961578119),(88,8892375605649576943782),(89,1148541614467260563),(90,1544941851038667772241983850765064289042293542670860353689),(95,16711606324),(96,16711491636),(97,1013428127148531847),(98,138554371768492),(101,3579060207452061884447),(104,9408961006405741748350),(105,116010960257179),(108,16912810105),(109,1139527817539190919),(111,1116972980930379829),(113,67103020796430335752716433),(121,1139536064345309280),(122,1139509671972618327),(125,1040453574143418569),(126,626467786025566774630070681732),(127,77077913371531361771659426),(130,70124376051729629281689736),(131,1148541614467752086),(133,574474001627545014367587459225),(134,124804368744580),(135,3579060206902842753046),(137,1157564208629350464),(141,1148557009375166637),(142,9445881502405955821775),(143,810742502202318980),(145,1139536064345866327),(147,1144014372185055295),(151,16912679033),(152,1085494519158907081),(153,40878466961410820634118651451989622918),(154,8855419053362740609158),(155,41875732781497202035038913498015137924),(156,40878466961410820707946165641032302727),(158,9076798001594171441305),(161,38387453493353840409575455),(162,1783483730447679532),(165,1823994134176776196),(167,9408852906269715611783),(168,102266259734690),(169,9076811516241478590662),(170,12987264519496851505181),(171,14228455545),(174,435580207154399965940830382033066233430045),(175,1139537163924217958),(176,13208337187766832341039),(177,756672915240050772),(178,126457260597391),(179,1121528813467656393),(180,633902377437149884406499500192),(183,628946386297930151885490462885),(184,16913473689),(186,131954348261448),(187,136349710483510),(192,16913170556),(194,77380661380295180246335647),(195,16711360637),(197,8043748802220925706402),(200,31133418946813199999639584),(201,8449568166842304110745),(202,138550613057660),(205,131951194325124),(207,837769598330101906),(210,1720497661725384759),(212,5172633494215527766799702256312454),(218,4706086068968265568331064403099785),(220,105014636109975),(222,12953510009),(224,117658012811350),(226,123708011634809),(231,16912916604),(232,314470925933374897526839713823),(233,77682892880257378365997248),(238,16913473589),(242,12986944728737727979552),(243,1697910392141389855),(244,1135026966690889852),(245,1085494519158710445),(246,968391031027835033),(247,1474645),(248,999917329071923353),(253,1085493418036633764),(256,70125667467950870096281735),(257,9445854497301805596873),(258,1139514621721690274),(259,5111783781967674704429161278636185),(265,7637681711578803675270),(268,1139533865389334624),(270,119305065365576),(271,38387564200847577482453014),(272,1736872),(273,5050916747627543549496386758541480),(276,10201071668),(277,1148522920622260386),(279,42374274431837276079937585243319869602),(281,591805161882311353947127013526),(286,76171514195261264894795909),(287,9076811512392852299977),(288,887298196832829572),(289,896305396087570564),(290,950348591616016516),(291,92368775725188),(293,1153058409308528856),(297,7969952822025367265413),(298,8560320698774204096645),(302,954875284611965060),(303,1026932878649892996),(305,42207857236282629327687354801838260392),(312,77380144848943670346965168),(313,16711491709),(318,8191327264457945718919),(322,1035942826683719814),(323,1035945575865442438),(325,119860996194508),(326,71939609662750368669941926),(327,12101681162681919782980),(328,7932856640555279597700),(329,76473450452711899523522708),(330,16913473660),(335,136353669906485),(339,14942340130748496445506),(341,923326993851793540),(343,932334193106534532),(345,986377388634980484),(346,123709354000547),(354,16644374653),(355,871608923411475773052359835680),(365,16644735096),(367,1585320400316342304),(370,1585320400047841297),(379,6715326495144419672197),(395,14093884491595690663998),(396,8707894644217054830756),(397,1148550411634647206),(406,999917878962077846),(408,72846304058987637320040653),(409,1013428127551529110),(418,1139547611097391305),(422,9445854497302006997205),(426,123159530176565),(432,1148557009375387855),(433,8560320698775009566884),(446,5111761501465225093733186543337668),(449,99136086636478846428848196),(450,122408425186410819356295234),(455,9408884439714182652111),(458,138553499181212),(459,115457101755155196991250463),(464,9445881516150522241214),(465,77380144799408472492081311),(467,9076784491345179041942),(473,9076816018191838306482),(477,8449631224934608576665),(478,4706086069875033720009534223843460),(484,15436906723),(485,1121518367436087494),(493,4685896368825488080928),(495,13208337187765825708079),(499,972895731307806868),(505,4685909879623765975069),(509,1121523316177797284),(510,139653278580789),(514,864796144030818462),(519,125358553333813),(521,9408979025202968649887),(541,972894630655205523),(546,9445854497302610878665),(551,1080994217999302828),(552,1135039063399170220),(553,1153058409375523029),(556,616566985794377865346520776836),(557,1026900988382969981),(559,3547421),(562,74357830281905344559308966),(565,8523409190731657134287),(570,1144046262788145326),(571,1026900988382969909),(573,111225344864159682556985361),(574,111225344855152483302383633),(582,17047691390),(585,16912769145),(588,76472491149955874713821346),(590,609136020865056176127402901638),(592,69521167687169556727668870),(624,3252517),(631,11275272244),(633,9335174032860353568969),(636,3579028674008131797024),(637,38387564200847579160322110),(644,40878608940755437874414784485063458950),(646,1153061708313116862),(647,37887379407770423859180202151822680196),(651,9408979023553500029150),(653,1148554810352140489),(655,9408965514402811355295),(657,16711483444),(661,954843394345042041),(668,9408979025202364735701),(671,1080990367828877417),(673,3318031),(675,188574767759422),(676,3468379737512246435871),(677,3547445),(678,572010484828733462),(685,3547423),(687,1134987379439861884),(688,3481969),(689,1819512527466643500),(690,1143994578694602878),(691,3416373),(692,65894242622850078675615876),(693,34156213156237183216386080),(694,1148540514217558175),(696,3547447),(702,3547457),(704,963850593599782998),(706,3449161),(707,3514697),(712,69824827285535),(713,83572682702980),(717,3514721),(720,3383655),(722,77380144799408473029337248),(733,8892362091552025682056),(734,1116972980930379896),(735,1445725306757038142),(745,9076770979995400183955),(757,67),(783,4685765761687045324832),(790,1121518367436087446),(798,210560637919254),(800,959359089875525766),(801,72846082639502610793832584),(805,1031441426146336915),(828,9076770979996205965462),(829,1080989268317249641),(850,16913301625),(852,972895730301067411),(853,1157564209166024768),(861,1031442526463664276),(862,85),(863,1720444883154198590),(865,210562987048992),(866,1585336894333083680),(869,14093884489946423025695),(870,65289669037080275546341511),(872,977365239832690760),(880,981901280825409620),(891,1581237),(894,138553498476640),(906,9408924972109151125670),(912,11806208974138932191261),(914,9408812373322977894598),(915,3383639),(916,3383607),(917,1945624865596563518),(921,1148536116774953113),(922,3383679),(924,7969952822025031950489),(925,7969952822025367224453),(926,7969952822025367494789),(927,10268639296),(932,1724931989905735712),(933,10268639284),(934,1148557009912398040),(936,9335137996365948010692),(938,8707894651363880632489),(941,8523368657784919367830),(942,983104),(947,7933005284632488460420),(948,2398346975798534316054),(949,756688860037677108),(952,16912678965),(956,8560262140434176327816),(960,9335097462319832735945),(961,3579091724402914983968),(962,34155991763769906499420168),(963,16711352374),(964,9445881522749001547998),(965,76171182117838041390874820),(966,9408812373322977894601),(970,14228324405),(972,1040449724912705683),(973,1139547059462455416),(975,16711491669),(978,8560320698775009263749),(979,1031444175731146949),(981,16912810037),(982,1144031964371361887),(985,16711360564),(989,9150589481488032718968),(993,7969961827575153287318),(994,72846304000439192561197192),(996,9445881522747390484639),(997,108312969494662),(999,1040449725718405270),(1000,2398355985748178763798),(1002,38387453479834795660148768),(1003,227053312335894),(1004,9150670547930928717944),(1005,68916741670855888258367620),(1007,572010485298741280),(1008,7859209291242790887558),(1009,564566552341255224669725327508),(1010,1148557009912430780),(1011,136354743689336),(1012,968391031363379333),(1014,70125925758396699048984712),(1015,633902378359595187678180262094),(1016,1148557009912176828),(1021,1148538315999994054),(1022,77078097884011393944461510),(1023,9408961004756541432034),(1025,8449568167941815607444),(1026,15302197301),(1030,16644374613),(1031,16913465512),(1032,139102516477980),(1033,4464621025928227135520),(1038,14093884491596093440062),(1039,1035937876733272169),(1043,1080973873006977129),(1047,1121526065091354820),(1049,9076770979996407218326),(1050,959366237707739270),(1053,1121527164602982497),(1054,1148557009912316094),(1056,436899197472735254),(1057,9224480049372071608498),(1058,9224493560170953719986),(1062,702645111263600673),(1063,9408884439714182586569),(1066,8449581680390569533588),(1067,9445881516149314142367),(1068,972894631594926228),(1069,9408879927867479834831),(1071,1139547611097522392),(1073,9076798002144061571207),(1074,11806353092075787255839),(1076,75264155698215245596508328),(1078,9335137996365948010660),(1082,633902378359608698477062373582),(1085,8892362086054467592393),(1088,1396185707835744278),(1091,1720444884026400823),(1092,170434436251703),(1095,9445818463007429746864),(1096,1148557009912447198),(1097,11806353092076257116189),(1098,534855084371945943980223701127),(1099,77380661380308926557970608),(1100,4990042282019735149658621567631494),(1103,70126147096801536703266948),(1109,76473745681695617137934504),(1111,206716307120201),(1112,119860593524888),(1114,1013429776953188487),(1116,9335174030110970544343),(1117,1585336894332600351),(1118,9187437930889862357145),(1120,9335097462319832539309),(1123,4685981958111478079561),(1127,7859069666459330330756),(1128,119311306784854),(1130,138555109081141),(1131,136354743648309),(1132,14228324473),(1133,15302066297),(1134,7969916788280345002120),(1135,65289853518034010883276933),(1136,74357498236005668642668679),(1141,1540282755446136851),(1145,70125630574459423940616337),(1150,1441256888481579040),(1151,1148554809681158351),(1155,119860593524904),(1161,1035953269896061033),(1162,574473699433001609407595872390),(1164,1112516666678870180),(1165,115457101755155197461012511),(1166,1026930677478531177),(1167,77380439947316950446899353),(1171,810742502202318983),(1173,1860056471401144375),(1175,42041541452770861791971978035911262340),(1179,124809201172684),(1181,139104865198200),(1183,626472924587516475052981395657),(1184,139102516789416),(1186,139102516346908),(1190,139104865755256),(1196,14905446628856040898589),(1201,9335011851584909320245),(1202,139102516478048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2635110,get4 s2635110 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2635110 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2b605682670639 0x29c39a81a50c59 0x213444987d10ae6 0x8442f9837b0bb6) (w 0x14e42468963000e 0xec2f880170be6 0xec20d81e103ba 0x5e265875d03ae)) (q (w 0x5c2fa802f0699 0x7840eb85f10076 0x5e3cf841b0976 0x5c2f1402f8cc6) (w 0x4ae15d891e8213 0x149c3d9824b1009 0x424017817106ae 0x76405a402f802e))) (q (q (w 0x23fc12883c70832 0x4ee0a4819e816b 0x4cc0ec844d124d 0x23fc41783fb0f16) (w 0x6ac25d83c7081a 0x5c32b4147800e 0x56605c87c28293 0x19e20a4c1df0291)) (q (w 0x5242f1416b814e 0x61c0844149802e 0x61e00b866482e7 0x1ffa019c13b0065) (w 0x1c0d584bb0a12 0x32e17180ca8277 0x10340cec74d0529 0x6960b98349030e)))) (q (q (q (w 0x4dc12b800b0065 0x2d411e81470276 0x12ec0ec874d0302 0x5cc00b80070356) (w 0xbc41d840d078e 0x3f2019c4f101a2 0xc0ec892f057e 0xd641a9813b0302)) (q (w 0x5c1e3840d0066 0x48c36e403382e6 0xcc38486eb0d7a 0xce0b98017034a) (w 0x1fc40cb80811161 0x78c460820502a2 0x103441d88ff08de 0xcc2fb8603078e))) (q (q (w 0xbc00b80070356 0x5cc0a48235001a 0x1eb41a481588067 0x39407b801d0faa) (w 0x123410882350466 0x42401781490066 0x6ac1e3803d08aa 0x103416984bb000e)) (q (w 0x50a01ec0170cca 0xb8c01e862101da 0x123400380170cba 0x115401781490066) (w 0xf600b84630cda 0x5c01e883b0cc9 0xb0c103403d805e 0x1e9c03e82fd09d6))))) (q (q (q (q (w 0x10341e3802f0772 0x98a040c3490496 0x1b9422480b590be 0xd240ec80810dc2) (w 0x4240198173002e 0x20ec20683c7007a 0x882040c02f030e 0x76405140d1802e)) (q (w 0x4cc001800f01a2 0x1c0d584bb0102 0xf1c01e8109002e 0x2d201ec187081a) (w 0x20620683c703b2 0xf408481d903dd 0x7a449f828a807b 0x1e0409885328147))) (q (q (w 0x92c01b82d30146 0x5c25d83c71076 0x52411a802f0772 0xd64332841902e6) (w 0x5c019803d0212 0x24fc111878a806f 0x884156825105fe 0xdc1e3840d03b2)) (q (w 0x61c00b81090976 0x5340cf8844807b 0x135c497847505fe 0xac400381ab10be) (w 0x19c420683c7055a 0x424019817303b2 0xc005802f1076 0xf1c206803d0266)))) (q (q (q (w 0x5c01b82b1030e 0x2e25d80070356 0x5c00583530441 0x13ac040400b8212) (w 0x20ec01b82b10066 0xd241258017005e 0xf60c381090016 0xc43e5807b04b9)) (q (w 0x14cc23f83d1105e 0xc0c1258139007a 0x20ec005834910d2 0xab40c383c7081a) (w 0x12ec0198109006e 0xee400b80070356 0x52411a800d005e 0x4240ec8086800f))) (q (q (w 0x22d40444007800e 0x15a2005c2f305d2 0x3c09a40178012 0xdbc1bc802f8026) (w 0x5e00780168063 0xba019c57d11f9 0xba01bc36d06ee 0x75401d403d85e6)) (q (w 0x2061b9829480f7 0x784008408784e6 0x12c40404087810e 0x28e29384d28113) (w 0xbd4127802703f5 0x245400183bc804f 0x1c189805103b2 0x192c128842506b2)))))) (q (q (q (q (q (w 0x188431e86ca816b 0x2f405c8655024e 0x19b433184570bc6 0x149429386570ce6) (w 0x199c33885290a26 0x1fba068c0a7000e 0x13540d482d3068a 0x39625e80071122)) (q (w 0xf1409582cb120d 0x344066832906d6 0x22ea066c32509c6 0x166c066866301da) (w 0x188410781af0ade 0x1d740e680b90caa 0x19cc05384cb0bc6 0x12f419284d301ca))) (q (q (w 0xca401f84e301a2 0x132c11a875c807f 0xdc41d18906819b 0x8d4310804506d2) (w 0x12f417e823e808b 0x1c94169878881a3 0x2504072c4c10756 0x146400f866105fa)) (q (w 0x19cc06c80cd0cde 0xb1207ec0cd0cde 0x3344064109819a 0x3f607e865f0257) (w 0x1984098c4a502c5 0x198409581308267 0x178a098c0cd0cde 0x4ac32f8131067a)))) (q (q (q (w 0x12a40b140fd81fa 0x4d63308131894a 0xdcc06c41378cde 0xd2c2c880448273) (w 0x3f433086bd0cbe 0x19bc0e286550a62 0x26c32f4045819a 0xdcc352413b8256)) (q (w 0x19bc095865f10f6 0x116022813b019a 0x55c43d80fb1225 0x19bc09a80cd0cde) (w 0x8543ef413b819a 0x12412386a90caa 0x173c01282a301d6 0x11433188f3068e))) (q (q (w 0xe041fb82eb01fa 0x4ec1d6862105a2 0x33433781350bc6 0x1cd427b80fc804b) (w 0x6f432a40eb8b62 0x33433780eb042a 0x3f402286630726 0x94066866f099a)) (q (w 0x4d41378158804b 0x197c1a880250c42 0x178c066866f0256 0x1f3c3cc8290804b) (w 0x19bc4a080d8808b 0x12a432f8025019a 0x1fb2012c0cd0cde 0x114024827d0866))))) (q (q (q (q (w 0x942f1826f0672 0x19bc08481630cc2 0x182012c30b019a 0x19842f186410d76) (w 0xc2c066866f02c6 0x9bc44a40458212 0x9412885e300c3 0x19c44a080450006)) (q (w 0x4240b186610672 0x9618580cd0cde 0x11640f807f1239 0x224c11c816112b1) (w 0x3ae1c981e681b3 0x19c204fc09f119d 0x174c123410986f6 0x4ae17e885911be))) (q (q (w 0x934095803511b9 0x1e3426089071066 0x178a095c2fd0672 0x1dac2f141358176) (w 0x129c33284ab0d76 0x1fec095413b8616 0x2f42f1412b8672 0x19bc19c84bd1066)) (q (w 0x49c10f41438276 0x4ac33981430caa 0x199c4198381014e 0x19bc00384bd0796) (w 0x9432b82610276 0x1cd444340258672 0xc2c09d81328287 0x286050803a8267)))) (q (q (q (w 0x241a09dc7ab0a45 0xea0a3c35b075a 0x12c43a541498332 0x27604e803a829b) (w 0xea04ac0950075 0x6fc01d4157834e 0x58e0cb803a82c3 0x47a08bc1170075)) (q (w 0x684041411f8342 0x5ce39c803a8107 0xea0c0c1ed0075 0x20d401d41878e7a) (w 0x6660d0889e832f 0xea0cfc7e90075 0x1bdc01d41a58fc2 0x6a6117803a834f))) (q (q (w 0xea0d5c1a11155 0x68407a41ad84aa 0x6be0d0845881eb 0xea0d8c8bd0075) (w 0x68428741b38876 0x2160d08084836f 0xea04bc1a1012d 0x6840da4195832a)) (q (w 0x6ee0e7803a836b 0xea0d0c1a10779 0x41401d41bd83d6 0x1b8c00386de8077) (w 0x124415c83d6820b 0x74c28641bf8882 0x4120e1c4bf0a22 0x13c2de41058d7a))))))) (q (q (q (q (q (q (w 0x58c2514047808e 0xba401e404f89ba 0xa340dc8510807b 0xcb4427846d083a) (w 0x1314195849f0936 0xce43c641b984ea 0x11b40e141c585fa 0xadc23e8018839f)) (q (w 0x73c38783ff0706 0x1c4c0ae87d70412 0x1c5c17182350d8e 0x3c408788410e4e) (w 0x16543cd83b10df6 0x165c2c2859f0afa 0xb8c1e185990ac2 0x3c42a6871d0e2e))) (q (q (w 0x236c300410f8df6 0x1e435d87e6839f 0x34419983730e36 0x1a941b883690026) (w 0xccc03c86bb06e6 0x1e61b883690026 0x84023809100b9 0xdf414e8429015e)) (q (w 0x12b4383825110aa 0x11e00682fd0e36 0x2be14e80af0425 0x74e17e825110aa) (w 0x1aca057c311015d 0x1a94023417582ea 0x8fc24a800d03a6 0xf40c580d10736)))) (q (q (q (w 0xbf419f800d005e 0x1e41b8836906e6 0xd4321880e807b 0x59c03c8373018e) (w 0xcfc1378333007a 0xd617e823f0992 0xbf4057873b055d 0xdcc249404784de)) (q (w 0xe6c01a80c3008e 0xf419f807905f2 0xd406180470c9a 0x59c17c8079067e) (w 0x11a01ac39b007a 0xe6c01a827d001a 0xf417c8079067e 0xa6c217809a806b))) (q (q (w 0xad400482430482 0xf417c8035001e 0xcfc1b4837100f2 0xf61ce8168806b) (w 0xf3a023c0e91175 0x1e612784410842 0x47a04dc1f70fa1 0xf3c189802d02b6)) (q (w 0x2be24a84971232 0x30e214811707ad 0x23e210808f0549 0x19ba068c0991005) (w 0x109409b4015802a 0x1440c98251054a 0x341a882fd0c96 0x4de15d837e81d3))))) (q (q (q (q (w 0x4da0adc4250cdd 0x192c17f80e90016 0xaf4228400b801a 0x7843aa81150fb2) (w 0xbfc24f825100de 0x2d4337406f81d2 0xbf4006800b0132 0xb2c004400b80de)) (q (w 0x2e255800a80df 0xa8415e82cb002d 0xd4412884290eaa 0x3402882ff093e) (w 0x1ba04cc0e90c96 0x127c15081990f02 0x109417e801480df 0xd44128800b00de))) (q (q (w 0xbfc00680e900a2 0x652005c0990c96 0x19bc330801f094a 0x264005809d016a) (w 0xba005c00d05fa 0xda41b888b50d9a 0x192c0cd804904a2 0x561a8800b04a6)) (q (w 0xa7401b835b026d 0x2ec13b8061065a 0x5ca030c04906a2 0x94400583510956) (w 0x1640f088d480df 0x5403081730852 0xd44129864b0336 0x1bc128800b01a2)))) (q (q (q (w 0xdc0b888d4802b 0x9441a881730596 0xa8202cc00b00de 0x1bc024805902b6) (w 0xd44129864b0336 0x16600a82510016 0x5402c815b0549 0x192c0cd804900de)) (q (w 0x2c1a8825304a2 0xa6c0248242802b 0x16c0d74049854a 0x90c2de810d0542) (w 0x9440b9864b001a 0x10841a8800b04a6 0xdb40b84059802a 0x12417582bb001e))) (q (q (w 0x2c006864b04a6 0x94400a842106a2 0x164007836d11aa 0x12417582bb02e6) (w 0xd4400582530842 0x5400682510c96 0x10fc03e400b80de 0xd8a00ac37f126e)) (q (w 0x2352024c421027e 0xc6202cc483088a 0x12542558059027e 0x2154010805d0092) (w 0xbac00a82ff06da 0xa6c15d82f905f6 0x108400582510542 0xddc1b680148093)))))) (q (q (q (q (q (w 0x215202cc87b0842 0x9440298021036a 0x120c22988d480a7 0x8401682a507ae) (w 0x8635d842104a2 0x34010807711a9 0x9c08f40218d76 0x7ec210851b02de)) (q (w 0x7ec152802311aa 0x841ad837f026e 0x94401a827500b2 0x8625580490842) (w 0x12ac011c00b0c01 0x14b40578444804f 0xb62108251010e 0xe5421f8525090d))) (q (q (w 0xa1c14b82d3005a 0x840138007122a 0x8621082510092 0x12c03c85bb06fd) (w 0x215414981a1093e 0x840018097010a 0xe210800b04a2 0x66412282eb00ad)) (q (w 0x9440068301002e 0xbac10040218842 0x4fc02e4027801e 0xa8414d836305f6) (w 0x21540498243021a 0x9c005800d0042 0x1084001837906de 0x14c047402184a2)))) (q (q (q (w 0x944001836f0042 0x6b415740038842 0xdbc24f8017004e 0x34050837910aa) (w 0x94400181b30842 0xa6c17c8014802f 0x3412182ab055e 0x94400181b30842)) (q (w 0xbd40314015802e 0x127c0c34017804e 0x5c00a4021835a 0x1084001802104a2) (w 0x541b6880e802b 0x120c0ab83d6802f 0x121401d402789a6 0xe402080170186))) (q (q (w 0xacc0318495004e 0x21540d9800d0042 0x1084001801505fe 0x12c2f1401784a2) (w 0xacc00580170542 0x6cc0068021002a 0x5e12884210006 0x215400b815706c5)) (q (w 0x1084001801505fe 0x180c00f85f28007 0x2c0018339094a 0x5e10c86fc802b) (w 0x872010c1490945 0xc00a830b0512 0x561b988d48007 0x1aec0cf80950335))))) (q (q (q (q (w 0x6a409140278006 0x824113823703ee 0x195c078862f107a 0xb600f866f019a) (w 0x49c11b81f709dd 0x33432b80f1005a 0x2fa016c01f0cde 0xe641e820900ce)) (q (w 0xe433986c3072d 0x195c07880070cce 0xe3400f866f019a 0x9a413580648073) (w 0x151c2e3831f0ab6 0xee10780ab072e 0x1fc42028203089d 0x12e441e85130fca))) (q (q (w 0xd3c2a1803b0ce6 0x5fc0bd865d0ac6 0x32c0f981f503f2 0xe432a872110ca) (w 0x199c3348621071a 0x33432b80f1000e 0xe623c801f0cde 0x24740228331120d)) (q (w 0x14841d0403b903e 0x198401d88268083 0x1294084403b8262 0x1261b08940808b) (w 0x1294338836d0075 0x49c06c86668077 0xa9c0f884c504c2 0xb1c0a3867902b2)))) (q (q (q (w 0x60412482bf1282 0xcf4252867105fa 0x16c42d085b90afa 0x1b1427882df0b0e) (w 0x166c022860b01e2 0x3ac31080b90b6e 0x198c32e8669099a 0x19842f186590272)) (q (w 0x1952029c4ab0262 0xe041c3815d03e2 0x19b431088130722 0x14c33980490e66) (w 0x16dc2be859b05be 0x196433484cd0b72 0x129433881310cc2 0x198c07885e30cba))) (q (q (w 0x14e022860b0272 0x15e1c083ad02a9 0x5640678261051d 0x11c31080b901f2) (w 0x9f404883e70492 0x166c07e894100ae 0x14c2db86570b0e 0x178c19e803b099a)) (q (w 0x18bc32e80450c16 0x4c433081390cc6 0xee09984a50ce2 0xf2c022c3ad1281) (w 0xcba023c03b0cde 0xbf40238045007e 0xec33784bd0676 0x2fc3d980c6807f)))))))) (q (q (q (q (q (q (q (w 0x182c33c800507e6 0x195c1bd87e30fb6 0x188425e82fd019a 0xdb445c841f007e) (w 0x11601d866f0676 0x27c0cb83f30c15 0xec33780cd0cae 0xb8c3a4891a808f)) (q (w 0xe4c02380450cda 0x195c003866701da 0x188401d866f019a 0xda022c65d007e) (w 0x124289805381ca 0xdcc33180450ce6 0xec337833b05fa 0x18bc24c812a808b))) (q (q (w 0x2154332405786ee 0x19cc1c9804703a2 0x19b4331802500ae 0x199c02284f3006a) (w 0xbf40668657000e 0xec33784bd0676 0x19e2012c03f0c42 0x218c1dc83b7026a)) (q (w 0x13c417e84bd004a 0x19bc19d836d007e 0xda01fc9650076 0xfc33980490756) (w 0xcec17e802510c6 0x4ec01d866f097a 0x532012c03b0cde 0x20401fc5e30076)))) (q (q (q (w 0x26a022c03b0cde 0xf22023c20f0156 0x19042518313079a 0x38403580d30106) (w 0x250416c84d5000e 0x7343a688910972 0x4ec41e82270e96 0x11ea024c03b0cde)) (q (w 0x12407b85cf003a 0x29c31085790ac2 0x7dc04d80471126 0x178c0e6874b0caa) (w 0x94330874d07ee 0x33432b80f101aa 0x19b422a883d0412 0x4ec448894108ce))) (q (q (w 0xec33780450cc6 0x1261a985e2803b 0x7601d866f003a 0x12601d80490cdd) (w 0x1494269841f0245 0x19bc0e685e280af 0xb401c40598076 0x199c40e85c70afa)) (q (w 0x19cc09d8661000e 0x11433180250f5a 0x195c00e8059024e 0x7601d866f019a) (w 0x15c3d981ab1009 0x1242f1801d0cda 0x19bc09d80250cc2 0x19bc09d88110076))))) (q (q (q (q (w 0x2c2f1401d8076 0x224c0fb87b2805b 0x171c1bd857d0c16 0x199c108881d0bc6) (w 0xe040668657000e 0x195401d866f003a 0x13ba01cc3730cc6 0x11c31040458076)) (q (w 0xddc305856d01e2 0x1984066865706f6 0x7401d866f004a 0xe433980450093) (w 0xe632a83730cc6 0xe405f802d1009 0x13ea016c03b0cde 0x33432b8673024e))) (q (q (w 0xb432e801d0702 0x1c33380250cc2 0xb602c803b0cde 0x1ecc1b980490cc5) (w 0x195401d866f005a 0x121a016c5e300b2 0x10fc4a082cd05ae 0x19b4292801d083e)) (q (w 0x48c01d866f005a 0x19c200ec0250cc2 0x76110801d007e 0xbda012c2111125) (w 0x76c00e4005800a 0xe61b9829e805b 0x11a01dc0c10039 0x24ac2b9403f81ce)))) (q (q (q (w 0x11e0e4801c808b 0x1a417880550039 0x253416d879b021e 0x29c49d861b01ee) (w 0x2e437880b70d42 0x15625286008093 0x7202bc4230039 0x3fc00e405982c2)) (q (w 0x3bc1e1405d873a 0x72c00e406185ce 0x115c0a1857280c7 0x19e0e085f280cb) (w 0x105c00e406b8996 0x1de07b80e280df 0x7203cc4270039 0x45c00e407d825a))) (q (q (w 0x20e094801c8103 0x72042c1e10039 0xddc06d40878862 0x2461bb8498811f) (w 0xba049c84d0be9 0x1d4204ac3a50756 0x15c0cd40978846 0x22e4216801c8133)) (q (w 0x27600682408137 0x37a04fc4ab034d 0x4340cd8097035e 0x25e2af8477013a) (w 0x6c42c0801f0b79 0x157c04e80970302 0x14ac2c9800d048a 0x25e04b803a8143)))))) (q (q (q (q (q (w 0x292055c15f0209 0xeac0dc40a58982 0x2d60038874815f 0x70a05bc0350939) (w 0x62400e40bb800e 0x3060c6801c817f 0x72061c4110039 0x107400e40c78852)) (q (w 0x33e0c7801c8197 0x72068c1830039 0x13400e405b80b6 0x12e025801c809b) (w 0x72069c1410039 0x1ec00e40d98232 0x25c05085bc803b 0x25e04083d280f7))) (q (q (w 0x43404b84b100f5 0x1ec22d8099013a 0x26625f87fc80f7 0xfaa04bc057012d) (w 0x66c230800d0486 0x66c0378565021a 0x2e4368832c813b 0x2fc06881508143)) (q (w 0x36e1b4802e81a3 0x14a06fc04b0541 0x3643d2405385fa 0x134a061c0c3078e) (w 0xc5400b40d980f2 0x9c200bc0850df6 0x47424740e18596 0x20c23240e388ce)))) (q (q (q (w 0x4c03d40e580de 0x1242004c009001e 0x3e02b8443017e 0x13041ce814f1131) (w 0x96c06280e08027 0x101411883e702da 0x2cc0f880c900f6 0x10406e82fd029e)) (q (w 0x137419b803d020e 0x13040a982d30a0e 0xb4c009403d873a 0xbf419b81530a1a) (w 0x216406d4041873a 0xdc4004407b834a 0x2ce19b85a506d2 0x7200bc0170dd1))) (q (q (w 0x32646c80bf8956 0x225a06dc0590bcd 0x2040df800905de 0x17d2073c52100ae) (w 0x1de40174017802e 0x16c1a387fb015e 0x542057c2750196 0x58c1d9404f809e)) (q (w 0x3ae1d4800881d3 0x4f2076c4a50375 0x13041bb80950122 0xb8c01440ef801a) (w 0x14fc064837b109a 0x2fc09780bf0bfe 0x3e61ef89588053 0x17d405f80290bdd))))) (q (q (q (q (w 0xa605f85e9017e 0xddc04a80910655 0xce400682fd0982 0x66c025829c8123) (w 0x6cc01881370ece 0x93419c800d033e 0x294255802f805e 0xa40e280910a6e)) (q (w 0x22014c0c90996 0xddc1b0803186da 0x12ac06480ed0097 0x12ac07640958052) (w 0x4c0a982d30a2e 0xbf42608029066e 0x82014c09f0192 0x9c3b384db0792))) (q (q (w 0xcac255819f005e 0xce40e2809110c6 0xbf42608029006a 0xda010c00d0192) (w 0xdc064402990b6 0x2222017c4ab01da 0x15c405d83350412 0xbc2dc846d04f6)) (q (w 0x130400e85e7099a 0x324255802105fa 0x1ea017c4ab034e 0xcdc0a7815308d6) (w 0x1ee00682fd0982 0x52404e807d11c1 0xf4c3d384db1086 0x30c04083c7071e)))) (q (q (q (w 0x1ec01783f70cf6 0x8407d84ab00b2 0x32417e84c109e2 0x12ac0d380948043) (w 0x6f4041804e805f 0x1a94006831b078e 0xbf4260802f0956 0xbe06480210096)) (q (w 0x10140168005036d 0x38c0708057018a 0x141c1ba84dd01a2 0x4c020846701ba) (w 0x41c01a804b05fa 0x2cc2608153066e 0x172002c00d0a42 0x134038402d801a))) (q (q (w 0x3c08081b700be 0x8b410d81f101a2 0x41c00282250456 0x59429080410166) (w 0x13040a9814f050a 0xd417e802d06ea 0x1c2002c00d066e 0x38c069825f0056)) (q (w 0x3441f3810101ce 0x37426e81a5007a 0x141c1ba8005034e 0x59414282a908ce) (w 0xb400980b70082 0xcdc0a781530166 0xbc2908035020e 0xbf426080210096))))))) (q (q (q (q (q (q (w 0x22002c00d0192 0x141d583a506ee 0x129425581bb0192 0x260238600800b) (w 0x2142f3400f80c6 0x8601188d68027 0x92011c0850be1 0xb6350802b80ca)) (q (w 0xbe0fb80450049 0x103a01ec4b501e5 0xdec14f4041896e 0x10fc447879a808b) (w 0x8d408980c100ae 0x1361bd88d48097 0x542027c3610f35 0x340284059801a))) (q (q (w 0x36006818480a3 0x180201ac035053d 0x19e401b405d8e7e 0x17a032c2fd00bf) (w 0xc5446882fd098a 0x234414f405f8172 0x11c0164071862a 0xaa016c1f70c02)) (q (w 0xb4387402b83ee 0xdc0b58768805b 0x1b8c17e87330c56 0x12dc26081f70c02) (w 0x19e4047403780e2 0x130437182fd0942 0x1a8425b8601017a 0xb438e8071006e)))) (q (q (q (w 0x186c46a87170df6 0x17c371402d80ba 0x12c425b862b0e36 0xa201bc60107e6) (w 0x12dc46a86e305fa 0x186c01b871d00e2 0xa601686fb00ba 0xac38e80ef11a9)) (q (w 0xa7c38786010e2e 0x1bec02e802902ee 0x282016c6010c36 0x1c741f9862b0f76) (w 0x16c06580af0ef2 0x18041a38289062a 0x174014802d04ea 0x1c6a014c61b0df6))) (q (q (w 0xa4016c4b10072 0xa402588d68053 0x12dc46a86e30d6a 0x4441dd886c806f) (w 0x159c01781a30702 0xe60fb80250aea 0x6045808d0001 0x12d438380570071)) (q (w 0x15cc09287290002 0xfcc10880250c3e 0x1b1c18a804f0e3a 0x3c40fb80290c02) (w 0xa7c258871b0c36 0x1bea01cc0370003 0xb63878039005a 0x234433c808f11a9))))) (q (q (q (q (w 0x132405e82fd062a 0xb435086010942 0x2c43cd402d853e 0x12dc30f86e30242) (w 0x13c14f40398e3a 0xb40fb80290072 0xdc30d86fb01e2 0x1804037817711aa)) (q (w 0xa7c00a802d0052 0x18040008176805b 0x637d80370e1e 0x1d6c3ec80510f89) (w 0x13141a380b9074e 0xfcc02e40378f32 0x18ac37d861b0e3a 0xa40168001006e))) (q (q (w 0x1f6408540378c02 0x26438a87fb093e 0x420a8275006e 0x180401683470052) (w 0x1b8a000c02d006a 0x625b8001009a 0x12dc000833b0be1 0xb606680008053)) (q (w 0xac2ed837b0f29 0xb42f4800f0bce 0x1c2fc85ff0c0a 0x1e52007c7710002) (w 0xa4000851300a6 0x14a007c771001e 0x29c032402b8a26 0x84439585711102)))) (q (q (q (w 0x1aac34d86f50dfe 0x1e406c80630146 0x1be401e84bd000e 0xd52015c02b06e6) (w 0xb625e80790146 0x10201ac4b50e01 0xa4007802b005a 0x21400081dd0002)) (q (w 0x7dc012400f8002 0xae06685e88053 0x1e5419d809b03b9 0x4042800f0002) (w 0x3e00a86fa8003 0xba00ac93b0e35 0x8441ed402d8716 0xb400a861a805f))) (q (q (w 0x1c7402e80010de2 0x5630081770962 0x167a004c0090d41 0x1e6c17288570066) (w 0x166c03040338a2a 0x1c5c0bf823b0af6 0x7dc07880150066 0xce46a86d900ba)) (q (w 0x13e201bc0770f35 0x1c5c17180370412 0x1241c081f701e2 0x1b8c01985d70c02) (w 0xde36c805d0d7a 0xbc403480730235 0x14541bb879b001a 0x35400a8037019e)))))) (q (q (q (q (q (w 0x1b8c01985d701ee 0x3646a86010d7a 0x13840d1801b01ad 0x52c0a2808d096a) (w 0x2b4106820b02fa 0x1b4449823b11d6 0x15f42a5845f0e4e 0xb8c1e0859f0b2a)) (q (w 0x215a00dc1f701e2 0x14543cd87830412 0x3400d871711aa 0x3c400a87130d8e) (w 0x1a8435e86e303ee 0x437886d900ba 0x22006c601008e 0x174006862b007e))) (q (q (w 0x186a004c0010de2 0x8446a8009008a 0x1af4371800f053e 0x22006c0630013) (w 0x231c07a400f810a 0x17fc004800100d6 0x400b86050bde 0x56007800903ba)) (q (w 0xe041c6851f0bb9 0xb8c07a819109aa 0x1c9c2c280188043 0x17a42ca859702fe) (w 0x224422a83c30ad6 0x17a200cc3ff05c6 0x641c085fb0036 0x179c01085eb01ea)))) (q (q (q (w 0x4004806b0bfe 0x407a806a8033 0x1d42e6401b8012 0x1e140bc817f0086) (w 0xb6408182cf0ad6 0x22443e480b508aa 0x13542898381071a 0xffc2f4819105c6)) (q (w 0xb8c0e3801b04ca 0x64000800900d6 0xaa00ac5ff002a 0x176c004801501e2) (w 0x400b800f0bde 0x540078770802b 0x24000806a801f 0x181400583fc802b))) (q (q (w 0x6635e838b0dce 0x2ac07a800b0069 0x2e00480070002 0x115c10885bf0051) (w 0x2c004875d091a 0x4c0048019052a 0x2e00780150012 0x1c6434f81f7005d)) (q (w 0xa2400c800b02ea 0x1d72005c015001e 0x672005c00b01e2 0xa24004821d010e) (w 0x34007800b0d7a 0x2142ed400b8962 0x5a005c00b0012 0x17e2005c00b0002))))) (q (q (q (q (w 0x42003c007010a 0xa541b9800d810a 0xdec00584b10012 0x22005c009052a) (w 0x2e258800b001a 0xddc44884670061 0x240428944801b 0x18c2f3802d0ee2)) (q (w 0x1d7400480850c0a 0x24011800100ce 0x460428786801f 0x15242ee841301d5) (w 0x19c1bb800d0702 0x1dc4004800b0002 0x19c00382650022 0x3c3ae80850002))) (q (q (w 0x1e00480230012 0x2142f780030bed 0x1c004800b096a 0x5a001c0090046) (w 0xc00480010112 0x12ac35e80090046 0xe140f282a68003 0xe07882df0d8a)) (q (w 0x3a2003c0010039 0x25c3d380590002 0xf1c0de807f01ca 0x180a004c001098a) (w 0x9dc06f400b800e 0x9440138339018e 0x3e411c400d8002 0x8440498003004a)))) (q (q (q (w 0x15f42d0859b0452 0x16e42d885b70bb6 0x2a42fc84cd06f6 0x17ac1b980090bea) (w 0x17bc00286050bf6 0x400f85f3001a 0x24c16f815c8007 0xc5c35f837b0bb6)) (q (w 0x17fc2fd85eb0bea 0x1430285e90422 0x15f41b9801f0be6 0x166c2d887350b72) (w 0x69c2ff88af0b6e 0x17cc00685ef0006 0x4003800b003e 0xe000800701b6))) (q (w 0x1804002c0010075 0x152001c003000e 0xe0028003000e 0xc00e88d90c01) (w 0x73a000c0050002 0x28001000e 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h58 h64 h92 h110
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2635110 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1539,Z2655,(R Z3937 u12 12)⟩,⟨(R u65 Z447 65),Z1811,Z2893,Z4040⟩,⟨Z824,(R u121 Z2100 121),Z3245,Z4141⟩,⟨Z1214,Z2382,Z3645,Z1214⟩⟩,⟨⟨(R u65 Z63 65),Z1589,Z2685,(R Z3963 u20 20)⟩,⟨Z504,Z1868,(R u121 Z2944 121),Z4062⟩,⟨Z936,Z2197,Z3298,Z936⟩,⟨Z1288,Z2416,Z3784,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),Z2791,Z4000⟩,⟨Z554,(R u101 Z1937 101),(R u121 Z3037 121),Z4088⟩,⟨(R u92 Z1035 92),Z2255,Z3322,(R u92 Z1035 92)⟩,⟨(R u92 Z1423 92),(R (R Z2460 u44 44) u64 64),Z3881,(R u92 Z1423 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1765,Z2837,(R Z4024 u20 20)⟩,⟨Z772,Z2025,Z3155,Z4119⟩,⟨(R u21 Z1130 21),(R u101 Z2316 101),Z3521,(R u21 Z1130 21)⟩,⟨(R u92 Z1440 92),(R Z2619 u59 59),(R Z3921 u12 12),(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1553,Z2664,Z3942⟩,⟨Z459,Z1818,Z2907,Z4044⟩,⟨(R u85 (R u65 Z862 65) 85),Z2112,Z3259,Z4146⟩,⟨Z1221,Z2387,Z3663,Z1221⟩⟩,⟨⟨(R u65 Z67 65),Z1596,Z2689,Z3971⟩,⟨Z528,(R u101 Z1889 101),(R u58 (R u57 Z2949 57) 58),Z4068⟩,⟨Z969,Z2214,Z3303,Z969⟩,⟨(R Z1339 u122 122),Z2424,Z3823,(R Z1339 u122 122)⟩⟩,⟨⟨Z176,Z1712,Z2796,Z4010⟩,⟨Z592,(R u37 Z1970 37),(R u121 Z3041 121),Z4098⟩,⟨(R u85 Z1062 85),Z2259,Z3337,(R u85 Z1062 85)⟩,⟨(R u92 Z1428 92),Z2537,(R Z3895 u12 12),(R u92 Z1428 92)⟩⟩,⟨⟨Z335,Z1782,Z2841,(R Z4028 u20 20)⟩,⟨Z781,Z2042,Z3193,Z4124⟩,⟨Z1154,(R u110 Z2356 110),Z3569,Z1154⟩,⟨(R u85 Z1487 85),Z2639,(R Z3925 u12 12),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1560,Z2677,Z3948⟩,⟨Z489,(R Z1843 u44 44),Z2911,Z4048⟩,⟨Z883,(R u110 Z2161 110),Z3263,Z4153⟩,⟨Z1228,Z2391,Z3722,Z1228⟩⟩,⟨⟨(R u65 Z71 65),Z1600,Z2693,Z3983⟩,⟨Z539,(R u101 Z1895 101),(R u58 (R u57 Z2953 57) 58),Z4074⟩,⟨Z982,Z2220,Z3310,Z982⟩,⟨(R u92 Z1369 92),Z2428,Z3858,(R u92 Z1369 92)⟩⟩,⟨⟨Z182,Z1752,Z2803,Z4016⟩,⟨(R Z668 u69 69),(R u101 Z1995 101),(R u92 Z3097 92),Z4104⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2264,Z3384,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1432 92),(R Z2589 u122 122),Z3903,(R u92 Z1432 92)⟩⟩,⟨⟨Z402,Z1797,Z2851,(R Z4032 u20 20)⟩,⟨Z793,Z2047,Z3211,Z4130⟩,⟨(R u85 Z1166 85),(R u110 Z2366 110),Z3579,(R u85 Z1166 85)⟩,⟨Z1496,Z2644,(R Z3929 u12 12),Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1583,Z2681,Z3957⟩,⟨Z498,Z1855,(R u121 Z2939 121),Z4055⟩,⟨Z925,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3294,Z4164⟩,⟨(R u121 Z1271 121),Z2409,Z3761,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨Z545,(R u101 Z1932 101),(R u121 Z3026 121),Z4080⟩,⟨Z1018,Z2251,Z3317,Z1018⟩,⟨Z1384,Z2435,Z3864,Z1384⟩⟩,⟨⟨Z186,Z1757,Z2812,(R Z4020 u20 20)⟩,⟨(R u110 Z715 110),(R u101 Z2000 101),(R u121 Z3138 121),Z4111⟩,⟨(R u85 Z1107 85),Z2269,Z3458,(R u85 Z1107 85)⟩,⟨(R u92 Z1436 92),Z2594,Z3916,(R u92 Z1436 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1801,Z2859,Z4036⟩,⟨Z809,Z2054,(R (R Z3236 u59 59) u64 64),Z4137⟩,⟨Z1182,(R u110 Z2373 110),Z3617,Z1182⟩,⟨Z1514,Z2648,(R Z3933 u12 12),Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1541,Z2658,(R Z3938 u12 12)⟩,⟨(R u65 Z449 65),Z1813,Z2899,Z4041⟩,⟨Z826,(R u121 Z2102 121),Z3251,Z4143⟩,⟨Z1215,Z2383,Z3652,Z1215⟩⟩,⟨⟨(R u65 Z64 65),Z1591,Z2686,Z3964⟩,⟨Z505,Z1869,(R (R u121 Z2945 121) u122 122),Z4063⟩,⟨Z954,Z2201,Z3299,Z954⟩,⟨(R (R Z1309 u25 25) u28 28),Z2417,Z3787,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),Z2792,Z4002⟩,⟨Z556,(R u110 (R u101 Z1939 101) 110),(R u121 Z3038 121),Z4090⟩,⟨Z1038,Z2256,Z3323,Z1038⟩,⟨(R u92 Z1424 92),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3883,(R u92 Z1424 92)⟩⟩,⟨⟨(R Z322 u5 5),Z1770,Z2838,(R Z4025 u20 20)⟩,⟨Z775,Z2028,Z3158,Z4121⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3524,(R u21 Z1131 21)⟩,⟨(R u92 Z1441 92),Z2626,(R (R Z3922 u12 12) u20 20),(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1554,Z2674,(R Z3943 u20 20)⟩,⟨Z465,Z1824,Z2908,Z4045⟩,⟨(R u85 (R u65 Z868 65) 85),Z2117,Z3260,Z4147⟩,⟨Z1223,Z2388,Z3668,Z1223⟩⟩,⟨⟨(R u65 Z68 65),Z1597,Z2690,Z3978⟩,⟨Z531,(R u101 Z1890 101),(R u58 (R u57 Z2950 57) 58),Z4070⟩,⟨Z971,Z2217,Z3305,Z971⟩,⟨Z1341,Z2425,Z3829,Z1341⟩⟩,⟨⟨Z177,Z1726,Z2797,Z4011⟩,⟨(R u92 Z594 92),(R u101 Z1985 101),Z3052,Z4100⟩,⟨(R u85 Z1064 85),Z2260,Z3339,(R u85 Z1064 85)⟩,⟨(R u92 Z1429 92),Z2541,Z3896,(R u92 Z1429 92)⟩⟩,⟨⟨Z344,Z1785,Z2842,(R Z4029 u20 20)⟩,⟨Z786,Z2043,(R u110 Z3198 110),Z4125⟩,⟨(R u85 Z1156 85),(R u110 Z2358 110),Z3570,(R u85 Z1156 85)⟩,⟨(R u85 Z1488 85),Z2641,(R Z3926 u12 12),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1563,Z2678,Z3949⟩,⟨Z492,(R Z1844 u44 44),(R u121 Z2935 121),Z4049⟩,⟨(R Z906 u20 20),(R Z2167 u122 122),Z3291,Z4156⟩,⟨Z1230,Z2392,Z3756,Z1230⟩⟩,⟨⟨(R u1 Z102 1),Z1601,Z2695,Z3984⟩,⟨Z542,(R u101 Z1898 101),(R u58 (R u57 Z2954 57) 58),Z4075⟩,⟨Z983,Z2221,Z3314,Z983⟩,⟨(R u92 Z1370 92),Z2429,Z3860,(R u92 Z1370 92)⟩⟩,⟨⟨Z183,Z1753,Z2804,(R Z4017 u20 20)⟩,⟨(R Z669 u69 69),(R u101 Z1996 101),(R Z3099 u122 122),Z4106⟩,⟨(R u85 Z1103 85),Z2265,Z3388,(R u85 Z1103 85)⟩,⟨(R u92 Z1433 92),(R Z2591 u122 122),Z3910,(R u92 Z1433 92)⟩⟩,⟨⟨Z403,Z1798,Z2855,(R Z4033 u20 20)⟩,⟨Z797,Z2048,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4133⟩,⟨(R u85 Z1168 85),(R u110 Z2367 110),Z3614,(R u85 Z1168 85)⟩,⟨Z1500,Z2645,(R Z3930 u12 12),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1586,Z2682,Z3958⟩,⟨Z500,Z1865,(R u121 Z2940 121),Z4056⟩,⟨Z927,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3295,Z4165⟩,⟨(R u121 Z1274 121),Z2413,Z3762,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3994⟩,⟨Z547,(R u110 (R u101 Z1933 101) 110),(R u121 Z3027 121),Z4082⟩,⟨(R u92 Z1020 92),Z2252,Z3318,(R u92 Z1020 92)⟩,⟨Z1393,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3868,Z1393⟩⟩,⟨⟨Z187,Z1758,Z2813,(R Z4021 u20 20)⟩,⟨Z749,Z2011,(R u121 Z3143 121),Z4115⟩,⟨(R u85 Z1109 85),(R u110 (R u101 Z2304 101) 110),Z3467,(R u85 Z1109 85)⟩,⟨(R u92 Z1437 92),Z2613,(R Z3918 u12 12),(R u92 Z1437 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1808,(R Z2884 u64 64),Z4037⟩,⟨Z811,Z2056,(R (R Z3237 u59 59) u61 61),Z4138⟩,⟨Z1191,(R u110 Z2374 110),Z3618,Z1191⟩,⟨Z1519,Z2649,(R Z3934 u12 12),Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1544,Z2659,(R Z3939 u12 12)⟩,⟨(R u65 Z450 65),Z1814,Z2901,Z4042⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2106 121),Z3252,Z4144⟩,⟨Z1217,Z2385,Z3654,Z1217⟩⟩,⟨⟨(R u65 Z65 65),Z1592,Z2687,Z3966⟩,⟨Z506,Z1870,(R u58 (R u57 Z2947 57) 58),Z4066⟩,⟨Z956,Z2205,Z3301,Z956⟩,⟨(R u92 Z1325 92),Z2420,Z3789,(R u92 Z1325 92)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u101 (R u65 Z1703 65) 101),Z2794,Z4004⟩,⟨Z558,(R u110 (R u101 Z1940 101) 110),(R u121 Z3039 121),Z4096⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2257,Z3325,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1425 92),Z2486,Z3884,(R u92 Z1425 92)⟩⟩,⟨⟨(R Z323 u5 5),Z1773,Z2839,(R Z4026 u20 20)⟩,⟨Z777,Z2029,(R u110 Z3187 110),Z4122⟩,⟨(R u21 Z1133 21),(R u101 Z2320 101),Z3543,(R u21 Z1133 21)⟩,⟨(R u85 Z1475 85),Z2630,(R Z3923 u12 12),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1558,Z2675,Z3944⟩,⟨Z476,(R Z1839 u44 44),Z2909,Z4046⟩,⟨(R u85 (R u65 Z873 65) 85),Z2152,Z3261,Z4150⟩,⟨Z1226,Z2389,Z3716,Z1226⟩⟩,⟨⟨(R u65 Z69 65),Z1598,Z2691,(R Z3981 u20 20)⟩,⟨Z532,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58),Z4071⟩,⟨Z972,Z2218,Z3307,Z972⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2426,Z3830,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z179,Z1749,Z2798,Z4012⟩,⟨(R u92 Z597 92),(R u101 Z1986 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4102⟩,⟨(R u85 Z1066 85),Z2261,Z3341,(R u85 Z1066 85)⟩,⟨(R u92 Z1430 92),Z2570,Z3897,(R u92 Z1430 92)⟩⟩,⟨⟨Z346,Z1788,Z2849,(R Z4030 u20 20)⟩,⟨Z787,Z2044,(R u110 Z3204 110),Z4126⟩,⟨(R u85 Z1157 85),(R u110 Z2361 110),Z3572,(R u85 Z1157 85)⟩,⟨(R u85 Z1490 85),Z2642,(R Z3927 u12 12),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1572,Z2679,Z3950⟩,⟨Z495,Z1845,(R u121 Z2936 121),Z4052⟩,⟨Z922,Z2170,Z3292,Z4157⟩,⟨(R u121 Z1265 121),Z2399,Z3758,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1606,(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨Z543,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2955 57) 58),Z4076⟩,⟨Z1016,Z2222,Z3315,Z1016⟩,⟨(R u92 Z1372 92),Z2430,Z3861,(R u92 Z1372 92)⟩⟩,⟨⟨Z184,Z1754,Z2806,(R Z4018 u20 20)⟩,⟨Z671,(R u101 Z1997 101),(R u121 Z3132 121),Z4107⟩,⟨(R u85 Z1104 85),Z2266,Z3412,(R u85 Z1104 85)⟩,⟨(R u92 Z1434 92),(R Z2592 u122 122),Z3911,(R u92 Z1434 92)⟩⟩,⟨⟨Z404,Z1799,Z2856,Z4034⟩,⟨Z804,Z2049,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4134⟩,⟨(R u85 Z1170 85),(R u110 Z2368 110),Z3615,(R u85 Z1170 85)⟩,⟨Z1503,Z2646,(R Z3931 u12 12),Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1587,Z2683,Z3960⟩,⟨Z501,Z1866,(R u121 Z2941 121),Z4057⟩,⟨Z929,(R (R Z2195 u44 44) u59 59),Z3296,Z4166⟩,⟨(R u121 Z1277 121),Z2414,Z3763,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1656,(R u101 (R u85 Z2746 85) 101),Z3996⟩,⟨Z548,(R u101 Z1934 101),(R u121 Z3028 121),Z4084⟩,⟨(R u92 Z1026 92),Z2253,Z3319,(R u92 Z1026 92)⟩,⟨(R u92 Z1421 92),(R (R Z2457 u44 44) u46 46),Z3875,(R u92 Z1421 92)⟩⟩,⟨⟨Z188,Z1760,Z2814,(R Z4022 u20 20)⟩,⟨Z756,Z2016,(R u121 Z3144 121),Z4116⟩,⟨(R u85 Z1110 85),(R u110 (R u101 Z2307 101) 110),Z3491,(R u85 Z1110 85)⟩,⟨(R u92 Z1438 92),(R (R Z2615 u49 49) u59 59),(R Z3919 u12 12),(R u92 Z1438 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1809,(R Z2885 u64 64),Z4038⟩,⟨Z813,(R u121 Z2093 121),Z3239,Z4139⟩,⟨Z1197,(R u110 Z2376 110),Z3619,Z1197⟩,⟨Z1530,Z2652,(R Z3935 u12 12),Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1550,Z2661,Z3940⟩,⟨Z455,Z1817,Z2906,Z4043⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2109 121),Z3258,Z4145⟩,⟨Z1218,Z2386,Z3658,Z1218⟩⟩,⟨⟨(R u65 Z66 65),Z1595,Z2688,Z3968⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2948 57) 58),Z4067⟩,⟨(R Z959 u20 20),Z2211,Z3302,(R Z959 u20 20)⟩,⟨(R u92 Z1328 92),Z2421,Z3821,(R u92 Z1328 92)⟩⟩,⟨⟨Z174,(R u101 (R u65 Z1704 65) 101),Z2795,Z4008⟩,⟨Z559,(R u37 Z1969 37),(R u121 Z3040 121),Z4097⟩,⟨(R u85 Z1060 85),Z2258,Z3333,(R u85 Z1060 85)⟩,⟨(R u92 Z1427 92),(R u121 Z2516 121),Z3886,(R u92 Z1427 92)⟩⟩,⟨⟨Z334,Z1774,Z2840,(R Z4027 u20 20)⟩,⟨Z780,Z2031,(R u110 Z3192 110),Z4123⟩,⟨(R u21 Z1142 21),(R u101 Z2322 101),Z3564,(R u21 Z1142 21)⟩,⟨(R u85 Z1482 85),Z2636,(R Z3924 u12 12),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1559,Z2676,Z3946⟩,⟨(R Z481 u12 12),(R Z1842 u44 44),Z2910,Z4047⟩,⟨(R u85 (R u65 Z875 65) 85),(R u110 Z2154 110),Z3262,Z4151⟩,⟨Z1227,Z2390,Z3719,Z1227⟩⟩,⟨⟨(R u65 Z70 65),Z1599,Z2692,(R Z3982 u20 20)⟩,⟨(R Z534 u12 12),(R u101 Z1894 101),(R u58 (R u57 Z2952 57) 58),Z4072⟩,⟨Z980,Z2219,Z3308,Z980⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2427,Z3854,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z180,Z1750,Z2802,Z4014⟩,⟨Z613,(R u101 Z1987 101),(R u92 Z3096 92),Z4103⟩,⟨(R u85 Z1068 85),Z2263,Z3352,(R u85 Z1068 85)⟩,⟨(R u92 Z1431 92),(R Z2588 u122 122),(R Z3900 u20 20),(R u92 Z1431 92)⟩⟩,⟨⟨Z401,Z1796,Z2850,(R Z4031 u20 20)⟩,⟨Z792,Z2045,(R Z3206 u122 122),Z4128⟩,⟨(R u85 Z1159 85),(R u110 Z2362 110),Z3578,(R u85 Z1159 85)⟩,⟨(R u85 Z1493 85),Z2643,(R Z3928 u12 12),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1582,Z2680,Z3953⟩,⟨Z497,Z1851,(R u121 Z2937 121),Z4054⟩,⟨Z924,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3293,Z4162⟩,⟨(R u121 Z1268 121),Z2401,Z3760,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3988⟩,⟨Z544,(R u37 Z1911 37),(R u58 (R u57 Z2956 57) 58),Z4078⟩,⟨(R u92 Z1017 92),Z2250,Z3316,(R u92 Z1017 92)⟩,⟨(R u92 Z1375 92),Z2432,Z3863,(R u92 Z1375 92)⟩⟩,⟨⟨Z185,Z1755,Z2811,(R Z4019 u20 20)⟩,⟨(R Z697 u46 46),(R u101 Z1998 101),(R u121 Z3137 121),Z4110⟩,⟨(R u85 Z1105 85),Z2268,Z3427,(R u85 Z1105 85)⟩,⟨(R u92 Z1435 92),(R Z2593 u122 122),Z3915,(R u92 Z1435 92)⟩⟩,⟨⟨(R u1 Z408 1),Z1800,Z2858,Z4035⟩,⟨Z808,Z2050,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4136⟩,⟨(R u85 Z1171 85),(R u110 Z2372 110),Z3616,(R u85 Z1171 85)⟩,⟨Z1512,Z2647,(R Z3932 u12 12),Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1588,Z2684,Z3962⟩,⟨Z503,Z1867,(R u121 Z2942 121),Z4061⟩,⟨Z930,(R (R Z2196 u41 41) u59 59),Z3297,Z4167⟩,⟨Z1282,Z2415,Z3764,Z1282⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1672 1) 37),Z2790,Z3998⟩,⟨Z550,(R u110 (R u101 Z1936 101) 110),(R u121 Z3036 121),Z4086⟩,⟨(R u92 Z1029 92),Z2254,Z3321,(R u92 Z1029 92)⟩,⟨(R u92 Z1422 92),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3880,(R u92 Z1422 92)⟩⟩,⟨⟨Z285,Z1761,Z2829,(R Z4023 u20 20)⟩,⟨Z771,Z2022,(R u121 Z3150 121),Z4117⟩,⟨(R u85 Z1111 85),(R u110 (R u101 Z2310 101) 110),Z3501,(R u85 Z1111 85)⟩,⟨(R u92 Z1439 92),(R (R Z2616 u49 49) u59 59),(R Z3920 u12 12),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z446 65),Z1810,Z2887,Z4039⟩,⟨Z814,(R u121 Z2096 121),Z3242,Z4140⟩,⟨Z1202,(R u110 Z2379 110),Z3620,Z1202⟩,⟨Z1533,Z2653,(R Z3936 u12 12),Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
