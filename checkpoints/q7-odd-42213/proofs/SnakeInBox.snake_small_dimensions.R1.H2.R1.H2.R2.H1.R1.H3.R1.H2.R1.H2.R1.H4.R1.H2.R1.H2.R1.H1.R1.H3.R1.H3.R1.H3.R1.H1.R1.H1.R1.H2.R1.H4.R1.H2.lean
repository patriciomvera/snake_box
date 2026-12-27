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
private def s2635110 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087801408) (lf 155655) (lf 155655)) (lf 12684992677) (lf 123709085573321) (lf 17114800375)) (node (node (lf 918828892453707908) (lf 16643981419) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819292311) (lf 1794203) (lf 3293453)) (node (lf 47832446984199) (lf 105015911309471) (lf 1044961022799544484) (lf 3514795)) (node (lf 123705863954577) (lf 57729259970569) (lf 132507057823949) (lf 1376291))) (node (node (node (lf 1409392645) (lf 14228676692) (lf 1409392645) (lf 1409392645)) (lf 11879702671) (lf 8855446076609906966672) (lf 16846119099)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 123159531061404) (lf 3211559)) (node (lf 1269787) (lf 12953575585) (lf 9076870068535266394310) (lf 3424633)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 140203773452495) (lf 16644333688))) (node (node (node (lf 2617434119) (lf 13422788680) (lf 2617434119) (lf 2617434119)) (lf 106114751783057) (lf 14564368533) (lf 9445881521099733975230)) (node (lf 12013756563) (lf 68723839311917) (lf 140202833862875) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 112713432342661) (lf 66528037642313) (lf 86871082516496)) (node (lf 127005338427527) (lf 7315496973) (lf 141303419363565) (lf 1925288))) (node (node (node (lf 4899086345) (lf 125359358771296) (lf 4899086345) (lf 4899086345)) (lf 1482805) (lf 9076798001593970114710) (lf 3162371)) (node (lf 117110136348821) (lf 35738356211743) (lf 1843297) (lf 3244363)) (node (lf 6509830175) (lf 56630687883271) (lf 128108474212521) (lf 136349911810076)) (node (lf 1417379) (lf 14966972615) (lf 2056403) (lf 15772057652)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 123709085573265) (lf 17114783975)) (node (node (lf 113810124972175) (lf 17046683755) (lf 113810124972175) (lf 113810124972175)) (lf 16711606453) (lf 14698569883) (lf 3277077)) (node (lf 118208171532423) (lf 140200551833775) (lf 61029942616135) (lf 3506535)) (node (lf 864779649745649808) (lf 12101532526851584983048) (lf 1080994218401956012) (lf 12215148598))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 14698586323) (lf 210015244632158)) (node (lf 7674638256168252833928) (lf 16845889723) (lf 53332690034719) (lf 3195179)) (node (lf 1286173) (lf 9445602264933595480224) (lf 9076870068535266164902) (lf 3539321)) (node (lf 8412526040113757855906) (lf 12175328519692063703106) (lf 9372026984762366017742) (lf 12080971828))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 1761367) (lf 141304358969585)) (node (lf 1946329107) (lf 106115557187741) (lf 123710025162911) (lf 3408193)) (node (lf 7010483411371519295630) (lf 125908377247941) (lf 128108608659625) (lf 105562780467216)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 141303419347121) (lf 17047027838))) (node (node (node (lf 110512261111943) (lf 15033401440) (lf 110512261111943) (lf 110512261111943)) (lf 12685058213) (lf 123709622509769) (lf 3252619)) (node (lf 954862087519248530) (lf 69823216705591) (lf 193520556703776) (lf 3391829)) (node (lf 4362346525) (lf 127008023060679) (lf 136904835670185) (lf 11275583518)) (node (lf 1925295) (lf 16040714383) (lf 1728691) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 15772155968) (lf 1597575) (lf 1597575)) (lf 3288719375) (lf 114912724066449) (lf 16577650871)) (node (node (lf 1187857) (lf 16644014200) (lf 1187857) (lf 1187857)) (lf 16711688373) (lf 15101239501) (lf 3473689)) (node (lf 963870386419851410) (lf 9371810785588751548590) (lf 1612349146718330918) (lf 3285391)) (node (lf 1368227) (lf 128106595147973) (lf 69826438291535) (lf 14228414548))) (node (node (node (lf 13221601413) (lf 1597564) (lf 13221601413) (lf 13221601413)) (lf 35737416622097) (lf 14698569875) (lf 141304358985967)) (node (lf 1812127763) (lf 1548349) (lf 69825498701903) (lf 3326251)) (node (lf 10537361549) (lf 1630403) (lf 66527500755045) (lf 3416479)) (node (lf 56628540203047) (lf 1695939) (lf 1974385) (lf 1597608))) (node (node (node (lf 13355901063) (lf 14228095060) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497320616) (lf 1540282755446259734) (lf 141304358904001)) (node (lf 3556941829) (lf 864795044787683484) (lf 122610245099679) (lf 3547567)) (node (lf 8191210140627843072142) (lf 7822338331541218279556) (lf 136904835915977) (lf 9664692240)) (node (lf 11342766217) (lf 1941709) (lf 8892402629997261095088) (lf 13087703092))) (node (node (node (lf 110512261177481) (lf 131956697071716) (lf 110512261177481) (lf 110512261177481)) (lf 34638307581975) (lf 136904298930389) (lf 3350935)) (node (lf 5838659603) (lf 106115691405495) (lf 17248821409) (lf 3490135)) (node (lf 53330676293661) (lf 118211393151111) (lf 1958123) (lf 109961766567966)) (node (lf 3288703013) (lf 62128917192783) (lf 991317) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 132506252353737) (lf 17249018073)) (node (lf 97316510998665) (lf 136352328237224) (lf 123159933780172) (lf 3522845)) (node (lf 153933775552532) (lf 1441187619047702576) (lf 131407143526599) (lf 3482023)) (node (lf 99517413531813) (lf 119311039013001) (lf 132507192058063) (lf 15436374118))) (node (node (node (lf 7231862348606289805445) (lf 126457259802696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446929) (lf 14295916741) (lf 141304358756543)) (node (lf 14161191059) (lf 35738221977645) (lf 69825364418591) (lf 3391797)) (node (lf 10537312397) (lf 42336097181701) (lf 66527500755017) (lf 3441023)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 15033761888))) (node (node (node (lf 1140924423) (lf 131955757547606) (lf 1140924423) (lf 1140924423)) (lf 12550856883) (lf 8191327264458147414166) (lf 1157564758855909568)) (node (lf 99516339626131) (lf 35738356244535) (lf 140202699579551) (lf 3457353)) (node (lf 35736342749213) (lf 47834058006599) (lf 132506789388489) (lf 98966515908636)) (node (lf 15637749897) (lf 14027448519) (lf 2023651) (lf 123157382692916))) (node (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 170427993604118) (lf 6376087579) (lf 3547567)) (node (lf 5838659591) (lf 140200686117047) (lf 1876069) (lf 3408225)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 68727060930661) (lf 131951999451166)) (node (lf 11879686309) (lf 62128917192777) (lf 1024053) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109964048269376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 132505178595529) (lf 16712130791)) (node (node (lf 9961593105864873598982) (lf 16644923512) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12282290327) (lf 14967070931) (lf 3211535)) (node (lf 100615985488019) (lf 140200551866551) (lf 1062975421309026468) (lf 3539297)) (node (lf 106113677893777) (lf 57729796874249) (lf 132507057823917) (lf 1376419))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 8855446076609906933904) (lf 1144052309766652090)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 1826911) (lf 3227943)) (node (lf 87421711769747) (lf 17248559295) (lf 9076870068535266394278) (lf 3449251)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 140203773452463) (lf 1015843))) (node (node (node (lf 4765048839) (lf 139651399532616) (lf 4765048839) (lf 4765048839)) (lf 97318390276241) (lf 119311307415701) (lf 9445881521099197104318)) (node (lf 14161240211) (lf 68723839311901) (lf 123710025195679) (lf 3522871)) (node (lf 86441664369572614550765582) (lf 125908377215173) (lf 132506789404901) (lf 10939924496)) (node (lf 127005875298439) (lf 12249124497688531337228) (lf 132507192107217) (lf 16107503728))) (node (node (node (lf 9740205138888510980100) (lf 15772418144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1387141674136010772) (lf 123709622509781) (lf 3187075)) (node (lf 117110136283269) (lf 69823350956087) (lf 193520556818512) (lf 3293515)) (node (lf 53328528793617) (lf 118211393167559) (lf 136905372803273) (lf 10469998620)) (node (lf 1532077) (lf 16040714439) (lf 2056371) (lf 131953475846196)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 132505178595473) (lf 17114783959)) (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (lf 16711688375) (lf 15101288661) (lf 3375385)) (node (lf 118209782210711) (lf 140200551833759) (lf 61029942616103) (lf 3178861)) (node (lf 1008911880453062800) (lf 12101532530700077023240) (lf 1957999) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 16643981379) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 14295916691) (lf 210015244632126)) (node (lf 1204243) (lf 12550824091) (lf 53332690001999) (lf 3244331)) (node (lf 10478020867438799962132) (lf 565315) (lf 9076870067985174806694) (lf 3187075)) (node (lf 8412490009117514285188) (lf 1695949) (lf 8855513644349823500462) (lf 12215189558))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 106114751733905) (lf 188022797295686) (lf 141304358969569)) (node (lf 5704425491) (lf 103916399665309) (lf 140202833862863) (lf 3440961)) (node (lf 8191075032088930599054) (lf 117111747289221) (lf 136905372803303) (lf 13087408144)) (node (lf 11342766245) (lf 14027432077) (lf 132507057660081) (lf 100067638165556))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 12148056213) (lf 136904298930391) (lf 3260675)) (node (lf 954862087519248516) (lf 69823216672815) (lf 17248821471) (lf 3359063)) (node (lf 6509830173) (lf 118210990497927) (lf 893035) (lf 98966650126366)) (node (lf 1925307) (lf 8781650092566125265038) (lf 1126035161941164210) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 131954281152576) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 132506252353741) (lf 2039929)) (node (node (lf 44533509398537) (lf 139654620758136) (lf 44533509398537) (lf 44533509398537)) (lf 16711590057) (lf 15101239453) (lf 3490073)) (node (lf 963870385950048390) (lf 9371810785588751483038) (lf 1612345848116068390) (lf 3375473)) (node (lf 1466531) (lf 110514274869385) (lf 69826438291503) (lf 14362632278))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 62126769446959) (lf 8043744303020015894674) (lf 141304358953199)) (node (lf 10134659219) (lf 35738222026805) (lf 53332689936415) (lf 3457327)) (node (lf 12684861595) (lf 1728707) (lf 57731273498697) (lf 3539325)) (node (lf 56628540137479) (lf 1794255) (lf 62129856716849) (lf 13423149128))) (node (node (node (lf 13356032135) (lf 139652204838996) (lf 13356032135) (lf 13356032135)) (lf 12282405043) (lf 1540282755446259734) (lf 141303956250849)) (node (lf 5704425477) (lf 864795044787617948) (lf 140202699612319) (lf 3227973)) (node (lf 8191210140077751713934) (lf 8412634141899923931268) (lf 136904835915945) (lf 139647641436176)) (node (lf 11879653541) (lf 1679501) (lf 9445818464106941382832) (lf 109963242962996))) (node (node (node (lf 756683911430455428) (lf 136354743648356) (lf 756683911430455428) (lf 756683911430455428)) (lf 1396149973036613654) (lf 136903762026697) (lf 3416479)) (node (lf 3691241495) (lf 106115691405471) (lf 9445746397715736690848) (lf 3211615)) (node (lf 4362346513) (lf 127007486173319) (lf 1925347) (lf 117658348077086)) (node (lf 4094042157) (lf 53331750395977) (lf 991285) (lf 125356540198966)))) (node (node (node (node (lf 1409359877) (lf 13422362691) (lf 1409359877) (lf 1409359877)) (lf 91277957943850287122137102) (lf 123709085524113) (lf 1153058410315186392)) (node (lf 114909770817677) (lf 4228358203) (lf 123159933780124) (lf 3490079)) (node (lf 153933104447496) (lf 1441187619047702560) (lf 131407143526567) (lf 3539313)) (node (lf 95119098552453) (lf 128107668906121) (lf 132507192058031) (lf 1925283))) (node (node (node (lf 1105927) (lf 15772221512) (lf 1105927) (lf 1105927)) (lf 11216124826914795126800) (lf 14295916693) (lf 140204578824383)) (node (lf 10403111059) (lf 35738221977629) (lf 69825364353055) (lf 3522869)) (node (lf 12684861581) (lf 97926681115943859833552900) (lf 66528037642341) (lf 3506559)) (node (lf 127005875314855) (lf 1679437) (lf 13577312605488510795824) (lf 15302197348))) (node (node (node (lf 4899020807) (lf 136353804124246) (lf 4899020807) (lf 4899020807)) (lf 12282388627) (lf 9076798002144061571222) (lf 1157564758855778496)) (node (lf 117108525670547) (lf 35738356244511) (lf 140202699514015) (lf 3490121)) (node (lf 53328528793629) (lf 56630687899719) (lf 132506789388457) (lf 105563585773596)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 2023635) (lf 125356405981236))) (node (node (node (lf 95117487743109) (lf 136354877866086) (lf 95117487743109) (lf 95117487743109)) (lf 1396149973036613654) (lf 1827035) (lf 3383707)) (node (lf 5838921751) (lf 106115691307167) (lf 128108474179749) (lf 3440993)) (node (lf 88521357631633) (lf 8486466157489704943750) (lf 68727060930637) (lf 136350046027806)) (node (lf 12685025453) (lf 53331750363153) (lf 827477) (lf 136351656640566))))) (node (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 114912858284177) (lf 16712130775)) (node (node (lf 87420906365063) (lf 1015915) (lf 87420906365063) (lf 87420906365063)) (lf 9076653868811560468630) (lf 16846151899) (lf 3522833)) (node (lf 118208171532435) (lf 140200551866527) (lf 1062977070777794724) (lf 3359079)) (node (lf 123705863938193) (lf 12101532530700077023300) (lf 132507057627309) (lf 12080021539))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 8855446076609772716176) (lf 208915598770236)) (node (lf 7674638256168252850316) (lf 12819325107) (lf 53332690034775) (lf 3309863)) (node (lf 102815008792731) (lf 17248559281) (lf 8781695141208057757862) (lf 3473785)) (node (lf 125906229436549) (lf 8560262142083443769480) (lf 131407143362735) (lf 1335420))) (node (node (node (lf 9597689991) (lf 117661971955796) (lf 9597689991) (lf 9597689991)) (lf 132503030833321) (lf 14295802005) (lf 9445881518900173848766)) (node (lf 7748434236364146507923) (lf 68723570745373) (lf 123710025162959) (lf 3277117)) (node (lf 105014166282391) (lf 117111478853765) (lf 136904835916005) (lf 11275468816)) (node (lf 6715398561535624495238) (lf 14027432133) (lf 141303419363537) (lf 16644374648))) (node (node (node (lf 92918464454791) (lf 131956428636256) (lf 92918464454791) (lf 92918464454791)) (lf 12148170917) (lf 119311441764553) (lf 3195139)) (node (lf 810733704834072708) (lf 69823350956079) (lf 193520556818464) (lf 3342667)) (node (lf 53330676293663) (lf 127007486189767) (lf 136905372803241) (lf 139648446742556)) (node (lf 1925293) (lf 13893165199) (lf 1859795) (lf 136351522422836)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 123709085556937) (lf 16577781975)) (node (node (lf 783713206245908614) (lf 16107143280) (lf 783713206245908614) (lf 783713206245908614)) (lf 16711606441) (lf 15101288605) (lf 3408153)) (node (lf 118209782145159) (lf 140200551768223) (lf 61029808136231) (lf 3309933)) (node (lf 319523) (lf 12101532530700077006856) (lf 69826572574823) (lf 1597603))) (node (node (node (lf 10000375941) (lf 16644595832) (lf 10000375941) (lf 10000375941)) (lf 16040452239) (lf 14698602707) (lf 210015244501054)) (node (lf 1543675923) (lf 16845856923) (lf 69825498701911) (lf 3260715)) (node (lf 10478020867438799962124) (lf 581699) (lf 1908841) (lf 3219847)) (node (lf 1368103) (lf 1679555) (lf 9372026984762365821102) (lf 12886278208))) (node (node (node (lf 13355835527) (lf 131955623329876) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 188022797295638) (lf 141304358969537)) (node (lf 1946329093) (lf 106115557073053) (lf 123710025097375) (lf 3506497)) (node (lf 8191210140627843104918) (lf 125907840311429) (lf 132506789404873) (lf 123154966773776)) (node (lf 92919941079177) (lf 1679557) (lf 9445818464107210014928) (lf 105565196386356))) (node (node (node (lf 110510650499205) (lf 126459138850916) (lf 110510650499205) (lf 110510650499205)) (lf 846776247694688404) (lf 136903762043081) (lf 3293443)) (node (lf 1237015) (lf 69823216672799) (lf 15101272273) (lf 3424599)) (node (lf 35736342732817) (lf 127007083520135) (lf 909419) (lf 105563719991326)) (node (lf 1053944579064430754) (lf 1712209) (lf 1024121) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 123709085556881) (lf 25233924200)) (node (node (lf 82209907356971112272592904) (lf 17046683772) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 16711688361) (lf 15101173917) (lf 3522841)) (node (lf 963870386419851398) (lf 1581121) (lf 131407277777095) (lf 3441009)) (node (lf 1859747) (lf 119310502125705) (lf 110621361574202983892762670) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 1744981) (lf 141304358887647)) (node (lf 10403094675) (lf 35738222026781) (lf 69825498701855) (lf 3178801)) (node (lf 10805813397) (lf 1859779) (lf 66528037642343) (lf 3359103)) (node (lf 10847144907794593103878) (lf 1925327) (lf 62129722499121) (lf 14228455508))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550840499) (lf 122610110881991) (lf 141303956250817)) (node (lf 5704687637) (lf 864795044384964764) (lf 140202699579599) (lf 3375433)) (node (lf 1318945) (lf 8412670172895966150788) (lf 128108608430249) (lf 86871887822876)) (node (lf 11342749833) (lf 15906480269) (lf 9445818463007429755056) (lf 116560312827956))) (node (node (node (lf 900812293645844612) (lf 15301836900) (lf 900812293645844612) (lf 900812293645844612)) (lf 170428463505446) (lf 136904298930377) (lf 3449251)) (node (lf 5838725143) (lf 140200686117051) (lf 15504023779) (lf 3318163)) (node (lf 6509830161) (lf 127008023044231) (lf 2056427) (lf 123155906297886)) (node (lf 3288702989) (lf 62128917192781) (lf 1024101) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 13423370312) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 132505178546321) (lf 17114816731)) (node (lf 114910844690577) (lf 4228341787) (lf 123159933714588) (lf 3522847)) (node (lf 153933775552520) (lf 1441187619047604256) (lf 127008828350631) (lf 3252619)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 140203907735759) (lf 16107462768))) (node (node (node (lf 2617319431) (lf 131954818023496) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 117112149942421) (lf 9445881521099734106334)) (node (lf 12013723795) (lf 68723839311925) (lf 105784551419033653416149022) (lf 3359031)) (node (lf 6936696433977169445004) (lf 117111747322053) (lf 62129454227529) (lf 3539327)) (node (lf 127004935774343) (lf 5436448781) (lf 13577312605488242360368) (lf 15436415078))) (node (node (node (lf 1140924421) (lf 14362312790) (lf 1140924421) (lf 1140924421)) (lf 12550824083) (lf 9076770979996205891734) (lf 1157564758318907584)) (node (lf 117110136283283) (lf 69823350956091) (lf 9371954918371161194702) (lf 3539273)) (node (lf 2214846481) (lf 47833655336967) (lf 136904835899593) (lf 117658213859356)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 2023603) (lf 126455917625396))) (node (node (node (lf 95118293082253) (lf 15436054630) (lf 95118293082253) (lf 95118293082253)) (lf 12282388647) (lf 1794259) (lf 3178761)) (node (lf 47832446984211) (lf 140200686117039) (lf 1062977070778040516) (lf 3473761)) (node (lf 106113677910173) (lf 1646665) (lf 68727060930605) (lf 10604216350)) (node (lf 11879686285) (lf 62127843385361) (lf 827445) (lf 12214829110))))) (node (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 132506252353743) (lf 16712130743)) (node (node (lf 113809185431687) (lf 1925244) (lf 113809185431687) (lf 113809185431687)) (lf 12282405033) (lf 14967070875) (lf 3227925)) (node (lf 118209782145171) (lf 105015642808479) (lf 1892455) (lf 3457383)) (node (lf 123708011454621) (lf 12101424440460528091144) (lf 1080994218402152652) (lf 12080930868))) (node (node (node (lf 10000343173) (lf 15302418532) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 14430150867) (lf 2089087)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 69825498701915) (lf 3162411)) (node (lf 102814874558611) (lf 17248559265) (lf 9076843046387410583718) (lf 3506553)) (node (lf 6641602578041397330052) (lf 8560262142083443753096) (lf 140203773255855) (lf 17046986878))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (lf 106114751766673) (lf 972894631594852500) (lf 9408965512754617893054)) (node (lf 1220629) (lf 95509714816837451367415836) (lf 140202833862871) (lf 3375425)) (node (lf 105014031999119) (lf 125907571875973) (lf 128108608659657) (lf 98965710602256)) (node (lf 8486285992611741450374) (lf 1712333) (lf 141303419347153) (lf 1376380))) (node (node (node (lf 110510650499207) (lf 136354475212896) (lf 110510650499207) (lf 110510650499207)) (lf 12148170901) (lf 136903762043093) (lf 3227907)) (node (lf 954848892909928580) (lf 69823350956063) (lf 1585320401457250336) (lf 3457357)) (node (lf 2214830097) (lf 113812943986823) (lf 132506789159081) (lf 10940039198)) (node (lf 1532079) (lf 16040845519) (lf 1859763) (lf 12080611380)))) (node (node (node (node (lf 1335431) (lf 12885778496) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 132505178579145) (lf 16577781943)) (node (node (lf 927837190414786694) (lf 139654083887216) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953493673) (lf 14698586269) (lf 3424537)) (node (lf 819742003734659206) (lf 7084410014100092207262) (lf 1612349146718330950) (lf 3211631)) (node (lf 1351843) (lf 114912455614661) (lf 69826572574799) (lf 13423108168))) (node (node (node (lf 11074117765) (lf 1015875) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 14430134419) (lf 1720444884026638398)) (node (lf 1812111379) (lf 9224227824150620029082) (lf 53332690001951) (lf 3309867)) (node (lf 10478020867438799912972) (lf 1614019) (lf 62129454243941) (lf 3391869)) (node (lf 30239724199943) (lf 1794253) (lf 9372022478413690945710) (lf 1376323))) (node (node (node (lf 11208417415) (lf 136353669906516) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 188022327394326) (lf 141304358904033)) (node (lf 3557007381) (lf 103915996946589) (lf 140202699612375) (lf 3522881)) (node (lf 8191210140627843104910) (lf 125908377182341) (lf 132506789404841) (lf 136349106503696)) (node (lf 11879653543) (lf 15906480325) (lf 9445818464107210014896) (lf 12080144436))) (node (node (node (lf 110512261111941) (lf 15772450916) (lf 110512261111941) (lf 110512261111941)) (lf 1499191) (lf 123709622493385) (lf 3326211)) (node (lf 3691175955) (lf 69823216607263) (lf 17248821457) (lf 3473751)) (node (lf 53328528777233) (lf 127008023109831) (lf 1941739) (lf 13087522846)) (node (lf 1417261) (lf 53331750412361) (lf 991333) (lf 116560447045686)))) (node (node (node (node (lf 873787397950718084) (lf 12885917760) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 132505178579089) (lf 17249018089)) (node (lf 114908697059469) (lf 105565331554472) (lf 14295867549) (lf 3391773)) (node (lf 1543675913) (lf 35738356260913) (lf 128108608413863) (lf 3457393)) (node (lf 10773348923200854310916) (lf 128106595147913) (lf 140203907735783) (lf 15302156388))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 186922681532436) (lf 141304358887615)) (node (lf 12013707411) (lf 68723839311931) (lf 69825364451359) (lf 3211569)) (node (lf 12684894365) (lf 1613893) (lf 62129454243913) (lf 3383707)) (node (lf 96218610196615) (lf 1794243) (lf 13577312605488510992464) (lf 14362673238))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 9076798002144061571270) (lf 1157564758855909600)) (node (lf 83418980840616371454885892) (lf 1564735) (lf 122609976598687) (lf 3424585)) (node (lf 2214846493) (lf 1630279) (lf 136905372803301) (lf 11275567132)) (node (lf 11879653513) (lf 1695823) (lf 2056439) (lf 117659824472116))) (node (node (node (lf 9887652997286160605188) (lf 139653278580836) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 170428463505430) (lf 1008925627905638600) (lf 3514795)) (node (lf 3691175943) (lf 106115691372719) (lf 8634112179769926238370) (lf 3375457)) (node (lf 6510092321) (lf 7896134315035445444742) (lf 1941613) (lf 125354929586206)) (node (lf 7315267629) (lf 53331750395921) (lf 1024085) (lf 12214689846)))) (node (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 8855446076609906966728) (lf 17114816699)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 119860996178076) (lf 3178789)) (node (lf 153933775536136) (lf 1441187618913386528) (lf 131407143297191) (lf 3375481)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 140203907735727) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 136352864600136) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 14564368581) (lf 9445881521099734106302)) (node (lf 14161207443) (lf 35738221912093) (lf 123710025195735) (lf 3424567)) (node (lf 1302559) (lf 125907840344261) (lf 66527500738633) (lf 85771570872336)) (node (lf 127005875364007) (lf 7315497029) (lf 13577312604388730732592) (lf 1376363))) (node (node (node (lf 4899020805) (lf 139652339056726) (lf 4899020805) (lf 4899020805)) (lf 6863008549520194945170) (lf 9076798002144061472918) (lf 1157561459784024256)) (node (lf 117108525670533) (lf 35738356211759) (lf 8265145767599913156766) (lf 3195211)) (node (lf 4362346527) (lf 56630687948871) (lf 136904835899561) (lf 123155772080156)) (node (lf 1433773) (lf 14027448463) (lf 2056419) (lf 12080472116))) (node (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 12819292327) (lf 2056411) (lf 3227913)) (node (lf 47832447049751) (lf 140200686117023) (lf 1062977070778040484) (lf 3490145)) (node (lf 123705863954589) (lf 57729259986953) (lf 110016382146554406048989228) (lf 139648580960286)) (node (lf 15906250925) (lf 62128917192721) (lf 696373) (lf 139650191573046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225e0ac82e10635 0x1bea44cc35b0895 0x18b244dc68f0e46 0x80c09e489d85da) (w 0xbf40f642018402 0x1bac22842f585ea 0xbf608e868b0cf6 0x12bc228489f895e)) (q (w 0x182c26a84569143 0x229639b86ea9147 0x1a2c453c7370d79 0x464455c2771153) (w 0x1cba457c0d5115b 0x1a7c0cb472f8e62 0x65e00186610cc6 0x46234fc22d011d))) (q (q (w 0x163431548b181f6 0x20404380a29167 0x178431e40878772 0x229434548b58bb6) (w 0x18b245cc44d116f 0x22ee37686750e72 0x116a45ec0ff04ed 0x18341bc48bf8c16)) (q (w 0x1cd2460c45908b6 0x75413648c38e6e 0x12e445d844c918b 0x176c22f48c781fe) (w 0x13141b1845988b2 0x23261a2844688bf 0x3d445048cb81c6 0xbcc17d81ec9143)))) (q (q (q (w 0x1f4c23987d485e7 0x11cc40242fb8fca 0x1a5a466c8151006 0x193440b46978e62) (w 0x1b7a468c895119f 0x1cdc37b46df8e5a 0x139c46ac73511a7 0x109c26c88be91af)) (q (w 0x1f5c3b587d50fd2 0x236e29a85bc91b3 0x1b3433b86ff09cd 0x1c1c38c86ee91bb) (w 0x1ba639886e88ddf 0x112c383c8d30dd5 0x23861b4852691bf 0x1b34471c7010dfd))) (q (q (w 0x239e1b4845c91cb 0x7b2474c8d70c59 0x63c0cc819f10de 0x23b61b5845891d7) (w 0x1b1a477c2e30c59 0x229c36348f18e6e 0x23d618e827511e7 0x86610c821704e9)) (q (w 0x1b8a389c7370e25 0x7741d486af0dea 0x23e606e801691ef 0x1ac247dc36b002d) (w 0xee2358c1dd0ce2 0xe9247ec48f092e 0x1ae247fc3a3078a 0x20b400b47318e62))))) (q (q (q (q (w 0xdac22e482d8f42 0x240e18181ec9203 0x23ea478c8f10e69 0x1c8c39048fb8662) (w 0x1c12482c6cb0e43 0x1abc0ee47058e6e 0x1c4e38987348d5f 0x1cd623d83cd0771)) (q (w 0x1132483c8f11165 0x1bdc484c67b0dd6 0x1d9c3b780169217 0x7140f3825e8ecf) (w 0x1dbe0c882950522 0x20da486c8f30635 0x5c1a7890f8bea 0x11fc42085eb017a))) (q (q (w 0x64422383cd0772 0x17f441b49119076 0x38c01987d30a02 0x24440598017006a) (w 0x244621381911182 0x243a47cc0e311f1 0xf441e6884109fa 0x244441d847b0772)) (q (w 0x180c1988377106a 0x20ee28e851700a6 0xb4c1d3802904d9 0xee400b833d078e) (w 0x243e2f484290856 0x95c488c47f0bd5 0xd1419e80170772 0x243e47c890f088e)))) (q (q (q (w 0x1272489c1bb0f6d 0x111c47e834b08fe 0x1cd639a84468697 0x225c139c8f304e5) (w 0xb8c47a491585c2 0x245e171827491eb 0x9d2460c7351181 0x1ed248cc2e3121a)) (q (w 0x121c26e491b8376 0x5260a8814907c2 0x17aa243c3430a01 0x23f4487491d8c42) (w 0xa240e281df03ce 0x11cc0c882910526 0x2f405b88c0921f 0x109c13e82970ede))) (q (q (w 0x19340f3862284fb 0x1dbe0c88297038a 0x112a460c33111f9 0x112e36086770de2) (w 0x247e17184ad04ea 0x1ce4376c7230dd9 0x248e173831c9243 0x1bec492c7230dad)) (q (w 0x1afa494c38b124f 0x24ae39c86bf8e46 0x1622496c62d04ea 0x24be27e8501040a) (w 0x24ba469c8d30d79 0x23543164931869e 0xb9c25a88e89267 0x52c153831091d3)))))) (q (q (q (q (q (w 0x19c433742a782a2 0x19be12b80c48623 0x138a338c2590bd5 0x1bc249ac73b11c6) (w 0x24e636089378e02 0x24b205dc0bb0225 0x139a49dc4b505da 0x239418d493d87f2)) (q (w 0x13924a0c4e5127f 0x29c3a448df91be 0xfe4274494382ea 0xf642c283b8928b) (w 0x161619885d30b9e 0x251e2e981ff0b99 0x22844a4c70709c9 0x115430d494b82c2))) (q (q (w 0x119c30d44558c8a 0x253e2fc87d4929b 0x9fc0e28293129a 0x14c0c884550446) (w 0xa4c2fc87d692a3 0x1914111827f038a 0x186c239837707c2 0x6441988951108a)) (q (w 0x1f4051495180a6 0x18416187470eb2 0x1a2c363811d0636 0x3ec13d86bd0cf6) (w 0x254e2fc87cb0fa6 0x254e4a985f90f99 0x254c0aa81771285 0x71414981cf03a2)))) (q (q (q (w 0x88c13f82ff03da 0x18f4322861f05ae 0xed41f283d907c2 0x6b40c8833106ee) (w 0xed64a8844900a6 0x1b0433b86f1089d 0x3ec0d6894384f6 0x25560bd80a692a7)) (q (w 0x9e24abc2930f69 0x256637886770d82 0x1914251895b88a2 0x1fbc07d895305ae) (w 0xed4239891b035a 0x147c4a883570c36 0x137a1dac6030a2e 0x191431f83e10c3a))) (q (q (w 0xf8424184de9237 0xaa4152863d0bd6 0x9fc0e28295061e 0x11241da891b0446) (w 0x644270860312a2 0x147428f851700a6 0x8740e781c4876b 0xed62fb83b48907)) (q (w 0x246226fc61f03d9 0x201c48dc177057a 0x71414982950fae 0x244c0d681910fe2) (w 0x1fc40dc87b68fe3 0x256a3f8c05310be 0x12b43d5891381f6 0x244a4a8c7c906ae))))) (q (q (q (q (w 0xa2c4a84953895a 0x247c3d54951835a 0x256e0d683570f5a 0x227a4aec4730f65) (w 0x17e43d4489f81ea 0x1fc44a8895b0512 0x1b6e38086da92a3 0x1f2a4a8c9510f91)) (q (w 0x1faa4adc91f0bf2 0x256e256895b1226 0x33c3a989550ec9 0x1a2c08e811900c2) (w 0xf6435e877f0cf6 0x210c13c84af07ca 0x5dc07d891306ee 0x20643ff87e908e6))) (q (q (w 0x73c0e8895b10a6 0x25440dd8293052a 0x6b41ab83310fe2 0x145c301861b00a6) (w 0x1f5448d88048fe3 0x6ec14982950fde 0x19e434a4913835a 0x214c48987b492a3)) (q (w 0x145c30187f1129a 0xfb427443b5876a 0x19a433380028fe3 0xed62fb83b48ccf) (w 0x1b0a334c42d1239 0x6e40f649138cf2 0x1aee33c86ba92b7 0x13a24afc2950f51)))) (q (q (q (w 0xfe41c24961924e 0x1aae35581dc92c7 0x7b2370c6e10751 0x1c5a4b2c2cf0596) (w 0x16fc37e87178e32 0x249c1c2496789d2 0x25a6324888c924f 0xa4c3e3496b912a)) (q (w 0xa4c2ff87e892db 0xa403a496f8f92 0x1b6638c86d880eb 0x30412f49718d22) (w 0x25ce4b8811e8183 0x25d633d86bd122d 0x1d124bbc6cb0639 0x19e4381497980c2))) (q (q (w 0x1d6a33cc6c309d2 0x1a32361c17702d6 0x198400146e98dd2 0x25b43f346618cc6) (w 0x1f1a3adc5ff0cc7 0x17dc3ad496d852a 0x3ec4ac844e92f7 0x113a4bec7fd12b3)) (q (w 0x3ec458897f916e 0x260e4b688169303 0x252a4c2c16b09c9 0x15d426f494b895e) (w 0x261e269864689bf 0x26260d680fb04f1 0x1f2244fc161113d 0x1c8c347498b8376))))))) (q (q (q (q (q (q (w 0x4644c7c6cb131b 0x264e170827a9323 0x9ea241c1910905 0x11cc1bb499585ae) (w 0x266602f811e932f 0x139a4cdc6f709d1 0x8dc0cb45b38b66 0x742fe80ef01ee)) (q (w 0x98c08c811f063e 0x19dc35c868f0d9a 0x1bec37f86730cea 0x5dc1fc84e70df2) (w 0x217a00ec0cf0576 0xd94487419792b2 0x19d614987c88ce7 0x14c30183310ce5))) (q (q (w 0x1eea339c51d0a2e 0x25543a2468f8bea 0x4744c980610ed2 0x19ec33b868b0d82) (w 0x113c07d86eb0de2 0x1ae637b84e48cef 0x9b424e80750ced 0xf843e486470bc6)) (q (w 0x247c1d583b307b2 0xcc43db837701f6 0x5dc3d984e106ae 0x191c48c87c880eb) (w 0xf3416183b908fe 0x23f439a84470eae 0x6b4198836f084e 0x1da233bc7c10a3e)))) (q (q (q (w 0x4dc099894b029e 0xddc03a83e105a6 0x88c0bb86770f6e 0x1eb40ef81e7044a) (w 0xa440e284830f56 0xed433986190512 0x180c1ab87c70f82 0x14c47c851f035a)) (q (w 0x1d614983310322 0x113a112c34f0a01 0x263c08e46198dd6 0x17d44244673863e) (w 0x25ec03a89568cef 0x25ec428894f00eb 0x1bc62fc88508dd7 0x1cd633d86bd04f1))) (q (q (w 0x1dba424c5f91305 0xa5413e85eb08fe 0x1dbe2fc87fc84fb 0x221c15d88fd0ec5) (w 0x5dc3b7891b1232 0xdbc0d683311092 0x254c3fe48f98dd6 0xd5c47c85f910ba)) (q (w 0x1f405248f9835a 0x243e2bc87ba91fb 0x1af422d80ed04f1 0x266c00e867b0946) (w 0x210446083f90ec6 0xda41b78467084e 0x5dc37581ad0c06 0x7641787a3110e))))) (q (q (q (q (w 0x7433dc95910b9 0x6b41ab85f912d6 0x205a00ec76f11f2 0x7600e86bd8bf2) (w 0x7418a85f911a1 0x1c1c273401d91f2 0x23e625688d188a2 0x1f1a48dc9710239)) (q (w 0x740dd894b8bf2 0x1edc25687c892a7 0x36c09180c492ab 0x1d44a987a892b3) (w 0x53c05d815092e3 0x5540b082d70ed6 0xfe422888f91176 0x19543f487e3095a))) (q (q (w 0x1f5c3e580fb0c9a 0x23e618286468177 0x1fa432489450fc5 0x2ec3e68177123e) (w 0x3ec30c87370dee 0x743eb87d30f96 0xd5c0d689710376 0xf941f0807500a6)) (q (w 0x1f1a05dc36506de 0x6b44be491f851a 0x2ec1da891f10ba 0x265a05dc35706de) (w 0xed6198861b129a 0xd2a4b8c28d0f51 0x191c08c8017018e 0x236426c80ed020a)))) (q (q (q (w 0xc6c44b82d70ed6 0x1c0436886cd0d2a 0xfe427486ff0e06 0x24643f486490fc6) (w 0x13840c881ad0586 0x1f8423384270892 0x1f321a5c7e702d6 0x25c43e5834b04fa)) (q (w 0x254c3f088c10eb2 0xddc21384671076 0x1d428f851d0662 0x1bac05d83b512f6) (w 0x9f630180530a2e 0xd0c1a5c5f50fb5 0x15c1f683a70a3b 0x1a2c37b811d09d2))) (q (q (w 0x18643ac873702d6 0x1f9c3f080fb1182 0xd5c00e87cb0fae 0x14c05d83b500ea) (w 0x180c13e847306d2 0x1ea200ec6eb0a2e 0x7600e828d00ea 0x14c05d89530769)) (q (w 0x7437585170c06 0x1d647284e8803b 0x214205dc3f911a1 0xbb4463427d8bfe) (w 0x186605a814a876b 0x17aa34ac42708b5 0x1bca156c2ad0556 0x23e236fc3a90dbe)))))) (q (q (q (q (q (w 0x17dc3ea46eb8c3e 0xb440f182d48de7 0xddc23a87b885a3 0x115432283e10c36) (w 0x6440e2822305ab 0x1f6222ac0530662 0x17dc4a746ff8bf2 0x1cde30d86ff08e2)) (q (w 0x6b439b867b0ff9 0x9cc18e467b86ae 0x1cde23a861a84e7 0x7422a82930cf5) (w 0x19ee28f86030a2e 0x1f6441dc5ff108d 0x19ec4a6861b08d6 0x145c30184550526))) (q (q (w 0xb5222ac01d0a3e 0x180c22a81bb04fe 0x147c28b80530662 0x180c30d42d5803a) (w 0x1154235819688ab 0x6b443587ff06ae 0x262c28b801d05aa 0xf3c27f419785aa)) (q (w 0x225228bc50105ab 0x124c3b2467b8bf2 0x19d633a87e890d7 0xa41d348c18cf6) (w 0x23664c8831e918f 0xc7a47cc427088d 0x21a24a7c2c302d2 0xa4c3dc49538bf2)))) (q (q (q (w 0x65c460864b12f7 0x192c43486ff003a 0x65e00e81971182 0x1bfe25c82e70c59) (w 0x53a460c3fd0715 0x1634314497d8116 0x77c0f183129317 0x151427a85268627)) (q (w 0x168c0f649918c06 0x266e2628456932f 0x7b24cec42f08b9 0x16b2166c2c9059a) (w 0x164c47b499f87c6 0x13d429149a18b22 0x1c5639187149347 0x13ca391c4b91139))) (q (q (w 0x1b5a4d2c407098a 0x229438f46d78e2a 0x2486490844c8e2b 0x214234ac4630d29) (w 0x149a4d3c5ed0be2 0x182429349a98096 0xc4618880029357 0x11624d6c6090a45)) (q (w 0x21405349af898e 0xc2618489029363 0x18ba481c1e705a5 0x1b5c1c548f191e2) (w 0x1b5e1fe858d0b7a 0x22fa4d9c36d0749 0xa8c2f548bf898e 0x1b3e36886ce936b))))) (q (q (q (q (w 0x12e625c89210dfd 0x44608a800d0221 0x4562c0833f09f9 0x13fa490c4f50a41) (w 0x1b4434e49b783fe 0x19042cf84de8d3b 0xc14320459f8c8a 0x19124dcc4df03da)) (q (w 0x1a7a321c6430bae 0x64c12f464587d2 0x15d62ba862284bf 0x16a22d7c5710b5d) (w 0xcc41bd45a98ae2 0x16ae2b885aa86f7 0x13da1bcc33106f1 0xcc41bb44f7866a))) (q (q (w 0x10ce199843286ef 0xd421aac32f06a9 0xcbc1a94351865e 0x117e234845e86a7) (w 0x7220e2c1910389 0x6440e341c98322 0x16b62b885ac838f 0x16222c3c56f0b0d)) (q (w 0x63c0d545898ade 0x69e0c781a68357 0x25320d4c18f0351 0xaac06046238c0a) (w 0xaae2b8899e8183 0x6d22bfc56b0afd 0xcac19d418d831a 0xcee2b68594836b)))) (q (q (q (w 0x26820f2c1e50b09 0x14dc36b45858ada 0x21e00880868b2b 0xa336c66d0005) (w 0x19ac00146658cca 0x19ae35381dc8007 0x77234fc6a903b9 0x1acc10d41dd8d5a)) (q (w 0x1a9e37183a88437 0xf0a1d4c6e50751 0x1c6410d43c38dce 0xf0e38c83c28437) (w 0x1a6a349c7010d25 0x1b4434c469b8e02 0x1a1636886848d33 0x1992335c72b0cd5))) (q (q (w 0x1cb434f46658e5a 0x19fe38e867e8d3f 0x1a8a343c71d0d0d 0x1c7436946a38e3a) (w 0xe38880028d53 0x1a020eec71103b9 0x1bd433646818dea 0x1a9e37a86a68cdb)) (q (w 0x5a1d8c3b1002d 0xcbc00b43338666 0xcc61988016865f 0x5a19ac335002d) (w 0xedc00b43ad875a 0x1ab63d88016876f 0x5a359c827002d 0x208400b46d1903a)))))))) (q (q (q (q (q (q (q (w 0x1b5e40080168da7 0x5a371c831002d 0x208c00b46e59066 0x1bd63f680168dcf) (w 0x5a380c829002d 0x1f4400b4711904a 0x5e3a580168e33 0xee200ac0150771)) (q (w 0x2c1dc471d8f1a 0x4600883b88017 0x13da1dcc79b0e39 0x64c06044f7832a) (w 0x64e0ca83348183 0x1aca19ac7830d59 0x1e3c36846ad8f2e 0x1b463c886d28d67))) (q (q (w 0x1b8a369c78b0dad 0x1e9c37246d78f4a 0x1b963c986e68dc7 0x1c02373c7890de9) (w 0x1e5438846f58f32 0x1c463c387188e03 0x21a00bc743002d 0xaf43b14087800a)) (q (w 0xd0c1d347198576 0x20b238ec4190ab2 0x220c0058011002a 0x1cb630785268e57) (w 0x244c13b47438376 0x104c2e6474b8e7a 0x241418d45cd8b02 0x10642b383a48f13)))) (q (q (q (w 0x1f4c1ad87dc8f17 0x1f8c2c687dc8f1b 0x14ec2a088368f1f 0xaf416187588f23) (w 0x17b42f788748f27 0x1e5e0bb89448f2b 0xe323ccc465088d 0x1ba421b479b87f2)) (q (w 0x1ba64b0838c886f 0x1ec6123824103d9 0x18b23e8c0ef0ccd 0xfd41d447ed894e) (w 0x12a427243f187e2 0x15ac2b685b88953 0x10bc08280c48adb 0x31606c812304ae))) (q (q (w 0x9da06cc8d509c9 0x129c27245b981de 0x2076267872a9003 0x77616381dd0d89) (w 0x228a001c0030d11 0x32433642c786c6 0x4400a86d28d13 0x1b405446c58016)) (q (w 0x19c4d8482180f2 0x209603e809e9047 0x1f421fac3f509d1 0x3cc13b47d181ee) (w 0x20a608488ec904f 0x13a2418c8c30c59 0x42448045b58b6a 0x20de30586469067))))) (q (q (q (q (w 0x208641088231059 0x208e08281091059 0x23b610782130c55 0x2406306836908ad) (w 0x2416213846508b5 0x2062001c00301ad 0x1ca24a6c76d09b2 0x13643be496192a2)) (q (w 0x165c2e9499f912a 0x83c10881429343 0x25864b086148423 0xc6a4d8c3690a41) (w 0x2b400149bb85ba 0x26f601b832e815b 0xb6e15b82db0635 0x1ab24dfc3fb0719))) (q (q (w 0x270600580150022 0x1b124dec18f1379 0x102c05246c59022 0x5419848118112) (w 0x1a9c386857e9387 0x26ee15b89ba938b 0x271e2cd81bf0a45 0x191a410c17b1041)) (q (w 0xb0c3b049c98bbe 0xdac086845c9397 0x1b3c18d49cd8c22 0x27462138460939f) (w 0xc6a494c92909d1 0x47a4e9c98d0d96 0x23c418e498f931e 0x2756453827691e3)))) (q (q (q (w 0x275e32882f50b3d 0xfec34886d90719 0x109c480438d823a 0xf341a946d988ca) (w 0x1c06e8901888e 0x12740bd80a093b3 0x276e1d980890816 0xe2206cc0d90c59)) (q (w 0x2c1a949dd866e 0x167a4efc447079a 0x22a413d49e1861a 0x129c37048a9823a) (w 0x192431149e38962 0x279e39e862e93cb 0x13a24f4c3d9083d 0x4d407343f787ee))) (q (q (w 0xd8c1b589c281cf 0x270e4ea86c6826b 0x232a4f5c0dd0661 0xd041d349ed884e) (w 0x135c22b43418822 0x19c1d249ef86c6 0x27ce38184e893e3 0x7124fac2e313a9)) (q (w 0x27de2938521044e 0xd024bbc98d12ed 0x23fc210434180da 0x15cc27b49f9874a) (w 0xe94015839c89ef 0x27f606e844693f7 0xe7a4ffc22b0b55 0x241c18e4a01808e)))))) (q (q (q (q (q (w 0x281623f85749407 0x18a2503c42f0665 0x186a46ac4e511aa 0x1dca504c6010c92) (w 0xf742d64a0b81e6 0x26fe03089be941b 0xc7a507c05b0239 0xb8413b4a118582)) (q (w 0xb840a14a1381e6 0x6c413a414381e6 0x6cc13c4a1585be 0x1abc355866d0fa2) (w 0xcac1c2881a942f 0x940524a19865a 0x8d418f4025814e 0x12ce25984e6846b))) (q (q (w 0x264a50dc4cf08ad 0x65c291499381e6 0x18043138521143b 0x14541f18378943f) (w 0x2cc00583309443 0x14422384910916 0x12841d7849a9447 0x128647187268937)) (q (w 0x23a512c8990f65 0x23e0a6814b0452 0x1a3a513c5fd0f75 0x4e40404a298aba) (w 0x29c0fe802d07a6 0xf841bd402d8142 0x28ae2f687c68273 0x1f1a516c5ed0f89)))) (q (q (q (w 0x17dc3da4a2f8bee 0x28ce34787c69463 0x1a3a51aca210c79 0xd6c2ca4a378aae) (w 0x26a602489a88b2b 0x139251cca2d0f8d 0xd6c46f490b9216 0x139a51dc7b30f7a)) (q (w 0x229444c4a3d8942 0xf8c28a85aa947f 0x290e2ff87b49483 0x291611c83ff12cd) (w 0x18ba523c9551215 0x128c3204a498b1a 0x160c0d184fe9497 0x148400e8522949b))) (q (q (w 0x293e27a84fe803b 0x29462a284f509f9 0xcd2529c42708b9 0x1d1252ac0e301ba) (w 0x13643b44a57814e 0x151427a801c94b3 0x1bbc2894a5b8c06 0x16de38985b68ddf)) (q (w 0x18aa389c4671461 0x1842ca4a5d85d2 0x297e452844e8b2b 0x1f0a530c35b089d) (w 0x1844604a37946e 0x2996252890a94c7 0x17aa533c0fb089d 0xa4c3d74a6989ea))))) (q (q (q (q (w 0x10dc08c4a6b8f9e 0x29b60b584e8886f 0x29be2b4855306f1 0x462538c0cf0231) (w 0x17e45354a7382ee 0xb8c45d4a6b905e 0x162c52d48bb895a 0x190c116815094eb)) (q (w 0x29e62f6882e94ef 0x1c5653387150c29 0x168453dc3650a41 0x165c31e4a7d8c12) (w 0x18344d84a7f8c12 0x167426586429503 0x2a16306845c9507 0x239a543c205034d))) (q (q (w 0xd0c22348e78c1a 0x2a2e1b483a29513 0x2a362ce84db0c85 0x2a3e38f88a514cd) (w 0x117245bc8b70231 0x116a548c45b07c2 0x2822549c60508ce 0x22dc2294a958ac6)) (q (w 0x22de2a8845488a7 0x20aa54bc3cd088d 0x228a415ca7914d6 0x270c18d4a6b86de) (w 0x2a660b284e494f3 0x112e170844b1179 0x22f6301854b0c35 0x209a54dc54508a9)))) (q (q (q (w 0x14422d482785da 0xdc422c4a9d88ae 0x119c54e4a9f8212 0x1b02550c605084e) (w 0x284c17081410d36 0x10b4008469b81e6 0x23fc22e845907b6 0x13c302846d074a)) (q (w 0x4242304aa38092 0x11ac329861a954b 0xd442804aa78c0a 0x2aae027845c9553) (w 0x1902556c0610239 0x18044ffc63d13fe 0x2ac607d811c955f 0x1e62559c4ad11dd))) (q (q (w 0x11823ccc343084e 0x6f44d54ab586e2 0x2a724d5c36d09ea 0x1a6a2ebc5d70bc2) (w 0x5a418d469b82be 0x2ae62648828956f 0xb8455dc15f0635 0x2afe1048588957b)) (q (w 0x1402560c42b1511 0xf743214ac389ea 0xb8c13b4ac587b6 0x1622564c0fb158f) (w 0x10b454e4acb840e 0x1c2436d8a18959b 0x1b2a287c5370a1e 0x1c5c2dd4709924a))))))) (q (q (q (q (q (q (w 0x279e48989e69433 0x18144fb8aa30a4d 0x143a551c55106d2 0x143e40d832d0b1a) (w 0x9da40dc2e30c55 0x235c3174acf81da 0x2b4e27a8aa295a3 0x1fe20b807f0151)) (q (w 0xe7220bc4030ba5 0x100c2ac8ad58686 0x5c418d4ad786c6 0x2b6e2ce85d295b3) (w 0x115a56ec4af09c9 0x10b422d4adf86f2 0x140454384fc95c3 0x69a571c5e5150f))) (q (q (w 0x1b41cf42038406 0x2b9e06a88b095cb 0x116422d8375140d 0x18242904a078c1a) (w 0x19c6307867095d3 0x69a575c4710c35 0x13d43a14aed806e 0x2bc62a0861495df)) (q (w 0x2bce21580dd0cdd 0x4230cc0b30c31 0x21e257ac401081a 0x9da43cc5390a82) (w 0x2be64538af781f6 0x99e05b826704bd 0x10b6305842d1435 0x1ac0cd824303b5)))) (q (q (q (w 0x286e2a48aee8337 0x2bbe11683e90b55 0x1e0257dc4ad0899 0x17e43c247818526) (w 0x274e4e981188f0b 0x27b257ec3f91251 0x17b43cf49ed88ca 0x12e607a84b88f3f)) (q (w 0x26c24d1c1bf1345 0x24ac31549b189ea 0xf3c1a84aff85c6 0x2c0e25686289603) (w 0x1e063d187810f3d 0x148c3cfc3e306ed 0x1e063c08784960b 0x105a3c2c16115b9))) (q (q (w 0xf241d344178b3a 0x2c1e1e484fc95bb 0x1e8a584c597143d 0x22ec57d47818f02) (w 0x268a585c0fb0f47 0x152c58449a38c1e 0xf561ea8abe9613 0x2ae2549c4271525)) (q (w 0x11bc38e4ab988d2 0x76301801c8e3b 0x2b5a55fc60314d1 0x57c0a14ad788ca) (w 0x276e1d589da8287 0x108e21283ab0845 0x3a6074800701d5 0x3ae29285d90a51))))) (q (q (q (q (w 0x1d3a212c42b13b1 0x20b2292c7c500e2 0x2672294c7c500d2 0x34073499d8166) (w 0x33434440e7800a 0x3c422746898f02 0x22e408c49d986b6 0x2c3614d82749173)) (q (w 0xd4a288c2130a21 0x46a27dc03709f6 0x21bc4e04b0f81f6 0x3c6078844c9383) (w 0x27aa226c5ef10ed 0x3f413c45ef81c6 0x12d4257885e93d7 0x1dcc256877e90bf))) (q (q (w 0x17d4439477f90be 0x21c429f883c90bf 0x18c42f5453f8f22 0x168c32346338c66) (w 0x2c4638384508f23 0x2242589c5ed10d1 0xffc3bc4b158bea 0x17b442e4b178e82)) (q (w 0x1d040b787549633 0x56c0b1873e82df 0x15c44cb415b82de 0x262a0b1c6090a56) (w 0x5cc11a416f91ae 0x15c6186897c846b 0x235e023804b08b1 0x16124bec34515c9)))) (q (q (q (w 0x1e0433045858f02 0x19963c086648cc3 0x199a188c7810621 0x1e0433646678f02) (w 0x1abe3c086ae8cdb 0x1aaa358c7810d61 0x1e0433546ab8f02 0x1a7e3c0869e8cd7)) (q (w 0x77247bc78111ed 0x1e0400141dd8f02 0x2b63c080ac8007 0x285a3e8c7810fa1) (w 0xfb42ea47818f02 0x285e1738aba932f 0x18b255dc3450745 0x632572c2e7096a))) (q (q (w 0x26c258dc66d0d4a 0x19b435749b18a8e 0x21c62fe8870963b 0x1cf258fc5f91121) (w 0xb9c57289cf939e 0x7e42e84ae582ca 0x198433e41f9840a 0xfe42de466180c6)) (q (w 0x1804301887e8b7b 0x2c00887008cfb 0xea2431c863002a 0x41c22d487f8622) (w 0xe7a590c42f0c22 0x2a5c0138b23878e 0x59c3aa4b25867a 0x6444ad475582ba)))))) (q (q (q (q (q (w 0x2c9e1ba852692b7 0x1b82594c60d037a 0x225a595c4ab094a 0xb8413b88f391e6) (w 0x2cbe0dd852a965b 0x1482598c5430a45 0x2a92599c52300a6 0x109c56f4aa586ea)) (q (w 0x23da59ac6051542 0x182431f4b378afa 0x2cee00e88629673 0x2bb627f8aed09f9) (w 0x22ee25688bb08a1 0x13fa59ec8310d8d 0x7ac0f4886f11d6 0x1ac20f4c5730ade))) (q (q (w 0x23da0f5c2b30572 0x15ce15b856f8582 0x4061b08101089d 0x2aaa475c1770639) (w 0x1c142894aab80a6 0x14c1bc45138e3e 0x7a60f487c0967f 0x2bda437c5fd10dd)) (q (w 0x1d2c317490d921a 0x2d0625680fb05c6 0x17e43f085f503d1 0x229453041e9910e) (w 0x22ec286892c9687 0x3ec1718b41095a 0x1ce43768898925b 0xc7a44cc4ad1606)))) (q (q (q (w 0x1d2c4774b03931e 0x1f825a2c2e301f6 0x7a4149855f10de 0x1341bc41e98f82) (w 0x12c42c88628809b 0x18a6335870a8b23 0x10ac12d810312b1 0x1c2e1f984e88207)) (q (w 0x17c02d86650d6d 0xb7431547c18476 0xb0411b831885bb 0x1c7c461898a8633) (w 0x3ec01e82788fc3 0x220c2f6888690df 0x1e2430a41e983d2 0x123424a86c48f13))) (q (q (w 0x221e0d283349107 0x1524acc1c30a4d 0x13d45744055810a 0x16fa5a3c5430b2e) (w 0xbc10143bf877e 0xfc41df83a8805f 0x13d42cb8b308407 0x150c27e43bf8c12)) (q (w 0x3f607e82768b7f 0xbd22dfc4f50b7d 0x7a40f642f583d2 0x21e0f4808683db) (w 0x24c2179c1e905e5 0x7a44b2493183d2 0x24be0f4892e92cb 0xc22166c1e90599))))) (q (q (q (q (w 0x7a44dc430983d2 0x2e0f4800a9373 0x423d8c1e90f61 0x7a400a401183d2) (w 0x277e0f489de802b 0x288a4ebc1e913ad 0x7a409a4a2383d2 0x2a8e0f48aa2826b)) (q (w 0x2bd2569c1e915a5 0x7a44ad4af583d2 0x256e005871083d3 0x1b5a598c2df0d5d) (w 0x2bd40058b49802a 0xe7257ac40d0802 0x444ad4b4b8aaa 0x160c27f495b802a))) (q (q (w 0x14125a6c55b033a 0x2d3e2ad819d0b06 0x2d4600580150669 0xe25a9c30d03d9) (w 0x1524561407980f2 0x2c0088b489587 0xacc15c86ae9693 0x2d5616187568567)) (q (w 0x54239fc1730e7d 0x1824182864315de 0x29da5abc9b903da 0xc343c84a77861a) (w 0x29dc5ab47918c12 0x2d5e0cf8ac294ef 0x7b202cc0590239 0x7b25acc23f048a)))) (q (q (q (w 0x18f2180c3070602 0xdec1f0830787c6 0x1e442ef816296b7 0x2d420b1c1ed03d2) (w 0xbc40f647918022 0x85610a818c85e3 0x1d0a4f5c9eb01fa 0xbc25a8c6f50aaa)) (q (w 0x2d4435942f185ee 0x2c1429342f78326 0x2d462cd8522960b 0x242a377c6ef14cd) (w 0x3fe07f84af02ca 0x26020b2c4cd0e55 0x1c1c530498186b6 0x1c6e367871a8e0f))) (q (q (w 0x1e5a44cc58d1131 0xd458047078e0e 0x21a2580c50109fe 0x5844854b5d8bee) (w 0x2cde2bd8b3696bf 0x2d7a38dc71b0639 0x17dc3f34b5f895e 0x8e44bb811c96c3)) (q (w 0x8cc18e497780c2 0x234e469879696c7 0x22422d3c5a70c8d 0x2d962f882930bee) (w 0x2d9e300864b0c35 0x25da5b4c351125d 0x2d945b0497782e6 0x26e64f089b896cb))))))))) (q (q (q (q (q (q (q (q (w 0x14124f0cb430d15 0x2d425a1c581067e 0x46a5b5c1ed03d2 0xd1c2824b6d80b6) (w 0x76a5b7c5610342 0x14020cec19d136e 0x12bc54c49b78bb2 0x29160bc8a4496e3)) (q (w 0x2dce27488e5063d 0x13a2314c6290afd 0x2c0a5bac17507fe 0x2c0e0b980610472) (w 0x4624c7c98f0635 0xb844574b7782be 0xd7c43f4b7982be 0x8e418e435f86c2))) (q (q (w 0x15844d5487f82f2 0x90c11e81ec9357 0x5e446e887e847b 0xb6459848dd87fe) (w 0x2dde07a8b769663 0x16941f383e9054d 0x1e7e3cf89f696f7 0x2df61ab81ad1321)) (q (w 0x26525bfc5510e6d 0x157439b49959226 0xd1c0d285008e6f 0x2e0e02785269703) (w 0x2b0a5c2c5a30a45 0x1f12561c3470342 0x1aca5c3c7e5051e 0x2e2600a800b0022)))) (q (q (q (w 0x18240f681e91709 0x29ee2cc8a7a970b 0x293a5a9c30516a5 0x82409e4a4f8a86) (w 0x2dfe3018b7e9717 0x2a4050822104a1 0x2e36002879e8443 0x1a2a5c7c2330565)) (q (w 0x168c4d14b9195f2 0x30c24484329727 0x96433882af0187 0xabe30689b084b3) (w 0x15c2244c5591685 0x183c4e3457189b6 0x15362a68a7a8ce3 0x2dea4d8c4671669))) (q (q (w 0x15ac59b49c78b42 0xcb6196835e94f7 0x14421afc0f316f1 0x44f545118362) (w 0x80e19582028003 0x80a195c0f516bd 0xa243d542038ada 0x27ae14687ca8adb)) (q (w 0x47a59ac3670741 0x1f2259bc17300c2 0x130c0b24b4396ce 0x1de03b83c282cb) (w 0x1a2a1e1c1690231 0x15c1d044c38e6a 0x1d443f4735823a 0x169a0bcc17907fe))))) (q (q (q (q (w 0x287a2d3c4db061a 0x2d7e27a85450b42 0x4725bccaf90d8d 0x2dee453898d10de) (w 0x28525cac6c70d96 0x279e171859313ce 0x285611b82330d61 0x2e125cbc2e30f55)) (q (w 0x26b20f2cb5903ca 0x6440ca87a70b2e 0x5400581928f4f 0x14d441c49ad8022) (w 0x11cc30d4839907a 0x226e44d8118907b 0xc724b0c961023d 0x121a5c7c31b171e))) (q (q (w 0x7b25ccc4f50a8e 0x684112421f843e 0xcc43a14b9b89ea 0xafc35747438326) (w 0x36c3884b9d856a 0x242607d8908973f 0xae413181f1063d 0x10e0218a6683e3)) (q (w 0x2432131c4ad1211 0x215cc2e102be 0x2426355866d0d46 0xee40088015065d) (w 0x1e22486c34f0692 0xd7417e4ba182ee 0xfe451e42fd80b6 0x3e417e435d95e2)))) (q (q (q (w 0x28f61ab8a6685fb 0x1ae257dc0fb15f5 0x25c43e546b9895a 0x2e962f9888a9747) (w 0x20645d3c2950f91 0x2bc425087969753 0x2be437b87848943 0x2eae11c87448f0b)) (q (w 0xf740084bad8f86 0x33c45c4baf878a 0x1f0a45cc0fb02d6 0x20fa5d8c7e3051e) (w 0x1a6a5d9c74f00c2 0x78c187469b815e 0x158c41e4bb583be 0x246e48d838a976f))) (q (q (w 0x14aa260c4c114fd 0x2ee62d281c106e6 0x39241cc8791071 0xee419948798166) (w 0xb845c88b769777 0x1ecc29b87bc96ef 0x229451e4b918f86 0x4740d6868b01d6)) (q (w 0x22c2454c0fb1152 0x238c27448b182d6 0x8dc5984a3d8e4e 0x140a5dec31f0636) (w 0x28f430a45038bca 0xbbe177862e947b 0x2ef45ce82df16c5 0xf43334b638d4e)))))) (q (q (q (q (q (w 0x2f065ce8bbc977f 0xe2c1c2801f0369 0x7c3548b2a803f 0x1a9c1598bbc803f) (w 0xe2e1fa8b62836b 0x29c2354c35b151d 0xfc42744a7181f6 0x2a3e2f987e887e3)) (q (w 0x2f0e2b083430741 0x6545e2c561090d 0x12c1ce4bc7831e 0x103c0054bc9874e) (w 0x1a245e04bcb8806 0x297a5e6c1690786 0x7541d34bcf865a 0x1994344899897a3))) (q (q (w 0x2be2332c6a10d4a 0x266433646a585c6 0x9ac0ed49998d12 0x2f5607d88ba97a7) (w 0x18b25cbcb970f91 0x155429342e985d2 0xa343df455586d2 0x2f662358b6697af)) (q (w 0x22125edc2870f7d 0x2f6c3ef4bdd8bf2 0x1fdc5eb88810be6 0x109c23184568fef) (w 0x24862cc892097af 0xdea5edc5510a41 0xecc23d83b71642 0xe9c24e804b004e)))) (q (q (q (w 0x17942e38a89073a 0x121c2448505032a 0x12725efc3431732 0x179421484fd0b02) (w 0x7e25f0c3431512 0x77c1d5840f0b5e 0x10740c5808e97c7 0xecc23d85af03f2)) (q (w 0xa141898be3093a 0x77c2c18a51038e 0x3412d80b3016a 0x2f7c01980e5034e) (w 0x2f841a18649052e 0xcc2c181a6811f 0x23c2ec89b709fa 0xdea047cbe10686))) (q (q (w 0x11ec23f8a93157e 0x2cc05b849d0766 0x1bc02583310856 0x171c2c0839d074e) (w 0x2f1c3298be10686 0xdec23d845a816b 0xe9c1ec840f002a 0x75400680b30746)) (q (w 0x17642f2819f01ca 0x2dbc52884fd0a0a 0x194c5f08343016a 0x1414135808e816b) (w 0x194c5f083430caa 0x14c0e2408f816a 0x1d0205ac5230a42 0x1d220e2c17302be))))) (q (q (q (q (w 0x5760e2876d02ba 0x115a0e2c0530509 0x71e262846906c6 0xde20fcc5e50a55) (w 0x43a12dc3d90022 0x163c3174313800a 0x158428247418962 0xdbc5744bc78686)) (q (w 0x41c1974bdf8b42 0x6c08c4be1821a 0xd84377401b823a 0xb8c53c43618366) (w 0x16e400d831097cb 0x1b1c36588a7131a 0x47404984e697cf 0x3ec57c868b0dee))) (q (q (w 0x6c5df811c97d3 0x244c4a885b904f6 0x12ac1d483f70e06 0x8c435586b117d2) (w 0xc6c18e82c1056e 0xfde5bc80fb14ca 0x180c27a85450a41 0x2d1c02983be96f3)) (q (w 0xa8615082d2977f 0xf458e4be98266 0x9d6106827497d7 0x2fb62ee85e908ad) (w 0x2fbe198833308ad 0xc6a5f8c6531179 0x15142804bf3967a 0x2ee1ad80ba97eb)))) (q (q (q (w 0x278606789e10785 0x2fde0c881950a4d 0x2fe626a84cf12b5 0x1c42543c557150d) (w 0x157c19a4bfb8bf2 0x6440078b0497fb 0x17b43d24b05832a 0x12f636f84bc97ff)) (q (w 0x1b7e0ca818f09fd 0x6540c78559090d 0x1ab62fa86ac9803 0xde2601c37917ad) (w 0x63c28b4c0587b2 0x2ff43d04517832a 0x16f638d85bc980f 0x1c6e27f85170b11))) (q (q (w 0x1c6a604c28d0669 0x6560ca818f03c2 0x1ab20f0c5ed1059 0x1e9400780090026) (w 0x4c5ff8c068d5b 0x1ab40ca800f0012 0x1a52356c5b1032b 0x2d9c155471b898e)) (q (w 0x180c2a289910a46 0xecc25f8c0297ff 0x8e40b9831e9807 0x124424583b882e7) (w 0x46e01e811a8773 0x301e302846b08ad 0x14ae0d6852b0de9 0x302e459860d0de9))))))) (q (q (q (q (q (q (w 0xccc1988c0703c1 0x2b1a0f0c6d70d5a 0x57c3b34c0d9226 0x1b420f0c1e10992) (w 0x5dc4314c0f8be2 0xeb41d883b703c2 0xb0459841e18d5a 0x1c41d14c11977a)) (q (w 0x11941ae86b29827 0xcc4230845d0946 0xe8a359c6ad0666 0x11942438555039a) (w 0x2e2419a86f51382 0x2bc429685350a76 0xcbc1db81930c2a 0x1ab41d683b10662))) (q (q (w 0x14ee26c810e839b 0x11722aac5ed0dad 0x14ee30584570a76 0x17ec4e08bfd125d) (w 0xec40c984670da2 0xcbc2d883b7075a 0xa2429d45fb8d5a 0x1cac19983310bf6)) (q (w 0xeb41db83b10aaa 0x14ee36b8bfb0d5a 0x14aa2aac5551059 0x23c44ba8a490b16) (w 0x230c35683310326 0x14ae171831d0d8e 0x1c422fdc6bf04ed 0x1b4445786bf8526)))) (q (q (q (w 0x11845f780ed08ce 0x1ab419983310946 0x1b8c171860503c2 0xcd460486e70a76) (w 0x1bd42a985208da3 0x64c3178a490b16 0x17ea457c6ad0662 0x24f443145fb81da)) (q (w 0x18142fd845d08d6 0x11b42b48c128bf7 0x1cec47185fb1712 0x8e400b88af0e72) (w 0xb8c19a86d10a56 0xedc3028c090dce 0xeb41d88331065e 0x1b8c0f086ad0666))) (q (q (w 0x73460740178a76 0x18520e6c017105a 0x73430686f50a6a 0x218a0e6c017105a) (w 0x128c264862f0b66 0x14ac60584608a57 0x9dc07680f30ece 0x244c46188e3063a)) (q (w 0x1ca438f87270d9e 0xcc41db82e3039a 0x1ab419983ad0762 0x73629d86e303c2) (w 0x18bc37a858b165d 0x1ab419881931492 0x185429a82f68a57 0x14ac39c872115e2))))) (q (q (q (q (w 0xbde3568331066a 0x12d44318463181d 0x11845f7810b0ece 0xec419883b70946) (w 0x1b8c3568333075a 0x184400b882d0a76 0x303a295c1cd0dce 0x118426488630d66)) (q (w 0xbdc17387670216 0xec419883b70a56 0x7843568333075a 0x5c416853b0dc6) (w 0x5e0e686e70c22 0x32e06580d30cd9 0x149c29082270b59 0x736233844681a7))) (q (q (w 0x301a0f0c74b0c59 0x15444fb42f7898e 0x14ee2ae892e8a57 0x155435f85f90dad) (w 0x14ae301852a8aab 0x24ba2aac5550669 0xb5c52545b38abe 0x18b62628a9c8bf7)) (q (w 0x187430f81e515d1 0x29fc2cb854f0bbe 0x25445e641e58c9e 0x2c1c49746b38d9e) (w 0x1cbc31246bf873a 0x13ec22346d18d92 0x17d443b44fb952e 0x3bc4cc8bc08dc7)))) (q (q (q (w 0x224c14987e88dcf 0x1c861b789208deb 0xfd425284ab16c5 0x2544366870309ca) (w 0x1bd43e4473b8d26 0x1d9e1a18ae28deb 0x218e05483df013d 0x2a22457c58109f9)) (q (w 0x17f443b47678ece 0x12ac1f788d091e3 0x6cc261811c927b 0x109c0e641b380b6) (w 0xdc01981cc8987 0x19ec37a41cd884e 0x1bd62f688948cf7 0x19ec3e4819f151d))) (q (q (w 0x122c248825a92eb 0xf84486425b89e6 0x109c503845d08f6 0xf9c22b49c18c1a) (w 0x472524c60d0a42 0x27da020c05b0082 0x123c0054a4b9706 0xdbc4cd4a8f892e)) (q (w 0x25d4226499b8c1a 0x10ac4fe444d8cf6 0xb142be86248cf7 0x3e402c823a858b) (w 0x1abc34f866d0d6e 0x16618f831b041e 0x3e6161816d063d 0x2fd20b6c4bf15c1)))))) (q (q (q (q (q (w 0x1344486457d89ea 0x25d62e383a68d6f 0x2de24fec34f00f1 0x19f627a867d143a) (w 0x26ba4d0c64f1341 0x190431e82810a2a 0xa0432149af898e 0x175c45f82f71442)) (q (w 0x181c5bf89af0bc2 0x26be263846b0c96 0x28761d583b30939 0x1d1a56ac55d15a9) (w 0xd8c0054ae980e2 0x2ba41d34135826a 0x1f7427a822495d3 0x14b429e85370fb6))) (q (q (w 0x77c0e4819a960f 0x16c427084210b12 0x1f620cdc0050a5a 0x1f6c5b7819b1446) (w 0x1b644f787dd0a5e 0x1e1c5498457021e 0x14003828d0c0a 0x14b403783a7078e)) (q (w 0x73458387d3068a 0x4d20cdc42708ce 0xf1c0cd83a308f6 0x1f4c1a2806f074e) (w 0x14b43c381cd160e 0xf1c4ad419b88ce 0x256a297c47b07b6 0x157c3d44a238916)))) (q (q (q (w 0x256a597c34b160f 0x3e220ac4150812 0x2d943ea46d18da2 0x2dfe2fa87e696cb) (w 0x7b25c1c5691079 0x21fc3304b898456 0x3cc2dc811d0036 0x1f3c3d4828d0f96)) (q (w 0x1fa417189ea90ff 0x2fd625a80d89783 0xc6a2d7c8110b5d 0x4145f7481180ea) (w 0x392503ca070212 0x21e448040e5800a 0x101c209895a97df 0x301c60284f28827))) (q (q (w 0x11ac30284c50c5a 0x2c1e583861a8c5b 0x2c1c5fdcb7f0fb5 0x57c4914b078c0a) (w 0x175c51082f69247 0x131c2358bfd8bc2 0x302e19084f29813 0xd2a607c55716cd)) (q (w 0x2cbc3f34c138abe 0x174c1038b88965f 0x1a525c4c29f0baa 0x2d9260ac6110216) (w 0x1bcc3f34b6588e2 0x306608587ca982f 0x115a4afc95f0fc9 0x19042f0861b1482))))) (q (q (q (q (w 0x17dc17d4a418c02 0x119c60b42fb8fce 0x148c02984829837 0x17b43f344838a42) (w 0x288e2488a22983b 0x288a60fc49112b5 0x12142f54a239336 0x121605980b708b6)) (q (w 0x2704610c0bd0bd5 0x109c242844708fe 0x1c82242c4f50c1a 0x16042df47218c1a) (w 0x118c2138a228b7f 0x10b456683789383 0x17c02d86669447 0x8f441281629847))) (q (q (w 0x8f645a88a282c7 0x16543ee8a9b0695 0x1f8c3a387d30472 0x256c20984150802) (w 0x1f3427684ef078e 0x30743f287e712be 0x209624586f28b2b 0x1f9a2cac7e70b2a)) (q (w 0x2c1c3eb4825904a 0x13bc60e87e50b2a 0x1cdc1a5459589da 0x16543f486010fce) (w 0x309660e87e509de 0x1f2a412c8250fb1 0x3d407d876b0616 0x1d1c3e982d712ee)))) (q (q (q (w 0x10542008ac50fc6 0xf1c412895b0826 0x1fa4277895f0f9a 0x104e60e87d90b2a) (w 0x10561ee83d90479 0x20961be8a2116cd 0x18f44128c250fa5 0x256c23f8acd085a)) (q (w 0x180420987d7082a 0x13bc27685950fd2 0x1f941e3852f0fb2 0x155c5574413983a) (w 0x16563008a9b0c36 0x2042412c17707ed 0x1bcc24781770f26 0x11fc300864105ae))) (q (q (w 0x1f9c20983ed0a5e 0x30744af87cd0fca 0x25de23386f29023 0x309660e8c1b0fc9) (w 0x474315821317d5 0x230c18e85b904f6 0x1bdc367891312a2 0xb0415b84e90e06)) (q (w 0xedc1718be50032 0x1dac08581050f96 0x2b3457080ed11d2 0x1f7c3e78605184a) (w 0x1fa429783ed0f0e 0x5dc3f287e71022 0x30744af87cd0826 0x254010811e8427)))))))) (q (q (q (q (q (q (q (w 0x2d145d1402180ba 0x84c3eb8095895a 0x1fa44af87cd0826 0x84e60e87e51022) (w 0x115a408c48f0de5 0x2b363028467084e 0x1fa456282d715ed 0x2294381891315f6)) (q (w 0x5dc1f684e90dee 0x256c1ec8acd0fae 0x12644af87cd0a5e 0xf1c20984e10426) (w 0x1f945d18c1d0fca 0x2e8c3f24213983a 0x24d45594ac5983a 0x20444ad4935895a))) (q (q (w 0xd2a559c3c70fce 0x126c239847d1512 0x1fa4324841f1566 0x1f34562895b126a) (w 0x1f941f687e712be 0x13841e38213183a 0x1cec4584beb8826 0x1d640b88beb018e)) (q (w 0x1fa432487e31566 0xfb43ef87cf126a 0x257c3e687e50826 0x1cee5628213183a) (w 0x23965ba88e502e5 0x2a241a185e50a75 0x142c13c453b88e6 0x16ec522870f0676)))) (q (q (q (w 0x29ec34f89130e2e 0x299416f87030dfa 0xadc07d83f716ea 0x1d1c11c88e50582) (w 0xfb43ef87cf080a 0x1cec1eb8ac50f9a 0x257c2d8865d0c4e 0x84c3f3841309c2)) (q (w 0x27643ee433b983a 0xc0bd86eb02c6 0x15c02d876b0f52 0x47407f81190036) (w 0x4a43c387cf01f6 0x1c0c37b8951114a 0xcec3e9842309d2 0xfb42d8865d0c02))) (q (q (w 0x84c4af87cd0a5e 0xf7c1ec83dd158a 0xecc24c8435143a 0xf1c20984e10e76) (w 0x1fa20b1cc1d0fca 0x104c1f68649126a 0x30744af87cd0fca 0x58a19dcac50426)) (q (w 0x1f3419d87e302ee 0x58e2098c1d12be 0xecc19dcacd0931 0xf7e1e3841f13d2) (w 0xf1c1d983d90675 0xf6660c876a8677 0x3b40b888e917ca 0x123c54987590f26))))) (q (q (q (q (w 0x19243f486f30fce 0xcec4ad821307be 0x1f340b187d7078e 0x1f9c1f6852f12be) (w 0x104c2708c1d0fca 0x31c26186f28427 0x13a4381895114e6 0x115c076838f07da)) (q (w 0x84c2368ae108fa 0x18144af87cd02ee 0x58c3eb833b12b6 0x1f943f3841309c2) (w 0x58e1e3852f183a 0x264c08e803d10fd 0x1f943d4828d0f96 0x2544489895f0f9a))) (q (q (w 0x84c1708ba28427 0x27cc4af87cd0fca 0x17b43f2407580ea 0x134426b895a8427) (w 0xf7e08287108677 0xfde25a816109cd 0x13d42a382270a4d 0x16a42d6860d06d2)) (q (w 0x108e2a187208827 0x126625883ef09c5 0x138e27a85491651 0x2a12285c16309e5) (w 0xd9c5e1452f86ea 0x181410945a980d2 0xdac3f3845d0427 0x1f9a22ec42708ca)))) (q (q (q (w 0x6c33642138426 0x16e416082110d5e 0x1a7418d831d1376 0x1cf4363868b1226) (w 0x1f340af88ef13ea 0x1f3c17685ed12be 0x1f2c01d87e70fbe 0x4243b580ed139a)) (q (w 0x84c54e84a308ba 0x84621387d308ca 0x2fe419e8163073d 0x84c54e82110fd2) (w 0x11941b5845d008e 0x188a108c4270fa6 0x270432e4213965e 0x189c109861312be))) (q (q (w 0xb8c3a5881a88bb 0x1ea4076828d0f96 0x184c4af87cd1526 0x307a22ec45d0f1e) (w 0x197422e84bf098a 0x84c309895f0c4e 0x16ee06f8b9e88bb 0x127443c847b15c1)) (q (w 0x23c1d383d1004e 0xd0c10885bb02c6 0x194c302837d0f32 0x2cc198408f8aae) (w 0x8465668aa11526 0x1bdc46188ef1745 0x257c3e6817709ca 0x16ec50e470f8c26)))))) (q (q (q (q (q (w 0x1c3c2518aa11362 0x2fec04786530fb2 0x2a62047c21308ba 0xb8c390c4b51266) (w 0x4143e5876b0e77 0x2a84549833117c2 0x257c3e68787159a 0xb9c418474b8c26)) (q (w 0xcec272876b0dee 0x111c1a7874b0946 0x5dc213808f152e 0x2fec309895f0f9a) (w 0x84c22e86530fb2 0x1f64251870e811f 0x1c3e22e82130ca6 0x274c5f282e707b1))) (q (q (w 0x2a4c2dd80ed0f26 0x1f9c063870f1542 0x84c32987d902ee 0x1174309895f0f9a) (w 0x1d2c1a7834a87b3 0x24ec3e545bb8fce 0x166407581ad0506 0x1dac4ad8a9107c2)) (q (w 0x111c2dd833b08f6 0x23c2a583d9152e 0x84c22e86530fb2 0xf7a047c4270c0a) (w 0x30743f242138212 0x392047c08f0677 0xb8c5d040e5801a 0x23c233833a87b3)))) (q (q (q (w 0xf7e0f9831c811f 0x117630a8c0d0e51 0x13922ddc1751559 0x18744ff470f93c6) (w 0x12ce1f784b28e97 0xe9a3c7ca6f0f51 0x1e641a18879004e 0xb1c3c78b7f0fb6)) (q (w 0x1e3e04787e9084e 0xa5a418c64b160d 0x185c32182811826 0x18ca43cc7e71442) (w 0x1c4452d84f5017a 0x14dc0cd87db0fba 0x130c19b83850a7a 0x25444928119018e))) (q (q (w 0xfe438186fb0f52 0x186c50487e3128a 0x23c3f4860b084e 0x5dc43c80ed08ce) (w 0x1f341ab88310fb2 0x119c5668aa11526 0x23c3f487e512be 0x8ac2d6419b8fa6)) (q (w 0x1c46171831c870b 0x75429383930af9 0x180c27a855d03a2 0xa7c0fd821e8fb7) (w 0x87e2f6885083f7 0x1f96307836d12b1 0x1f1a418c4311221 0x10c448e4879850e))))) (q (q (q (q (w 0xc241c2852290ff 0x23a6307825904fe 0xa12141c2830cdd 0x183c0df89a30456) (w 0xddc08a88e88cdf 0xa141f1829f002a 0x94c27a860f0e5a 0x17840f18013001a)) (q (w 0x10c405f842f0856 0x16242a6801491d3 0x13fc1e78351123b 0x183c12c82690a02) (w 0x17840f1800709ea 0x966218842f0856 0x96413f88e90a45 0xdda12cc4f50c1e))) (q (q (w 0xaac0838015022a 0x1cb4291828507c6 0x137c1548621001a 0x13d412982590bd6) (w 0x78c0f380130c1e 0x13fc1e7891c820f 0x3741358b010a02 0xab431081070506)) (q (w 0x183c0f182590bd6 0x21e2083c25309ea 0x4560dd8289145a 0x18ec27f85830709) (w 0xa142f581ed04d6 0x94c05980b90cde 0x1cb41f181070026 0x183c27a81150a46)))) (q (q (q (w 0x13fc103826c8173 0x17dc42741158346 0x2fc50285ea8377 0x4540f68b930cde) (w 0x183c00981070172 0x26d205cc25309ea 0xecc13681ed0866 0x13fc1bb8b010b06)) (q (w 0x2fe00281a51702 0x2c041a681150b11 0x2e0405f850109fe 0x6440e18331034a) (w 0x183c29185211346 0x2fe05c825309ea 0xd458087e5065d 0x13d40d181150a02))) (q (q (w 0x10ca01ac0b904a6 0xa1415485eb08fa 0x183c0e1872d00a2 0x41e05c825309ea) (w 0x41c0c8c7430669 0x41e01a81ed0172 0x16642f5847d0015 0xd3413685890546)) (q (w 0x2e0428084ff1602 0x183c0f68107034a 0xd405f825309ea 0xcc45c08376820f) (w 0x1694337872d00a2 0x94c27a8107037e 0x1e8205fc0bf0172 0x2fc3d282890bda))))))) (q (q (q (q (q (q (w 0x1e746008b04817f 0x22bc00841078d5a 0xaa42f58429121a 0x147c1bb8051050a) (w 0x19c452681ed04a6 0x183c05f810709ea 0x89419741e38b32 0x286c19a42598a02)) (q (w 0x149c0e18259034a 0x41c27a80b903c6 0x9620f1c60f017e 0x14840e18331034a) (w 0x41c05c84f50a46 0x1552134c60f017e 0x140212cc259034a 0x17ac0d18115087a))) (q (q (w 0xa14155863b0612 0x70c39680510cde 0x2e412984f504b2 0x9a430780bf020e) (w 0x1f945c08190822b 0x41c134811503c6 0x2e427a860f017e 0x13d405c8258817f)) (q (w 0x241438334820f 0x2562083c0b9020e 0x162208ac60f06ea 0xd3427f800b0b32) (w 0x64627a832f137a 0x19a40c888870a01 0x2fdc0df803503da 0x183c2938a1b0a42)))) (q (q (q (w 0x45408380b904a6 0x16220c8c4f5017e 0x19a40f681bf16a2 0x140427f834d0016) (w 0x183c01a8331034a 0x45408380b904a6 0x2fc0c8836f09ea 0x63c28b8aa8806b)) (q (w 0x6441b480350012 0x13d405f8115020e 0x2e62f68816806b 0x2fe2a485451471) (w 0x17b44464035806a 0x45648684fc820f 0x21020c7c5f910b9 0x123c07241918bf2))) (q (q (w 0x15d20dfc429088e 0x1e420e1c2ab03ce 0x19f20f1c48b0922 0x46c13d42538a8a) (w 0x1a1c3e8866701ae 0x46e305871a81af 0x85613b821504f1 0x9a624584910e55)) (q (w 0x53a13fc0fb1285 0x1e9c0ca4283824a 0xab660081948547 0x94a1a6c5491735) (w 0x192445e42538a0e 0x10f62648c14870b 0x248228bc60317b5 0x11cc56a45498a86))))) (q (q (q (q (w 0x105626a84148aeb 0x29222d2c0df13f9 0x1834503460f86de 0x7ee0fd8b888c77) (w 0x29da11ec4d50479 0x13d45ff466f832a 0xd661ac893c8ce3 0x1b4213ac2eb04e9)) (q (w 0x3dc0d9467d8586 0x1a1e0b8838a8367 0x1ab6420853910f9 0x1b464d58ac30aa9) (w 0x14c643e853110e9 0x1c6e446853510f9 0x16fa396c5ed0ff9 0x187426045bf867e))) (q (q (w 0xb0411a44c18c9e 0x137c10e8522846b 0x223210ec6090bbe 0x15523a1c8410a82) (w 0x77c481479d8016 0x1f962fc887c8f4f 0x9da427c3470a01 0x151c470429b8536)) (q (w 0x152243cc60d09ea 0xccc008892f06e6 0x111c33d83d10852 0x131c54e454989ea) (w 0x273c40d48878c16 0x2a9a457c16905c6 0x308c35548e18aae 0x240e2fe887491d3)))) (q (q (q (w 0x2d24248835f10a1 0x132425f84c50efa 0x13262b18aa686bf 0xeec1d2848d0269) (w 0x1d440da841b00e2 0x8e411984bb096e 0x1b1c39e89230c5e 0x57c50988a71226)) (q (w 0xb8c3d2882f110a 0x12542468b48836b 0xda42f28c068837 0x162c2c6887d1502) (w 0x9bc18a8297036a 0x1324446846b04c2 0x15a43e341b586be 0x106e20d8718896f))) (q (q (w 0x12ee5ec8569052d 0x29e40b4848d0ec5 0x9f2317cae101da 0x1a41d8491d8922) (w 0x71c4fd83a5085e 0x2bd448e8b49026a 0xc5414b87a50c5e 0xec2317c26f04c2)) (q (w 0x1df44fd842f1052 0x6d41b181c70802 0x12dc31787190836 0xb8c23586050f4a) (w 0x12ec44a41b586be 0x9841378315036a 0xd4c2618850836b 0x43c00380b30bfe)))))) (q (q (q (q (q (w 0x190c1d5862d028a 0x301c54e8a2114de 0x192c300826f117e 0x154c2af846b098e) (w 0x109c13e441b97b2 0x98413782970836 0x13ca20dc1b5062a 0x12540c38b49082a)) (q (w 0x131c325846b091a 0x190c20a8c0a891b 0x122c09a8a211692 0x2b345508aeb0922) (w 0x106c40b85ff10a2 0x192c23586050f4a 0x39c13644b7898e 0xa7c3f382930356))) (q (q (w 0x2ed418784b7000a 0xa0419087fd021e 0x19042ca822b028a 0x2fb42f0842f116a) (w 0x1814566845905ee 0x39e263864b08d6 0x145455785650f8d 0x181431e83ab17b2)) (q (w 0xeac073864b098e 0x8ae25b86628357 0x290401c81df0351 0xa0407486d70c86) (w 0x260a074c2891642 0x3a43fe8663036a 0xe441cb849507a6 0x181439b84910992)))) (q (q (q (w 0x29bc2f088bf0c96 0x131c0d585d717b2 0x3a61d580e708d6 0x26bc0d4c22b0ff9) (w 0x175c5ec80e906f2 0x11ac1d580e70356 0x106c33140e7898e 0x123440b891f0ffa)) (q (w 0x2a4c0b6849e81d3 0x301a0b6c46b0c0a 0x178430e8c09026a 0x2f6414086410c86) (w 0x6a4263864b0c0a 0x131c3d280e902da 0x39c1e384f281d3 0x11ac32584c701d2))) (q (q (w 0x1c640b48a7881cf 0x2a4c07684930ec6 0xb8c14987e706be 0xa5440b80e7112a) (w 0x9f43e3828d0ffa 0x39e3e382930fce 0x2b9c38c849310a1 0x1f9c14a881714f2)) (q (w 0x39c42e80fb0526 0x3a63e3828d0ffa 0x5a40b6c4930ec5 0x2b24360869301d2) (w 0x1ff417180e710ba 0x1f1c14a8817051a 0x1f1c14987e704fa 0x21f44f0816c81d3))))) (q (q (q (q (w 0x2e0c57588410aa6 0x1804325875b10a2 0xa5440b80e9112a 0x217407d82930fce) (w 0x1f1c14687fd01ce 0x3a62d184de81cf 0x22420d4c1750ea1 0x177c52641ab8be2)) (q (w 0xeac0028b68836b 0x8ae27a80d313ee 0xa7e30e84d30c81 0x4f20d5c75b0355) (w 0x49e04c87b1024e 0xc3e3338b2b09c9 0x1a1a190c4ad147d 0x258402e823b0e82))) (q (q (w 0x19ac33686890d6a 0x1c443f68275173a 0x1b3c48988c311c6 0xad415f80f701de) (w 0x1174394871f0e4e 0xb8c0bb861507b2 0x3dc4158b1a80bb 0xdd40fc84608477)) (q (w 0x162c11d80190dae 0xba416e81ad0946 0x1d8c0ee80c5161a 0x22140f982e30b72) (w 0x1df4076887d0c1a 0x17cc02e87e701e6 0x20ac442885d08ba 0x1c44489827507b2)))) (q (q (q (w 0x2bec0bb87290d9e 0x185438f88a51186 0x176415805c8033 0x23ba00cc5ed0031) (w 0x12941f841f38946 0x8e407c41f989ca 0x8ee1b689f081f3 0x7e215ac2b714f1)) (q (w 0x6bc15bc8e317ce 0x8cc47582730d9a 0x1b320d7c17701f6 0x35a15bc0fb056e) (w 0x254407e801b0bee 0xb0c0fc87031226 0xc6418d86ab0d62 0x6bc07d8177056a))) (q (q (w 0x184c4af87cd0f96 0x35e3ef87cf0fce 0x1b1c3658b7b056d 0x1f3c3ef817701ae) (w 0x3ec309895f0f9a 0x3ec5ca40d78f96 0xf401f827e857f 0x3ec45580fb023a)) (q (w 0x276449c80fc807b 0x1a8c3338063031a 0x8e411986ab0cfe 0x1f3c4ea86c7063a) (w 0x22ac00d811d056a 0x1f2c07d87df007a 0x184c4af87cd0582 0x124c3ea403f8fce)))))))))) (q (q (q (q (q (w 0x8cc35780cb00c7 0x1e4c160803f04e6 0x22ac08c82b50f9e 0x35c3ec87df007a) (w 0x1f343e580fb0fce 0x1f3453c861312be 0x1f2c07d861312be 0x1d645b08062807b)) (q (w 0x35c3ec803d02d2 0x25c4309895f0f9a 0x1f345b38bc0807b 0x2fec2af861312be) (w 0xf63d4803d16ca 0x2f9201fc3fd1235 0x142c0bf81550f26 0x2d141da84a30ed6))) (q (q (w 0x28243e587e901f6 0x1f343f38471051a 0x1594329861312be 0xf660b803d0fc6) (w 0x1ea2031c4f517f5 0x304c30d403d807a 0x1f5c23586050fce 0x1bca065c7a9007a)) (q (w 0x32c32587e9011e 0xf63f3803d0fae 0x23e3f4808f182d 0xdac01e878f0935) (w 0x1bc1d340cb82c6 0x2044065417f868e 0x2fe43c3813515c2 0x18142b4861b0cba)))) (q (q (q (w 0x257c01e87e70b62 0x2b3437940cb8c26 0x186c32e8bf90196 0x18143f385b10ad2) (w 0x32e309895f007a 0x1d40bc83ed15d1 0x1f640bb856906fa 0x184c4af87cd007a)) (q (w 0xf24282407581da 0xcfc47f839d03aa 0x1dac170807482f3 0xcfc309895f0f9a) (w 0xf240bf40758196 0x84c03a417f96de 0x1d62b480cb02fe 0x10440c6c8dd0e8d))) (q (q (w 0x1f64309895f0f9a 0x1c40c64213807a 0x1dac1708213074e 0x1d422d84a309b2) (w 0xdac0bf8017085e 0x1974065833f02f2 0x184c4af87cd0c36 0x15a4302803d0fb2)) (q (w 0x1d63f3834b0b62 0x1d43f18a95011d 0x23e30b8a3480eb 0x305a065c5651411) (w 0xb9c390417f8336 0x1d603a89ea831b 0x66e21382111201 0x5fe309807502fd))))) (q (q (w 0x10410b80af1639 0x50418c8a730036 0x3cc4c982db0286 0x13643f1876b05c2) (w 0x230c47787e90196 0x1b3c48989510d3a 0x128c27287030dee 0x1f3c3ef817702fe)) (w 0x184c4af87cd0fce 0xf43ec80750fa6 0x1063d4828d0f96 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440071300866067),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,7932757550916841644097),(12,38387859353260756858052663),(13,153933775552517),(14,9187550532977523703905),(15,29961965646353113902888719171839629873414008258626),(16,84634842762105703742160901),(18,7674638256168252850309),(22,7674566192526900969608),(23,98967322140813),(26,127008962437301),(30,136904298627124),(31,279805883643345826814917484552),(32,1121515068900933684),(33,1540278905007824903),(38,1035941177416278159),(42,59847953106111429574983815),(44,29233155003409967067571156671931067075946933796868),(46,314473343895708103675260362781),(49,127008828194868),(59,70620673229266664238827656219510046724),(60,59243416400319521383055493),(63,72845344589573134576918664),(67,4422080338314117699579800034803847),(71,5172633494215527766799702256312454),(74,75262273670887686393045044),(86,207993875794555024665588318212),(90,609138438975003871658447847592),(92,12885893184),(93,279805582297442755326731616278),(95,15638257893),(96,100067639189659),(97,117661972979867),(98,968373436358566035),(101,1148554810352140457),(105,628947897750361596845895565510),(107,616549152330248669152697368628),(108,572010485298741280),(114,98966516703367),(115,16711950460),(116,9408970012505484394658),(117,1071984270166769830),(120,188022797295635),(124,11806479219254303629329),(126,1396163717401862163),(127,436896996973273119),(128,1540287703248461831),(129,959367336615452819),(131,16107118704),(136,117659959279767),(138,71335183677961896652873934),(141,1148541614467752086),(147,32071438929596323254228307310650990729),(154,8043748802220925706402),(156,1035950524204638342),(164,5152286701149998147341654684778638),(173,711654512695975969),(174,105563720646689),(177,14027227188),(178,9150598493085333971064),(182,123709353328668),(183,38387564200849228897583136),(185,1441214007528095761),(188,70126147119324484051976361),(198,69825498456095),(199,14362001461),(200,13422362677),(201,124804368744580),(202,1966243),(203,1121523314164293758),(205,5050884559070533019411012589469828),(206,70126147164342885991891080),(211,810742502202318980),(212,79173159493665),(213,1015893),(215,2292174757820628414921214653816879),(217,463910897484824583),(218,9261351020071109435565),(221,136353669947512),(223,8080646798915438805127),(225,9372076524908358353095),(226,74356280566225577106915463),(227,9076811512392852299977),(228,1035927981531652230),(230,1121514519010779269),(238,307041168527758110209454997532),(240,572008833883758614),(241,123709354000552),(242,77077913371531361771659426),(244,1040433780048076967),(245,15089914069593136472110),(246,102266259734690),(248,96725429056282854917668884),(249,1720497661725384759),(252,1010265461698437987236072407072),(253,77380144830929270763659426),(256,6383316631413488566420),(257,8276134276314787336632057165553712),(264,75263823593770421912248452),(266,11438305440069153112070),(268,170427993677839),(269,128452426897000134244352014),(270,631425288912419899384035377314),(271,14228070484),(272,4868293345967529398097962876371080),(274,8560320698775009263749),(277,345767763420896643920425357816352894009512),(282,1441220604597739537),(285,70126220906302428157190279),(286,77380661366789332052598982),(297,1121527164602982526),(300,574473397570477072627467960454),(301,5192866378963167584043198968291488),(303,837769598330101906),(305,1860056471602651191),(307,102266796662933),(308,1117016416941883512),(313,19647332212727234408218646),(314,1396185707164606511),(318,14228095029),(321,67102393593621030745907342),(333,1396149423549374486),(335,9445881518898898518175),(336,864795043847962779),(337,127558852305022),(339,5152281742740121736583994464714894),(341,1144046262788087982),(342,125908377215139),(343,1071983720276877513),(345,14905446628856040955950),(346,37781330218942360132517910),(347,53337565505627570028680177858665250822),(348,391848905736118303),(351,1445703312832987143),(354,1711436585461194781),(355,9408812373322977894601),(358,869298643609600157),(360,105565801316508),(362,8560320698774472663204),(375,14093884489946221633567),(376,869299743725289634),(377,869299742987010207),(378,1148524020670759074),(379,9408960997608574828742),(381,977380083239551028),(382,423386198627844103),(384,860288145685758111),(387,77380661420849020725223623),(388,1148522920622260386),(391,58488181990140950046975194948603789316),(392,1842008532686258180),(393,819742003734659205),(400,15237582618668124790857),(405,6510272543),(406,262474421489161483201370275844),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,92368775725188),(413,16644472884),(416,8560262140434175893637),(422,1040457422299537541),(424,954875284611965060),(425,1026932878649892996),(426,1026937276964839556),(428,3579060206902842753046),(430,4464621025928227135520),(432,468430991934283783),(443,963883583378350214),(445,1035945575865442438),(450,1148554810352263384),(453,3925366735148544090211014647609288722236047389),(454,257520847316015649066422771720),(468,15053020595190753755202),(470,923326993851793540),(472,932334193106534532),(475,986377388634980484),(476,123709354000547),(479,1148550411634647206),(481,1261043631737978900),(490,16108069005),(495,11806208975238846586912),(506,1585329197751574560),(507,1585336894332993567),(521,76775645059170552631640265),(522,9445881502405955821775),(523,77380661380308926490812592),(529,1085494519158989007),(530,8412688192242479177875),(534,1148538315999994054),(537,981902380739747986),(539,382843353869500436),(542,1013428127954034847),(549,3468379737512246435871),(550,17047003262),(553,3468379737510031573012),(554,1153058409375654104),(559,1013428127551529110),(577,74357719601440902302056625),(578,4685803661178187157829537433280644),(579,8560320698775009566884),(580,1085493418036633764),(588,1585336894332985417),(589,15034122396),(592,544997683828957249),(596,1585320401255530527),(601,12986944720490987782175),(604,69824827367455),(606,2150173131189928875084353894891550),(608,1148550411634614491),(609,1121514519011033236),(612,1121528813467656393),(625,1040457422433755271),(635,15436906723),(637,70427898945374174726889620),(641,1062975420302393508),(647,7379269648765816537155),(648,13208337187765825708079),(649,1697914241036107814),(651,9187550532427432140998),(654,7859218307239346413620),(658,1117003217701371920),(660,9150490364358582894712),(661,616563963369035775440288284806),(663,8523368657784918950023),(664,1035953266943271017),(669,75264487739607473058291860),(671,1080989268317249641),(676,2743314285655405377495088322901066667818909828),(678,9076883578784056991945),(682,9798992004),(694,136901345738806),(695,20771337592410081520240230993746149422),(696,9408771818932743168154),(697,2535563670948496279326200072478766),(698,9187509990133973196998),(702,1121523316177797284),(703,13429734148748914294828),(706,314470321470415540720478142508),(707,131957302001868),(708,131957301805228),(712,1720444883556900943),(719,633902378211998707192077582498),(722,69218862224589580804358277),(723,9408965512752537133215),(724,69218862422775455957721223),(725,1080995317645164718),(726,1144046262788145326),(727,42207877518690417524345286283314208908),(729,75264487739614619883831465),(730,12987016794579310878752),(731,14130714927699797540944),(732,170428463505427),(733,1261061226876813329),(734,2292184663456931848695686485114912),(735,1085494519158907081),(742,77380144857964065217847501),(759,7859209291242790887558),(765,9445881521099732934719),(775,70126220951342823417462991),(780,8191075032088595030158),(785,1153058409375523029),(788,277331515939669825596911108140),(793,9482775003198496850098),(797,69823657410009289765150852),(801,1153061708313116862),(802,131401304367238),(816,21763099804354644795244548),(818,730469250679269276163846062086),(820,9076816018191838306482),(822,1823994134176776196),(823,633902377990552182424838856854),(824,616566683636723464728281989286),(825,2398346971950310670344),(826,139654687866932),(827,125358553669716),(828,170980568334368),(829,972894630655205523),(830,4612172442924493283345),(832,3318029),(834,3547409),(835,479170744036687511012086748975743252226077),(836,1823994134915096582),(839,15302197373),(841,3514649),(842,9076811516241478590614),(843,3416349),(844,3547421),(845,3468280650071825096723),(847,1769972931565568044),(849,3252519),(850,1860056470931382327),(851,14942340130748496445506),(852,1697913690206576695),(853,1783483730447679532),(854,1035937873780482153),(855,1819512527466643500),(856,1842030525603495980),(857,71946757446607022262525175689526820870),(859,69219231389185426411004063),(860,1855552871975280672),(861,3547445),(862,12885426229),(863,594281345004146898479219261636),(865,105563586043937),(866,981897982156210240),(871,3547457),(872,9408879935013365555346),(873,864771401797632064),(875,80273342496892),(876,1040453574143418569),(877,3514697),(879,129757943210147),(880,14610298737421724516418),(881,139653278580861),(882,963850593599782998),(883,29233155004771096251301176074476658079882593624070),(884,31435650338658765123092488),(885,9408947493956987871391),(886,3449175),(887,3837386685926659776550),(888,14227767349),(890,17046683769),(895,1720444882482896927),(896,1008886589873487968),(898,3383655),(899,34155954870289455863308310),(900,2695489),(901,1585320400316342304),(903,980554901272097694701622673440),(904,11806488200064608370720),(905,1121515618656649341),(906,544992735355519031),(907,3481969),(908,85766269542453),(909,1080990362728603753),(910,8892362091552025682056),(913,1720444882482815007),(917,1117012568181407864),(918,12214804534),(919,3416445),(920,3416373),(922,693316547372101469488722214934),(923,9445854497301805670601),(925,572010483352526879),(927,702640711069343772),(929,1080973870054187113),(933,633902378211994207992644591822),(938,86871887847441),(947,4706086069875033720009534223843460),(951,12214255669),(959,1144031963700273247),(960,51509735027119074660969475826635653124),(962,436896996771946527),(964,4464580475937247166496),(965,72846082639502610793832584),(966,8486403092793753395252),(968,119860593524904),(969,810733703222796349),(970,1867897),(971,1585329197751541825),(972,1031442526463664276),(973,99136086640987943144554504),(974,981897982155833478),(975,40878608940755437874414784485063458950),(977,4685909891719199383574),(979,105565801275548),(984,869296994543485073),(992,2271810634803806764752605657825289),(1000,1787965339640979460),(1005,9187519006128850935945),(1008,1697926886091186270),(1010,15435874357),(1014,1720444883154198590),(1016,193528073035808),(1019,876598),(1024,1585336894333083680),(1037,1720444884026400823),(1038,77078171589914098054824056),(1040,5030552625516973389041000359534712),(1041,9150553421901131186296),(1042,2535563673064448460008581669249041),(1043,170432825581599),(1045,67),(1046,1116972980930379896),(1048,1108009767845380243),(1049,74356907868128918866485383),(1051,9408965508355497582782),(1052,1080990367828877417),(1053,123159530176565),(1054,9445854497302006898889),(1060,16710631477),(1063,8560320698774203957381),(1071,136354743689336),(1073,7637744768020833730696),(1077,1144038014705451036),(1079,1396163716931723271),(1080,131956697071669),(1084,1040457422434017446),(1087,9076816018189959184531),(1089,1013423178742210624),(1091,9408852906269715611783),(1099,11806208974138932191261),(1100,4685981958111478079561),(1101,194065949966356),(1102,1720444882952577055),(1103,436896997308620808),(1104,1540284404713701407),(1105,9408812373322977894598),(1106,3383639),(1107,3383607),(1108,589329584920166268654061879304),(1109,154485544902678),(1110,279253415614398484),(1111,4685968426419391750173),(1112,10330613578273650876436),(1113,1720444884228038718),(1114,1153061708313116883),(1115,1153058409308422345),(1116,3579091736497073070109),(1117,38386973832966430800666646),(1118,1153058409979633880),(1120,99136086640974748803276808),(1121,3383679),(1122,6936791021115222950025),(1123,70125667467947571225600133),(1124,7969952822025367224453),(1125,7969952822025367494789),(1126,8006751685094735937600),(1127,1157565308677881920),(1128,29319919505397767626555414),(1129,1400681613029351489),(1130,572017632325910560),(1131,999917878961578119),(1132,2398346971950310670356),(1133,111225640025578959729721392),(1135,436900846740488224),(1136,1121528813736173783),(1137,3514721),(1138,508960088569380881),(1139,8523368657784919367830),(1140,262465353659940037060821401609),(1142,210015244132399),(1143,1720444882952658999),(1144,139653278580789),(1145,11474167580812160262173),(1146,4685765758937796493344),(1147,262470492037476332793191841836),(1148,972895731307806868),(1149,7933005284632488460420),(1150,62870636653085369849487502),(1152,68916741670855888258367620),(1153,15301836853),(1154,9076798001594171465878),(1155,1445725306958438462),(1156,4516322870451773115206901572833039801252888580),(1157,436900846740176918),(1158,1031444175731146949),(1159,1026913082406740077),(1160,1108009767845642418),(1161,3547447),(1162,19647258425745441542086678),(1163,1396185707835744294),(1164,4685765761687045324832),(1167,16711606396),(1170,3449161),(1171,13023869734385554604100),(1172,31435650338658765257310216),(1173,3137847),(1174,4685936918815998222391),(1175,8855482116403384385732),(1176,72544109497576525491961989),(1177,194072325898302),(1179,3514711),(1183,1589806406750928928),(1184,3579091724402914983968),(1186,1585329197751541792),(1187,9445818464106941382829),(1188,188572754493472),(1189,1376309),(1190,8228216236355917185054),(1191,1441220604597764125),(1192,3547417),(1193,15033172021),(1194,1144031964371361887),(1195,136903426220116),(1197,981897982156111924),(1198,1121515618522431560),(1199,106114952658996),(1201,99136086640987943144570948),(1202,851279847053607069),(1203,34156139369260888378179616),(1204,1157565308677881968),(1205,1157562001888608368),(1206,16711688316),(1207,139654687866965),(1208,136901480054836),(1209,180871810416648),(1210,636374026718118887518549606536),(1211,9187455948036076707892),(1212,92368641007625),(1213,136904231526496),(1214,65289853509024612403519621),(1215,154487222747158),(1216,3800421132487614529556),(1217,16711123008),(1218,193520556818461),(1219,77078245480485829578571935),(1220,170435510198327),(1221,1720444884228038750),(1222,3449113),(1223,2398355985746635161608),(1224,1121523316177813670),(1225,1396151622304055327),(1226,1950163645703176214),(1227,9445818463007429492817),(1228,1002816059322052936641653391366),(1229,8523409190731657134287),(1230,9076770979995400183955),(1231,1004420922860339230),(1232,77077913376038260135559344),(1234,77380144799408473029337248),(1235,1736825),(1236,9076843046387410083975),(1238,124809201172684),(1240,75264118773201901591314632),(1241,70126220906302428157116551),(1243,1112516666678870180),(1244,633902378211998707190869541023),(1245,11806488233050628382752),(1247,12101532540045925842961),(1249,176475777458198),(1250,2271899778577775274351287710793772),(1251,591805161882311353947127013526),(1252,9408947493957323702462),(1253,9150287690829337731133),(1254,7969961829224622252167),(1255,1724914395572043808),(1256,9076798001594171441302),(1258,227053312335894),(1259,77078097884006443927306402),(1260,1540287703248609299),(1261,72846045705458973427204232),(1262,12101951378659562012680),(1263,564566552341255224669725327508),(1264,31133049917344037193621526),(1265,119688342092277903713206338),(1266,9408961006405808742613),(1267,4685936917165254303791),(1270,968391031363379333),(1271,74356907868128919269482655),(1273,237501021814816),(1275,609136625549358428175966994566),(1276,4868352776762445137906007257776264),(1277,8560262142083443769477),(1279,633902378359595187678180262094),(1280,65289669010057028514799751),(1281,38387564200831634563792928),(1282,17047707834),(1284,1148554810352271576),(1285,963857187447693335),(1286,1144046262788169902),(1287,1261048029985816583),(1288,11806479192864883843104),(1289,170428664832031),(1290,15089945617330784911409),(1291,1441221704109490207),(1292,15680241429891399680048),(1294,15034081436),(1295,9408961004756541432034),(1296,1076488417469587590),(1297,5172623584951930333818784113606856),(1298,12618473758708697120855),(1299,15302197301),(1300,1121524413810147453),(1301,1376377),(1303,1376341),(1304,14228455549),(1305,1867944),(1307,1121524411595202672),(1308,2031784),(1309,69520614082128731387387936),(1310,544992736026689568),(1313,14228455477),(1315,76774685508650569832857622),(1317,609136625549358428175966994583),(1318,8892375604550803300525),(1319,1085497268072390820),(1320,1121526065091354820),(1321,9076770979996407218326),(1322,959366237707739270),(1323,62870636630567370705928208),(1324,1148540514955755550),(1325,1121527164602982497),(1326,1720444884026351671),(1327,227054990180374),(1328,1540287703248609302),(1329,12101573076290862891025),(1330,436899197472735254),(1331,188022327394359),(1332,9224480049372071608498),(1333,9408879927867479834831),(1334,193520556703773),(1336,10330568524685056933917),(1337,1261061226339942420),(1338,1121523316177100897),(1340,2398355985748178763798),(1341,309519165997544756919495245870),(1342,9408884439714182586569),(1343,9445881521099398504670),(1345,9445881516150522241214),(1347,616566985794377865346520776836),(1348,8449581680390569533588),(1349,70126220906306276448305288),(1350,9445881516149314142367),(1351,117111814070405),(1352,9076770979996205965462),(1353,1121518367436087446),(1354,1148554810352140489),(1355,972894631594926228),(1357,1153058409308528856),(1358,9076798002144061571207),(1359,8191327264457945768071),(1360,1121518367436087431),(1361,75264155684704446714396840),(1362,74357461301979076927676551),(1363,1121528813937500375),(1365,9076770979996205637767),(1368,1261055728110796808),(1370,74357129229057803783684231),(1371,1441187619047702557),(1372,1013428127148531847),(1373,70125667490465569496432773),(1374,1441187618913443871),(1375,9224493560170953719986),(1376,8449581680389965119635),(1377,1040457421494231173),(1379,1396185707835744278),(1380,1396185709312221239),(1381,131957301805245),(1382,1121518367436087494),(1383,170434436251703),(1384,38387453493361538668937248),(1385,75264155698215245596508328),(1387,8892362086054467592393),(1388,11806353092076257116189),(1389,77380661380308926557970608),(1390,71637415074307212777652360),(1391,4990042282019735149658621567631494),(1392,9076798003793396162710),(1393,70126147096801536703266948),(1394,572010483352567839),(1397,9445854497302006997205),(1398,71335183677961894102401192),(1399,131957436235919),(1400,206716307120201),(1401,959366236768223379),(1403,170430141284407),(1404,227054990114871),(1405,1540300898059345975),(1406,34155991763769906499420168),(1407,1400689310483095607),(1409,4169292959169311309841),(1410,9076843046386605293731),(1412,1148554810352263394),(1413,572010484829003831),(1415,1261055728110698504),(1416,1589822351347335190),(1417,15033376864),(1418,16643981413),(1419,8855148803293056737310),(1420,14362288214),(1423,16643981365),(1425,7969916788280345002120),(1426,65289853518034010883276933),(1427,74357498236005668642668679),(1430,2398346975798534316054),(1432,14905446628856175190060),(1433,9076870068535266394247),(1434,70125372315538792245166215),(1435,1261048032200392721),(1436,9445881521099197178046),(1437,5050909320894186727920939218616524),(1438,176480139853886),(1439,1035941177416278183),(1440,4685968444013389815863),(1441,9187523507530461675646),(1442,572008835561562167),(1443,1148550411634647238),(1444,119860593524860),(1445,69823436013043914066395305),(1446,1085493419445690537),(1447,1085493417432424617),(1448,74357830281905344559308966),(1449,1148522919883980959),(1450,756690507694350397),(1451,1040457421158785193),(1452,1085469776657326242),(1453,633902378359595182179548192902),(1454,15033172053),(1455,1148554809681158351),(1456,12080291892),(1457,435580207154399965940830382033066233430045),(1460,594281345004146896280397348996),(1461,4990069519723467428909853051265186),(1462,1261048029314711559),(1464,1585320400987365407),(1465,3579028674007997480992),(1466,193521630584849),(1467,391848905400377364),(1468,1121527164602982598),(1470,1121523316176773159),(1472,8560320698774204096645),(1474,631419546256495266526410383522),(1475,136352394838068),(1477,71635791567149200395419796),(1478,40878608940755437874414784485063458949),(1479,1000352269977598010409617891360),(1480,1080990367829262441),(1483,1144014372185055295),(1484,1040457422299799716),(1486,14905446628856040898589),(1489,136901277696052),(1490,136355548889141),(1491,139654688415870),(1492,139654687866944),(1493,756683909819277361),(1494,1080956279209861169),(1495,1076480171736342663),(1496,131954348261428),(1497,1117002668415320073),(1498,864796144030818462),(1499,9445854497302610878665),(1500,9076838540037728886919),(1501,65894242622850078675615876),(1502,1000352269977598010409483690016),(1503,1148550411634647175),(1505,69218862422772157221511304),(1506,8449626716386238996644),(1507,8707894644217054830756),(1508,8560262142083443753095),(1509,1085487370991116421),(1510,435607954930828453739312737378324975894534),(1511,8376897640729629046573412863066116),(1512,70125667467947571225632933),(1513,70124376051729629281689736),(1514,4685909891719535009847),(1515,9076811516241478590662),(1516,1148554809748234455),(1518,876597),(1519,9408884439714182652111),(1521,628946386297930151885490462885),(1522,4685765761687045275670),(1524,105565801250971),(1527,4624924244112600568747583270477956),(1528,1121528813870391512),(1529,4685896368825488080928),(1530,572010483151011871),(1533,15302295604),(1534,42374233867021091497122782124558704840),(1537,609136020865056176127402901638),(1538,1035942826683719814),(1543,9408961006405607497944),(1544,8194885799283518799185743884771360),(1549,1121515618656747572),(1552,9224480046622016987283),(1553,1787969188669833225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2635110,get4 s2635110 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2635110 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17945718029090d 0x15c0b183a680eb 0x257c3e68177023a 0x3ec01e87d90c26) (w 0x2842057c0410fae 0x7e40a0c6b1046e 0x1a4c4a886cd0e06 0x35c16c82df015e)) (q (w 0x2c2c3f48a950fc6 0x1f3c3ef828d0f96 0x5dc02087d70fce 0x257c3e6803d0fb2) (w 0x1ea42b483370c26 0xe0418b89668287 0x2544397811d0c4a 0x5dc4a287030df2))) (q (q (w 0xb7c53d816387f2 0x32c3f180d705b2 0x2c2c1ac8a650fd2 0x1f9c3e787cb01f6) (w 0x184c4af87cd02ee 0x1043eb803d0fb2 0xa340a187d30f52 0xb0403b40cb8f52)) (q (w 0x304431286810d4e 0x1bf436786b30e5e 0xfe44a287030df2 0x16ec16f82d914f6) (w 0x5dc08e805b0036 0xd643e787df131a 0x5dc3f380fb14ca 0x257c3e6803d0fb2)))) (q (q (q (w 0x1bec3cb40778c26 0x1f2c06b80770287 0x184c4af87cd12e2 0x1043eb803d0fb2) (w 0x2ba065c7e30196 0x2d842b487d50a3a 0x1f4c3f387cb0f52 0x1ea4146898d0196)) (q (w 0xb6416f8140815f 0x7e414687cb01ae 0x1ea405786cb0df6 0x1f9c3e787df0fc6) (w 0x1f640bb80410fae 0x184c4af87cd007a 0x1f2c58587e8815f 0x257c3e6828d1412))) (q (q (w 0x1f5c01e87d90c26 0x10605785650082 0x1ea2057c6cf1375 0x155c50440418082) (w 0x5c41618b728197 0x12bc5888b708283 0x30c06085ea82ff 0x29ec0b180768187)) (q (w 0x299416c82df0286 0x9bc07d80d706b2 0x1f640bb87e70f9e 0x184c4af87cd007a) (w 0x1f4c58487e31746 0x2543f440778fae 0xf43ec87d700ee 0x306c309895f0f9a))))) (q (q (q (q (w 0x237a031c0630082 0x1bb45334077894a 0x1ea414687cb0286 0x257c3e6803d0fb2) (w 0x3d40bf40958c26 0x257c3e6803d0fb2 0x265c46840d78c26 0x167c28284a303a6)) (q (w 0x24344ad8b4f0b02 0x1f643c38a8d053e 0x50e3248557007a 0x16743c9848f1219) (w 0x2d3c36385cf0636 0x2d4c4ea8b590b06 0xa5c0a182d7060a 0x1f9c3c389710f96))) (q (q (w 0x1f3401e87d902ee 0x1dac2ab861312be 0x2543f1864901ae 0x25407d8ba2812b) (w 0x1fa44968ba2812b 0x11243c68477012a 0xf43ec87d30082 0x1f74309895f0f9a)) (q (w 0x1f5a031cbfb00c6 0x1043f3806312ee 0x1f7449687d680c7 0x180c30287cb0fd2) (w 0x1f3403186070c02 0xf43ec861312be 0x184c1be82fa807b 0xcb201ec041007a)))) (q (q (q (w 0xcea020c4510036 0x1c45e1403d807a 0x3dc5b64063883a 0x2561d9874a80e3) (w 0x308c08b829b0d55 0xf9402640d78b72 0x45e147803c809b 0x29320a1c0530745)) (q (w 0x19020b1c4f50a86 0x21d20e9c6090c3a 0x136c0a742138bf2 0x24fc3cb421796a6) (w 0x17e401e427f82ee 0x91c17982828537 0xf0425e42478f62 0x2f94097862501f6))) (q (q (w 0x23bc364872f0d2e 0xb0c18d86c71186 0x230c477847905c6 0xb8c161831b0d8e) (w 0xb6e26a881c8507 0x223216ec5f70355 0xa543e142e98bf2 0xc160d5885085f7)) (q (w 0x25218bc2910079 0x36c2aa4095899e 0x37c464431981be 0xd1e2fc83048677) (w 0x2a1a1a5c2951485 0xd0c54484870066 0x176c51384730ac6 0xd2c32a8bb70bb2)))))) (q (q (q (q (q (w 0xc5c13082fb052a 0x39a17dc2950f66 0x88c0e4434b8bf2 0x6c4288821a8447) (w 0x86617582190b26 0x86e413892b1139 0x2b82175c2fb1749 0xe7217dc60b099e)) (q (w 0xbac5d8435f86ce 0xa3c2f9803c85d7 0x21021b3c5ed0f8e 0xa3c3e343798bda) (w 0xe0601383b0851f 0xe4632a864d0b59 0x15f427f83490b11 0xa6a1cbc54509ea))) (q (q (w 0xf063fe83b58526 0xe5a1e9c5ff0fdd 0x81c5c54397834e 0x2942100c20109fe) (w 0xd0c5c0826b0a92 0x151427a86031732 0xf6624185d2840f 0xd4427f81a515d9)) (q (w 0xddc1d5892f0b12 0x148c29081df0382 0x1eaa0e0c4f5016a 0xd414d43518782) (w 0xf0643f801486ef 0x29421bbc377123d 0x13d4498834f07a2 0x10c455f43e58a8a)))) (q (q (q (w 0x162457643f18c3a 0x106e1ee841e8823 0xd4222cc46d1515 0x39c434435186ee) (w 0x188423e8abe86ef 0x11e62fc837688bb 0xf2228c94908a1 0x1fcc23ec2930bfa)) (q (w 0x106a241c28d06a2 0xdbc11e43cb8796 0x424297423d8b42 0x123624187aa8837) (w 0xf42418351144d 0x1ed21a8c48d0512 0x17944734483945e 0x12562fa8376891b))) (q (q (w 0x2ce224fc5f70ced 0x12de58485970bbe 0x205a25dc89f0ef9 0xf225ec80b0bea) (w 0x171450644d38512 0x14ac1138049074a 0x13d41a8826f1322 0x137e5818752844f)) (q (w 0x2e64285c47d10ed 0x14464b78853089a 0x145619e83c71695 0x147612b80dd04d9) (w 0x22f2288c5110f91 0xb0c43545498caa 0x158e44a88190cba 0x11f643b847d0f91))))) (q (q (q (q (w 0x20642b180a309bd 0xfa43e4829503a2 0x283415585ad1322 0xf542c481df03fe) (w 0x13d42a2825309fe 0x1444421844d08fa 0x223c1e6896f10a6 0x11542a987c884a7)) (q (w 0x214c21f8253079b 0xed43e4425392de 0x11f62d888bd12d6 0x25bc429843f04a6) (w 0x214c21f847c84a7 0x33c3b2447d92de 0x25bc429865d0926 0x2e9c33a847d04a6))) (q (q (w 0x25bc429843f079a 0xf0e07d83c284a7 0x1134129857d0a15 0x199410a42538f92) (w 0xf3608e80c900b6 0xf2226c2930079 0x240223ec2930d7a 0x125c5a444df951e)) (q (w 0x123c2fe887516be 0x94c2fc8763060a 0x10c10a450b819e 0x141c442869f0d42) (w 0xb6416f8279114a 0x29cc34588a715ee 0x7c42fc835101f6 0x1a3434987310d9a)))) (q (q (q (w 0xd4407d850b14e6 0x6ba021c47d02ee 0x20ac0fc86b105be 0x7dc18f41f982ee) (w 0x1a4c39786cd0c4a 0x7e210ac2c10d1a 0xafc15b88e305b2 0xade0bb882b0d9a)) (q (w 0x198215ac2d90569 0x209418d80fd01ae 0x6c15b882b035e 0x244c4a8811d10de) (w 0x5dc15a81f90e06 0x242459840d781f6 0x6c43780d705be 0x1c0c4898951023a))) (q (q (w 0x5dc15a882b03f2 0xb0c13f40d781f6 0xa54021844c81fb 0x7e65d783a4835f) (w 0x3b446181f31525 0x9fe26c863a83e7 0xf6215bc2e114f1 0xd44137860309da)) (q (w 0xafe54d854509ea 0x180c05a82ab044d 0x151427a835104de 0x135c56642279536) (w 0x77c1cb43d986de 0x81e2398206872f 0x17a450f85a109bd 0x484096447d8bce))))))) (q (q (q (q (q (q (w 0x4b616a857c8243 0x2a8a16ac9a91365 0xd44137846d091a 0xf41498a30891b) (w 0x3ec50544df860a 0xb8c5d6827289db 0x142e16188ae84e7 0x144607382930d1d)) (q (w 0x137c5f88195040e 0x12ec42e4207807a 0x243c31244bb86ee 0x2eac18f86c90e5e) (w 0x216444f87788ac7 0x227c3b6457d90ca 0x15f42b18809100e 0x544158815d0976))) (q (q (w 0x18dc31a864504da 0xe9c50f80570052 0xd041e3865d0316 0xd5c1b28a8f0016) (w 0xccc295811304b2 0x22dc149835104de 0x17942f485510522 0x10ec21584270852)) (q (w 0xe8a1a0c1950872 0x2cea21dc36d1352 0x12ee2a8840f0b8a 0x23522b1c00b1775) (w 0x62c32282a70efe 0xd44129826f00da 0x1b92153c6c30b16 0x166c15386d31616)))) (q (q (q (w 0x9bc0898551003a 0x2f92153c25306a2 0x1d7c07d82c302d2 0xa9c1bb88551012) (w 0x12ec1d38563092e 0xd94324825309ba 0x10e421d852b0682 0x179421484270856)) (q (w 0x22dc149835104de 0xa9e30185510522 0x1c043728bd50545 0x19ec2f782a38da6) (w 0xcc21a0c357088e 0x295a151c3570546 0xc74274822f0126 0x275445486c70dee))) (q (q (w 0x191c16b8145028e 0xd4430188bb04a6 0x154414987b701da 0x1eb41a8826f0222) (w 0x1ee414882930d86 0x11fc240851915e6 0x54418848f08f6 0xe3c1c982a304ae)) (q (w 0xda41b68341067a 0xa4c1a8835706ca 0x232c30185510522 0x2d543e34093854e) (w 0x1efc5de87c2828f 0x19ec1a18a32863b 0x98c35c43418526 0x191c4ca870284c7))))) (q (q (q (q (w 0xe941f683db09d2 0x177c07581ad0092 0x19e221dca7d0b42 0xb5c1d2827b07da) (w 0x3ac32381ad0092 0xfb433c82788977 0x13760d6851b05aa 0x15c4fc80550ed1)) (q (w 0x1563818951023a 0x62c022814b162d 0x13a41f6823b074a 0x13743d680ff00aa) (w 0x11ec23f84810976 0xe1454b8011091e 0x3ec13182530876 0x15630183510aa2))) (q (q (w 0xe8c1e380670841 0xb1406b418b873a 0x1f0c3e387bf0eae 0x1be44a8872f14e6) (w 0x1eb41f684e90e06 0x1542478047074a 0x62c19e84450022 0x94c1c285550876)) (q (w 0xd4428380fb04c6 0xa9c46582910526 0xd042a886030126 0x15601e84df040e) (w 0x11ec07581f908b1 0x123436c8aab008e 0x232c14987b7066a 0x8ea0c5c5510c06)))) (q (q (q (w 0x125c3a486c5080a 0x1b0c0ba86d3091e 0xa440c5805502ee 0x24c15388cb0aa2) (w 0xf426f82070682 0x81c01e82930f72 0x1f0c06b87c680ab 0x201a049c7bf0f6e)) (q (w 0x1eb206bc75d0a16 0x21c06b80fb04e6 0x62e1ba80ea810f 0x28120a3c1470f59) (w 0x95c05a8abf03ce 0x9bc30185550f3e 0x2d62a284f506a2 0x204110815d010d))) (q (q (w 0x162c4d4835104a2 0x180c2a284f51666 0x1cf4391876c810f 0x9e40ae891304e6) (w 0x82405080d709da 0x271c04381a309fe 0x162c1f48a4b035a 0x2ccc4d483730ce2)) (q (w 0x24344cd80b51772 0x15141f2892f0872 0x13c4129851109ea 0x9bc301864b09de) (w 0x122c5f8829306a2 0x13841bb84930922 0x2840fe8080810f 0x2a6c2884081814e)))))) (q (q (q (q (q (w 0x443ce4087810e 0x21e1488086816b 0x1eda0aec2931465 0x8dc13f80931162) (w 0x1c0c0a0876912a2 0x3f43cb83f905c2 0x1ecc3e387c30eae 0x19741f287b90f5a)) (q (w 0x141c0ca815d1536 0xd441498291010e 0x7b4132845c8127 0x170436f8a4f022a) (w 0x58c27a854b0b36 0x5a4161891882bb 0x1d7c4048377035a 0x13d40ae8a5b0a46))) (q (q (w 0x28742a583510c06 0x21820f3c64904a6 0x79c51941f9892a 0xa440438093117a) (w 0x24e01e829300aa 0xdbc06c84a31599 0xb8c13187b70f22 0xa4c3d6835102ee)) (q (w 0x7e445e864904a6 0x5720f3c291010e 0x79c3dc8a5b0b32 0x5760438293117a) (w 0x24bc32e8b5f1219 0x79e27a85451536 0x7f63d680ff0ed1 0x9b44b285a70f72)))) (q (q (q (w 0x111c53580370f6e 0x287c2ef85e51202 0x115432e847d0b42 0x38414983510c06) (w 0x2d430b8037832a 0x125c0ae81e7084a 0x81e0438291091e 0x1db43b887970ef1)) (q (w 0xb5c57c87850dee 0x8262d08b390b4e 0x4cc09b857103f9 0x17842f184fb04da) (w 0x1edc01b86030412 0x109405a8207047a 0x125c070815d03ce 0xa4c0438291091e))) (q (q (w 0x13ec136413386a2 0x18f445a81378bc6 0x4de2f0813683fb 0x2ce416b87850ed1) (w 0x25940fe84db026e 0xdc0ca86030266 0x81c11e87b70b42 0x5740f38425016a)) (q (w 0xa44247849701c2 0x1ee41a88293010e 0x12f201bc0870526 0xd443db87b91616) (w 0x240426b83128267 0x109c1b78a91159a 0x2d401b82530266 0x125c0ae81e7084a))))) (q (q (q (q (w 0xa4404980e1091e 0xd441378603010e 0xde02a803d0526 0x20a02ac0150169) (w 0x2e345b440838d06 0x120a043c4f50382 0xde01e8293006e 0x299a049c58f15a1)) (q (w 0x244c376827b16fa 0xb8c40d873d0e72 0x220c05ac35101f6 0x2d43d641338f6e) (w 0x162c2cc813301ae 0x2c24129829306a2 0xf427a803708ee 0x2d432982be816b))) (q (q (w 0x2d601b847706ee 0x35e2a284f50259 0x2afc07481c30455 0x10cc06b81a304ca) (w 0x345828087075e 0x151427a82930f3e 0x704301835104de 0xd4413786030526)) (q (w 0x21e05a8545007a 0xdc23a844d0f71 0x11ac4bd4087810e 0x21e01b803d010e) (w 0x21e043849f0355 0xb5c17184b704a5 0x21c4ab40b586a2 0xb0c53c4087807a)))) (q (q (q (w 0x2f32074c0fb02d2 0x20ac364868d141e 0x11c44bd412d82d2 0xa4401b803d010e) (w 0x17d442b4087807a 0x5dc3d6413390ba 0x1edc38987c6826f 0x6f40c5415d806e)) (q (w 0x62e2a9801d0326 0x5720e0c5f50eed 0x138401b84770892 0x11340aec37d010e) (w 0x21c52d8a328387 0x125c02a41e7889a 0x94c2d08207891e 0x119c3db87ad1682))) (q (q (w 0x113404380370386 0x79c2c58351062e 0x79e00885628387 0x1f0a104caf906a1) (w 0x1efc3d6882b0d0e 0x254438186930d9a 0x82432480b48443 0x308c129811d0442)) (q (w 0x229c452800115f6 0x21c361882b0a0e 0xc5c3d6835101f6 0x635181c30eae) (w 0xf0c08e80c91845 0x20ac37080010d16 0xd4407d80870d86 0x1d5c3df83170f5a)))))))) (q (q (q (q (q (q (q (w 0xf341e140018386 0x1c2c381891312a2 0x1d5c1ac8a650002 0x20ac28380fb0f5a) (w 0xc5c0e186c306a2 0x572000c7b7010e 0x113401b800108ce 0x20042588b628003)) (q (w 0x1b1c37b83f509ce 0x3dc4cc40879056 0x11343da40b5973a 0xdc000844d12ba) (w 0x11cc420400185ba 0x11ec02a4037860a 0xbb449983f682bb 0x7cc45641c3896a))) (q (q (w 0x5dc00080cf010e 0x21e1fc835105c6 0xf74506842d00a9 0x1f6c0dc83a50b8a) (w 0x2b4c157887902f2 0x15441a8826f06d2 0x35421b41799536 0x211c021884483e7)) (q (w 0x27e40bd84ed03e6 0x674100819702aa 0x2dc12e8b850936 0xcdc1a183f10186) (w 0x5e430185b300aa 0x287c3188a7d0c4e 0x1f6c368855109ea 0x9bc54d864d052e)))) (q (q (q (w 0x654000826106a2 0xcfc56e8a50816f 0x193414b87db016e 0x4130835104de) (w 0x69a05bca9b0aa2 0xcfc06b83c9118e 0x89c0ef841115da 0x98405b865d052a)) (q (w 0x2a6c27a85510002 0x15444ba8a50816f 0x152414b87db1536 0x4130835104de) (w 0xe3c2e28b788187 0x65e12e83c081af 0xe94151801316d6 0x2d3406180d705aa))) (q (q (w 0x153414b87db1586 0x5e405b85490b7e 0x9bc30184f51536 0x15441a8800104c2) (w 0x4cc3618262816f 0x15241a8848f03f2 0x114a061c38504a6 0x4cc36180fb095a)) (q (w 0x2dc1b480c281af 0x7442e283a48187 0xa5c06185170a4e 0x9841a8826f0a92) (w 0x154430188b70002 0x1dd43c982b88187 0xd441bb88551012 0x2452099c00104c2))))) (q (q (q (q (w 0x201c3b9875d0f26 0x13b4099804310ba 0x82c04d80970296 0x30405e848f05a2) (w 0x18cc21683a513f2 0x73c0f486270c9a 0x18d40d681cb03a2 0x145c29380d313ee)) (q (w 0xd44000826104de 0x3445b85510c06 0x11e204bc0c30862 0x1974313818f035e) (w 0x4130826f052e 0x86c3b9409b86a2 0x53c0ad877f04c6 0x29c247848108f6))) (q (q (w 0x1ee400e82ab045a 0xc8c192832704a6 0xe4c04d82950c9a 0x161c04b8369071e) (w 0x2dc1a883550186 0x65c00388b70aa2 0x20c204bc0150c06 0xd44137844704ce)) (q (w 0x204dc4310c06 0x86c3b440c3868e 0x26c06141798efe 0x180c00a8197012e) (w 0x26e2148910812f 0xe44116814902f1 0xdb408987b9003a 0xc9c0698aa304a6)))) (q (q (q (w 0x152414a864d0646 0x1544301835104de 0x4ca069c097116e 0x189c0d7809d029a) (w 0x1974210818f03b6 0x27600085c50a3e 0xcc04e801d03f1 0x97c152833b08f6)) (q (w 0xe9c21484470182 0x1bc00583450136 0xda41b681130546 0xa5c04b88b7016e) (w 0x9841a8826f01a6 0x30c2a886030002 0x74455d85548137 0x30c04d8527037a))) (q (q (w 0x9bc04b80d3052e 0x180c000826106a2 0xb544fb40978aa2 0x197428b829507ba) (w 0x25c2a68a7d06ca 0xd441378603116e 0x11ec22b40978aa2 0x7443e3409b8c06)) (q (w 0xf9c1ed80eb074a 0x115c2a8809b1692 0x70204dc60306d2 0x29ac4f782530436) (w 0xda422b84a306a2 0x11ec4d6409d8c06 0xda422b809b013a 0x204dc5e50c06)))))) (q (q (q (q (q (w 0x1e8c021409d8bf2 0x3ec4b68297102e 0x26c04e837710ba 0x9841a8826f012e) (w 0x217204bc0b70002 0xd5c1b480d70086 0x2a5c0638515092e 0xddc05b83510002)) (q (w 0x2d040214097812e 0x109c00e885d0b16 0x41a880970bca 0xc1440b83770aa2) (w 0x10e31a8252803b 0xd44137801d052d 0x17e44b6800104c2 0x76000834b0002))) (q (q (w 0xda04bc40d00a9 0x41be801d0bf2 0x26e23c8000803b 0x5a05bc09d10b9) (w 0x233c5508a93017a 0x296c54d86330c6a 0x109c23384f507ca 0x94c48180178b62)) (q (w 0x260a05ec09d0002 0x7442080bd010e 0x21d2043c09d110a 0x1c642fe88af14ea) (w 0xe142a48253102e 0x119c04e8087111a 0x4a4061809b016e 0x452043c3510002)))) (q (q (q (w 0x138c36b85c1090a 0x13d41a68a5b0846 0x152414b88bd0f4a 0x4130835104de) (w 0x62a05bc4670a96 0x119c00e890101b6 0xf6408740bd884e 0x1c0028a8f1522)) (q (w 0x119c1a8826f0c06 0x10c22a40c1884e 0x229c2a980bd104e 0x58408c868b0f8e) (w 0x106c297877d01da 0x66c06380db0dae 0x743d283511202 0x76060842708ce))) (q (q (w 0x19742d68295072d 0x2dc307888d002e 0x13d42a28a5b1536 0x119c21380c1003a) (w 0x5e270800104c2 0x1d8c00b827d0001 0x26c00080870bf2 0x2f92000c001031e)) (q (w 0xa5440b4017857a 0x3ec3e381af0f46 0x2741bb800106a2 0x7618389fe8003) (w 0x18043208bfd0c85 0x10e263846b0c96 0x39a043c2890535 0x241c50b409b876a))))) (q (q (q (q (w 0x41422d409d85ce 0x5a439f40b7885e 0x42436940bd97ca 0x2f4424440c1820a) (w 0x1ee2061c40f067e 0x25e41c640d39686 0x252c01e40d78e8a 0x96c56641138522)) (q (w 0x71a08ac46b0002 0x13a2099c605084e 0x44c51c41499136 0x5e606388b0829b) (w 0x13cc0c5c4cb03c5 0x65c20381e2832f 0x67656b8794832f 0x23f404f804b1809))) (q (q (w 0xdea0d7c04d00fa 0x29542ba853b0756 0x1ed401e87bb0002 0x17dc2fc85f50f8a) (w 0x16c4224803b0bda 0xee1fc87b307da 0x2a5c592899d0669 0x11c59141c1884e)) (q (w 0x1e44529833d0382 0x109c23282c70c16 0x206a0e0c465085a 0x225a0e5c71f1186) (w 0xa5c0708757028e 0x57c08c86930d9a 0x1eb4063826f01e6 0x57e2fb87b5029a)))) (q (q (q (w 0xaf40e7c0e10079 0x1e420e8c7ad028e 0x1ef20f4c2fb1522 0x1f0c32c858d0002) (w 0x13644dc41f38f92 0x21e04387aa83f3 0x2a5c26c876902be 0x119c2138bb71362)) (q (w 0xeac00086491462 0xa245cb42018c0a 0x28c44d884a301b2 0x8043e480010756) (w 0x44c3d6803d02ee 0x20cc33d833481b3 0x28c4213833d13da 0x36601e860501b2))) (q (q (w 0x1f243b482e717e9 0x1eb43e381770402 0x1c4c06c42018226 0x3663e3894b0402) (w 0x1eac5cb8abd14b1 0x44c3d6831b0512 0x1ecc1b581c08403 0x238c4c589450f92)) (q (w 0x80436386cd1186 0x38c52a82110946 0x7440bb85f9007a 0x120c2338427152e) (w 0x1f1c3c180d90f86 0x44c3d680010f7a 0x2634458856c81b3 0x2612100c7b70d96))))))) (q (q (q (q (q (q (w 0x85447b87030956 0xb640bc8a6512a2 0x83c14487ab01f6 0x5dc100831b063e) (w 0x31c0e880e10eae 0x44c3d687bf0f5e 0x1d5a0bcc03d0f6e 0x15b2100c985092e)) (q (w 0x3c4020420981f6 0x1c0c37b8951114a 0x82453287bf0402 0x43de803d0776) (w 0x1edc08987ad02ee 0x19240f7859e8083 0x2adc18e82d71662 0x1eac24b8757028e))) (q (q (w 0x12ac30086a70512 0x299402084a312aa 0x1efc3d781770412 0x1edc08987ad0f06) (w 0x1061dd80d9007a 0x1d5c064832d089d 0x1ef453283bb0f7e 0x44c3d681770002)) (q (w 0x6c24b80d90f6e 0x26340bb82090232 0x10436386cb114a 0x1edc08987ad007a) (w 0x120c3e385f901b2 0x285c1738b3c8083 0x128c3c884d10ed2 0x44c3d68a931522)))) (q (q (q (w 0xf206cc4270c0a 0x42c52a87ab002e 0x3b457287690212 0x7443d6817701b2) (w 0x295414d40178226 0x3c626c8aa101b3 0x57c3d5810d01b1 0x5c3e480f10ed2)) (q (w 0x1f1c51787b50082 0x109c00b87c903d2 0x1f1c3028a2f0f6a 0xef40bc40178082) (w 0x5dc2fc812f09d2 0xb743da81d10f5a 0x1a3434b8113018e 0x3843ab89510e06))) (q (q (w 0xb743da85f9007a 0x46407d808681b3 0x5dc06387b701b2 0x5a06cc1130f5a) (w 0x5e3e380d90e26 0xcd206cc113026d 0xdac30e82fb1842 0xd140e084f70f22)) (q (w 0x3862138799058e 0x3c61d984cf1445 0x2e443cb83f9124d 0x44c3d680010f86) (w 0x66c065810b8f66 0x1a3a065c4670f06 0x13541ab80cb069e 0x38407887911146))))) (q (q (q (q (w 0x181402080010f8e 0x130c19b842708ce 0x1e42065c0170906 0x35a070c47b09ae) (w 0xc44ed87bb0a66 0xcd4085834f0056 0x26c4076810506ae 0x3845498aa1159a)) (q (w 0x1ef43d9818d0ed2 0x138408987ad0002 0x130c19b804101b2 0x32c3e480170906) (w 0xac3cc868e8057 0xae00b87c70906 0xf2065cb450f55 0x15d434740d784ae))) (q (q (w 0x1e441ed83e10f8e 0x28ea070c04108f6 0x1eb407081770002 0x128c01587b70226) (w 0x1da2070c7c71462 0x123c3da41058656 0x2a32085c79105ba 0x1c1c3d9410d8c92)) (q (w 0x16c42fa87bb0a76 0x44c3d680010f7a 0x1044a5803d0412 0xb743da80170f8e) (w 0x2d4a00bc02b0f6e 0x1924086863d036a 0x25542ab86010b3a 0x1e0c2fa890b0f76)))) (q (q (q (w 0x5c3e1810d8f6e 0x42c4a5803d0412 0x1edc07081050082 0x5e06c87c70056) (w 0x1eac16b89c315b1 0x187432482890c82 0x291c08987ad0c02 0x414104810d0f22)) (q (w 0x17e43e1803d0f6e 0x16d431241058eae 0x1a344a8872f0e06 0xc3a085c8d90232) (w 0x1ebc27483f50076 0xee06480cd0f7e 0x1cbc312857b179d 0x32401d86f90dee))) (q (q (w 0x824532810b019a 0x51c082894b007a 0x38406c80170eae 0x1efc020802b0f6e) (w 0x1eb400087bd0f8e 0x14e438a40178226 0x33c0f8403b86b6 0x15843e2404182d2)) (q (w 0x386167803c81b3 0xf2082c1990079 0x37401e410b84da 0x38e071803c81bb) (w 0xf2086c26b0079 0xa1c01e412f918a 0x5e612a803c826f 0xf20c6c2cb0079)))))) (q (q (q (q (q (w 0x68c01e4199833e 0x67e0d2803c8337 0x69a0d1c261052d 0x259401e41a584c2) (w 0x316062803c834f 0xf20dac8cb0079 0x98457141c195e6 0x7a64f6803c83a3)) (q (w 0xf2100c5ef0079 0x2e0401e421b96ae 0x89e33d803c8443 0x2fba017c261005d) (w 0x96401e422b84c2 0x6fe13081be845b 0xf2072c26101c9 0x98403a4035806a))) (q (q (w 0x8ee147803c80eb 0x1d9a11ec51d0079 0x58c01e425184c2 0x7f60fe803c82c7) (w 0xf2104c2090079 0xb34093403d97a6 0x49e12781950482 0x1412120c9730f35)) (q (w 0x93e2c085d5078a 0x8ce0d8823311e9 0x34402f83390481 0x16e452e878111ee) (w 0x12c429b88a71186 0x16341fc8ad1094e 0x90437b87968483 0x5dc11985bd046e)))) (q (q (q (w 0x8ce171858d0a6e 0x8de033897d1059 0x179406cc0d9125d 0x24604885248483) (w 0x94e30f81790bd5 0x42a04bc401012d 0x140a12ac179031a 0xe4223825787aa)) (q (w 0x89c416819f01c6 0x67e30589d08073 0x9662138465058d 0x2c7a12dca0114a5) (w 0x1e6442f425d8be6 0x4cc22f88910166 0x1e54248848b002a 0x5422f80b30f32))) (q (q (w 0x1ca00ac4910916 0x158446b8027046e 0xd0c54486bf073e 0x109c44885f510e6) (w 0xe7c46b838084bf 0x109c1a18a8904c3 0x986222826084c7 0x97a132c2eb1025)) (q (w 0x17640ca82630f2a 0x4d409984c5038e 0x11a40ca8055012e 0x54248848b084e) (w 0x11c3c58a388267 0x4cc2648015021e 0x1844234836308be 0xec2087c427038e))))) (q (q (q (q (w 0xd8c21382611192 0x1e840ce8132826b 0x11a40878ab9026a 0x4cc2648419002a) (w 0x159c0f1410f898a 0x2c198832f073a 0x106408780110772 0x122c24880150266)) (q (w 0x14e430a400b88d2 0x16042ac84fc802b 0xaec53c410f867e 0xcc10281a48267) (w 0x176c4db84fd088e 0x66428241358bb2 0x2f2c1d3419d8ac2 0xf1c24e41c78ab2))) (q (q (w 0x15640ea8486840b 0x171c5db8b1e84bf 0x9840ea8bc684c3 0x1cc12f85d90be6) (w 0x12742148a89004e 0xe741e38419083a 0x97e2ac83430746 0x1bc01380751511)) (q (w 0x188c58f40758686 0xcc1d385050b8e 0x1e642ac8343004e 0xcc1088b1e8067) (w 0x692019c799055a 0x156454a8be30186 0xe9c0148b1f0912 0x11ec24e82050912)))) (q (q (q (w 0xd0c00583690066 0xa62f9825f0ab2 0x26c3298135176d 0xdec50e85590686) (w 0x97c014825d0002 0x43c38e849c8053 0x2a2412885e500d2 0xa400280e5037e)) (q (w 0x16a2014c5590686 0x79c0e883330806 0x15641a182ad0856 0x44201835e8067) (w 0x10740ea80728137 0x64c1d1839d090e 0xcc54480db0662 0x125c247809b055a))) (q (q (w 0xce1a185590052 0x123c0198075038d 0xa62ac83430052 0x79c04d82210761) (w 0x125c544848f0bca 0x89c2ac82ad039e 0x1272019c3430052 0xcc41d6839d0832)) (q (w 0xa41138559055a 0x2f2203ac0330686 0x6d204dc09b081e 0x1d2061c2210bca) (w 0xa406183430136 0x43428240758ab2 0xf204dc61b0b8e 0x14c51c819d0b96))))))))) (q (q (q (q (q (q (q (q (w 0x2f242ec809b0096 0x89c15680c3076e 0xa403a84291512 0x1d3204dc3430ab2) (w 0x5540a5875502b6 0x25444f987b881cb 0x1141f680e5023e 0xe8c02b8069008e)) (q (w 0x31c24580330136 0x10a4240847b1512 0x1d41db8bc9083a 0xa411382ad0186) (w 0x121a019c3430ab2 0x10a45448033021a 0xa62ac802900ea 0x10742f681a90fe1))) (q (q (w 0x21744c481da8067 0x67409b85cb0ffa 0x1c0c48985f30332 0xe642ac83430066) (w 0x17b401484651456 0xce014846f1626 0x116014846f1625 0xec403ac0691669)) (q (w 0xa7c2e089868137 0x12402382848187 0x22c0f640498742 0x167426d83eb0dd6) (w 0x14602881c48117 0x1412072c0d70bd5 0x2c62086c5830336 0x205a087c02908ca)))) (q (q (q (w 0x21f449681358476 0x43c2f685f30436 0x52e02283431456 0x1df20adc5d91391) (w 0x2fa40e041938bda 0x1bc1d885f3047a 0x4e432881110742 0xab40ad863f09b6)) (q (w 0x2d3c137802908ca 0x1d427a85df0bb2 0xd0c2ac80331456 0x75c1d041118b3a) (w 0x119431c8139082e 0x156401980750052 0x2320d2c3431456 0x1d403183eb0452))) (q (q (w 0xe540d283430ab2 0x2d4c2ce80330052 0xd0c5158b4f055a 0x76c2e48b5a80c7) (w 0x44411180630742 0xcc014846500ea 0x177c2ec8a2b04de 0x15641a1850509ea)) (q (w 0x2d4c3c281928067 0x275c40b406385ae 0x2d3c2f6847b01fe 0xd0c2ec82ad1456) (w 0x43c2448033135a 0x26b40618193008a 0x156424485050066 0x43c03185df0bb2))))) (q (q (q (q (w 0xd0c0228a2b169e 0x17cc0cc4033855a 0x1bd45158033008b 0x11424340338296) (w 0x1cb40198a2b0ab2 0xcc09b8a2a8067 0x16740ad40338be6 0x14402440458272)) (q (w 0x116022837a8093 0x224c46684b90ef5 0x12418482f10602 0x43421a837d055a) (w 0xcc42d8343136e 0x179c014847308ca 0x1dea024c559090e 0x2c2c4498b530f0a))) (q (q (w 0x1dfc0f0405185ae 0x205417a82f31126 0x219c15682d700a2 0xd0c2ac810d08de) (w 0x11cc42d87fb01f6 0x18e014803308ca 0xcc0148473170d 0xd5c0bf877a80eb)) (q (w 0x1a400883a10186 0x2c2c44982990136 0x3ec0318075119a 0x3400280490ff6) (w 0x219c21a837d055a 0x11cc019885b08de 0x12244db802908ca 0x121c2ef83430a0a)))) (q (q (q (w 0x22c39540118ab2 0x224c3bd80450186 0x216c58580510656 0x4dc3e240458bbe) (w 0x114028c7fb0093 0x10d41be82ad119a 0x2e644db810d08ca 0x219c00885050912)) (q (w 0xa423784730066 0x2e1c2ac84870686 0x4601484730066 0x2c2c022cb871029) (w 0x1fec031863f1126 0x177c232885b136e 0x219c28285c70b86 0x4423784730066))) (q (q (w 0xa41a18559090e 0xa423980330092 0x440cc87c48023 0x46019802908e6) (w 0x1c0c1ab89510e69 0x2c7a024c4e508a2 0x4401484730066 0xa624987608023)) (q (w 0x20540bb816910ce 0x18e24988668067 0x92c544802f04ad 0x9401c802d0142) (w 0x5541a1800500da 0x122c04b846f0066 0x219c13480890022 0x55c3bd81670e9e)))))) (q (q (q (q (q (w 0x2b02012c0630ec2 0x20403385550c32 0x9a40b28089004a 0x59c3bd874f0922) (w 0x25c031876102ae 0x554433846f0916 0xb606d8ac0804b 0x91c1f08237073d)) (q (w 0x81c20280891042 0x5541a182ad005a 0x1dec0ba874f0066 0x940b5876102c2) (w 0xe65e187c4805f 0x4941f0813d0132 0x20843d882470592 0x81c22084050112))) (q (q (w 0x1d3c0198155055a 0x1d840b0877b02ea 0xbe017802502d6 0x29c12383e10071) (w 0x10140198155055a 0x5ac3b082070112 0x5843bd81750e9e 0x195c1944039804a)) (q (w 0x23f409d82f3042e 0x22401c8127014a 0x36c0918207080a 0x1d3c3bd8761005e) (w 0x13840ba816102d6 0xab40aa8033004a 0x3d402440258022 0x1e641cd885b095e)))) (q (q (q (w 0x941a180db005a 0x216a017c49310ce 0x124c43387990656 0xe606f85288067) (w 0x1dec01780338066 0xe640168032805f 0xe2017c77b005e 0x14294403381b6)) (q (w 0x1bc3e24005801a 0x40c55887fa801b 0x1c0c4a8800d105a 0x219c01cc3ff09ce) (w 0x4444584a3099a 0x216c3a78057004a 0x12b401c40498f32 0x94008888b1126))) (q (q (w 0x1e6442d874f00ae 0x24bc1f4815a8073 0x1cc0918561029e 0xeac0088343105a) (w 0x219c01c82ff001a 0x24400280490926 0x161038033005e 0x224415e88e50a49)) (q (w 0x222c2378867102a 0xcec294400d8022 0x362f2800d005a 0x441a1849701b1) (w 0x2b2c097400d801a 0x1f140088343033a 0x125c49785e7005b 0x340e780110686))))) (q (q (q (q (w 0x17a4016402f8736 0x73c0178a89092e 0x254408e400d801a 0x3d425784e70e06) (w 0x15c012879910b6 0x4444583ff0ef6 0x61c43381830e9e 0xcc006800502fa)) (q (w 0x222c5ba8524800b 0x47c4a887030022 0x1d840678057004a 0x3ec3394005800a) (w 0x14a411e87fb0562 0x1bc0cc81370472 0x4444587c50a4a 0x1440a8057004a))) (q (q (w 0x9608b814c801b 0x572002c005001a 0x26dc1e889051522 0x11942138343178e) (w 0x14a405981d50ac2 0x216c3cc80270f8a 0x9c2944005800a 0x12441208a88801b)) (q (w 0x442378343001a 0x89a006c00510ce 0x11bc1a1800d163e 0x1552002c00510ce) (w 0x363cc81e901ba 0x38c22081431059 0x7fc085823d007a 0x179c1e885891596)))) (q (q (q (w 0x15840cc819d178a 0x1f1400280110686 0x9e26281e2800b 0x42a016c64f1505) (w 0x57c0fe402f8336 0x1da45da81a305a6 0x124c0a282a90f56 0x454510808f0502)) (q (w 0xbdc325811b0086 0x1f240698887098e 0x181423384270226 0xac3dc800b0f8e) (w 0x28da019ca2b0f8a 0x1eac21e8769013a 0x43de816917ca 0x3b401987c70f5a))) (q (q (w 0x119c302842708b6 0x1ee424981470eae 0x28ac3e281130056 0x1f1401587b9004e) (w 0x10f43d540279456 0x51c04e88af0ed2 0x1f0c0f984930eae 0x189c0138aa715d6)) (q (w 0x181401587b90066 0x44c3d680010f7a 0x21a013ca2b0f8a 0x44c3d68757115e) (w 0x1f1400087bd0b1a 0x1eaa015c4931456 0x17e409584d30506 0x1eb43d787bf0d2e))))))) (q (q (q (q (q (q (w 0x181c5db40338226 0xc6c59b8b970f66 0x1eb401986c90d1a 0x194c31384e10226) (w 0x1eaa019ca2b0f8a 0x33c10484d3017a 0x5540c087450066 0xf5c203875709e6)) (q (w 0x1f0c32981e30926 0x1edc08987ad0056 0x28ac3e28471004e 0x124c0a3402b827e) (w 0x28ac3e281130056 0x1ecc1ad8a628057 0x15e449287bb0aba 0x2eac07c867d0d96))) (q (q (w 0x44c3d680010f7a 0x9c3db8a2b0f8a 0x28ca019c7450a5a 0x60401987c3181e) (w 0x1d5c23884e101a6 0x28ac3e287c90926 0x1f0c20480328073 0xe4019c19709e6)) (q (w 0x192c249875703c6 0x138401587c901a6 0x39c51587c508e2 0xfa015ca2b0f8a) (w 0x3a201cc74512f2 0x278426987ab05c2 0xd6c01c81850eae 0x43de87b31722)))) (q (q (q (w 0x28ac3e281130f5a 0x9c3db80f502aa 0x273a01cc7c70f86 0x78a01ec6ff05ce) (w 0x11c427080d30066 0x51c01e87c90c96 0x1d5c0ac80270f6e 0x1f1408987ad0926)) (q (w 0xac3b487c71456 0x34c51480388067 0x1edc01e847109c2 0x44c3d68159004e) (w 0xe63e38a2b0f8a 0xcc01c85571465 0x51c0ac803d01a6 0xac3b484930eae))) (q (q (w 0x44c3d684e108e2 0x9c3db8a2b0f8a 0xac00b87b88057 0x1f22015ca2b0f8a) (w 0x128c08987ad168a 0x1eac51587c50056 0x32a019c0270f6e 0x1eb42ab861b0c0e)) (q (w 0x128c01387b70226 0x5c3dc84710056 0xe65198a2b0f8a 0xcc30387371449) (w 0x1f0c4c587390dda 0x1edc00087bd0072 0x1ee401584a3004e 0x28cc51587c5002e))))) (q (q (q (q (w 0x1ee4015818b0f92 0x13ac51587c5002e 0x28ac3e280170f72 0x1e2200bc4830056) (w 0xb8c56c402787be 0x1e00383128057 0x1caa019c295002d 0x113400b4039897e)) (q (w 0xfe1388a60807b 0x5a021c55b002d 0x79400b4049826e 0xa3400b4063898e) (w 0x17c3e8870e80cf 0x238c08f81190e16 0x16dc315406d8d26 0x1d62a7801680e7))) (q (q (w 0x5a040c105002d 0x6f400b40878abe 0x2360cc80168117 0x5a047c1b9002d) (w 0x150443d40918ad2 0x5a43b040978a6e 0x26e37188948133 0x27626784d500a9)) (q (w 0x5a050c1db002d 0x279c15940a58aca 0x2f626b8a9e8167 0x3c204ac60b0129) (w 0x2c60140c38c16 0x34e008853a8197 0x18a206cc60b03f1 0x65411640db8ad6)))) (q (q (q (w 0x39e2b589c481bf 0x5a074c243002d 0x158400b40f1848a 0x3e6126801681eb) (w 0x5a07fc23f002d 0x19400b406b80d6 0x1a6034801680cb 0x5a081c1d9002d)) (q (w 0x68400b4105836e 0x5e0378016821f 0x1402037c4d9033d 0x44e0218111811a) (w 0x7b208ac0430ba1 0xe208bc0f101fe 0xd242824039898a 0x2ecc46041238b02))) (q (q (w 0x5ca092c83f0e9e 0x4963a781250e12 0x49e27a80bf09fd 0x1552097c48b00a9) (w 0x104c1ee82d513f6 0x1834157854709ea 0x43c112413786d2 0x23e209cc0bf09ea)) (q (w 0x21c30d413b869e 0xb942c9862a827b 0x167420a85d2827f 0x14c400886ac8287) (w 0x1d40478b50828f 0x52e0ef85aa80eb 0x10c2c180f10ba9 0x10c046850481e3)))))) (q (q (q (q (q (w 0x131c4438ade829b 0x16040a641578c16 0x150c2e64159921a 0x26844a3821c82b7) (w 0xf8c0ab415d8b2e 0x109c2318bd70c86 0x2a5c097415f898e 0x124402a412f8402)) (q (w 0x59623189a50916 0x8bc05383cb013d 0x27e2c58aef11b6 0xea20b3c5f30091) (w 0x7ac1d44173942a 0x30603580c082fb 0x3645a985c1106d 0x4440a6810d0bbe))) (q (q (w 0x15206cc04309b2 0x101c56d410d8112 0x10c046824f00aa 0x3c2aa414d8c9e) (w 0x9da004c0130012 0x3ec0808bcd05be 0x4e0b0877c801f 0x218c10583c9083d)) (q (w 0x2a6074807d0152 0x7b2080c3cf1595 0x5844a6417f84a6 0xbe070802e8303) (w 0x152070c1790cd1 0x193c01686410c3a 0x1520bcc4c70c16 0x165c32784c102b6)))) (q (q (q (w 0x4260848ab482b7 0x60e0bb83f91479 0x200a0c2c0610f81 0x238c4048813128a) (w 0x197a0c3c6150e4e 0x1ac2aa418b8c26 0x1284083419380ca 0x666567819e832f)) (q (w 0x65e589819706f1 0x2d4c0d380810151 0x61a040c195061a 0x542054c839032e) (w 0x190c577809f0182 0x200c40983f9101a 0x6bc0cc409f9012 0x27c16b8b5301d2))) (q (q (w 0x5840c087490eda 0x2a40aa81750d86 0x1ca439289130e2e 0x65c40487eb0c2a) (w 0x269c31388390316 0x1a41cf409f832a 0x81c10288fb0aaa 0x11940ca81e9044e)) (q (w 0x17cc034c055067a 0x27c12c865f012a 0x2560b389a70c26 0x30a04fc34f01b1) (w 0x31416940a9887e 0x4542aa8583047a 0x1674084840b0dd6 0x1d4407c80a900aa))))) (q (q (q (q (w 0xd3c0918337137e 0x1e54046804301b2 0x244c36d8a130efa 0x210430a87290e4e) (w 0x109c30581470ffa 0x2a604a85f3134e 0x30659f804f08c1 0x3a604680430141)) (q (w 0xdc4230804f008e 0x2c4c2f680a8808f 0x144c0d88bcc809f 0x1ff443e88850ec6) (w 0x2544367882b102e 0xe2402d85ed0e52 0x23e419b849301da 0x185439386db08c6))) (q (q (w 0x41c1bc88390092 0x2f5c1ab85f30402 0x25408d8463110e 0x244d384270c16) (w 0x2a608785a4812b 0x39204ac3670129 0x3447d861d09ee 0x115c2f981e900d2)) (q (w 0x2c2328259153a 0x269c213860b012a 0x60c1bc40698012 0x2564d380690db2) (w 0x2c4a072c6e71799 0xd9c05c8107012a 0x2f5c4cd812e812b 0x109c3058463110e)))) (q (q (q (w 0x22c59340b98012 0x187453480d70aaa 0x13d45ef8501121a 0x14b429f8139011a) (w 0x1b642f980b9012a 0x269c213860b00d2 0x13c008879480d3 0x244d38069102e)) (q (w 0x13e2f980250bda 0x13d40b1808f02fd 0x1e5404ac009077e 0x109c305804f0be6) (w 0x13e0b389a700d2 0x50c02180070455 0x18f4249861f022e 0x55c0af859d028a))) (q (q (w 0x118c08d800b084e 0x2432781650c16 0x18e0048062800f 0x8ac03d806b0145) (w 0xbe408b80f10312 0x1c18183090616 0x193c0af81650236 0x2f5c4438c05009a)) (q (w 0x109c03184930c16 0x1e00484630016 0x40c1a980310145 0x23e40c4814d0286) (w 0x51430f8201022e 0x18f42498007004a 0x13460283ab0b3a 0x18c0ab80cb02be)))))))) (q (q (q (q (q (q (w 0x118c4438bd702ca 0x13c327800b0236 0x269c213860b00d2 0x5643ca40078012) (w 0x21a4009835d111a 0x136426384a3134e 0x1c26a84cf00aa 0x4e1bc85ed0be6)) (q (w 0x81447d825b0aa9 0xcf454b8227039e 0x17cc009846503d2 0x131c4d384270c16) (w 0x1c26a84cf00aa 0x43405340078012 0x152009c17b00fe 0x3e403f80130816))) (q (q (w 0x161417788f68027 0x13e25880928063 0x15636786bb03e1 0x1642009c17b0025) (w 0x12c427386f71186 0x1b4366406387de 0xada015c1710056 0x135c35b406981e6)) (q (w 0x21c087884e80db 0x1ce2c6807280f7 0x2a9203fc1c30ef5 0x2cc45c740878c1a) (w 0x1c4077805f0cda 0x5dc0a48055023e 0x1c0c4a886cf07f2 0x2c447440558f2e)))) (q (q (q (w 0x52408f820f053a 0x2b64020812b063e 0x1060bb82bb019e 0x126410683f302f9) (w 0x1fb418d871109d2 0x230c3668703122e 0x1a2c3498951114e 0x1c2a038c2e302ee)) (q (w 0x1f4436689e311c6 0x5dc53c831b1282 0x240f6409385c6 0x29e00483b08147) (w 0x842058c00903f5 0x245a940b98012 0x35e00481168197 0x57206cc00901b1))) (q (q (w 0x2404f40f18012 0x27e596877a8013 0x10635d86990081 0x19c40280550fdd) (w 0x2134425881f0066 0x2c7c23381038bfe 0x42606a86f0820f 0x41e58f8467020e)) (q (w 0x119c086c5ff1069 0x211a083c107163e 0x11ac233810716ba 0x43f24107963e) (w 0x4560198b1e821f 0x222440782e300e5 0x1dba08bc56b0fee 0x1af4119812b80ce))))) (q (q (q (q (w 0xfe429b81170a1e 0x197409e88710136 0x41c58f8605021e 0x1dba04dc11509c2) (w 0x228a02ac82b00aa 0x2434087c96306ae 0x1540638447066e 0x1e5c37d892517ba)) (q (w 0x1f9429b84270d7a 0xd1c000803300ce 0x4083809b0186 0x19c02a4117963e) (w 0x14dc29e886c80ab 0x277c19b810e825f 0x2f7402a80c7088e 0x12f43cb86fb124a))) (q (q (w 0x409780c3084e 0x154084810280ab 0x41c58f8117022a 0x29a02ac2e90136) (w 0x26e03680b7017a 0x642053c0330cb9 0x15658f847900aa 0x188a05bc5fd0425)) (q (w 0x1541a38091014e 0x19c1e940a7963e 0x2c7c1a580a6817b 0x30e4248b1e814f) (w 0xf24323814b0b11 0x14141d385df05ae 0x73400b807b0266 0x267c48280b901da)))) (q (q (q (w 0x1814000876300d2 0x1c641a187990c4e 0x11b40488259040e 0x254c05b81770bf2) (w 0x30c1a3809117b2 0x4ac58f8055014e 0x128c0594017963e 0x17c54980930cda)) (q (w 0x22b408f80ed01de 0x225444282e300e2 0x1562fc81770366 0x123c3be809b1219) (w 0x4ec44a87630e76 0x31c06784c30bf2 0x1dbc233860500aa 0x11e400087e51056))) (q (q (w 0x263a02ac0670322 0x214c171809300be 0x17fc41581771096 0x212c049885280d3) (w 0x20ac03480d501a2 0x1a415e827c80d3 0x1540868055017a 0x2dc47080551076)) (q (w 0x1560618017163e 0x1541a380a513c9 0x240a02acb1f002e 0x1541a385f90022) (w 0x4c5d94017802e 0xb8c5f9405580ae 0x1b3c4a8804080d3 0x19c58f40418e06)))))) (q (w 0x106020879680e3 0x205a03dc017031d 0xcc2fc80fb13c2 0x1ec58f80010fca) (w 0x221402040338ede 0x1af42fc83f9105e 0xcc58f82e90516 0x67)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,207993875794555023565875363844),(2,9150616501986083668020),(3,17114521721),(4,631422266265752898393848455220),(5,123709488275657),(6,8449577176790337634356),(7,3813863041891659549596842699998469737383649309),(8,132506520821961),(9,8892312515668482334856),(10,206716307038281),(11,14429388853),(12,38387859353260756858052663),(13,153933775552517),(14,633902378359595187678180262087),(15,29961965646353113902888719171839629873414008258626),(16,84634842762105703742160901),(18,1581108),(19,96718530149646271223537696),(20,1117016416941178908),(21,21103644608685959512247600497935228948),(22,1148550411231813822),(23,8449410521610939695156),(24,4259615213976105121872004117032728697103548447),(25,8854977640667082563613),(26,127008962437172),(27,136903761297480),(28,9150598493086072537208),(29,544992185599729719),(30,2039860),(31,103366957998183282588966951),(33,16175145189),(34,136347495432244),(35,40878649498144284453102837642296352820),(36,1499188),(38,126457260597391),(39,38387564173818284277743648),(40,136347495350324),(42,614091105309861621242291748873),(44,29233155003409967067571156671931067075946933796868),(46,314473343895708103675260362781),(49,4685936918815461416992),(50,9731907719),(51,2039991),(52,4685896368825353822240),(53,9731907717),(54,8449613206687674048671),(55,9408807868623033196694),(56,12281905205),(57,38387564223371075929112638),(58,1108018014988288175),(59,436899197473046560),(60,59243416400319521383055493),(61,8053768245),(63,74959230559257430934028343),(64,347127895642985765174629101727148219105332),(65,14462598659850004193286),(67,8523395679382683246727),(69,15503515783),(70,15369281588),(71,15503581351),(72,16712016073),(73,2576128492271235292022412170158084),(74,77078097884011394145861684),(75,1117019159009239113),(76,1116978477548445729),(78,140202699579596),(79,614066016482934738857478037526),(80,1044931881714614408),(81,12483674284),(82,16712081641),(84,8449568138800999235717),(86,207993875794555024665588318212),(87,15975452393708987047968),(88,9445818460806795747517),(90,3122248619648405979245350634697131741044465682),(93,279805582297442755326731616278),(95,15638257893),(96,4990042282019698233650276585496711),(97,8053588021),(98,968361341596360756),(101,140200551743647),(105,9187509990133704761492),(107,16174760113),(108,77077913362518663213867060),(109,33853944789819433645621292),(110,117107988783156),(111,594281345004146896826260308020),(112,9076816018191838306356),(113,117107988668468),(114,3568500366793346710363913095028888925766918150),(115,277331515718263861816842534956),(116,8892362064610836152372),(117,1071984270166769830),(120,633902378396466153429483135184),(122,15638241481),(124,16174686353),(126,37783101264007120460169245),(127,16174686383),(128,131957301747901),(130,11745419399),(133,846774597487591476),(136,1044961022799544372),(137,1085493419445878836),(141,1148541614467752086),(144,10478448724796764299276),(145,8892375604549931081892),(146,5030532801247085650917155746095164),(147,129757876101284),(150,8437762201607201129490833897398294),(154,8322023476),(155,628946084029577262529404018834),(156,127008962683013),(157,8449581681490282053765),(159,1720444883556638767),(160,4612122911576070422557),(163,8892366588548609941609),(164,436893146467713044),(173,9408924972111030395086),(177,1085494519158644788),(182,123709353328668),(183,38387564200849228897583136),(185,2292174755704676234238833057022001),(188,9408924968811555815614),(194,277320634131324067962964557833),(198,103916399468596),(200,13422362677),(201,9799082121),(213,1015893),(217,463910897484824583),(221,136353669947512),(225,572010484359159839),(228,1035927981531652230),(229,1697926885889548343),(231,117108525670452),(233,9445881510652762874046),(238,307041168527758110209454997532),(257,8276134276314787336632057165553712),(259,14295875741),(266,1265580219130290208),(268,1052357243690982083009507156015),(271,14228070484),(282,1441220604597739537),(286,959370085729984564),(298,842263300809064500),(306,131948912115776),(308,1117016416941883512),(314,1396185707164606511),(336,864795043847962779),(337,38552297669042826323946995117030670391),(346,4611978784842451255318),(354,1711436585461194781),(365,9408956492909435781240),(366,85),(382,423386198627844103),(392,1842008532686258180),(396,117108525670534),(400,15237582618668124790857),(428,3579060206902842753046),(432,468430991934283783),(443,16711123040),(453,3925366735148544090211014647609288722236047389),(506,1585329197751574560),(529,1085494519158989007),(549,3468379737512246435871),(572,16710893621),(579,8560320698775009566884),(592,544997683828957249),(596,1585320401255530527),(601,12986944720490987782175),(682,9798992004),(695,20771337592410081520240230993746149422),(697,2535563670948496279326200072478766),(703,13429734148748914294828),(708,131957301805228),(712,1720444883556900943),(727,42207877518690417524345286283314208908),(732,170428463505427),(765,9445881521099732934719),(822,1823994134176776196),(823,633902377990552182424838856854),(834,3547409),(836,1823994134915096582),(841,3514649),(842,9076811516241478590614),(844,3547421),(845,3468280650071825096723),(847,1769972931565568044),(850,1860056470931382327),(852,1697913690206576695),(854,1035937873780482153),(855,1819512527466643500),(871,3547457),(877,3514697),(884,31435650338658765123092488),(887,3837386685926659776550),(898,3383655),(901,1585320400316342304),(904,11806488200064608370720),(907,3481969),(909,1080990362728603753),(917,1117012568181407864),(919,3416445),(929,1080973870054187113),(964,4464580475937247166496),(970,1867897),(971,1585329197751541825),(972,1031442526463664276),(979,105565801275548),(1008,1697926886091186270),(1014,1720444883154198590),(1037,1720444884026400823),(1041,9150553421901131186296),(1045,67),(1046,1116972980930379896),(1054,9445854497302006898889),(1073,7637744768020833730696),(1091,9408852906269715611783),(1100,4685981958111478079561),(1103,436896997308620808),(1104,1540284404713701407),(1106,3383639),(1107,3383607),(1109,154485544902678),(1111,4685968426419391750173),(1113,1720444884228038718),(1116,3579091736497073070109),(1121,3383679),(1129,1400681613029351489),(1130,572017632325910560),(1137,3514721),(1142,210015244132399),(1144,139653278580789),(1145,11474167580812160262173),(1147,262470492037476332793191841836),(1153,15301836853),(1158,1031444175731146949),(1161,3547447),(1163,1396185707835744294),(1170,3449161),(1172,31435650338658765257310216),(1179,3514711),(1191,1441220604597764125),(1192,3547417),(1201,99136086640987943144570948),(1204,1157565308677881968),(1215,154487222747158),(1216,3800421132487614529556),(1217,16711123008),(1225,1396151622304055327),(1228,1002816059322052936641653391366),(1229,8523409190731657134287),(1236,9076843046387410083975),(1243,1112516666678870180),(1245,11806488233050628382752),(1253,9150287690829337731133),(1254,7969961829224622252167),(1258,227053312335894),(1260,1540287703248609299),(1262,12101951378659562012680),(1264,31133049917344037193621526),(1281,38387564200831634563792928),(1284,1148554810352271576),(1289,170428664832031),(1292,15680241429891399680048),(1326,1720444884026351671),(1327,227054990180374),(1330,436899197472735254),(1331,188022327394359),(1334,193520556703773),(1336,10330568524685056933917),(1337,1261061226339942420),(1340,2398355985748178763798),(1343,9445881521099398504670),(1358,9076798002144061571207),(1374,1441187618913443871),(1379,1396185707835744278),(1380,1396185709312221239),(1381,131957301805245),(1388,11806353092076257116189),(1400,206716307120201),(1403,170430141284407),(1405,1540300898059345975),(1406,34155991763769906499420168),(1407,1400689310483095607),(1413,572010484829003831),(1415,1261055728110698504),(1418,16643981413),(1423,16643981365),(1432,14905446628856175190060),(1443,1148550411634647238),(1457,435580207154399965940830382033066233430045),(1467,391848905400377364),(1479,1000352269977598010409617891360),(1484,1040457422299799716),(1492,139654687866944),(1497,1117002668415320073),(1498,864796144030818462),(1503,1148550411634647175),(1508,8560262142083443753095),(1515,9076811516241478590662),(1518,876597),(1519,9408884439714182652111),(1522,4685765761687045275670),(1538,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2635110 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xcc020c5f90ec5 0x11e458f40338322 0x2ea2019c0330137 0x1b3438183f516c6) (w 0x20ac538869312a2 0x12b444787ff1112 0x2352053c4a50956 0x22e43ff87f50b1a)) (q (w 0x2c7c0538b1f0002 0xaec03440b380f6 0x2cc132888f0ff2 0x1ec019837d014e) (w 0x2c7a034c16b163e 0x2f741c540a79306 0x1a4c4a886cd0e06 0x2ce25584a514e2))) (q (q (w 0x22e205bc0911079 0x20ac05387fd0166 0x25a405b884c8167 0x2c7c30081ab0166) (w 0x1ec019806902d6 0x26c02085f900e2 0x6000887c8067 0x8bc0a7813110c5)) (q (w 0x136c044817b05ae 0xc443be8b8f0406 0x276445089630cda 0x229449287170ea2) (w 0x16c02f80610d9e 0x1bdc37d86fd00ae 0x2bf403b83d70e06 0x226444a82070f2e)))) (q (q (q (w 0x21040bb835b0a6e 0x4417888506ee 0x5c58f885d0066 0xfb45e44041814e) (w 0x34c06383190292 0x125c48184730686 0xddc3fe817701f6 0x29c020809100ce)) (q (w 0x2c7c019801710ba 0x5e44681ab10a2 0x5a019c3f31251 0x2bec23c40178bf2) (w 0x1ec56486c1126e 0x2c7a020cb1f0186 0xfc13c40018002 0x1840098750807f))) (q (q (w 0xfc4ea401380ae 0x47434588a7114a 0x4e07d848f0026 0x4c3be84af0895) (w 0x5c1bb876302ee 0x2c7c00089e106b6 0x2144061807b01f6 0x210c00888f08003)) (q (w 0xdc5044013802e 0x2c7c00b80a50026 0x17e4020800110a2 0x2c7c03385f90ffa) (w 0x16bc2e7400185ba 0x77c124858300fa 0x62f980008027 0x47a00bc0870aa9))))) (q (q (q (q (w 0x217201bc06102ea 0xc201fc895000e 0x58425a84a90e16 0x51c38d40318b22) (w 0x132c0788a7e8083 0x186327815b080e 0x4dc3fe871b00b9 0x73c06e89cd0ec6)) (q (w 0x443cc800d08ca 0x1c213803f110a 0x2772003c00110ba 0x44c0c28a5d0a1a) (w 0x179c47681dd122e 0x42c38880270b72 0x1b3c48988c30db6 0x1ca438f87270562))) (q (q (w 0x14e400a805d0f12 0x21040bb8885105e 0xfc17185b1000e 0x382006c001011a) (w 0x44c48680a30002 0x13d40b1842300ea 0x1d8a013c0010c1a 0x21f402e800d039e)) (q (w 0x217444280270d5a 0x360008007007e 0x34024c0490ff9 0x22cc00c400d8002) (w 0x1c7c461804905c6 0x343a1888d0c2a 0x1e000803f000e 0x210400a83210e3d)))) (q (q (q (w 0x1f84446400d90fa 0x3402080110c2a 0x2c2c3fe803510fa 0x360008007095a) (w 0x4e404a842b0545 0x2efc5a386090086 0xec43e80158002 0x1c22484e1062a)) (q (w 0x44420800d112a 0x17ea00cc0010092 0x2bdc27289b70bbe 0x21041a180f5090e) (w 0x1c9c354891311c6 0x5dc29a86150e52 0x197c446800d112a 0x138418a86130032))) (q (q (w 0x1e000808d000e 0x21f45cc84a11081 0x64446808d000e 0x1e00080490002) (w 0x9d413b85b90169 0x1b3c48989510e22 0x5a430a87890e52 0x9c020400d85c6)) (q (w 0x3402440198e86 0x2c3b188410032 0x20bc42e803f0926 0x40038869110a) (w 0x42c0c687628017 0x177406381690146 0x1484587811d011e 0x299c1ab837f01d6)))))) (q (q (q (q (q (w 0x1b0457f89370b16 0x1a9438f82770c2a 0xec43e84f502c6 0x23400880431082) (w 0x2c07d82e31156 0x72c30a400d8002 0x2bc200cc5350b1a 0x2e6435288410e3e)) (q (w 0x34446801910fa 0x36000808d0016 0x2104030803b10f9 0x1c43480110086) (w 0x4600688950016 0x2544452800f02d9 0x1ca438f86cf1226 0x221441785350c2a))) (q (q (w 0x26a4050400f90d2 0x8f406f80198116 0xf3c2c48acb03fe 0x2fc09386090222) (w 0x2234007887d09ea 0x23400688950022 0x124000800b000e 0x401240078002)) (q (w 0x400381348017 0x41403280e8800f 0x5a006c00101fe 0x3e213834f00da) (w 0x109c221806d1539 0x406e80e30aaa 0x5e000803c8023 0x284a012c0e30275)))) (q (q (q (w 0x1c448403591a6 0x1402003c001007a 0x23405f81270202 0x17b4003403b8002) (w 0xd3c0358078807b 0x4c051800d0aaa 0x73c062825502f6 0x360008043011a)) (q (w 0x1ba2009c0010049 0xfec01b80ad0046 0x1dec006874f1766 0x189c415843501e6) (w 0x20fc0bb81b30ec2 0xf4002802710f6 0xc43bd40258002 0xb0400688e30e7a))) (q (q (w 0x29e45d986c11226 0x9408e82b5158e 0x1441f88811056 0x1c313802710f6) (w 0xf43b082e302ee 0x1c2c2b940258002 0x864018c7ed0636 0x1c1446186cd0e06)) (q (w 0x1a443498951114e 0x220441580250d16 0x21ec0bb806305c6 0x14003883f004e) (w 0x20a012c001007a 0x8d401082310d3e 0x1b3c34287111376 0xe1c284881a8043))))) (q (q (q (q (w 0x8c01086dd0e7a 0x2ecc1fd8037015a 0x3dc3bd800d0e9e 0x2204415843501e6) (w 0x21ec0bb80630c4e 0x14003883f004e 0x4012803d0ec2 0xe0c006807e8043)) (q (w 0xf4002883f1766 0x360008627004e 0x340bb80210239 0x3601e8761004a) (w 0x1b34381813f0061 0x1a2c34989511186 0x334049402180c6 0x8400682c30056))) (q (q (w 0xc540bb82e30cb6 0x1441f88811056 0x1c313802710f6 0x114000803d10ce) (w 0x362006c001007a 0x3cc22d877b087e 0xb6c305842701da 0x404680430246)) (q (w 0x20b402380c08043 0xc05480e90156 0x6c02b805b1766 0x20ac21a811d0232) (w 0x9c2138005107e 0x1d840e7825501ae 0x8e000808d007a 0x12a425981b10add)))) (q (q (q (w 0x1c2c4158993157a 0x11c395402582ee 0x314004848f105a 0x1b3438180250ef6) (w 0x1a2c3498951114e 0x35c01082b50046 0x22043b081cf04aa 0x21ec0028427107e)) (q (w 0x48c16d860b004e 0x1c01e808d0086 0x482010c00102ee 0xb5c598815303ea) (w 0x1b3c34c8ad9129e 0x54a011c2c302ee 0x179c065810b0542 0x15dc2bf84ff03de))) (q (q (w 0x1c0c399870b0c4a 0x36438680110046 0x11843bd8999009a 0x3b407780f301ee) (w 0x20fc440882b09f2 0x182c0138005084e 0x234021812305b6 0xb0c0948177062a)) (q (w 0x1c01e888b0042 0x23cc4c940118002 0x7243d3823c8047 0x208c2308053105a) (w 0x6b4011877b0012 0x182c013842704de 0x234021812305b6 0xb0c0948315007a))))))) (q (q (q (q (q (q (w 0x3a2004c001000e 0x402b8bb301f2 0x5dc008811c8047 0x222c01080090046) (w 0x26000803d000a 0x1c2c16c82df01b5 0x1b34381862515b2 0x1a4c4a882150e5e)) (q (w 0x8416180090d1a 0x20fc00384f902ee 0x401e888b000a 0x222c0068893008a) (w 0x26000803d10ce 0x129c39e80af02e5 0x280c0b788b30af6 0x220404b887b00e6))) (q (q (w 0x442006c3f9009e 0x3427a80bf001e 0x1dec07e8761018a 0x1c41581c305c6) (w 0x1441f800907f2 0x401e886702ee 0x19bc0bd8124801b 0x178c085802f0562)) (q (w 0x13640378357003a 0x23407680f30ef6 0x182c2d883150cbe 0x25c0e7800d1126) (w 0xf4002883f0012 0x2040a840118002 0x13640bd8823010a 0x2ac41680350ef6)))) (q (q (q (w 0x16c5d980030152 0x47408c801b00ae 0x224c2d8882b086a 0x44002883f001a) (w 0x219c00481770ec2 0x1e5a008c001007a 0x20fc00889510e06 0xf40048867000a)) (q (w 0x2ed40e940118002 0x243404e8589001e 0xec08883cf047a 0x13d405f812717be) (w 0x392007c001011a 0x1c0c36789510366 0x4407e8a6d05be 0x34449800f10f6))) (q (q (w 0x20ac18a81770cbe 0x1c2d8888104de 0x1441f800907f2 0x114000803d10ce) (w 0x1892004c001007a 0x1a542ec84ff0aee 0x1cbc5f2800701da 0xe4171831b0d92)) (q (w 0x26404680430246 0x1c00588150586 0x222c00484930ec2 0x2e000803d10b6) (w 0x20b460280b10479 0x5e4305888717ae 0xe400588930c9e 0x222c0218123004e))))) (q (q (q (q (w 0x4c2138005011a 0xf442d800908c6 0x266c134400b8002 0x109c457858d10f6) (w 0x1d8400382c308c6 0x208c04f400d8926 0x34449811b01da 0x118c00980070586)) (q (w 0x216c00484930ec2 0xf4022800b007a 0x17c00140098002 0x227c5bb869b05fa) (w 0x40bb882b095e 0x1544bf811c8007 0x1d8424780030ef6 0x20fc07d8177086a))) (q (q (w 0x85447b400390ce 0x6c4011811d0066 0x220441586ef035a 0x5dc1ac8a65056a) (w 0x2e41f835b01f6 0x1cbc02c81f70c49 0x50438186f90d9e 0x29cc1c180c914da)) (q (w 0xad4415811d0036 0x3616180fb02ee 0x1c0c312870b01cd 0x1a344a882150e5e) (w 0xc161800b001a 0x222c00a887b06b6 0x1124440882b09f2 0x29945858893062a)))) (q (q (q (w 0x3ec0bb800706b2 0x219c002883f0012 0x7a001c001007a 0x297c36a86f70e16) (w 0x25c43d835b0176 0x2e1fc88811056 0x8f40ff80191059 0xec08883cf0b12)) (q (w 0x2fc09381390c12 0xc2d8800b09ea 0x13e458581771126 0x3ec41f808d086a) (w 0xf443380050012 0x401e80450002 0x224c01682688007 0x29e2005c2d705c6))) (q (q (w 0x3607d84931396 0x34007c4930131 0xf400480070016 0xa4001400b8006) (w 0xb14357400d807a 0x4b439789810d12 0xd6c37781b1001a 0x20ac04b887b06c2)) (q (w 0x222c002883f1102 0x1c01e800b056a 0x1e000800901f6 0xff411c858b1431) (w 0x4743a780eb0d22 0x28402b81930096 0x8f40ff80df0116 0x4442bb83cf0b12)))))) (q (q (w 0x13d405f81270076 0x3ec41f808d000e 0x2c4458009000a 0xf40078001007a) (w 0x401e80450006 0x5c000803d00a2 0xe2f8821f0003 0xc44880010375)) (q (w 0xe3ca8001802e 0xc0008b1510e5 0x2e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h58 h64 h92 h110 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2635110 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4066,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),Z2042,(R u121 Z3026 121)⟩,⟨⟨(R Z298 u69 69),Z4156,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1373 92),(R u110 (R u101 Z2311 101) 110),Z3378⟩,⟨Z532,Z1591,(R Z2591 u122 122),Z3763⟩,⟨Z812,Z1834,Z2791,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1158 85),Z2061,(R u121 Z3150 121)⟩,⟨Z401,(R u85 Z1481 85),(R (R u110 Z2381 110) u126 126),Z3500⟩,⟨Z618,(R u92 Z1638 92),Z2641,Z3860⟩,⟨Z925,Z1867,Z2849,Z4012⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4112 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1216,(R u110 Z2156 110),Z3260⟩,⟨(R u65 Z449 65),Z1515,Z2411,Z3578⟩,⟨Z747,Z1751,Z2664,Z3897⟩,⟨Z981,(R u37 Z1915 37),Z2887,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4133,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1288,Z2222,Z3317⟩,⟨Z504,Z1559,Z2435,Z3665⟩,⟨(R u12 Z784 12),Z1785,Z2689,Z3958⟩,⟨(R u85 Z1061 85),(R u101 Z1995 101),(R u121 Z2940 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2046,(R u121 Z3036 121)⟩,⟨⟨Z335,Z4160,Z335,Z335⟩,(R u92 Z1424 92),(R u101 Z2320 101),Z3417⟩,⟨Z556,Z1597,Z2600,Z3791⟩,⟨(R Z824 u76 76),(R Z1842 u44 44),(R Z2803 u126 126),Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z405,(R u85 Z1488 85),Z2386,Z3519⟩,⟨Z671,Z1656,Z2645,Z3864⟩,⟨Z931,(R u37 (R Z1888 u5 5) 37),Z2853,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,Z2170,Z3295⟩,⟨(R u12 Z460 12),Z1529,Z2415,Z3615⟩,⟨Z771,Z1755,Z2677,Z3903⟩,⟨Z988,(R u101 Z1934 101),Z2900,(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z177,(R Z4139 u126 126),Z177,Z177⟩,(R u92 Z1325 92),Z2254,Z3322⟩,⟨(R Z508 u76 76),Z1566,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3708⟩,⟨(R u12 Z789 12),Z1799,Z2693,(R Z3963 u20 20)⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R u121 Z2944 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1132 21),Z2050,(R u121 Z3041 121)⟩,⟨⟨Z353,(R Z4165 u126 126),Z353,Z353⟩,(R u92 Z1433 92),(R u110 Z2366 110),Z3436⟩,⟨(R Z561 u76 76),Z1601,(R (R Z2616 u49 49) u59 59),Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),Z1847,Z2823,Z3996⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4100 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1190,(R u121 Z2109 121),Z3239⟩,⟨(R u1 Z417 1),Z1500,Z2390,Z3525⟩,⟨(R u110 Z706 110),(R u101 (R u65 Z1698 65) 101),Z2649,Z3875⟩,⟨Z954,(R u101 Z1894 101),Z2859,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4122 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1230,(R (R Z2195 u44 44) u59 59),Z3299⟩,⟨(R u12 Z473 12),(R Z1549 u126 126),Z2421,Z3620⟩,⟨Z775,Z1760,Z2681,(R Z3916 u126 126)⟩,⟨(R u92 Z1023 92),(R u110 (R u101 Z1939 101) 110),Z2908,Z4037⟩⟩,⟨⟨⟨Z186,Z4144,Z186,Z186⟩,Z1358,Z2261,Z3328⟩,⟨(R u12 Z516 12),Z1580,(R u110 Z2477 110),Z3722⟩,⟨Z793,Z1809,(R u101 (R u85 Z2742 85) 101),Z3969⟩,⟨(R u21 Z1077 21),Z2019,(R u58 (R u57 Z2949 57) 58),Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4078,Z35,Z35⟩,(R u21 Z1143 21),Z2054,(R u92 Z3097 92)⟩,⟨Z391,(R u92 (R Z1445 u76 76) 92),(R (R u110 Z2376 110) u126 126),Z3458⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R (R Z1628 u28 28) u64 64),Z2632,Z3830⟩,⟨Z920,Z1862,Z2838,Z4004⟩⟩,⟨⟨⟨Z87,Z4107,Z87,Z87⟩,Z1202,(R u110 Z2148 110),Z3247⟩,⟨(R u65 Z441 65),Z1511,Z2401,Z3564⟩,⟨(R u110 Z715 110),Z1725,Z2655,Z3883⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4129,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u121 Z1274 121),Z2218,(R Z3312 u126 126)⟩,⟨Z491,Z1554,Z2427,Z3656⟩,⟨Z780,Z1770,Z2685,Z3944⟩,⟨(R u92 Z1035 92),(R u101 Z1985 101),(R u121 Z2936 121),Z4041⟩⟩,⟨⟨⟨Z284,Z4150,Z284,Z284⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u37 Z2291 37),Z3339⟩,⟨(R u12 Z521 12),Z1586,Z2541,Z3759⟩,⟨Z797,Z1814,Z2764,Z3977⟩,⟨(R u85 Z1103 85),Z2028,(R u58 (R u57 Z2953 57) 58),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4067,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),Z2043,(R u121 Z3027 121)⟩,⟨⟨(R Z326 u5 5),Z4157,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 Z1375 92),(R u101 Z2313 101),Z3384⟩,⟨Z550,Z1592,(R Z2592 u122 122),Z3764⟩,⟨Z817,Z1837,Z2792,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),Z2062,(R Z3155 u126 126)⟩,⟨Z402,(R u85 Z1482 85),Z2382,Z3501⟩,⟨Z645,(R u92 Z1639 92),Z2642,Z3861⟩,⟨Z927,Z1868,Z2850,(R Z4013 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1220,Z2158,Z3261⟩,⟨(R u65 Z450 65),Z1516,Z2412,Z3579⟩,⟨Z749,Z1752,Z2674,Z3899⟩,⟨Z982,(R Z1931 u46 46),Z2888,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4136,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1309 u25 25) u28 28),Z2250,Z3318⟩,⟨Z505,Z1560,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3668⟩,⟨Z786,Z1796,Z2690,(R Z3959 u126 126)⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u121 Z2941 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,Z2047,(R u121 Z3037 121)⟩,⟨⟨Z346,Z4162,Z346,Z346⟩,(R u92 Z1427 92),(R u110 Z2356 110),Z3432⟩,⟨Z557,Z1598,Z2601,Z3810⟩,⟨(R Z829 u76 76),(R Z1843 u44 44),Z2806,Z3988⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4097,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z406,(R u85 Z1490 85),Z2387,Z3521⟩,⟨(R Z694 u46 46),(R u37 (R u1 Z1666 1) 37),Z2646,Z3866⟩,⟨Z932,(R u101 Z1889 101),Z2855,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1225,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3296⟩,⟨(R u12 Z463 12),Z1532,Z2416,Z3616⟩,⟨Z772,Z1756,Z2678,Z3905⟩,⟨(R u92 Z1017 92),(R u101 Z1935 101),Z2901,Z4034⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,(R u92 Z1328 92),Z2255,Z3323⟩,⟨(R Z511 u76 76),Z1571,(R u110 Z2464 110),Z3716⟩,⟨(R u12 Z790 12),Z1800,(R u37 (R u21 Z2710 21) 37),Z3964⟩,⟨(R u85 Z1073 85),Z2009,(R (R u121 Z2945 121) u122 122),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),Z2051,Z3052⟩,⟨⟨Z372,Z4166,Z372,Z372⟩,(R u92 Z1435 92),(R u110 Z2368 110),Z3437⟩,⟨(R Z562 u76 76),Z1603,(R (R Z2618 u49 49) u59 59),Z3826⟩,⟨(R u85 (R u65 Z873 65) 85),Z1848,Z2824,Z3998⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1191,Z2112,Z3242⟩,⟨(R u65 Z434 65),Z1501,Z2391,Z3540⟩,⟨(R u110 Z707 110),(R u101 (R u65 Z1703 65) 101),Z2650,Z3879⟩,⟨Z956,(R u101 Z1895 101),Z2869,(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1265 121),(R (R Z2196 u41 41) u59 59),Z3307⟩,⟨(R u12 Z474 12),(R Z1550 u126 126),Z2424,Z3635⟩,⟨Z776,Z1761,Z2682,Z3917⟩,⟨(R u92 Z1026 92),(R u110 (R u101 Z1940 101) 110),Z2910,Z4038⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4145,(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R Z1362 u25 25) u28 28),Z2263,Z3331⟩,⟨(R u12 Z518 12),Z1582,Z2486,Z3752⟩,⟨(R u12 Z794 12),Z1810,(R u101 (R u85 Z2745 85) 101),Z3971⟩,⟨(R u21 Z1078 21),Z2022,(R u58 (R u57 Z2950 57) 58),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1154,Z2055,(R Z3099 u122 122)⟩,⟨Z394,(R u21 Z1449 21),(R (R u110 Z2378 110) u126 126),Z3465⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z1629 u28 28) u64 64),Z2633,Z3832⟩,⟨Z921,Z1864,Z2839,Z4008⟩⟩,⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R Z1205 u20 20),(R u110 Z2150 110),Z3252⟩,⟨(R u65 Z443 65),Z1512,Z2402,Z3570⟩,⟨(R u110 Z717 110),Z1737,Z2658,Z3885⟩,⟨Z971,Z1905,(R Z2883 u64 64),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4130,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u121 Z1277 121),Z2219,(R Z3313 u126 126)⟩,⟨Z492,Z1556,Z2428,Z3658⟩,⟨Z781,Z1773,Z2686,Z3946⟩,⟨Z1038,(R u101 Z1986 101),(R u121 Z2937 121),Z4042⟩⟩,⟨⟨⟨Z285,Z4151,Z285,Z285⟩,(R (R Z1366 u28 28) u59 59),(R u110 (R u101 Z2304 101) 110),Z3341⟩,⟨(R u12 Z522 12),Z1587,Z2583,Z3760⟩,⟨Z805,Z1817,Z2767,Z3978⟩,⟨(R u85 Z1104 85),Z2029,(R u58 (R u57 Z2954 57) 58),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),Z2044,(R u121 Z3028 121)⟩,⟨⟨Z331,(R Z4158 u126 126),Z331,Z331⟩,Z1393,(R u101 Z2316 101),Z3399⟩,⟨Z551,Z1595,(R Z2593 u122 122),Z3784⟩,⟨Z818,(R Z1839 u44 44),Z2795,Z3983⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),Z2063,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨Z403,(R u85 Z1484 85),Z2383,Z3505⟩,⟨Z647,(R u92 Z1650 92),Z2643,Z3862⟩,⟨Z929,Z1869,Z2851,(R Z4014 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1221,(R u110 Z2161 110),Z3262⟩,⟨Z455,Z1520,Z2413,Z3602⟩,⟨Z756,Z1753,Z2675,(R Z3900 u20 20)⟩,⟨Z983,(R u101 Z1932 101),Z2893,(R Z4031 u20 20)⟩⟩,⟨⟨⟨Z173,Z4137,Z173,Z173⟩,(R u92 Z1316 92),Z2251,Z3319⟩,⟨(R Z506 u76 76),Z1562,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3670⟩,⟨Z787,Z1797,Z2691,Z3960⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u121 Z2942 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2048,(R u121 Z3039 121)⟩,⟨⟨(R Z347 u69 69),(R Z4163 u126 126),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u92 Z1429 92),(R u110 Z2359 110),Z3433⟩,⟨Z558,Z1599,Z2613,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1844 u44 44),Z2811,Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4098,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),Z2388,Z3522⟩,⟨(R Z695 u46 46),(R u37 (R u1 Z1672 1) 37),Z2647,Z3868⟩,⟨Z936,(R u101 Z1890 101),Z2856,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3297⟩,⟨(R u12 Z470 12),Z1540,Z2417,Z3618⟩,⟨Z773,Z1757,Z2679,Z3909⟩,⟨Z1018,(R u110 (R u101 Z1936 101) 110),Z2906,Z4035⟩⟩,⟨⟨⟨Z180,Z4141,Z180,Z180⟩,(R Z1339 u122 122),Z2257,Z3325⟩,⟨Z512,Z1572,(R u110 Z2472 110),Z3719⟩,⟨Z791,Z1801,(R u37 (R u21 Z2716 21) 37),Z3966⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u58 (R u57 Z2947 57) 58),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4076,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2052,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z375,(R Z4167 u126 126),Z375,Z375⟩,(R u92 Z1438 92),(R u110 Z2370 110),Z3439⟩,⟨(R Z563 u76 76),Z1606,Z2626,Z3828⟩,⟨(R u85 (R u65 Z875 65) 85),Z1853,Z2832,Z4000⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,Z2117,Z3245⟩,⟨(R u65 Z437 65),Z1503,Z2392,Z3545⟩,⟨(R u110 Z710 110),(R u101 (R u65 Z1704 65) 101),Z2652,Z3880⟩,⟨(R Z959 u20 20),(R u101 Z1896 101),Z2875,(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z139,Z4124,Z139,Z139⟩,(R u121 Z1268 121),Z2201,Z3308⟩,⟨(R u12 Z475 12),(R Z1552 u126 126),Z2425,Z3652⟩,⟨Z777,Z1763,Z2683,Z3940⟩,⟨(R u92 Z1029 92),(R u101 Z1941 101),Z2911,Z4039⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4146 u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2266,Z3333⟩,⟨(R u12 Z519 12),Z1583,(R u121 Z2516 121),Z3756⟩,⟨(R u12 Z795 12),Z1811,(R u101 (R u85 Z2746 85) 101),Z3972⟩,⟨(R u21 Z1079 21),Z2025,(R u58 (R u57 Z2951 57) 58),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4080,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2056,(R u121 Z3143 121)⟩,⟨Z399,(R u21 Z1461 21),(R (R u110 Z2379 110) u126 126),Z3467⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R (R Z1631 u28 28) u64 64),Z2636,Z3854⟩,⟨Z922,Z1865,Z2840,Z4010⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4110,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,Z2152,Z3258⟩,⟨(R u65 Z446 65),Z1513,Z2404,Z3572⟩,⟨Z718,Z1749,Z2659,Z3886⟩,⟨Z972,(R u37 Z1909 37),(R Z2884 u64 64),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4131 u126 126),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u121 Z1280 121),Z2220,(R Z3314 u126 126)⟩,⟨Z495,Z1557,Z2429,Z3660⟩,⟨(R u12 Z782 12),Z1774,Z2687,Z3951⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z2938 121),Z4043⟩⟩,⟨⟨⟨Z287,(R Z4152 u126 126),Z287,Z287⟩,(R u92 Z1369 92),(R u110 (R u101 Z2307 101) 110),Z3351⟩,⟨Z528,Z1588,(R Z2588 u122 122),Z3761⟩,⟨Z806,Z1818,Z2768,(R Z3979 u126 126)⟩,⟨(R u85 Z1105 85),Z2030,(R u58 (R u57 Z2955 57) 58),(R Z4063 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),Z2045,(R u121 Z3029 121)⟩,⟨⟨Z333,(R Z4159 u126 126),Z333,Z333⟩,(R u92 Z1422 92),(R u101 Z2317 101),Z3415⟩,⟨Z554,Z1596,Z2594,Z3789⟩,⟨Z819,(R Z1840 u44 44),(R Z2800 u126 126),Z3984⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R u121 Z2093 121),Z3211⟩,⟨Z404,(R u85 Z1487 85),Z2385,Z3517⟩,⟨Z650,(R u92 Z1651 92),Z2644,Z3863⟩,⟨Z930,Z1870,Z2852,Z4016⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1222,(R Z2167 u122 122),Z3263⟩,⟨Z459,Z1525,Z2414,Z3614⟩,⟨Z767,Z1754,Z2676,Z3901⟩,⟨Z985,(R u110 (R u101 Z1933 101) 110),Z2899,(R (R Z4032 u20 20) u126 126)⟩⟩,⟨⟨⟨Z174,Z4138,Z174,Z174⟩,(R u92 Z1317 92),Z2252,Z3321⟩,⟨(R Z507 u76 76),Z1563,(R (R Z2460 u44 44) u64 64),Z3675⟩,⟨(R u12 Z788 12),Z1798,Z2692,Z3962⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z2943 121),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),Z2049,(R u121 Z3040 121)⟩,⟨⟨(R Z349 u69 69),Z4164,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1431 92),(R u110 Z2362 110),Z3434⟩,⟨(R Z559 u76 76),Z1600,(R (R Z2615 u49 49) u59 59),Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,Z2814,Z3994⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4099 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u121 Z2106 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z411 1),Z1496,Z2389,Z3524⟩,⟨(R Z697 u46 46),(R u101 (R u65 Z1692 65) 101),Z2648,Z3874⟩,⟨Z953,(R u101 Z1891 101),Z2858,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1228,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3298⟩,⟨(R u12 Z471 12),Z1543,Z2420,Z3619⟩,⟨Z774,Z1758,Z2680,Z3915⟩,⟨(R u92 Z1020 92),(R u101 Z1937 101),Z2907,Z4036⟩⟩,⟨⟨⟨Z183,Z4143,Z183,Z183⟩,Z1341,Z2260,Z3327⟩,⟨(R u12 Z515 12),Z1573,(R u110 Z2475 110),Z3721⟩,⟨Z792,Z1808,(R u101 (R u85 Z2736 85) 101),Z3968⟩,⟨Z1076,Z2016,(R u58 (R u57 Z2948 57) 58),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4077 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2053,(R u92 Z3096 92)⟩,⟨Z383,(R u92 (R Z1441 u76 76) 92),(R u110 Z2373 110),Z3452⟩,⟨(R u12 Z567 12),Z1608,Z2630,Z3829⟩,⟨(R Z906 u20 20),Z1854,Z2837,Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3246⟩,⟨(R u65 Z440 65),Z1504,Z2398,Z3546⟩,⟨(R u110 Z713 110),Z1712,Z2653,Z3881⟩,⟨Z968,(R u101 Z1898 101),(R Z2880 u64 64),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,(R u121 Z1271 121),Z2217,(R Z3311 u126 126)⟩,⟨Z484,Z1553,Z2426,Z3654⟩,⟨(R u12 Z778 12),Z1765,Z2684,(R Z3943 u20 20)⟩,⟨(R u92 Z1032 92),Z1958,(R u121 Z2935 121),Z4040⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4147,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2271 u76 76),Z3337⟩,⟨(R u12 Z520 12),Z1584,Z2537,Z3758⟩,⟨(R u12 Z796 12),Z1813,Z2753,Z3973⟩,⟨(R u21 Z1080 21),Z2026,(R u58 (R u57 Z2952 57) 58),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4081,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),Z2058,(R u121 Z3144 121)⟩,⟨Z400,(R u85 Z1475 85),(R (R u110 Z2380 110) u126 126),Z3488⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R (R Z1632 u28 28) u64 64),Z2639,Z3858⟩,⟨Z924,Z1866,Z2841,Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4111,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,(R u110 Z2154 110),Z3259⟩,⟨(R u65 Z447 65),Z1514,Z2409,Z3575⟩,⟨Z724,Z1750,Z2661,Z3896⟩,⟨Z980,(R u37 Z1911 37),(R Z2885 u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4132,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1282,Z2221,(R Z3316 u126 126)⟩,⟨Z503,Z1558,Z2430,Z3663⟩,⟨(R u12 Z783 12),Z1782,Z2688,Z3952⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R u121 Z2939 121),Z4044⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,(R u92 Z1372 92),(R u110 (R u101 Z2310 101) 110),Z3353⟩,⟨Z531,Z1589,(R Z2589 u122 122),Z3762⟩,⟨Z807,Z1828,Z2776,Z3980⟩,⟨(R u85 Z1106 85),Z2031,(R u58 (R u57 Z2956 57) 58),Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
