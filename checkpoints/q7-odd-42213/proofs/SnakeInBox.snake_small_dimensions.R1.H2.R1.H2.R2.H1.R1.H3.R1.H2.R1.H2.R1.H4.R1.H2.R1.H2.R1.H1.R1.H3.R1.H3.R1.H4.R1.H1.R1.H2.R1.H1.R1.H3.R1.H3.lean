import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2724843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (node (lf 18143888220177) (lf 123158724870216) (lf 18143888220177) (lf 18143888220177)) (lf 106115691307167) (lf 1013431976714698912)) (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 783718705347707014) (lf 12101532530700077023240) (lf 68727060930605)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (lf 4228243471) (lf 16040845519) (lf 8121131109)) (node (node (lf 32437673631771) (lf 98967321215016) (lf 32437673631771) (lf 32437673631771)) (lf 8120705077) (lf 14832853147) (lf 3277079))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 106113677910161) (lf 16912449622) (lf 106113677910161) (lf 106113677910161)) (lf 141300197728433) (lf 127558718357668)) (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 99516071190675) (lf 92369580261406) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 62127843385361) (lf 14020088513050138345532)) (node (node (lf 33537319477275) (lf 12080144436) (lf 33537319477275) (lf 33537319477275)) (lf 12685107355) (lf 16980353243) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (lf 55530505183301) (lf 62129454243881)) (node (node (lf 918828892453707908) (lf 123154966773776) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 7315628109) (lf 62129856946257)) (node (node (lf 1237015) (lf 11274616867) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 132505178579089) (lf 14093884496544365527102)) (node (node (lf 8117414157133615939732) (lf 12885606464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570745373) (lf 69825498701911) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 138554572243056) (lf 99517145063557) (lf 99517145063557)) (lf 47833655336967) (lf 132506789159081)) (node (node (lf 44533509398541) (lf 13087473688) (lf 44533509398541) (lf 44533509398541)) (lf 15906250925) (lf 5436465223) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 15301640227) (lf 1253401) (lf 1253401)) (lf 3557187621) (lf 14765555860) (lf 3318163)) (node (node (lf 7010483411371519295630) (lf 15301640259) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971869) (lf 53332690051153) (lf 3375425)))) (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (node (lf 53328528777233) (lf 15772221512) (lf 53328528777233) (lf 53328528777233)) (lf 1581121) (lf 6913040483)) (node (node (lf 110510650499207) (lf 3539321) (lf 110510650499207) (lf 110510650499207)) (lf 3288670247) (lf 128106595131529) (lf 68726792233005)) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (lf 11879702671) (lf 1712209) (lf 7852564533)) (node (node (lf 87421711769747) (lf 109962437656616) (lf 87421711769747) (lf 87421711769747)) (lf 4362412057) (lf 68725987057755) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893785) (lf 15033262176) (lf 106113677893785) (lf 106113677893785)) (lf 1153027620231151792) (lf 61029942616103)) (node (node (lf 7379454313395251101828) (lf 83572547584016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044931881915957412) (lf 1925327) (lf 62129856897071)) (node (node (lf 12147925139) (lf 13087522846) (lf 12147925139) (lf 12147925139)) (lf 62126769446953) (lf 101553901350691461298487312) (lf 141304224522429)) (node (node (lf 85835946946058649289785356) (lf 123157382692916) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723839311931) (lf 15101304989) (lf 3309863))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 811043) (lf 983142) (lf 811043) (lf 811043)) (lf 13758963909) (lf 66528037642341)) (node (node (lf 43432789811215) (lf 131951059927056) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 14027432133) (lf 62129722499121)) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607917) (lf 132506252353681) (lf 141303419248833)) (node (node (lf 17044242358287) (lf 12885778496) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472891) (lf 69825364451415) (lf 3178809))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 16912466044) (lf 125906229502117) (lf 125906229502117)) (lf 98530627489893313900199942) (lf 1925227)) (node (node (lf 82209907429036952849072136) (lf 125354526933016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 7449731143) (lf 9445818463007429755056)) (node (node (lf 88520954929301) (lf 876579) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 1925187) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298010295745849426076) (lf 12986944728738600452128) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 13422805064) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779502624) (lf 107598678076773038304280612)) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (lf 7046832169) (lf 8560226109437932765320) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 10469818396) (lf 29138736029715) (lf 29138736029715)) (lf 12819226767) (lf 53331750412305) (lf 8389615707)) (node (node (lf 102815008776339) (lf 11275124776) (lf 102815008776339) (lf 102815008776339)) (lf 1405158271601672216) (lf 53332555702301) (lf 3375389))) (node (node (node (lf 78582687194285503361908741) (lf 3277149) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (lf 1597507) (lf 13208364209916567142438)) (node (node (lf 42333143965709) (lf 10939924496) (lf 42333143965709) (lf 42333143965709)) (lf 368675) (lf 1679437) (lf 69826438291503)) (node (node (lf 99516071190661) (lf 125354929586206) (lf 99516071190661) (lf 99516071190661)) (lf 91882494649641645491191848) (lf 132506252353743) (lf 140754468700348)) (node (node (lf 88521223397525) (lf 15772057652) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 14832738461) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3408231) (lf 2617368583) (lf 2617368583)) (node (lf 55528357437477) (lf 16108052592) (lf 55528357437477) (lf 55528357437477)) (lf 125907571875973) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 85772107743256) (lf 96217938927759) (lf 96217938927759)) (lf 4094009381) (lf 14832738501) (lf 13577312605488242360368)) (node (node (lf 87421443301523) (lf 1335363) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 8855446076609906966672) (lf 141303352131776)) (node (node (lf 86441664234464075638292494) (lf 138551351017536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557138605) (lf 69825364353055) (lf 3391803))) (node (node (node (lf 40133852209159) (lf 3482023) (lf 40133852209159) (lf 40133852209159)) (lf 8412526037914533249156) (lf 113263053914246) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 131951596797976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 100949364644900102929432590) (lf 1007715)) (node (node (lf 720660063086346376) (lf 16107044899) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 12617996332616565440534) (lf 3227913)) (node (node (lf 18144022470673) (lf 16107724912) (lf 18144022470673) (lf 18144022470673)) (lf 69823350956063) (lf 1585320401323032608) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 876630) (lf 106113677910173) (lf 106113677910173)) (lf 106115691323553) (lf 128108474179749)) (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402149) (lf 647245) (lf 139104127590605)) (node (node (lf 29138736029701) (lf 10469965852) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 62128917192781) (lf 2072701)) (node (node (lf 981886983952629915) (lf 11275272232) (lf 981886983952629915) (lf 981886983952629915)) (lf 8254906427) (lf 12839492372788972978204) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 15772450916) (lf 123708011454609) (lf 123708011454609)) (lf 811075) (lf 57731273498697)) (node (node (lf 95118293082253) (lf 9664225296) (lf 95118293082253) (lf 95118293082253)) (lf 1417379) (lf 5436448781) (lf 131957436268750)) (node (node (lf 10537312389) (lf 131951999451166) (lf 10537312389) (lf 10537312389)) (lf 132503030849705) (lf 132505178579145) (lf 1720444884832075870)) (node (node (lf 121508719763613) (lf 12080627764) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311901) (lf 1826911) (lf 3522861))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 55528894275589) (lf 16913358972) (lf 55528894275589) (lf 55528894275589)) (lf 1630279) (lf 66527500509225)) (node (node (lf 927828394321764486) (lf 92369177608216) (lf 927828394321764486) (lf 927828394321764486)) (lf 90673421238059478307602444) (lf 14832738445) (lf 132507057660081)) (node (node (lf 10268893319) (lf 704547) (lf 10268893319) (lf 10268893319)) (lf 3959857203) (lf 1802436) (lf 3227907)) (node (node (lf 88521357615255) (lf 704579) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472877) (lf 123160269373598) (lf 3244351))) (node (node (node (lf 40133852209157) (lf 3309941) (lf 40133852209157) (lf 40133852209157)) (lf 11745435815) (lf 57729796874249) (lf 68727060930661)) (node (node (lf 7674638256168252850312) (lf 86871887822876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 14027448463) (lf 811059)) (node (node (lf 87971199107208) (lf 16912449571) (lf 87971199107208) (lf 87971199107208)) (lf 1368215) (lf 8255152219) (lf 3457297)) (node (node (lf 53328528793625) (lf 16913031292) (lf 53328528793625) (lf 53328528793625)) (lf 12953575611) (lf 123709890896033) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 125357748158536) (lf 35736342732825) (lf 35736342732825)) (lf 12819325087) (lf 1153045214564941984)) (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 12101532530700077006856) (lf 62129722466349)) (node (node (lf 3422740499) (lf 105563585773596) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 14966972559) (lf 8121131061)) (node (node (lf 50029859676187) (lf 105564391079976) (lf 50029859676187) (lf 50029859676187)) (lf 3557105689) (lf 14967070875) (lf 3293463))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 1032278) (lf 123705863954577) (lf 123705863954577)) (lf 141300197728417) (lf 129757741613220)) (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289445) (lf 1925325) (lf 1957999)) (node (node (lf 10268876947) (lf 98966650126366) (lf 10268876947) (lf 10268876947)) (lf 35737416605713) (lf 62128917192721) (lf 14020088509751603462204)) (node (node (lf 51129237069845) (lf 13087703092) (lf 51129237069845) (lf 51129237069845)) (lf 12819325083) (lf 14832853149) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 876646) (lf 303139) (lf 303139)) (lf 55530236715013) (lf 66527500755017)) (node (node (lf 1171471) (lf 125353990062096) (lf 1171471) (lf 1171471)) (lf 1532067) (lf 6241755149) (lf 62129856716849)) (node (node (lf 47830433718291) (lf 11275624488) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 132506252353737) (lf 141304224686305)) (node (node (lf 8117414157133615890572) (lf 123158187999296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 95507501207548606221221916) (lf 53332690001951) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 16107159664) (lf 125906229469349) (lf 125906229469349)) (lf 56629748359175) (lf 131957033566376)) (node (node (lf 82208726765350394861289480) (lf 109961363914776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992677) (lf 6376005711) (lf 8892402629997261095088)) (node (node (lf 18143619768329) (lf 15302156388) (lf 18143619768329) (lf 18143619768329)) (lf 4094074917) (lf 52232641470535) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 15302418532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 53332690051105) (lf 3408193)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293661) (lf 131954818023496) (lf 53330676293661) (lf 53330676293661)) (lf 4362592317) (lf 1876069)) (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (lf 2751782921) (lf 128107132035209) (lf 110016382146554406048989228)) (node (node (lf 10403111059) (lf 10469687324) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 53331750412361) (lf 13724936103172250566708)) (node (node (lf 102815008792731) (lf 11274993704) (lf 102815008792731) (lf 102815008792731)) (lf 8120705065) (lf 53332555816989) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 15772418144) (lf 123705863938201) (lf 123705863938201)) (lf 1153027620231151776) (lf 13208364209916567371846)) (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 1044928033423917192) (lf 1794243) (lf 69826572574799)) (node (node (lf 86321931657349) (lf 109961766567966) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 123709085573321) (lf 139104127525053)) (node (node (lf 85837127537679366701088780) (lf 125356405981236) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064504349) (lf 139103322218701) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3457381) (lf 2617319431) (lf 2617319431)) (node (lf 1351843) (lf 16912449638) (lf 1351843) (lf 1351843)) (lf 125907840344261) (lf 62129454227529)) (node (node (lf 9961593105863934074886) (lf 9664659472) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703013) (lf 14832771277) (lf 13577312605488510992464)) (node (node (lf 47830836371463) (lf 12886237248) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 8855446076609906966728) (lf 141304157569248)) (node (node (lf 34636696870935) (lf 15772155968) (lf 34636696870935) (lf 34636696870935)) (lf 103916399665309) (lf 52232909938719) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (lf 125906229436549) (lf 98531217785703672605851654) (lf 893035)) (node (node (lf 82209907429036952849055752) (lf 10201382936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 5302181903) (lf 1007733)) (node (node (lf 84122774184073) (lf 1925155) (lf 84122774184073) (lf 84122774184073)) (lf 12617949348) (lf 1540282755446358038) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 1597547) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1564735) (lf 1585320401457348640) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 53330676293649) (lf 15033172054) (lf 53330676293649) (lf 53330676293649)) (lf 106115691421873) (lf 107598678058756990325784612)) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 89464347790445215167578120) (lf 1044945627757707400) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 10469859356) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 53331750395977) (lf 8389615675)) (node (node (lf 120407194820755) (lf 11275165736) (lf 120407194820755) (lf 120407194820755)) (lf 1405189058732654632) (lf 68725987057693) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (node (lf 106113677861009) (lf 15033417824) (lf 106113677861009) (lf 106113677861009)) (lf 565315) (lf 1908841)) (node (node (lf 42333143932933) (lf 92368640737296) (lf 42333143932933) (lf 42333143932933)) (lf 483373) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 10268876933) (lf 10604036126) (lf 10268876933) (lf 10268876933)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 139104060407996)) (node (node (lf 103914654638235) (lf 131953475846196) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 16980353181) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3424615) (lf 2617434119) (lf 2617434119)) (node (lf 29139809902597) (lf 983147) (lf 29139809902597) (lf 29139809902597)) (lf 15369609413) (lf 66528037642313)) (node (node (lf 113810124972175) (lf 86871619387416) (lf 113810124972175) (lf 113810124972175)) (lf 3020201997) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 10268893331) (lf 1597603) (lf 10268893331) (lf 10268893331)) (lf 132504104607889) (lf 6107619411) (lf 3162371)) (node (node (lf 86441664369572614550798358) (lf 12885934144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 123710025195679) (lf 3440955))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 13745036271621) (lf 13745036271621)) (lf 8412526040113556504708) (lf 1646665) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 10201530392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 14027448519) (lf 1007699)) (node (node (lf 720660063086346376) (lf 16107462768) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819161239) (lf 1794139) (lf 3293455)) (node (node (lf 35736342749213) (lf 983107) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705567) (lf 141302345490653) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 1925206) (lf 88521357598865) (lf 88521357598865)) (lf 141300197744817) (lf 130307497435301)) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 29139004465157) (lf 10470015004) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 53331750395921) (lf 14020088513050675347548)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254873627) (lf 15101305051) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 8264866511433774596240) (lf 131956697071716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1614019) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 13087408144) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 6241755205) (lf 131407344681134)) (node (node (lf 12147990677) (lf 10604183582) (lf 12147990677) (lf 12147990677)) (lf 106114751783057) (lf 114912724066449) (lf 1720444884832075838)) (node (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (lf 33538661785629) (lf 53332690034775) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 1032299) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 47834058006599) (lf 132506789388489)) (node (node (lf 927837190414786694) (lf 98966247473176) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 15906480269) (lf 141303419314385)) (node (node (lf 10671546515) (lf 1335382) (lf 10671546515) (lf 10671546515)) (lf 3557187603) (lf 1802388) (lf 3252619)) (node (node (lf 105014166282395) (lf 1597526) (lf 105014166282395) (lf 105014166282395)) (lf 139101174472861) (lf 123160269275294) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 12101532530700077023300) (lf 62129722662989)) (node (node (lf 7674638256168252833928) (lf 10469269532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 14966972615) (lf 679987)) (node (node (lf 87971199090824) (lf 16912769148) (lf 87971199090824) (lf 87971199090824)) (lf 12752044182) (lf 8255135771) (lf 3522833)) (node (node (lf 35736342749201) (lf 1032259) (lf 35736342749201) (lf 35736342749201)) (lf 106115691405471) (lf 141302345474209) (lf 3375433))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 13422608456) (lf 53328528777241) (lf 53328528777241)) (lf 12819226783) (lf 1153045214564843680)) (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663461) (lf 128107132035271) (lf 68726792429645)) (node (node (lf 82814444134824463330082835) (lf 10469531676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 16040714383) (lf 8389566565)) (node (node (lf 32437673615379) (lf 11274838056) (lf 32437673615379) (lf 32437673615379)) (lf 8120606761) (lf 122060556427418) (lf 3326231))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 125359358771296) (lf 123708011454623) (lf 123708011454623)) (lf 141300197630113) (lf 1062977070777794724)) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447385737) (lf 1695939) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446957) (lf 101553310987325458780586000) (lf 141304224653533)) (node (node (lf 51131384569883) (lf 109963242962996) (lf 51131384569883) (lf 51131384569883)) (lf 104466222637210) (lf 15101305037) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 1925222) (lf 319523) (lf 319523)) (lf 11953832472922519257092) (lf 66527500754985)) (node (node (lf 17043571204103) (lf 9664512016) (lf 17043571204103) (lf 17043571204103)) (lf 1925307) (lf 7315496973) (lf 62129722695761)) (node (node (lf 47830836387863) (lf 12080021539) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 123709085524113) (lf 141304224686273)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 69825498701903) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 125905424130181) (lf 16912449656) (lf 125905424130181) (lf 125905424130181)) (lf 56630687948871) (lf 128108407095464)) (node (node (lf 82209907356971112272592904) (lf 10201251864) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11611185293) (lf 7449747535) (lf 9445818464107209818288)) (node (node (lf 2214797335) (lf 835619) (lf 2214797335) (lf 2214797335)) (lf 3557072917) (lf 47834326425623) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 835651) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 53332689952801) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 13422755912) (lf 35736342700049) (lf 35736342700049)) (lf 4362592305) (lf 59930162274341)) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 3288670245) (lf 1044949476249747652) (lf 110016824881924623630434348)) (node (node (lf 84672462880915) (lf 123155772080156) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 62127843434569) (lf 206716307144808)) (node (node (lf 120407194837147) (lf 123156577386536) (lf 120407194837147) (lf 120407194837147)) (lf 8120705049) (lf 68725718605853) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 131956428636256) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231053472) (lf 13208364209916567371814)) (node (node (lf 24740152582149) (lf 86871082516496) (lf 24740152582149) (lf 24740152582149)) (lf 1044931881915957384) (lf 1925339) (lf 69826572574767)) (node (node (lf 99516339658901) (lf 10603905054) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 132505178595529) (lf 140754468831452)) (node (node (lf 85837127663781805736280084) (lf 12080431156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 123709890863261) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3506533) (lf 4764803079) (lf 4764803079)) (node (lf 1368227) (lf 1032294) (lf 1368227) (lf 1368227)) (lf 15369576645) (lf 62129454227497)) (node (node (lf 87420906365063) (lf 138548129792016) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 15906513101) (lf 13577312605488510992432)) (node (node (lf 10256524826167014998022) (lf 548899) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751733905) (lf 8265082710607389065360) (lf 141304157569216)) (node (node (lf 34636696870927) (lf 131954281152576) (lf 34636696870927) (lf 34636696870927)) (lf 139100906021045) (lf 69825364418639) (lf 3227961))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6641602578041397330052) (lf 113812943986823) (lf 909419)) (node (node (lf 97317584773263) (lf 10201423896) (lf 97317584773263) (lf 97317584773263)) (lf 15906218125) (lf 7449862223) (lf 958563)) (node (node (lf 88520954929289) (lf 1335403) (lf 88520954929289) (lf 88520954929289)) (lf 12617949332) (lf 1540278906820018198) (lf 3383707)) (node (node (lf 1318945) (lf 1925315) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 15301640278) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421857) (lf 130307766132933)) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (lf 97318121824421) (lf 1044949476249747592) (lf 139104396091597)) (node (node (lf 15944596496389) (lf 15771861020) (lf 15944596496389) (lf 15944596496389)) (lf 16040452239) (lf 62127843418185) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 15771959336) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 68725718491165) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 15301656676) (lf 123705863905425) (lf 123705863905425)) (lf 581699) (lf 62129454243941)) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 6241787981) (lf 110621361578709332567638062)) (node (node (lf 12147957909) (lf 10604077086) (lf 12147957909) (lf 12147957909)) (lf 106114751783081) (lf 132505178595473) (lf 1153060608667254972)) (node (node (lf 86322065875085) (lf 12080578612) (lf 86322065875085) (lf 86322065875085)) (lf 35738221912093) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3457383) (lf 4764917767) (lf 4764917767)) (node (lf 55528894308389) (lf 1925240) (lf 55528894308389) (lf 55528894308389)) (lf 15369543813) (lf 66528037642281)) (node (node (lf 113810124955783) (lf 10200834072) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 13758931085) (lf 141303419347153)) (node (node (lf 87421443301511) (lf 13422362659) (lf 87421443301511) (lf 87421443301511)) (lf 8855234388183685070992) (lf 5839151123) (lf 3187075)) (node (node (lf 86441664369572614550798350) (lf 13422362691) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 123710025097375) (lf 3178813))) (node (node (node (lf 40133315338245) (lf 3359091) (lf 40133315338245) (lf 40133315338245)) (lf 1368103) (lf 44535120453701) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 138548666662936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228259887) (lf 14966989007) (lf 1007667)) (node (node (lf 87971199107220) (lf 983075) (lf 87971199107220) (lf 87971199107220)) (lf 1564839) (lf 6376104027) (lf 3408145)) (node (node (lf 53328528793629) (lf 1597560) (lf 53328528793629) (lf 53328528793629)) (lf 69823216607263) (lf 123710025212065) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 16107044950) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 129757943210180)) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289447) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 10182836931262867980292) (lf 10603487262) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62125695688721) (lf 62128917192777) (lf 14020088513050675347516)) (node (node (lf 981886983952621714) (lf 11275321384) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773784) (lf 15301804132) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1630403) (lf 66528037642343)) (node (node (lf 95118293049477) (lf 109960827043856) (lf 95118293049477) (lf 95118293049477)) (lf 1925293) (lf 7315497029) (lf 1974385)) (node (node (lf 12147925125) (lf 138549069316126) (lf 12147925125) (lf 12147925125)) (lf 132504104607919) (lf 132506252353741) (lf 1720444884831944766)) (node (node (lf 121508719730829) (lf 13087801408) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810925) (lf 69825498701915) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 1925246) (lf 99517413531813) (lf 99517413531813)) (lf 56630151028807) (lf 132506789388457)) (node (node (lf 927837191354310790) (lf 105563317338136) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685025453) (lf 8707854109071898083468) (lf 141303419314353)) (node (node (lf 10671546503) (lf 15033172003) (lf 10671546503) (lf 10671546503)) (lf 1482805) (lf 1605780) (lf 3260675)) (node (node (lf 122608365609119) (lf 15033172035) (lf 122608365609119) (lf 122608365609119)) (lf 103915996946589) (lf 122610177917086) (lf 3309887))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (lf 11342766215) (lf 99135754491495030974873608) (lf 62129722662957)) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (lf 3154436111) (lf 16040714439) (lf 13651140117477859147826)) (node (node (lf 1269787) (lf 1032227) (lf 1269787) (lf 1269787)) (lf 4362510377) (lf 104576584825608357357961242) (lf 3490067)) (node (node (lf 53328528793617) (lf 1597566) (lf 53328528793617) (lf 53328528793617)) (lf 12953575599) (lf 141302345375905) (lf 3424585))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 35736342732817) (lf 13422649416) (lf 35736342732817) (lf 35736342732817)) (lf 864796144299262110) (lf 1153045214430625952)) (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (lf 2751782949) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 8781650092566125265038) (lf 8389566517)) (node (node (lf 10404369013426501148690) (lf 13087604776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8120606745) (lf 1810525) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 88521223381137) (lf 15033221216) (lf 88521223381137) (lf 88521223381137)) (lf 869299194305052832) (lf 61029942616135)) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 792726454291169416) (lf 1794255) (lf 62129856897103)) (node (node (lf 10537312403) (lf 10603749406) (lf 10537312403) (lf 10537312403)) (lf 35737416572945) (lf 101553901283135817486237712) (lf 141304224653501)) (node (node (lf 51131384602653) (lf 12080300084) (lf 51131384602653) (lf 51131384602653)) (lf 1548349) (lf 16980386013) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 16107044966) (lf 417827) (lf 417827)) (lf 11953940561512599404548) (lf 57731273269289)) (node (node (lf 25840603766799) (lf 15771762704) (lf 25840603766799) (lf 25840603766799)) (lf 1053944579064430754) (lf 100344827939109294114897932) (lf 62129722695729)) (node (node (lf 47830433718279) (lf 12080930868) (lf 47830433718279) (lf 47830433718279)) (lf 106114751766673) (lf 132505178546321) (lf 141304224555201)) (node (node (lf 34636831121431) (lf 12885737536) (lf 34636831121431) (lf 34636831121431)) (lf 106115557187741) (lf 69825498701855) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 1032312) (lf 99517413499013) (lf 99517413499013)) (lf 56630687883271) (lf 131957033337000)) (node (node (lf 82209907429036952849072140) (lf 123155503644696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218149) (lf 6375989319) (lf 9445818464106941382832)) (node (node (lf 10330320810210796666888) (lf 1335398) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 93091568025196665124454420) (lf 52232641372183) (lf 3391749)) (node (node (lf 8191210140627843104910) (lf 1597542) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 138551887888456) (lf 53328528744465) (lf 53328528744465)) (lf 4362575921) (lf 107598678076773038304280644)) (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (lf 3288670217) (lf 936859236700815496) (lf 139104396091621)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 62128917192783) (lf 8523849851)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 8120508441) (lf 68725987057741) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3195229) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 15033368672) (lf 123705863938193) (lf 123705863938193)) (lf 1153027620096835744) (lf 13208337187768711561254)) (node (node (lf 24740957921293) (lf 9663963152) (lf 24740957921293) (lf 24740957921293)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 10537345173) (lf 123155906297886) (lf 10537345173) (lf 10537345173)) (lf 91880723694654925561987088) (lf 114912858284177) (lf 140754468831420)) (node (node (lf 85837127663781805736230924) (lf 12080472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860061) (lf 16980353229) (lf 3162411))) (node (node (node (lf 1543626759) (lf 3359079) (lf 1543626759) (lf 1543626759)) (node (lf 1351717) (lf 16107044971) (lf 1351717) (lf 1351717)) (lf 13490495621) (lf 66527500738633)) (node (node (lf 96216999387271) (lf 9664708624) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 14027432077) (lf 13577312605488510795824)) (node (node (lf 10256777027746147745798) (lf 1597475) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 132504104607913) (lf 8855378520966094717072) (lf 141304157438144)) (node (node (lf 34636696838159) (lf 12885884992) (lf 34636696838159) (lf 34636696838159)) (lf 139100906021021) (lf 69825364418591) (lf 3326265))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 8412490009117514285188) (lf 109964519030918) (lf 876643)) (node (node (lf 114910844690577) (lf 15771828248) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488437388) (lf 7449731087) (lf 958547)) (node (node (lf 88520954912905) (lf 1925283) (lf 88520954912905) (lf 88520954912905)) (lf 12148048020) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 18144022470681) (lf 16107044931) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956079) (lf 1585320401457250336) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 88521357631633) (lf 835670) (lf 88521357631633) (lf 88521357631633)) (lf 141300197744829) (lf 130307766132901)) (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 1044949476249731208) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 44535388905489) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358203) (lf 12839366271999406604316) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 15301697636) (lf 123708011454617) (lf 123708011454617)) (lf 680003) (lf 66527500755045)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 7315529805) (lf 132507191861423)) (node (node (lf 99516339626117) (lf 15771877406) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 123709085556937) (lf 69826438225983)) (node (node (lf 121508719730843) (lf 138550545711156) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311917) (lf 9298167940976811278492) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3506535) (lf 4765048839) (lf 4765048839)) (node (lf 55528894341157) (lf 16912449643) (lf 55528894341157) (lf 55528894341157)) (lf 8412634141899923931268) (lf 62129453998121)) (node (node (lf 113811198828687) (lf 10939990040) (lf 113811198828687) (lf 113811198828687)) (lf 7315365933) (lf 15906611405) (lf 141303419347121)) (node (node (lf 10671562903) (lf 13423108168) (lf 10671562903) (lf 10671562903)) (lf 8855301943827497320592) (lf 14832672917) (lf 3195139)) (node (node (lf 86441664369572614550765582) (lf 13423370312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 123160269373646) (lf 3211583))) (node (node (node (lf 22541666164741) (lf 3391859) (lf 22541666164741) (lf 22541666164741)) (lf 10846892702916925472774) (lf 44535120453641) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 10201579544) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719375) (lf 16040730831) (lf 811091)) (node (node (lf 84122707067016) (lf 1335416) (lf 84122707067016) (lf 84122707067016)) (lf 1564823) (lf 6241869907) (lf 3440913)) (node (node (lf 35736342749209) (lf 16912449603) (lf 35736342749209) (lf 35736342749209)) (lf 11732417495893935505438) (lf 141302345490593) (lf 3162439)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954585) (lf 983126) (lf 123705863954585) (lf 123705863954585)) (lf 106115557105825) (lf 129757943210148)) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402121) (lf 1679555) (lf 9298240007368015970476)) (node (node (lf 86321931657363) (lf 10940039198) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 53331750363153) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 123709890977949) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624773776) (lf 138553766936676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1613893) (lf 62129454243913)) (node (node (lf 918828891648401540) (lf 9664380944) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 5167947789) (lf 62129856946281)) (node (node (lf 6641530511650192507012) (lf 10604232734) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849681) (lf 123709085556881) (lf 1720444884026638398)) (node (node (lf 8117288054694580748428) (lf 109964048269376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 53332690001999) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 16107110512) (lf 125905692598437) (lf 125905692598437)) (lf 56630687899719) (lf 128108474212521)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 1695823) (lf 9445818464107210014928)) (node (node (lf 711652314142883974) (lf 15033720928) (lf 711652314142883974) (lf 711652314142883974)) (lf 4094074931) (lf 14765555860) (lf 3293443)) (node (node (lf 105014032031895) (lf 15033983072) (lf 105014032031895) (lf 105014032031895)) (lf 139100905971885) (lf 1843297) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (lf 11745419399) (lf 12101532526851584983048) (lf 68727060930637)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 13893165199) (lf 8389599349)) (node (node (lf 17044376608787) (lf 1335422) (lf 17044376608787) (lf 17044376608787)) (lf 4362510361) (lf 14967087323) (lf 3227925)) (node (node (lf 53330676293663) (lf 13422477384) (lf 53330676293663) (lf 53330676293663)) (lf 12953575583) (lf 1153045214564942032) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a2535c45f0ad1 0x7a536c4650b7e 0xdc2537c0850122 0x99e09b826707ba) (w 0x29c609b826106e1 0x1cf2539c70f0e79 0x26400f4a758de6 0x224c4234a77811a)) (q (w 0x2fa53dc86b14f3 0x170c2b740bf89aa 0x29fe1e9836c94fb 0x1fec540c89d1035) (w 0x191c23f856f1507 0x224c4484a8588be 0x1c6c544c839150f 0x1a142c78a8b8bd6))) (q (q (w 0x2a3e14d8426951b 0x115a548c6a50e75 0x15642ad868f0086 0xe840ce4a938e5a) (w 0x1e1a54ac1bf0386 0x174c2574a979502 0x1bec2b54a998baa 0x484098801e9537)) (q (w 0x2a7e44e889a953b 0x1c7c39e8aa1911e 0x1572551c70f0b9e 0x2a9e09e8aa5889e) (w 0x1c6c554ca8710d5 0x51453e4aab8d96 0x1e9e43187a694fb 0xb1a556c21f02f1)))) (q (q (q (w 0x5e2557c3fb0802 0x18243154ab1843a 0x20e444987929567 0x226c44e887c8f27) (w 0x2ade09a855a956b 0x28bc49d8225139d 0x2aee44688049573 0x2af611b821d125d)) (q (w 0x226c55fc89d106d 0x1bf2561c5ef1583 0x1b423b6c76d10ea 0x21c441048758c7a) (w 0x197c30e4ac590aa 0x2afe55f881a958f 0x210441f4ac98ad2 0x15ec1cd8186907f))) (q (q (w 0x15ee37987388737 0x11242ac4acb8ad2 0x98c51c82c6959b 0x1f82567c24b04ba) (w 0x18dc5124ad1913a 0x2b5611488f895a7 0x78256bc89d111d 0x4d44804ad9842a)) (q (w 0x2b761a082c695b7 0x10ba56fc4490ac1 0x150c3034ae1869e 0x2b9609a898095c7) (w 0x21a2573c1351349 0x4d44da4ae9913a 0x1d863b0878295d7 0x26e23c1c13502ed))))) (q (q (q (q (w 0x4d44d94aed826a 0x1ed441a880a95df 0x2bce15a849b15e3 0x7a57ac12906d9) (w 0x13bc5654af78252 0xd3c21444eb89d6 0x2be61ea87309597 0x1ede15a87650f6d)) (q (w 0x15a257dc06b0555 0x9f41bd4afd94ea 0x1b2580c3ff15ff 0xf843984b0384fa) (w 0x2c1e10a8172960b 0x156a56dc12f15b5 0x132424a4b098b66 0x1d943c24b0b8926))) (q (q (w 0x2c3616d82c68f0b 0x7a3e1c8930f85 0x1582587c97713ea 0xf841b64b11824e) (w 0xdea58ac13b1627 0x2b4444d4b1784f2 0x26a411b899e95a3 0x284c11b89c09633)) (q (w 0x2c7629584ae9637 0xaaa2fbc5f70e61 0x1cd258fc24b049a 0x220c4404b218cee) (w 0x16942cd84ae9647 0x2c9e44e884e964b 0x1c5439e4b29908a 0x1ed63da82b49657)))) (q (q (q (w 0x226a596c5870c0d 0x1cfc43a8ae995d2 0x2ba439d4b2f8d4a 0x2cce27e86ba9663) (w 0x13ec2bf84d1095d 0x10b22bfc6050c0e 0xd143744b35869e 0x29d42b54b378d2e)) (q (w 0x8a4096817a9673 0x247c494801e9677 0x5640a9801e9253 0x19841a782ac967b) (w 0x2d064fe8b3c967f 0x2d0e11483db085d 0x2bda5a2c8831129 0x164c38f4af7827a))) (q (q (w 0x2d2610485ec968f 0x1c7a5a5c09f02f1 0xc142134b4d8b0e 0x4ac0bd4b4f8616) (w 0x2d4e2c185d696a3 0x217a5aac44d0c41 0x2aee359849b1576 0x22845abc883103d)) (q (w 0x1ff25adc56916b3 0x2d7e41d8b5d9106 0x2d8e2f78b618902 0x2d961f983f50569) (w 0x2c3d9887b0eb1 0x1884173869e96cf 0xb9c1574b698c3a 0xb1a5b5c69f05c2)))))) (q (q (q (q (q (w 0x161c2af4b6d87be 0x2db61e68b6c96df 0x1da63b488910e3d 0x17c4448ca890e3d) (w 0x2dce43d880696e3 0x15a25bac6f10c21 0x24c1574b778b82 0xf3c1f182c696f3)) (q (w 0xf8e560873c879f 0x2dee1f885c70bde 0x208a3b1c7650ec5 0x4941b647659082) (w 0x2df6387871e9047 0x10aa5bfca890be1 0x2b242f54b8187f2 0x2e0e44885ea9593))) (q (q (w 0x2e1637382e10dbd 0x1a825c3cabf0bd5 0x1c725c2c6df170a 0x21044004b898d02) (w 0x1e363b5878c9717 0x10bc21683d7155d 0x148c2f74b8d8432 0x1d6c3ac800a971f)) (q (w 0xc2c18284288eb3 0x2e462a686de8eb7 0x1b8437384cd0d41 0x2e5628486e69727) (w 0x1c6a5cbc18b03c9 0x1dac3e34b99897a 0x1f1e5b382b48ed7 0x17c25b3c26906d5)))) (q (q (q (w 0x10fc3104b5f96be 0x2e7628e847a9737 0x1c6a3d9c7b30569 0x1bc43074b9f8de6) (w 0x201e403849a9743 0xb1a5d1c3c5058d 0x21ba1e5c3dd0796 0x2e9641e886f90e2)) (q (w 0xdb25d3c18d0b09 0xb8c1b64ba98082 0x1ffe43887fe9757 0x240a5d6c0b50385) (w 0x1cf25d7c211040a 0x1d4c0054bb18dea 0xffc21347538eaa 0x2ece10285ea8eab))) (q (q (w 0x109a5dac295084d 0x2e1c5bb4bb78442 0x161c2ad4bb98b82 0x2ef622a86209777) (w 0x7025dfcaf70ab5 0x2e407b4bc18312 0x15bc55f85ee9787 0x2f1e1a580f6978b)) (q (w 0x2f264c585c11339 0x49c5e5c1890219 0x3e405d854a979b 0x3ca5e7c22701e2) (w 0x22743d64bd18122 0x2f5604e80f897a7 0x2e0a5ebc10903c5 0x1c1c1df8bd983ea))))) (q (q (q (q (w 0x2f7633c871a97b7 0x2f7e34083bd0e39 0x2f425f0c5130bcd 0xc3406d4bd1816a) (w 0x2f96051817a97c7 0x240a5f3c32d0821 0x1bcc2b44be9877e 0x2e8e1e88ba297d7)) (q (w 0x2f525f6c2e307cd 0x2ba43664bd586a2 0x134c30f4bef8e72 0x10fc2b044d38c42) (w 0x173c1f8873c97e3 0x2fd618680dc97e7 0x15ba598cb310d99 0x18aa5fbc45f0b9e))) (q (q (w 0x2fee2b68bf98dee 0x10b4215833b1745 0x2ffe170872e97fb 0x2a5e5fb8a9702cd) (w 0x59a600c5210901 0x22742ae8787021e 0x2fdc542881b087e 0x2040a281ef0b9e)) (q (w 0xdbc022855c9807 0x7c603caf7180b 0x2ea65d4836a9813 0x3022605c0d101f1) (w 0xffc1bd815b02ba 0x1ce2604c9f512ee 0x151407a4c0d8d4a 0x1ec0618a0d1196)))) (q (q (q (w 0x59c0eb806f0102 0x227444187870f36 0x1b92061c81b103e 0x1514247481f8a86) (w 0x1bc03d843f1196 0x1e1c42281670c26 0x1bbc53a889b113a 0x30c5fb856b141a)) (q (w 0x18ec30485cf028a 0x297c3a4881e981f 0x2bca40fc6a30d4a 0x1b32608c1810306) (w 0x226c33c889d10d2 0x1d2439f8a6514be 0x2ba43684c138e8e 0xb946078a3c982b))) (q (q (w 0xb1c53382db04d2 0x29541f583f907fa 0xdac1278a4912ee 0x4ec48c81ef021e) (w 0xe3c1c189b506da 0x11343318494981f 0x17f42ac8c03141a 0x10a421387490bf6)) (q (w 0x2c722feca490506 0x156424785a50b36 0x20454b4b1d889a 0xb6c1378b1d141a) (w 0xdec02d8a670bfa 0x4f448c81ef181e 0xdb4087813b15ee 0x25dc52a828306d6))))))) (q (q (q (q (q (q (w 0x24ec0a28a4913ea 0xe3c1c189b51812 0x16c57b855c982f 0x198a60ccb1d089a) (w 0x306e24784930a86 0x1a9460ecc150e71 0x1c3c284854314be 0x126c5788b64983f)) (q (w 0x38a578c0b1015e 0x1e5457881a9039a 0x212444988830eea 0x11941438613108e) (w 0x226c315862d0e82 0x18ec30485cf109e 0x220c450873881c7 0x184c143862d10a6))) (q (q (w 0x15cc071889d108a 0x1adc46584af00f6 0xcf4372881f01ea 0x30424a86630e92) (w 0x306c21f84490d42 0x2bdc09e805b00c2 0x29545298283021e 0x25d44f989f512ee)) (q (w 0x24640f78383136a 0x307c38286090e1e 0x29942e78a3d0c76 0x9ba071c38f1492) (w 0x38c1b7855d089e 0x299c6018a0d1832 0xf4448c83fd06f6 0xe9c1ea83d31746)))) (q (q (q (w 0xa0c604893b182e 0x273c4fa897714aa 0xe3c1c189b51492 0x2282071c38f143e) (w 0xaec20347759106 0x340af4795856e 0x2d144244af1801e 0x287a60bc71d16cb)) (q (w 0x303c49d4c1f871e 0x26d41858ba307fe 0xe3c52a824d0706 0x30862f9855a981f) (w 0x156a603c9f5180d 0x308e15f81990b36 0x8942168c2103d1 0x301c587810d1846))) (q (q (w 0xc14186836d07a6 0x934141828115ee 0x114c2ac4c0793ea 0xb6c2f98a9904de) (w 0x894215842703d2 0xa4c5e9881a8be7 0x2834040864717ee 0x17f416d826f163a)) (q (w 0x24642f9893b028a 0xdac1b6824f0276 0x174031827f1746 0x9d41418c07001a) (w 0x29244fa8a55049a 0x26d4607837914ce 0x38c1c78383139e 0x29645d140e3983e))))) (q (q (q (q (w 0xf5c16345fd87aa 0x2b5c4274bd3878e 0x182433c862d0e3a 0x9bc1b54ad78e0a) (w 0x8c42174c0f8576 0x30861c78a66983f 0x2c3a611caf706d9 0xdb41b581070082)) (q (w 0x1abc3588af2984b 0x30a6226855c984f 0x18ba615c97715ee 0x22843a04c2d8dee) (w 0x214c53288830e1e 0x18ec609862b0e5e 0xb6c51e881f0c12 0x2e8c1b5826905ce))) (q (q (w 0xfe41fe85cf058e 0x30241bd893b07d6 0x2bda609c97714aa 0x9ba617c977087a) (w 0x25dc615855d008a 0xadc6178c2b86de 0xa0c609806b0502 0x29244bb843d08b2)) (q (w 0x24640f780c29827 0x43c09d82e505b6 0xb1c5d1836d06d6 0xff40a285cf17ee) (w 0xdec49d83eb07f2 0x2834237806b1812 0x25dc52a843d1826 0x30aa609ca1f1492)))) (q (q (q (w 0x30942378c2f07a2 0xe3c1418c1300d2 0x26d40718c21087a 0x11fa071c38f0706) (w 0x220c436446f9506 0x308642986cd1827 0x38e1c780e3139d 0x308633c8c210c59)) (q (w 0x2b5e38786a515ad 0x308630486a51841 0x4c40bd803706dd 0x30ae09a8174984b) (w 0x30be3088a7b0d99 0x10b421783fd17a5 0xb1c5e98b809863 0x30ce6188349067a))) (q (q (w 0xdba61ac6f10c55 0x14dc3034c37826a 0x220c4244c398b56 0x157430c836e9093) (w 0xa1c6174c3b826a 0x182461087050cf2 0x1dd44294c2f8d4a 0x307261ec7410eeb)) (q (w 0x2a644914c1d8e1e 0x215254cc9a31362 0x1424596485590e2 0x1b9428086ba987f) (w 0x2645a84c418c0a 0x310e0638c1096a3 0x5fc06280c70f8d 0x7c40e981d70302)))))) (q (q (q (q (q (w 0x31e33c871c818b 0x288453485cf1279 0x212e438884a8f8f 0x31160bc803502e9) (w 0x5ec623c0390ab9 0xe7c5f64c498266 0xdb25f6c36f06da 0x161c55b4c4b826a)) (q (w 0x5d40908a6e989b 0x1ff2627c23502f2 0xc142164c519826 0xf445d18aaf18a7) (w 0x10bc1a38aae98ab 0x34418b4c578856 0x3154557833b18b3 0x315662b83d11746))) (q (q (w 0xfe41fe8349058d 0x220262dc42b085e 0x2d16386871f168a 0x21f262ec6ff0e1e) (w 0x1c342b78c5f9502 0xa1c3164c6188be 0x220c42288530c26 0x1ce444d88a1113a)) (q (w 0x23c419e83170d46 0x11344748609185e 0x234c2e78c6111c6 0x2bdc21f815d00c2) (w 0x238446b855b0ab2 0x1c3c37f838511b6 0x504475864511ca 0x3172143c3fd06f6)))) (q (q (q (w 0x23d41438c638b0e 0x156a143c8eb0c8a 0x9fc57b8c6598c6 0x235c4758645050e) (w 0x23d41c288db11c2 0x235c4778ba3074e 0x23cc1c288db07aa 0x2ad4386428791ee)) (q (w 0x2d3c2fd8bbe98cf 0x238446b827f0eb6 0x15aa5dfc38511b6 0x238a634c70d18be) (w 0x235c37f8c611832 0x31ae0a088ef11c2 0x1d1c636c5a70e61 0x173c63588f518df))) (q (q (w 0x19140ae806911a6 0x23ac472801f04de 0xdb4083836b11ee 0xff45df837b1752) (w 0x238446b8283056e 0xb1a5dfc38511b6 0x62c1d24c7187f2 0x234c2e78c6a98e7)) (q (w 0xfe41bd815d00d2 0x23bc46b8269058e 0x31de43e870c98eb 0x234c2e78c670e79) (w 0x10bc214822507d6 0x30bc16d88f10e92 0x1c3c63a88e904de 0x239463788f50dfe))))) (q (q (q (q (w 0x236c46b828306d6 0x19140068bbf070a 0x31e62d3873498eb 0x29ca63acc7511d5) (w 0x235c6114c7b98ce 0x41c1b64c2391c2 0x23dc63a8c2298fb 0x184a611c38511b6)) (q (w 0xdd46114c75887e 0xdc263fc8f3050e 0x702640c035006e 0x1d242144c838316) (w 0x308416d88f1190b 0x308646b88e904de 0x206c4278c2d0ad1 0x117c386887d113a))) (q (q (w 0x173c6108b1d11c6 0x239447a88d30dfe 0x191463785f311ee 0x18c02e806b11d6) (w 0xdb4020828100ce 0x308c13a8c7f06d6 0xe1446d8287177e 0x238447788dd11e6)) (q (w 0x38e071828311ae 0xa1e32c86451409 0x5d22f9cc251679 0x4d41bc881b846e) (w 0x2c76347872e909f 0x2c32597c521165d 0x8dc6154b0d860e 0x317c3864bbf86ee)))) (q (q (q (w 0x308e09a855c9843 0x2efc1bd8b3d0876 0x5d25dfc237184a 0x13343034c7f95d6) (w 0x196c2a186e6990f 0x322e26d80c09913 0x30423b1c7630015 0x7c40d681af015e)) (q (w 0x323e03f8482991b 0x10aa648c44d1845 0xcf45d14c9387d6 0x213e4278bbe992b) (w 0x2efe32a86511475 0x54c54e8a6f02f5 0x2e8a64bcc4f02b2 0x3266217842d07fa))) (q (q (w 0x7a264dc45f0c61 0x33407c4c9d81a2 0x226c5f98a1e993f 0xfc420887e1113a) (w 0x226e49d89cf0e1e 0xee410f81ed14ce 0x213c4e7822b1232 0x328e1f88aa29943)) (q (w 0xdba652c2bf07cd 0x27d42f94ca784d6 0x17ce650835d18fe 0x5a4650c5a70ab5) (w 0x17c02c85069953 0x12bc08686b7003e 0x16742fc85f50332 0x141e347872d0b56)))))))) (q (q (q (q (q (q (q (w 0x1a942088ad10e7d 0xdc283826e95a3 0x8ac10f817706de 0x297c5758507858e) (w 0x292450f85cf15a2 0xf3453383f11952 0xd7414183a707be 0x213c4e789f514aa)) (q (w 0x24ec0f685f314ca 0x1a5c3974cab843e 0x32b458e826e995b 0x2ba439f4caf86d6) (w 0x190435285cf0d9a 0x1cbc5248a1f0cee 0xa0c1f88caf14be 0x4c4533893b139e))) (q (q (w 0x213c10f8cab06da 0x12022f9c5f314ca 0x148435286d118a2 0x309459e8c7e98a3) (w 0x17ce4fa835d0be6 0xc9c4658235192d 0x213c4e789f50be6 0x31fe304862c8be7)) (q (w 0x56454e8c051679 0x17cc1c5884f137a 0x123415f8b32980b 0x1ba4347861b07ce) (w 0xb8c2a18c890cb6 0xe7c28383e69913 0x3224054805d06f6 0xdb4171803704de)))) (q (q (q (w 0x8ac627817706de 0x27344e589bd026a 0x22dc14183190656 0xe2c4de8c05189e) (w 0x2ada644c84f0be6 0xf3408681990b3a 0x325e1b6822b043e 0x325c1f383a10219)) (q (w 0xdb41b782e30456 0x173c59789cc992f 0xf9c4e389c10a0e 0x26fc1bd83eb073e) (w 0x325c00f8a7700ba 0xdbc1b682e3006e 0x22dc4e5828302ee 0x249411589bd189e))) (q (q (w 0xe2c6028135043e 0x141e64485f3109e 0x2202597cbab06dd 0x141c4e948819826) (w 0x141e42785f30716 0x30aa2f9c87f0e19 0x2b42283cc050a0e 0x156a5d5c5cf07e2)) (q (w 0x2a746128c058bf6 0x26f454ec159167a 0x32261f5837a9827 0x30140ba4c9784ea) (w 0x1a943664c059826 0x301609a8c049827 0x297a54ec9f51539 0x226c5d58a650e86))))) (q (q (q (q (w 0x7b41b68a49074e 0x299c0ba821f1276 0x313c465832715d6 0x27d4602835d153a) (w 0x213c602838b143e 0x117c62843278a0e 0x213e2fd817a8a0f 0x10443f5c7ed0fd5)) (q (w 0xfc4208489b914e 0xdec18681e8953b 0xc141bd4c05880a 0x32ae304862e989f) (w 0x1cac3724caf88be 0x2fcc5ac856a9963 0x1cd2659c70f0b9e 0xb1c2d38cb585ce))) (q (q (w 0x10a41b583f907fa 0x319265bc74707aa 0x23d4632c36d074e 0xc6447b88ef196e) (w 0x23c45d18c849973 0x31fc35186a5062e 0x184c423889310a2 0x23a460d8609087e)) (q (w 0x173c6308c6b11c6 0x184034805b11a6 0x23ac4728af702ba 0x504470837906ee) (w 0x23bc65b88f50dfe 0xc6465c88f70506 0x23bc18c8cb6908f 0xdec13f8af698d7)))) (q (q (q (w 0x23bc4708ba307fa 0x22a419588f0990b 0x109c21482390e92 0x173c63d4cb78632) (w 0x32dc1f583ff11a6 0x1bfc63288e5190a 0x23dc4238c6b11ea 0xa44146838f11ba)) (q (w 0x211e19380e30512 0x11341374c65939e 0x184a635c36f0aba 0x31fc38286091652) (w 0x306c3518a3d087e 0x1a402d83171832 0x28346358af700c2 0x24ec5788a491806))) (q (q (w 0x2e8c1fe83791812 0x29544fa8a651232 0x23cc1e883d307aa 0xa441468a1f0506) (w 0xc64144884718ca 0x31fa57bc32701c6 0x297a40fc81f187a 0x8e43a488cb0656)) (q (w 0x2ca618c84270852 0xc9c0718af706ee 0x211c5338c65108e 0xdec13f8c0695ef) (w 0x300e52a8ba307fa 0x207c50680c317ed 0x246453281ef0e1e 0x173c51e813b18de)))))) (q (q (q (q (q (w 0xb941738269028a 0xdac5248a1f021e 0xff449d82c706da 0x2ca41f583ff07f2) (w 0x295447983191806 0xa4457b8c6514ce 0x211c19380e30512 0x894557842c8187)) (q (w 0xa46441885281c7 0xe2c40fc38911e5 0x30da061c3270186 0x211e06183278496) (w 0x211c46b838f12ed 0x4cc65040c38186 0x10b4182837b167a 0xf641e482c707fa))) (q (q (w 0x177c58c899f0e8e 0xe144d889a30716 0x318c2b048478186 0x4cc0bd803910a7) (w 0x180a57bc9a3167a 0x161c63d8b298b72 0x1741bd8c5d07d6 0x5e46228123003e)) (q (w 0x1bfc4d18af702ea 0x301e02e801e9807 0x29bc53b805d0151 0x5e4622837b0246) (w 0x300c20b8af702ea 0x26dc4dc89ad0c8a 0x2c644cf8283108e 0xe144d1838b0bbe)))) (q (q (q (w 0xb1a423c3a70186 0x31ea57bc3d90792 0x173c4914c038dfe 0xfac1ff8c7b1813) (w 0x31146034c198dfe 0x31844d64c0782f2 0x173c0bd8099134a 0x55c59e89230266)) (q (w 0x195437f89a30282 0xb1c5ff89b69837 0x10ac1fc83fd1832 0x30664dc89b1085e) (w 0x22d4573832b0a0d 0x48c0378a6f14ee 0x26cc60d817502f2 0x30643a38749136e))) (q (q (w 0x267c4dc89ad0c8a 0x268c1c585df1632 0x269c42380c3070a 0xfa2283c0c3070a) (w 0xb1a423c2b7057e 0x10b437283f905d6 0xff4627842c9633 0x31412983669833)) (q (w 0x220c420879b0f8a 0x292260dc7fd1002 0x142421f847d08be 0x11f650686070ab2) (w 0x14c430285011631 0x7241ce8c268a03 0xa3407580e90162 0x22843e2874106ce))))) (q (q (q (q (w 0x220c42087770fa6 0x29243fe88011836 0x115c30f863308fa 0x1774284853d0ae6) (w 0x2c9430186070ab2 0x27cc4fa8a530a02 0x1c3c38383a712ea 0x7c42e78af714ca)) (q (w 0x29545e989191276 0x30c4da837d139e 0x27d46248b3c81d3 0x26d41be89cf046e) (w 0x28320e4c5070186 0x148430f86230912 0x29946178c1d147a 0xd1c17088cb0e5e))) (q (q (w 0x2c3432086a50b9e 0xfe452f893b058e 0x10ac62d831907fe 0x3aa146ca55085e) (w 0x18bc61382890162 0x1ddc45088570e82 0x1ff440088831082 0x1be41ac847d0ae6)) (q (w 0x142429e8b25095e 0x294c620850101d2 0x1c3c4ba89f313ea 0x117c3238af714ca) (w 0x299c2e78a49141a 0x2f4c48c893b03e2 0x26d41be89cf14aa 0x148460e40e98186)))) (q (q (q (w 0x297c35282898656 0xb2417182eb01d2 0x191c49d82c70b9e 0xfac1ff83f90826) (w 0x29dc1bd88cb141a 0x29940918c0714de 0x295460c828d15ee 0x31145248a6713ea)) (q (w 0x5e40378175021e 0xdf44e782370392 0x3a628380c3136a 0x17408f88470501) (w 0x5d420b837b180e 0x174140428d82f2 0xa2450642e3969e 0x48c5378a771196))) (q (q (w 0xdec1ff893b0b9e 0x1904352828d05c6 0x1d1c3a48a6514be 0x7240ba817901d2) (w 0x273c11b89f50506 0x299c06189b506fa 0xdea074c5071492 0xa2613a81c987fe)) (q (w 0x3a628380e9143d 0xfc4387889b17e5 0xb8e3f6879c851b 0x1cea20bc6150e59) (w 0xe3c4da447d8e1e 0xe0c479448991b6 0x12262448501870a 0x25da074c0c301d2))))))) (q (q (q (q (q (q (w 0x30c0748947070a 0x3a63878bf28187 0x141e24d8b730fe1 0x316a2b9c5a7156d) (w 0xdb230acc99192a 0x173c539477787aa 0xf4172826e8f3b 0x2fe01f80be807b)) (q (w 0x2f8a3e9c06317e9 0x92c01e47fd80c6 0x1aee33a86ba807b 0x11c235cc6750d71) (w 0x10ec22b4471887a 0xa06126828088af 0x1a7a34ec6730d39 0x19cc350469f8ce6))) (q (q (w 0x9be125826e8d43 0x9c2136c24b04d9 0x92c13942718496 0x200633a8b3284e7) (w 0x1a32423c24b1619 0x19ac345468d8cd6 0x9de12282768d17 0x11a2223c433088d)) (q (w 0x10d42354469886a 0x1ad633686b488d7 0x1aca222c4330889 0x90c12d46b38cda) (w 0x220e0ae8b0084b7 0x2f4244dc97f1681 0x18e465749f5844e 0x29de0a28bf694df)))) (q (q (q (w 0x15fa580c3df17fd 0x19cc5b5457f8876 0x2c661618c0e961b 0x2b5a592c22118ad) (w 0x12ac5494ad78c6a 0x2a363828a8c9527 0x2f6a275c5cd09d5 0x19b46134b338b26)) (q (w 0x2d061108c54967b 0x2a5a7c63f18a1 0x1d5c005475f8ebe 0x2e3ae800a8eaf) (w 0x412018c7670061 0x1ebc15a41058efa 0xad63d882b48ebb 0xe7216cc7b905b1))) (q (q (w 0x200c24d439d8fa2 0x1df6402849a8ecf 0x126a3d7c8090935 0x203424d47b19016) (w 0x1ee640784c68937 0x13c2263c811098d 0x209c2be44f19026 0x200e415857c8fa3)) (q (w 0x1bf22bec8290af9 0x21e438546fd90ee 0x1e6644e87988e17 0xc2278c89d09e1) (w 0x224c1ce40319126 0x1ee644987b8873b 0x1bf23e8c8930fa1 0x21c43bc46fd9126))))) (q (q (q (q (w 0x41642081048ef3 0x200a263c841098d 0x1fb43cb48039082 0x1dee3f6877a8f2f) (w 0x1e8216cc7ed05b1 0x222c3fb47a19116 0x1d76445875c8fdb 0x20ba3b3c88b0ecd)) (q (w 0x223442d47f7911a 0x1d5e4468756900b 0x1df215ac88d0569 0x21ec3b8477d911a) (w 0x1dfe43d877e8ee3 0x1e923cfc87b0f3d 0x21ec3e647a590f6 0x1fc643d87f08f9b))) (q (q (w 0x2a3fcc87b0ff1 0x218c3d7400b90c6 0x1dce41a87728f5f 0x20623f9c8350fe5) (w 0x20d43af4809906a 0x1ec641a87b08ebf 0x1f3a3d5c7df0f55 0x27b400f47cf8fbe)) (q (w 0x1296252801e8fbf 0x7a21dc43b003d 0x27ac00f480b929e 0x10c6218801e901b) (w 0x7a21ec43d003d 0x12ac00f449f893e 0x203e4c3801e8957 0x7a408c9e3003d)))) (q (q (q (w 0x26f400f481393ae 0x209e4fc801e9033 0x7a414c9fd003d 0x276c00f482b93e2) (w 0x20d64f3801e905f 0x7a420c8e1003d 0x268c00f485b93be 0x21c645d801e90c7)) (q (w 0x12ba00fc907003d 0x254c257401d803a 0x4e00984ae90ef 0x21da00cc019095d) (w 0x25bc3ef44af92de 0x202e120880a8fbf 0x10c2406c96d1019 0x250c407443192a2))) (q (q (w 0x20464b18810901f 0x2062409c9571025 0x25ec41348199296 0x20a64bf8828904f) (w 0x20ba415c9731055 0x259c41a482f92b6 0x210646b8840906b 0x218a42dc95f10b5)) (q (w 0x22c44384863928e 0x7e47e801e90e3 0x2dea43bc4a11525 0x190c630487983fe) (w 0x5640a9881890f7 0x196c22684969117 0xdc137488d8a86 0x2c3a449c36f165e)))))) (q (q (q (q (q (w 0x29540098019003a 0x22c653c8610913b 0x196c2a18451092d 0x5640a9843a9177) (w 0x5640a98b0e91c3 0x31e38280c6920f 0x253e34e82eb0e61 0xdba1abc30706ad)) (q (w 0x4cc407495384c6 0x198424a496f8246 0x12f457949878a86 0x1844309866b059e) (w 0x269422f89ac9347 0x15542308758937b 0x1ee2230c56b0ade 0x165422080b10a2e))) (q (q (w 0x1a944d645178d0a 0x10f424947b99366 0x275e0a9815911c2 0x291a4edc26106dd) (w 0x1cb24efc6370c92 0x1c0451f494f929e 0x1c0c4d549e38dfe 0x193c4d549e78e02)) (q (w 0x193c50749eb934a 0x310c0eb49ed947e 0x27c60eb80c903a6 0x27e60ac8153101d) (w 0x27f60ac815310c5 0x10ac19d834718e1 0xff42164a93885e 0x2a4c57b833b16d7)))) (q (q (q (w 0xc1c18880f096e7 0x2c64020836a96f7 0x2c0418382c71633 0x2f463bb842f0856) (w 0xf61b8803d0385 0x2a1c30886f10e35 0x120a5edc70514f2 0x93c3094be38a3a)) (q (w 0x135c173869c97eb 0x2fde397873106d6 0xdb25e8c3d517a1 0xcec1634b199632) (w 0xfac2134bff868e 0x2cae2de8b2a980f 0x303e28785190935 0x1b3260dc67b0d95))) (q (q (w 0x232a613c66b0cda 0x30be4bb8a5517fe 0x28f261ecac10bd5 0x10aa620c6550c9a) (w 0x16f42f54c4383da 0x2c862c38b20989f 0x10ea628c3ff127d 0x162c6274c55819a)) (q (w 0x315e16d826e989f 0x31fa26ac4d50181 0x11b42474c618d4a 0x319609d855a98c7) (w 0x2062637c5af1599 0x31ee0098019003a 0x321605a809501f5 0x18aa64ac089193d))))) (q (q (q (q (w 0x3c264cc6090d4a 0x1cf264fc0cd0172 0x18444b04caf87e6 0x1e1a65bc2430492) (w 0xb8c0e94cb9953e 0x19e43074cbb914e 0x10e44f089f7197b 0x1c7452b4cbf8866)) (q (w 0x31a52bc66b0ce2 0x1f541e14cc18e1e 0x33163db8c0e9987 0x1c7a663c74b085d) (w 0x2c3a664c3af0e26 0x1cea642cc85192a 0x1cfa64ac2f505f2 0x1a32665c2f505f2))) (q (q (w 0x3336335876710b2 0x149c40ac7671029 0x11143b187f4999f 0x31623fac433005a) (w 0x19bc3084c59880a 0x15602a862e99a3 0x334e17c82f318fd 0x18aa425c84b1109)) (q (w 0x15266ac4e709da 0x12cc222405580a6 0x3366304860e99af 0xdaa66dc50b100d) (w 0x19b439c4cdd87aa 0x1c5c39e46718ce2 0x1d145314cdf87da 0x75a670ca6913a6)))) (q (q (q (w 0x183a17bc2f505ee 0x151c3714ce38982 0x339e040848099cb 0x17142f784e50e71) (w 0x33463358cd099d3 0x33ae34382cd0e39 0x10ea5d0cba10e39 0x2dd46754ced808a)) (q (w 0x1a5c1374cef8d0e 0x7400c881099e3 0x4f44134cf38026 0x33de5c5888699eb) (w 0x25ec2fe4cf98906 0x16e460145fd87aa 0x33b61258cec99f7 0x1aca63dc9cb18f5))) (q (q (w 0x1c5c39d4cfd90c2 0x157426885b699ff 0x340e42a88849a03 0x34c682c53501ed) (w 0x1ec442e868a9a0f 0x342e43386b29a13 0x20ba686c6770dd1 0x286c00e80130032)) (q (w 0x34461fe84289a1f 0x3212689c3ff0851 0x2cbc6354c85842e 0x17c268acaa70252) (w 0x1dd439f4b6196c2 0x3466221847e9a2f 0x346e1e9813b06d9 0x183a68ec5af1139))))))))) (q (q (q (q (q (q (q (q (w 0x1a14259871b16ca 0xfac2144b658e0a 0x14b429c889c9a3f 0x157426884569a43) (w 0x3c0948d238ab6 0x30f661e8a729a4b 0x349e49e85c714d1 0x171c694c70f1705)) (q (w 0x34b600984569a57 0x34be2e285bd0f61 0x34c62e285bd100d 0x1b4a699cced0ab9) (w 0xc4c5d14d358cf2 0x8845928b4117fa 0x2d062c985ea964b 0xd261a4833d058d))) (q (q (w 0x7a69bc24b06d5 0x34da69cc13b027a 0x3da69dc8fd07a6 0x2e942f64d3d867e) (w 0x3506388871a9a7f 0x34e26a1c0890929 0x2c2c2a84d398252 0x4a42ae4b0b892a)) (q (w 0x351e41f85ea9a8b 0x1ce26a4c6a51265 0x1ce2560c5eb1582 0x34407b4d4b8e1e) (w 0xf2c1b64d4d867e 0x33c41b54d4f8276 0x183a678c72f1752 0x354638284410d0a)))) (q (q (q (w 0x11a266accd50bdd 0x1fcc42e4d5380ae 0x1394270862a8fe7 0x1ad266accd510bb) (w 0x11ec4ea4d5590be 0x3da6abc4350866 0x2d126acc0f90066 0x2c8c3864b458de6)) (q (w 0x35762f5883b1ab7 0x31aa6afc5c31705 0x2cbc4c78989194e 0x250c38686370c86) (w 0x170c4c54d61826a 0x359641f88869ac7 0x35826b3c44d04dd 0x35844c84d698dde))) (q (q (w 0x3586591814511b2 0x1c044c78ae51851 0x35a453589891ac2 0xd740a288d91322) (w 0x2a2a6b0cb571646 0x266c6b5c2050b26 0x19dc3478bc911fe 0x11344c1861d1a36)) (q (w 0x263c4c48997071a 0x18dc321863d11b2 0x1c3431986f31ad2 0x2c8c4c88d698dde) (w 0x1e063c0814c9adb 0x358431682891241 0x1c342b586ed0282 0x2c8c5ab82911ada))))) (q (q (q (q (w 0x17ba144c9911792 0x3026b0c20f0a3e 0xce07b80f90066 0xdb26b6c12d1625) (w 0x31342f54d6f95ca 0x23fc1058887107e 0x5041bd4d719ada 0x15ac6bac2751ae7)) (q (w 0x2344b74d778c5a 0x5ea6bcc17502f2 0x35f604c8d7b8266 0x35fe2ea852b0c09) (w 0x2aae352870f1555 0x2fbe352870f17dd 0x19e4063840f0d99 0x5e409989f89b03))) (q (q (w 0x48c0ba4d8382f6 0x13640dd80c09b0b 0x3cc07c82df0076 0x6ee27d84708077) (w 0x2cc226cc557091d 0x27e2598c6790e1e 0x5ea6bccd791afa 0x15826c3c0990262)) (q (w 0x1c6435086e50bf6 0x1d0c65885fe8bf7 0x13ec27e85fb1336 0x150c2478471093a) (w 0x17ee18c832d132e 0x32a44cd828d1339 0x262c02283a70bf6 0xdbc597836d194e)))) (q (q (q (w 0x5a44fc815902da 0x8d445982371306 0x17ee0f6821f1242 0xee44c58c4d1945) (w 0x266437f8ca9933a 0x8ac47f82371306 0x32c64c0821f1242 0x26022fac5f50bed)) (q (w 0x1d0c39645f79ade 0x5dc04c8c6a9adf 0x250c2fb83df15ca 0x32c44cd89810bf6) (w 0x8dc4c189990702 0x190c38645f79af2 0x32c657281748bf7 0x10aa6bcc68f0e59))) (q (q (w 0x55c1ff8c1915ee 0x128443b854e9b13 0x181c30184f50bba 0xd245b54d8b8b4e) (w 0x363662d83c915ee 0x1d1c5b98d891b15 0x26641c08983046e 0x250c4ca85731302)) (q (w 0x32a44c04d8b8bee 0x87c49083810dfe 0x8ac47f82371306 0x32a64cc8d8b1336) (w 0x2604572889302f5 0x329c4fc8cb09b1f 0xa02658c981025a 0xdec0b882bf00ba)))))) (q (q (q (q (q (w 0xdb45f689f907ce 0x32c45728ca7165e 0x362c1c089811b1e 0x2b964cc84091952) (w 0x1cea658cca91b05 0x1c3c3528631192e 0x190c4c84d8388be 0x2d3e22f8b4e9b1f)) (q (w 0x308a6c8c3a71699 0x27e46c14d93887e 0x21f454f8b271322 0x26744c586530e1a) (w 0x362c4cd89990dfe 0x32a462485f71312 0x317461f84809893 0x316c4c883a708be))) (q (q (w 0x265438688871716 0x32c40378ca91286 0x26746c5899b0dfe 0x260c3a485f71312) (w 0x31244cb8d8f15ca 0x262c4cc85f71312 0x2b963b583668bef 0x264461fc45f16c5)) (q (w 0x22cc104851f1792 0x1bc04680851312 0x4cc4fc898b02f2 0x263409788ff12de) (w 0x363c4cc4c498bee 0x5e404689891892 0x3126099896f13f2 0x5d40bd8c4713f1)))) (q (q (q (w 0x2a242f649f99892 0x3126379856a988f 0x32a62f58abf0ad5 0x183a658c45f1591) (w 0x263c39686090cee 0x265c21f844d0e8a 0x148c2ac899b1312 0x17bc2c385930a3e)) (q (w 0x221c53c883f0bd6 0x358c4c8870d10fe 0x1c0c2c98d5c9ac7 0x1c346b285ee9b07) (w 0x7b43198d629b17 0x22cc11488ff0e06 0x365610e89210466 0x365e4c78649132d))) (q (q (w 0x2cca6ccc10f06cd 0xdea6cdc5c70e1e 0x5a44b7849300d6 0xdea4b7c55d02de) (w 0x11344b74d9d84fe 0x190c31b8989131e 0x23fc0f68d631322 0x248411988b30452)) (q (w 0x3654381896f843a 0x1c3c3b4889e9ac7 0x1da62c983bf14e6 0x148c4cb86970dd1) (w 0x12fc0d74d9f8a12 0x1844579836306ca 0x192435686ab0c1e 0x1a5c34d8997131e))))) (q (q (q (q (w 0x1bc438b872f0cee 0x2a7c39f873d1656 0x20e441b879714f2 0x26144a085ed1086) (w 0x1da44cd82c91326 0x161c39843658e06 0x1da44cd8d9f06ca 0xfe4163899d0b8e)) (q (w 0xfac20a841907fa 0x36544a189951ac6 0x8cc459821d1242 0xe044c1822911fe) (w 0x27e40f689990e06 0x25ba1b2c5f7131a 0x260c6ca8365083a 0x27e44cc83810e06))) (q (q (w 0x2e0a1b2c5f7131a 0x194c38644bf8de6 0x27e63a28d8c92df 0x358e329851d1b15) (w 0x203a6cac09102f5 0x203a640c05b1902 0x5ec0a881550122 0x5e26cfc21b02ea)) (q (w 0x21410d8da182aa 0x3696352873e9b47 0x203a6d3c3f10b8e 0x368c6cf81310242) (w 0x7d410489211166 0x368e6c789889b3f 0x32c2678ccf117ed 0x2f244c88d711ad2)))) (q (q (q (w 0x260c4c489991316 0xf540228c6b1b3e 0xdbc597858711fe 0x308c55b8b1506da) (w 0x4d42fb898d1286 0x5ea2fbc3651302 0x32a2658c17500b6 0x31726b4cb830de6)) (q (w 0x35c64ce89910c86 0x11463589891332 0xdbc5978587074e 0x250c6118ab706da) (w 0x266c1b28981026a 0x113c6b343658bee 0x2dfe5bf87228bef 0xdbc6b3cb2f04dd))) (q (q (w 0x36a627f80dc9b3f 0x2bca6d5c69b0e65 0x1cf427486ad0e2e 0x2a0454f85690e7e) (w 0x30b66168a6a9b5b 0xdec5408b2704ea 0x1c341f5814110fa 0x190c37f8c0310f6)) (q (w 0x12643594daf88be 0x2a042b544998d16 0x4ac04881709b63 0x1bbc3798d5e9b67) (w 0x4a44074d5f9952 0x1bcc6d84db5827a 0x21e62f78879106e 0x23646d8c38d1331))))))) (q (q (q (q (q (q (w 0x14243724db786ca 0x36ee22f856e9b73 0x23641c38d1b1301 0x9d41bd4dbd86ca) (w 0x164c6de88fe9b7f 0x17ac144883a9b7b 0x26442c3863d0d4a 0x267462187311316)) (q (w 0xe1c4c08db71306 0x17aa621c36511b2 0xb9c39743e387c6 0x26541fe83f9058e) (w 0x2c744cb4dc19286 0x33746e08c4319e2 0xe1c4c08db71306 0x35da621c36511b2))) (q (q (w 0x1c3443e8a81164e 0x1ce437586f10de6 0x18f435282891142 0x3312144c98b1322) (w 0x1cf42f786ad0e2e 0x2a7c41f873f1656 0x1924386887d110e 0xb24134898f0e02)) (q (w 0xfe449082c703f2 0xa241f583ff07fa 0x33746218745132e 0x264c4c28941132a) (w 0x26746db89831286 0xd9446c83871302 0x22940fc8d468513 0xfac1ff8a731242)))) (q (q (q (w 0x22cc1a989969887 0x7b410786c5084e 0x1c6c38685eb0bce 0x22945438b23107e) (w 0x1bfc387889f1142 0xa244cd8dbd1886 0x23646db8983133a 0xd4c3a546c586ca)) (q (w 0x83c21584271166 0x36f462185df03da 0x26744cc82891336 0xd9446c8db71306) (w 0x1a2c31b86b2998b 0x146e35f851b0a22 0x6aa6a3c60b1631 0xdb4073810f039a))) (q (q (w 0x146c6a3868b098a 0x26541a983491166 0x23641c389811286 0x1afc4cb830306ca) (w 0x193c321849881cf 0x1b8c11d85471312 0x265c19880e7084e 0x18cc35f81c5033e)) (q (w 0x216438683f70786 0x1ef43eb885f0faa 0x1d743cb877b1646 0xe5c421883b056a) (w 0x2e0c2f5867705ae 0xc0c3518cc51516 0x310c3628a730e72 0x266c38786ff1b7a))))) (q (q (q (q (w 0x177c4c989410512 0x26741c38db71306 0x39e1b288d91332 0x1bfc6de82051705) (w 0xf4c4cd88ff0e1e 0x260407383a707aa 0xd9446c8999070e 0x39e4ce8db71306)) (q (w 0x1d8a0e6c6ab0e71 0x126c2308143028e 0x13ac2784289900e 0x2a04355845b0663) (w 0x2b1431543c3953e 0x32f2275c56f0933 0x1b2a278c6090e0a 0x10fc2ac451b95d2))) (q (q (w 0x1b166d889828d7f 0x263a073cbc901cd 0x31ac31b836916aa 0x35c44c48991154e) (w 0xf441d38c5d0c66 0x26744a183d51336 0x216622685588fab 0x265c4c9c07d169d)) (q (w 0x2c9430a83191166 0x29dc490822501c6 0x190c386887d1502 0x39c4c68943132a) (w 0xd9446c89911316 0xfcc16a8b3c9167 0x1e74309860f0e72 0x248453c8a9f0b9e)))) (q (q (q (w 0x1c340ae887f10fa 0x9fc304863706f6 0x1564407898f087e 0x262468a8aa710b2) (w 0x25044c589911166 0xff437f83d1130a 0x1c3c4a189951746 0x16342ca8587133a)) (q (w 0x23fc1ea899b0faa 0x36d42ad47d587a6 0x264453b89209167 0x9fc1bd815d1316) (w 0x2a04459836511b2 0x3174386858710fa 0x22ce37f89890ca6 0x18f40638d5b1129))) (q (q (w 0x1bfc42c8991131e 0x317431e899095d3 0x266c3878ae90b0e 0x1d244cb88b3132e) (w 0xe9c073898d0faa 0x2e8c1fe83d51336 0x1f564ce8943132a 0x22ce5408b2717f5)) (q (w 0x211a3eac7d51331 0x14243684ae987f2 0xc141404b258c02 0x10bc574836a969f) (w 0x2ba63ea89950856 0x1ba25fdc7fb0901 0x265c4c48c438a86 0x31ae31986490c9e)))))) (q (q (q (q (q (w 0x300c65ec5cf1315 0x266463c899b18d6 0xb1c13482e7131e 0x10641b583fd07f2) (w 0x1f544a1899507d6 0x2ba41128921133a 0xdea635c0e7131a 0xb1c247875b1902)) (q (w 0x65c00c83a508da 0x17dc2cd85a50bf2 0x51443d898910b2 0x9bc65e898b1322) (w 0x2ea416d8db50252 0x265437f836b06da 0x26741b288d91286 0x2ba411289210462))) (q (q (w 0x31ac21480e7131a 0x31b44cd45f78faa 0x39c4c689990bee 0x18c0f445f78faa) (w 0x2484112815d06f6 0x1ce41f585b90b9e 0x1c3443e8a9f0e76 0x262c4c8863d0d4a)) (q (w 0x1bfc3878749132e 0x36d44ce87471336 0x26342fb899906da 0x74a073c7d501ce) (w 0x2d6460641a5834a 0x17e611c8b728bef 0x39c4c083871331 0x2d9a073c36511b2)))) (q (q (q (w 0x39c36243dd87ba 0x1842073c36511b2 0x32a21b2c6090c6a 0x16242dd86c58aa6) (w 0x1f56425870c8eb7 0x2ba64f08649197e 0x2d662148d1118e1 0x2dce2ac80430ab5)) (q (w 0x32a2635c1fd171d 0x17fa636c5c303ea 0x113c2b04c718a86 0x194c5ce4c818272) (w 0x275265ec433086a 0xdc265fc9e1089a 0x33dc23f4cc584c6 0x1bfc2d389f699ef))) (q (q (w 0x35c627c81e89a8f 0x65a425c84b0c25 0x5da0cbc229043a 0xf6c3984d778146) (w 0x212e425870c9b63 0x1cca6dac4550abd 0x2740b84db78b66 0x13442ae4dbd8436)) (q (w 0x34042ad44d18ab6 0x370611481749a03 0x187a6e1c0c31309 0x29ec3654dc58d1e) (w 0x113430e4a7b8c1e 0x372609a89a09b8f 0x2e3a6e5c08b0559 0x4bc5844dcd841e))))) (q (q (q (q (w 0x2e2c443870c9613 0x275265eccbd0ca6 0x7b42f54dcf811a 0x17aa6e9c5871ba3) (w 0x321c39a4dd583f2 0x1d1c11b8602990f 0x37661a786e89baf 0x4d46edc44d0ac1)) (q (w 0xaa4185842c9bbb 0x3786176869e9bbf 0x1c326f1c74715f1 0x33de219843519ee) (w 0x1772264c4c90ab1 0xedc5c44de5843e 0xcb429086d09713 0x37a609184309bcf))) (q (q (w 0x1f926f5c4cb0991 0x4b40ba47e596ba 0x37be561873e9bdb 0x224a6f4c1331bd1) (w 0x13dc3704df18146 0x25c2184df38dd2 0x170c2f54df58116 0x37e609981769bef)) (q (w 0x37d44c24dfb8132 0x4844a94dfd870a 0x26144d08df51bff 0x125a700c38b0702) (w 0x170c4934e038a86 0x98c61b4e0593ba 0x26841c589851c0f 0x17044fd4e098702)))) (q (q (q (w 0x5ac2ae4e0b93b2 0x161c0f68ac882d7 0x10dc21a856102ea 0x48c6fe4e0d93b2) (w 0x308c4d0816b1c1a 0x27520b5c9dd1c16 0x17bc284851f092e 0x37f60f682331172)) (q (w 0x48c09981590861 0x37f4706c17b02f2 0x15a4540883702d6 0x277470489bb1c16) (w 0x5ae4ec8437086a 0x190c4f788bb13a9 0x21f438689e50c7a 0x54c2b684311502))) (q (q (w 0x10dc21a814102b2 0x26ec1c08dc89177 0x22ec0bc8177046e 0x380445dc16b13b2) (w 0x37f66fa8dc29b93 0x26ec11b81750246 0x372645d816b1b92 0x22ec6e481531bf9)) (q (w 0x48c614416b82d6 0x56404681789177 0x37f661189a09b93 0x5ae4f9816b0e06) (w 0x37f25afcb5f1aad 0x5ac32f8985070a 0x148445c4e0993e6 0x27745c582351aae)))))))) (q (q (q (q (q (q (q (w 0x1c0c3868cbd110e 0x4d46fa89a102f2 0x199c4ea855d0246 0x199e4f986330d7a) (w 0x8d410d8e050ad1 0x21f40bc88b91502 0x33dc386806f00fe 0x10d461189a10e06)) (q (w 0x27bc32e8985086e 0x27540b586330cce 0x199e4ec89f31c12 0x268465ec133194d) (w 0x2a0443e870d0e06 0x5640a9856d0862 0x10d44ec86670282 0x27cc0b58633086e))) (q (q (w 0x199e17f86b482d7 0x27ea6abc2750c5d 0x10dc21a8a8116ee 0x279431b8c771beb) (w 0x27844f98e058e02 0x340c3864e0982d6 0x382670489d89c17 0x150c707c0a3092d)) (q (w 0x19444f789d5130a 0x5ac4f086490c9e 0x38464f98e0913ba 0x38244ee80a31b85) (w 0x8dc1c089ba9b87 0x27cc70489dd1c27 0x385e0378e0c9c2b 0x275270cc38113e5)))) (q (q (q (w 0x38340378dc319ee 0x384470c89bb046e 0x27cc3808e0913ba 0x33da708c16b13c2) (w 0x27cc3808e151c2e 0x3844319816b13c2 0x370c7098e0c82d7 0x370e4f98e0913ba)) (q (w 0x5ae6e1816b13a9 0x37f26e1c5a70ab1 0x2a8c4fb416b82d6 0x32844ec85871a8e) (w 0x26ec49383f1156e 0x5d411b821f13f6 0xdb402283a711c2 0x5ac4a88135186e))) (q (q (w 0xe402181769a8f 0x38043c189a08087 0x37f64f987838702 0x33de0bc806f19ed) (w 0x27647028d4713b9 0x26ec70c89a113e6 0x5e40458de89a8f 0x2762700c23702ea)) (q (w 0x3804702c9dd1c0a 0x8dc7024e0193e6 0x373c6f44e059a8e 0x38140ba817919ee) (w 0x26144f986510e0a 0xdb24c2cd471c02 0x2a042b44d4795b6 0x26146fe89e09b9f))))) (q (q (q (q (w 0x164c28f8b5e9bd3 0x8cc4ee89051172 0x33dc0f682370452 0x1bfc0b5844d13aa) (w 0x26ec4c289e113e6 0x190c4f248b99bd2 0x27544f988b916bf 0x5ac4c289e1089a)) (q (w 0x30dc3808bf49173 0xe043c189a113c2 0x17ca21cc4390866 0x10e44f08a790e02) (w 0x4d43bb44398f06 0x8dc3a38d888f07 0x2ddc2e789dd124e 0x27a44a884350ad2))) (q (q (w 0x21f454089d9086e 0x1e0c4d087030e1a 0x22e44fb84391376 0x32fa21cc9f313f6) (w 0x27cc4f28b5f0c6e 0x15b221cc43902d6 0x10d4380864f1842 0x27844ec8141086e)) (q (w 0x238422789d508aa 0x27cc0b589510872 0x10e62c3873282d7 0x5da45cc0a302f1) (w 0x6441d249519be2 0x279604a848e930b 0x2b724fbc26306d5 0x17c2384add866a)))) (q (q (q (w 0x2d7e246849709fa 0x2fd626085750935 0x9da1f0c3e11205 0x3086315862f05fe) (w 0x1c0433c87d50c1d 0x12040b185ee8fab 0x32fe3878ac082c7 0x33de10981ff1159)) (q (w 0x21026c4c3cf0e65 0x23bc0098019003a 0x37c6094810c9bd3 0xb1a5ebc10717ad) (w 0x10142018b6d1b56 0x14ac29b80189b57 0x190c3298a469bfb 0xbac1cf82c69c03))) (q (q (w 0x362702c7310e5a 0x1ff41bd806102ae 0x1c3c1df8b469c13 0x147c0fe85ee968f) (w 0x38460988b2e9c1b 0x2582566c5a51599 0x191431b894112a6 0x29bc562856e9c27)) (q (w 0xee45c14e1588be 0x171c2f54e178b26 0x91422f862e9c33 0x30c4a04e1b8492) (w 0x364e6c986129c3b 0x259470fc6a50c59 0x364a711c9711c43 0x25826c9c2490486)))))) (q (q (q (q (q (w 0x21fc53c8d931876 0x25d437f86330e1a 0xdb41d388529877 0x19747114d93826a) (w 0x924122838f1282 0x388e43e8b270c66 0x1abc3b3855308d1 0x1fb44b2862d0c5e)) (q (w 0x184c34284450fde 0x1bf45938961196e 0x21fc43e8e2314f2 0x240028247048a) (w 0x25a44a682490486 0x11cc38786ff0c66 0x25d437f86330e1a 0x276a004cc3b11aa))) (q (q (w 0x386c4ac4469827a 0x21f459389650fdb 0x18cc00489550e1a 0x2522004c9750dfe) (w 0x244be4c3b871a 0x388e1c589488013 0x19ec287850719ad 0x32dc3098c4f0bde)) (q (w 0x171c53c883f1ac6 0x1c3448e887f110e 0x235440582051106 0x2c543c1812911f6) (w 0x25341248243000a 0x2ea43bb863312d2 0x98c4b0870107aa 0x244bc8cdd12fa)))) (q (q (q (w 0x1d145ac400592ea 0x974151800512e2 0x25ac12083d519ba 0x1fb2002c00912f2) (w 0x1c04386887d164e 0x19844b0895512ca 0x1fb64ba86330cba 0x18cc12482451c41)) (q (w 0xe3446a496992e2 0x221442a896899af 0x25d4319897d0e1a 0x30dc66b47ed8fda) (w 0x1fb4380896104c6 0x16002894912ea 0x25e44ba87831c45 0x235400289410012))) (q (q (w 0x25d40028941071e 0x9741518b58800b 0x1d1c1ea896b0482 0x25e466e800512ba) (w 0x144ae8e1d0012 0x1fb6681862c8013 0x202a4b4c13113b5 0x5da5acc15902a6)) (q (w 0x25a45ac836f054a 0x144ae80c31282 0x25244ba838d11aa 0xe3446a81350012) (w 0x164ba80091292 0x2c9c70d895112a9 0x2594709895910fa 0x1c344ba813512a6))))) (q (q (q (q (w 0x254c70989610e02 0x264b28975026a 0x26004896916b1 0x340e13080350555) (w 0x25c435287ed0e19 0x25243808637069e 0xab4131838d12c2 0x340c405805b0556)) (q (w 0x924122810706f2 0x23544b2897d000a 0x17ba3f6c9750012 0x22bc4ae85c1041e) (w 0x1b8c28485470a86 0x1a8c3528971069e 0x386c316867712aa 0x29e4593883f196e))) (q (q (w 0x1c3443f887d110e 0x18dc3808249048a 0x25d4131880b92c2 0x25f400488d5000a) (w 0x2c5a681c96512b2 0xdac5d18e1d87fa 0x1fb44b582411a06 0x2446a89751876)) (q (w 0x25d40048cd68fdb 0x2594405897c9877 0x254c61d894912b2 0x25d400488d50fda) (w 0x313462e4005800a 0xe9c4be877712f2 0x25d44b28e1306da 0x25241c788d5026a)))) (q (q (q (w 0x25d400289410716 0x262bd856a800b 0x386a2bdc5a70e59 0x1a7439747ed9c16) (w 0x874215480b8b56 0x19dc1d387329877 0x335e25e847a989b 0x3032681cd170c59)) (q (w 0x387a68bc70f0b82 0x1ce2122c249048a 0x2b6a709c70f0b82 0x4d45f24e1b8b26) (w 0xf144fb4e1f846e 0xd9c1df88fa9c43 0x90c123810f025e 0x91e00289450e0e))) (q (q (w 0x388e5a88b5902e9 0x91c5438b4d0ab5 0x1f0c00289450e0e 0x389e32189649c4b) (w 0x38a60ac808b02e1 0x5ea3f6c6430fd9 0xe45ac4e2b812e 0x8a42ae8dc102f6)) (q (w 0xecc1df894911f6 0x25143e182471c4a 0xe1c4ba4b59800a 0x2d6446a8005128a) (w 0x37060fc8df696b3 0x2d665ac870f12f9 0xffc4be879d1239 0x366c47d4df787d6))))))) (q (q (q (q (q (q (w 0x874114895d123a 0x38960028945046e 0x4bc7118e2712a9 0x144a2838711aa) (w 0x91c6de88ae9c47 0x24743b5820902ae 0x164c6cd88991706 0x170471188fb168e)) (q (w 0x109c3a483a712ba 0x1c1c3878e25085a 0x25041a7838711aa 0x25141c08949070a) (w 0x25246fb897d000a 0x227c00289450702 0x1c1c386424796b2 0x2d6443f8005128a))) (q (q (w 0x133430e4247848e 0x25c431e8964915f 0x251438382470e1a 0x25d45ac887f000a) (w 0x8a45c08adc848f 0xf6c4b582411686 0xe141c089411292 0x1a725acc005128a)) (q (w 0x10b25c0c4db05da 0x6440864df78466 0xcde19b8c0a9c47 0x253a605c4f50c0d) (w 0x132427a854f10b2 0x17e46eb86071b1a 0x169c4b58241046e 0x363625a85988993)))) (q (q (q (w 0x64712c5a10ab1 0x124c24b84f308e2 0x2554051844d0cbe 0x91c4bc896b0fda) (w 0x23541c289410e06 0x144a28975070e 0x1fb463789549283 0x91c4bc89651282)) (q (w 0x144a289750e06 0x13263a384c88fdb 0x2c9c4b2824512f9 0x2584324870d10fa) (w 0x144a287030fda 0x162c666424592ea 0x184c66a85eb097a 0x29e4593883f196e))) (q (q (w 0x1c3443f887d110e 0x25842e189650c6e 0x87447d87ed123a 0x1d144fc8b5903da) (w 0x13244ae824512e2 0xe041c3894911aa 0x91c4bc89750e06 0x924121896b0482)) (q (w 0x144a2894d0562 0x1ba427b86ba800b 0x16ac64342418dc2 0x1600289588487) (w 0x3032122c4d70d3d 0x10741bd42478eea 0x5ac46f424982f2 0xac626d8de082d7))))) (q (q (q (q (w 0x31fa264c6371955 0x19ac5fa44db8c6e 0x21de2d088768fdb 0x345246ac6351931) (w 0x1c1467548df8036 0x24763838b4691f7 0x2d124a0c4b516c9 0x19646c749458dde)) (q (w 0x25364f18ae89293 0x17e24aac3351bbd 0x19243ea45f98e8e 0x25663828ba08fab) (w 0xf0a4aec2cb19dd 0x1bfc6ae43c38b9a 0x21e62e0887892c3 0x17662ec84a70bb5))) (q (q (w 0x25722edc38b01cd 0x1c1c3b4495d8e0a 0xf0e28683c28ed3 0x143632286511469) (w 0x25964cc80a11195 0x25ae4cc808f161d 0x184a4b8c25d19b9 0x25d630482550e12)) (q (w 0x368a4bcc5b31609 0x2e040e14287850e 0x201c3f8844492fb 0x1a5c1a586e895d3) (w 0x2d163518b94960b 0x15b25a3c5450c0d 0x2d6622f85550286 0x2d96022861908ad)))) (q (q (q (w 0x18245c0c45f0c55 0x2e2c5f8847a972b 0x1e0c4744ba1910e 0x28e46794bf5871e) (w 0x1a5c1ef8734990f 0x32ae02582769933 0xaaa65bc1430ad5 0x2672675c08b04fa)) (q (w 0x35942f84cef8ca2 0x117c2b64cf38e1a 0x110433d860e9a2b 0x66a6aec6f70dde) (w 0x66e0f481eb042a 0x30da0f5c1311b29 0x5ea6b3c1351ace 0x147c6794d8f846e))) (q (q (w 0x368e2c98c5c9b2b 0x12ac21d85b70abd 0x7d46b14ddf893e 0x171c2e18a229bc3) (w 0x24b42e0893e9c4f 0x21ec5254e279c4e 0x92c09a8dde9c5b 0x33e667c870c9c5f)) (q (w 0x31a55fcabf0add 0x5640bb4b7596ea 0x38ba718c1350116 0xf4c1ea84691b96) (w 0x107c150817a9b97 0x372c0518d249c5f 0x4d47178263055a 0x2e4c2388b0a9b97)))))) (q (q (q (q (w 0x12b425382c7061e 0x108c6ef8d251a02 0x92c23483d5078a 0xa6414a825d04c6) (w 0x19c0bd82331676 0x4d461b829702ee 0x2aaa187c13506da 0x54c6ef4b0b8cf2)) (q (w 0x372c15281771c62 0xc3c62583d507a6 0x4d42348c370496 0x22b410488f8854b) (w 0x7d40fe88aa861f 0x147c505430f861e 0x744384b3b8a46 0x340646380190026))) (q (q (w 0x1b42605cc0b0c05 0x732179c2f305fe 0x2b0c60641cd8de6 0x377e1db871e9b97) (w 0x38be09489531a49 0x2bca60acc150e7d 0x184c30884bd0cfa 0x113c4f24e31800a)) (q (w 0x1c542e4873893cb 0x78e11181e29c67 0x38d60a285cf0011 0x38de0a285cb0ad5) (w 0x142e485cd15e5 0x253c34d872c9c73 0x17bc25a85ea9c77 0x31600280c49c7b)))) (q (q (q (w 0x3232608c0051821 0x1459e4c8d800a 0x268e00289a2967b 0x2a3a9c0050ea5) (w 0x143ab400b800a 0x1d8e00287628eaf 0x1d7a3acc0050eb1 0x143da475f800a)) (q (w 0x27c600289f08f6b 0x1eca3dbc0050f6d 0x143ae47b3800a 0xad600282b48ebb) (w 0x2bca230c00508c1 0x143fa4af3800a 0x36b60028dac8feb 0x287a002c0050511))) (q (q (w 0x149c359828994d6 0x2bcc40b885f0646 0x38f436184e50efa 0xbe40b5866d0bde) (w 0x205e13e82ac8d87 0x369c5244e3f8116 0x1f8c36184109b4f 0x1f143e18a81107e)) (w 0x1cfc53a81ff0f82 0x171c39e87171656 0x6c387e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,465523892125557326400555437718122614956036),(4,115465033918161135642271766),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,126033025614159698469126149),(25,515044718053547161499015979150),(29,66800826099900788803485832),(30,564567155771003225575670390932),(33,108312164221061),(42,13208337187768711176199),(95,108313439240333),(97,1843241),(98,389300641935207681905832873525591345864708),(99,14020088513050473963580),(113,633896030576466281221019943071),(115,1376296),(116,14093884498192089227295),(130,129660319644891343849947155),(177,58492684702407144246499531251719020567),(181,548888),(203,8043649699386536173714),(205,4503234731298638596562915014361230),(210,5801001907481576369783034735730710),(221,14966907014),(228,106114013454486),(230,14093884491595489370191),(241,68010268423848631332905102),(245,815239503753126021),(288,9445818463007429492910),(289,9445872500153832145056),(290,1135039063399309484),(291,13245334269153927553118),(292,9482495739884526026888),(301,10773348923201055662084),(307,99517413433477),(310,810742502202318980),(311,1026915284316102788),(312,1026919682362613892),(313,1026919682631049348),(315,1324083581899038726),(320,95668787273862),(323,109962438058089),(324,12618113435003775500361),(326,314474552120375782775898505247),(328,3449191),(338,1008912431551160473),(344,138554573168781),(346,1769972931565568044),(364,130870204740245898366582796),(369,3547423),(377,13577312602188096593959),(379,86441664311034065799340054),(391,711654512695975969),(403,12148039833),(408,68629144009654251201440942259461283910),(411,62870599741582824055120008),(420,8892384591956164354210),(427,8855301951524280041616),(434,107598678099293235598630948),(461,1270082716897075218),(462,126035017979635242799349786),(481,15237582624165011775561),(485,8633927506343123763357),(487,9335106447525364908189),(494,125906229502109),(496,9334917296341484306460),(497,38387896215219308503482400),(523,9445872504553489531077),(536,80273342496835),(540,139104060145757),(541,887298196832829572),(542,896305396087570564),(546,1459208065542299652),(547,1459221259950268420),(555,1026932878649892996),(560,983027757818548728225922727940),(564,12148088965),(565,12027736546106405347334),(567,12654934849062871531528),(568,13826056326),(574,1720444885033402430),(580,12080840745),(588,12654961887705280823366),(589,15053020595190753755202),(591,923326993851793540),(594,932334193106534532),(597,986377388634980484),(599,119860593524899),(607,309520072249205632218578780192),(611,129661279064764051601522700),(612,13208413748962578186278),(616,1679508),(617,127558718431396),(618,887303695062114436),(620,8154397739816322244744),(621,13208413752811003355174),(629,272378244514564324466885181462),(632,107599010140684363347304516),(640,10200981545),(643,11990861078954968186946),(646,125352446599209),(651,126035128835749417312296977),(653,14130714927699797540944),(697,139103321890969),(701,140754468831457),(702,126941712488478997090025498),(703,77379886544987041975279776),(748,15034212510),(749,11275280449),(761,228706539700328),(762,1139534415749677217),(763,12655038458795221901406),(764,9335106467317849276561),(765,1693419988130259017),(766,869298644079460476),(778,77380144839928223009882272),(819,13503584177088541343783),(824,210015244607582),(837,13429734148748914294828),(838,13429788193594314162220),(846,1080994217999302828),(847,1135039063399170220),(848,1135037413527748780),(857,13503521126143398363182),(858,13503584177088541343790),(860,16108085454),(861,16040706222),(863,1802309),(865,7748645553927038895184806248964120),(866,29319919527921814218211350),(894,15385134060406556999730),(901,14905527723889661870132),(937,1751936540138848260),(938,869298093987987615),(939,1769950938648330244),(940,1787965337157812228),(941,4612122917624860639254),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(945,1842008532686258180),(946,3514711),(947,14352044320389790793794),(948,38388006895683748747452445),(949,3547445),(950,15237560107816880586802),(952,3252489),(953,3318031),(954,3137895),(955,139101174407316),(956,3481873),(957,3547409),(958,14499618272979467206722),(959,3252501),(960,14757530380152145592326),(961,139101174407321),(962,3350807),(966,3547417),(969,2892061),(970,105565935476894),(971,3547421),(972,3383583),(974,14093884498192089202719),(975,3252517),(976,3186983),(978,3252519),(979,3285287),(981,3350823),(983,14794766178158820032578),(984,14942340130748496445506),(985,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(988,1080962875139153972),(993,3416373),(995,138549069316191),(998,3252537),(999,3350841),(1000,126035018123768025208995866),(1001,113260906135695),(1002,4612231016111485501508),(1007,129202415255684),(1010,2695489),(1013,3547457),(1014,15053034108739421585474),(1016,3252549),(1017,2990405),(1018,2804229396311583113222),(1019,3219805),(1020,3252551),(1022,113260906021007),(1023,3481929),(1024,16040648878),(1025,129661795582611912733114394),(1026,3219821),(1027,14610298737421724516418),(1028,3318097),(1029,633901773527669425849167741100),(1030,80273342496875),(1031,756685010740740136),(1032,1026900988382969956),(1033,900800198816596040),(1034,12433582936723997425730),(1035,1044931881915711623),(1036,864771401797632064),(1037,1013416029299327124),(1039,83570937307177),(1041,103366241001619),(1043,1134987379439861884),(1044,80273342496894),(1045,1080944183911415920),(1047,80273342496854),(1050,80273342496870),(1055,3514721),(1056,684627416702812184),(1059,1053947328648847525),(1060,3449189),(1061,36574286156397526311796772),(1063,9482639885309171630216),(1065,59242825969388527861694524),(1066,3481959),(1068,15369732297),(1069,1008886589873487968),(1070,13208337187768711651407),(1073,810728206269186100),(1079,3481969),(1080,657604719426961424),(1082,111225640025578959729721392),(1083,1153060609002791112),(1084,314466089639706037113791438870),(1085,36574286151890077655572502),(1088,3088753),(1089,106114214781063),(1093,864775251229179968),(1094,1085493419378811016),(1096,13023964333070359429180),(1097,1026920232118288521),(1101,84122774044798),(1102,119860593524856),(1111,1044961021658767556),(1112,126034796825896133218549796),(1113,124825649627337670324174870),(1116,905316444572688534),(1117,125907571515539),(1130,13208440776058035019846),(1135,110513066672275),(1136,887298197302730884),(1149,14020088513049668231213),(1155,84122774044792),(1166,14020097521897922011165),(1172,711649014467035166),(1184,37783433336941040001228877),(1186,4612231011163079073852),(1188,92367097765961),(1190,1135032458544029763),(1191,9445872508401713119436),(1192,8412620620652728205460),(1193,125906229469332),(1194,77379812613877415105822880),(1196,940942028867007175288410374204),(1198,114861087508177387602190381),(1200,37783396443450693290524704),(1202,905298849701363728),(1204,99517144965253),(1205,7416248718502241697832),(1207,1693419988130340937),(1208,1139516820744937641),(1210,107598235332395619655786537),(1212,140754468380829),(1214,594282856124500891624589729940),(1218,855787295844065427),(1219,8892344063958369771656),(1225,314470925933311835585707712529),(1233,3969690553638714945877731433676775144420655140),(1246,900818887359651892),(1259,70125113858433385780805764),(1261,99517144924293),(1263,131949516365925),(1265,138553766912117),(1266,936859236700397701),(1267,125356406153333),(1269,8412616116501197168692),(1270,9298185943824139755625),(1272,3189150858733424164177580376726053472253952017),(1274,7674552683927042113669),(1275,125906699329705),(1276,9335137997463043195040),(1278,810732055700734004),(1323,1711506404651393084),(1333,12618036868861838114889),(1334,12618036870511105556559),(1335,13208332683068834390054),(1336,846776247090651269),(1337,1720444885033271358),(1338,1720444882952806462),(1339,103367843513964111937658905),(1340,3416421),(1341,2353039321721917269672125079879748),(1342,12618009843414641926169),(1343,106115020071060),(1344,3383639),(1345,2810185),(1346,255044061059611549399232200712),(1347,3416445),(1348,3121505),(1349,309521886338974382107604516896),(1350,37783433323428041827393568),(1351,58337681405923517195878537),(1352,14093884496544566927422),(1353,77379886400860856299815057),(1354,544759509646406076895413289100),(1355,21103583736698346516996984514950627336),(1356,8302039248048467902494),(1357,1540282755446104086),(1358,96718751334932020552007711),(1359,3383679),(1360,3137917),(1361,314474553190408551085338230815),(1362,13490094213),(1363,13490364549),(1364,3121521),(1365,2576175539736601708340871393149008),(1366,1013397337601654920),(1367,8633945526239057166495),(1368,869282149525799048),(1369,13208364209916567396422),(1370,3137913),(1371,14765432985),(1372,725145517147291678),(1373,2271904730338006202848682145497134),(1374,869283249036984350),(1375,1589822351347335190),(1376,38387896273767753061204000),(1377,1724931989905735712),(1378,2941271),(1379,1062975419631304873),(1380,29319919527919614859722784),(1381,9445818439365111021737),(1382,15101173961),(1383,6863004042621361627236),(1384,2576145825245948775514051426254880),(1385,8412724170455587283040),(1386,7121168378863580069916),(1387,38388006967746293205008422),(1388,57429843203460139597349006),(1389,84122639171612),(1390,8633945523490613698722),(1391,120960038019220),(1392,9445818439364976648352),(1393,9445818456959310438560),(1394,130870499888153826834022420),(1395,900804048113434676),(1396,262470492037476336092465086468),(1397,84122639728692),(1398,84122639777844),(1399,1080948033208582196),(1400,86871620378757),(1401,262470492037476332793191841836),(1402,12617949331),(1403,9335106449725394895010),(1404,1153060607593291957),(1405,8560185559446818193543),(1406,115465033918152339079348286),(1407,104464947265671),(1408,1153060604975915181),(1409,7305671843998910709895),(1410,77380587593332631719485585),(1411,5866771764703841648776),(1412,16979828889),(1413,2576175539736601690325922993635408),(1414,76171182140357687318487176),(1415,80273342496888),(1416,120959433678995),(1417,139100368904340),(1418,16980025501),(1419,104465350074518),(1420,1026924081684324520),(1421,725163659089330240),(1422,1153060609002873020),(1423,127554691555464),(1424,1153060605445120093),(1425,3449209),(1426,7464483874264993413778714647134256),(1427,3383655),(1428,1153045214430232671),(1429,1720444883154198590),(1430,1153045213624926301),(1431,12148121748),(1432,314474553079809160784839688240),(1433,37783433305411991298629661),(1434,9445818439365110866080),(1435,77380587593332631719485609),(1436,115465033918152339079282710),(1437,1080973868241920017),(1438,314470321470415540720478142508),(1439,8892235973167320187016),(1440,12987070831177568092189),(1441,9445872482559699689625),(1442,9445818460804647608401),(1443,9445746396615218036881),(1444,106389051217826614903808017),(1445,905311496300576913),(1446,14020520860264573075516),(1447,97318054715526),(1448,905311496569036933),(1449,123160269275291),(1450,127558718398628),(1451,3449175),(1452,12618036865012607426579),(1453,1724930340168548422),(1454,3449161),(1455,1076487868250661060),(1456,257520848017045989606123896840),(1457,257520848090832965900962103304),(1458,1049450876786745509),(1459,125906699329709),(1460,76171182126846890114384068),(1461,1153027619291521184),(1462,9335106447525834768546),(1463,13154549853),(1464,309521886338924839761984585760),(1465,1802373),(1466,63145550647122476797166260155119534116),(1467,12618144956902162448454),(1468,8560081976655388745861),(1469,7047444454062500708488),(1470,14020097521899197399100),(1471,309520072655047512638869700640),(1472,108202919607636519910301769),(1473,309521886338924840862301519904),(1474,5192920853161189796119410466488524),(1475,1544788004811014176),(1476,114852565098911132782436397),(1477,3514697),(1478,77379886400854259230040221),(1479,12987016787982039646225),(1480,42540184515162581868990440970974199952),(1481,5192920853161189796119410466226348),(1482,108202919607636520111628361),(1483,67102393593621030745907350),(1484,114852565098911131373248581),(1485,127558718095429),(1486,99136086640987943144570948),(1487,14020088509751603462227),(1488,113949375732661156743553094),(1489,8633945525140149616802),(1490,3023201),(1491,999920078253449373),(1492,12617949317),(1493,2576145825245690521095919175467039),(1494,66497856775238581375606917),(1495,864776896871931929),(1496,1720444882952634419),(1497,12986944728738600034329),(1498,58337681405923517195919520),(1499,7121298999746992791697),(1500,38386973855493775927328800),(1501,1212509),(1502,127558718095493),(1503,1080989263015518249),(1504,66497856775239681491239059),(1505,62870636653085369849487502),(1506,29319919505397767626555414),(1507,72845455256526777146785932),(1508,92365487071272),(1509,716158662482231443),(1510,87421711728787),(1511,39881383643390443131807643919503704200),(1512,5192923326925279062997258722361504),(1513,8633945525139679756445),(1514,72845455238512379174199438),(1515,8191075032088595030158),(1516,2535603292888472296343974051045405),(1517,126035128867289459990429732),(1518,114852565098911132782731356),(1519,114852565098911132782338093),(1520,12986944728738600427593),(1521,99136086640987943144554504),(1522,905316444572688532),(1523,96718234826099057001496593),(1524,7084252354570109820981),(1525,1540298698834763846),(1526,9298023809293577584788),(1527,314474553079800153585719427120),(1528,14765162565),(1529,14093884496542821785631),(1530,76472970675217148861513769),(1531,9445872508401712857269),(1532,13208364209916567248966),(1533,15200585535083281694728),(1534,633896029395861152452834492561),(1535,8633945523490613641361),(1536,99136086640974748803276808),(1537,4686036011203080994878),(1538,999895335282401430),(1539,869298093987987519),(1540,6641539505101927538740),(1541,1153045214430617760),(1542,14093884496544566927454),(1543,123314603042287727034376258),(1544,2150128559605231334346751075393563),(1545,111225861386506744800010288),(1546,314470926191642825358326612016),(1547,13171538285660035973180),(1548,1153027619224289430),(1549,111225344864159682825683021),(1550,314474553079809160784370073648),(1551,9445746381770938777757),(1552,886453928013460644046087454726),(1553,13154820249),(1554,99516540985477),(1555,1657386792460812336),(1556,15369576596),(1557,99516540985494),(1558,7261949420530040974526888299511846),(1559,869296994543140880),(1560,77379886400854259230048413),(1561,77380144839928221734797469),(1562,13208422760010325221446),(1563,12148048025),(1564,9445872500153832251552),(1565,9445602264933595340953),(1566,38388006895683750760792096),(1567,2109625643747786017824911181217800),(1568,125351909728297),(1569,77380144848956865694474416),(1570,87971199107205),(1571,14056855885013754445856),(1572,1540298698834763798),(1573,12617949337),(1574,139102985756733),(1575,12987079838376621506589),(1576,106115690905630),(1577,9445602264932722991264),(1578,59545574077252983581696132),(1579,1026918033095172228),(1580,8781442908838572581009),(1581,77380144839928223479644320),(1582,4686036011203080978492),(1583,3088727),(1584,108203546837467972772864038),(1585,7674777890300112208007),(1586,14765432989),(1587,210564597842024),(1588,36574286156393677283016726),(1589,12987016787982039638033),(1590,29319845718422569682706454),(1591,16980222153),(1592,9445818456959444811977),(1593,855787295844065437),(1594,107601666485341776270606372),(1595,226507516444776),(1596,1153060608667295932),(1597,981897982156210240),(1598,103366240952467),(1599,13208364209916567396390),(1600,120959769223301),(1601,66497856896837421320347796),(1602,515043811359123902082040602744),(1603,1026940575633997924),(1604,11141300287),(1605,1067447680156934276),(1606,3166850113202627131669033295454382120826470417),(1607,99135754491495030840434705),(1608,125907571744921),(1609,1153027620096704575),(1610,1720444884831576111),(1611,10066845735),(1612,9445872508950931742893),(1613,108202919607636519171989542),(1614,67102393539577835217404049),(1615,435807185773826451725500874887),(1616,16980385940),(1617,314474553190408551085539557407),(1618,9298023808193663434908),(1619,125906229297285),(1620,29319919527919614859411478),(1621,1324083581899038729),(1622,1153060609002537133),(1623,14093884496543291498527),(1624,87971199090823),(1625,38388006850641155605127190),(1626,9445872497403912102053),(1627,12617996332616565071891),(1628,3137817),(1629,115758115495227372037423126),(1630,125906229338245),(1631,38388006954232195318513696),(1632,14020097521898996146236),(1633,117268165960611931365933084),(1634,1031427680908943508),(1635,76171182081789450612244640),(1636,14020088509750529450013),(1637,1720444882952527919),(1638,307042983687519092713074475052),(1639,2271892346101135253292025345753104),(1640,13134604256868827963428),(1641,13208337187768912715823),(1642,886471457437845056170932953120),(1643,99135939067026007887781958),(1644,107598678076773038438522948),(1645,980480551227314684194674253890),(1646,139101174407332),(1647,1720444882952659003),(1648,1157494381789184064),(1649,881448370657337264750505599044),(1650,72846562344937562421198993),(1651,99135754491495030974652441),(1652,115465402853049207104331808),(1653,1044928033289609351),(1654,108312969494662),(1655,756674014751826021),(1656,9445872501801958678696),(1657,36574286156395326885986336),(1658,9297974246605583335548),(1659,711647912471830561),(1660,36574286156385979761983496),(1661,8227819882754733834302),(1662,14610325770565971460142),(1663,1720444884026376251),(1664,981897982155816976),(1665,314470019275912684102266372134),(1666,72845418376549428609794188),(1667,72845418376549429549342860),(1668,2271899778577775274351287710793772),(1669,15053047628335000698926),(1670,9445818460806795624557),(1671,119860593524822),(1672,1153027620096835759),(1673,1153027620096835743),(1674,12618036865013211799574),(1675,115457101809203891151839319),(1676,99135754586070623149162501),(1677,12953493661),(1678,1139532216391024760),(1679,1153027620096835647),(1680,1085487370991116408),(1681,125357748551812),(1682,125357748822163),(1683,1134993975838253151),(1684,314474553190431072933779046432),(1685,314474553190431071832119705631),(1686,70730573144651400432124101),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1689,90719642599558),(1690,111225787599528250737033264),(1691,12617949347),(1692,99515802632220),(1693,106115020120092),(1694,72845455265533976401526924),(1695,13614134027244725207072),(1696,14020088509751603462235),(1697,8560226109437932347527),(1698,13154820243),(1699,846776246016049180),(1700,711638567697113118),(1701,1720444885033402462),(1702,72845455265533977341075596),(1703,1053941830285279389),(1704,107599010100150317097787465),(1705,12027664488512367419431),(1706,14462814868921438027822),(1707,13208620915095327490118),(1708,7674638256168252850309),(1709,231455318769768),(1710,107598567378292547061915721),(1711,2535541389237231520466240081747990),(1712,12986944728737324933137),(1713,36574286196927723666481184),(1714,3088737),(1715,1026920232118329476),(1716,2535588431865492539136796390588438),(1717,309521886338974382107604000793),(1718,139100368904345),(1719,1139543212715417820),(1720,67103094659984316997820566),(1721,12752044055),(1722,12751003671),(1723,905316444102901908),(1724,1153060609002873052),(1725,87971198992517),(1726,110511657263237),(1727,9445746389468392456351),(1728,7708226811039982178460666096820289),(1729,309521583664748079433361129501),(1730,87971199107219),(1731,905323041642455173),(1732,76473266007791356970549405),(1733,36574286156395327020204064),(1734,12839492372788973019164),(1735,1013416029299310728),(1736,14020520895449146540148),(1737,59244043571592082783936616),(1738,299616552193190517849530302481),(1739,8855464068462723014696),(1740,93092785762510957579747364),(1741,4686035998005518393373),(1742,104465349918855),(1743,1026920232118288516),(1744,720663361822457991),(1745,38388007003775639711350813),(1746,14093884491596093440062),(1747,115457101786685892612071455),(1748,896311993962717318),(1749,626468390488449557598181802143),(1750,4605276765716465124106420426129301742576713772),(1751,38388007003775089754431561),(1752,1153060607593291933),(1753,5903665252851260727429),(1754,125908846542981),(1755,139104060145821),(1756,9445818464107209556049),(1757,12618036868861838041110),(1758,6235715653377287422097),(1759,12751912999),(1760,12986944727638752878617),(1761,16980385988),(1762,1139543212447015076),(1763,129757943210185),(1764,110511657263239),(1765,314473646385412920766806753312),(1766,12987016787982039588881),(1767,1860038328989663302),(1768,1585355586030780508),(1769,1585388575674605662),(1770,12986944728738600050713),(1771,9335065933273747693721),(1772,77380144848956864553558185),(1773,125908846977172),(1774,1031445274437263513),(1775,114852565098911131373150253),(1776,299616552525231912275813851165),(1777,1139534415548391605),(1778,8302039255746795020441),(1779,111225344864159680946511889),(1780,981897982155882520),(1781,1712333),(1782,815239504021627030),(1783,38387453493361538668937248),(1784,99516138307731),(1785,9445818463007429746864),(1786,227055661408323),(1787,9445602264932789985425),(1788,84122706968709),(1789,110511187476613),(1790,8634089656273023344775),(1791,1031423831812808851),(1792,131949516365897),(1793,8892375602350102446216),(1794,77380587561800836117282978),(1795,125906229469337),(1796,927845987111796879),(1797,197370458308712),(1798,12986944728737324982289),(1799,8560226109437798326425),(1800,99517413400709),(1801,14093884498193632993367),(1802,31133566520765789206003734),(1803,309521886338924840860489351197),(1804,12987079838376688615455),(1805,5645374791625588056116),(1806,106114617516182),(1807,8301940162809419866265),(1808,1031430430090764457),(1809,842260551560233107),(1810,16980336836),(1811,10603995231),(1812,761196308224704647),(1813,761196308224704645),(1814,623959260964874247130946543638),(1815,109963310866579),(1816,32519705027659348935003224510071125509804759826468),(1817,1720444884026613847),(1818,115465033918161135172050969),(1819,12617982821817683009561),(1820,2576128491667288936085707345477676),(1821,9445872508401176117421),(1822,1585320401457225760),(1823,1044931881915850887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724843,get4 s2724843 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724843 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1657984410c1d 0x2922720c2571679 0x13042f64ad195a2 0x2bcc22085130c1e) (w 0x28f435786b104ae 0x198432e8a49141a 0x29e441f8ad114be 0x19b420887e30fd2)) (q (w 0x171c70647e38c66 0x20dc540828895a3 0x2b465248a0d15a2 0x29d452f83330cc2) (w 0xbe433682b50f7a 0x171c39e87170e7e 0x1f8c1658da707e2 0x1c5c3788b2b0e7e))) (q (q (w 0x39c361836702d6 0x1bac1c0837f06fa 0x7fc2e38bb10e7a 0x2b4446547e387e2) (w 0xc64157809d0146 0x23cc2e383f114ea 0x130c1698af295a3 0x283428f85ed01d6)) (q (w 0x2c3a075c06f0146 0x8fc169c11f0256 0x124a261c17702f2 0x275c2b88459089e) (w 0x287c2ef84c30282 0x3ac58f8289141a 0x171c0e286af0d62 0x23cc675816b0cda)))) (q (q (q (w 0xaba075c0df049e 0x297c465809d06a2 0x20fc52486a501d6 0x1f9c3f48a810ef2) (w 0x1f8c56884110fc2 0x1b0c1b3824f11e6 0xe041bf837d01ce 0x2ec453a81ff0812)) (q (w 0x1c5c3758b2b0e7e 0x3ae1f885c70e7a 0x28c4658e0d1419 0x1ebc4184289813a) (w 0x1d8a2b8cd8d0987 0x44c0e981d5009e 0x20b46c6811b0346 0x38f4272849b0ece))) (q (q (w 0x19b4089c5eb0bde 0x1fa441f87e10f32 0x1acc535814e8347 0x74c0ea84ef009e) (w 0x1ed40be88670ec2 0x3f4191810d0f6e 0x241c4658a0d05c6 0x2740518843161e)) (q (w 0x7fc14480970116 0x13e17c88f30cda 0x5dc0a0856b143d 0x68c2088da7009e) (w 0x7fc5ab838111e6 0x2cac539873f14ea 0x5ac075810f0e2e 0xfc42e3873d06fe))))) (q (q (q (q (w 0x1e6c41d8112809f 0x7fc1bf816b009e 0x2cac539873f0cda 0x13e07583f10b8e) (w 0x13c075c37d01cd 0x1d7c3d48276809f 0x44e07f805501fb 0x404028c05101f9)) (q (w 0x18a408981d303ae 0x333c1918af281fb 0x44e04e82a68203 0x23320a7c35906cd) (w 0x12520d1ca0f0a3e 0x5da144c8f30146 0x50437d86ef1b32 0x116450f856f16ee))) (q (q (w 0x28c157824f0512 0x141407a428991e6 0x1a3c6c486e30182 0x343438e42f9893a) (w 0x29943a787070e1e 0xbe617c827289df 0x182430984750c5d 0x227c53c87090c72)) (q (w 0x1b8a314c8a10522 0x99434782f90d76 0x13bc3148a3d04be 0x93c13a82791492) (w 0x27415782ad163e 0x383428e88cb14be 0x161c2848289141a 0xd7420485eb0bde)))) (q (q (q (w 0x2a1c3b585c70bbe 0x20fc4508b57113e 0x3ac2088319114a 0xdfc1c088f314aa) (w 0xfc402788a70fd6 0x147452f428983fe 0xbe632f865d141a 0x1ef407e814f0569)) (q (w 0x110c23a83330c56 0x334c3088613059e 0x147c52486090c52 0x1dac17185c70a3a) (w 0xa4444f8a79114e 0x1c243198a531142 0xd9207ec2f9147a 0x19845248a5f0d92))) (q (q (w 0x227c53c80fd141a 0x3f617c8a3d0e12 0xa9c52f827518c1 0x18cc05186611492) (w 0x1c4c0c2839c829f 0x183c40282b50d1a 0x11d43de87bf0eb2 0x334c317833308c6)) (q (w 0x2924153860904ea 0x147c28988cb013a 0x9640a78a0d0a3a 0x3f412783610596) (w 0x29e417c8a3d0e12 0xc644508291113e 0xa242f7863314a6 0xdf4075816b11e6)))))) (q (q (q (q (q (w 0x20fc208838106fe 0x13c45388a50fd6 0x13e0ff85c707e2 0x3f617382db0dc5) (w 0x182435286351a05 0x20c3a9876e829f 0x1ecc3d28276830b 0xb3e2e0873e8513)) (q (w 0x74009801910b5 0x1d8c24d42f99456 0xd861058b408667 0x356a231cbd3183d) (w 0xaa223ac83b0dde 0x39a277c2ad006e 0x20b42cb46298912 0x2dc078468d8ece))) (q (q (w 0x1b2a361c09117fe 0x2a7c355873909c6 0x1d4e442886f10fa 0x1d862df85bb100d) (w 0x1dbe22781330ac1 0x113c2b08035091d 0x1e6609e855e8ef3 0x1e6e2e781450ad5)) (q (w 0x1ef6528834f1329 0x29ca3dfc6730e5d 0xfac1ff8a5d1c4e 0x1c0c386887d153e) (w 0x1f9e1c289948fc7 0x106e209841b0f7d 0xe3c3f4cc4b11dd 0x1fe4235480594aa)))) (q (q (q (w 0x104c625446b900e 0x22c0ac81788827 0x26c420c8385132a 0x54c6c244138826) (w 0x104c3ef84191063 0x5e4083817a8827 0x54c0ac87de919b 0x104e2098a5495a3)) (q (w 0x31125a0c0971af5 0xdde20c841306ee 0x2e42209c5cf1805 0x12a4251867506a6) (w 0x19143de4b918ce6 0xe3c6f447bd8c7a 0x307e1c789949763 0x12a425683771bd2))) (q (q (w 0x1c3c54843778946 0x21f454f8a5d18c3 0xddc1a78a510e1a 0x296437f8a4507d6) (w 0x19cc6e343778836 0x2cc63528b308837 0x295452287bd06ed 0x106c0618b9086ef)) (q (w 0x8246794b91932a 0x346c2fe89150b26 0xe144d882c1100a 0x1cba681ca550a3e) (w 0x340c37f8a590bfa 0xb0417c83851362 0x19cc25684a90946 0xf543974d0d94aa))))) (q (q (q (q (w 0x1bfc3818a591362 0x30c6864d898ce6 0x26545c8865b1412 0x12b425483531a02) (w 0x2e4652a87bd0946 0x1bfc2268d031411 0x1b7417c8a590c3a 0x19cc5c887490e8a)) (q (w 0x12a41a98d01132a 0x29543de84a3095a 0x2e4620d8a088dbb 0x173425b88150a49) (w 0x243688e330b82 0x27a433486a51826 0xe1440289b08a4b 0x19a64ca842114aa))) (q (q (w 0x171c2158221126d 0x1c3c62e8739074e 0xe144d848058d4a 0x340e4ca87bf07aa) (w 0x1ce436885e11009 0x21f44428a9f10de 0x178638786a50c82 0x1c32402c0c31329)) (q (w 0x296440282f90bc2 0x29546c48a5d1a06 0x12b425484a30632 0xb0415e835506ee) (w 0x28e436e8a510c82 0x2bca1aac669132a 0x19cc2bd45e18d02 0x29642fe87be8af7)))) (q (q (q (w 0x2a9c6b346698582 0x2ea420f8c248dbb 0x2ec415e8c3704de 0x12b425484a314aa) (w 0xd564ca83550c16 0xd561aa87e71361 0x2643dfc1331b1d 0xd561aa8a548fcf)) (q (w 0x26c2402c65f0835 0x1cbc2fe8aa7870e 0x2ec652c86730582 0x21cc41f84390be1) (w 0xbe4291820f10ea 0x19cc18c84210e8e 0x12b4254834d1a02 0xd3c52886a50946))) (q (q (w 0x29645d88a5d06aa 0x21ce5a08ad08873 0x21cc1bd829b02f1 0xddc339872f083e) (w 0x10e4477835514b2 0xdec54781789683 0x2d04210842510e6 0xd541bb843911de)) (q (w 0x2e4451c437794aa 0x19e44028a388843 0x1096442886f1826 0x1c3221cce1f0549) (w 0x295437f87bd084a 0xd541a78a5114ba 0x25ba212c3770632 0x148443a886d1646))))))) (q (q (q (q (q (q (w 0x295437f84251412 0x12a41a68d010632 0xddc35284a3095a 0x29741aa834f14a2) (w 0xdde387871a86ab 0x187a1aac3551489 0x4ac0b84425852a 0x48409887de8f7b)) (q (w 0x19c031819a900b 0x30c0734063802a 0x66e119817880cf 0x21b61aa85db1395) (w 0x23ba43ac5db14a9 0xe041c689b1186e 0xa8e15183551396 0xb0451c8acf0c3d))) (q (q (w 0x23ba547c673058a 0x3040794b41871a 0x2ab60ab8aac9723 0x1c045474bb18146) (w 0x34061c0870d1362 0x2e0431585670a49 0x1a94548873f0de2 0x231c1a88a510c7a)) (q (w 0x2c9c5408a450632 0x1fa44d84525953e 0xd544e58381071a 0xa841b74567874e) (w 0x26c40ab812d02e2 0xe0449b891511de 0x7b40fd8207041a 0xc6429285670822)))) (q (q (q (w 0x22243f583551396 0x149650d888510de 0x2d042b3c15706f5 0x14941f583f1126e) (w 0x2a3a292c3551396 0xe0468089b10c6e 0x1fa652283551396 0x93c681cc750abd)) (q (w 0x21f42928a5c9a1b 0xb5c30845258fd2 0x190c21042d185a2 0xc0c57944218c6e) (w 0x14962928a548fd3 0x28e2598c6351661 0x272a20dc7010836 0x1496292835510ea))) (q (q (w 0x159a43ac45f1859 0x322453a4c2d87d6 0x15bc5bb8c898282 0x215c42a87651146) (w 0xa8c2ed4d998b82 0xd544e58a550a4a 0x14961f58d728547 0xa6e02e829b0501)) (q (w 0x35ce5408b2710e9 0x272c2ed829d1a01 0x10926d3c2a306aa 0x10961518673053a) (w 0x9d45378a390bb6 0x369c43e8b270546 0x282432183551396 0x104270fca1b148a))))) (q (q (q (q (w 0x1cdc59e8ccd0752 0x17bc16a85750982 0x1424309860f19e6 0x84c2498495087e) (w 0xb0414d831913d2 0x1fac3048e1f0836 0x20fc43f8a791112 0x132422c86af110e)) (q (w 0x1a945288351118e 0x369c43e8b2718fe 0xa7421083551396 0x109451c82a304ea) (w 0xd564368a4514ba 0x29441aa89871455 0x31fc26486a508b2 0x29746d3887d164e))) (q (q (w 0xa7421284211472 0xa6c13a8e1f10da 0x295452282c10546 0xd56387871c8547) (w 0x2e0220dc5c11435 0x372c41b86f1164e 0x1a9428e863f0bde 0x1d7c3d444258b82)) (q (w 0x162459e486d9842 0x10bc1e9891493d3 0x369e15181ed040a 0xa4453586f71701) (w 0x170470988a116ae 0x390e2c989149c3f 0x1474722c5c10bcd 0x392609781749c8f)))) (q (q (q (w 0x392e33e867b15e5 0x30326dfc1571b7d 0x14543694e4d96b6 0x1bdc1488b809c9f) (w 0x1a946068e4d1142 0xe1c52a4e5188be 0x8b41e9842e9ca7 0x369c6798593122a)) (q (w 0x12a42518a2b0a9a 0x29542848d890546 0x198460f4da78cd2 0x19cc33a86e1183f) (w 0x26c272aca550546 0x18cc72a8da71ca6 0x19cc33a86e50dc2 0x369e52889cb0546))) (q (q (w 0x2e2c240845f1435 0x18cc6c4870d110e 0x1f452a85090dc2 0x150c5048549118e) (w 0xa8c33986750dca 0x272c5228da714a2 0x106c2f74d8991de 0x14242a388c7041e)) (q (w 0x295437f870d1aca 0x18dc54789949b4f 0x1b8c52a8da70c8a 0x2a9c33986750546) (w 0x36ba547ca55148a 0x291450d8aa78b82 0xe3c52a4da794aa 0x369c5044daf932a)))))) (q (q (q (q (q (w 0x1d1452c8a5d151e 0x29444e587491456 0xf4c7218c5c951f 0x2962721ca55074e) (w 0x28ac52e87451b4e 0x369e52889cb0e92 0x394e2e286af0e71 0x2a3c6d38c1f1411)) (q (w 0x29444778a551b12 0x14a640a8528951f 0x201a40ac15b1799 0x338c2f84c1f8b9a) (w 0x2a3a220c5130882 0x2a3e4778a55071a 0x36da671c3ed19fd 0x8144e5891507b6))) (q (q (w 0x303a67fc6730422 0x36262f585ef0b12 0x369e0a181470ec5 0x395638983ad0e39) (w 0x29526d7cdaf11dd 0x18f45224b419682 0x272c3a3857a9caf 0x15ee52c8a2b1682)) (q (w 0x2d065478e5714a9 0x297472bc70f1819 0x1c3443e8a9f148a 0x2a3c2bd86ff1682) (w 0x33fc2f5457b94aa 0x1c043868887107e 0x17f43998acf0b0e 0xe1c4e589b119ba)))) (q (q (q (w 0xb0452c8b41071a 0x15ec6d78673058a 0x2eca67fc8ef14aa 0x346c48a8bb38b26) (w 0x1bfc3868887107e 0xe1c4e589b114aa 0x15ec67f8b41071a 0xe722bdc8ef14aa)) (q (w 0x106c515439d86b2 0x26c4334874714ba 0x29541c683871396 0x106e52c857b11de) (w 0x19fc38d84b50d95 0x2214437887f150e 0xfbc1f687b48cd3 0x39661ff842c99ff))) (q (q (w 0x11a44a981290fbd 0x109c1d380c71472 0x21fc4418225150e 0xa8c2e7870d126e) (w 0x2d0454786ff1b5e 0x297438783871362 0x2954477838d1396 0x24da6d7c41b0af6)) (q (w 0x286c2e78daf07fe 0x23bc1c689cb14ba 0x24da6d7c57b14aa 0x1d2c2e38e431a26) (w 0x2d0452e8daf1456 0xe341c389cb1362 0x1af42bd841b0e32 0x295415188ef151e))))) (q (q (q (q (w 0x20146de82808837 0xdec0f480630ffa 0x12b425482c50582 0x106a2bdc41b02ae) (w 0x9cc15348ef826a 0x1f7c091841a951f 0x5e462281750116 0x5e404588049683)) (q (w 0x1f7a6d7c41b02ea 0x22c04b8199021a 0x36bc0bb821f0456 0x36be20d84ad058a) (w 0x396e20d846915a1 0x19c72d88ef1b5d 0x19c4398b409b5f 0x26c41c089cb046e))) (q (q (w 0x28ac20d8a551b5e 0x28ae2a486e490e7 0x231a5a0c7830835 0x14242a385ef0426) (w 0x224c0b84daf90e6 0x36be6d786e29cbb 0x1a9460686f10c59 0x159c13a8a451cbf)) (q (w 0x2a7c59388730b82 0x36945224e618836 0x21cc2e08e6107d6 0x19846d74e61953e) (w 0x36be15186730cea 0x159c13a88751489 0x21d620d8b271502 0xfac53a8a6b1489)))) (q (q (q (w 0x29446d78a0910ea 0x2a0443985c11cc2 0x221c41f887d153e 0x1d2c394876e9b5f) (w 0x106c1518427085a 0x231a731c8730bbe 0x106c0f68233171e 0xcc4634e6590e6)) (q (w 0x7d42f78b8f0a12 0xf6c1bd89150fa6 0x10b4731874b15a2 0xaf435e8e65084e) (w 0x177c15184a90946 0x128e20d893710e6 0x1f4e372874514b1 0x282433087450dc1))) (q (q (w 0x29146d28a6b14a2 0x20da568ca7514b2 0x86c4638b8f1cc2 0x175c20d857b03da) (w 0x170425684a90bbe 0x231e1f5887314ba 0x1c0c3868e6110f9 0x30da730ca5514ba)) (q (w 0x36bc3868701159e 0xb045a089cb0bb6 0x300c52c841b058a 0x29742e08a55118e) (w 0x231e73089b110e6 0xa0414c8daf1a01 0x201410e836f1396 0x295452e82c10af6)))))))) (q (q (q (q (q (q (q (w 0x106c0ab837b00c6 0x12a443985df0bae 0x3392031c2c5095a 0x7a45048e090cc2) (w 0x272c43e821d10ea 0xe141c0870d132a 0x19d403189b10e06 0x177c2eb82a30ce6)) (q (w 0x170452a84ad0952 0x231c528887314ba 0x28e2031c41b02ae 0x1c343808d010cba) (w 0xffc4e585db1b5e 0x294452e8a5500c6 0x390c1b64063918e 0x21cc5a08a5911de))) (q (q (w 0x2c4c0cc810c8953 0x9f44b488050fbe 0x396c601837b14b2 0x272c20385db07e2) (w 0x12b416282c10952 0x29742e08a550836 0xb06031893710e6 0x128c3788b811411)) (q (w 0x18c2e08c0d0d4a 0x2a7c59383811396 0x1c34443883f10fa 0x29144398a5d0e06) (w 0x18e52a82c11362 0x2a9c504812f17c9 0x109c3a283e914b2 0xa8c16282bd085a)))) (q (q (q (w 0x272c52e88730836 0xe144ca8a450702 0x294452a82c11362 0x24743e942bd80c6) (w 0x8a42f789150a12 0x18c52882bd03da 0x106c15186730cea 0x2a1c1c089cb0b82)) (q (w 0x1c34443883f10fe 0x297416089b10e06 0x2b42031ca5510e6 0x2a7c03183eb0fc6) (w 0x26544e5887d1502 0x1c0c1c283810e1a 0x19cc33a82c11362 0x29742e08a550546))) (q (q (w 0x25c3de406390e6 0xbec181862c8547 0xb060f68174857b 0x1b4a031c0631435) (w 0x14742f342c585ae 0x106e1148e48880f 0x18cc52a84211489 0x119c2b6406380c6)) (q (w 0x352a210cda70ec6 0x17342b484a389d2 0x13fc06684708953 0x1c72256c49101f2) (w 0xf541f0457b8d0e 0x19ce389871c87c3 0x28fa33ac6cb149d 0xedc2bd47138eee))))) (q (q (q (q (w 0xa161428c7e8fa7 0xf23efc08d104d 0x10ba01ec12d07a6 0x240a096c3d50e8e) (w 0xf23f1c9d11ada 0x325c6d2403d8452 0x1f8c46e48059cbe 0x87c11a88ac8fc7)) (q (w 0x21d638b8cae90e7 0x188a463c3ff0855 0x33403648ef8d36 0x1f8e3f1899e922b) (w 0x1cf249bc77711b5 0x18924b4c717072e 0x26e24cac68f0cb6 0x8a461949b18eee))) (q (q (w 0x23dc4bf891b14c6 0x26c453449cb80c6 0x272e4e589d29363 0x28263a187451385) (w 0x286e4e987471465 0x28c44e18cdd1351 0x5fc0a481049473 0x54c0ac8826820b)) (q (w 0x26e43bb89d2948b 0xb1e03182c694a3 0x2aba2bfc0630afd 0x18c5c64a5580c6) (w 0x29760318b9294b3 0xf2a1e7c063079d 0x18c5b443cb80c6 0x2b3e0318ba2955f)))) (q (q (q (w 0x2e12568c06317a5 0x18c6184b4180c6 0x1856031861496d3 0x316a423c063108d) (w 0x18c0714b8580c6 0x2bde0318af681c7 0x2ff25b6c06316d9 0x18c0094b8d80c6)) (q (w 0x2e4e0318bd08027 0x2ffa549c0631525 0x18c00c4ba380c6 0x76031801c8033) (w 0x353a5e8c0631a59 0x18c1a44bd380c6 0x27e603189f88693 0x17e25fec0631865))) (q (q (w 0x18c6d545f980c6 0x30c60318e0497ff 0x37f256ec06315b9 0x18c2314c3380c6) (w 0x18e03186c288c7 0x2af4473822511a5 0x316e53f891a8d87 0x185253fca7f1219)) (q (w 0xc642134caf8e92 0x3406009886299cb 0x246a696c15d06f5 0x1d746614d4f8452) (w 0xf5469b8b929987 0x273410c89169727 0x36be1a78e589b57 0x37f605186611c05)))))) (q (q (q (q (q (w 0x3402702c279159d 0x187a680c01d0032 0x390e32e825f0d26 0x5d2724c24b06dd) (w 0x19741544e5b8282 0x97c34986249cc3 0x25545674e638cba 0x2b742134e6584c6)) (q (w 0xf2456e4e6794aa 0x2b5610e8ad49cd3 0x2b743988e211015 0xf540968ae11602) (w 0x10ac1fc8adc825b 0x2b745b5480b885e 0x2dae40583c915ee 0x1842735c2650555))) (q (q (w 0x28c1534e6d8c12 0x39c602a8c209cdf 0x1892739c0a3130d 0x5ea73ac65d0d1e) (w 0x19846214e77813a 0x6c00889289cf3 0xd4433082ac9cf7 0x2bfe0ac8afe9cfb)) (q (w 0x39fe19c8345058d 0x3a0656a82151249 0x3a0e11b822b1205 0x3a162028403058d) (w 0x3962743c6091841 0x10145b64e699cd2 0x7400c801e9d13 0x254c5124e8b8026)))) (q (q (q (w 0x4dc4204e8d9352 0x1f42747c8d1024a 0x197c4d547d18e22 0x150c33086e69d23) (w 0x3a5657b84289d27 0xb1a74bc05b054d 0xa543104e9987f2 0x24dc47a429d853a)) (q (w 0x62c7334e9b91ba 0x109c1a081c11ccf 0x4b63a3812c9d3b 0x7241d28279058d) (w 0x2d7c7494e9f94aa 0x25ea750c34f0cc2 0x2062751c24b19ba 0x10141bd815d02b6))) (q (q (w 0x276c1b68b6d04f2 0x9f46964ea59296 0x41c08481e49d4f 0x9747428ea71032) (w 0x3aa64a5836b1752 0xb1a755ce691015 0x206413c8109074a 0x9747428ea706f6)) (q (w 0x3a944a5836b1752 0x2db47428b169d5b 0x3aaa757cead07be 0xaba755c747044a) (w 0x98c710865f15ba 0x22c0aa81709d63 0x3aa47448afe9d67 0x48409888191296))))) (q (q (q (q (w 0x5c413c829a8243 0xffc0ab8567084e 0x10bc1a08a548263 0x2b74071429b9876) (w 0x1d1c14d83d90792 0x30ee13e8b3e81c7 0xa9a744c3fd1d31 0x9ca74cc27b0116)) (q (w 0x3aa615382ad0cba 0x3ad60ad815d10b5 0x244275bc15b1081 0x1cea589ca4b1626) (w 0x3a142b34eb98d5a 0x3af63788a909d77 0xa9a75fc405162d 0x3402760cb6d060e))) (q (q (w 0x38a761c5d30baa 0x1d245fe40e3843e 0x3a145cb82c697fb 0x3b1635686cc972f) (w 0x11be22f846f0ad1 0x5c12681c91cf5 0x9d426d88ea9cf7 0x13bc13982a89d8f)) (q (w 0x100e20188469d93 0x201a423c5090bdd 0x3b3613b8ecb8f4a 0x3392767c52d0d75) (w 0x12d423d4ce587d6 0x98c6688a369da3 0xcd45684ed3849e 0x8a476ac80b16d2)))) (q (q (q (w 0x55c10f81749daf 0x5740ad8b0e9db3 0x2e6e5cd847e9db7 0x1b42023c2b1008d) (w 0xb5c66142b1974a 0x32ca76ec3031987 0xda47604cb3828a 0x3a5e74b815e9d83)) (q (w 0x3b7e1b68b6d17d9 0x1d9442a88a51cbd 0x8547144ee19042 0x3b8e55480c69c53) (w 0x2c3a73ec0a11cf9 0x2272772c15102aa 0x181a773c5330a7e 0x175444e4ee98a92))) (q (q (w 0x3bb635b86e49dd7 0x232a777c08b161d 0x21c64f4ef181f2 0x3bce3a18d78993f) (w 0x187a61ac6a51869 0x2bea77ac68f0cba 0x2bee0518e730cc2 0x1772096c2370259)) (q (w 0x2db44fb4ef78942 0x3be615582af060a 0x20a277dc22d084d 0x22c4134efd8116) (w 0x37942ff4eff812e 0x127425084cd0c0e 0x3be26f2c94f0e5a 0x3b1277cc263163e))))))) (q (q (q (q (q (q (w 0xb2c3664ec5992a 0x327e1a18c9e8597 0x16fc28784651789 0x3c0e0fc8ca89e03) (w 0x722f0c67f0bc1 0x3c0a782c59f0b5a 0xf6c4cf4f038b86 0x127c34e4f079202)) (q (w 0x3b561188ed49e13 0x3bd2751cea31295 0x16ac6804f0b84c6 0x13cc23845ab8b3a) (w 0x2352786c493092e 0x11942754f0f88be 0x22c4084f118b9a 0x99422886249e27))) (q (q (w 0x11440238f158cbe 0x84c293404784ca 0x3c5e12783648a4f 0x209a541ca8308f5) (w 0x70278cc15b02ba 0x123a0efce9d03be 0xe9c60344ff89fe 0x12663788498980f)) (q (w 0x3a7610785230be1 0x1d9442a88a51009 0x15fc6fe4f1b9042 0x10b26fec5431ce6) (w 0x14f43034f1d8622 0x23340ac88109e3f 0x5644094f2182f2 0x1e943b04f2382a6)))) (q (q (q (w 0x92c12682a89e4b 0x3ca629886ba9e4f 0x3cae23384650665 0x3aec12f8343054d) (w 0x8c23f4343813a 0x1d1c2e08a2e8047 0x1d52796c9cf14ce 0x39a414d4f2f869a)) (q (w 0xfc46d2429b843a 0x6960d381a49cd3 0x299a0d3c5c114cd 0x3a242144f318b9e) (w 0x3cd61a786971e67 0x20a279bc0a1055d 0x84c5c74f3982aa 0x3cee291832d0562))) (q (q (w 0x117c72684990ad1 0x2e942f744998d4a 0x3bd44b94ba58d96 0x5044024ef58496) (w 0x2a045938a9f0ad6 0x323e28f8c8e9e7b 0x2e8a79fcc390d39 0x884549842d0792)) (q (w 0x1a5c52a4f4187fe 0x231a7a1c72f0852 0x2643de48c7843a 0x28f43258a5e8f7b) (w 0x3d1e0468b0e9e8b 0x1146228826b0c41 0x39a7a4c3350851 0x2efc6cb4f4b870a))))) (q (q (q (q (w 0x2c7c56e82ac977f 0x33be6778a40963f 0x365e4d586511301 0x3d364d986551301) (w 0x3d3e4c88655148d 0x397e5938a9f1cbd 0x3d4610e81571831 0x2c60d780b11919)) (q (w 0x3a22646c3ff1275 0x16c0534f5392e2 0x4c00c8812814f 0x3aac4984f55803a) (w 0x9e47644f57944a 0x28ec31e8a349d93 0x3d6e32289c69eb3 0xb1a7a3c0991e8d))) (q (q (w 0x18ec7364f5d98e6 0x3d7e0ab81729cdb 0x1ccc34d8e851eb9 0x180c61c8ec29ebb) (w 0x5e22d5cd7f0b56 0x13344a74ec393fa 0x3d8e1e787309ec3 0x1cb21f2c39f07c9)) (q (w 0x89c0b84f619ec2 0x14ec05d84dc9ecb 0x112e34c844b0b6a 0x2c3a26ec12b1759) (w 0xfc26a45b5810a 0x13560cf8e80807f 0x25d23fac4bb0fe9 0x192c6ae49758c76)))) (q (q (q (w 0xdde37f83768c97 0x304a5d6c5531c6d 0x1bfc4b74c138c7a 0x2f7e3838bde92df) (w 0x2ff2082c5550209 0x1c145ee4bfd8462 0x11e04d804697bb 0x21e26aec5c718d5)) (q (w 0x44031487983fe 0x11ae21a846a80c7 0x178271bc7771d49 0x19ac72545e18cd6) (w 0x3a0621a8f2a9c97 0x3d5a752c7451e69 0x18fc7284f2b92c6 0x3cd6381870c9ca3))) (q (q (w 0x3b7a733c2191ccd 0x18fc24c4edf9c92 0x77e10c81de8933 0x38da4f8c1f113e1) (w 0x334471841218242 0x2e5631c8b9499a3 0x18a64fc217193d 0x87409840638466)) (q (w 0x38c60a28f028263 0x12321e7c3cf1eb9 0x9d46b94f0388b2 0x195c3238a469eaf) (w 0x14b435b86e69ebb 0x3da62e78e689ecf 0x2e5a775c5d31dd5 0x5ea64ece85193a)))))) (q (q (q (q (q (w 0x1a6c39744d989b2 0x2c627b5c42b1d12 0x55c72e4f6d879a 0x39fc13c82ac9cbb) (w 0x3dbe1b683cd16da 0x26427b8cb6d06d9 0x1436286898f0c6e 0x3dce4c68645144d)) (q (w 0x236646c864511d5 0x3dd631e8645132d 0x3dde4ce86451499 0x3de62ce85d30c05) (w 0x3dee52086371499 0x3df64d586371359 0x236a569cad3144d 0x189c2b44f7f871a))) (q (q (w 0x3e0e0ae88289f03 0x3e16474863711d5 0x259a7c3cb6d0e61 0x28127c4c9630c6e) (w 0x28d27c5c64f0c6e 0x3e2e7c58a030c86 0x258a7acc9df1eb1 0x3dfa7c6c9730c92)) (q (w 0x18f44d64f7f8702 0x98c3104f8f9366 0x23c40518a0a9f23 0x3e56045843a9f27) (w 0x3e5e505863d1409 0x17ba7ccc5330c01 0x170447b42b18562 0xf6c10488d09f37)))) (q (q (q (w 0xffc7a0842b1152 0x2a4a7cec1ed11ae 0x7f446888a907b6 0x7b47ce88d303ea) (w 0x1042b04f9d91ae 0x33a43798b769f3f 0x13a43f44ce989c2 0x3e863a18a328fd3)) (q (w 0x3e8e05a81390385 0x3e962ea80d303d1 0x34c0f484f501f1 0x13bc17382729f4f) (w 0x168468e4fa98552 0xc1e18382c69a3b 0x1ba27d5c37f139d 0x15f27d6c34f1d4a))) (q (q (w 0x15f62e485530e2a 0xeae1d583bb0f69 0x11842a9864b100d 0x9430943bb8ad6) (w 0x2fcc2e78c488c97 0x245604389148e2b 0x218a7d7c5a710b1 0x49c5e04fb1824e)) (q (w 0x32e3b980ca9783 0x302c3038deb1bd1 0x177c46986c31ef2 0x127477b47738b4e) (w 0x6400e843a9bd3 0x3bde22a8453095e 0x3eaa5e8cbd10abd 0x13a467e4f79870e))))) (q (q (q (q (w 0x33f62b7800908c2 0x325a7d5c7ef088d 0x12cc23f4c978282 0x3ed67bf899e9f67) (w 0x29d2423c837108d 0x33f4004856b0606 0x2e9e2d98ba699fb 0x2dda7dbc7470e61)) (q (w 0x33f27dcc435086e 0x370267eca81153e 0x392c3664fbb8b0e 0x17242a9856a9f7b) (w 0x1d640a584609f7f 0x17bc6278cda8297 0xe0446e4cdb9c7a 0x55c38a892e9f83))) (q (q (w 0x173c4924fc38282 0x3f162dc8dd713a6 0x3f1e091813310b5 0x3bba7e4c0cd01e5) (w 0x33c0784eef812e 0x12bc21d8dc2819f 0x64257c013003a 0x181c60588770a7a)) (q (w 0x3f2e3a185a715c6 0x370a685c7b71a15 0xc2c57b4fcd88ae 0x1cba7e7c42d085e) (w 0x9e457b8fd19d4a 0x19841a780a3055a 0x273c4bb88f31332 0x2c3c091855a9fa7)))) (q (q (q (w 0x2bdc20a8d9c9fab 0x241c7ea87311b3b 0x3f5e4bb89f90ede 0x2bdc395841f1dd9) (w 0x54c140837a9fb3 0x10641d28197002a 0x65e4fc833d0692 0x20aa057c0af05b1)) (q (w 0xe1c47842d98246 0x1cac6dc85e89fb7 0x10fc66c4fdd8b0e 0x117c55f4fdf8cee) (w 0x3f4c35b8a0d1fba 0x2afe52485c11a3a 0x3e527e9c0a3167d 0x2dcc2ad8ea90246))) (q (q (w 0x1bc54b4f958ab2 0x45c73e8ea9141a 0xd74479823b15e2 0x3f860a089191276) (w 0x2afc15380450ac1 0x5840b68169120e 0x9e458b81411fc2 0x10242ef828316d6)) (q (w 0xf647448af71492 0x7d44bb83c90692 0x2afe49d83db1232 0x28327f0c35d0c51) (w 0x20dc31983171eae 0x3f7437084f90a5a 0x347439586b71fb2 0x25dc1e4834915ee))))))))) (q (q (q (q (q (q (q (q (w 0x35cc6ba856e9eaf 0x12043ff87fb1042 0x117c323807f0a3e 0x232c7ab8fd7141a) (w 0x26647f089f90466 0x246474481f5157e 0x17044bb83db07b2 0x3f4255fc93b1492)) (q (w 0x16843984f5792ee 0x32b47444197832e 0x3d5c7f081970852 0x65e5338977157e) (w 0x3eb255fc21d13f1 0x1b927abc6610a5a 0x28415645358a6a 0x2812372c2790476))) (q (q (w 0x340a7d6c8c50a3e 0x2d4c0f44d038dee 0x2d4e0688fa703c2 0xdaa7d3c38711b9) (w 0xd3c7a14fd784ba 0x2c741374f4387aa 0x1f45064b019602 0x2ea45804fdd9196)) (q (w 0xf547a18cdd1a26 0x4c09f855e9603 0x3d0e34c8ef7003a 0x3a127f1c5b31b61) (w 0x8dc7e54fe59932 0x2e545a28ce69fcf 0x260433289ad137a 0x26944da8d971356)))) (q (q (q (w 0x26a47a58a2e968b 0x2bdc1a48eec9b2f 0xc7c0574eed8792 0x33745d4826e815f) (w 0xe3c473431f87aa 0x3fae1ea8b1c9fd3 0x1cc2681c6ef1a05 0x9cc74c4fed95ee)) (q (w 0xd3c2ad8fc70266 0x3a664af8fed056e 0x3a647f7c38711cd 0x3a6657c8a2f1352) (w 0x2b2c18b84f91fb1 0xd3c5b582791d12 0x168417c86b7056e 0x3f427ecc95f0b5e))) (q (q (w 0x257c7ec8af712be 0x3f661c089a89fa3 0xbe62d085af05f1 0x3fc64758b9511c5) (w 0x198457880a71d51 0x3a247648279162e 0xadc1a78eab0bf2 0x33727f9cfed1d53)) (q (w 0x1a545e84ff58496 0x17fa5e8c8770e5a 0x267a7fbc5dd0a7a 0x2f427fcc387071a) (w 0x23da5e8c5a7026a 0x169c4e98ab7071a 0x21dc7fb8c7a9ff7 0x3e9c2d38fcb043e))))) (q (q (q (q (w 0x2bec21e4fa7933e 0x1dbc139855b0246 0x3fe446e4afb9ce6 0x150c3308b3715f6) (w 0x3e9e4a585a71f4e 0xa9c0378a97138d 0x115c2af810f06d2 0x5140f7846904f2)) (q (w 0x3a9c40c4a97937e 0x64c2348ff79d0a 0x2a5c49285d30b0a 0x25e448184a10e62) (w 0x32644a58f870672 0x1a546b74a978b4e 0x2f4446e8a9718f6 0x26e254bc5a71f4e))) (q (q (w 0x2f467fd89d30702 0x3f362d38b731f99 0x10ec2ac4ffb893a 0x37962d38de49ffb) (w 0x302a067c085019d 0xe1c4dc4fff846e 0x38067008f96a003 0x4fa7cbcaf91371)) (q (w 0x14dc2ff5003820e 0xcec067843aa00b 0x2dcc57b803f0246 0x1cc471d8fe30ab6) (w 0x37ac2a7889d1c4a 0x169c11b8fff0c0e 0x3f9c4e340cf92ee 0x105c7124e3b91d6)))) (q (q (q (w 0x282c3208a04882f 0x18fc4c84f5d9eba 0x26467ae89971312 0x27e278bca791e2d) (w 0xcf457b4f5d846e 0x37f611b8dfca00f 0x23da804c23313f1 0x1e0c64c893f1f76)) (q (w 0x221c41f831f1602 0x25fc67789b90e1a 0x374c5c94c9993a6 0x2d1446d4fbb95f2) (w 0x383445a83532012 0x402e4a3899f1246 0x118407f81030209 0x359c66d80210296))) (q (q (w 0x3eec3f1892503ea 0x20fc2e0871902c2 0x7d446840ff9f72 0x161c081c5eb1b82) (w 0x26947dd89be820b 0x234c0828af899b7 0x25e407f838f11ba 0x2c9c5408cdb2016)) (q (w 0x19c4443883f1716 0x1944386887d153e 0x1c0464c85c101ce 0xd4c45a40ff9e96) (w 0x2afc46d8b451ac2 0x22da082c947133e 0x7b410d85ef0a3e 0x2d1609a8fbb1cba)))))) (q (q (q (q (q (w 0x2e4e2f581ed1725 0x2d147dd838f11b9 0x20fc5c58b27020a 0x1944386887d110e) (w 0x1c0464c85c101ce 0x26fa082c0ff1e96 0x4144ab89a51602 0x3fa207fcf4b01fe)) (q (w 0x26a44e181058f06 0x3d2c07f898d1603 0x144c2c885f081ff 0x11ae71e846a968b) (w 0x263a07fc5db01fd 0x271266dc9ab17ea 0x3d2c07f8cdb0bb6 0x1c047a58c9881ff))) (q (q (w 0x336e0f689f89933 0x248a72ec20511f1 0x10042164fe99f76 0x8744a38fed067a) (w 0x94405744019f76 0x1cb46278af30cee 0x10a44808511074e 0xcf41fe8229116a)) (q (w 0x3fb44fc900905e2 0x3eec7f4894710ea 0x161c2f78e3d0ce2 0x251c66d40af8bd6) (w 0x1dbc6b342519f76 0x161c20080ae8a23 0x2be431440af8bd6 0x9442f58587015e)))) (q (q (q (w 0x14446e98d86815f 0x2bc4cf88dd1ace 0x17047dc8f4b071e 0x2a0454f883f1932) (w 0x1c34444887d110e 0x3fc38080e70ca2 0x3d2c5fa89aa815f 0x2be057898f138a)) (q (w 0x3d2c47387831351 0x2bc4c689c3071e 0x4d47e18950815f 0x2be2ed80ae81ff) (w 0x274a128c5db1385 0xba401944019fd6 0x3bb4680403381ee 0x2d824c7c3d5128e))) (q (q (w 0x19144d289bd00fe 0x26b429681ed116a 0x251c68089f92012 0x263c1ea85090c52) (w 0x2c740738f4b0d1e 0x35e42d785a10b0e 0x2fd661489be931f 0x11d62f584751591)) (q (w 0x2494069833f1a09 0x7b410481f5116e 0x271c5fa845f08ea 0x2c745978b6d0182) (w 0x100465e81350b82 0x267c46e87e318f6 0x16bc4c7894b1eb6 0x35e42c385b30b42))))) (q (q (q (q (w 0x1c647a580e7071e 0x365a200c5db015e 0x2be20080af1fd6 0x9423f1c33f058d) (w 0x1582057c401015e 0xf544e94251826a 0x2e8c6fb44019372 0x20fc4918d5d116a)) (q (w 0x2bdc4438e891ea2 0x251c38683c907b2 0x279c31489b3133e 0x5ea4c7cf4b177e) (w 0x20fc12885871ba2 0x30dc4498887008a 0x1c046b381350e1a 0x263c1ea89c511ba))) (q (q (w 0x39c1c784010b82 0x10060578bbf1e96 0x263e5fb8f4b1371 0x26ca64cc4010e61) (w 0x183c12a84b31b5a 0x336e54f8a750c22 0x336c51d85191b59 0x1cbc33b869d0592)) (q (w 0x1cf45958a750de2 0x2a7c3388a811f72 0x179c0f68c930b82 0x221c53c883f0bd6) (w 0x279c386887f10fa 0x4d4474469d8b82 0x1c341c787010e26 0x234410488a88e27)))) (q (q (q (w 0x221c41f8b929927 0x161c2d7869d0e26 0x39c5df87191932 0x2bc200898f0b82) (w 0xb7c01f855c8d3b 0x34c07980f90076 0x237445b8925013e 0x8240fa8509137e)) (q (w 0x240c63d81ed175e 0x16bc2f585e71c8e 0x1cc42c385b30b42 0x1c043868887107e) (w 0x170434e89c5139a 0x2bc5df8401131e 0x10dc2b444018bb6 0xf847834435886a))) (q (q (w 0x274c57689b08d3b 0xe3c4d8c8f7131f 0x2e4e07387191e96 0x1dbc1198dc91251) (w 0x24ac45688d31176 0x30341cc83f6977f 0xcec6fb43999b4a 0xcac3dc82b098f7)) (q (w 0x31ec64cc8b50a46 0x251c7a68e8915ee 0x17047a586291366 0x336e1ea83d901ce) (w 0x722682ce8918f5 0x31ec45a4d9782ae 0x251c744820915ee 0x336c7a586290d3a))))))) (q (q (q (q (q (q (w 0x2bc5c983d907aa 0x336e3798f3c98f7 0x10945fa4dad981a 0x267c46e8135138e) (w 0x12626e8cf4b071e 0x5d224cce510de6 0x237465e81351116 0x7b47a5838f133e)) (q (w 0x39c63d89cd1ba2 0x31ee5c98401015e 0x23c26e8c83f171d 0x32626e9c9b30f06) (w 0x17044a38f6b0466 0x1e0c1c78dd30caa 0x185c78184749933 0x1cbc2c385570a12))) (q (q (w 0x126439882b111c6 0x10a418c88eb0d4a 0x3a6c66e82691d12 0x195464c862911ae) (w 0x3d2c073838f1ba6 0x170420080af0e32 0xc3a057cc7b1726 0x1cc454988c70b66)) (q (w 0x34dc4a3440183da 0xe3c7ce84011727 0x31ec0578f4b01ce 0x267c62588dc815f) (w 0x2bc4c18f4b071e 0x2c02057c5db18f6 0x2bc4c68f4b0716 0x3cf42b28008815f)))) (q (q (q (w 0x2c9c54086a511aa 0x25f46db4401953e 0xf6c2d9812f0452 0x9dc3d387da8acb) (w 0x38d423382fb0732 0x1a9446a84db1b4a 0x11840a4814a85f7 0x52e26185988293)) (q (w 0x5c2230c7831359 0x159448744c3810a 0x159448d44db938a 0x1a9c2328ab28b33) (w 0x2a0467485ee8f4f 0x221c41f887d153e 0x25f6584891a8fb7 0x15ba4c1c67114b5))) (q (q (w 0x117c13a8a750a4a 0x2a7c5408d7314d6 0x31ee6708b018b82 0x29d439c83030d65) (w 0x4bc2b046b38de6 0x32663a289c68e73 0x33a622f86bf08fd 0x15ba69bc12f0ab5)) (q (w 0x29ac22f86f71ce2 0x16ec2c585ea9b6f 0x391e53a8a6a9bef 0x30dc6b380450f31) (w 0x3d41868d989ca3 0x22dc376862f067e 0x1c34284806f0516 0x21f423d847f191e))))) (q (q (q (q (w 0x31ec21f803f0ff6 0x2fd44e3855f08be 0x2cbc6b68ce11ca2 0x4d41b68b6d0e52) (w 0x39c35e838f11ba 0x1d144cf894b0e32 0x3d2c2ed85df015e 0x2fd43228c9897eb)) (q (w 0x39c2ed85df015e 0x8cc04f8ec297eb 0x2e3c2c388b50ede 0x10044d64c7b8bd6) (w 0x279c4d5870d10fa 0x374c38c85db131e 0x1d44073838f1e96 0x1e0c5fa85df015e))) (q (q (w 0x2fd42ef80af0ea2 0x21f420088ea991f 0x237447b88f10e26 0x1c64647862911d2) (w 0x2fd4073838f0bb6 0x1c642e089b08e27 0x26c424c84609363 0x263c5fa89b3071e)) (q (w 0x39c7a585db133e 0x30342304c8f8e32 0x2a7c591870d0dd6 0x218a230c8371076) (w 0x31ec0f68dc91afa 0x323c4d288bb08c2 0x1c644cf89b3131e 0xe3c4d8871317ea)))) (q (q (q (w 0x11867a585db01ce 0x2fd423087830ea1 0x1242057c5df015e 0x1ac02e8e5f108e) (w 0x14245d2446184ea 0xdec02d80690922 0x1a9433b861708c2 0x2b0466d883688c3)) (q (w 0x118439985870bd6 0x14bc5c844618d4a 0xe942c185d7093a 0x2e8c066815d03d2) (w 0x7d4213808911a6 0x113423081ed1926 0x3a24475849911c6 0x3374468884104d2))) (q (q (w 0x2c541ea813d0252 0x235c47b8e9b11e2 0x1c4c057862911ba 0xe3c4d88bf50e32) (w 0x177c7a585db01ce 0x19546e989cc815f 0x39c1c78bf5015e 0x255a057cf4b0bb6)) (q (w 0xa9a230c24d1fa6 0x148c0518871069a 0x92c126897312ae 0x160e00d8011002e) (w 0x17bc2f5858b181d 0x1c4e0998f388cab 0x7a423c6a51c65 0x226c0cd498f82aa)))))) (q (q (q (q (q (w 0x2bdc213419b919e 0x2e461fa873e9363 0x10bc216831115ed 0xd3404e823301f2) (w 0x230c20088c497eb 0x221c41f887d171e 0x323e0f68b6a98f7 0x2ac216cc13305b1)) (q (w 0x1dbc7904c9982ae 0x2d4c4d84cdb9406 0xffc4d8c34d013a 0x24e44648b5382ae) (w 0x245c4b981f50412 0x24ca6ccc1ed0bbe 0x26c2728c9310802 0x9d472f88c51cf6))) (q (q (w 0x39440ab83ff0392 0x7b42ef81f50412 0x274c105897c9ca3 0x1e8c3fb8d8c92fb) (w 0x2a045358db70aa6 0x48c41447f7964e 0x21ec13a8c889b1b 0x2a044e38d7314d6)) (q (w 0x394c4034c89953e 0x36dc37985530f4a 0x19c45938a8114d6 0x1c046444e9b953e) (w 0x36f44624ec3938a 0x3902781c93302ae 0x15a455986130aa6 0x271c22c843f0c12)))) (q (q (q (w 0x28c3308495092e 0x5840b589c5137e 0x2c9c540887f14f2 0x17bc2848e3d10fa) (w 0xe04720c887107e 0x1c0c43e8a9f10ea 0x3c8609a8f6e9e0f 0x26fc4cf80a30cc2)) (q (w 0x4cc40c4f399296 0x28c5f28dc9119a 0x34dc47c4f3d937e 0x24240978dbc9a6f) (w 0x22e60ab88b9117a 0x27344e3840113a5 0x26ca7a6c87d138a 0x23840bb4f5b956e))) (q (q (w 0x2747b24f6b8ac2 0x36f27b2c8bd1212 0x22f44958f6f82ae 0xeee22d83ba9f3b) (w 0x55c1518bcd1031 0x2494481812f1c52 0x22ac7b788f8979b 0x37663a28dd89c53)) (q (w 0x2f5419b80d30d75 0xcde371821b013a 0x245c4e68ce11fc5 0xa8c4154bd58e32) (w 0xf6c0ef8eb31782 0x245c49c85b3025e 0x1d1464741df9dea 0x323e6cc89cc8547))))) (q (q (q (q (w 0x267a7dcc4991359 0x32244e94fbb9c0e 0x3a6c2898ba09913 0x4bc523887d08be) (w 0x24425eacbd50b66 0x3fae48d8fe98932 0x2e421389671d11 0x7b40fe88c5069a)) (q (w 0x4c60988932a017 0x7a806c12f1edd 0xd0c099812304fa 0x23f447c88ab1c52) (w 0x26fc2268e0e8687 0x23f632e868f1bb2 0x1134051865f092d 0x1dbc4c78ab0a01f))) (q (q (w 0x263e48488bb0146 0x255c73380bd1025 0x3acc0e181c11782 0x263c09783db1bb6) (w 0x142480740bd9a6e 0x161c2d985e71212 0x38942978e8a931f 0x22ac226900f0a76)) (q (w 0x36d4791453b9212 0x97c7444d3782e2 0x204c13e8aff054e 0xd3469b81330246) (w 0x2cec45e809d0466 0x403c4ab88fd137e 0x26c443848fd8a12 0x220c09981231cf6)))) (q (q (q (w 0x2efc2ad83ff02ae 0x22f259dcf3d02c2 0x403c4ab892b16a6 0x2cec2c385e70a12) (w 0x3cf42ef81f50412 0x2d47914b3b83da 0x376c7b281c3117a 0x7f429d812f07b6)) (q (w 0x3cf459d898f017a 0x1d1414d40bd83da 0xa9449189471366 0x1c0415289c48537) (w 0x44c438453b93ce 0x4400b824b049a 0x3a6c7d641138036 0xd3c0899009119e))) (q (q (w 0x11cc0b0816b0506 0x11dc2b4498f8a3e 0x46c05586b30062 0x33846db844304b2) (w 0x1eac42f814901f6 0x274119834d17ea 0x232424d877d100e 0x28ec4d98973149e)) (q (w 0x177c38c82a5131e 0x2a040b0816b0506 0x142c2848a9f164e 0x21fc2c58c890a3e) (w 0x2bc29d870d10fa 0x159448b40318bbe 0x1c643fb89c7131e 0x14ec386887d0506)))))))) (q (q (q (q (q (q (q (w 0x2d4a23bc5df015e 0x25cc46489390466 0x1ace28f85df131e 0x126c3d58db7138d) (w 0x162c01886b31392 0x17ac71e850b08ee 0x2a04593883f0bde 0x1c346b1887d110e)) (q (w 0x2bc14185df0a76 0x26b2018c16102d6 0x11de14189b91d36 0x184c3788bf31499) (w 0x5246db8a350886 0x3b4c24d88070f56 0x93c0b0816b0506 0x1c045358a348887))) (q (q (w 0x110e22186b38dde 0x21fc359c6b30e19 0x11dc61b844314f2 0x2bc5408b27153e) (w 0xc41c0816102d6 0x110e2f7850b1c7a 0x22945c08bf30d69 0x29ac410876510aa)) (q (w 0xbc43be885f146a 0x4d47248f71146e 0x1bb437789e70e02 0x110c43e870d0dd6) (w 0x38f4018816102d6 0x110e2f7850b0a3a 0x1fdc5f98b131371 0x11de1418719153e)))) (q (q (q (w 0x279c3808b15121d 0x2b6c23b887d0e1a 0x2bc221858b0af2 0x17ac2f780310702) (w 0x1eac6db89ac8887 0x5ac14189af0936 0x11de5938a8102c2 0x24cc24d87ab1b6d)) (q (w 0xadc13c8ebb126a 0x11dc09a8e491ee2 0x2a040b0816b0506 0x2b6c7814477964e) (w 0x11dc2a9858b14d6 0x3dbc49844779502 0x279c38081351186 0x110c23b887d0e1a))) (q (q (w 0x17ac71e850b0a3e 0xc41c080af0bde 0x2a0459186b28063 0xc601888371076) (w 0x110e15285651201 0x110c4cf8b151205 0xa8c1a781128887 0x3b0c67089ca8227)) (q (w 0x58438c86bd0226 0x2bc29d870d10fa 0xc40fe81f50bbe 0x245c7f4859888ef) (w 0x2e822bcc1f50aca 0x8428e85b30776 0x2740b881411116 0x273448188b7025e))))) (q (q (q (q (w 0x11dc26d85791392 0x5840b581f503fa 0x21fc53c803103da 0x14ec386887d1502) (w 0x25f21ddc5df015e 0x1c3443e80311d86 0x11de2ef80af0a76 0x1d141a78e59123d)) (q (w 0x7b405784770546 0x24ca23bc3bb0062 0x231226dc93f0932 0x39ec13a89b11ae6) (w 0x177c1ff81570ace 0x7b46cc84db89b6 0x2bc29d870d10fa 0x67c23b83bb0bbe))) (q (q (w 0x274a2bcc0310412 0x24541f5845915fa 0x48c40c827d15fe 0x22dc0ab8dbd0266) (w 0x8242bc8599924a 0x21f454f8a810062 0x177c057853b0e1a 0x3fac6cc45798776)) (q (w 0x11dc2bc8bcd0aca 0xc40f680af0776 0x248c7b788b48777 0x2b6c7148477962a) (w 0x7fc10582130702 0xc605780310776 0x1af4785829b133d 0x33cc3818d008777)))) (q (q (q (w 0x35e42c385a10b5e 0x3764370850909ee 0x1a3c32e8745069e 0x1c34644887c8af3) (w 0x3c2c2bc899f0e06 0x291a359c031015e 0x20fc71e8a631d36 0x1c0c386887d110e)) (q (w 0x5840b582831366 0x20dc4de8dce8fef 0x147437787030bde 0x177c15287f71ac6) (w 0x3eea3fbc473015e 0x1fdc4e68d630e06 0x1ace01880af0d66 0x1fde5408a9f1c8d))) (q (q (w 0x1bac3778b5b0e79 0xfc43fb887d0e1a 0x3c2c4de89ad1372 0x254a461c38108e6) (w 0x26f248ac9b315de 0x2a042b48e070702 0x147437785ef106e 0x230c4bec9151ac6)) (q (w 0x11cc05786b30702 0x9d461648c38062 0xcda4c7cd730fee 0x147c45a833786a2) (w 0x263c41b85ef0a12 0x3c2c49189ad1372 0x25f41c0865d0d1e 0x2bc46186b30702)))))) (q (q (q (q (q (w 0x2f3a359c03108e6 0x218c0ce8061094e 0x5c4213810b0746 0x3e8c04e834d0e8a) (w 0x22d42d98db10382 0x1a74662899f1202 0x7140fa81fd15b6 0x27320cec1ed0bbe)) (q (w 0x3ee44dc429b8536 0x11cc0ce83bb0536 0x44c644429b8bbe 0x1c0c386887d03fa) (w 0xc435981ff033a 0x323a089c0af08e6 0x5840b5828317aa 0x674381870d03ea))) (q (q (w 0x11cc01886b303fe 0x70a089c113015e 0x117c4e383db2016 0x3fac2d9812f1742) (w 0x1c0c38681130a3a 0x2bc0ff81f5033a 0xc435981ed08e6 0x2f3410485988227)) (q (w 0x67654f8a8103da 0xa8c6cc819f03bd 0x136a0efc1ed1dea 0x4c21d1c1ed0412) (w 0x4bc1ed8ba108be 0x179c2c383a31fd6 0x20fc0ce81df0a3a 0x1c0c386887d110e)))) (q (q (q (w 0x44c01886b3015e 0x4c4703829a8263 0x4c601886b3015e 0xe0456d84770685) (w 0x44c098820b0426 0xc605780310d66 0x44e4d282a5137d 0xadc1a782791f29)) (q (w 0x4c623087451fda 0x372420e83fd1861 0x3dac091882b15fe 0x5845058f930ede) (w 0x28442008a04833b 0x100441a41df9406 0x31ec1198cdb1b92 0x1dbc7b581230336))) (q (q (w 0x67429181df0146 0xc405781310b06 0x161c2f7887d06ba 0x1c34443883f0bd6) (w 0x3c1c4e9419b8e06 0xc4057819b1e9a 0x161c47e87030e1a 0x221c41f85ef0bd6)) (q (w 0xc405787030e1a 0x3d6c32a8442833b 0x177c1528131135e 0x17ac2c3816102d6) (w 0x4c479c8f4c8263 0x14ec3868887107e 0xe443e780310bbe 0x4c60b080af0506))))) (q (q (q (q (w 0x3be42798c6f1a01 0x113432f8e250926 0x28c09881dfa01e 0xc405785df0226) (w 0x38fa0cdc19b0263 0x48c1ca843d1cfe 0x19840bb8e41092a 0x55c051876f13a6)) (q (w 0x26fc7a6894b124a 0x67401880af0336 0x17ac2c385ef0a12 0x1c0c3868887107e) (w 0x17ac2c388fd0262 0x1c34443883f0bde 0xc405781310e06 0x4d40a08d768263))) (q (q (w 0x1c044f3856b1406 0x268c208419b8dde 0xfac3048cd510ea 0x93c5028a111256) (w 0x30dc75d837b1bee 0x9e448483a71e46 0xdb423482b705e2 0x26945738f71162a)) (q (w 0x5840b58a0312ae 0x2a7c59381310702 0x21fc53c88890fd6 0x66c3868887107e) (w 0x67605780311502 0x2c0c29180ed1169 0xb5422c82a7199a 0x184c3078c21049e)))) (q (q (q (w 0x9f424d843f0f56 0x182466a85590092 0x2b6c4d688631bee 0x27f47b581790246) (w 0xa0c4d789471356 0x29e41c0816102d6 0x1c34443883f10fe 0x67455b876f0146)) (q (w 0x221c41f85ef1c7a 0x2a04593819b0e1a 0x4c401880af0e32 0x28c3b78f6a81db) (w 0x279c4b18a03026a 0x3b443e870d0e02 0x1c32076c031015e 0x20ec5408b230336))) (q (q (w 0x3b42c385eb106e 0x254a076c031015e 0x77a0cdc9a515ce 0xe04076819b0146) (w 0x3b601880af0262 0x36645088e511211 0x4c64ab82a30aca 0x372400f81f51251)) (q (w 0x2334099812f02ae 0x7b40518be502f2 0x84c45c892a8337 0x6760f681ff0416) (w 0x221c098883f0179 0x44c381870d10fa 0x7b40cd819d1e7a 0x2bc2ef803101da))))))) (q (q (q (w 0x2f615289b88063 0x3b63368b951485 0x44e335866d0ce9 0x29bc3be82ff1aa9) (w 0x111a076c0ed172a 0x4c6240847b004a 0x159c13a8a6f1499 0x389c4e98a4118a2)) (q (w 0x14ec386887d164e 0x170c2e080af0bbe 0x3c94655419b8062 0x182435484810882) (w 0x147422f8b9514de 0x3b43048440833b 0x5840b586bd149a 0x298c0ce8a4c83bf))) (q (q (w 0x2c9c5c5883f03be 0x21fc43e888714f2 0x296c52087010e1a 0x5840b580af0506) (w 0xc42dd85bf0b82 0x4c43f88760833b 0x2e2c679847b0976 0x233a0efc70d110e)) (w 0x77c284851f066e 0x19743478a4d08be 0x296c305816102d6 0x14dce270b82))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,465523892125557326400555437718122614956036),(4,115465033918161135642271766),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,99135754459968184181366789),(24,76470203339304586449764439),(25,515044718533180521813973803150),(29,66800826099900788803485832),(30,68916889154720540321357977),(31,108313439338637),(33,108312164221061),(35,76171182104311845520310405),(39,4685909879624235917343),(40,19948973304261589441044484),(42,13208337187768711176199),(49,58337533764408135539343493),(51,1843368),(83,7379382259649973657732),(87,1139503072822435927),(88,3166850113202627106908418604445470220431294481),(94,8265010632668962865204),(95,108313439240333),(97,1843241),(98,389300641935207681905832873525591345864708),(99,14020088513050473963580),(101,14942214005765513011206),(103,633901773527655901304510947448),(113,76472859994746112286384281),(115,1376296),(116,14093884498192089227295),(117,11274821685),(118,487305287043602413890328299680920874065986),(126,8892402627796626940069),(127,520008285776957824850984591041064218583105),(128,1248986025796747394734326425294449235749904430),(129,871556941372119783321576857631),(130,76472823101264559185068073),(137,1657456611449176144),(144,5131999333136433150153901657497664),(150,76472859994752709825937561),(152,812186592599971416576866459718),(164,983027757818548728225922801668),(165,307041169708493860410606764060),(167,38387564200851427920691238),(177,58492684702407144246499531251719020567),(181,548888),(194,178283314408939000453610389508),(203,5192923329039607817578173281525813),(205,5132014176627663931417105619558464),(206,5132014176627663931417105619558432),(209,9298059812248247607377),(210,708130115659372115451963482134),(211,65977208004695),(221,14966907014),(228,106114013454486),(230,14093884491595489370191),(239,11053899719833473661961837481882002796399685025824),(241,68010268423848631332905102),(245,815239503753126021),(288,9445818463007429492910),(289,9445872500153832145056),(290,1135039063399309484),(291,13245334269153927553118),(292,9482495739884526026888),(296,120959433875609),(301,10773348923201055662084),(307,99517413433477),(310,810742502202318980),(311,1026915284316102788),(312,1026919682362613892),(313,1026919682631049348),(315,1324083581899038726),(320,95668787273862),(322,886398317425758372751909134373),(323,109962438058089),(324,32038674249289998237229062),(326,314474552120375782775898505247),(328,3449191),(333,23112682191818056478683196262543078090948192313376),(334,1031432078687019175),(338,1008912431551160473),(344,279807698175895012607363776544),(346,1769972931565568044),(350,13208337187768711503919),(352,84122707066913),(354,111225344837124888237309997),(355,102266259734690),(357,111225344864161882049978405),(359,14093884489946423287870),(360,107598678058756990325727277),(361,707149264137011320),(364,1080948033208762480),(369,3547423),(377,13577312602188096593959),(379,86441664311034065799340054),(380,1139533865859792992),(381,34897343890193226050383581456348010060269033422873),(387,860289795288826018),(391,711654512695975969),(399,9335079428127093784744),(403,12148039833),(408,68629144009654251201440942259461283910),(409,262470492037476332790507159556),(420,1085473625552068770),(426,14020097521899197530172),(427,8855301951524280041616),(432,12987070831177568362525),(434,107598678099293235598630948),(443,14020097521899533074524),(460,7748667836847487804650263450861598),(461,1270082716897075218),(462,126035017979635242799374362),(469,14905446626656480772125),(481,15237582624165011775561),(485,851279847053607069),(487,76473007690298640680870045),(494,125906229502109),(496,1139514621720789020),(497,38387896215219308503482400),(498,7084410015749225414812),(512,1022576860013929463194206322775),(513,105015240073375),(515,12987016787982040137801),(521,38388007003775639040278559),(523,9445872504553489531099),(525,106113409425558),(528,8296352310013454361379438493581316),(530,38387564200849228427763744),(536,80273342496835),(538,188022797295683),(540,905329640121639065),(541,887298196832829572),(542,896305396087570564),(546,1459208065542299652),(547,1459221259950268420),(549,9335083938325132976273),(552,1044961021121699973),(555,1026932878649892996),(560,8892199931175758929992),(561,77379554359460933263442077),(564,12148088965),(565,479135186964671475044916695920839860944902),(567,257522661479593917990119702536),(568,13826056326),(570,299612925157463746132130185248),(574,1720444885033402430),(580,12080840745),(588,4685981958111276752969),(589,15053020595190753755202),(591,923326993851793540),(593,14093884498192559104071),(594,932334193106534532),(596,115465033918169381509677135),(597,986377388634980484),(598,4706034071859284608583636526178440),(599,9335065931073785004166),(607,309520072249205632218578780192),(609,5903647236803349586055),(611,129661279064764051601522700),(612,13208413748962578186278),(616,1679508),(617,127558718431396),(618,725165861937610782),(620,66800826284575312567279752),(622,66497856775238581711151237),(629,272378244514564324466885181462),(631,1044931881915957381),(632,107599010140684363347304516),(639,7674777890300112265352),(640,10200981545),(643,11990861078954968186946),(646,125355600846953),(648,8412706200042643718297),(651,126035128835749417312296977),(653,14130714927699797540944),(658,11140587543),(659,6815166954715201037145109479039009),(660,2271892347914856037619194541916176),(666,77380144857966262764306577),(691,104464746012825),(696,2515281262251981717995589676318748),(697,139103321890969),(700,42041723994447319838244682730302087200),(701,114852565098911131977089069),(702,15495837029652341907482),(703,9445746390018014355616),(725,633901772974145481704836685876),(730,5645361291824506896504),(748,15034212510),(749,11275280449),(752,309519165997544756919495245870),(761,228706539700328),(762,1139534415749677217),(763,12655038458795221901406),(764,1139534413736198289),(765,1693419988130259017),(766,869298644079460476),(778,9445818439364506828960),(788,12080971928),(805,881448370657337264746679836677),(810,8276094662233603991441753449431069),(819,13503584177088541343783),(820,933444573054567718107344601165),(824,210015244607582),(825,14020088509751603200059),(837,13429734148748914294828),(838,262472305979671133941301526556),(846,1139514613868953628),(847,1135039063399170220),(848,1135037413527748780),(858,13503584177088541343790),(860,16108085454),(861,16040706222),(863,1802309),(865,869283245211238424),(866,29319919527921814218211350),(878,1026931228107145369),(882,38552155635218873274292905782212264088),(894,15385134060406556999730),(901,14905527723889661870132),(905,5866753749205753413758),(906,115465033918148489311936534),(924,120959433679001),(937,113945944521174806136946767),(938,869298093987987615),(939,1769950938648330244),(940,1787965337157812228),(941,4612122917624860639254),(942,1751958533056086060),(943,1823994134176776196),(945,1842008532686258180),(946,3514711),(947,14352044320389790793794),(948,38388006895683748747452445),(949,3547445),(950,15237560107816880586802),(951,120959769190533),(952,3252489),(953,77380587521253593445548056),(954,3137895),(955,139101174407316),(956,990906280721301637),(957,3547409),(958,14499618272979467206722),(959,3252501),(960,14757530380152145592326),(961,139101174407321),(962,3350807),(966,3547417),(969,2892061),(970,105565935476894),(971,3547421),(972,120959433875589),(973,12618144951404268347417),(974,14093884498192089202719),(975,3252517),(976,3186983),(978,3252519),(979,108203030288100962368938063),(981,3350823),(983,14794766178158820032578),(984,14942340130748496445506),(985,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(988,1080962875139153972),(990,7416311779893550694533),(991,1013416029299212421),(993,3416373),(994,266401423530833523479219857332663364526229284976967724),(995,138549069316191),(998,3252537),(999,3350841),(1000,126035128804232467466305562),(1001,114852565098911131977130029),(1002,4612231016111485501508),(1005,113945944408574368682729504),(1007,76169742915970285777748092),(1009,8892168410377017901201),(1010,2695489),(1011,1013420430030217349),(1012,2251609936497299083896645445173292),(1013,3547457),(1014,15053034108739421585474),(1016,3252549),(1017,2990405),(1018,3431418694817707868166),(1019,124826276812127629019258942),(1020,3252551),(1022,113260906021007),(1023,3481929),(1024,16040648878),(1025,129661795582611912733114394),(1026,945894394409481280728995782750),(1027,14610298737421724516418),(1028,3318097),(1029,9445602263832808669344),(1030,80273342496875),(1031,756685010740740136),(1032,1026900988382969956),(1033,900800198816596040),(1034,10671595667),(1035,1044931881915711623),(1036,864771401797632064),(1037,1013416029299327124),(1039,83570937307177),(1041,103366241001619),(1043,1134987379439861884),(1044,80273342496894),(1045,1080944183911415920),(1047,80273342496854),(1048,10738671763),(1050,80273342496870),(1055,3514721),(1056,684627416702812184),(1059,14093884491596093415511),(1060,3449189),(1061,36574286156397526311796772),(1063,9482639885309171630216),(1065,59242825969388527861694524),(1066,3481959),(1068,15369732297),(1069,1008886589873487968),(1070,13208337187768711651407),(1073,810728206269186100),(1078,59485062437019034444379781391863300100),(1079,3481969),(1080,657604719426961424),(1081,1013398437112299536),(1082,1720444882952609823),(1083,1153060609002791112),(1084,38386973832971928358608918),(1085,36574286151890077655572502),(1088,3088753),(1089,106114214781063),(1093,864775251229179968),(1094,1085493419378811016),(1096,13023964333070359429180),(1097,1026920232118288521),(1101,84122774044798),(1102,119860593524856),(1111,1044961021658767556),(1112,126034796825896133218549796),(1113,124825649627337670324174870),(1117,125907571515539),(1123,1153027620096696473),(1126,87971199082632),(1130,13208440776058035019846),(1132,756688308402987032),(1135,110513066672275),(1136,887298197302730884),(1143,1139536612960870564),(1149,14020088513049668231213),(1155,84122774044792),(1162,8855468572614253740084),(1166,14020097521897922011165),(1172,711649014467035166),(1179,9334921779597931872280),(1184,37783433336941040001228877),(1186,4612231011163079073852),(1188,92367097765961),(1190,1135032458544029763),(1191,9445872508401713119436),(1192,8412620620652728205460),(1193,125906229469332),(1194,77379812613877415105822880),(1196,940942028867007175288410374204),(1198,114861087508177387602190381),(1200,37783396443450693290524704),(1202,905298849701363728),(1204,1720444882952626235),(1205,7416248718502241697832),(1207,1693422187489140809),(1208,1139516820744937641),(1210,13134545706772720951337),(1212,140754468380829),(1217,25636462686),(1218,855787295844065427),(1219,8892344063958369771656),(1224,131954818482281),(1225,314470925933311835585707712529),(1226,9335137994714801275044),(1246,900818887359651892),(1259,70125113858433385780805764),(1261,99517144924293),(1263,131949516365925),(1265,138553766912117),(1266,936859236700397701),(1267,125356406153333),(1268,21104030009139818081447655068085469228),(1269,8412616116501197168692),(1270,9298185943824139755625),(1272,389300641935232441916208542080267184160785),(1274,7674552683927042113669),(1275,125906699329705),(1276,1139543209829220512),(1278,810732055700734004),(1284,1157564208629153856),(1293,1157564200911634496),(1301,77380144857966263972266129),(1308,8264880003536931782708),(1314,1134991228871409788),(1320,1139492078041432116),(1322,869299742987010207),(1323,1711506404651393084),(1324,9445602257235269116061),(1326,633901471333153050184327233708),(1333,12618036868861838114889),(1334,12618036870511105556559),(1335,13208332683068834390054),(1336,846776247090651269),(1337,1720444885033271358),(1338,1720444882952806462),(1339,103367843513964111937658905),(1340,3416421),(1341,2353039321721917269672125079879748),(1342,12618009843414641926169),(1343,8265010639265696841756),(1344,3383639),(1345,12654934852911363571780),(1346,255044061059611549399232200712),(1347,3416445),(1348,3121505),(1349,309521886338974382107604516896),(1350,37783433323428041827393568),(1351,564555066070044689668406050948),(1352,14093884496544566927422),(1353,9445602263832338890897),(1354,544759509646406076895413289100),(1355,23386847569632150088803163044079612092985289400384),(1356,8302039248048467902494),(1357,1540282755446104086),(1358,96718751334932020552007711),(1359,3383679),(1360,3137917),(1361,314474553190408551085338230815),(1362,13490094213),(1363,38388007003775089955758153),(1364,3121521),(1365,2576175539736601708340871393149008),(1366,123705729687688),(1367,9298240004618901356740),(1368,869282149525799048),(1369,13208364209916567396422),(1370,3137913),(1371,14765432985),(1372,725145517147291678),(1373,2271904730338006202848682145497134),(1374,869283249036984350),(1375,9335137974920974426265),(1376,38387896273767753061204000),(1377,1724931989905735712),(1378,2941271),(1379,1062975419631304873),(1380,29319919527919614859722784),(1381,9445818439365111021737),(1382,15101173961),(1383,869298644079460514),(1384,869298643609600157),(1385,1026943868463816800),(1386,869283249036443676),(1387,38388006967746293205008422),(1388,57429843203460139597349006),(1389,84122639171612),(1390,869296994543542434),(1391,120960038019220),(1392,9445818439364976648352),(1393,9445818456959310438560),(1394,130870499888153826834022420),(1396,262470492037476336092465086468),(1397,84122639728692),(1398,84122639777844),(1399,1080948033208582196),(1400,86871620378757),(1401,262470492037476332793191841836),(1402,12617949331),(1403,1139516821281816738),(1404,1153060607593291957),(1405,40047618319549739266985636106962485401),(1407,104464947290247),(1408,124826276816636177120157769),(1410,77380587593332631719485585),(1411,5866771764703841648776),(1412,16979828889),(1413,2576175539736601690325922993635408),(1414,76171182140357687318487176),(1415,80273342496888),(1416,120959433678995),(1418,16980025501),(1419,104465350074518),(1420,1026924081684324520),(1421,725163659089330240),(1422,1153060609002873020),(1423,8560158547195238596744),(1424,1153060605445120093),(1425,3449209),(1426,7464483874264993413778714647134256),(1427,3383655),(1428,1153045214430232671),(1429,1720444883154198590),(1430,1153045213624926301),(1431,12148121748),(1432,38388006967746293205024816),(1433,37783433305411991298629661),(1434,9445818439365110866080),(1435,77380587593332631719485609),(1436,115465033918152339079282710),(1438,314470321470415540720478142508),(1439,8892235973167320187016),(1440,633901471333153050184327495884),(1441,9445872482559699689625),(1442,12986944719391476154397),(1443,9445746396615218036881),(1444,106389051217826614903808017),(1445,905311496300576913),(1446,14020520860264573075516),(1447,97318054715526),(1448,905311496569036933),(1450,127558718398628),(1451,3449175),(1452,12618036865012607426579),(1454,3449161),(1455,1076487868250661060),(1456,257520848017045989606123896840),(1457,257520848090832965900962103304),(1458,1049450876786745509),(1459,125906699329709),(1460,9445602257235269124253),(1461,9445872482559229968544),(1462,1139514621721690274),(1463,13154549853),(1464,309521886338924839761984585760),(1465,1802373),(1466,63145550647122476797166260155119534116),(1467,12618144956902162448454),(1468,8560081976655388745861),(1469,7047444454062500708488),(1470,14020097521899197399100),(1471,309520072655047512638869700640),(1472,108202919607636519910301769),(1473,309521886338924840862301519904),(1474,9445818439364976591008),(1475,1544788004811014176),(1476,114852565098911132782436397),(1477,3514697),(1478,77378373754332164943773841),(1479,12987016787982039646225),(1480,14093884489946221633567),(1481,12617801780),(1482,13208364209366677250121),(1483,549697972062271710891632468118),(1484,114852565098911131373248581),(1485,812158791918094542103326015496),(1486,99136086640987943144570948),(1487,14020088509751603462227),(1488,113949375732661156743553094),(1489,869296994543485073),(1490,279807698323500492044639010848),(1491,1139532766213562525),(1492,12617949317),(1493,2576145825245690521095919175467039),(1494,1540281106178498585),(1495,864776896871931929),(1496,1013420428419653785),(1497,12987070831177568067609),(1498,58337681405923517195919520),(1499,7121298999746992791697),(1500,38386973855493775927328800),(1501,1212509),(1502,127558718095493),(1504,8117414157133750182035),(1505,62870636653085369849487502),(1506,29319919505397767626555414),(1507,72845455256526777146785932),(1508,92365487071272),(1509,716158662482231443),(1512,1139534413668794489),(1513,99517480583325),(1515,8191075032088595030158),(1516,2535603292888472296343974051045405),(1517,126035128867289459990429732),(1518,14020088513050473963612),(1519,14020088513050473570349),(1520,12986944728738600427593),(1521,99136086640987943144554504),(1522,905316444572688532),(1523,96718234826099057001496593),(1524,7084252354570109820981),(1525,1540298698834763846),(1526,9298023809293577584788),(1527,314474553079800153585719427120),(1528,14765162565),(1529,14093884496542821785631),(1531,9445872508401712857269),(1532,13208364209916567248966),(1533,15200585535083281694728),(1534,1085491218207752349),(1535,76473007690307987804799135),(1536,99136086640974748803276808),(1537,4686036011203080994878),(1538,999895335282401430),(1539,869291495843684413),(1540,6641539505101927538740),(1541,1153045214430617760),(1542,14093884496544566927454),(1543,123314603042287727034376258),(1544,2150128559605231334346751075393563),(1545,111225861422538290866479152),(1546,314470926191642825358326612016),(1547,13171538285660035973180),(1548,1153027619224289430),(1549,111225344864159682825683021),(1550,314474553079809160784370073648),(1551,980486898419931577271290789954),(1552,886453928013460644046087454726),(1553,13154820249),(1554,99516540985477),(1555,1657386792460812336),(1556,15369576596),(1557,99516540985494),(1559,869296994543140880),(1561,1013429776953188487),(1562,108203546882508916916019270),(1563,12148048025),(1564,9445872500153832251552),(1565,8892235973167319941255),(1566,38388006895683750760792096),(1567,2109625643747786017824911181217800),(1568,125351909728297),(1569,77380144848956865694474416),(1570,87971199107205),(1571,14056855885013754445856),(1572,1540298698834763798),(1573,12617949337),(1574,139102985756733),(1575,12987079838376621506589),(1576,106115690905630),(1577,9445602264932722991264),(1578,59545574077252983581696132),(1579,1026918033095172228),(1580,8781442908838572581009),(1581,869294243817963548),(1582,4686036011203080978492),(1583,3088727),(1584,14093884498193834369086),(1585,7674777890300112208007),(1586,14765432989),(1587,210564597842024),(1588,36574286156393677283016726),(1589,12987016787982039638033),(1590,29319845718422569682706454),(1591,16980222153),(1592,9445818456959444811977),(1593,855787295844065437),(1594,107601666485341776270606372),(1595,226507516444776),(1596,1153060608667295932),(1598,103366240952467),(1599,13208364209916567396390),(1600,120959769223301),(1601,66497856896837421320347796),(1602,515043811359123902082040602744),(1603,1026940575633997924),(1605,1067447680156934276),(1606,106115690856478),(1608,125907571744921),(1609,5756068777312087449624),(1610,1720444884831576111),(1611,4228177943),(1612,106113543643272),(1613,108202919607636519171989542),(1614,549697367230418014353709252753),(1615,6383334645262242160775),(1616,16980385940),(1617,314474553190408551085539557407),(1618,9298023808193663434908),(1619,125906229297285),(1620,29319919527919614859411478),(1621,1324083581899038729),(1622,1153060609002537133),(1623,8892344059559182352544),(1624,87971199090823),(1625,38388006850641155605127193),(1626,9445872497403912102053),(1627,12617996332616565071891),(1628,3137817),(1629,115758115495227372037423126),(1630,125906229338245),(1631,38388006954232195318513696),(1632,14020097521898996146236),(1633,269902967459890680502558244892),(1635,76171182081789450612244640),(1636,14020088509750529450013),(1637,1720444882952527919),(1639,2271892346101135253292025345753104),(1640,3969690555134157295794631275832246199942234148),(1641,13208337187768912715823),(1643,99135939067026007887781958),(1644,107598678076773038438522948),(1646,139101174407332),(1647,1720444882952659003),(1648,1157494381789184064),(1649,1720444884026400827),(1650,869298092913451057),(1651,99135754491495030974652441),(1652,99140034244223016463048712),(1653,1044928033289609351),(1654,108312969494662),(1655,1026913082473914473),(1656,9445872501801958678696),(1657,36574286156395326885986336),(1658,9297974246605583335548),(1659,711647912471830561),(1660,36574286156385979761983496),(1661,8227819882754733834302),(1662,68623971425745345577507974570825662468),(1663,14905541226988472623148),(1664,981897982156111924),(1665,107602515179684354985713700),(1666,77378373686773222730834065),(1667,72845418376549429549342860),(1668,2271899778577775274351287710793772),(1669,277332120402588641210264829996),(1670,881479804979361701180442714210),(1671,119860593524822),(1672,1153027620096835759),(1673,1153027620096835743),(1674,12618036865013211799574),(1675,115457101809203891151839319),(1676,99135754586070623149162501),(1677,12953493661),(1678,139103053660280),(1679,1153027620096835647),(1680,1085487370991116408),(1681,125357748551812),(1682,125357748822163),(1683,1134993975838253151),(1684,314474553190431072933779046432),(1685,314474553190431071832119705631),(1686,104464746012807),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1689,90719642599558),(1690,111225787599528250737033264),(1692,99515802632220),(1693,106115020120092),(1694,72845455265533976401526924),(1695,13614134027244725207072),(1696,14020088509751603462235),(1697,8560226109437932347527),(1698,13154820243),(1699,846776246016049180),(1700,711638567697113118),(1701,1720444885033402462),(1702,72845455265533977341075596),(1703,869283249037230108),(1704,107599010100150317097787465),(1705,12027664488512367419431),(1707,13208620915095327490118),(1708,7674638256168252850309),(1709,231455318769768),(1710,12987079847173117173777),(1711,2535541389237231520466240081747990),(1712,12986944728737324933137),(1713,36574286196927723666481184),(1714,3088737),(1715,1026920232118329476),(1716,2535588431865492539136796390588438),(1717,309521886338974382107604000793),(1718,139100368904345),(1719,1139543212715417820),(1720,67103094659984316997820566),(1721,124825428261900238379884582),(1722,12751003671),(1723,905316444102901908),(1724,1153060609002873052),(1725,87971198992517),(1726,110511657263237),(1727,9445746389468392456351),(1728,7708226811039982178460666096820289),(1729,309521583664748079433361129501),(1730,87971199107219),(1731,905323041642455173),(1732,8276094665860639745236720700375072),(1733,36574286156395327020204064),(1734,689132665597624446),(1735,1013416029299310728),(1736,14020520895449146540148),(1737,59244043571592082783936616),(1738,299616552193190517849530302481),(1739,106114013454489),(1741,4686035998005518393373),(1742,76471679385107148007719047),(1743,1026920232118288516),(1744,720663361822457991),(1745,38388007003775639711350813),(1746,14093884491596093440062),(1747,15089828501747556081668),(1748,896311993962717318),(1749,8855162322339282550812),(1750,1022653929551479262814497652823),(1751,9445818439363701506207),(1753,5903665252851260727429),(1756,9445818464107209556049),(1757,12618036868861838041110),(1759,104464276201511),(1760,12986944727638752878617),(1761,16980385988),(1762,1139543212447015076),(1763,129757943210185),(1764,110511657263239),(1765,314473646385412920766806753312),(1766,12987016787982039588881),(1768,15827815375333310595089),(1769,9335133471317990735896),(1770,12986944728738600050713),(1771,9335065933273747693721),(1772,76473450484245892672528553),(1773,125908846977172),(1774,1031445274437263513),(1775,114852565098911131373150253),(1776,299616552525231912275813851165),(1777,1139534415548391605),(1778,9445872508401713160345),(1779,111225344864159680946511889),(1780,14966956190),(1781,1712333),(1782,815239504021627030),(1783,38387453493361538668937248),(1784,99516138307731),(1785,9445818463007429746864),(1786,227055661408323),(1788,84122706968709),(1789,110511187476613),(1790,77380144799400225215422617),(1791,1031423831812808851),(1792,131954818097257),(1793,8892375602350102446216),(1794,7121294492298605027490),(1796,927845987111796879),(1797,197370458308712),(1798,12986944728737324982289),(1799,8560226109437798326425),(1800,99517413400709),(1801,14093884498193632993367),(1802,31133566520765789206003734),(1803,309521886338924840860489351197),(1804,12987079838376688615455),(1805,5645374791625588056116),(1806,106114617516182),(1807,314474552969101674194794111049),(1808,1031430430090764457),(1809,842260551560233107),(1810,16980336836),(1811,10603995231),(1812,51082871952001188873076752),(1813,761196308224704645),(1814,623959260964874247130946543638),(1815,109963310866579),(1816,3579082729299630088217),(1817,1720444884026613847),(1818,115465033918161135172050969),(1819,9334867745748991246400),(1820,2576128491667288936085707345477676),(1821,9335137992509133160472),(1822,1585320401457225760),(1823,1044931881915850887),(1825,132506520494249),(1826,12987079838376689066064),(1829,279807395833728110513388732462),(1830,314473646385412919117069566022),(1831,111225344855152481960271920),(1833,14093884496543895789647),(1834,14020088509751603191861),(1835,14093884498193834369118),(1837,87971199090711),(1838,5829873742162616893465),(1839,124826276857169123925016614),(1840,8892362064611037724836),(1841,1085493417432424617),(1842,5192871331931180512407868379775136),(1844,115457101755155197461012511),(1845,8560320667435773526149),(1846,107598678076772488547999780),(1847,7416383844085530919065),(1848,886453928013460644046087454743),(1849,8892344063958369771673),(1850,9335137994714465509540),(1851,761196308224704657),(1852,77380144848953015792959657),(1853,106113812054046),(1854,1085478022457639057),(1855,1085469776657326242),(1856,262474421489161483201370275844),(1857,1013398437112578076),(1858,105014904504479),(1859,886453928013460645695354896390),(1860,106115691282594),(1862,8264902534729476866100),(1863,6678405983748827086872),(1864,8597088060841141239860),(1865,77380144857960215047700649),(1866,77380587377136757714043042),(1867,435805977069390284529203339410),(1868,5192923329040899386955890381103200),(1869,562167573757449070928763217237075194036264),(1870,12987016787981905371153),(1871,477901681024119832446497931414),(1872,633898146196718174561992450217),(1873,99516742074432),(1874,76473450488728050480783522),(1875,104464947339399),(1876,42041723991981111645895754417427464344),(1877,9335065917327406284959),(1878,626455695254534937466092306496),(1879,626455694996226473390339440704),(1880,69218419633349396719222920),(1882,1008893737839919200),(1883,5866749245605119295512),(1884,14093884496544566591535),(1885,774710406245769369),(1886,14093884491596093481022),(1887,96218610131094),(1888,5131922579947303091869184766943368),(1890,945897415875457571913424764975),(1891,108205022752643601323040792),(1892,70126110063690805383889065),(1893,10884056434532395089986),(1894,2150158270771006118235230095859718),(1895,1085498915863208110),(1896,99135754550044025355288644),(1898,9445746381769663594653),(1899,9445602253386978402457),(1900,123705729687700),(1901,87421308928120),(1902,2251617368972795316747496375877660),(1903,7084410011350776119444),(1904,103670075013913113367658534),(1905,13614260143428863828028),(1906,716156463525953656),(1907,1013429776952729720),(1908,9445818456959310102673),(1909,1013432525396369528),(1910,5192923329041194462796328870584482),(1911,761192459464155256),(1912,62870636594528677679530000),(1913,1139543212245655772),(1914,1139536611148849264),(1915,125908712800453),(1916,9335097462316812542088),(1917,7121298999746992775313),(1918,6235688627930359955582),(1919,9297920205609078169724),(1920,34155954870289456265691158),(1922,1013431426018943123),(1924,594282856124284704547885072516),(1926,1044945627622998150),(1927,108203546837467422882717769),(1928,314470019275912684101796749334),(1929,68915007406661793318207588),(1930,1062975419631083653),(1931,126036604642849102045700197),(1932,1134994527406293116),(1933,103670923627195846659727454),(1934,9445602257236141539471),(1935,9445818456959310471328),(1936,626470506219138695160124350600),(1937,900804048248143944),(1939,127555161366691),(1940,1085498916937015470),(1941,76472970675210550382428190),(1942,9482765930569507987520),(1943,7121289982101303845009),(1944,65977073721375),(1945,9445602263833278513314),(1946,206716307046453),(1947,8560194570494699405457),(1949,34156213156237184156049425),(1950,7084310920612691902528),(1951,5192923328738999991462707684802720),(1952,9445872482558760181905),(1953,5132036482521614609736889760186520),(1954,1080989262948409417),(1955,905307647540011128),(1956,9445602264933595472041),(1957,11275280437),(1959,1080956277666685030),(1960,1153027619224281241),(1961,9334921801040624165026),(1962,981897982156275784),(1963,5192923329040124520107159407894690),(1964,131956697145449),(1965,1080984867116548148),(1966,9335137992515240870041),(1967,720663361822556296),(1968,9445872508401713119441),(1969,9445872497402972487837),(1971,77380144830928721678827695),(1972,115457101755155196991250463),(1973,8117297059694409482372),(1974,1139536062601142440),(1976,1139510223205318804),(1977,1008898683628757088),(1978,1080956277666685031),(1979,92367433441385),(1980,12885336089),(1981,125352782274665),(1982,1026919679208005684),(1983,98966248038465),(1984,103367253227169749989515346),(1985,716155363678781566),(1986,1026904286045216792),(1987,9445872497403442348194),(1988,125355265302633),(1989,125357748330601),(1990,1080989265834221673),(1991,1080962874736451636),(1992,1044961020786155689),(1995,9445872497404247261236),(1996,8302034753246746378385),(1997,684600476050317336),(1998,60452526669360484243980304),(1999,120959433744517),(2000,1157564208629399648),(2001,8117414157133615865989),(2002,68009715161141307633746065),(2003,348491185451032967698621163156408831516736),(2004,71637415128336662732808358),(2005,1747451636101980164),(2007,139103590686921),(2008,6641535013599545688116),(2009,99135754496000829826842632),(2010,864790094703173684),(2011,1139534415548391612),(2014,500914421684384458613345004665379018375214),(2015,1540300897656692758),(2016,864774699459452952),(2017,7748727287287300584275039063040065),(2018,626465670073034787282376908864),(2019,1008890439170834528),(2020,62870046294216368882516103),(2021,139104395993248),(2022,1139536065151467720),(2023,77380587377129060528570528),(2024,633901773564544897397174902880),(2025,8892235973167320187033),(2026,990876039654703224),(2027,103366241132713),(2028,1008905280698449985),(2029,1080947481573720117),(2030,900799098364567561),(2031,107603142589665840122880101),(2032,11275534389),(2033,140754468479133),(2034,633901773564526866505185640607),(2035,1139543211976958105),(2038,9445872497404247654562),(2039,1008889887535661109),(2040,108206240237746418235400216),(2041,348491185451032967699137676494072326668440),(2042,139101174407331),(2043,475420965131558622090211917888),(2044,105565196853273),(2045,1139536065151492296),(2046,990880988262350980),(2047,9445746396615620960409),(2048,98964503207961),(2049,6641530511650326749316),(2050,9445746397716005101769),(2051,9335137974922786513058),(2052,9335137974920974377105),(2054,761195758737367185),(2055,1031438677367398553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724843 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298a151c45f1499 0x5ac14d81df0a3a 0xa8c52d860b02c2 0x2bb44a941df8b82) (w 0x6740ef87031372 0x67601885c1015e 0x11ec213843f0539 0xa8c62881c915ee)) (q (w 0x17942e1819b13a6 0x1c0c38688871716 0x16e40ab8c0512fe 0x2bc01885c11c4e) (w 0x233a0cdc19d03da 0x82c109891b201a 0x17040578e270336 0x26e20cdc19d0062))) (q (q (w 0x84c56d8e29162a 0x66c05e89d30416 0x170405785df033a 0x2f9205ec0310b86) (w 0x87455888cd0e26 0xe04576419b8146 0x66c0ab89d302ee 0x2f47138a110146)) (q (w 0xc605780310b82 0x19847f68b371d91 0x2f62bc8745069e 0x2f40cdcdad11e1) (w 0x14242c38e9b11c6 0x20fc2f785eb1c7a 0x21f444388eb153e 0x235c0b5835d1e6a)))) (q (q (q (w 0xa0c47b88dd1f36 0x374a0cec031015e 0x21ec20088e3167e 0x1c340a0805b10fa) (w 0x23a413e870106f6 0x4a447589f71082 0x24dc1ea8f5308d2 0x23747cd88d711b6)) (q (w 0x77e01880af11ee 0x23ac54f89f90335 0x3cd40ce887d03da 0x23747cd88f703be) (w 0x12420cdc03111ae 0x66a0cec65f089a 0x197c77c41df8702 0x3a6c2c884748537))) (q (q (w 0x4a4420429d88be 0xdec58b827d1ee2 0x3ada19bc46911ae 0x50438a88d31d4e) (w 0x2a7c5408469066e 0x2cf41da8410866f 0x20fc2f78e3d0202 0x1c3444488870fd6)) (q (w 0x1cfc3758a6d0d62 0xfac39e8b2b14ea 0x2a7c66f829d066e 0x23b40b582831502) (w 0x2bc58a88d10336 0xc40ef88db11ee 0x1bc23788e28203 0x39d477c843f089a))))) (q (q (q (q (w 0x1c0447482630cba 0x40443e870d0dde 0x23c405781df11b6 0x40601888eb0062) (w 0x23a4380840118ed 0x3cec45480a10536 0xa7624c86a511c6 0x23aa1a1c7010e19)) (q (w 0x236c47b8101053a 0x66c01880af03be 0x1bdc2b1862a8203 0xc47bf819a83bf) (w 0xc47cd8100853b 0x234458a829c8203 0xc40cd81010416 0x2692080c3870063))) (q (q (w 0x14242c38e9b017a 0x20fc2f785eb1c7a 0x279c386887d110e 0x268405782830af2) (w 0x2a7c6d640bd928e 0x393422c819c8337 0x1bac37789e70142 0x2e3c3868509116a)) (q (w 0x66c41b887d0bde 0x2f44d98425134a 0x2bc08089b9133e 0x2f408089ac817b) (w 0x23c04d882a817b 0xc41c680bc8203 0x17048008030817b 0x1d1456540bd817a)))) (q (q (q (w 0x249214ec3d51ea6 0x3a8c0a081451d5e 0x4540b343a38e32 0x15bc1568e8100de) (w 0x15543c68a810cc2 0x31a4444887d137e 0x398208ac70d10f6 0x45438089c504c6)) (q (w 0xf345b68e7f04f2 0x1c64751829d0746 0x1cc436b8732876b 0x2064380827d022a) (w 0xdb44fb8129138a 0x240c62783a3076a 0x11a4018829d13a6 0x2f458a87191d46))) (q (q (w 0x17ac2c38e3d015e 0x21fc33b88b0822b 0x1c04304870d0e66 0x33744fb824f1476) (w 0x161c08a89cd07aa 0x45605e80af0bd6 0xf5414e89f71475 0x1bbc380856b0746)) (q (w 0x20ec5408b230e1a 0x1c647518115106e 0x45605e8031015e 0x2904026864b0309) (w 0x2a040cd81670ade 0x1bdc2aa878d14f2 0x31a4444887f10fa 0x136291851d0e1a)))))) (q (q (q (q (q (w 0x1c042b585f71481 0x13602686eb0dde 0xdec399827d1e11 0x4a4127804d0282) (w 0x3d4c66e89f7021e 0xa0c1ea877712e2 0x2f423486bd0062 0x17ac2c385ef015e)) (q (w 0x1c3438089c4809b 0x66c050887d0536 0x1344e989bf116e 0x4542f7851d0a46) (w 0x2f438c8ea3015e 0x1c044fb8a40830b 0x2c8c4e9870d07aa 0x61441b883b0336))) (q (q (w 0x45605e80af022a 0x2294527883f0099 0x25b44e48983053a 0xe3405e80af022a) (w 0x4a4414404d8062 0x274c2348e371106 0x197c5aa41159c4e 0x17041c68114830b)) (q (w 0x2bc05e804d022b 0x56c7c1404d8062 0xed67428ea68747 0x26ec4f0826319b9) (w 0xeee386838d0e02 0x1341dd8df510f9 0x13605e8031015e 0x3a8c4e3829d148d)))) (q (q (q (w 0x2f4057804d0e32 0x15bc5d6846a8777 0x1f6c0a28a81107e 0x358c499887d110e) (w 0x1c0402488830e1a 0x27dc0948a35106a 0x271c52683d50eee 0xeec23480311486)) (q (w 0xe3405780bd009a 0xc405781150062 0x66c43e404d817a 0x4561c3869c817b) (w 0xe1c4918f2f1169 0x7b40578ff9022a 0x83c0fc82050422 0x34e208ac031009a))) (q (q (w 0xdb45d788f91106 0x7e408a83e1162a 0xc40268211040a 0xe1c7c74031815e) (w 0x2a0454f8b38809b 0x23ac31e88f0822b 0x271c31b89c48777 0x11c4637801887c3)) (q (w 0x403c712849309e6 0xeec200c44d0146 0x11063198f591c02 0x3a947ab86bb0dc1) (w 0xd3c3a2827915ee 0x3e241f080a3167e 0x2bc01886331f16 0x35e42d7854c8887))))) (q (q (q (q (w 0x376480486e109ee 0x3bd4347834f0e8a 0x190c4df446b8d7a 0x1004235846f938e) (w 0x18cc05785df0886 0xe1c7be44438062 0x3e241f08f85053a 0x110e2218031015e)) (q (w 0x13dc23acef70c39 0x1d146ec86e110ee 0x18cc237868f069e 0x154c7c08e3288ef) (w 0x1a3c6e3847689b7 0xc431980af0886 0x11de094855a8887 0xc422183811ef9))) (q (q (w 0x18cc05780a31e42 0x13de0188f891f16 0xc427b838d1f09 0x190c50844f78886) (w 0x190c4d2453b949a 0x190c471454d935a 0xe042a6456391d6 0x3dfa2b2c4430062)) (q (w 0xc431985650802 0x110e05784f70886 0x2db473f82790551 0x110c13189f7079a) (w 0x18cc05784f71dea 0x8fa221c6bd0062 0x3e4402644f79d76 0x3d647008441089a)))) (q (q (q (w 0x110c0188633015e 0x173c3798a6a8063 0x13654f8a8117e6 0xc44c683851351) (w 0xc44c689c3020a 0x10fc6e140af8bb6 0x8dc303850908f6 0x153a082c45f0b4e)) (q (w 0x3ffc3038deb0bf2 0x110e4b385a7046e 0x16aa057c067015d 0x1ee471a8923044a) (w 0x12322b2c99f1372 0x23da2bcc49700be 0x3f4474c458395da 0x166601889c31412))) (q (q (w 0x21f45938f0f1465 0x2b4c50085ab8e1a 0xc45168a250e02 0x107465a82a68bef) (w 0x37247448419082a 0x3dac7e3827d15fe 0xc44e1895f0ede 0x2a9442d460f8146)) (q (w 0x28c0bb815902a6 0x1b427c848e8c97 0x3f1c0b4827d08da 0x257c5b5864b0aae) (w 0x19d601882f90146 0x3f1c57f841d1b91 0x17dc30786750c96 0xc44e188e70b32))))))) (q (q (q (q (q (q (w 0x3fec7d3441d815e 0x15cc2ccc0311412 0x2cdc57d45f79fce 0x183e33085430ae6) (w 0x169c7f3894b0bee 0x3fca2fbc0311412 0x282414e85a711ae 0x17dc46e88d70062)) (q (w 0x37922fbc41d015e 0x382c787464b8e8e 0x27144df870113a6 0x17dc7ac864b139a) (w 0xd5c5474675883a 0x206413e8aff0f2a 0x87c11a8f6b0246 0x28c239835d1e7a))) (q (q (w 0x192c4a585a70ede 0x267c09a8f6a86af 0x1dbc325894b06ae 0x169c05786750146) (w 0x3fc21abc5f7083a 0x253a33ac7011c16 0x1d1c2d3869d98de 0x237447b86a50cea)) (q (w 0x3d641ab88e911e2 0xa721abc41d0bee 0xe1c4d4441d92be 0x2bc4e1841d0bef) (w 0x251a20ec03106ae 0xa7475446759fea 0xe1c33a8fed02c2 0x10742d380af06ae)))) (q (q (q (w 0xc5a354c0311412 0x2a5c49280d7080a 0x3e1c19c89d314ee 0x29bc35182750b32) (w 0x282405789bf172a 0x252c20e85a70062 0x1c3443e8b271502 0x2714380835707c2)) (q (w 0x3f7c5af45998d52 0x3e1c19c8e930dd2 0x19842a18387133e 0x1c3443f8a790b32) (w 0x252c4e283e10e02 0x282420e85a70d52 0x10761ab80af0062 0x28b450087010b55))) (q (q (w 0x21ea2ccc031144a 0x16ae3808b950e6e 0x1aa64d28f0f1365 0x1ace3a385a71f2d) (w 0xe1c3598de30d51 0x1c04386887d164e 0x3caa2ccc5990b4e 0x280c52084990b9e)) (q (w 0x166601885991476 0xe1c4d483d517ed 0x1aa620e83570062 0x72475a84690bed) (w 0x31fc71a8275125e 0x2a7c3548a1b0d4a 0x1c3443e8a81164e 0xc45128a2d0e02))))) (q (q (q (q (w 0x10747ac8357015e 0x1d1c2d38af88bef 0x2a7c1c385648d53 0x279c386887d1502) (w 0x16642fb87470d52 0x10747ac8357015e 0x26fc802894e8acb 0x274c17d8f0f0b72)) (q (w 0x270c2d389cd0506 0x2a7c5938a810062 0x2714380870d10fa 0xbcc33d8ecc85f7) (w 0x3b0475645998d96 0x20640478ea702ba 0xe1c4cf8e370252 0x24942cc85090ef2))) (q (q (w 0x26fc22c846704ea 0x235463f8e351c66 0xbec50d86a51e1e 0x2c9c54f886f0f4e) (w 0x1c3443e88851502 0x27344e285a70e02 0x270c4a589bb1392 0xd5c20e8f590aca)) (q (w 0xbee05782830062 0x19847b382f9156d 0x4d47b883391402 0x9d475d42f992be) (w 0xbe40268a6f125e 0x26a409a8f71056e 0x1c3443e8b270702 0x28cc380803112be)))) (q (q (q (w 0x24ba17cc031144a 0x280458b804d080a 0x26a409a80ff1ee2 0x2a0454f8fc30702) (w 0x1c044af870d10fa 0xc417c8fa1144a 0x280407f8fd885f3 0xbe45168a331e1e)) (q (w 0x2a0405782fb11ce 0x1c3443e8a9f164e 0xc45698a250e02 0x24fc787892a81ff) (w 0x4f442042f99272 0x31c40dd8e7286af 0x29bc6ba85aa883b 0x21f4593841d1256))) (q (q (w 0x24c457f87010e1a 0x26922b2c3eb07e2 0x15a422c8e730ae6 0x173c0268a750702) (w 0x16ae43e8a9f1502 0x16e42ff853d1f99 0x1d0c2d3892b0fee 0x247c3078fcb043e)) (q (w 0xbec057887d0b56 0x3f2c10f87430b4e 0x1c3455b89e68b57 0xbec05785650b56) (w 0x3f2c10f87430b4e 0x16ae55b89a48acb 0x2cdc00b857315f5 0x169c3308543083a)))))) (q (q (q (q (q (w 0x3f7c246441d8e86 0x19842a18d6f08b2 0x13453a88e30ad2 0x2a042d383f10b9e) (w 0x3f9419b4573953e 0xe0446d45f791ae 0x29e42b988d30bee 0x169c386887f10fa)) (q (w 0x159447487010e86 0xbec20480af17a2 0x2adc4dc456581fe 0x48c77e45738b4e) (w 0x15ca2fbcc4502f2 0x23dc07f82fb0702 0x3da41c08f5a8ae7 0x3c3c41545ff953e))) (q (q (w 0x5e4091808b1026 0x87c0ab8ed9188a 0xe0449142f985f2 0x2ec448f8f6b026a) (w 0x17fc17c80a30ede 0x1c04386887d164e 0xe044d542f98b4e 0x28c3b78f6b026a)) (q (w 0x3c4a2ffc9631406 0x3b6462281790246 0x173c498821f02ae 0xbe451d85ff0932) (w 0x95c46d42f98b4e 0xfbc19b828919a2 0x5ac14183eb07da 0x3134609433791da)))) (q (q (q (w 0x88c454832d0822 0x36942dc860103da 0x234c2cc8509066e 0x31fc7b48e3308ce) (w 0x2a7c43788d50f4e 0x22143f58a79164e 0x1c34444887f10fa 0x23b42d3816b0506)) (q (w 0x23c435286090e02 0x15942b982f911d2 0xbe607f82fb015e 0x3d647c5841d1f09) (w 0x3fe05780ff05f2 0xbe629685390025 0x15ba19bc0791a31 0x32da20ec14708ce))) (q (q (w 0x2d6443645658aaa 0x119c459457388be 0xe3407f4599828e 0x169c77940ff85f6) (w 0x255430d872c85f7 0x177457b84171c4a 0x8dc7ff8dd71f6e 0x274c47b897f1d56)) (q (w 0xc450d8a330b4e 0x17fe32f8400882f 0x105a307c3250d99 0x105e05780ff0702) (w 0x24ba235c65d08d5 0x173c0a082750392 0x1a9424c88b30c62 0x280422f846b145a))))) (q (q (q (q (w 0x1c3443e8b270062 0xc44e188e70bfe 0x105c38180ff015e 0x255c071892a8393) (w 0x1d1c08240e3937e 0x18c46df8fc4820b 0x4144e686a50336 0x11ae59385a708be)) (q (w 0x282c07185cf0335 0x21f44438b8b08d6 0x3fc17d85ff0e1a 0x2f4386446b815e) (w 0x3aac46985cf017b 0x11ac46b88dd11e2 0xbec20b870307d6 0x11ae05780ff0392))) (q (q (w 0x4164e681051415 0x173c3788b8101c5 0x4143528da50e76 0x221c5938a9f1716) (w 0x1c0c2ff870d10fa 0x38e05780ff05f6 0x2a7c6d285cf0ee5 0x23744788c770e8e)) (q (w 0x72417d846b01c6 0x38e20b870301fe 0xc943be86831825 0x14c13b82890f46) (w 0x117c1e188b30c62 0x2a7c3528e33164e 0x38a082c3ef07da 0x100447340e38702)))) (q (q (q (w 0x110432182fb1402 0x3af45c041c98c66 0x26a409a8e8c864b 0x724071860b11ce) (w 0x105e01880af01fe 0x2732220c58314a1 0x11ae4b989b3025a 0x26fa30dc7751701)) (q (w 0x4b64d28957025a 0x375c10f8121133d 0x4b424c85b91f8a 0x724071844108d6) (w 0x105c17d85a70062 0x48605780ff0bfe 0x412096c5831941 0x1bb4337870d1102))) (q (q (w 0x4163528b271702 0x379c439840d1649 0x16e4352810510d2 0xc92082c4990b9e) (w 0xc963528b27153e 0x1bac376861b1521 0x414192887d0e1a 0x4b42d589150d4a)) (q (w 0x5ac14185ff0242 0x169c01881c901c6 0x2bc07f841705f6 0x173c1da88d2820b) (w 0xf7c42088f70932 0x254c23489f70252 0x23c446d885911c6 0x169c17d810511ae)))))))) (q (q (q (q (q (q (q (w 0xc40e480e3082e 0x28e2071c0ff015e 0x1c641c389a904c6 0x274a082c38d0062) (w 0x38c1c381050d66 0x3022090c0af01fe 0x378c4d984991d56 0x3fdc492412d8cea)) (q (w 0x27dc2e7812907be 0x267c24c895308d2 0x169c096894b139a 0x4b61c3810505f6) (w 0x26920e4c859137d 0x4b40e48de31f5e 0x4142d383870242 0xe3405780ff01c6))) (q (q (w 0x17fc22140e381c6 0x271c71d864b0e8e 0x23ac0188a27015e 0x26b2057c38101c6) (w 0x23ac2d380af156e 0x2be0718031144e 0x169c1c38de31359 0x2bc0718031144e)) (q (w 0xc41c689c68063 0xe92018c0af01c6 0xd345db40af87f2 0x3fe1c089be81c7) (w 0x1262082c745139d 0x28345248a5f1e5a 0x65a090c10514ce 0x4b60188977157e)))) (q (q (q (w 0x4b452f849914cd 0x29244da89cf034e 0xc40908a0d145e 0x4b407589b4825b) (w 0x170424c412d8062 0x4b60968628832f 0x7265408b270ae5 0x1202096c0670259)) (q (w 0x35cc5ae85090516 0x1adc41b883b0dbe 0x161c68e872b0bd6 0x30dc67682c70f32) (w 0x347088f6d1752 0x299c2e08d67001e 0x24643c189cf0416 0x28bc4bb866511e6))) (q (q (w 0x2664323897908be 0x273a1dac031025a 0x2c1418f84178712 0x2d8c284851f1196) (w 0x18ec0408205034e 0x28f44cc86651232 0x25e422f8031145e 0x299a18fc3b5025a)) (q (w 0x1e0c4e7820b084a 0x25e4018891914be 0x8140d38b62876b 0x14741da88f30102) (w 0x28bc4cc8a5f1232 0x26444bc845f0062 0x157a18fc12d063e 0x30dc1b680450e52))))) (q (q (q (q (w 0x33a21dac1351ace 0x207a212c78b0ffe 0x4840968999076a 0xc45248031063e) (w 0x4860338031141a 0x44a096cadb02f5 0x329a089ca4f0a3a 0xefc5c1431f827a)) (q (w 0x11061028593076b 0x1802221c5d51f31 0x3152235c5d51ae2 0x7a42ad854f0212) (w 0x3bdc2e9860103ca 0x1154229844d08d6 0x11ae25e868a88ab 0x217427186f70ad1))) (q (q (w 0x17fe3a48dae8b57 0x314a30dc2130bdd 0x6cc0ca430b8616 0x6ce0ec810b0742) (w 0x128425388770a9d 0x150c42c8f6083b3 0x6520ecc59d03b2 0xc44e041958586)) (q (w 0x2bdc0d98b168587 0x6c0ca41b3882a 0x1a5c1ec8734832b 0x6540d987308c97) (w 0x19c112859d0e8e 0x23941c38a1e832b 0x16742fa85848367 0x185c1394195832a)))) (q (q (q (w 0x29c2fac2ad054e 0x9e458b8af10e5a 0xf6420a841f15ee 0x1d1c2ce8af9032a) (w 0x19c11b8239044a 0x251c1c38976814f 0x3bcc754419591ae 0x23c06c83170d72)) (q (w 0x9e458b8af10bea 0xf6420a841f15ee 0x2be425387310e5a 0x8e411287470b3a) (w 0x19c0ca80a7046e 0x8dc3a3859d15f2 0x366018895a814f 0x256c3a38b6b00cd))) (q (q (w 0x3f844da4195814e 0x16743a38af90506 0x2dac4cc431782c2 0x29c18b874712ee) (w 0x7646828af6862f 0x29c303897711e6 0x16743a3873107b2 0x3f9c06740a7862e)) (q (w 0x29a067c74711e6 0x1d1c7f181950062 0x65601889b4814f 0x1cb457183d91e7d) (w 0x1d1c2d381210e62 0x10aa0ecc74716d6 0x33741ea82691d12 0x1cb46058f42862f)))))) (q (q (q (q (q (w 0x76418b85a71fc6 0x25da0ecc747014e 0xa747f943178062 0x29221ecc5a70e8e) (w 0xc417d8a5f0932 0xc45338faf141a 0x18e4212816685f7 0x28f42d38a0d1fba)) (q (w 0xf6434e44258062 0x10942d3874700ce 0x24640ca8a49022e 0x51479882fb0462) (w 0x23cc2ef84091572 0xc5c0ec81ed0472 0x6562d38de30062 0x6ca0ecc38711c9))) (q (q (w 0xbee0ca89a7032a 0xf547a98f491f0d 0x6543a3895b05f6 0x2bda0cac5a700ce) (w 0x3ae217dc415162e 0x194450a43d987ea 0x12ba212c98b143e 0x372461c85a71816)) (q (w 0x65411b80a70e8e 0x2bdc7a885dc895f 0x302c303854f0486 0x8dc05387470c06) (w 0x6542fc8f5d095e 0x6540b080cf01b2 0x1c8a053c5a7095e 0x38e2067c7210dd6)))) (q (q (q (w 0x3ea06cc3b70752 0x18420cac5470696 0x228453c8291050a 0x395c3528bef113e) (w 0x90e33c87050c12 0xa1645a809f1349 0x360a1d4c3c91309 0x9ac5de44af8412)) (q (w 0x16760c883e684d7 0x17d60db83a107cd 0x306a2fcc5890935 0xee46a346078a32) (w 0x13a30bc35d074e 0x2a40b8466f8762 0x1a0e1d9804e8cf7 0x29aa345c51f16c5))) (q (q (w 0x17fa34ec5530b92 0x2e2c19b45ff844a 0x4bc27b46a990ae 0x5dc12f841901de) (w 0x2bfc6758e3f1b92 0x124c786806b00d2 0x28c32f844d201e 0x1ace567836c89ef)) (q (w 0x3c9a35cc031134d 0x12ec76846bb869e 0x19e436481308dbf 0x1c4e61b89468d93) (w 0x4440c824b0702 0x33a390c01b002e 0x235a391c5610b0e 0x1c8a390c9770e42))))) (q (q (q (q (w 0x11ea391c43f0c1a 0x255a22ec85d08ba 0x92c319864316aa 0x1cde2738af28e6b) (w 0x2d5239ac7351f11 0x39ba39fc24b0cb6 0x90c5f789430632 0x90e126824b0cf2)) (q (w 0x173c48f81571cf5 0x3d2c23089730486 0x1cd4239803112f6 0x6c0088b0f12b6) (w 0x1c8446b897f002e 0x216412286228487 0x90c4b1873f089a 0x256c018824b0572))) (q (q (w 0x5c00d8011161e 0x318429288b28487 0x24a2122ca9f0d4a 0x6c1f583ff0f3a) (w 0x24a23a3c0170022 0x5040ab887b0b9e 0x21f454f874706f6 0x1cd412188130e1a)) (q (w 0x2c3c381803112f6 0x4400d897f12b6 0x1c8446b824d002e 0xc9e19389468487) (w 0x235c12582430e25 0x1c4e6338d4a8487 0x187c34f824b09a5 0x5c69c836e89a7)))) (q (q (q (w 0xc4417469f8496 0x92c15c84d28e6b 0x1d1e39a8b0e89a7 0x2b0441d86eb1ab5) (w 0x443a347618bd6 0x18aa3a3c0170036 0x252a3b9c62d1aa6 0xe341c387798cea)) (q (w 0x90e12189668f17 0x203a3ccc5891a81 0x16a42b047a7871e 0x1c3c77186cc8ac3) (w 0x1f6e33c86350d4a 0x2c3c204878b0e41 0x1e2e00b801b0022 0x1de23ffc38f1081))) (q (q (w 0x3e323bcc35d0f16 0x912269c63309a6 0x204c41a897f08be 0x258c33b8623089a) (w 0x93412580c70e3a 0x21fc543887d074e 0x25ec37f895b0e1a 0x2c3c3bc86bd09a6)) (q (w 0x134e00b801b0022 0x25ec269870f12fd 0x134e1ae8b930ef2 0x134c43183870485) (w 0x5c00d8011161e 0x188e1c3884089a7 0x2c3a3bcc7a7161d 0x1fe43b9478b870e))))))) (q (q (q (q (q (q (w 0x19245578c868ee7 0x2c3a3d3c6bd0c66 0x134c7fe47f9870a 0x16dc097862290db) (w 0x12ac6878b0f0062 0x21b4269849f094a 0x19e455588288c47 0x1424319865f1022)) (q (w 0x1c1c051848f0926 0x370c2d48827027e 0x10f421d855d0c46 0x1fe4407835d1eaa) (w 0x127c252886d0b0e 0x2aba311c4d30956 0x188c41a47f98cbe 0x93c1d3836a8c47))) (q (q (w 0x2a1c33c8bdb019e 0x21b43fc8c8690db 0x15642c3870d10fe 0xc43d388270dfe) (w 0x343c21d86bd161e 0x127c25284ab1eaa 0x1e9e311886309a6 0x203c21d8c230ffd)) (q (w 0x134c3d3862310c6 0x127c25284ab113a 0x1a945c0462389a6 0x1e2e3c588408f4f) (w 0x34543188c9718c1 0x117c3528c0d03be 0x2a7c5938a810ca6 0x1c3c311896f10fa)))) (q (q (q (w 0x343c5878031104e 0x134c255849f094a 0xf047628af283bf 0x188e2ca858d075e) (w 0x77e41481df1069 0x1fe628e85bb0bcd 0x2aba3ffc6f30ad9 0x1c72407c48d115e)) (q (w 0x21ce3db85e10782 0x31a43bc1330ab9 0x1c3c1bb87530c46 0x2a7c43f8a870cf2) (w 0x188e442886f10fa 0x22060a98159105d 0x5dc692808b105d 0x984131836912a2))) (q (q (w 0x176c13088811896 0xe044d3838d11ca 0x269c1c688e5186e 0x25c41748af8702) (w 0x2d942ae48b18116 0xa8c50844d189a2 0x2b240a08f4b1aee 0x389c59986f318da)) (q (w 0x274a151c593127e 0x7b4151821d0702 0x22e6328870c8547 0x288c22f83370ae5) (w 0x124304828313f6 0x1e403881c88ae7 0x230e2c785f08393 0xb9c12048fd8a26))))) (q (q (q (q (w 0x3e7a120c2b705b6 0x13e40784915808a 0x2b42078c22d01f6 0x142c5e249378676) (w 0x8643aa49438b7e 0x26e4131899c929f 0x4a4aac387071e 0x258e2d885a301e2)) (q (w 0x259e2d885a30025 0x3f24b6c6a11cf1 0x3c7a400c2b71002 0x1eac3f6496f8b4a) (w 0x17dc0ba47ed9842 0x2bd413e88288bef 0x2586713896092e3 0x1bfc6a2843f1095))) (q (q (w 0x3dec511803114d2 0x212e5208a4d0c12 0x2e2c59f85731421 0x21345318a81164e) (w 0x1bfc30987d5108a 0x1d2456545738c12 0x298c43685f2909b 0x13422f9ca690dfe)) (q (w 0x2cfc42682ad06d2 0x1afc2c385f3069e 0x25fc12e8e890062 0x1c346b28dc08be7) (w 0x15cc2f98a330b26 0xde4425882900b6 0x246c49f8a4d1ef6 0x26e41308d1b0746)))) (q (q (q (w 0x25541c3899d1482 0x29a437f824f071e 0x15ce5338a230062 0x25c22f9c38f1339) (w 0x3a2458b837b159e 0x40042f9825d04c2 0x15ce533897f0ae6 0x299c2b9838d13a5)) (q (w 0x1bfc2c98d948ae7 0x2136172803e9097 0x98444d8d771a45 0xe044dc858304c6) (w 0x15cc47b8a670bb6 0x1bd4572884290db 0xa8c59985eb021e 0x246c0f683bf0b26))) (q (q (w 0x29a437f841b0bee 0x353a4aac5c30062 0x226c0208e2b0546 0xc4534824f12aa) (w 0xa8e15289b91466 0xa5c0b880411b19 0x220c10e81570ace 0xa8e151893f18a2)) (q (w 0x17da4aac0411c55 0xa8c11b89551136 0x21b44e98a2314ce 0x2582151c57311ee) (w 0x3ddc62d859303ea 0xc45348f4b1372 0x212a2fbc93f1446 0x5d447b484b8412)))))) (q (q (q (q (q (w 0xe142c149558ae6 0xa8c4ce857314ce 0x164c4a28c6c8b07 0x316c49f83a719de) (w 0x226c0ab836d197a 0x25540a08f4b1372 0x21b44e9857311ee 0x299c0188a690546)) (q (w 0x226e51985831446 0x160c44d821d0bed 0x15cc47b8a671466 0x19c151886d13a6) (w 0x12cc22342a38546 0x15ce1a782a88967 0x15822c1c44f10ed 0x22c0334561825e))) (q (q (w 0x21b62d4855a8bef 0x26ac4f589bd1565 0x21de4d684530892 0x16da44dc08d10c5) (w 0x34a24aac49d094e 0x2b6c2ad49718b82 0x260e2c3859312fb 0x261629f85331a01)) (q (w 0x19a18ac31501b9 0x263e099817b012e 0x3ba24c8c5a51a01 0x13fc4fa499d846a) (w 0xb1a27fc0990a5e 0x3409f49a38626 0x14c429e8d00827f 0x26c619689928a7b)))) (q (q (q (w 0x14f42cd8b291805 0x268a4e5c6b9136e 0xe7c37486e705d6 0x150c2a689ca9347) (w 0x10b421783eb1346 0x19c4da8947069e 0x272e6338c609347 0x1ae44db86ff135a)) (q (w 0x18427c80da93cf 0x173c49181e703ca 0x2b741d08c1d0b72 0x10ac18c8335069a) (w 0x1862848947085a 0x227c5438b2d0e3d 0xe9c30285b91a96 0x279c1f5842b00c2))) (q (q (w 0x268c4d987b91f1e 0x1ae44db86ff0e1e 0x2f2030c067136a 0x1bfc4d689b31f1e) (w 0x36e2e786b9136e 0x1c6c1d38d1f0349 0x227c1718a870e3a 0x19dc3518d4b114e)) (q (w 0x36c1a78e791d26 0x173c0a2887b134a 0x89446d89011246 0x19c03082370462) (w 0x26dc37f870f135a 0x26aa030c9b50d72 0x148433c89a5201e 0x1b4436688b50a12))))) (q (q (q (q (w 0x187206dc319069a 0x161c33b815708aa 0x31c62e871d1356 0x251c06d8427074e) (w 0xfac4d986ff0e1e 0x113440740db844a 0x9dc3188459137a 0x180428486d1192a)) (q (w 0x395c2dc87b90e1e 0x6964d989b7135a 0x115631882750489 0x31744d585870349) (w 0x2c9c43f8a87018e 0x201c3d2888510de 0x38cc4d78e570b9a 0x19a44d0887d153e))) (q (q (w 0x1ee44d989ad0e1a 0x26dc38786ff1f1e 0x371c4d541a58d72 0x264c33b8679134a) (w 0x38c18c88b50d9a 0x16640d283a7084e 0x248c11280db11b6 0x1cec72b83eb0b9e)) (q (w 0x22145438a9f10de 0xa0c386887f10fa 0x26dc37f870f135a 0x3e3c3dc89b30d72) (w 0x19c4da80610e92 0x36e1a68b7880c3 0x25c20d2c8910bcd 0xc843694521874e)))) (q (q (q (w 0x24dc54943218cae 0x2bdc58e46cd96d2 0x67c56d480f867a 0xc5628283149123) (w 0x141603c80710eb1 0x24de2a685431f1d 0x264e4d286531365 0x264a4d1c2651ef9)) (q (w 0x166c680853d0a56 0x19dc30e49938996 0x2a1c31989b906ee 0x26a422685f11072) (w 0x3e3c2a388b50412 0x14242d189011efa 0x26a435c89b70b0e 0x3e3a4c9c54d1326))) (q (q (w 0x15344c98d010a5a 0x166c29e49938996 0x1b4418e8e388a7b 0x332445a8c0d0cfe) (w 0x24044c289b30f72 0x26a42d4859b0a7a 0x21bc1bb82d71c8a 0x22145438a9f107e)) (q (w 0x1c3443f887d110e 0x269c4dc870f18ba 0x26dc37f8993135a 0x14244d789a10d72) (w 0x14f64da831d8b0e 0x2d224c2cff91369 0x198470749938a46 0x203e3a2880e93cf))))))))) (q (q (q (q (q (q (q (q (w 0x1d862e381f50ec1 0xcec11080d10065 0x27ae32f80668067 0x352a4fac6b91369) (w 0x2a1c54f871b1dba 0x317443f887d072e 0x2826387870d1806 0x14f6302853d0c05)) (q (w 0xdec4dc83eb1805 0x28e63a28fec9437 0x29466ed86131355 0x59c09387f50056) (w 0x3a04010807310c6 0x26bc13e89ad083a 0xae4d285870ade 0x49c08e802d14a1))) (q (q (w 0x23c127886302ce 0x2cfc15484ef00de 0x201c330877f0056 0x38342708587134a) (w 0x15bc2f785eb1c7a 0x1e3453c8a81107e 0x21f444386f70aaa 0x1c34634888910fe)) (q (w 0x26d41a789af1342 0x251c5fe89a9033e 0x376c7be402b828a 0x268c155402d824e) (w 0x18cc01688630136 0x1ce47da402d8a9a 0x3e3c047844d167e 0xb60168f7d0a9a)))) (q (q (q (w 0x26b43138e351371 0x3fe410c892314fa 0x236c807854c823b 0xc747be89a7023a) (w 0x20dc5408a9f005a 0x47604d8e6a805b 0x2c42016c02d1b81 0xb42c3831d889a)) (q (w 0x18cc08e8863134e 0x23c59f8f8e805b 0x8c44d48f7d005a 0xe92016c2191246) (w 0x218c74482c7031e 0x2b4413e826504be 0x3df40c2894704f2 0x37444d9402d805a))) (q (q (w 0x1d6c386802b110e 0x170c0a289b70dfe 0x28aa08ec9a70d72 0x3ea0c2c3530e92) (w 0x2c1a0c7c23306a6 0x378239cc90115b6 0x4e47d8477f8b8e 0x268e32e86e28feb)) (q (w 0x3752515c2051411 0x8445154a518b8e 0x1c34443883f0bd6 0xedc1fb4a2b8dfe) (w 0x352c181896915e6 0x1ec43ee870f0e7a 0x29d62c98a2a876f 0x109a00ac015027d))))) (q (q (q (q (w 0x1bfc1aa413f95a2 0x26462cd899086ab 0x1c3c2c987070769 0x29e45438958876b) (w 0x39a43ba88d492b3 0x138627085aa8eeb 0xb761cf82dd060d 0x183423587f30965)) (q (w 0x385a16ac02f05aa 0x193c38643078416 0x16ae382879888d7 0x39c2222c0250889) (w 0x2a042b785690dee 0x16a45a3460d964e 0x77c4154799845e 0x134e26989728fe7))) (q (q (w 0x78e0c685d303c5 0x2342415c38f11e1 0x20ac52f49738772 0x3a245678b669057) (w 0x23cc2ed88dc951f 0x105e1c784169523 0x49609281370fe5 0x273a134c26911dd)) (q (w 0x7ec49748ef81d6 0x2a1c5a648c19182 0x48c09984a4952f 0xd5e0948356954b) (w 0x2aae0918133161d 0x2b962248539092d 0x175a573c3971985 0x130a2ebc49d0942)))) (q (q (q (w 0x199c55944c382aa 0xe344a546678992 0x335a576c7211297 0x2a1c36f8377096e) (w 0x1c344438b8b10fe 0xc0c6a54af18dfe 0x169444e4afb94e6 0x62c0f34afd8b36)) (q (w 0x1cfe39f84d283cf 0x134a581cf751e9d 0x1aec269446188c2 0x1fd609d87f48d77) (w 0x18a1abc13506ad 0x89c26e40638576 0x13761e88fd68577 0x4012583c2231f49))) (q (q (w 0x1d246fe4b118b4a 0xa767fa829c9627 0xea2592c7071ca9 0xff454743a987f6) (w 0x2a3e3a28b1c87f7 0x144258ec24d1f9d 0x1d147f145119bba 0xd0e32483429653)) (q (w 0x22e23d3c63f0f4d 0x19ac57348b98e02 0x2cae3368d0a95cf 0x3272596c6af1e21) (w 0xadc7644b33842e 0x2ce63a28eec966f 0xc9259dc0171b39 0x116c4a143258c7e)))))) (q (q (q (q (q (w 0x52621a81489287 0x15c2081c5c30205 0x1c1c2204435896a 0x15c632486228883) (w 0x2c20e4c0810391 0x1b1c36440b183e2 0xede33883b683e3 0x3ec079830901b9)) (q (w 0x283c3218a4a8613 0x24cc31b89308c47 0x292c31b8a3e8ce3 0x1b2631e8a4a8d8f) (w 0x2982355c6ab1a95 0x172426d46c98d92 0x2424321891089b7 0x2d2600987f2968f))) (q (q (w 0xdda5a6c18d0312 0x1bfc2f088730b2e 0x1d9c416849b0e1e 0x21ce2c98aa2905b) (w 0x2f725a9c2b71949 0x13945954b5b8e1e 0x179c59e83030d82 0x31e2360cc031a96)) (q (w 0x49c2ad4b658e86 0x2de62a48d3c96cf 0x352a251c4e70945 0x2ef2271c4e509c6) (w 0x390c16344e784ca 0x4d40bd4b8f962e 0xd3479b4b93813e 0x7f42e18d8a975f)))) (q (q (q (w 0x164c5ec4bb18a46 0x346c6258911074e 0xc4525870f0dfe 0x2ef65138a4d0b82) (w 0x12ce24084b308fd 0x380a5dfc2351ced 0x16a4640457f8afe 0x6342cf8584979b)) (q (w 0x2f3e2cd8858831b 0x98c7108add0551 0x278c13189b697a3 0x19745e84bd58e06) (w 0x1c0c4f189b717b3 0x161c6814bdb92f6 0xf4c53c883f0206 0x31a41b6887f110e))) (q (q (w 0x1b1c49e81070e1a 0x93c78c8827147e 0x3f4c15484ef17a2 0x283c3308b3f011e) (w 0x292c51085c110f6 0x5045ed834f12f6 0x102435e8ce106f6 0x2882081c7491462)) (q (w 0x159c5078d271c5a 0xdec0a08bdb1fa6 0x26da2b3c7491462 0x23d40818bdb870e) (w 0xe344e841038ace 0x24c08388268acf 0x2f76153836f00b6 0x39f421483691a45))))) (q (q (q (q (w 0x1f1c05e8a610206 0x98c13086c71e32 0xd341bd8bdd17aa 0x2f6c5108a691496) (w 0xaba2b3ca650ace 0x2643ef4bdb84ca 0x2f764ed8a448fbf 0x2cbc1d08b53058d)) (q (w 0x209a5a9c10d15ea 0x2d4c4ed8bed15fe 0xa9257fcbdd12f6 0x206e5ee8aff1036) (w 0x2a257fc05d06f5 0x105457f88271176 0x5dc449836d063e 0x2a640d81750466))) (q (q (w 0x10564e8881b0bb5 0x33e257fc5db13a1 0x278c4f681b717e2 0x37fc411810d0346) (w 0x105457f8eff013a 0x209a0dbc06f141e 0xdaa042c091010a 0x166c55b44158bfa)) (q (w 0x21b440d80668bfb 0x291240dca31026a 0x27b609a8175184a 0x5dc6bb88df0fbd) (w 0x6e45a947df826a 0x2a20dcc47715ea 0x2a609a89ed0452 0x4d47178eff02ed)))) (q (q (q (w 0x28844a48c3e91bf 0x349c52581a314ca 0x2a403781b9010a 0x1f7c50788df02ee) (w 0x7b440d813512f6 0x34cc61b408593da 0x21409a815302b2 0x2992054c157010b)) (q (w 0x4d40bb87df036e 0x27b4042821d1036 0x86c26140858152 0x1bbc2e0856a8153) (w 0x6de71385ea8347 0x230a0dcc645142d 0x16fc2dd849b181e 0x4bc0bd47df9b12))) (q (q (w 0x230e45c89809037 0xd5246fc66100cd 0x2a1c53c868705a2 0x31740d08a089293) (w 0x2c8c2c4857d0bd6 0x6862e08887107e 0x1c324f6c5c115f5 0x386c5d04a459f1e)) (q (w 0x2bfe443883f0bce 0x1ec44328aa70d69 0x2bfc270851d0a26 0x1bdc2a98b8105fe) (w 0x26844d78a6b1ae6 0x21f45938a8108be 0x26e2432c6ff0bf6 0xe3c3064aff8b82))))))) (q (q (q (q (q (q (w 0x138428988070f4a 0x29ac2b7855302c6 0x2c9c5c5883f15fe 0x17ec43e88871502) (w 0x236c32189a1135e 0x1ae44db86ff08be 0x300c292887a82c7 0x9d435c89b70dfe)) (q (w 0x190c37b845f0c5e 0x14147d984808a4b 0x1ad442f88610efa 0x1d5c3d18caa90c3) (w 0x1204673802500e2 0x149443084e508ba 0x15542a989a1135e 0x117c317862b05fe))) (q (q (w 0x26da17fc6430dee 0x11760a086b91436 0x1abc5f987af0f01 0x1bcc22f864315e2) (w 0x2d2a272c5550aa6 0x1ae44db45258466 0xd2e1a587e28eaf 0xf8a3c0c4fd1681)) (q (w 0x1f8e1f881ff0b8e 0x21862dd85531591 0x1bfc1bb8ae70e3d 0x8945714a1b8e1e) (w 0x2e45e34b418e92 0x2d4e28585ee9697 0x3dfa4d1c6931345 0x14f64da853d043e)))) (q (q (q (w 0x228414888770ab1 0x175454c8c0d1322 0x269c4d6853d0b72 0x1ee44d989b70e1e) (w 0x10244da86b90e9a 0x2ad4522453d838a 0x1ee44da86ff1c26 0x248c1f884128bab)) (q (w 0x3e3c2ea89a90a7a 0x26d435c89b7134e 0x33ac40082728a7b 0x39cc807812310c6) (w 0x176c6bb8dfb0cc2 0x15347bf8543136a 0x1ae44db86ff0e1a 0x15427245d5936a))) (q (q (w 0x21ec53586f705fe 0x26d437f89a1135e 0x29bc03f8caa80ab 0x15240988481116a) (w 0x236c10f86010a12 0x1ea43f78587130a 0x3643d8876716fa 0x2bc402a85b90b92)) (q (w 0x26bc4d2854d137a 0x1af437f84091342 0x1ae44db80e91246 0x1abc35889a7136a) (w 0x1ef444d4055935a 0x36648082150e72 0x35cc5bb805309c9 0x17ec43d887d1502))))) (q (q (q (q (w 0x3644d2854d137a 0x26b40748923102a 0x26bc4d0838d11b6 0x269c2e083071202) (w 0x1ae44db870f0dfe 0x35dc2a642ff936a 0x26dc37f870d0bb6 0x352a272c9b50d72)) (q (w 0x139443e8a9f05fe 0x170446d830715b6 0x1c3c37f89a7071a 0xbfe4da86b9136e) (w 0x24042d4897d1efd 0x13964da82ff1352 0x152358c4091309 0x2c9c5408877159a))) (q (q (w 0x2a7c2ac88871716 0x2df42c389a710fa 0x2a1c37f84e50772 0xbfc4d485d510fe) (w 0x26d435c89b70a7a 0x26944de847a80ab 0x18042848543126e 0x156421f80551532)) (q (w 0x161c35888db043e 0x248c27283b916fa 0x2a1c54f8b8b01d2 0x175443f887d110e) (w 0x269c29e82ff1352 0x26d435c89b70dfe 0x26ac4f388c280ab 0x26942a18c29089e)))) (q (q (q (w 0x173c450887b1646 0x27f4491813301d2 0x1bfc4d389ad02ae 0x5044da86b9136e) (w 0xbfe4da8f7f00aa 0x26946c080471355 0x21ec2ed8a8710de 0x3da42e7889f1146)) (q (w 0x55c4fe89230266 0x3e3c3dc86b111b6 0x269c4d682ff1366 0x1ae44db870f0dfe) (w 0x11e02a8141136a 0x248c64085870fc5 0x55c4fe8901134a 0x170446d830710f6))) (q (q (w 0x50402389a9071a 0x26dc37f870f00aa 0x26d44d689a70d72 0x240440a80d8808f) (w 0x14c2aa814c80ab 0x126c6b98a6b0f0a 0x14e54085130bca 0x3452023c0471371)) (q (w 0x1c6a06cc5fb18be 0x5362c785e7096e 0x7f40fa82850259 0x37042f588db03da) (w 0x27f420d412d8b86 0xa16023899f0ede 0xa144d2854d10c9 0x26b42c385931202)))))) (q (q (q (q (q (w 0xa164da86b9136e 0x26dc4d68aa71371 0xa1409689b50d72 0x137c06e412d8b86) (w 0x333c07c827d04f2 0x142406f80a11cfa 0x1fd46ed40df8d7a 0x2e3c13c8b3f00b6)) (q (w 0x3a2421383c715a2 0xac7be844d1cc6 0x251c1a780df116a 0x11c4cf89a1135e) (w 0x51443d89a5038a 0x26dc37f89ad11b6 0x26aa015c9b50d72 0x331c0ce83a7018e))) (q (q (w 0x18341a680a108b2 0x1eac45a86f3150e 0x2ec4634887f10fa 0x26cc7c78a450fbe) (w 0x267c4d089af0056 0x18a424485df008e 0x14242c3875b1c7a 0x21ec4d281f90bde)) (q (w 0x1bfc2e189ad028a 0x236c6e085931202 0x26d435c89b7025a 0x22d4016811c8057) (w 0x2694480802b045a 0x5146e0887b0b26 0x4b446d862903f2 0x170c023899f135a)))) (q (q (q (w 0x26d435c89b70dfe 0x177c4a384f68057 0x26b432289811efa 0x384c4dc402d936a) (w 0xb446d8a7d0c4e 0x2c8c2fd870d134a 0x20dc41d8a81153e 0x1ae44db86ff0056)) (q (w 0xae4d389b5135a 0x37e2f58aff134d 0x2bfc08ec28502c5 0x37c4da89ad134e) (w 0x58a06fc887107e 0x13842a9805302c2 0x26bc2f38a6b10f6 0x2c9c540802b1342))) (q (q (w 0x190c443883f10fa 0x1bfc4d380df135a 0x2bfc4da86b9136e 0x4744d34053934e) (w 0x26d406f80530bc6 0x55c02a4053935a 0x218c441862880ab 0x2054023899f0042)) (q (w 0x26dc2c980551202 0x26e206fc9a513ea 0x126c2b486f31ca6 0x159406f87631d02) (w 0x26b44d089af083a 0x163c43e8a9f1502 0x248c02a88db0b12 0x27d44db85930056))))) (q (q (q (q (w 0x14e57f8053134a 0x1c7c1db84db0341 0x26bc271870f029a 0xac02389ad1342) (w 0x2a7c540887f150e 0x27d44db86ff10fa 0x26d4443883f0bce 0x269c0298aff1372)) (q (w 0x291437f875680a7 0x2f6a02ac9b50d7a 0xb446d40df8136 0x24042c98b83040a) (w 0x64474f83a715a2 0x56c70e8b8f1c86 0x269c2e080df10c6 0x1544d9870f069e))) (q (q (w 0x17ec4d283ff128e 0x26044418f7d0c66 0x26dc37f870d0c8a 0x26d44d6805313ea) (w 0x11c4cf802b1246 0x1844dc402b9372 0x11c4cf8633134e 0x1bdc6ab845c805b)) (q (w 0xb42e78a6b10f6 0x2c9c54089bd1372 0x26944d685fb10fa 0x29c4db86ff134e) (w 0x11c4cf802b1352 0x1974033402d936a 0x11c4cf89b900c2 0x14e01589a9134e)))) (q (q (q (w 0x26e403088df0cc9 0x26a44d38047133e 0x248a029c0530056 0x14c2ff8661005a) (w 0x267c4d389b900c2 0xb601589a9008e 0x1152029c1450add 0x21f459389b90f72)) (q (w 0x26b44d389bd0e1a 0x26a405389b70dfe 0x26cc023899f0056 0x1564da802d1f1e) (w 0x18244da86bf0fa9 0x267c05389b7135a 0x15442c89ab008e 0xb44d9802b1352))) (q (q (w 0x1842b88e90823b 0x4742d489011372 0x1bfc4d089af0e1a 0xac4d480a7136e) (w 0x3e3c4d98047133e 0x269c02a89b5005a 0xae01589a900ce 0x322a016c6810641)) (q (w 0x133c060404785da 0xadc19d8b7b01f2 0x203c58c834880ab 0xa92030c34f07aa) (w 0x4b6570811d846e 0xf441a78e6514b9 0x363c69288b082c7 0x58c32e8135054a)))))))) (q (q (q (q (q (q (w 0x10b418583131fa6 0x256c0968acf023a 0xa9208ec34f0f06 0x1cba08ec11d0e92) (w 0x2cd4033412d9672 0x646567802a82c7 0xaa142c5431d41 0x12ec5cc42ed87aa)) (q (w 0x166c2988d0e85ff 0xc2e4b786030c0a 0xcd413c81291d2d 0x254c70e84691e32) (w 0x278c1c689d1082a 0x1bfc04288f517aa 0x1acc57a8cf48643 0x25b219dc97b159e))) (q (q (w 0x2f44216823b159a 0x346c330834f0206 0x3c6404288f50ace 0x25ec26e8e8906f6) (w 0x1b2405e410388d2 0x3c643e3810314c2 0x13745348e8906f6 0xc4525897b08d2)) (q (w 0x278c32f8bd08207 0x40e018897b0206 0x21ea190c0310641 0xdec0a08f190f8e) (w 0x25ec23484dd1d12 0x292c1908103141e 0x9f419d41038062 0x40e018810304f2)))) (q (q (q (w 0x23d44cd838f14c9 0x29540f34321810a 0x27fa0f3cba3068e 0x303219dca0d0062) (w 0x5b46124415986a 0x12260468da088bb 0x1b8225bc43f12e9 0x1b82267c6e91e52)) (q (w 0xf8a26dc6e91d9e 0x13962e08ca90de6 0x2b7a0c6c5d30319 0x1232298c1350b4a) (w 0x29d4530453d88da 0x2c8c4ef870c8a9b 0x29842c985eb1076 0x1c0450e80310b86))) (q (q (w 0x245c0f68a5f1476 0x2bbc61445678452 0x20ac4cb45678ace 0x174e7028bd08b37) (w 0x134c2cd89f70cbe 0x2b3c20f86e48bab 0x6c41d2441f87a6 0x10641a6823b06da)) (q (w 0x2bd408082ad163e 0x8ea0d8c4d3083e 0x36e1308a7101b6 0x9f406d8af50fe5) (w 0x714269841f0362 0x6c6234802a81b7 0x298453a8d1b122d 0x28747138a630062))))) (q (q (q (q (w 0x36c319802b149e 0x282c2b388f10056 0x166c52f8a2d038a 0x36e5168a0b0ace) (w 0xe9606d8f4b14bd 0x170c5308f59095d 0x134c50e84f70062 0x8a44648917145a)) (q (w 0xe947ed8a5f0466 0x36e5058a5f01b6 0x3d2a1d2c38714bd 0x1d2c6cd89171dae) (w 0xc45308a2d09a6 0x23c45318a5f143a 0x2b3c6254419874a 0x2874018874b1832))) (q (q (w 0x331a2b3ca5f09a6 0xdac5d4880b18ae 0xc43a58c19159e 0x134c2b385d5143a) (w 0x2ecc530456794be 0x23c450e80310b86 0x297a2edcd1b122e 0x20fc2ed45e38e1a)) (q (w 0x1c047ac85e3110e 0x282c52f85d51476 0x54c6c387f28bab 0xac2b385d502b2) (w 0x28b450580db0832 0x372416c817481b7 0x106610e815705b3 0x3d642a645678b36)))) (q (q (q (w 0x28744fb80310b82 0x293c269802b159e 0x36ac52f8a63070e 0x29822a6c9390812) (w 0xe1c01545d58062 0x153670e854c8bb7 0xac5678bb506d5 0x159c70e854d074a)) (q (w 0xffc51684d306f6 0xe9649c841911e2 0x23c42ed84690b35 0x5740ad87f314be) (w 0xe9649c8419074a 0x7960f2850303c1 0x36e50580db0749 0xb643f381530fe5))) (q (q (w 0x131a16cc2371b92 0xbfc34289410166 0x159424d875f0b2a 0x2a043db87b5175a) (w 0xfcc1fa8a871292 0x21fc43e8887165a 0x173c2f186091806 0x298c51d8f590e1e)) (q (w 0x1244418eb11272 0x293c26987f30202 0x23c453086ff13de 0x298a059ca4714be) (w 0xe9c2c38f5918ba 0x41c57a84771852 0x297c53081410166 0x1fca059cd1b122e)))))) (q (q (q (w 0xdec359827d0252 0x137474480b31c3a 0x287416c80a709a6 0x19c1c3802b08d2) (w 0x282c06d82d911e2 0x2a1c1aa40b394be 0x135c35040db91ee 0x17402d837a8203)) (q (w 0x1a84226828485b3 0xd3c73c80a709ba 0x11345af43a58e92 0x3b1c06d88508833) (w 0xefc20c8fa911d2 0xac1c388f511a2 0x2c4c2a180a7074a 0x1a8c33086bb1daa))) (q (q (w 0xd3c73c86771d26 0x36e059874900ce 0x17721d2c6610d75 0x128458885a51682) (w 0x2cc3a480db093a 0x10664a48af281b7 0xac263c38711c5 0x140e2ff806689a7)) (w 0x13745678e891595 0x255c70e83870056 0xa9b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,465523892125557326400555437718122614956036),(4,115465033918161135642271766),(5,1805979735667294212),(9,119860593524869),(10,810733705035423879),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,99135754459968184181366789),(21,1474612),(22,111225787599515054718165033),(24,16979533911),(25,515044718680813029445344657553),(29,66800826099900788803485832),(30,68916889154720540321357977),(31,108313439338637),(33,108312164221061),(35,130302598029444),(38,124826276812123779788972063),(39,4685909879624235917343),(40,19948973304261589441044484),(41,12617996332615759814681),(42,3914977999496187675971710406951044),(48,9335137974922249642146),(49,7121222419309793493125),(51,1843368),(66,138550613057660),(83,16980385985),(84,716156463324733575),(87,106115490078874),(88,386578382959305066761281567924922548912145),(89,131954348261448),(94,314473344264683521396938883159),(95,108313439240333),(97,1843241),(98,389300641935207681905832873525591345864708),(99,14020088513050473963580),(101,14942214005765513011206),(103,1711436585126035516),(108,36574286151886229029330966),(109,8301940162805392867400),(111,8560320685028630929541),(113,7121298999746523029649),(115,1376296),(116,14093884498192089227295),(117,11274821685),(118,487305287043602413890328299680920874065986),(120,62569032400989367489888392),(126,8892402627796626940069),(127,900825486711128117),(128,1135037413527888044),(129,7121258456901496021079),(130,1157564208629350464),(137,13577884560991651110985),(138,15237582613719651172374),(142,8892199937773231349846),(144,1139536063473451095),(146,1080963426908545158),(150,633901773564598933446817489058),(152,812186592599971416576866459718),(159,58337681351883070110957725),(164,119998505593084561550729220),(165,307041169708493860410606764060),(166,940940819941250617650820399181),(167,38387564200851427920691238),(177,9445818456957498409120),(181,548888),(194,8892402629996791210129),(198,123709756268701),(199,72845455346594921403482248),(200,869298643609600052),(202,72845197002109745213046920),(203,4685981958111478079561),(205,124826276857169123925016663),(206,8449545644995675234440),(208,4203863354137060191854404140725752395200987188),(209,12618144967897949855766),(210,309521886338924840862301683772),(211,65977208004695),(216,11342487604),(217,10201251893),(219,1585353936763322400),(220,66527500615721),(221,14966907014),(228,8376892688969767052955846304800777),(230,14093884491595489370191),(236,83571004588085),(239,80273342496881),(241,68010157743385838343037070),(242,7637807818416556556438),(243,4503172830366779974592985813885070),(245,815239503753126021),(248,6653432572926306143524798847303729),(288,1153054011328667813),(289,1335320),(290,8377046200789189599088324385628230),(291,13245334269153927553118),(292,9482495739884526026888),(296,120959433875609),(301,10773348923201055662084),(307,99517413433477),(308,1139536612960936109),(309,127558718234757),(310,810742502202318980),(311,1026915284316102788),(312,1026919682362613892),(313,1026919682631049348),(315,1324083581899038726),(320,95668787273862),(322,77380144799400225416945833),(323,109962438058089),(324,32038674249289998237229062),(326,314474552120375782775898505247),(328,3449191),(333,9335083936124767641736),(334,1139543209829376169),(337,1351806),(338,1008912431551160473),(344,279807698175895012607363776544),(346,1769972931565568044),(349,8117414155484079988869),(350,13208337187768711503919),(352,84122707066913),(353,139101106806848),(354,111225344837124888237309997),(355,102266259734690),(357,111225344864161882049978405),(359,14093884489946423287870),(360,107598678058756990325727277),(361,707149264137011320),(362,504463087085592613),(364,12751806599),(366,105016045478050),(369,3547423),(374,139101174472756),(377,13577312602188096593959),(379,86441664311034065799340054),(380,1085487370991116421),(381,76471679385110996365615254),(383,14020088513050675093573),(387,37783433390982036237852701),(388,515045321926098099812703469702),(389,9445818456959444320342),(391,711654512695975969),(394,131402243891334),(395,16979877975),(398,1031445274437066899),(399,15369412741),(400,138550613180540),(402,124826276857168573095288894),(403,10939998260),(408,68629144009654251201440942259461283910),(409,262470492037476332790507159556),(411,99135754586070623149301765),(413,16980181064),(417,206716307120229),(420,1085473625552068770),(421,1085469776657268881),(426,14020097521899533074492),(427,99515802632216),(432,12987070831177568362525),(434,107598678099293235598630948),(443,14020097521899533074524),(460,7748667836847487804650263450861598),(461,1270082716897075218),(462,126035017979635242799374362),(465,87421308928126),(466,1085478024068276387),(468,1139516821147476115),(469,14905446626656480772125),(474,38388006895683748143300637),(475,63473212974262819592171896764212158494),(477,1080947481573662744),(481,15237582624165011775561),(485,851279847053607069),(487,76473007690298640680870045),(492,14093884496544566468639),(494,125906229502109),(496,1026926276277772352),(497,38387896215219308503482400),(498,7084410015749225414812),(509,1031430430359199906),(512,9335097462318154719385),(513,105015240073375),(515,12987016787982040137801),(521,38388007003775639040278559),(522,945894393560867997995703713862),(523,12885237785),(524,2556297606266099315013898900735918400449093292265235234862),(525,106113409425558),(526,12618036868861837647879),(527,315819258963755104056026313637196956156056),(528,8296352310013454361379438493581316),(530,125355600715862),(536,80273342496835),(538,307041169708493862060008423452),(540,905329640121639065),(541,887298196832829572),(542,896305396087570564),(544,37783433305411991298613273),(545,8302025738897511932049),(546,1459208065542299657),(547,1459221259950268420),(549,9335083938325132976273),(552,1044961021121699973),(554,68628656699508942316479973387907293254),(555,1026932878649892996),(558,815235655328145541),(560,869287647755051080),(561,77379554359460933263442077),(564,12148088965),(565,1693419988130242633),(567,900825486711398464),(568,13826056326),(570,1062977070777974990),(571,14765432979),(574,1720444885033402430),(580,905311496703254663),(588,4685981958111276752969),(589,15053020595190753755202),(591,923326993851793540),(593,1720444885033148487),(594,932334193106534532),(596,115465033918169381509677135),(597,986377388634980484),(598,4706034071859284608583636526178440),(599,309521583664748079433361104913),(601,812186592599971412728172576772),(603,13134969046239419998249),(607,309520072249205632218578780192),(609,5903674260050381250695),(611,900803496478572597),(612,13208413748962578186278),(615,77380144848956865694269614),(616,128106527760532),(617,900818891722137672),(618,725165861937610782),(620,66800826284575312567279752),(621,77380144848956864083656878),(622,106115020202153),(624,108211478896886720404004943),(625,1720444885033164879),(626,38386973855493774584840214),(627,127558718136453),(629,272378244514564324466885181462),(631,1044931881915957381),(632,107599010140684363347304516),(635,8449617702587766947993),(639,62569327638966539927036037),(640,10200981545),(641,132506252222623),(642,14647043593583743614985),(643,11990861078954968186946),(646,125355600846953),(648,990902431088181401),(651,126035128835749417312296977),(653,14130714927699797540944),(656,467979722856854997704817434656),(658,905329638242435217),(659,6815166954715201037145109479039009),(660,2271892347914856037619194541916176),(664,1013422629590573209),(666,77380144857966262764306577),(669,109959619485801),(670,8560226112736668975239),(678,5192893606087175366957716847788057),(688,123708212748441),(689,900803496478842904),(690,1540282755445891091),(696,7646782895130054720405976321114141),(697,8892375584755768672420),(700,1044949476249731207),(701,114852565098911131977089069),(702,15495837029652341907482),(703,5192893615759762691163895905910920),(705,13490135173),(716,124825649627337670323806215),(718,623979815212817127169307402387),(725,14020088505353087230043),(730,5645361291824506896504),(745,70126147015732895187017890),(746,1080932088410931287),(747,15034212557),(748,15034212510),(749,12080586777),(752,309519165997544756919495245870),(761,92367433441305),(762,9298154414233064145051),(763,123705326903431),(764,1010196854899879905402200621122),(766,123709756448921),(767,1085491218207809695),(771,111225344864159682825822285),(774,1022627332334852472087108960296),(775,111225344864161882050142253),(778,9445818439364506828960),(779,815235653582725181),(781,12986944728737795022865),(785,1135017065582633065),(805,9445872508950931841197),(810,8276094662233603991441753449431069),(819,60819442221795472521859221434713882694),(820,933444573054567718107344601165),(823,4685909879623765975069),(824,1026907584580100126),(825,14020088509751603200059),(826,139101174259764),(829,4056897916946212136454856104788100),(833,4686035998006323879967),(837,257520848090801439051752808456),(838,262472305979671133941301526556),(846,12618144960200965808201),(847,12148039708),(848,1135037413527748780),(852,108504929688083999253274629),(853,14093884498193834295375),(858,13503584177088541343790),(861,127556302217379),(864,2341916595716227707822813106356631589625984291713453604908),(865,869283245211238424),(866,29319919527921814218211350),(867,1135032458745421929),(868,1135039055815188585),(870,9445602249538553487505),(878,1026931228107145369),(879,12101532537847171063878),(894,15385134060406556999730),(901,14905527723889661870132),(905,38388007003782237653893214),(906,115465033918148489311936534),(912,12886237208),(913,114853413662641073013882917),(922,1139490979067232377),(923,2150170653798176453410861072367660),(927,15369576611),(931,2072739),(937,113945944521174806136946767),(938,869298093987987615),(940,1787965337157812228),(941,4612122917624860639254),(942,1751958533056086060),(943,1823994134176776196),(944,314473344043282056266748518429),(945,1842008532686258180),(946,3514711),(947,14352044320389790793794),(948,38388006895683748747452445),(949,3547445),(950,15237560107816880586802),(951,120959769190533),(952,3252489),(953,8053003010967138916678163885572168),(954,314470925933374897526839713823),(955,139101174407316),(956,756685010740740121),(957,3547409),(958,14499618272979467206722),(959,314473344264683517546634403869),(960,5192920853160968408155732638793927),(961,139101174407321),(965,684627416702812213),(966,3547417),(969,2892061),(970,105565935476894),(971,3547421),(972,1153045213155139729),(973,12618144951404268347417),(974,14093884498192089202719),(975,3252517),(976,3186983),(978,3252519),(979,108203546837467422681391177),(981,3350823),(983,14794766178158820032578),(984,14942340130748496445506),(985,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(991,1013416029299212421),(993,3416373),(994,266401423530833523479219857332663364526229284976967724),(998,3252537),(999,3350841),(1000,126035128804232467466305562),(1001,114852565098911131977130029),(1005,38388006967746293205008432),(1010,2695489),(1012,2251609936497299083896645445173292),(1013,3547457),(1014,3991981770931012347563009191532153602413232134),(1016,3252549),(1017,131951194325124),(1019,124826276812127629019258942),(1020,106389641527147773230243913),(1022,113260906021007),(1023,1540298698364862486),(1025,129661795582611912733114394),(1026,945894394409481280728995782750),(1027,14610298737421724516418),(1028,3318097),(1030,80273342496875),(1031,9335137994714264248482),(1032,1026900988382969956),(1033,900800198816596040),(1034,10671595667),(1035,1044931881915711623),(1036,864771401797632064),(1037,87971467567240),(1039,83570937307177),(1041,103366241001619),(1043,1134987379439861884),(1044,80273342496894),(1046,34712080154090341327987238397894703216697601900590),(1047,80273342496854),(1048,10738671763),(1050,80273342496870),(1055,3514721),(1056,684627416702812184),(1059,14093884491596093415511),(1060,3449189),(1061,37783396443450691880722449),(1062,108312969576589),(1063,9482639885309171630216),(1065,59242825969388527861694524),(1066,3481959),(1068,15369732297),(1069,1008886589873487968),(1070,13208337187768711651407),(1072,3579082731498989207584),(1078,15100780692),(1079,3481969),(1080,657604719426961424),(1081,2576175539736011317931827882352669),(1082,1720444882952609823),(1084,38386973832971928358608918),(1085,36574286151890077655572502),(1088,84122774044758),(1089,106114214781063),(1093,864775251229179968),(1094,1085493419378811016),(1096,86321931657268),(1097,1026920232118288521),(1102,119860593524856),(1111,8120877121),(1112,761192459464155222),(1113,124825649627337670324174870),(1116,206716307021865),(1117,125907571515539),(1120,8264852992934283845665),(1123,1153027620096696473),(1126,87971199082632),(1130,13208440776058035019846),(1132,756688308402987032),(1136,887298197302730884),(1143,105564391538741),(1149,14020088513049668231213),(1150,12987070831176427577376),(1155,84122774044792),(1162,14765301893),(1166,14020097521897922011165),(1172,711649014467035166),(1184,37783433336941040001228877),(1185,3579060206902842753046),(1186,4612231011163079073852),(1188,8458079279276121550873565743300653),(1189,105564056002585),(1190,1135032458544029763),(1191,869298093987979421),(1192,8412620620652728205460),(1193,125906229469332),(1194,1135030266232430748),(1196,126035128867289459990233148),(1198,114861087508177387602190381),(1200,47757182105789015815585824),(1201,547227834528895546174341185669),(1202,905298849701363728),(1203,121509860581509),(1204,1720444882952626235),(1205,7416248718502241697832),(1208,314474553190431071833931874336),(1209,5756068766864579731480),(1212,140754468380829),(1217,689119468974743604),(1219,8892344063958369771656),(1223,123705796796549),(1225,106389641527148872808505361),(1226,9335137994714801275044),(1230,9445818456959310045329),(1233,72846562313399169212326057),(1240,314470925933311835586848563217),(1253,314474553374984092509960724542),(1259,70125113858433385780805764),(1261,99517144924293),(1266,936859236700397701),(1268,21104030009139818081447655068085469228),(1269,128108474409161),(1270,14093884498192760496175),(1272,389300641935232441916208542080267184160785),(1275,125906699329705),(1276,1139543209829220512),(1284,172884214037729674921246318026000653778972),(1293,63140905975324750946952262498361131036),(1301,21104030033899525819792412865741619225),(1308,9335137989766461898914),(1320,12987079838376688607257),(1322,869299742987010207),(1323,1711506404651393084),(1324,9445602257235269116061),(1326,633901471333153050184327233708),(1333,12618036868861838114889),(1334,12618036870511105556559),(1335,13208332683068834390054),(1337,1720444885033271358),(1338,21104030033899525819792412863057076249),(1339,103367843513964111937658905),(1340,3416421),(1341,2353039321721917269672125079879748),(1342,12618009843414641926169),(1343,8265010639265696841756),(1344,3383639),(1345,12654934852911363571780),(1346,255044061059611549399232200712),(1347,3416445),(1348,3121505),(1349,309521886338974382107604516896),(1350,37783433323428041827393568),(1351,1139543212245393596),(1352,105564391800856),(1353,9445602263832338890897),(1354,544759509646406076895413289100),(1355,15385579921719079895100),(1357,1540282755446104086),(1358,96718751334932020552007711),(1359,3383679),(1360,3137917),(1361,314474553190408551085338230815),(1362,932334193576419462),(1363,38388007003775089955758153),(1364,3121521),(1365,84122639843448),(1366,123705729687688),(1367,9298240004618901356740),(1368,869282149525799048),(1369,13208364209916567396422),(1371,14765432985),(1372,725145517147291678),(1373,2271904730338006202848682145497134),(1374,869283249036984350),(1375,9335137974920974426265),(1376,38387896273767753061204000),(1377,1724931989905735712),(1378,2941271),(1379,1062975419631304873),(1380,29319919527919614859722784),(1381,9445818439365111021737),(1383,869298644079460514),(1384,869298643609600157),(1385,1026943868463816800),(1386,869283249036443676),(1387,38388006967746293205008422),(1388,57429843203460139597349006),(1389,84122639171612),(1390,869296994543542434),(1393,9445818456959310438560),(1394,1085495067304075400),(1395,32945590051500394952376348),(1396,262470492037476336092465086468),(1397,84122639728692),(1398,12886237305),(1400,38388007003775638369280070),(1401,262470492037476332793191841836),(1402,12617949331),(1403,1139516821281816738),(1404,1153060607593291957),(1405,1720444885033271343),(1406,123709890871416),(1408,124826276816636177120157769),(1409,131952670613609),(1410,77380587593332631719485585),(1411,8301967182756440096913),(1412,16979828889),(1413,2576175539736601690325922993635408),(1414,76171182140357687318487176),(1415,80273342496888),(1418,16980025501),(1419,104465350074518),(1421,725163659089330240),(1422,9445872482559699771552),(1423,8560158547195238596744),(1424,1153060605445120093),(1425,3449209),(1426,1711436585125765173),(1427,3383655),(1428,139104395731101),(1429,33854018585804027250196524),(1430,38387232159456451411697686),(1431,12148121748),(1432,38388006967746293205024816),(1433,67101729398243836627697809),(1435,8560316169884131516585),(1437,9334921799939770204295),(1438,314470321470415540720478142508),(1439,8892235973167320187016),(1440,8892344074403931758751),(1441,9445872482559699689625),(1442,12986944719391476154397),(1443,900805695502098460),(1444,8855419053362740609158),(1445,72845455256526777952116878),(1446,72543150154257864512987270),(1447,97318054715526),(1448,905311496569036933),(1449,12986944728737727979552),(1450,127558718398628),(1451,3449175),(1452,12618036865012607426579),(1453,14020097521898996146268),(1454,3449161),(1455,1076487868250661060),(1456,257520848017045989606123896840),(1457,257520848090832965900962103304),(1458,1139543212715417788),(1459,14765236371),(1460,9445602257235269124253),(1461,9445872482559229968544),(1462,1139514621721690274),(1463,13154549853),(1464,309521886338924839761984585760),(1465,1802373),(1466,63145550647122476797166260155119534116),(1467,12618144956902162448454),(1468,72846082454832482526281868),(1471,309520072655047512638869700640),(1473,309521886338924840862301519904),(1474,9445818439364976591008),(1475,1544788004811014176),(1476,114852565098911132782436397),(1477,3514697),(1478,77378373754332164943773841),(1479,72846230096353361875189910),(1480,14093884489946221633567),(1481,905323041642455185),(1482,13208364209366677250121),(1483,549697972062271710891632468118),(1485,812158791918094542103326015496),(1486,99136086640987943144570948),(1487,14020088509751603462227),(1488,113949375732661156743553094),(1490,279807698323500492044639010848),(1491,1139532766213562525),(1492,12617949317),(1493,2576145825245690521095919175467039),(1494,1540281106178498585),(1495,8560194579840548241553),(1496,299616552525263439123412410385),(1497,12987070831177568067609),(1499,7121298999746992791697),(1500,38386973855493775927328800),(1501,1212509),(1502,554655474949057240965631893535),(1503,1013402835159777425),(1504,8117414157133750182035),(1505,62870636653085369849487502),(1506,29319919505397767626555414),(1508,92365487071272),(1509,716158662482231443),(1510,123708548292741),(1511,125909182669001),(1513,99517480583325),(1515,8191075032088595030158),(1516,72846230109861411978264738),(1519,14020088513050473570349),(1520,12986944728738600427593),(1521,99136086640987943144554504),(1523,96718234826099057001496593),(1524,7084252354570109820981),(1525,1540298698834763846),(1526,9298023809293577584788),(1527,314474553079800153585719427120),(1529,14093884496542821785631),(1532,13208364209916567248966),(1533,15200585535083281694728),(1534,1085491218207752349),(1535,76473007690307987804799135),(1536,99136086640974748803276808),(1537,4686036011203080994878),(1538,999895335282401430),(1539,869291495843684413),(1542,14093884496544566927454),(1543,123314603042287727034376258),(1544,2150128559605231334346751075393563),(1546,314470926191642825358326612016),(1547,13171538285660035973180),(1550,314474553079809160784370073648),(1551,980486898419931577271290789954),(1552,886453928013460644046087454726),(1553,13154820249),(1555,1657386792460812336),(1556,15369576596),(1557,99516540985494),(1559,869296994543140880),(1561,1013429776953188487),(1563,12148048025),(1565,8892235973167319941255),(1566,38388006895683750760792096),(1568,125351909728297),(1569,77380144848956865694474416),(1570,87971199107205),(1571,14056855885013754445856),(1572,1540298698834763798),(1573,12617949337),(1575,12987079838376621506589),(1579,1026918033095172228),(1580,8781442908838572581009),(1582,4686036011203080978492),(1584,14093884498193834369086),(1585,7674777890300112208007),(1586,14765432989),(1589,12987016787982039638033),(1590,29319845718422569682706454),(1591,16980222153),(1592,9445818456959444811977),(1593,855787295844065437),(1594,107601666485341776270606372),(1598,103366240952467),(1600,120959769223301),(1601,66497856896837421320347796),(1602,515043811359123902082040602744),(1606,106115690856478),(1608,125907571744921),(1609,5756068777312087449624),(1611,4228177943),(1612,106113543643272),(1613,108202919607636519171989542),(1615,6383334645262242160775),(1616,16980385940),(1617,314474553190408551085539557407),(1619,125906229297285),(1620,29319919527919614859411478),(1622,1153060609002537133),(1623,8892344059559182352544),(1624,87971199090823),(1625,38388006850641155605127193),(1628,3137817),(1629,115758115495227372037423126),(1630,125906229338245),(1631,38388006954232195318513696),(1632,14020097521898996146236),(1635,76171182081789450612244640),(1636,14020088509750529450013),(1637,1720444882952527919),(1639,2271892346101135253292025345753104),(1641,13208337187768912715823),(1644,107598678076773038438522948),(1646,139101174407332),(1649,1720444884026400827),(1650,869298092913451057),(1654,108312969494662),(1656,9445872501801958678696),(1657,36574286156395326885986336),(1659,711647912471830561),(1661,8227819882754733834302),(1662,68623971425745345577507974570825662468),(1663,14905541226988472623148),(1665,107602515179684354985713700),(1667,72845418376549429549342860),(1668,2271899778577775274351287710793772),(1670,881479804979361701180442714210),(1672,1153027620096835759),(1673,1153027620096835743),(1675,115457101809203891151839319),(1677,12953493661),(1678,139103053660280),(1680,1085487370991116408),(1681,125357748551812),(1682,125357748822163),(1685,314474553190431071832119705631),(1686,104464746012807),(1687,122408425186410819356295234),(1688,119688342092277903713206338),(1690,111225787599528250737033264),(1692,99515802632220),(1693,106115020120092),(1695,13614134027244725207072),(1697,8560226109437932347527),(1698,13154820243),(1700,711638567697113118),(1701,1720444885033402462),(1702,72845455265533977341075596),(1704,107599010100150317097787465),(1708,7674638256168252850309),(1710,12987079847173117173777),(1711,2535541389237231520466240081747990),(1712,12986944728737324933137),(1713,36574286196927723666481184),(1716,2535588431865492539136796390588438),(1717,309521886338974382107604000793),(1718,139100368904345),(1721,124825428261900238379884582),(1724,1153060609002873052),(1725,87971198992517),(1726,110511657263237),(1727,9445746389468392456351),(1729,309521583664748079433361129501),(1730,87971199107219),(1731,905323041642455173),(1735,1013416029299310728),(1736,14020520895449146540148),(1737,59244043571592082783936616),(1739,106114013454489),(1741,4686035998005518393373),(1743,1026920232118288516),(1745,38388007003775639711350813),(1746,14093884491596093440062),(1747,15089828501747556081668),(1748,896311993962717318),(1753,5903665252851260727429),(1756,9445818464107209556049),(1757,12618036868861838041110),(1761,16980385988),(1762,1139543212447015076),(1765,314473646385412920766806753312),(1766,12987016787982039588881),(1773,125908846977172),(1775,114852565098911131373150253),(1780,14966956190),(1782,815239504021627030),(1783,38387453493361538668937248),(1784,99516138307731),(1785,9445818463007429746864),(1788,84122706968709),(1789,110511187476613),(1791,1031423831812808851),(1792,131954818097257),(1793,8892375602350102446216),(1796,927845987111796879),(1798,12986944728737324982289),(1801,14093884498193632993367),(1802,31133566520765789206003734),(1804,12987079838376688615455),(1806,106114617516182),(1807,314474552969101674194794111049),(1809,842260551560233107),(1810,16980336836),(1811,10603995231),(1816,3579082729299630088217),(1817,1720444884026613847),(1818,115465033918161135172050969),(1820,2576128491667288936085707345477676),(1822,1585320401457225760),(1826,12987079838376689066064),(1829,279807395833728110513388732462),(1831,111225344855152481960271920),(1833,14093884496543895789647),(1835,14093884498193834369118),(1837,87971199090711),(1838,5829873742162616893465),(1839,124826276857169123925016614),(1846,107598678076772488547999780),(1852,77380144848953015792959657),(1856,262474421489161483201370275844),(1857,1013398437112578076),(1858,105014904504479),(1859,886453928013460645695354896390),(1860,106115691282594),(1862,8264902534729476866100),(1863,6678405983748827086872),(1866,77380587377136757714043042),(1870,12987016787981905371153),(1875,104464947339399),(1880,69218419633349396719222920),(1882,1008893737839919200),(1887,96218610131094),(1890,945897415875457571913424764975),(1893,10884056434532395089986),(1900,123705729687700),(1901,87421308928120),(1903,7084410011350776119444),(1904,103670075013913113367658534),(1906,716156463525953656),(1907,1013429776952729720),(1909,1013432525396369528),(1911,761192459464155256),(1912,62870636594528677679530000),(1913,1139543212245655772),(1917,7121298999746992775313),(1920,34155954870289456265691158),(1922,1013431426018943123),(1926,1044945627622998150),(1927,108203546837467422882717769),(1930,1062975419631083653),(1931,126036604642849102045700197),(1933,103670923627195846659727454),(1934,9445602257236141539471),(1937,900804048248143944),(1945,9445602263833278513314),(1952,9445872482558760181905),(1954,1080989262948409417),(1955,905307647540011128),(1957,11275280437),(1960,1153027619224281241),(1964,131956697145449),(1967,720663361822556296),(1969,9445872497402972487837),(1972,115457101755155196991250463),(1973,8117297059694409482372),(1976,1139510223205318804),(1977,1008898683628757088),(1979,92367433441385),(1980,12885336089),(1981,125352782274665),(1986,1026904286045216792),(1987,9445872497403442348194),(1989,125357748330601),(1998,60452526669360484243980304),(2001,8117414157133615865989),(2005,1747451636101980164),(2014,500914421684384458613345004665379018375214),(2015,1540300897656692758),(2016,864774699459452952),(2019,1008890439170834528),(2020,62870046294216368882516103),(2025,8892235973167320187033),(2026,990876039654703224),(2030,900799098364567561),(2032,11275534389),(2039,1008889887535661109),(2049,6641530511650326749316),(2051,9335137974922786513058),(2052,9335137974920974377105),(2055,1031438677367398553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724843 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc2ca858d0831 0x317420ccb2d07e6 0x3e2c3048c030e1a 0x28442e78bd91406) (w 0xe9c567837905e2 0x255c26e8e890852 0x281437f8a0713aa 0x19c2a685db069e)) (q (w 0x5140538a0f0e92 0x894484892b11c6 0x15364ff82370462 0x134a09cc1391905) (w 0x2cc3a4854d0c2a 0x204a269c0db12ae 0x5e40ba81230bee 0x22f44f88141188a))) (q (q (w 0x161c2ca82e3133a 0x173c5398aa3114e 0xffc164892b1422 0x281c4ea83eb1d12) (w 0x24240538a0f0dfe 0x255c5c283a717fa 0x153426981630e92 0x36c059874913fe)) (q (w 0xcec6cd8a0e81b7 0x8a4484821d1256 0x25820b1ca011422 0x1e0c1438a0f0b26) (w 0x24240b1802b054a 0x28040f6821d0452 0x24241d38da282c7 0x346c62582871422)))) (q (q (q (w 0x283c500802b054a 0x3a02164c95713f2 0x389c2b7856b0aaa 0x3c8c0ab802113fe) (w 0xb2219dca070282 0x2cc06d81631e96 0xcec70e8ad089a7 0x164c2c48a811212)) (q (w 0x1c3462e887d0b1e 0xe9c50886ff12ae 0x139c7918b8e8677 0x255c2c98909078e) (w 0x63c09980c0878f 0x8247048f9d013a 0xe8448481e503c2 0x38745c7892b15a2))) (q (q (w 0x268c0a081c70d22 0x189c284856f0dc6 0x384c5398e450d46 0x225c5408a9f107e) (w 0xf1c38f8971111e 0x170419d86331f16 0x281421383a713fe 0x2844387834f0dfe)) (q (w 0xcee4ab89f9141e 0x106a1e3cb2515e5 0x3e2c12f857306e6 0x2284591870d0c66) (w 0x171c3b4873d1212 0xfac74483ff1256 0x134c508870f0676 0x27e450786ff0592))))) (q (q (q (q (w 0x28044ab80b302c6 0x346c015416381b6 0x262414e802a8593 0xcee471838f070e) (w 0x131a1b9c74515f1 0x27dc7c544c782c6 0x25c42e083a71456 0x27fc269c02b0dfe)) (q (w 0x164c508838f1312 0xac68d8909040a 0x238c19d8a0f098e 0x2cc5038a0102c6) (w 0x151c11d416381b6 0x7141a784270dc6 0x1f5c1c783f701ce 0xc0c51582b50c66))) (q (q (w 0xf041d7867707d6 0xf8c351866d074e 0x10245608b831516 0x67c38786ff02c2) (w 0x174c4fb433b840a 0x139e5938772898f 0xebc43e8b3d1a62 0x317438689410782)) (q (w 0x2854304863719e6 0x1c3c37f89d9142e 0x131c2e285bd0b82 0x28641028661074a) (w 0xe3c5e4454d8b82 0x2cc19d854d0acf 0xcee015816301b6 0x15363aa83d31215)))) (q (q (q (w 0x389c2a682191215 0x2cc2e08567069e 0x159e1e9894e8a9b 0x244c48786371455) (w 0xc0c573459b9222 0x34ac5608a8b07c6 0x28222dec70f03f2 0x166c2b38671126a)) (q (w 0xd3c33083a5098e 0x102437f85bd0056 0x28ac32289328b37 0xd222e9c921126a) (w 0xffc1e9856718e6 0x19144898a088acf 0x34ec2b3891111fe 0x174c37f802b0812))) (q (q (w 0x166c20486ff0b7a 0x58c059833b0a9a 0xfd4579433b8056 0x164c69c855a8a9b) (w 0x23c61d45678b0e 0x159c1c788ff0b37 0x2cc19d85931a36 0xc8219dc02b02c6)) (q (w 0xcec081ca210206 0x21447a43218056 0xac68d88d08677 0x16f62e088e48acf) (w 0x20fc1bb814d0d81 0x221c0d08a87153e 0xf041d7887f10fa 0x1c3c37f8c5d0e1a)))))) (q (q (q (q (q (w 0x174e47281a18b26 0x102432d84c711b2 0x159c47688d702d6 0x174a2edc02b0b7a) (w 0x159c2de85db1f0a 0x159e0b5840911da 0x16f60f68ded061d 0xfdc0dc86451779)) (q (w 0x1c343e687d70722 0xb5c59187b3056a 0xe5c41d866d0606 0x17ac5608a8b1706) (w 0x1bfc015840907c6 0x14420dcc5670e1e 0x164c56d81770146 0x14942de81b90b0e))) (q (q (w 0x6e601585671c4e 0xb5e6018c0718b9 0x159c0dc821d1855 0x36c0b1802b0166) (w 0xabc13089d68373 0xd3c33084610146 0x25c42c3851087c7 0x1b72230c3a70dfe)) (q (w 0x118441785bd997a 0x54c0ac81ed1896 0x176e6c3882e8ba7 0x176c2308b93061d) (w 0x55c0a9815907a6 0x6e41f185d31896 0x2cc190833b0ace 0x367a0dcc02b02c6)))) (q (q (q (w 0x10e464881351bf6 0xf8c2de885a8643 0xc86190815902a6 0x2cfc1f1c38f1319) (w 0x31f442d843980b6 0x376a230c3791752 0x3dcc6cf8c5d0b0e 0x1c3420c8c028acf)) (q (w 0x107c569860905ae 0x159c33084c71d1a 0x173c21c885b020e 0x28a44ee8eb5125e) (w 0xd2451381410dfe 0x257c56782f1078a 0xe9c01583d3121a 0x3dcc429410791ce))) (q (q (w 0x41c234844f027a 0xde45098461074e 0xf8a083c8e70056 0xde64af8acf1c3a) (w 0x2bd442d859b07c5 0x41c1bc8ba906f2 0x6e4518832111ce 0xac0b180db0166)) (q (w 0x1df434482b4820f 0x18bc27486b510be 0x332437887110c5a 0x2a1c59380cf0e3e) (w 0x1c342c9887f10fa 0x29a448d8a4d0dfe 0x9e452d89fb1eee 0x9d41268acf05e2))))) (q (q (q (q (w 0x6e61e983a71466 0x17cc33082610ae5 0x9360ab83a311ee 0x24fc63681f5097d) (w 0x504511824d1c4e 0x3a2437f859306f6 0x6e44bf8a691236 0x28cc1d383d307a2)) (q (w 0x6e4151836a8373 0x41c05980db02c6 0x2a3c67841078056 0x41c3a2829d07aa) (w 0x3d2c083c0b30056 0x6e433084da8373 0x58c74483490d2e 0xff41fc80b30e8a))) (q (q (w 0xa761d28f4a849b 0x41c0b180b3049a 0x93456581b8849b 0x285a126c0b30e8a) (w 0xc450943218062 0xe8e0188a1486f3 0x3f4c27790031851 0x2dac17d8279166e)) (q (w 0x2bdc19e81b90cc2 0xd740b1824d07b6 0xa740598745020e 0x58e08381630166) (w 0xfda0dcc58f13d1 0x15ba126c2b50fae 0xffc696429d970e 0xbee10483b4856b)))) (q (q (q (w 0x1c1453c8a8716e9 0x150c2bf43a58cf2 0xf8e1818b2a87ab 0x1a8220cc4e91655) (w 0x1c440d2441f85d6 0x2f7c1e344398b12 0xb4616887c4878f 0x19e44ac87230749)) (q (w 0x37c40154461950e 0xdb61b6802a88d3 0x30209ac1350055 0x12fe07c80f305be) (w 0x167c263c0191691 0x131a26dc5ad1e0a 0x2d42a744c7803a 0x13be0068b4d037e))) (q (q (w 0xaa2a7cb150055 0x162c362413b8276 0x16bc26345678b76 0x14dc26345738b42) (w 0x15fe3b38faa8a6f 0x395c2cdcaa11981 0x16b61968a9c8b3f 0x36ca2dec5a916cd)) (q (w 0x3c3210bc21702ae 0x16cc64045d3889e 0x17761a58d588bb7 0x4c21e9c3d30055) (w 0x13c22f1c6790cfe 0x2ea401544f18c6a 0x10b4803842a8bcb 0x19f416586108be7))))))) (q (q (q (q (q (q (w 0x17de2c488608597 0x24722fdc5bf16a5 0x2d92300ce571542 0x1d1432546038d2a) (w 0xbfc28a84828c2b 0x97612e802a8907 0xaa1b5c36b0055 0x99c015436f86de)) (q (w 0xf161e2802a84cf 0xaa1e8c3d10055 0x4dc015437186e2 0x4a6094802a826f) (w 0xaa09ec13d0055 0xd741f4426184c2 0xf361e6802a87d3 0x9b2131c2630055))) (q (q (w 0xd74138426d86ba 0x9ce1ae827284e3 0xaa1b4c3690055 0x2adc01543df87be) (w 0xf2e1e5802a8c4f 0xaa314cc230055 0x2fb4015464b965e 0x19c65b6802a8ccb)) (q (w 0xaa340cca70055 0x276c0154689971a 0x1a56449802a8d23 0xaa34bc7770055) (w 0x349401546b199ba 0x1ad65e9802a8d67 0xaa1eec3dd0055 0x2ffc01546b98f06)))) (q (q (q (w 0x1b066c9802a8d7f 0xaa362cc370055 0x254c01546e192a2 0x1c466ff802a8dcb) (w 0xaa152c2a50055 0x25e401541eb83d6 0x1cbe65e802a8e47 0xaa39ccd6d0055)) (q (w 0x3ac4015403d807a 0x1d9e747802a8eaf 0xaa3b9cedf0055 0x27dc01547779046) (w 0x1e16657802a8f07 0xaa3dcca7f0055 0x3e1c015445188a2 0xf961ae83e48f7b))) (q (q (w 0xaa3e2cf710055 0x1b7401544dd89ba 0x1446288802a8dbb 0xaa14dc29b0055) (w 0x9ac01546178c2e 0x1a7e34f802a84d7 0xaa3e3c35d2005 0x944015447788ee)) (q (w 0x1f366a2802a84a3 0xaa3eacaf50055 0xd5c01543fb87f6 0x496092802a86af) (w 0xaa00ac35d0029 0x9a4015431f863e 0xd762fe802a84d3 0xaa042c0850055))))) (q (q (q (q (w 0x474015433b8676 0x40e081802a823b 0xaa22ec45d0055 0xdcc015406180c2) (w 0x14c6298802a86e7 0xaa2fecbd90055 0x1364571402b98ca 0x136611b85430e92)) (q (w 0xc2c1f58cfb1445 0x6cc1a78237085a 0x29c510874900ce 0x190c50b430b943a) (w 0xc2e06d830b0faf 0x43c3048d0d06dd 0x5042fe8167142a 0x317470e82790b0e))) (q (q (w 0x1e3453c83a70322 0x3a24444887f1596 0x13743868a23142e 0x22fc03e838f1316) (w 0x7b411b823911ca 0x1bfc3eb830b0f0a 0x256c05380db1442 0x131a03eca1d0e92)) (q (w 0x263a185c5a30b62 0x137650984091636 0x5e409188b100cd 0x284c26e888102ea) (w 0x239426ec4091636 0x2244f28b0e8bfb 0x14ae29585368faf 0x8bc182830d01f1)))) (q (q (q (w 0x16040cc422f8796 0xce01981908333 0xcf410e8d070cf5 0xb1c06083e7113a) (w 0x4341d081890326 0x30658789771dca 0x1f1419c8c591275 0x48413a86a317e6)) (q (w 0x182c5378b9501da 0x147c3858a5f1196 0x2d142c587b10a3a 0x21456485fb0bde) (w 0x27cc529820b06c2 0x11cc37786eb12ee 0x20dc410885508be 0x4863b288a51502))) (q (q (w 0xdec51e872f120d 0x192c5328e890e0a 0x191c31782750d2e 0x4844e782a51332) (w 0x117c51786ed12ee 0x3bc2090c82110aa 0x397a182c5090a46 0x311c48e430d8b82)) (q (w 0x1bcc18343618b26 0x1c5449d43e78dde 0x2a7c54081411db6 0x16061c388f48a6f) (w 0x1f1a317c38711a1 0xd3c73c467b96e6 0x2cc4e646ed8e92 0x1c56380846a8e17)))))) (q (q (q (q (q (w 0x386208ec11d1439 0xb4c0b847c583ea 0x17ce3a285f285a7 0x189632f82630c49) (w 0x1c4415288b11b1d 0x4d41b647c7826a 0x1f8e2c386268fbf 0x288c4c5865918b9)) (q (w 0x1f1c3f18a1f13fe 0x1f7c1768a21074e 0x196609a8c291382 0x17f60b085fd1381) (w 0xbe632d82f9092d 0x3182230c46110d5 0x152c184459b8b36 0x2d454a84a70942))) (q (q (w 0x3c006812b042e 0xcac60a400f844e 0x4ae32086a50a46 0x85e50f88af0cb1) (w 0xc32184c12f1851 0x4d40bb430d84ea 0x170469f86d08943 0x2464104832b0d4a)) (q (w 0x28bc52f8a491196 0x131a253ca1f1332 0x2f3c2d28c3318c6 0x1fcc0468859089a) (w 0xea2a5c5831176 0xab2032c48f00ca 0x1ac2a8817901de 0x124c4aa84cb00d2)))) (q (q (q (w 0x1ae32f8401201e 0x152c04686291e96 0x21642c188bb0fe6 0x1aa077c44d0612) (w 0x22ec3f9854b011a 0x113418488590b06 0x13cc2b98aae80d7 0x2164265844d090a)) (q (w 0x241c29289ce8803 0x1216265855101d6 0x121429784a714cd 0x142420084930c66) (w 0x3bc04685870c52 0x160c45d87f30a96 0x1ac226830910b2 0x12160468c988803))) (q (q (w 0x2994253c36114cd 0x24ec2e1891903ea 0x8cc03244f3945e 0x121427985231196) (w 0x297c2b980eb139e 0x1004247846d145e 0x152c0778a1f00d6 0x18a445d87f3011a)) (q (w 0x30a42c18309089a 0x23421e406590b2 0x2c3a035c497091a 0x129a075c5831176) (w 0x232c104893b0b86 0x23ba077c919145e 0x299450f80ef1562 0x124c2d0806909ee))))) (q (q (q (q (w 0x18a4075808d0032 0x216426585090612 0x1ac29685470a86 0x113445d85830cb6) (w 0x13da075c0650e7e 0x22ec2c1806b0a86 0x1134032865b0e7e 0x113431480eb1e96)) (q (w 0x16dc347847480cb 0xefc6498b7e80d7 0x18bc2c08703070e 0x25c453340eb9fde) (w 0x81438383bf01df 0x29945178919143e 0x2b1c33b80eb11e6 0x151c2a1850900ca))) (q (q (w 0x30a401a80a5089a 0x151c296806b0b42 0x124c24684cb0a86 0x161c32d8065089a) (w 0xc44aa847081d7 0x762184c5df01d6 0x3fba0ecc30900ca 0xa120ecc1d900ca)) (q (w 0xd405242858e92 0xa1430282391852 0x150c032844d0376 0x30a20ddc749111a) (w 0x6ec7e04285806a 0x3ac03281d9070e 0x9b6150826c83b3 0x11c44aa81bb1ef1)))) (q (q (q (w 0x19447980eb0377 0x9b4371430983b2 0x10427e8f0d01fa 0x30a43478d1d1a42) (w 0x196c22683091c4a 0x6ea07ec1d901d6 0x113447980fd132a 0x3ae0ec80eb00ca)) (q (w 0x19407580151851 0x14f200ac44d0ab2 0x1e2a075c0190a5a 0x3ac0328c29024e) (w 0x5442c85b10b46 0xbe207ec44d0cb6 0x21642d180fd050a 0x30a200ac44d002a))) (q (q (w 0x1aa07ec0150276 0x129424685590a86 0x196c39f843d093e 0x3f422680150f9a) (w 0x3ac29c857880d7 0x54228844d00d6 0xe3c073406b8cb6 0x324c37f8cf281d7)) (q (w 0x3ac47388f511b2 0x273c689893a8377 0x1e340b38389028a 0x23cc03d85f11086) (w 0x232c4cc8a1f040a 0x6ec48c88f3145e 0x98c1b486d90daa 0x14242a38b550c3a)))))))) (q (q (q (q (q (q (q (w 0x156408785870af2 0x2f3c71284ab1852 0x1f3407e845100d6 0x194226873f002a) (w 0x3ac54840158cb6 0x1ee094836e80d7 0x205a07ec3a706d9 0x6ee1418b0f12d6)) (q (w 0x112c3a641d9863a 0x16a43cc8443098e 0x2464465893b179e 0x80c10681f7145e) (w 0x23cc00a89cf0422 0x15e2136c1ed00ca 0x2f342de8b0f13d6 0x28bc5e7852b089a))) (q (q (w 0xec61442f9802a 0x2f3c29581ed012a 0x216457e80d3002a 0x24ec10088cb145e) (w 0x23cc17c891903de 0x2f5c614403b80ca 0xec25f80890fe6 0x169457e8eeb01a6)) (q (w 0x80449d88cb10b2 0x14ac17c891903de 0x23cc00a8a2f179e 0x30a201dc1ed00ca) (w 0x1f5c2474089824e 0x34c64281e709f6 0xc2c2ac40958a5e 0x113439f8089012a)))) (q (q (q (w 0x232c13681ed002a 0x24640fc893b041e 0x194479803b040a 0x2a0454f80088077) (w 0x2561fd837a8113 0xfec052c2d90149 0x15744e787d7006a 0x26647f083890f9a)) (q (w 0x2abc245865f090e 0x23cc00a844d0e7e 0xc7c052403580ca 0x9a44e787d71d12) (w 0x26647f083890f9a 0x1cfc245865f090e 0x29603288f3089a 0x16c02e8095139d))) (q (q (w 0x25ac58783890a02 0x34e03288f30e7e 0x1cac39282a11e65 0x1f342ac8f791fc2) (w 0x187401b82e701a6 0x113439f80a516aa 0xd601a806511e6 0x15647f084d7158d)) (q (w 0x296032844d0f9a 0xd4052828501a5 0x29942c98d5e806b 0x5141b68697074e) (w 0x15943b140a58b86 0x195414580771dc2 0x2243c3883702ce 0x2c3c0248a670d4a))))) (q (q (q (q (w 0x170c052810f0252 0x246452989f3028a 0x29652486410592 0x1d5412783190525) (w 0x1dc11082ed0d62 0x19543b188cb14ca 0x10742b28dcd1766 0x66c78d87ad106e)) (q (w 0x25453382750b82 0x28bc052893b1db6 0x246452989f300ce 0x2924320831f0592) (w 0x5452f8a1f1332 0x1d5c01d806511e6 0x207a03bc0350e7e 0x1de03b89cf00ca))) (q (q (w 0x189414d84d71619 0x216403b89990cbe 0x1de01a8015089a 0x2562e086a5197d) (w 0x14ac24b865f1fc1 0x542268a2f179e 0x29603b803500ca 0x297c5248095143d)) (q (w 0x161c53280a50076 0x15a204ac01514ce 0x11945408b2717f2 0x1da069c5bf0d4e) (w 0x672093c0651fc2 0x2c3424e84cd08e2 0x2b1c0f3c65f002a 0x23cc2268f791106)))) (q (q (q (w 0x49c03b803500ca 0x19fc5cf8e30824f 0x1dc4041420f8b1e 0x20dc403816718d6) (w 0x2094540858f0f1a 0x155408885651952 0x1d6c2e18003000e 0x2a241074003828a)) (q (w 0x299a003c5c31c7a 0x299441b8a9f1cae 0x170c524801514be 0x287c05281271276) (w 0x24641a681d88223 0x4446358bb31196 0x5452f8a650042 0x294093893b0b86))) (q (q (w 0x197c7bc8095143e 0x19447980771fc2 0x3c5418e87f28223 0x1242c981e71232) (w 0xd47408759053a 0xe0c0018fe10b86 0x1c1c003880708e6 0x3c0452989f300ee)) (q (w 0x24ec0a2875b1492 0x5452f8a65024e 0x287c03288f3014a 0xe088803b012a) (w 0x148c465834d0375 0x1e0108bc51ef2 0x15ac3798dcb14cd 0x14242f788371502)))))) (q (q (q (q (q (w 0xec0038459033a 0x5452f80a5006a 0x19447980771492 0x197c00185b3063a) (w 0x220c3a88f62800f 0x5040a2893b1d7e 0x23cc00a873f000e 0x2c3c05285df00ca)) (q (w 0x8400185b3063a 0x1e03280771fc2 0xd3404ac3ff176d 0x4461d383b1139e) (w 0xf2457b8279163d 0x9e412f82c6824f 0x76656e8b1f055e 0x79e2f587930359))) (q (q (w 0x9c37a86eb06cd 0x1e5c54f81a9181a 0x9e42188370ed6 0xab407a827d1b51) (w 0xd34071819d01eb 0x37342f788cb0a12 0x1ccc5338047004e 0x46401081e70b0e)) (q (w 0x2bc0be83f9057e 0x3f8432f812703b2 0x29452480071232 0xc00a8a5f0076) (w 0x1dc7bc873f006a 0x3d2013c06511e6 0x4441a6819d008e 0x161c46585090e66)))) (q (q (q (w 0xec2f58dcd0bde 0x29403288f300ee 0x49c48c801514be 0xd432f81d9057e) (w 0x1fca023c0030e7e 0x3d61fc8ea70752 0xc0403980cb0755 0x7440e98f0102ce)) (q (w 0xb8c07a893b028a 0x9c02388430f1a 0x49c0ec80af02fa 0x24647f0865f1ef2) (w 0xec529873f000e 0x4640008021006a 0x292400a8a5f014a 0x194479800300ee))) (q (q (w 0x650f80a5034e 0x2ebc1a682650375 0x22441b8dcd1196 0x299c08585c10d4a) (w 0x197c09381d9015e 0xd439f8f791fc2 0x292400a8a5f014a 0x23cc0018077143e)) (q (w 0x22003c14100ca 0x2654f8a810b82 0x1944798f7900ed 0x2bc0848dda804f) (w 0x49c0ec80df0376 0x232c7f0865f069a 0x17042f58dcd0b0e 0xd401d873f14ce))))) (q (q (q (q (w 0x194479800300ee 0x5452f80a5143e 0xf3a023c027106e 0x8640f484c701ae) (w 0x24ec1f58699174e 0x1a9471a82cf0e66 0x297c2d983db14ce 0x6aa057ca9f1502)) (q (w 0x201c3678591098a 0x332c536879710de 0x1bcc1cd8843107a 0x303432a8399181e) (w 0x299c2e086a51c66 0x2c3ac87dd0f1e 0x50c0a28da70ebe 0x102452989f3028e))) (q (q (w 0x170435280888017 0x246408b800b14ce 0x401d873f015e 0x292400a8a5f014a) (w 0x194479800300ee 0x2a7c5408007143e 0x23cc03b8f79008e 0x38c2a8400780ca)) (q (w 0x1904248899909ea 0xbc415e8af70c66 0xfac2b483f708b2 0xb3c37886f30e2e) (w 0x17643528e35181a 0x287c2ef8a670bae 0x2c9c54085b914be 0x1f640138409153e)))) (q (q (q (w 0x2a0420e85650eb2 0xd44f9844d0e7e 0x292400a80a50002 0x287c03288f30006) (w 0x12b2000c0070b72 0x3f84110865f069a 0x1dc01a844d1ef2 0x17bc2848dcd1196)) (q (w 0x1944798001106e 0x16e401d801514be 0x2942ef80070bb2 0x1e2e081a08003) (w 0x2e2868015050d 0x14c22d882d1575 0x38d42e783f507e6 0x9e3ce8bad14ee))) (q (q (w 0x21d201ac51f0c35 0x15c144403b8b8e 0x15e06a806c808f 0x1b65068dbb143d) (w 0x292203ec07d143d 0x2efc4654089864a 0x296194832d01ce 0x2352057c1350dc1)) (q (w 0x179458740cb848e 0x25dc75f83cb0eee 0x4dc34840d59d4e 0xdea06ac0d51db6) (w 0xd5c13e82a905ba 0x1e0c37282630cba 0x3a1a06bc38111ae 0x2c9c3d880df8f52))))))) (q (q (q (q (q (q (w 0x2bc443e858d0b9a 0x117c2358c5d1806 0xb74154866111c6 0x23441bd88f707d6) (w 0x4ec1b4804904fa 0x23b446b816b06ae 0x23a438088eb0716 0x35c7c2803111ea)) (q (w 0x2374472838100d6 0x161c01540e3874e 0x199474288d31946 0x192c01888f511ae) (w 0x11a2015c8dd0702 0x9f416388410742 0x23dc015837b162e 0x235c1d380e30c96))) (q (q (w 0x35c47487010362 0x23741c088e500d6 0x29e463a85588057 0x328c0748587113e) (w 0xdec1dc8e8511a6 0x4ec13e88d111ee 0xdb4127825d06ae 0xc447a802b06d6)) (q (w 0x23a47c287010c12 0x235c47588e501ae 0xae46e838100d6 0x2c8c4c3846b11c5) (w 0x3a443988a111ce 0x234446988f707e2 0x23d40ae806900b6 0x1ac01883570276)))) (q (q (q (w 0x1c0401588dd0702 0x23741c0813b12e6 0xdb4034c03111ea 0xe04035878311d2) (w 0x35e46e88af11ba 0x328a071c031115d 0xe9c07ac8f71776 0x35c07188f50e02)) (q (w 0x234c47488e500d2 0xe040d8884102b6 0x42601588dd00d6 0x4240ae80f511a5) (w 0x38c47a88e500d2 0xac46e88e90e02 0xaaa034c0d7074e 0x19741ab827d00b6))) (q (q (w 0xac03486e504c6 0xae46e838100d6 0x16e6608aa101d1 0x3182034c5710e19) (w 0x2a7c3d88b8919fe 0x19a42e485cd150e 0x1c3405e887f10fa 0x23dc352870f0dfe)) (q (w 0x239401888f511d6 0x5ac01588f10776 0x38e2035c8dd11da 0x395c3348ce307de) (w 0x21f454f86a518c2 0x1c3c43f8a871712 0x38e3f8813081af 0x138c35785cd0661))))) (q (q (q (q (w 0x239207aca9f1502 0x1c32084c8f30062 0x23cc47a87051f0a 0x1e744508b2311d2) (w 0x300a085c8f511ee 0x42c47241118b8e 0x4241ff88d307d6 0x19c32e84ce8217)) (q (w 0x235c3a483490d26 0x23c41dd89ca824f 0x23ac38388f3024e 0x42447a810b07f6) (w 0xff41fc88d71d12 0x442093c8f707d6 0x23dc47a88e70776 0x190c088413191e6))) (q (q (w 0x4c400a88f311c6 0x42c475812711ce 0xffc46988f707d6 0x1ac084c10911ea) (w 0x49e3c180e68217 0x1ed2098c5871945 0x8245bf4143964a 0x148c10485f0828f)) (q (w 0x7943fe8ad8833b 0x146c39d41a1842a 0x174406481d48357 0x6c665d873c8193) (w 0x287c324811d0849 0x317208ec217142a 0x288c09a811d01fa 0xf448540fd943e)))) (q (q (q (w 0xa9410b85870b26 0x288201ec0fd0bbe 0xf626e803d0d72 0x39a07ec2af01cd) (w 0xcf4217411d84c6 0x212c48d41bb8e92 0xaba0e8ca11119e 0x1c44131865d1dde)) (q (w 0x175c77281e883ab 0xf141e980330bba 0x1a243a5819101a2 0xce176821d12ee) (w 0x150436d826b0181 0x2bac03284c30066 0x30bc344874b03aa 0x295410e85df1196))) (q (q (w 0x3061768977078a 0x25c43778e5b1951 0x8242c983a70b82 0xf410e8aeb1232) (w 0x299c1768a6507a6 0x142438281a483ab 0x232c0608033147a 0x2954387859303aa)) (q (w 0xf4c1e88a651232 0x177c4bb83a705da 0xce533803d0b82 0x312060c5c11805) (w 0xcc51740c585c6 0x7560008a3c8067 0x21f454f84e31741 0x2e0058b0283b3)))))) (q (q (q (q (q (w 0x201a0f2cc5d0545 0x34c28e845f01c6 0x244448b8909074a 0x164c2c785890a22) (w 0x2e2c52b81e50b0e 0x21fc43e8887150e 0xe9c0b0816b0e1a 0xf4362824f07a6)) (q (w 0x2c17680850dfe 0x2e82071c7df054a 0x11520f3c2a50016 0x280422f8a330d4a) (w 0xe945938a2500ca 0xe9c386887f10fa 0x1bfc01e86c5049e 0x28b451382a50016))) (q (q (w 0x1f7c176808501c6 0x2143608a3281c7 0x1f7c152800b05da 0x14a403f847f087e) (w 0x221c0ec81e71716 0x2bc438685870b1a 0x289c22f8a3318ba 0x5840b58a29121a)) (q (w 0x1bfc07383d3074e 0xa9400582ed010a 0x38c35e81070fbe 0x2c0415141e7807a) (w 0x1c342c9887d1222 0x1af408381e703ca 0xf437f800b01c6 0xbb404283d3074e)))) (q (q (q (w 0x2e3ef86c5054a 0x299a071c5931231 0x1f7c17680850e1e 0xcc3e2893a83cb) (w 0x1c7c44b883f0546 0x1b141d3891903ca 0xbb4042800b01c6 0x1b72071c7df07a6)) (q (w 0x2c1528a0d00ca 0x389c0908b7683cb 0x1b1437782a30066 0x292422f83d31232) (w 0xf40f2800b0fbe 0x2e0058a2f01c6 0x5643f9845d1b1d 0x8dc193878502a6))) (q (q (w 0x2c11b81750016 0xce04580e68017 0xd82005c1350015 0x13e406e403d8b8e) (w 0xadc1a3806301f6 0x287a031c0910466 0x4bc436408b8b82 0xefc2c980ce81bb)) (q (w 0x48670688aa81c7 0x79639684230e65 0x620f3c2ab01cd 0x1cc20f4c5af0b42) (w 0x194c52442099a3a 0x23842b0420f8c7e 0x11740a98159003e 0x81c04888ac848f))))) (q (q (q (q (w 0x22aa103c8f91252 0x7cc0fd801f0122 0x32c40bd8153040e 0x81e09a81ed02ea) (w 0x81e10381351db1 0x91c10388910581 0x67c20481610e42 0x22440f6817b040e)) (q (w 0x7fc4944207840e 0x33dc46041ff90b6 0x5640a981ff03d6 0x7ae10381ed02ae) (w 0x7ae0f581350581 0x640da853f1f91 0xdd402e8b0703c2 0x1aa0dac0cd031a))) (q (q (w 0x7ac20481ff871a 0x28bc10888f2840f 0x13ba123c1eb040e 0x14cc29f854509b6) (w 0x4dc05a8d5916f2 0x1a54079426381a2 0x35409b8681016a 0x3440c68edb1dce)) (q (w 0x25dc35a40f3880a 0x7dc47940f381e6 0x7ac0f680f31276 0x19a079c247040e) (w 0x56c3b388410d22 0x22a40fd88d302ba 0x3cc123819f03d6 0x83610688ca826f)))) (q (q (q (w 0x3ce10380f3026e 0x7ac47982070419 0x7ac4794137840e 0x2ec7e4420d840e) (w 0x3a1459982d91dd6 0x15244bb80cd1696 0x353405d889c84cb 0x2c1c06a8281031a)) (q (w 0x2ee132854906f6 0xf2c1338777161d 0x2ec0c6c4051d0a 0x63205dc97704ca) (w 0x98c587418d92ee 0x3541408b4f1796 0x2ec092818d06f6 0x6d4117836c8177))) (q (q (w 0xdaa06ac37b05b2 0xf7464f8bc318ae 0x3542028e850796 0x3406681e31dce) (w 0x7dc49d89770176 0x91c0798137041a 0x23ca05dc1ed040e 0x2ec10389190406)) (q (w 0x1aec40c40bb83d6 0x252a06ac0eb071a 0x177c013891f0bfe 0x2a7c540887f150e) (w 0x193c382870d10fa 0x20344bb80670486 0x209c40884b10862 0x11242298813062e))))))))) (q (q (q (q (q (q (q (q (w 0x25fc3f9843b105e 0x197435d40278876 0x19c013847308ae 0x1bb2075c7f30876) (w 0x3ac4ab80150d42 0x10ec15c87f300ce 0x10ea013c0a7004e 0x10ec013897715da)) (q (w 0x19e33080d4804f 0x1de406ac2430875 0x134c41440eb8506 0xe1c34f82050b26) (w 0x9c42d843b101a 0x209c07580e701aa 0x1fcc033882f0062 0x3ac07380d50876))) (q (q (w 0x209a013c43b12ee 0x1cd441340678e8e 0x127c25584a5113a 0x1984073406780ce) (w 0x3ae2a1852a81ab 0x182079c2271b65 0x8b436640618cea 0x4de38287d2824b)) (q (w 0x18a0c6c6ff0e25 0xecc30b4063801a 0x78e3808948836b 0x34220f5c66d1575) (w 0x10cc57441f78cd6 0x81e05a89628407 0x16b202ac31100a9 0x194057420d83f6)))) (q (q (q (w 0x8be1c38a74815f 0x4b2123c6370ccd 0x119407a412d8e8a 0x2f631e80bc81eb) (w 0x39a0f8c67f03e1 0xd1407342638682 0x97612e80e684cb 0x39a133c33501cd)) (q (w 0xd3c0734269869a 0xa1632e80e684db 0x39a143c65f01cd 0xa54073428986a2) (w 0xa4e19c80e68517 0x39a04ec09d01cd 0x28c07340a18142 0x25e04b80e68147))) (q (q (w 0x39a049c09301cd 0x23c0734087810e 0x98613080e6811f 0x39a14ac29f01cd) (w 0x9ec073427984f2 0x97e12f80e684f7 0x39a04dc09b01cd 0xa640734297852e)) (q (w 0x9f613e80e68533 0x39a14dc2a901cd 0xab4073429f854e 0xa06141828081cf) (w 0x9c2137c28304dd 0xa0c33142718506 0xa8608e86208507 0x2062152c26d01cd))))) (q (q (q (q (w 0x77c1c68387020e 0x271403289be854f 0xaae13e88188553 0xab605180d50925) (w 0x90a157c2850c41 0x3a2409f424382c2 0x21f438a413f8452 0x204c4178a6f164e)) (q (w 0x204401387f3055a 0xade13a824b087a 0xa8a15cc25f106a 0x1c3443f8a8706aa) (w 0x206409f801f077e 0x11d415086770702 0x9e441a82b70c86 0x12ac03386ff0572))) (q (q (w 0x124c409828b094a 0x92c21e82970532 0x206209fcb0f004e 0xe7c1f4424b8702) (w 0x8dc3a4842f085a 0x164c0a3428b8ac2 0x4bc2ae4147877e 0x216c28f8147003e)) (q (w 0x39c04e88710516 0x19dc1c0881904da 0x204c30e813f04be 0x1fcc00a8285055e) (w 0x19c37f8719004e 0x20a4553882e803f 0x92a09fc067106a 0x20a20a3c7f304da)))) (q (q (q (w 0x92e1f580670826 0x20bc12583ff1251 0x206411b8749085a 0x4fc42d81470702) (w 0x10f415688130c9e 0x1fcc00f88110486 0x9c3148385004e 0x4fe14282a0803f)) (q (w 0x10b200fc01f161d 0x7c3c5414784da 0x154c21088668487 0x117c59380ed048e) (w 0x24a2123ca8116b2 0x2a9c53b885b0a06 0x120419b84e1048e 0x2c9c0e48b8b1aa2))) (q (q (w 0x21f44438a791502 0x19c0ef843110fe 0xe3440c864f0fe6 0x20d422f88110c12) (w 0x2c3c00f8841054e 0x20441538715105e 0x19e587801f1082 0x90c033838f027d)) (q (w 0x7c42087f3004e 0x40c4e84027961e 0x1832033c387071a 0xe044e8413f88be) (w 0x91e05180e683bf 0x9a125c0a303cd 0xa14371428b84fa 0xa863578ab28533)))))) (q (q (q (q (q (w 0xa9e1328293058d 0xab645288570829 0x1252006c00d0ba5 0x14a157c0a301aa) (w 0xade5068a1f08be 0x28344658fdd1801 0x299c5d5893a8573 0xdec14f8edb0632)) (q (w 0x3da160c27d05b2 0x393a02cc0fb00b2 0x1eec2cb832f0cfe 0xb3e3db875d1066) (w 0x9a17cc0970f7d 0x566466817902b2 0xc060ac82d9004d 0xe42b081491211))) (q (q (w 0x1ecc18080210f7e 0x173c3ce887507d6 0x24e201cc2371062 0xc063ce847d1a92) (w 0x23aa184c03111e9 0x234c47185cf0932 0x1d4167430b870e 0x1c6c0a68483077e)) (q (w 0x1c0c2f08af306aa 0x2f7c32983850702 0xcc01340758e1e 0xbe411b81591062) (w 0x163401c8a26859f 0x72c0e3857d1ac6 0x1ecc0a480751f7e 0xfd41f98bdf138e)))) (q (q (q (w 0x2e2c41f886f07e2 0x2a1c5408a9f0786 0x2214591870f1806 0x173c43f887d110e) (w 0x2814521870d1496 0x1c0c70083211266 0xc2c0b0816b0d7a 0x12640188a0e8073)) (q (w 0x1d631e86a5031a 0x22cc3188c970601 0x1c3443e8b27153e 0xc449e892b08be) (w 0x1af438180750b9e 0xe601c863d0d4a 0x17f203ac0971bf1 0x259c64041c78702))) (q (q (w 0x5540a880268397 0x5561c58a2e82a3 0x280217cc3810941 0xc06569864300ca) (w 0xbe2185c27d01cd 0x28c4af800d13ae 0xc4613086c485f3 0x5dc0ba809d047d)) (q (w 0x3b141f98046847f 0x227c315862d18c2 0x1c3c352885110d6 0x156c6c8836c862f) (w 0x9f47e38176863b 0x35400682a513ae 0x35ec0ac4325945a 0xca61c68a2e864f))))) (q (q (q (q (w 0xbe650080d505f1 0xe04197c11d0d89 0xa9c6dc4331944a 0x2cf402583950902) (w 0x2e5409b8e870d46 0x12e22f870f14de 0xee41aa86770662 0x2c9c43f8a8712be)) (q (w 0x10243a788871716 0x2a0434e849b0f56 0xbe422f8af101ea 0x277406b8a2d02aa) (w 0x1bfc386887d1452 0xcc651783791462 0x377c33b804b03ed 0x1eac198868d06ee))) (q (q (w 0x117c34e8af10936 0x2a1c387895f05f2 0x3d45938a8110fe 0x1d3c43e88871716) (w 0x277406b8a2d0812 0x28c437f8a290e1a 0x12e0aa8a2f06f2 0x1bc14a82971735)) (q (w 0x13247e38a2502e2 0x55c1bd827504fa 0x173c4978abd07fe 0x2bc424d87ab027e) (w 0x28a44ee845f0d3a 0x21f407a8b271502 0x1bfc38688871716 0x270c51783791462)))) (q (q (q (w 0x395c19240d78096 0x28c64c892f0b9e 0x2a7c4af80d71402 0x28c437f870d10fa) (w 0x12c4e18a2f06f2 0x12c4e1800b070a 0x12e5178301145e 0x289a06bc11d06dd)) (q (w 0x2740b8404b8096 0x18e05b806282ab 0x28ca05bc4d1053d 0xca4473404b8096) (w 0xaf439b42958096 0x2cf439d8ab31a96 0x184215ec70f0c12 0x95e383868704ae))) (q (q (w 0x1c1c1de8687182e 0xc061368b4285f3 0x23c06a827d0549 0xb1c12e80fc864b) (w 0x188a02ec27b00ba 0xa6a194c6c7002a 0x4c013405d80ba 0xa7a009c01d0032)) (q (w 0x97c30f401985b2 0x25c121401d8d36 0xb9c07e40338066 0x9741b5424385c2) (w 0x9f4043829e84bf 0xb861c3806a810f 0x97a089c113140d 0x12c509425f87be))))))) (q (q (q (q (q (q (w 0xb1616682c485cf 0x562166c2751935 0x56611580a316a2 0x1362198c2691df5) (w 0x354051823707aa 0xcd617388e6846f 0xce6478865311c5 0xcf64e2800b11d1)) (q (w 0x9a1a0c5a10025 0x4600d8011002e 0x2c9200bc38108dd 0x7a00dc2b303ee) (w 0x28c572401f8266 0xecc5f442b381aa 0xc063a28300868b 0x2afa1a3c28504e5))) (q (q (w 0x9e457b434d8022 0x62e0c581a0869f 0x2bca0d0c229084d 0x9321a8cb3d1722) (w 0x1aac57943558606 0x11a1b4c5c70076 0x75450642f385e6 0x756524820f0c6a)) (q (w 0xdd6488812f11d5 0xde6428889f1009 0x156a1c1c79507c9 0x1a940d543998cf6) (w 0x397c02382ac8357 0xe7e1338d108737 0x111a1d2c1051af1 0xb2c17943a9805e)))) (q (q (q (w 0x182472f82ad0076 0x18d454f85c70d4a 0x19f417a839a8597 0x37bc41b883f0e2e) (w 0x17bc6e58ba50562 0x394a158c6350d4a 0xa92179c50b1586 0x1a2a02fc27d00be)) (q (w 0xbd650688cb1fba 0x3ec13c86db0549 0x3e8c05a809315a2 0x44136822d024a) (w 0x3ee0088bfc8127 0x445b482631d11 0x39c16d82728737 0xeae2e382b085b7))) (q (q (w 0x34721ccc39906f5 0xe94142868f1be6 0xe96204810504da 0x441bd834f0851) (w 0x9e47448e94869f 0x151c05082a5160a 0x286008826d01aa 0x60c25c80b1199d)) (q (w 0xfd40d681af1ca6 0xd843b48797153e 0x1c3c2e38899111e 0x4a058c3bf123a) (w 0xb1a1b0c5b10b46 0x4452a42c78022 0xf160088a588787 0x2b420c8c0110321))))) (q (q (q (q (w 0x445b443c98022 0xf3e0088af68797 0x275a1eac0110ce1 0x4454943dd8022) (w 0xf9600886b487bf 0x27e21a4c0110691 0x4435f43e98022 0xfde008846287df)) (q (w 0x3a12200c0111d11 0x447a044138022 0x108e0088b96882b 0x1ef2212c0111ec5) (w 0x4451c44318022 0x10ee00890088867 0x49221ec0111ed5 0x441fd41258022))) (q (q (w 0x110e008880e87f7 0xb72223c0111549 0x441a542dd8022 0x4b6008812c8697) (w 0xa9a225c0110be5 0x4402e42a78022 0x3dc18a81848023 0x100417482eb00b2)) (q (w 0x8e41ef842d07fe 0x380a02ec7490a92 0x9c04d80fd19da 0x48c01940f781aa) (w 0xf60fa803c830b 0xa7c1e7804100a9 0x2c74225842f02e2 0x1061368233013a)))) (q (q (q (w 0xca02ac3c30855 0x47e0bc8175023e 0x3ce05480f3161d 0xf1410c826300a9) (w 0x8e631a8b0a80ab 0xba652f81971491 0xbae5068a1f14ce 0x91659382cd0489)) (q (w 0x8a166c45f0d4a 0x6a2011c25b0752 0x1d94014856d02ca 0x61c42b847f0966) (w 0xd641ad87a70a0a 0x8c1b386f90df6 0xefc3cf87f10f1e 0x1a3440387af022e))) (q (q (w 0x1f043fd8bdf0dbe 0x15d42e6888f0f22 0x83c22f8499059a 0x287c52989f31492) (w 0x29943878707141a 0x182c5338a2f014e 0x287c52484990b9e 0x299c17588f3141a)) (q (w 0x3b14168402394be 0x21a445180c7164a 0x173442a888f108a 0x3c3c30482cd0aea) (w 0x19e438787070932 0x3f7410081668053 0xa452440c79196 0x29940118a3d1e8a)))))) (q (q (q (q (q (w 0x27cc1758a2f014e 0x287c5338a5f14a6 0x28ba011ca0d139e 0x287c0538a49032e) (w 0x8e28080228053 0x10d426084bb14f5 0x1d94536414b8296 0x119406582ad0de6)) (q (w 0x3441e741658b82 0xffc1108305084e 0x184a0c3c0a7145e 0x119c222808304b2) (w 0x24ec0a284eb02ce 0x1dc43f882b1030e 0x52c4038205022e 0x18243848a5313e6))) (q (q (w 0x181c422878702ca 0x232c13486a510d2 0x17040cd88371b9a 0x287c53280a7145e) (w 0xcc45d68c8c8107 0x246445083db16ae 0x2594041858b108e 0x66c41b8dcd1196)) (q (w 0x17040008a3d08e6 0x287c53280a7145e 0x29240ea850114ce 0x18b2041c9cf11e6) (w 0x223c593859904ee 0x52e40387a5078e 0x108c16381391db5 0xffc1e4842704c6)))) (q (q (q (w 0x6a638c80028273 0x80625d84b514f5 0x1c3c23285cd0195 0x22841488cd28443) (w 0x1704709814b17de 0x18d433c86a50e1e 0xe620a5c2210c12 0x2b5c2cd827507d6)) (q (w 0x27cc346819f077e 0x287c110858714a6 0x19e431a86090402 0x27cc0a587070d4a) (w 0x80450f88f314a6 0x1a9433c86350c12 0x1bf20a5c70714ce 0x211c2cf889f06be))) (q (q (w 0x18240a585c90aee 0x1c1c50f81a9147a 0x20c5248a670e1e 0xdfc2808a5f0046) (w 0x9a40c3402391e6 0x391446589651276 0x66c41b8e9d14a2 0x28bc50685c10a02)) (q (w 0x23cc4e780a70052 0x299452481d50046 0xa65338a5f143e 0xab4065876517d5) (w 0x23cc1bf80288107 0x29cc57d824c8053 0x17245408a9f175a 0x1c7c122888e8197))))) (q (q (q (q (w 0x83c352870f0e0e 0x52e50f8a0d08be 0x9342f085150355 0x4e20c3c70f15e6) (w 0x28bc2dc85a90a02 0x12642e7893b032e 0x24640c382f1143e 0x52c1df83ad077a)) (q (w 0x17242e685cf1572 0x283424c820f032e 0x273c50f8a5313e6 0x250401782028273) (w 0x182411c84f106ca 0xc0ea8a3d0cf2 0x11cc387871914a6 0x2a7c4248e570b9a))) (q (q (w 0x1c1c50f888f112a 0x2d6c0018a3c805f 0x4e438c802f0007 0x299c01180291492) (w 0x2a1c001402f94be 0x4e40178847113e 0x1c640118a1f1492 0xdfc52f8a670052)) (q (w 0x1054465400391e6 0x287c5068bc50a3e 0x8140d380a7145e 0x29c5948a2f1232) (w 0xc4798a1f020a 0x9e462c4023939e 0x86428084270792 0x232c35183eb06a6)))) (q (q (q (w 0x22946b08d4b14e6 0x2a043b28919106e 0xc2e0806d0882 0x299438788f3139e) (w 0x287c524845f0046 0x140c5174023941a 0x273c00180230053 0x4141a7402394ce)) (q (w 0xf24213402f84da 0x81407741398432 0x4e448c83bf0b26 0x9e40178a650e0e) (w 0x504001826d06f6 0x273c479802307fe 0xc0148501143e 0x26c1524023939e))) (q (q (w 0xf3c76d802984f2 0x3544e783ff005e 0x29942c980ee8297 0x287c21483a70296) (w 0x1c244e7826d07fe 0x3be48c8015147a 0x299c53285c10769 0x246410280ef0e8a)) (q (w 0x23cc01189cf0006 0xa401340ef943e 0xffc07788150272 0xc192826d01aa) (w 0xa62808023139e 0x1d245a08d7f15f9 0x8c0148a2f1572 0x8e4e78003038a)))))))) (q (q (q (q (q (q (w 0x28f43d8847901bd 0x2d144a18bc50ace 0x117c52989f3074a 0x12e428583328053) (w 0x6bc2f4818302fe 0x29941df8593035a 0x59c03880790052 0xc52989f3022e)) (q (w 0x23cc0fc8145139e 0x287c011893b0b86 0x16cc1cf84248053 0x28f2038c10507b6) (w 0x1c7433b86870532 0x1a8c0dc8509077a 0x352c5e2870f0076 0x29943838a67036e))) (q (q (w 0x9b4014891900e2 0x5144e7800313e6 0x24ec2e188f303f2 0x140450f845f0046) (w 0x2a1c42a8837114a 0x2a043b2878d0f2e 0xadc412881d1042 0x24ec2e188f31492)) (q (w 0xa65068a1f0046 0x1c41f480a10475 0x1c64e78a65020a 0xd9c01d83bd06a1) (w 0x119438389f314ce 0x170c71e8e8104b2 0x3a0408c8a1f14a6 0x2a6c5d685651c7a)))) (q (q (q (w 0x2a0454f884314fa 0x1e243c3878d0f86 0x23cc0fc814514a6 0x287c524893b0b86) (w 0x8c2ef802900e2 0x246203cca3d0006 0x24ec2e188f30882 0x8c2ef8071143e)) (q (w 0x652050c0030052 0x232c139822d05ca 0x59c037807301fa 0x2a3474080210232) (w 0x15942b586f30142 0x5145298a7d175a 0x24ec2e188f303f2 0x287c524826d01aa))) (q (q (w 0x8c2ef8071139e 0xa400a8079147a 0xef42bd40738006 0x1c3c709803b167a) (w 0x38f4533803b8e0e 0x2a1c41b88a50eb6 0x1cc40e8a810eca 0x5144f98015147a)) (q (w 0x24ec2e188f303f2 0xa40388a1f1492 0x140400180230bbe 0x2a0453b8a668053) (w 0x246408b80c70f0e 0x51452480fb00ba 0x23cc50f80231276 0x9b45068029145e))))) (q (q (q (q (w 0x1c62808003139e 0xfac0b38cb90e81 0x107c121842900de 0x545af84490d42) (w 0x29940a2870f0b9e 0x1a8c6218a1f014e 0x1c42a180d50dce 0x7bc08b826d0e92)) (q (w 0x273c00180fb1232 0x8c49d8029145e 0xdfc2808a6711e6 0x11b402b400391e6) (w 0xa60458a668047 0xaec02bc90702e1 0x4cc7724071813a 0x1ce10e8ab102f6))) (q (q (w 0x2a7c4028583120d 0x19dc0f24079964e 0x148c4c986cb0b0e 0x8a411989191196) (w 0x1e4045c869106e 0x28c19381a70d4a 0x273c52481d514ce 0xbac0018a5f143e)) (q (w 0xc341bd407994ca 0x4ac36883eb10d2 0x241c46585230656 0x287c193800d0466) (w 0xa40008a3d0c9a 0x1572050ca490d4a 0xde40918a79096e 0x26404689070fe6)))) (q (q (q (w 0x193452482830142 0xa452f8001147a 0x1e4050ca670006 0x3e203cc9cf05d6) (w 0x142404e82331e3a 0x38342f784331196 0x45427288370b0e 0x24640fa81a704da)) (q (w 0x28341a6893b0602 0x5a405b80e6818f 0xf3c017827902da 0x31c1f5844b0852) (w 0x2de4e7826d020a 0x3f4006824104e5 0x287c05b80a301aa 0xe94001826d020a))) (q (q (w 0xd9a05bca67139e 0x68c54d82530236 0x117c3b58a8119fa 0x38345e28843106e) (w 0x8a446589190a3e 0xfa421d893b03da 0xc4f98a0d069a 0x31e50f85c10d7a)) (q (w 0x8242ab852d18c5 0x48c0138b3b0e62 0xfa42c1890702ee 0xa041bd40df8006) (w 0x156c0cc82bf07f2 0x5bc0b68b0f021a 0xd3406f8099011a 0x37e00183e90452)))))) (q (q (q (w 0x41405b8a67018e 0x31e4e78a6500f2 0x164c48e8a89080d 0x15413383c881df) (w 0x1a9c2834055878a 0x3ee36986d10bc6 0x2a1c5408c490e3d 0x45e2038839106e)) (q (w 0x164c0718523188d 0x8a411989191196 0x170c193800303da 0x1cc51e893b0cf2) (w 0x46650f80030002 0x297c175811b8146 0x4ae00180c7139e 0x2bec2748be103d5))) (q (q (w 0x20fc036856f1f7e 0x225c5408a9f0012 0x27cc2c9891d111e 0x287c53385c1141a) (w 0x24640978f5e8267 0xc10e86bd0266 0x6fc1eb80be8297 0x2fe0c48bc10abe)) (q (w 0x147c05f85870349 0x52c019809d1196 0x8745068707025e 0x299c3878a1f0b82) (w 0x1af400181331232 0x17f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15369576568),(1,10201530421),(2,465523892125557326400555437718122614956036),(3,172884214037704915515739414656665107464221),(4,15237582622516415488022),(5,12953264180),(6,127556838817925),(7,4868332968512300235693847414374533),(8,70124560519167615516966952),(9,14631420108),(10,16175112393),(11,900825486711398453),(12,7010555472814518886440),(13,63140865378312755687914631901024313397),(14,1139538264442904616),(15,84122639941766),(17,62569327503859650416148615),(19,9798992004),(20,8053858399),(21,1085473073514094616),(22,111225787599515054718165033),(23,626470504780333179359245893672),(24,16979533911),(25,689131016530862120),(26,12986944728737325260817),(28,60452120723882431667167285),(29,34897588905747241663119028301311114768701821722655),(30,38388006895676051561898013),(31,108313439338637),(32,5192923329039607808589119525888040),(33,108312164221061),(35,32039153918680209994088487),(37,123155570753623),(38,124826276812123779788972063),(39,4685909879624235917343),(40,19948973304261589441044484),(41,12617996332615759814681),(42,1153027618150522920),(43,5903647235703032545400),(44,7674638256168252833927),(45,314474553079768619039928582175),(46,1085491218207867025),(47,8892375588055913914408),(48,1139543209829343284),(49,7121222422059109458053),(50,15369576601),(51,138546787590169),(52,21104030033902548466423380660258881565),(53,105563317805080),(54,12618473732320418054166),(56,4462595626620964547608185720995880),(57,869282149525684344),(58,84122706944040),(59,125907571245108),(60,8854995667711586467893),(61,11007057972),(62,123708011053142),(65,314470925970277396723415048262),(66,138548733771828),(67,792723704102576168),(68,124826276888699268045021246),(69,560827381435977002195384548020666631987294),(71,110510113611816),(73,72845898068454889455919144),(74,869298093987979409),(75,84121834528808),(77,110510113595432),(78,84122371432488),(80,72542965637256087012286505),(81,110511187370024),(82,68007722723608169332351025),(83,16980385985),(84,716156463324733575),(87,110511187476532),(88,95044101696332306989392309949884281272656528949878804),(89,131954348261448),(91,626470502086689662548809416726),(93,4362502177),(94,38387859407310000103342167),(95,328065436326578057896140377906973746987030),(96,38388007003775639711572030),(97,1843241),(98,589386673684719498422297142695471054200836),(99,37481128063515546962272278),(100,708140088780875086135868735505),(101,68623971457932995414067006956781273113),(103,1711436585126035516),(105,124825760307802113252712527),(106,132506789158952),(107,125904013918248),(108,36574286151886229029330966),(109,1013416027151532104),(110,15100780697),(111,633901773564441299207682695209),(113,14020088505352818434077),(115,1044931881714384936),(116,14093884498192089227295),(117,123709689569481),(118,487305287043602413890328299680920874065986),(119,314474553079750608490246610973),(120,62569032400989367489888392),(121,393712388476550109485916627064),(122,15237582630763155349583),(123,72846082571934868997980200),(125,275400254676855087898481437303376667847042236569632816),(126,1044931881580167208),(127,900825486711128117),(128,1135037413527888044),(129,1135013217291935796),(130,1157564208629350464),(131,869261256052768820),(132,106115691118616),(133,105013561991192),(136,38388007003775639711367199),(137,13577884612119143186529),(138,15237582613719651172374),(139,20771540473457102905915024939487297558),(140,497710231481596680347828625461),(141,4077242221435174738771586092277800),(142,125905154768936),(143,5903665252851259973672),(144,871556941076971878140948504604),(146,140750441652369),(147,125906698272808),(148,10000425012),(149,594247490210527584491531468822),(150,9335137998563561824449),(152,547207885371119329798991085599),(153,495213799073738101299788095510),(154,10268876852),(155,14020088513049668362285),(156,7121298993149788807325),(157,10537312308),(158,10000310324),(159,1022627332334852472087108984872),(161,1000370404307623117354906796076),(163,9445818439365110792232),(164,119998505593084561550729220),(165,40047050332834235988875848741586116630),(166,940940819941250617650820399181),(167,38387564200851427920691238),(168,87421443301508),(170,5903647236803349585960),(172,1013420427614298152),(177,1139516816717905992),(178,314470925970277396723616374863),(181,548888),(194,689132665798303784),(197,470473738372440167657258533008),(198,4686036011203483730014),(199,72845455346594921403482248),(200,106115557081140),(203,4685981958111478079561),(205,124826276857169123925016663),(206,12987016787981905403921),(208,7121298999746992775321),(211,65977208004695),(216,314473645684251962642765398038),(217,10201251893),(218,84121028665405),(219,1585353936763322400),(220,2576175538225075449395465035399212),(221,8892344059559652221088),(227,689117269884321845),(228,8376892688969767052955846304800777),(229,113263187828869),(230,14093884491595489370191),(232,495223169134346896006460538977),(234,8053989481),(236,7647013158928906678892204367880262),(239,1135012667536121909),(241,1032480380771010924905849700397),(243,1044926384022028328),(244,139103053660295),(245,277332120254960645426268094510),(248,812186593374793230410540695601),(251,277331515718263861816842534956),(255,105563317805121),(259,66800272769640569601327237),(262,96718751551107552250159121),(267,125904349741108),(279,2576175541247500710423878523133977),(283,77380144799400225215291432),(287,554655171869065638311988723752),(291,8560194570494497988648),(292,9482495739884526026888),(293,8560194564996805632040),(296,120959433646132),(299,107599010100150317097590829),(302,95118829191208),(303,139099831173160),(304,90718635196456),(306,132503030833192),(307,106114751782952),(308,106114751537192),(309,127558717841460),(310,132504104607784),(311,1026915284114505769),(312,1026911433608568873),(313,1026915284114505781),(315,1324083581899038726),(316,11745419304),(317,96218475716648),(318,11208286248),(321,131957033566249),(322,132506789388328),(323,128108474212392),(324,132503030603816),(325,91819019894824),(326,314474552120375782775898505247),(328,3449191),(329,132503030849576),(330,123151745474625),(331,91820295004200),(333,1044931881714614312),(334,29319919527919614054105110),(335,792724804889280552),(336,108203546796935026236317766),(337,1351806),(339,132503634845736),(340,864775247806136384),(341,7084301905715446415400),(343,8892267502764704342056),(344,21103786607845174016140741836808716320),(345,1085480223628271656),(346,106114013454471),(347,103370536815168864699801625),(348,812149117375392979105582989337),(350,34897343597550057887119129673395410492580658888748),(352,2118794041526509338155827968708282102294315040),(353,139101106806848),(354,13577312602188096708653),(355,12483674284),(356,12953296948),(357,320305351912980045539036358937456181776089499176337439),(358,1022576860456691853909771870281),(359,123708011388968),(361,48362825751357527275126904),(362,504463087085592613),(363,3914940856760319666274954059169884),(364,12751806599),(365,574473093125196682601888653352),(366,12819341489),(368,105563317805109),(369,3547423),(371,15033639008),(372,8855009178510468767817),(373,131954818089057),(374,139101174472756),(377,314473646016451016044577366048),(378,4056838483733260222415673632227353),(379,86441664311034065799340054),(380,37783433336941040000999469),(381,38388006895683748143276049),(383,14020088513050675093573),(384,9335137974920638832680),(387,37783433390982036237852701),(388,684615321202122776),(389,1044931879701110824),(391,711654512695975969),(392,84121565429800),(395,4638727885508245064030480805139944911340371999),(398,14020192097491775029300),(399,15369019444),(400,16979533926),(402,1085478024067997736),(403,10738671752),(404,1135039605571002473),(407,125904349462568),(410,15033171992),(411,99135754586070623149301765),(412,8855337958877063618584),(413,138546787024920),(414,1026875694917255192),(416,139103053660364),(417,206716307120229),(418,864776898751209525),(419,72846377589229610902921256),(420,132504104681649),(421,132503634845841),(422,1139543209829195929),(426,33551602492314600683700254),(427,81922609283096),(430,123709756219444),(432,14832746653),(434,107598678099293235598630948),(436,4259615217133224465669892837638819904640876575),(437,12617809972),(438,12617678900),(439,11007066164),(440,103365100077108),(441,1139543211641413684),(442,81920461602840),(443,14020097521899533074524),(449,7084410015747748888629),(461,9445602265481472090152),(462,126035017979635242799374362),(465,139103522725988),(469,21103786607845174016140734137542901791),(474,38388006895683748143300637),(475,63473212974262819592171896764212158494),(477,1080947481573662744),(484,106115557081245),(485,1153027619291398301),(486,139100906020916),(488,106115557072948),(489,106115556941876),(490,139100905914420),(492,14093884496544566468639),(494,8560194557849107497092),(496,1026926276277772352),(497,33854018585804027585839148),(498,11678228532),(499,4612122919273859915805),(500,139104395731104),(503,9335083946570799112244),(507,9445746381770133455005),(509,125907034955828),(512,12953575596),(513,105015240073375),(521,12819202207),(523,12885237785),(524,33854018585800178959499308),(525,106113409425558),(526,12618036868861837647879),(528,8296352310013454361379438493581316),(536,1153060607593136180),(537,1139543211641413806),(540,37783211944483109334548540),(541,1139543209829146769),(542,990876040594260100),(545,1139543212245393585),(547,113809722351750),(555,1026932878649892996),(558,689133765310586932),(560,111528867658707442202353724),(564,84672462872628),(568,13826056326),(571,14765154356),(578,905329638645112967),(580,905311496703254663),(588,4685981958111276752969),(589,15053020595190753755202),(593,1720444885033148487),(596,115465033918169381509677135),(599,309521583664748079433361104913),(618,725165861937610782),(622,106113140523094),(626,38386973855493774584840214),(627,8377618123948629903122762037837896),(639,62569327638966539927036037),(641,132506252222623),(651,126035128835749417312296977),(656,467979722856854997704817434656),(658,905329638242435217),(659,6815166954715201037145109479039009),(664,1013422629590343732),(666,77380144857966262764306577),(667,124827162386465700428046401),(669,109959619485801),(678,21103644591356310488466181659103166495),(679,16979828788),(689,900803496478842904),(691,3579078225696647258134),(696,7646782895130054720405976321114141),(700,1044949476249731207),(703,262473514794756239832709087236),(717,38388006967746293205024828),(718,623979815212817127169307402387),(719,38388006967746293205286972),(725,14020088505353087230043),(730,5645361291824506896504),(746,1080932088410931287),(749,139101711081605),(754,12617556020),(762,9298154414233064145051),(763,4612122917624860950560),(764,1010196854899879905402200621122),(765,12986944724889437282336),(768,314474553079777631738687561757),(769,1139543211977056444),(775,111225344864161882050142253),(778,1139543211641413805),(787,14765203508),(788,13154590772),(805,11611045940),(810,8276094662233603991441753449431069),(818,9298023809291899797556),(823,4685909879623765975069),(825,14020088509751603200059),(833,4686035998006323879967),(838,262472305979671133941301526556),(846,12618144960200965808201),(848,1135037413527748780),(852,108504929688083999253274629),(856,139101174267956),(857,125357748543540),(865,869283245211238424),(866,11007107124),(868,1135039055815188585),(901,131948912115776),(906,206716307021897),(913,140754468184116),(919,125904350126132),(924,139098758258740),(937,113945944521174806136946767),(940,1787965337157812228),(944,314473344043282056266748518429),(945,1842008532686258180),(948,38388006895683748747452445),(950,15237560107816880586802),(951,120959769190533),(953,7084410007501277397044),(954,314470925933374897526839713823),(957,3547409),(958,14499618272979467206722),(959,314473344264683517546634403869),(960,5192920853160968408155732638793927),(970,105565935476894),(971,3547421),(973,12618144951404268347417),(974,14093884498192089202719),(976,3186983),(978,3252519),(981,3350823),(984,14942340130748496445506),(988,8265010621120264962076),(999,3350841),(1000,126035128804232467466305562),(1002,12617670708),(1005,38388006967746293205008432),(1007,12617719860),(1010,2695489),(1012,2251609936497299083896645445173292),(1013,3547457),(1014,3991981770931012347563009191532153602413232134),(1016,3252549),(1017,131951194325124),(1019,124826276812127629019258942),(1020,106389641527147773230243913),(1023,1540298698364862486),(1025,129661795582611912733114394),(1026,945894394409481280728995782750),(1027,14610298737421724516418),(1028,3318097),(1034,10671595667),(1037,87971467567240),(1046,34712080154090341327987238397894703216697601900590),(1048,10738671763),(1055,3514721),(1061,37783396443450691880722449),(1062,108312969576589),(1063,9482639885309171630216),(1066,3481959),(1070,13208337187768711651407),(1079,3481969),(1082,1720444882952609823),(1084,38386973832971928358608918),(1085,36574286151890077655572502),(1088,84122774044758),(1093,864775251229179968),(1102,119860593524856),(1111,8120877121),(1113,124825649627337670324174870),(1116,206716307021865),(1123,1153027620096696473),(1149,14020088513049668231213),(1150,12987070831176427577376),(1155,84122774044792),(1162,14765301893),(1166,14020097521897922011165),(1184,37783433336941040001228877),(1185,3579060206902842753046),(1186,4612231011163079073852),(1190,1135032458544029763),(1194,1135030266232430748),(1198,114861087508177387602190381),(1204,1720444882952626235),(1208,314474553190431071833931874336),(1217,689119468974743604),(1225,106389641527148872808505361),(1240,314470925933311835586848563217),(1270,14093884498192760496175),(1272,389300641935232441916208542080267184160785),(1293,63140905975324750946952262498361131036),(1326,633901471333153050184327233708),(1333,12618036868861838114889),(1335,13208332683068834390054),(1337,1720444885033271358),(1339,103367843513964111937658905),(1340,3416421),(1342,12618009843414641926169),(1344,3383639),(1345,12654934852911363571780),(1346,255044061059611549399232200712),(1347,3416445),(1349,309521886338974382107604516896),(1350,37783433323428041827393568),(1355,15385579921719079895100),(1359,3383679),(1361,314474553190408551085338230815),(1363,38388007003775089955758153),(1364,3121521),(1365,84122639843448),(1366,123705729687688),(1367,9298240004618901356740),(1376,38387896273767753061204000),(1378,2941271),(1380,29319919527919614859722784),(1386,869283249036443676),(1397,84122639728692),(1400,38388007003775638369280070),(1401,262470492037476332793191841836),(1405,1720444885033271343),(1408,124826276816636177120157769),(1412,16979828889),(1415,80273342496888),(1424,1153060605445120093),(1427,3383655),(1429,33854018585804027250196524),(1430,38387232159456451411697686),(1432,38388006967746293205024816),(1437,9334921799939770204295),(1438,314470321470415540720478142508),(1442,12986944719391476154397),(1443,900805695502098460),(1448,905311496569036933),(1449,12986944728737727979552),(1451,3449175),(1452,12618036865012607426579),(1454,3449161),(1456,257520848017045989606123896840),(1457,257520848090832965900962103304),(1463,13154549853),(1464,309521886338924839761984585760),(1473,309521886338924840862301519904),(1477,3514697),(1482,13208364209366677250121),(1486,99136086640987943144570948),(1493,2576145825245690521095919175467039),(1496,299616552525263439123412410385),(1497,12987070831177568067609),(1500,38386973855493775927328800),(1501,1212509),(1506,29319919505397767626555414),(1510,123708548292741),(1511,125909182669001),(1519,14020088513050473570349),(1521,99136086640987943144554504),(1523,96718234826099057001496593),(1533,15200585535083281694728),(1537,4686036011203080994878),(1538,999895335282401430),(1542,14093884496544566927454),(1543,123314603042287727034376258),(1544,2150128559605231334346751075393563),(1550,314474553079809160784370073648),(1551,980486898419931577271290789954),(1552,886453928013460644046087454726),(1555,1657386792460812336),(1566,38388006895683750760792096),(1568,125351909728297),(1575,12987079838376621506589),(1582,4686036011203080978492),(1591,16980222153),(1592,9445818456959444811977),(1612,106113543643272),(1616,16980385940),(1617,314474553190408551085539557407),(1622,1153060609002537133),(1625,38388006850641155605127193),(1632,14020097521898996146236),(1635,76171182081789450612244640),(1636,14020088509750529450013),(1641,13208337187768912715823),(1644,107598678076773038438522948),(1650,869298092913451057),(1654,108312969494662),(1663,14905541226988472623148),(1665,107602515179684354985713700),(1667,72845418376549429549342860),(1673,1153027620096835743),(1675,115457101809203891151839319),(1678,139103053660280),(1680,1085487370991116408),(1681,125357748551812),(1686,104464746012807),(1687,122408425186410819356295234),(1690,111225787599528250737033264),(1697,8560226109437932347527),(1710,12987079847173117173777),(1716,2535588431865492539136796390588438),(1717,309521886338974382107604000793),(1721,124825428261900238379884582),(1726,110511657263237),(1729,309521583664748079433361129501),(1730,87971199107219),(1739,106114013454489),(1741,4686035998005518393373),(1746,14093884491596093440062),(1761,16980385988),(1762,1139543212447015076),(1766,12987016787982039588881),(1780,14966956190),(1789,110511187476613),(1793,8892375602350102446216),(1798,12986944728737324982289),(1801,14093884498193632993367),(1802,31133566520765789206003734),(1807,314474552969101674194794111049),(1809,842260551560233107),(1811,10603995231),(1818,115465033918161135172050969),(1829,279807395833728110513388732462),(1835,14093884498193834369118),(1838,5829873742162616893465),(1846,107598678076772488547999780),(1857,1013398437112578076),(1859,886453928013460645695354896390),(1893,10884056434532395089986),(1900,123705729687700),(1901,87421308928120),(1906,716156463525953656),(1913,1139543212245655772),(1931,126036604642849102045700197),(1955,905307647540011128),(1960,1153027619224281241),(1964,131956697145449),(1972,115457101755155196991250463),(1981,125352782274665),(1986,1026904286045216792),(2014,500914421684384458613345004665379018375214),(2026,990876039654703224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724843 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241a0b3c6bd0265 0x20dc70688cb0126 0x1b452441699502 0x24ec2e18a0d02d2) (w 0x287c114812f02e2 0x6840de80f082d3 0x2a8c0fe83eb1196 0x5a42c3836112e2)) (q (w 0x5a649d8a1f04da 0x2a7c0048afb03d5 0x2f1441b858f08be 0x383421c8b711286) (w 0x1c3c2e1851f03fa 0x232c04e81688013 0x59c48c8a670012 0x27cc50680bf1276))) (q (q (w 0x1af43838003143e 0x2554223843c817f 0x125c02f8471089e 0x246401e8509055e) (w 0xc05187190bbe 0x206a02fca6701aa 0x24ec02f81678452 0xc05f80a300e6)) (q (w 0x2fe06389cf0256 0xb65ef8aa90059 0x4ae4638f510791 0x1ab441b8a9f06d1) (w 0xc644658c1d1aba 0x4ac1e581251276 0xb448c858f0452 0x1c3c07781170872)))) (q (q (q (w 0x27cc533874b0b82 0x1c1c38c800314a6 0x195c28e85df143e 0xa016ca5f141a) (w 0xb44e741179932 0x2462016c0bf018e 0x118469a412b8836 0x40918a3d1882)) (q (w 0x232c3f985230656 0x46404f8099011a 0x273c0018a5f005a 0x2a0a016c0bf018e) (w 0x117c323806d087e 0x63c2848a490abe 0x5c448380b5040e 0x232c114812f06a6))) (q (q (w 0x299c09980091232 0x1af4383800313e6 0x52c49d85c3141a 0x35cc5fd4009943e) (w 0x147c524845f0c8e 0xdec07982751196 0x55c046c3ff102a 0xc0998919025e)) (q (w 0xa4004806f0d7a 0x157a05aca0d143e 0x2a1440e843f152e 0x283450f8a4900da) (w 0x4cc3878919025e 0x1bc383800314ce 0x2d449d8a1f0b86 0x106a004c0090d7a))))) (q (q (q (q (w 0x24641148b51120e 0x3b946c28b0e816b 0x87403984850132 0x30442a9880280e7) (w 0x2c9c54f885d057a 0x223c44b83f507e6 0xf448e87691282 0x182417c85c30b26)) (q (w 0x27cc31d80b50e1e 0x24ec0008a3d14a6 0x287c533800300e6 0x2fc01680091492) (w 0x5c2004c9cf018e 0xcc0b8402d9556 0x2661748a0c807b 0x20dc1f587f71491))) (q (q (w 0x1044658e0d005e 0x4141a683011276 0x29940d38a6705d6 0xc0048141139e) (w 0x2462017ca1f141a 0x1d2c2e080ef00aa 0x297c38c85df14ce 0x2740164041943e)) (q (w 0x24642e082fb1196 0x104136813914ce 0xffc1bd827d04f2 0x240a089cf043a) (w 0xbc50f8a0d0006 0x2bcc05680e4805b 0x6c0a48afb039e 0x2a1c5408a9f0fee)))) (q (q (q (w 0x163c40386390ef6 0x2d8c4218839106e 0x383421c897105e6 0x274465851f03fa) (w 0x8a4097817100de 0x27cc3878d9b1232 0x170c383814114a6 0x287c524845f0006)) (q (w 0x24ec17586bd14ce 0x273c506802f005a 0x2a7c045401b8012 0x7541f586a51b4a) (w 0xc941bd8a5f1492 0x5e40918b0f04fa 0x69c5338dfb02ee 0x28c0a08a1f14ca))) (q (q (w 0x46c001402d8006 0x8a4169402f805a 0x45c49d832500be 0x28c016802f14be) (w 0x5044e780030036 0x191c5b1401b8012 0x147c524802f88be 0x10ec0f688cb00fe)) (q (w 0x17044e78a6507d2 0x1bc046404194ce 0x156114812f02e2 0x10402fc5930255) (w 0x6c50682eb139e 0x287c00180090282 0x29243238d728117 0x29cc1f5837b04ea)))))) (q (q (q (q (q (w 0x22c38f888f153e 0x170402087070e1e 0x28340a0800314ce 0x2400d82eb143e) (w 0x6c05089ce8117 0x9fc7ea408d8116 0x1854219840106f6 0x39b433b812c8143)) (q (w 0x29240db883914f2 0x2842c38d1d0a5a 0x28f4187870904aa 0x37ec292841b00e6) (w 0x5040018a650002 0x1cc18789708003 0x50402f85250836 0x287c53387070006))) (q (q (w 0x244e7808d0002 0x10aa000c08b0036 0x1002004c74b0736 0x29940828429195a) (w 0x15a00dc9cf04da 0x4bc465809d00c6 0x24ec452883f1c1a 0xfac1ff840114e6)) (q (w 0xefc48c82290342 0xc175826d0036 0x283400083a7139e 0x6e50f8a670b82) (w 0x152020c0411419 0x109a02aca0d02ae 0x15e1a980b90802 0x17044a1854d0361)))) (q (q (q (w 0x3940e78a7280bf 0x20dc02f877b153e 0x147c0fe8e0d1086 0x24ec02b88cb00fe) (w 0x70c0be80ab00aa 0x16242c7812f0382 0x283452989f30b0e 0x17e114870f0b82)) (q (w 0x6c202ac055143d 0x18e2e0894307c6 0x30f43bd81cf01c9 0xbc560884300c6) (w 0x1fc28f81fd1c1a 0x5f405580571196 0x24ec09781c10386 0x1af42e08a0d00aa))) (q (q (w 0x246402f82290e1e 0x1041d683bd077e 0xe9c533801b05d6 0x287c00189cf0002) (w 0xd4c0c5834880ab 0xffc0ab837b084e 0xf8c61e40638452 0x147c0fe802f1582)) (q (w 0x22e38785c100fe 0x182c0fb869d1491 0x1c6c33b82ef04e2 0x2a1c5ab883f029a) (w 0x29cc44f88a1114a 0x3c41f584010122 0x232c1a98057084e 0x24ec1b084df0116))))) (q (q (q (q (w 0x8a402f805500c6 0xefc1d683bd1232 0x1af402087070e1e 0x299c2e0801b05d6) (w 0xe9c4e7800313e6 0x6e50f8a0d0002 0x6c0018073139d 0x161c09781c28083)) (q (w 0xb7c452883f0bda 0x100429181fd14e6 0x49421588cb07d6 0x177c533874b198e) (w 0x24ec0148a5f074e 0x246411487190082 0x273c0008079077e 0xb405b40298006))) (q (q (w 0x2994014801b139e 0xa4082801b01be 0xc9a014c9cf14ca 0x8a400d88311e8e) (w 0x401483bf1232 0x7a000c003139e 0x5c4066801b8246 0x142410d809d01f2)) (q (w 0xd42f783191196 0x1fdc3f088370822 0x7e5068a670b82 0xb1c67681231c45) (w 0x1a3c00e8dc50c3a 0x35cc5378633147a 0x9e413e8275164e 0x5c200ec15706f6)))) (q (q (q (w 0x232c10d809d0036 0x9f400e8837006a 0x292400f83eb06f6 0xed449d8a6502ae) (w 0x410583b10cde 0x287c5068a670b82 0xf200ec00305d6 0x4bc0ab8215102a)) (q (w 0x232c1138070803f 0xe9c41b85b3006a 0x1a0c027804d14ca 0x4097801f1276) (w 0x287c5068a670b82 0x292400e89190006 0x1fc28f802e803b 0x41be801c8053))) (q (q (w 0xb604885b4803b 0x10f2014c2130051 0xd62d9812f0bb6 0x20540978f4702e5) (w 0x227201ec21502ae 0x29940f48c6f0b0a 0xfac0ee81db0ed2 0x2c3c13e802306f6)) (q (w 0x1d40bb81790246 0x287c00e85c10146 0x4337893b02ae 0x41be800314ce) (w 0x1a0c5848a648047 0x8c48c803d1276 0x40018a67003a 0x164c1f38ac88003))))))) (q (q (q (q (q (q (w 0x60c3e8401d8416 0x61419340238b96 0x22201ec21f1db2 0x1f8450f8a6707e2) (w 0xb3c4e78a0d14be 0x4517803d1276 0x83453340418006 0x24641d88a5f0082)) (q (w 0xb3c4e7803d1276 0x1060008a2f0006 0x13e532828d14cd 0xc9c11a80411195) (w 0x1060008a2f0006 0x48c0528ca1009d 0xec40f980410066 0x273c52f8a1f1232))) (q (q (w 0x28bc01e893b059e 0xca020c0030002 0x47c193804f82a6 0x451780410456) (w 0x2eac52440418006 0x232c19681ed1276 0xec45338327046a 0x287c167803d139e)) (q (w 0x56448c80a314be 0xc0008a2f0082 0x28bc16780028083 0x180c22b40558002) (w 0x39c6e18383050a 0x5dc00d827d06f6 0xc9c115803d00ea 0x84062882480af)))) (q (q (q (w 0x15c0a0890700da 0x1f8420883190646 0xfc42e78a490fee 0x287c52989f314ce) (w 0x7b401e893b0082 0x24641d882351196 0x451783270456 0x283402a89cf0006)) (q (w 0xa7c1a380e68043 0x299c3ca828d0632 0x24ec4e78041143e 0x5dc00d827d06f6) (w 0xec40f6803d00ea 0x28bc193822b1232 0x1544e780030002 0xc8c17189f080af))) (q (q (w 0x328c14688a70b2a 0x299c1f880e90b9e 0x299438380570282 0x232c48c83b10042) (w 0xc9c0f682350456 0x273c50f8a5313e6 0x28bc01e893b00aa 0x2bca010c0030002)) (q (w 0xc8c17180c9073a 0x227c2c685950636 0x328c387828d114e 0x1c1c0fd83f101d2) (w 0x8ac48c8a670766 0x4340ba8a6502fa 0x48c0a988cb1942 0x24ec0108033013a))))) (q (q (q (q (w 0x287c52989f3007a 0x273c0018001145e 0x1d2411b402180aa 0xdec3ca82728067) (w 0x5400d827d0496 0x10c0bb8033155a 0x28bc00180a31c06 0x10401080d50002)) (q (w 0xcc22789068067 0x8405180d51c06 0x451780030082 0x60008a2f0186) (w 0xe53280a7139d 0x2012010c2951385 0xad2019cb27153e 0x10640a802704fa))) (q (q (w 0x10e04d808f004d 0x2d8202ac15d004d 0xbca02bc58f0a26 0x16fc076405f8b8a) (w 0x5447440638b76 0x149c2f3407191c6 0x12342bc847080e7 0x1e61c3800080eb)) (q (w 0xc84525407f91d6 0x22e1c080008113 0x50a046c5890ff1 0x1fc466981f112ba) (w 0x201c3d880fb0afe 0x2702012c481004a 0x21f2048ca21014e 0xce4381870d059a)))) (q (q (q (w 0x1fc478830908e6 0x23dc0d9800100f2 0x384c514409b80f2 0xc451840a18cda) (w 0x34bc5a987b0814b 0x2ae1058b45189e 0x239c3618749028d 0x4fc0848b010b9e)) (q (w 0x2bc434e877d0f46 0x23b40b5809b01ea 0x21f4540830908be 0x190c38181b30e1a) (w 0x1e446e800100fe 0x33a03fc07911ee 0x144c2c7847b097a 0x41c0807e8137))) (q (q (w 0x2b62d7834080ff 0x1fe000838500fd 0x270205ac0911425 0xc405a40b782c6) (w 0x10c13c80e68173 0x2fe1ff88150272 0x17e2062c3290d91 0x1f44e040c78b1e)) (q (w 0x36c4df407d9426 0x26ec15e89c48193 0x1c2c00a80db07c2 0x1a1466c40cd8192) (w 0x73425440cf85fe 0x1af41dd40df8b9a 0x1e4170807f01b6 0xc5c46940e58002)))))) (q (q (q (q (q (w 0x2f3453c804111ee 0xd8c1de88d10c22 0x238c4768703077e 0x19e4475860901ca) (w 0xc24170807f01b6 0x10600080790366 0x21fc5438cc111ed 0x36c38180410e1a)) (q (w 0x6cc18482e100fe 0x1e447380e50002 0x1d424e8aae8083 0xa1c2268bcf01d6) (w 0x36c35e804111d2 0x1c6403f88e311ce 0x1e40d9830905c2 0x1e47c240418002))) (q (q (w 0x1fc47180150002 0x2fc469401580f2 0x53446885890076 0x1704387891d18ba) (w 0x9b447180d502d6 0x1fc038830905c2 0x21f454f887f150e 0x543868887107e)) (q (w 0x6cc00080410e06 0xaf201dc07911d6 0xd7c1d6876d0aa6 0x1704387803b029a) (w 0x23ac304825711ee 0x2a1c5938a9f107e 0x21f4443807114f2 0x1c0c00a870d10fe)))) (q (q (q (w 0xc24476816b00fe 0x6cc000804100f2 0x403c83ba802b 0x345c47b403b802a) (w 0xc24475887d153e 0x23c402087030e1a 0x6cc000803b002a 0x56000838500f2)) (q (w 0xee00a81c70001 0x10604582cf138d 0x54167803d1249 0x5d40c28178807b) (w 0x1040254071802a 0x3f201dc0150076 0x482020c09d04d2 0x2b5411482330b86))) (q (q (w 0x2dbc0ce404b802a 0x2745f188bf087e 0x4329801500de 0xc9c027807080eb) (w 0x22c4e9404f802a 0x4bc3b7843c80e3 0x360c2f589030b0e 0x1c34443883f0b86)) (q (w 0x401889d10e06 0x1e600a832703da 0x233a03fc01b02ed 0x21ec706814102aa) (w 0x4bc00f893f1c4e 0xb3c17380010e06 0x2fe526801500e2 0xa1453580631481))))) (q (q (q (q (w 0xefc020809b128a 0x5ac48d81d10b26 0x21fc543801502c2 0x2e2c43e8b271502) (w 0x4381870d110e 0x2934508845f0d7a 0x10411480be8083 0x20fc17382a31422)) (q (w 0xb3c381870d110e 0x106000801500e2 0x38c1d380091235 0x23f433f809b03da) (w 0x14740698b9d004a 0x2844531845f011a 0x21bc0208113149a 0x2a1c5938b8b107e))) (q (q (w 0x21f4443888514f2 0x5ac381870d10fe 0xb3c173803102c2 0x14ec000801500e2) (w 0x40188a690002 0x246c25788ce8013 0xb9c02782331c4e 0x28c64c8167059e)) (q (w 0x400a80710012 0x2403280011ef6 0x40188a69002a 0x5c400788808013) (w 0x3e09785b3044e 0x271a004c0091445 0x2a9c07f40258116 0x3b2c09f40418002)))) (q (q (q (w 0x317443e858d01ea 0x117c38685cf15e2 0x27244df803d1d06 0x5840b580010e06) (w 0x54027822b068a 0xb9c00b80010702 0x2400080250082 0x1e426a4017802a)) (q (w 0x17041da83e11206 0x28c03280010116 0x9600a804f03da 0x48c15582db0495) (w 0x35400683dd02ee 0xaa42e7859f139a 0x28c0328473007a 0xb9c0ac83450076))) (q (q (w 0x5400b8009004a 0x76200bc0010702 0x161c2c481eb08b6 0x291c13682d7004b) (w 0xdd4488801f0072 0x20fc48e814d0096 0x21fc4438303150e 0x1c0c060870d031a)) (q (w 0x1c3c00a816102d6 0xe650285c10002 0xbec00d81551189 0x365c10e891104fa) (w 0xee00a8157003e 0x6841bd82790791 0x106114804e807b 0xec4998d9b168e)))))))) (q (q (q (q (q (q (q (w 0x170400080150072 0xee02089088073 0xbec00d81551179 0x365c10e890904fa) (w 0x10600a8157003e 0x1044958d9b0075 0x401c8aa70b82 0xf7403f4039802a)) (q (w 0xee06a8325001a 0xed448880bd0166 0x28c0b3804f03da 0xb9c2e0803908e6) (w 0x43818017059e 0x77c00bc0150012 0xea01cc0010062 0x29845808a0f0146))) (q (q (w 0x170438680bd10fa 0x31401c82cf05ce 0x5401880170112 0x5e00480010e06) (w 0xb5c44085870125 0xfac50e8269007a 0x38340888e57117e 0x8a400f892d1c4e)) (q (w 0x2a7c41f891d1216 0x21fc43e8887150e 0x1c0c4ff86430e1a 0x137450b80090002) (w 0x5c00a808b1382 0x341ee81768073 0x287405880d5021e 0x24b471386010b26)))) (q (q (q (w 0x13c64c890b03da 0xe423980a302ce 0x5ac04589c109ba 0x2864004801502c2) (w 0x5c201cc017142e 0x9f450e801b00ea 0x365c1a6821d1216 0x545108157003e)) (q (w 0x20fc5c580b51382 0xe4045870d110e 0x285c4ff86430e06 0x242a00fc001002e) (w 0x2740078a1d0efe 0x389c70688bf0876 0x221c41f801f125a 0x270404880b50e1a))) (q (q (w 0x1c0c4ff86430116 0x5c5108a170012 0x3e00a80010072 0x264c36582491641) (w 0x20dc434827d1676 0x13c0bb80330036 0x6e29186a5002a 0x20fc53c886f0595)) (q (w 0x17b441c8837107a 0x6c440876f0b0e 0x24b471388bf0a46 0x2d405b8c990466) (w 0x7b431b808b1382 0xd40278a151216 0x3c23980650146 0x286450b80391442))))) (q (q (q (q (w 0x1c0c00a8009002e 0x100c07340098002 0x22007c37b03ce 0x72a000c001070a) (w 0x5cc445844f09fe 0x89c09789bf013e 0x2e5434e8b3c8013 0x2140188216802b)) (q (w 0x419740178002 0x1044147847e8037 0xfc402687e10ff6 0x227200fc64708be) (w 0x341c58781e10326 0xfbc05480d10436 0x114c426801f1276 0x283400d855f087e))) (q (q (w 0xe9c52480bb0e72 0x1cbc48386c507aa 0xf341a5813500ca 0x14d200fc0010fbe) (w 0x7c05687290d6e 0xf3401488cb0696 0x28343ef8a4907aa 0x170400d80650d1e)) (q (w 0x19404c401f8002 0x7e50f8a67003e 0x6c00f80c305cd 0x2c0428017139e) (w 0x19c47a40178002 0xa1c310401f802e 0xce000811d089a 0x1ac201ac3fb0851)))) (q (q (q (w 0x22bc1c782c3023a 0x5c00f803111ca 0x44587401f8002 0xf541e681290526) (w 0x49c06b8285063e 0x1dc506819714be 0x3012008c001023a 0x88c18f83d51db6)) (q (w 0x16e42e7893b024e 0x29244d884991196 0x3bcc52f8077141a 0xd201cc0010b4e) (w 0x273c08282ed0886 0x65c52f80110712 0x2834532801711e6 0x400f8a1f00ee))) (q (q (w 0x29c01c89ce8023 0x287c0088a2f0186 0x7c532801711e6 0x4600f8a4914ce) (w 0x5e000821711c9 0x234450d813b0049 0x1c4f68e13029a 0x23b438785c10182)) (q (w 0x2a7c43f8a870dfe 0x4443883f10fa 0x154c2c68022803f 0x96000807a8047) (w 0x19fc01ac59506ed 0x1b1401988e28073 0x4fa01dc001023a 0x16243d581eb0c86)))))) (q (q (q (q (q (w 0x17ec4f680a1018e 0x1704709814d0bd6 0x21fc54386ff0bbe 0x221c41f887d153e) (w 0x9f41ab403d8e1e 0x406b810b06f6 0x13b43f6871c8083 0x22cc3ff86f7128a)) (q (w 0x21ec22f80d90092 0x23ac2b183a706ae 0x10409380d70282 0x2a1c5408b270036) (w 0x4437f887f10fa 0x5c01d847302d6 0x6c2b140418002 0xec23980410e1a))) (q (q (w 0xa8a00dc0110dfe 0x1b1415489c7154e 0x4008860b0016 0x234400388f68077) (w 0x1ac47582c90c8a 0x30c19a803b11da 0x5ac00d80170716 0xb6200bc0010022)) (q (w 0x9f414d81e705ba 0xf641f9882c8037 0xe4387879d0046 0x99c14f4039950e) (w 0x4741fd819105b2 0xee000827d024e 0x271c4e682cd13a5 0x21f401d89c1137e)))) (q (q (q (w 0x6c01982850e1a 0x1bfc093831f004e 0x474012838d0022 0xce0008017071e) (w 0x9ac013801b024d 0x47401280330c66 0x5e0008017071e 0x17d4373861904a1)) (q (w 0xb4017810d0a12 0xf940b8833f00de 0x1a8c4658919044e 0x387c014801d14be) (w 0xa543a785c1032e 0x2ec50f845f0186 0x192c4e7864714ce 0x1cbc3ef890701ae))) (q (q (w 0x23cc09a800b0d8a 0x1dc50680110e32 0x7600080171492 0x232c15c87e517cd) (w 0xb041f582dd010e 0x6c319828514be 0x49c01283a7161e 0xc7c1c480bb023a)) (q (w 0x283450f845f003a 0x400b8a4900ee 0xec0128b0e8037 0x6c4e7831f023a) (w 0xeda014c001002e 0x20dc0a28b83153e 0x15c5d9829d0dde 0x17045dc805f0bee))))) (q (q (q (q (w 0x164c102845f0e1e 0x191c0618a2f14ce 0xb2448c80290102 0x7450f801b139e) (w 0x27cc03b8a0d1492 0x460008011002e 0x4472800b1381 0x6e000836a802f)) (q (w 0xdb200ec00106dd 0x41e840298002 0xbe0008370805b 0x4a2019c0010275) (w 0x409e403b8002 0x12e00083908083 0xbb2026c0010725 0x4313404f8002))) (q (q (w 0x17e0008aea80af 0x18a2031c0010321 0x432540658002 0x1c6000866480d7) (w 0x1aca03ac00107a9 0x41f240778002 0x1ee00085e480f3 0x11a203fc0010d89)) (q (w 0x439140818002 0x2260008772810b 0x10c2045c0010f71 0x42a7408d8002) (w 0x24e00084768123 0x1f5204cc0011305 0x450d409b8002 0x27e000833a813b)))) (q (q (q (w 0x41a050c0010205 0x422e40a98002 0x1860008060815b 0x14c2058c00106e5) (w 0x400340b78002 0x2fe00082c8800f 0x4d2060c00106b9 0x41e940c58002)) (q (w 0x2e000800a818f 0x2ea068c00104c1 0x405740bb8002 0x34e000825c815f) (w 0x97a06bc0010fbd 0x418e40d98002 0x396000831081c7 0x9a000c0010679))) (q (q (w 0x12246be81511b0a 0x3b602180e681d7 0x1ee04d807b004d 0xee01d8041004d) (w 0x7602080d10039 0x9e413e807500f5 0x364209837b01df 0x3ce4578a1e81e3)) (q (w 0x1d1421440f99382 0xba07dc04f04da 0x26c013804101a2 0x1062b88342805f) (w 0x22fc71383a70129 0x193c425822f18ba 0x285450e80a904da 0x102400b838f1432))))))) (q (q (q (q (q (q (w 0x276402080110b26 0x1060088a19142a 0x21f42c584e7100d 0x1dfc3b0850f0a32) (w 0x182435283ab0e1a 0x285c7ac8a1d125a 0x100413e80fb056a 0x288402780d9005e)) (q (w 0x2fc48582050082 0x28543808a1913b2 0x442048017071e 0x5e50f80f91426) (w 0x1254009c7810025 0x35405182b31a42 0xc404f40418022 0x241c078823e812b))) (q (q (w 0x23cc02f8b0901ca 0x26e00b809f012a 0xa4c068c0d5048d 0x2a9c03c8a0304f2) (w 0x1cc2f540f98022 0x33fc0dc80151012 0x2a04593883f029a 0x19b43578a8703c6)) (q (w 0x21fc43e888707da 0x18243868c03031a 0x1bfc38785c10c6e 0x243c07c88e8802b) (w 0xc1c0b580151476 0x4438786ff0b82 0x1ce0088a34802b 0x281401ec03d0e29)))) (q (q (q (w 0x1e413c829301a2 0x1cc4888a470176 0x1c3c37f85c1060e 0x560b5801511d6) (w 0x35405183dd015d 0x271c55389bf01ca 0x5600a89cd11ba 0x9e414980d11a45)) (q (w 0x2be00880c501ca 0xe841bd80810515 0x2bc16380790112 0x39406b806b120e) (w 0x5452f88f3018a 0xdea00ac0170136 0x19a044c279080a 0x9f469640af8062))) (q (q (w 0x23c36b80e681a3 0x1d4046802f0e66 0x1c9c017407581aa 0x39c37186e7011e) (w 0x35403a82930626 0xbd4144805881af 0x117c31c8027007e 0x35c50680770ab2)) (q (w 0x740488a3d06f6 0x14242c3801101b2 0xfac0a2887909ca 0x3c41bd893b047a) (w 0x273c10881610b82 0xfe00b80ef0122 0xa4c07380930085 0x308202cc0d500ea))))) (q (q (q (q (w 0x57c3d488550092 0x117c31c80ab1042 0x164506806d00ee 0x3b6c41b85eb0b0e) (w 0x182401f81410a6e 0x294c4f981610b82 0x744e78211147a 0x5c07780911232)) (q (w 0x297c5328a490022 0xfe00b8015015e 0x1e4035829314b9 0x35448186a30066) (w 0x18dc4df822f031a 0x271438c85c1154e 0x5c4e380111392 0x1d3c00a838d139a))) (q (q (w 0x25c2036c03f0e32 0xcc01483a71776 0x8441838919002e 0x1b451e89cf0e0a) (w 0x170400a803f0e1e 0x19200ac011002e 0x1fc035826f008a 0x27c01888f300be)) (q (w 0xfe0088017002a 0x1964e7803113a1 0x5400b803f0712 0x25c40228b6e807f) (w 0x1fc03581b504de 0x23cc382805f0176 0x4400b838b147a 0x1ac48a826e808b)))) (q (q (q (w 0x2a1c04e858700fe 0x1c0c6887f0606 0x194445c80c51806 0x27144e489cf11ba) (w 0x542e0816b008a 0x105c008803f002e 0xc244794015802a 0x1160508a64807f)) (q (w 0x297a02fc06714c9 0x51427240678baa 0x161c214893b07d6 0x2c40308d1303da) (w 0x13c018874507d2 0x2c01f8067008a 0x1fa2030c017002a 0x2b0414e83970782))) (q (q (w 0x159c6b48a8d187a 0x1c3c2e082050b26 0x7c38a406d8e0a 0x40548aa70c9e) (w 0x2c204816b11e6 0x11cc054401f8022 0x164c290802e80eb 0x24643828325040a)) (q (w 0x2cc05f8075147a 0x1d6008801f08e6 0x4448789050079 0x2cac2518a7c807b) (w 0xf045408a9f1266 0x2b0441b8303072e 0x164c5d98c3d12e2 0x1bfc38785c1007a)))))) (q (q (q (q (q (w 0x540548017154e 0xf40fc8e5c807b 0x74013827d056a 0xfac068403d802a) (w 0x7461e893b004e 0x1b41028593028a 0x27cc5298a3d1232 0x1d403b80bf007a)) (q (w 0x5c00a85c1003e 0x7c1c7801100c2 0xf600b801500c2 0x5141cb83c106a9) (w 0x1b44b88ac1187a 0x2fc48c82050b26 0x27cc5298a3d0e0a 0x184387801f007a))) (q (q (w 0x5c00a84090b82 0xe8c51f40158022 0x107200fc011147a 0x369413b88a116ae) (w 0x10347de403d829e 0x234178803d07da 0x313c2f587ab0b0e 0x59441b88690caa)) (q (w 0x170431a86a50336 0x294c48c8a490176 0x17c018808513e6 0x5435e87510136) (w 0xf600b8065003e 0x65c141800d1419 0xdc52480110d7a 0x1fc018806b04de)))) (q (q (q (w 0x4401f809f018a 0x54032803d0712 0x1bfc05e400d802e 0x442e08a3d00e6) (w 0x147400488b6806f 0xb144818bb111ba 0x2bcc2b883b7026e 0x33042d58969029a)) (q (w 0x20fc43783030cda 0x300c0c68a87153e 0x21f444388850ea6 0x17041a1864910fe) (w 0x19e4382816b0e1e 0x2ec04c8a8a8013 0x19e400489cf11e6 0x5c2e080370e0a))) (q (q (w 0x26006870f002a 0x4451e838d1389 0x78c37b879a806f 0x25a40a68af3076e) (w 0xc0c3368cc10b56 0x2a1c5408a9f107e 0x221c3a98c03031a 0xd0c324887f10fa)) (q (w 0x1c3c38c85c1129a 0xf600886790e0a 0xa41d3859f1491 0x273c18389190066) (w 0x2401b8705007a 0x1c3c00a80170b82 0x18d40414009801a 0x1343e78c0e801b))))) (q (q (q (q (w 0x51452485670562 0x81407782b51276 0xbc4f98a531232 0x11402780310122) (w 0x5c2e0803f003e 0x240058409002a 0x232c2848d42806f 0x116441b8dcd0bde)) (q (w 0x1704006819b0506 0x28340088c410d7a 0x24641028a49032e 0x114027803100f6) (w 0x5c01f801f017e 0xdc004800b002a 0x1c05f88d0801b 0x23cc00088ed0c92))) (q (q (w 0x44005840902d6 0x2fc003890e8063 0x278451b8a3d1eb2 0x2462003c0110812) (w 0x19e401e80bf1ad6 0x170401880070e0a 0x2400a86bd002e 0x28ba003c00d0e1e)) (q (w 0x260038017014a 0x3600b80070041 0xad44978a77144d 0xcd400e802704fa) (w 0xe3c5408007002e 0x11cc38a887d00ee 0x289419a8a2f0152 0x56008800d000e)))) (q (q (q (w 0x2434019808b0019 0x2774324870d0ae2 0x2400a87051452 0x28bc0088007144a) (w 0x4450a4007800e 0x5ec04b81508013 0x328c498400d82ea 0x3b641dc80158b0e)) (q (w 0x31406e890f00ae 0x7c37f800111d2 0x60088009000e 0x1e440a80550111) (w 0x21ec51a4017803a 0x36c49885cf028a 0x41c689c50a06 0x7c51d80070dfe))) (q (q (w 0x4451e80110012 0x18dc38080ce8003 0x31c0dd83f68013 0x7e13687490462) (w 0x3282010c063005d 0xac47940318076 0x287c457807c8057 0x3201bc0070bbe)) (q (w 0x38a006c21f018a 0xb0c04f80c50e1e 0x114032403d8016 0x249a022c5df0172) (w 0x24d2027c4370f36 0x106202ac66d1c6a 0x38d4029887515f6 0x78a02fc0370b9e))))))))) (q (q (q (q (q (q (w 0x17e3cd805f0dee 0x161c04982ab01d9 0x741ca8cc9054e 0x32c066406181aa) (w 0x1c0400380c900c2 0x2a7c59380370002 0x9ec02c40619392 0xc63a1808d0062)) (q (w 0x246202ccedb01e1 0xe9c1dc80290066 0x9f4047800e80db 0x1ac2ce8080801f) (w 0x74017803b004e 0x1a846f48c7080d7 0x150c06a86e90202 0xba039c011000e))) (q (q (w 0x1d241928073005a 0xb613680070a06 0x3ac0ba80ad1a45 0x44062821f02f6) (w 0x234c005892480e7 0x2344005890280eb 0xd6342803480ef 0x1e6476800b1391)) (q (w 0x1ee30481e30579 0x17e01b805f0001 0x1f61f885cf0229 0x15a040c6a91d0d) (w 0x20e01f809f0b4e 0x10647980c10081 0x2dc009c013055d 0x102402081ff0182)))) (q (q (q (w 0x4406180d50a86 0x28c42780568083 0x104015808b818a 0x102406180830e32) (w 0xac0628d228083 0x30c00e84090082 0x169c01840418022 0x3b6c007806a8063)) (q (w 0xc2a007c01d002e 0xc6404980f70086 0x24ec651828d0b0e 0x2994382806d001e) (w 0x30c00080d50062 0x1041c680bb0812 0x142007c007006e 0xb8c0e981d702fe))) (q (q (w 0xadc70a8337104a 0x28344f9863908be 0x1f43fd8a49028a 0xbc42e7814507e2) (w 0x16404689191276 0x43a185a7010a 0xe34061801d0176 0xdc0038041001e)) (q (w 0x116c608868c8063 0x1c7417b80530d0a 0x223c47d82e316ae 0x6c445388a10aa6) (w 0x32cc03e8ca3051a 0x173c0a283f101d2 0x1c3c01b80070bbe 0x12021c0010e0a))))) (q (q (q (q (w 0x2d5c14883370542 0x29cc3fb88a10ff6 0xdc22f80010c72 0x1e940408758800b) (w 0x307c00240518c72 0x1601b858d0b2a 0x10440d780e10901 0x22543f5879716ba)) (q (w 0x2d62029c71f1132 0x1e940288e87158a 0x1bc4658053000a 0x994087829f010e) (w 0x1c431c845f01a6 0x34452483eb0826 0x2464035804904fa 0x10c49d80171db6))) (q (q (w 0x2994387870500da 0x27cc0078a0d0062 0x74020838d14a6 0x1c06180370002) (w 0x4a002c0bb0812 0x150c06080b70116 0x23ca007c01101aa 0x2992009c9cf0016)) (q (w 0xc60228065014e 0x1c016800f11b9 0x1d42e7813e801f 0xf4015850311d6) (w 0x193c43f887d150e 0x1e8400780c90e2a 0x30c009804b0f92 0x1401887050e32)))) (q (q (q (w 0x3e0008007006e 0x78c06580091679 0x21f41f98a79150e 0x1c340c68c0310fe) (w 0x1c1438786090c6e 0x173c4e489bb0002 0x1844814013806e 0x2a1c0f180170012)) (q (w 0x21fc43e892514f2 0x271c38686090026 0x30c239802d07c2 0x1c3c38c8005000e) (w 0x2600880010e0a 0x340a009c01300bd 0xb542c380490076 0x19cc66484210ec6))) (q (q (w 0x120403d849b075e 0x1a745ac833708fe 0x182422f81c901ea 0x2a0453c864f0e0a) (w 0x2e2c43e8a9f164e 0x21fc5438035110e 0xae00080370e2a 0x249400b8903138e)) (q (w 0x30c4dd89c90026 0x2a7c540887f0c9e 0x24064871510fa 0x4e0008005000e) (w 0x21fc3278a7700bd 0x1c5443e8a9f1502 0x23e201ac001006e 0x15401a89330056)))))) (q (q (q (q (q (w 0x4c00f8503009e 0x1c5443e8a81153e 0xdc00080090192 0x2600280070186) (w 0x207401185170ef9 0x182431c82b7165a 0x173c0a288cb1492 0x246449d805d141a)) (q (w 0x140c136802d0f96 0x27cc4e7804d003e 0x1c64007800914a6 0x30c01b80010062) (w 0x24e2002c005000e 0x1cc02b81b50262 0x297c000870100ce 0x7fc0028037000e))) (q (q (w 0x60028a5f0812 0x2fc48b802b148d 0x2734385800b11e2 0xdc52f80670002) (w 0x60028a4f13de 0x4598840f0b35 0x1420687da800b 0x16002840b0002)) (q (w 0x270405f80691215 0x192450c870513b2 0x177c05a8a150002 0x287c008800701e6) (w 0x1141c680950013 0x3392005c009000e 0x154613873b044a 0x4003866d1392)))) (q (q (q (w 0x3e004800b0e1e 0x9c031815b0111 0x24c41ff80d1005e 0x2a0454f80df0072) (w 0x2442009c87f10fa 0x15a00fc0290066 0x2400681b5002a 0x1c061800b0dfe)) (q (w 0x56008840903fe 0x340da805b1265 0x1c06180090002 0x54002840903fe) (w 0x4c38640058016 0x27147ac80bf121e 0x1af42ef89e1146e 0x2c37f80090002))) (q (q (w 0x1c061801d000a 0xa5c0bb400d8022 0x222c03f807106f6 0x7446e80c501ba) (w 0x2fc03480768027 0x1c640b580790026 0x1c061800b0dfe 0x40068649000a)) (q (w 0x15c41b2801e8027 0xe9c00d800f049e 0x2a0454f886f1982 0x21f44428a79150e) (w 0x4c4a6870d10fe 0x400686790c92 0x1400586ff0e32 0x183c02340058022))))) (q (q (q (q (w 0x60c0c082fd1c96 0xb8c43781d303ae 0x53c45388a308ca 0x7543528f690eea) (w 0x27cc52980011492 0x24448c80bb147a 0x51400183f10b9e 0x24ec2d38057007e)) (q (w 0x1c532801d00b2 0x30c0088009000a 0xfac2cd4003800e 0x3b6c0358a4901a2) (w 0x1b402d893b002e 0x28f400480010812 0x740018719000a 0x3c5c00d400b8022))) (q (q (w 0x167c60683a7113e 0xc33c87050e1e 0x440028a3d0002 0x34404480208003) (w 0x173c49d83ff1db6 0x2c4e78a490002 0x30c00e80050012 0xe47b8001800e)) (q (w 0x400182a300fd 0x4533838d0007 0x99c1fe8018800b 0x94013806304fa) (w 0x274c151801d0036 0x299c1c78001000a 0x10006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h91 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,Z4105,Z788,Z788⟩,Z1587,(R Z2483 u108 108)⟩,⟨⟨Z161,Z3860,Z161,Z161⟩,(R Z985 u115 115),(R Z1843 u44 44),Z2768⟩,⟨⟨(R u1 Z411 1),Z3944,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u57 Z2948 57)⟩,⟨⟨Z621,Z4017,Z621,Z621⟩,(R u28 Z1407 28),(R u101 Z2311 101),Z3427⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨Z811,(R Z4131 u107 107),Z811,Z811⟩,Z1647,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z186,Z3883,Z186,Z186⟩,Z1027,(R u101 Z1891 101),Z2804⟩,⟨⟨Z488,Z3963,Z488,Z488⟩,Z1195,Z2030,(R Z3182 u64 64)⟩,⟨⟨Z674,Z4036,Z674,Z674⟩,(R u85 Z1481 85),(R u106 Z2361 106),Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,(R Z4147 u127 127),Z830,Z830⟩,Z1724,Z2654⟩,⟨⟨(R Z298 u69 69),Z3909,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z2862⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,Z1219,Z2053,(R Z3237 u59 59)⟩,⟨⟨Z720,(R Z4069 u107 107),Z720,Z720⟩,Z1520,Z2388,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z4163,Z923,Z923⟩,Z1774,Z2692⟩,⟨⟨Z369,Z3927,Z369,Z369⟩,(R u85 Z1106 85),(R u37 Z1959 37),Z2907⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,(R u28 Z1290 28),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3326⟩,⟨⟨Z771,Z4087,Z771,Z771⟩,Z1545,Z2437,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z4109,Z792,Z792⟩,Z1606,(R u57 Z2490 57)⟩,⟨⟨Z174,Z3864,Z174,Z174⟩,(R u28 Z994 28),Z1860,Z2773⟩,⟨⟨(R u65 Z437 65),Z3949,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1158 85),Z2011,(R u57 Z2955 57)⟩,⟨⟨Z645,Z4022,Z645,Z645⟩,(R u28 Z1411 28),Z2332,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z815,Z4135,Z815,Z815⟩,(R Z1654 u92 92),Z2601⟩,⟨⟨Z190,Z3895,Z190,Z190⟩,(R Z1037 u92 92),(R u101 Z1896 101),Z2813⟩,⟨⟨(R u106 Z495 106),Z3968,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1200,Z2035,Z3200⟩,⟨⟨Z692,Z4041,Z692,Z692⟩,Z1504,(R u106 Z2368 106),Z3505⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4151 u115 115) u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u106 Z1749 106),Z2658⟩,⟨⟨Z309,Z3914,Z309,Z309⟩,Z1076,(R u101 Z1932 101),Z2875⟩,⟨⟨Z525,Z3987,Z525,Z525⟩,Z1223,Z2057,Z3310⟩,⟨⟨Z735,Z4073,Z735,Z735⟩,Z1530,Z2394,Z3581⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,(R Z4167 u127 127),Z927,Z927⟩,Z1787,Z2700⟩,⟨⟨Z378,Z3932,Z378,Z378⟩,(R u85 Z1110 85),(R u37 Z1970 37),Z2911⟩,⟨⟨Z592,Z4005,Z592,Z592⟩,Z1331,(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,Z1551,(R Z2457 u44 44),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,(R Z4113 u127 127),Z796,Z796⟩,(R Z1630 u64 64),Z2563⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,(R u28 Z1007 28),Z1867,Z2791⟩,⟨⟨Z462,(R Z3954 u115 115),Z462,Z462⟩,(R u85 Z1169 85),Z2020,(R u57 Z3111 57)⟩,⟨⟨Z656,(R Z4027 u115 115),Z656,Z656⟩,(R u28 (R Z1415 u27 27) 28),Z2344,Z3451⟩⟩,⟨⟨⟨Z61,Z3746,Z61,Z61⟩,⟨Z819,Z4139,Z819,Z819⟩,Z1659,(R Z2619 u59 59)⟩,⟨⟨Z262,Z3899,Z262,Z262⟩,(R u21 Z1045 21),Z1905,Z2824⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,Z1204,Z2045,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z698,Z4045,Z698,Z698⟩,Z1512,(R u106 Z2373 106),Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3786,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z896,Z4155,Z896,Z896⟩,Z1754,Z2662⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R Z2884 u64 64)⟩,⟨⟨Z539,Z3991,Z539,Z539⟩,Z1227,Z2061,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z746,Z4077,Z746,Z746⟩,Z1537,Z2402,Z3591⟩⟩,⟨⟨⟨Z150,Z3830,Z150,Z150⟩,Z933,(R (R Z1817 u107 107) u115 115),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z3936,Z400,Z400⟩,Z1129,Z1983,(R u57 Z2923 57)⟩,⟨⟨(R Z612 u92 92),Z4009,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1340 u92 92) u122 122),(R Z2196 u59 59),Z3353⟩,⟨⟨Z779,Z4096,Z779,Z779⟩,Z1563,(R (R Z2461 u44 44) u64 64),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z806,(R Z4127 u107 107),Z806,Z806⟩,Z1640,Z2583⟩,⟨⟨Z182,Z3879,Z182,Z182⟩,Z1019,(R u37 Z1873 37),Z2796⟩,⟨⟨Z473,(R Z3958 u124 124),Z473,Z473⟩,Z1182,Z2025,Z3158⟩,⟨⟨(R Z668 u69 69),(R Z4031 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1462 21),(R Z2354 u42 42),Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z823,Z4143,Z823,Z823⟩,(R u37 (R u1 Z1678 1) 37),Z2650⟩,⟨⟨Z287,Z3904,Z287,Z287⟩,(R u85 Z1061 85),(R u37 Z1909 37),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u106 Z503 106),Z3977,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1215,Z2049,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z713,(R Z4049 u127 127),Z713,Z713⟩,Z1516,Z2382,Z3534⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z903,Z4159,Z903,Z903⟩,Z1765,Z2667⟩,⟨⟨(R Z348 u69 69),Z3922,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1102,(R u101 Z1940 101),Z2901⟩,⟨⟨(R u91 Z546 91),(R Z3997 u107 107),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u57 Z1242 57),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3321⟩,⟨⟨Z751,(R Z4083 u107 107),Z751,Z751⟩,Z1541,(R (R Z2431 u107 107) u127 127),Z3609⟩⟩,⟨⟨⟨Z156,Z3848,Z156,Z156⟩,(R u91 Z967 91),Z1837,Z2764⟩,⟨⟨Z404,Z3940,Z404,Z404⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4013,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u123 (R u91 Z1387 91) 123),(R u37 Z2284 37),Z3395⟩,⟨⟨Z784,Z4100,Z784,Z784⟩,(R u91 Z1580 91),Z2476,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,Z4106,Z789,Z789⟩,(R u91 Z1591 91),(R Z2484 u108 108)⟩,⟨⟨Z164,Z3861,Z164,Z164⟩,Z989,(R Z1844 u44 44),Z2769⟩,⟨⟨(R u1 Z420 1),Z3946,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u57 Z2950 57)⟩,⟨⟨Z622,Z4019,Z622,Z622⟩,(R u28 Z1408 28),(R u101 Z2317 101),Z3428⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,(R (R Z4132 u107 107) u127 127),Z812,Z812⟩,Z1648,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z187,Z3884,Z187,Z187⟩,Z1028,(R u101 Z1892 101),Z2806⟩,⟨⟨(R u106 Z489 106),Z3964,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1196,Z2031,(R Z3184 u64 64)⟩,⟨⟨Z678,Z4037,Z678,Z678⟩,(R u85 Z1487 85),(R u106 Z2362 106),Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4148 u115 115),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1728,Z2655⟩,⟨⟨Z300,Z3910,Z300,Z300⟩,(R u85 Z1069 85),(R u37 Z1914 37),Z2869⟩,⟨⟨Z516,Z3982,Z516,Z516⟩,Z1220,Z2054,Z3304⟩,⟨⟨Z723,Z4070,Z723,Z723⟩,Z1521,Z2389,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,(R Z4164 u127 127),Z924,Z924⟩,Z1775,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z374,Z3928,Z374,Z374⟩,(R u85 Z1107 85),(R u37 Z1960 37),Z2908⟩,⟨⟨Z570,Z4002,Z570,Z570⟩,(R u28 Z1299 28),Z2181,Z3327⟩,⟨⟨Z772,Z4088,Z772,Z772⟩,Z1546,Z2439,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z793,Z4110,Z793,Z793⟩,(R u28 Z1607 28),Z2541⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,(R u28 Z997 28),Z1863,Z2776⟩,⟨⟨(R u65 Z443 65),(R Z3951 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z2016,(R Z2972 u42 42)⟩,⟨⟨Z647,(R Z4024 u107 107),Z647,Z647⟩,(R u28 Z1412 28),Z2333,Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z816,Z4136,Z816,Z816⟩,(R Z1655 u92 92),(R Z2615 u59 59)⟩,⟨⟨Z247,Z3896,Z247,Z247⟩,(R Z1039 u92 92),(R u101 Z1898 101),Z2814⟩,⟨⟨Z496,Z3969,Z496,Z496⟩,Z1201,Z2042,Z3204⟩,⟨⟨Z693,Z4042,Z693,Z693⟩,Z1506,Z2369,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3780,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4152 u115 115),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1750,Z2659⟩,⟨⟨(R Z323 u5 5),(R Z3915 u124 124),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R Z2880 u64 64)⟩,⟨⟨Z530,Z3988,Z530,Z530⟩,Z1224,Z2058,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z736,Z4074,Z736,Z736⟩,Z1532,Z2395,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,Z929,Z1788,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z379,(R Z3933 u115 115),Z379,Z379⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u57 Z2915 57)⟩,⟨⟨Z593,Z4006,Z593,Z593⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨⟨Z776,Z4093,Z776,Z776⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,(R Z4124 u107 107),Z797,Z797⟩,Z1634,Z2565⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,Z1012,(R Z1868 u108 108),Z2792⟩,⟨⟨Z465,Z3955,Z465,Z465⟩,(R u85 Z1170 85),Z2022,(R u57 Z3112 57)⟩,⟨⟨Z657,Z4028,Z657,Z657⟩,(R u28 (R Z1416 u27 27) 28),Z2345,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z820,(R Z4140 u127 127),Z820,Z820⟩,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨⟨Z265,Z3900,Z265,Z265⟩,(R u21 Z1046 21),(R u37 Z1906 37),Z2829⟩,⟨⟨(R u106 Z500 106),(R Z3974 u115 115),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1205,Z2046,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z700,Z4046,Z700,Z700⟩,Z1513,(R u106 Z2374 106),Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3787,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z897,(R Z4156 u124 124),Z897,Z897⟩,(R u106 Z1755 106),Z2664⟩,⟨⟨Z335,Z3919,Z335,Z335⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R Z2885 u64 64)⟩,⟨⟨(R u91 Z541 91),Z3992,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1228,(R u57 Z2076 57),Z3317⟩,⟨⟨Z747,(R Z4078 u127 127),Z747,Z747⟩,Z1538,Z2412,Z3593⟩⟩,⟨⟨⟨Z152,Z3831,Z152,Z152⟩,Z934,Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,(R Z3937 u124 124),Z401,Z401⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨(R Z613 u108 108),Z4010,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u91 Z1384 91),Z2276,Z3388⟩,⟨⟨Z780,(R Z4097 u124 124),Z780,Z780⟩,Z1569,Z2464,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R Z4128 u107 107),Z808,Z808⟩,Z1641,Z2586⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,Z1021,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨Z476,(R Z3960 u127 127),Z476,Z476⟩,Z1190,Z2026,(R Z3179 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4032,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1467 21),(R u106 Z2356 106),Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z825,Z4144,Z825,Z825⟩,(R u101 (R u65 Z1692 65) 101),Z2651⟩,⟨⟨Z288,Z3905,Z288,Z288⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u106 Z504 106),(R Z3978 u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1216,Z2050,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z715,Z4065,Z715,Z715⟩,Z1517,Z2383,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,(R Z4160 u127 127),Z906,Z906⟩,Z1770,Z2685⟩,⟨⟨(R Z349 u69 69),Z3923,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1941 101),Z2902⟩,⟨⟨(R u91 Z550 91),(R Z3998 u107 107),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u57 Z1245 57),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3322⟩,⟨⟨Z753,(R Z4084 u107 107),Z753,Z753⟩,Z1542,(R (R Z2433 u107 107) u127 127),Z3610⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,Z968,(R Z1839 u44 44),Z2765⟩,⟨⟨Z405,Z3941,Z405,Z405⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4014,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u37 Z2296 37),Z3399⟩,⟨⟨Z785,(R Z4101 u127 127),Z785,Z785⟩,Z1582,Z2477,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,(R Z4107 u115 115),Z790,Z790⟩,(R u91 Z1596 91),(R Z2486 u108 108)⟩,⟨⟨Z172,Z3862,Z172,Z172⟩,Z990,Z1850,Z2770⟩,⟨⟨Z429,Z3947,Z429,Z429⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨⟨Z630,Z4020,Z630,Z630⟩,(R u28 Z1409 28),(R (R Z2325 u105 105) u125 125),Z3430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,Z4133,Z813,Z813⟩,Z1652,(R Z2593 u122 122)⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,Z1031,(R u101 Z1894 101),Z2811⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1197,Z2033,Z3198⟩,⟨⟨Z681,Z4038,Z681,Z681⟩,(R (R Z1496 u89 89) u125 125),(R u106 Z2366 106),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4149 u115 115),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1734 u42 42),Z2656⟩,⟨⟨Z305,(R Z3911 u115 115),Z305,Z305⟩,(R u85 Z1073 85),(R u37 Z1915 37),Z2871⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,Z1221,Z2055,Z3305⟩,⟨⟨Z724,Z4071,Z724,Z724⟩,Z1527,Z2390,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z925,(R Z4165 u124 124),Z925,Z925⟩,Z1782,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z375,(R Z3930 u107 107),Z375,Z375⟩,(R u85 Z1108 85),(R u37 Z1961 37),Z2909⟩,⟨⟨(R u28 Z571 28),(R Z4003 u115 115),(R u28 Z571 28),(R u28 Z571 28)⟩,(R u28 Z1302 28),Z2185,Z3328⟩,⟨⟨Z773,(R Z4089 u115 115),Z773,Z773⟩,Z1547,Z2444,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,(R Z4111 u124 124),Z794,Z794⟩,(R u28 Z1611 28),Z2560⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,(R u28 Z1000 28),(R Z1865 u108 108),Z2777⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3952,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),Z2017,(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨Z648,Z4025,Z648,Z648⟩,(R u28 Z1413 28),Z2339,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z817,Z4137,Z817,Z817⟩,(R Z1657 u92 92),(R Z2616 u59 59)⟩,⟨⟨Z259,Z3897,Z259,Z259⟩,(R Z1040 u92 92),(R u101 Z1901 101),Z2815⟩,⟨⟨Z497,(R Z3971 u107 107),Z497,Z497⟩,Z1202,Z2043,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z694,(R Z4043 u115 115),Z694,Z694⟩,Z1507,Z2370,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3782,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4153 u115 115) u127 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u106 Z1752 106),Z2660⟩,⟨⟨Z331,Z3916,Z331,Z331⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R Z2881 u64 64)⟩,⟨⟨(R Z533 u27 27),Z3989,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1225,Z2059,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z738,Z4075,Z738,Z738⟩,Z1533,Z2399,Z3583⟩⟩,⟨⟨⟨Z139,Z3828,Z139,Z139⟩,Z930,Z1798,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z387,Z3934,Z387,Z387⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨⟨Z596,Z4007,Z596,Z596⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨⟨Z777,Z4094,Z777,Z777⟩,Z1557,(R Z2459 u64 64),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z4125 u107 107),Z804,Z804⟩,Z1635,Z2579⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,Z1016,(R Z1869 u108 108),Z2793⟩,⟨⟨Z470,Z3956,Z470,Z470⟩,(R u85 Z1171 85),Z2023,(R u57 Z3117 57)⟩,⟨⟨(R Z665 u69 69),Z4029,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1447,Z2349,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,(R Z4141 u115 115),Z821,Z821⟩,(R u37 (R u1 Z1672 1) 37),Z2648⟩,⟨⟨Z284,Z3901,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),Z2830⟩,⟨⟨(R u106 Z501 106),Z3975,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1213,Z2047,(R Z3210 u122 122)⟩,⟨⟨Z702,(R Z4047 u124 124),Z702,Z702⟩,Z1514,Z2375,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3789,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z898,(R Z4157 u124 124),Z898,Z898⟩,(R u106 Z1758 106),Z2665⟩,⟨⟨Z344,Z3920,Z344,Z344⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2899⟩,⟨⟨Z543,Z3993,Z543,Z543⟩,Z1231,(R u57 Z2080 57),Z3318⟩,⟨⟨Z748,Z4079,Z748,Z748⟩,Z1539,Z2417,Z3598⟩⟩,⟨⟨⟨Z154,Z3833,Z154,Z154⟩,Z936,Z1819,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3938,Z402,Z402⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4011 u124 124),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u123 (R u91 Z1385 91) 123),(R u37 Z2278 37),Z3393⟩,⟨⟨Z781,(R Z4098 u124 124),Z781,Z781⟩,Z1573,Z2465,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R Z4129 u107 107),Z809,Z809⟩,Z1642,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,Z1022,(R u101 Z1889 101),Z2802⟩,⟨⟨(R Z484 u42 42),Z3961,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1192,Z2028,(R Z3180 u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4033 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1470,Z2358,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z826,(R Z4145 u124 124),Z826,Z826⟩,(R u101 (R u65 Z1698 65) 101),Z2652⟩,⟨⟨Z290,Z3906,Z290,Z290⟩,(R u85 Z1064 85),(R u37 Z1911 37),Z2859⟩,⟨⟨(R u106 Z505 106),Z3979,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1217,Z2051,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z717,Z4066,Z717,Z717⟩,Z1518,Z2385,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,(R Z4161 u127 127),Z920,Z920⟩,Z1771,Z2686⟩,⟨⟨(R Z352 u69 69),Z3925,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1104 85),Z1957,Z2903⟩,⟨⟨(R u91 Z555 91),Z3999,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1288,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3323⟩,⟨⟨Z760,Z4085,Z760,Z760⟩,Z1543,(R (R Z2434 u107 107) u127 127),Z3611⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,(R u91 Z970 91),Z1841,Z2766⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z618,(R Z4015 u127 127),Z618,Z618⟩,(R u28 Z1405 28),Z2299,Z3408⟩,⟨⟨Z786,(R Z4102 u127 127),Z786,Z786⟩,(R u91 Z1584 91),Z2481,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,Z4108,Z791,Z791⟩,(R Z1603 u127 127),(R Z2487 u108 108)⟩,⟨⟨Z173,Z3863,Z173,Z173⟩,(R u28 Z991 28),Z1854,Z2771⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),Z2009,(R u57 Z2953 57)⟩,⟨⟨(R Z644 u5 5),Z4021,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u28 Z1410 28),Z2329,Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z814,(R Z4134 u115 115),Z814,Z814⟩,(R Z1653 u92 92),Z2600⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,(R Z1036 u92 92),(R u101 Z1895 101),Z2812⟩,⟨⟨(R u106 Z492 106),Z3967,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1199,Z2034,Z3199⟩,⟨⟨Z687,(R Z4040 u107 107),Z687,Z687⟩,Z1500,(R u106 Z2367 106),Z3503⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4150 u115 115),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1737 u42 42),Z2657⟩,⟨⟨Z308,Z3913,Z308,Z308⟩,(R u85 (R Z1075 u69 69) 85),Z1931,Z2872⟩,⟨⟨Z521,Z3984,Z521,Z521⟩,Z1222,Z2056,Z3306⟩,⟨⟨Z730,(R Z4072 u115 115),Z730,Z730⟩,Z1529,Z2392,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,(R (R Z4166 u124 124) u127 127),Z926,Z926⟩,Z1785,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z377,Z3931,Z377,Z377⟩,(R u85 Z1109 85),(R u37 Z1969 37),Z2910⟩,⟨⟨(R Z587 u44 44),(R Z4004 u115 115),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1313,Z2188,Z3330⟩,⟨⟨Z774,(R Z4090 u115 115),Z774,Z774⟩,Z1550,(R (R Z2456 u44 44) u64 64),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4112,Z795,Z795⟩,(R u28 Z1617 28),Z2562⟩,⟨⟨Z177,Z3873,Z177,Z177⟩,(R u28 Z1006 28),(R Z1866 u108 108),Z2790⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u85 Z1168 85),Z2019,(R u57 Z3106 57)⟩,⟨⟨Z650,Z4026,Z650,Z650⟩,(R u28 Z1414 28),Z2343,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3743,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z818,(R Z4138 u124 124),Z818,Z818⟩,(R Z1658 u92 92),(R Z2618 u59 59)⟩,⟨⟨Z261,Z3898,Z261,Z261⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨(R u106 Z498 106),Z3972,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1203,Z2044,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z697,Z4044,Z697,Z697⟩,Z1510,(R u106 Z2372 106),Z3517⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z883,Z4154,Z883,Z883⟩,(R u106 Z1753 106),Z2661⟩,⟨⟨Z332,(R Z3917 u127 127),Z332,Z332⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R Z2883 u64 64)⟩,⟨⟨(R Z536 u27 27),Z3990,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1226,Z2060,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z741,(R Z4076 u124 124),Z741,Z741⟩,Z1536,Z2401,Z3587⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,Z932,(R (R Z1815 u107 107) u115 115),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z399,Z3935,Z399,Z399⟩,Z1128,(R u37 Z1974 37),(R u57 Z2917 57)⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3351⟩,⟨⟨Z778,Z4095,Z778,Z778⟩,Z1562,(R (R Z2460 u44 44) u64 64),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,(R (R Z4126 u107 107) u115 115),Z805,Z805⟩,Z1636,Z2580⟩,⟨⟨Z181,Z3878,Z181,Z181⟩,Z1018,(R Z1870 u108 108),Z2794⟩,⟨⟨Z471,Z3957,Z471,Z471⟩,Z1180,Z2024,(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z4030,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1449 21),(R Z2351 u42 42),Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4142,Z822,Z822⟩,(R u37 (R u1 Z1677 1) 37),Z2649⟩,⟨⟨Z285,Z3903,Z285,Z285⟩,(R u85 Z1060 85),(R u37 Z1908 37),Z2842⟩,⟨⟨Z502,Z3976,Z502,Z502⟩,Z1214,Z2048,Z3231⟩,⟨⟨Z707,Z4048,Z707,Z707⟩,Z1515,Z2379,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z901,Z4158,Z901,Z901⟩,Z1761,Z2666⟩,⟨⟨Z346,Z3921,Z346,Z346⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2900⟩,⟨⟨(R u91 Z544 91),Z3994,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1232,(R u106 Z2161 106),Z3319⟩,⟨⟨Z749,Z4080,Z749,Z749⟩,Z1540,(R (R Z2429 u107 107) u127 127),Z3608⟩⟩,⟨⟨⟨Z155,Z3835,Z155,Z155⟩,(R Z957 u27 27),Z1825,Z2753⟩,⟨⟨Z403,(R Z3939 u127 127),Z403,Z403⟩,(R u21 Z1132 21),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4012 u124 124),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u123 (R u91 Z1386 91) 123),(R u37 Z2281 37),Z3394⟩,⟨⟨Z783,Z4099,Z783,Z783⟩,(R Z1574 u27 27),Z2471,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z810,(R (R Z4130 u107 107) u124 124),Z810,Z810⟩,Z1646,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,Z1025,(R u101 Z1890 101),Z2803⟩,⟨⟨Z486,Z3962,Z486,Z486⟩,Z1194,Z2029,(R Z3181 u64 64)⟩,⟨⟨Z671,Z4035,Z671,Z671⟩,(R u85 Z1475 85),Z2359,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z827,Z4146,Z827,Z827⟩,Z1712,Z2653⟩,⟨⟨(R Z296 u69 69),(R Z3908 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1912 37),Z2860⟩,⟨⟨Z506,(R Z3980 u127 127),Z506,Z506⟩,Z1218,Z2052,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z719,Z4067,Z719,Z719⟩,Z1519,Z2387,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R Z4162 u124 124),Z922,Z922⟩,Z1773,Z2689⟩,⟨⟨Z353,Z3926,Z353,Z353⟩,(R u85 Z1105 85),Z1958,Z2906⟩,⟨⟨(R Z560 u107 107),Z4000,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u28 Z1289 28),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3325⟩,⟨⟨Z762,Z4086,Z762,Z762⟩,Z1544,Z2435,Z3613⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,(R u91 Z979 91),(R Z1842 u44 44),Z2767⟩,⟨⟨(R u1 Z408 1),Z3943,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u57 Z2947 57)⟩,⟨⟨Z619,(R Z4016 u127 127),Z619,Z619⟩,(R u28 Z1406 28),(R u101 Z2304 101),Z3415⟩,⟨⟨Z787,(R Z4104 u107 107),Z787,Z787⟩,(R u91 Z1585 91),(R Z2482 u108 108),Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
