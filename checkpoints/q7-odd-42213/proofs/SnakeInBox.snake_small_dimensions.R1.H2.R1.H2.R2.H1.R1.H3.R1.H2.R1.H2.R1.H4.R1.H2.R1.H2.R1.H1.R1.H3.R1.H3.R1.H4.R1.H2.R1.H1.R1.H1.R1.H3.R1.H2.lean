import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2742959 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 130307497435301)) (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 48933166964805) (lf 893035)) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849681) (lf 53331750363153) (lf 811091)) (node (node (lf 50029859676187) (lf 15771959336) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 1794203) (lf 8120967233))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 125359358771296) (lf 125906229436549) (lf 125906229436549)) (lf 35738356260913) (lf 131407277777095)) (node (node (lf 918828892453707908) (lf 86871082516496) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 1044945627757707400) (lf 139104396091621)) (node (node (lf 47832447049751) (lf 125354929586206) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 132506252353681) (lf 7852564533)) (node (node (lf 86440483642843358226989070) (lf 136351522422836) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 101717107875993) (lf 2072733) (lf 3293455))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715013) (lf 66527500755017)) (node (node (lf 6493974569610265067656) (lf 85772107743256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719399) (lf 7315497029) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 1335363) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 1761367) (lf 8389615675)) (node (node (lf 35736342749213) (lf 1597504) (lf 35736342749213) (lf 35736342749213)) (lf 16845873339) (lf 15101321423) (lf 3309861))) (node (node (node (lf 40133852209157) (lf 3408231) (lf 40133852209157) (lf 40133852209157)) (lf 89464347826477860678565896) (lf 98530627489893313900199942) (lf 136904835915977)) (node (node (lf 29139004465171) (lf 15771828248) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715618958) (lf 14027448519) (lf 132507192074449)) (node (node (lf 84628054252200188107194376) (lf 16107462768) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107859607) (lf 999917328870719638) (lf 16846282975)) (node (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311901) (lf 15101321425) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 15772221512) (lf 55528894308389) (lf 55528894308389)) (lf 35738356146207) (lf 1062975421309026468)) (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 876603) (lf 99135754527523827993837576) (lf 1941739)) (node (node (lf 6641530511650192507012) (lf 138548935098396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 114912858284177) (lf 2056419)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 15101288605) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 96716463925156082222497824) (lf 1071984270166999238)) (node (node (lf 43432789811215) (lf 100065222246416) (lf 43432789811215) (lf 43432789811215)) (lf 4094009381) (lf 876635) (lf 139104396091565)) (node (node (lf 118207768879251) (lf 131951999451166) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 6107619411) (lf 7986798679)) (node (node (lf 105014166282391) (lf 13087719478) (lf 105014166282391) (lf 105014166282391)) (lf 136901614280873) (lf 53332690034775) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 16643981419) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 66527500738633)) (node (node (lf 7674638256168252850312) (lf 92369177608216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 1712333) (lf 132507191861423)) (node (node (lf 7896026205551489900690) (lf 14362001443) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 846777897163456660) (lf 52232641470487) (lf 16980599003)) (node (node (lf 35736342749201) (lf 15301640256) (lf 35736342749201) (lf 35736342749201)) (lf 12550824091) (lf 122610245099679) (lf 3375401))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 113812943986823) (lf 132506789388489)) (node (node (lf 29139004465157) (lf 86871887822876) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 101715631349911) (lf 16912769148) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552530070) (lf 66526426882121) (lf 16779165886)) (node (node (lf 123705863905425) (lf 15436636262) (lf 123705863905425) (lf 123705863905425)) (lf 103916399665309) (lf 6913040483) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 123159664394326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309471) (lf 61029808365607)) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (lf 1925293) (lf 110514274869385) (lf 1941613)) (node (node (lf 47830433718291) (lf 98966650126366) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026295952) (lf 123709085556937) (lf 1859763)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 1843405) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 15301697636) (lf 56628540153895) (lf 56628540153895)) (lf 680003) (lf 1071983720075411622)) (node (node (lf 96217938927759) (lf 109960827043856) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 1925325) (lf 9298240007368016167116)) (node (node (lf 100615582834823) (lf 11275624488) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025198314593337380) (lf 1794259) (lf 113643491687329514818043960)) (node (node (lf 8191075032088930599054) (lf 125356540198966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1116994424628641944) (lf 52232641437727) (lf 3293467))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 136355548954736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 15369609413) (lf 62129453998121)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 1941709) (lf 16040714415)) (node (node (lf 1253401) (lf 15301640227) (lf 1253401) (lf 1253401)) (lf 93694038668630720082395158) (lf 103367511405016791359471638) (lf 16846119099)) (node (node (lf 53328528777241) (lf 16107044928) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 14967038111) (lf 3506473))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289445) (lf 127008023109831) (lf 128108474212521)) (node (node (lf 10537312403) (lf 98966515908636) (lf 10537312403) (lf 10537312403)) (lf 35737416605713) (lf 14966972559) (lf 974965)) (node (node (lf 720660063086346376) (lf 11274838056) (lf 720660063086346376) (lf 720660063086346376)) (lf 1515577) (lf 53332287234073) (lf 8389599345)) (node (node (lf 303139) (lf 1925315) (lf 303139) (lf 303139)) (lf 139100905971885) (lf 107598678076773038304280644) (lf 3522869)))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 15772336214) (lf 99517145063557) (lf 99517145063557)) (lf 12819292335) (lf 108203214782563847118798886)) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 1532067) (lf 128106595131529) (lf 68726792429645)) (node (node (lf 30238247673863) (lf 13087522846) (lf 30238247673863) (lf 30238247673863)) (lf 3959857203) (lf 132505178579089) (lf 8121131109)) (node (node (lf 12684861595) (lf 126455917625396) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 15101173917) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3391821) (lf 4764852231) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 138553766936676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728707) (lf 57731273498697)) (node (node (lf 783713206245908614) (lf 126453501706256) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218149) (lf 1794243) (lf 1957999)) (node (node (lf 118208171532435) (lf 12215148598) (lf 118208171532435) (lf 118208171532435)) (lf 93091568025198314593222676) (lf 1728709) (lf 16712007864)) (node (node (lf 8191210140077751713934) (lf 131953610063926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8254873627) (lf 123710025195679) (lf 3408159))) (node (node (node (lf 40133315338247) (lf 3457381) (lf 40133315338247) (lf 40133315338247)) (lf 26940786647049) (lf 47834058006599) (lf 128108608659657)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 7449747535) (lf 7584210993)) (node (node (lf 84626873552489231146975240) (lf 1925155) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104730989123407757334) (lf 122060220809414) (lf 16980599021)) (node (node (lf 53328528744465) (lf 13423370312) (lf 53328528744465) (lf 53328528744465)) (lf 35738221977645) (lf 6510338137) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3359091) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289417) (lf 7896134315035445444742) (lf 136904835670185)) (node (node (lf 10537345173) (lf 109961632350236) (lf 10537345173) (lf 10537345173)) (lf 62125695639569) (lf 53331750412361) (lf 974931)) (node (node (lf 828750302635262088) (lf 123156577386536) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136309) (lf 6376087579) (lf 8389533761)) (node (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (lf 1135011022429913244) (lf 107598678076773038304034852) (lf 3506487))))) (node (node (node (node (node (lf 1106053) (lf 3211583) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 1062977070778040516)) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 40136939708425) (lf 909419)) (node (node (lf 10537312389) (lf 10469859356) (lf 10537312389) (lf 10537312389)) (lf 132503030833321) (lf 62127843385361) (lf 811059)) (node (node (lf 10404369013426501156891) (lf 131952670539816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136297) (lf 16846119067) (lf 7584096321))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 126458870415456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592317) (lf 131407277777063)) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 1044949476249747592) (lf 132507057823949)) (node (node (lf 47832446984199) (lf 126454441230366) (lf 47832446984199) (lf 47832446984199)) (lf 12550840499) (lf 8855378520966094717072) (lf 8121147495)) (node (node (lf 86441664369572614550798358) (lf 138550545711156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297257) (lf 16980222109) (lf 3358995))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 138553901154406) (lf 100616656707719) (lf 100616656707719)) (lf 11953832472922519257092) (lf 66527500754985)) (node (node (lf 7674566190327676371080) (lf 86871619387416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 5167947789) (lf 132507192058031)) (node (node (lf 118209782145159) (lf 1597603) (lf 118209782145159) (lf 118209782145159)) (lf 846777897163571348) (lf 48934106587207) (lf 8255135803)) (node (node (lf 53328528793629) (lf 13422362688) (lf 53328528793629) (lf 53328528793629)) (lf 12819325107) (lf 123710025097375) (lf 3227943))) (node (node (node (lf 40134925950981) (lf 3457383) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 98531217785703672605851654) (lf 136904835915945)) (node (node (lf 15944596496389) (lf 131951596797976) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 14966989007) (lf 132507057856689)) (node (node (lf 88520954929301) (lf 16643981347) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841239) (lf 53332287348809) (lf 16846282943)) (node (node (lf 123705863954577) (lf 15301640259) (lf 123705863954577) (lf 123705863954577)) (lf 33538661785629) (lf 15101321377) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 131954818023496) (lf 55528088969221) (lf 55528088969221)) (lf 34638576148511) (lf 1062977070777794724)) (node (node (lf 7379454317793767399558) (lf 3187075) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10994736881380318609442) (lf 99135754527527676485877768) (lf 1958123)) (node (node (lf 1237015) (lf 10603487262) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 132506252353743) (lf 2056403)) (node (node (lf 981886983952629915) (lf 12080119860) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023605) (lf 2072795) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 136354475212896) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 1071984270166999206)) (node (node (lf 9961593105863934074886) (lf 9664200720) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 87421443301511) (lf 136350046027806) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 5839151123) (lf 7986798647)) (node (node (lf 105014166282383) (lf 109963377180726) (lf 105014166282383) (lf 105014166282383)) (lf 136901614280857) (lf 53332690001999) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 127005338427527) (lf 16644923512) (lf 127005338427527) (lf 127005338427527)) (lf 15369576645) (lf 66527500738601)) (node (node (lf 7674638256168252833928) (lf 98966247473176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 15906513101) (lf 16040911055)) (node (node (lf 7896026202252887867526) (lf 14362632278) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 103367511432038939215151174) (lf 16980598971)) (node (node (lf 53330676293663) (lf 15435874368) (lf 53330676293663) (lf 53330676293663)) (lf 16845856923) (lf 14967070879) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 127008023060679) (lf 132506789388457)) (node (node (lf 99516071190675) (lf 10469269532) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 88520954912905) (lf 98967321215016) (lf 88520954912905) (lf 88520954912905)) (lf 828762948696850582) (lf 48934106505241) (lf 16779034814)) (node (node (lf 725166411895472272) (lf 876611) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021045) (lf 15504023779) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 125358687682646) (lf 99517413531813) (lf 99517413531813)) (lf 12819325111) (lf 65428391780391)) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (lf 1433763) (lf 114912455614601) (lf 68727060930661)) (node (node (lf 17044108140551) (lf 100066161770526) (lf 17044108140551) (lf 17044108140551)) (lf 1080961228892078224) (lf 132505178579145) (lf 1728691)) (node (node (lf 33537051025429) (lf 117659824472116) (lf 33537051025429) (lf 33537051025429)) (lf 35737953443865) (lf 2072801) (lf 3350935))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 56627600613383) (lf 15772450916) (lf 56627600613383) (lf 56627600613383)) (lf 811075) (lf 1908841)) (node (node (lf 113810124972175) (lf 117657408552976) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 118207768879239) (lf 12080021539) (lf 118207768879239) (lf 118207768879239)) (lf 93091568025198314593337364) (lf 1728659) (lf 2040040)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424494424216) (lf 12913153249393756454942) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3375461) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369543813) (lf 66527500509225)) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (lf 11879702671) (lf 1695823) (lf 8855513644349823500462)) (node (node (lf 48929945346057) (lf 15302156388) (lf 48929945346057) (lf 48929945346057)) (lf 93696104730989123407855654) (lf 103367511432038939215052822) (lf 2072701)) (node (node (lf 35736342732817) (lf 16643981376) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 14966972575) (lf 3522857))) (node (node (node (lf 110511187370119) (lf 3309935) (lf 110511187370119) (lf 110511187370119)) (lf 101716168319113) (lf 118211393151111) (lf 136905372803273)) (node (node (lf 12147925139) (lf 100066027552796) (lf 12147925139) (lf 12147925139)) (lf 62126769446957) (lf 16040714383) (lf 958547)) (node (node (lf 828750302635278484) (lf 13087604776) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953558581) (lf 66526963769369) (lf 8389599329)) (node (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (lf 139100905971869) (lf 107598678076773038304280612) (lf 3359031)))) (node (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 131955757547606) (lf 125906229469349) (lf 125906229469349)) (lf 12819292319) (lf 108203214755541699262988326)) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (lf 1925307) (lf 1044949476249747652) (lf 68726792429613)) (node (node (lf 47830433718279) (lf 109961766567966) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 132506252353737) (lf 8121131061)) (node (node (lf 6936696433977169445004) (lf 12080472116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107974313) (lf 16980385949) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 15435915366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1859779) (lf 57731273498665)) (node (node (lf 927837191354310790) (lf 131951059927056) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 1925339) (lf 62129856897103)) (node (node (lf 118209782145171) (lf 524323) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447603) (lf 14161584277) (lf 16712007864)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665754) (lf 123710025162959) (lf 3490079))) (node (node (node (lf 22541666164743) (lf 3506533) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826477860678582308) (lf 56630687899719) (lf 136905372803303)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 6375989319) (lf 7584194609)) (node (node (lf 84628054252200188107210772) (lf 1335403) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015777091763) (lf 122060220809366) (lf 139105067180221)) (node (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 6510338129) (lf 3260715))) (node (node (node (lf 110510650499205) (lf 3539315) (lf 110510650499205) (lf 110510650499205)) (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 8855486620552901755048)) (node (node (lf 99516071190661) (lf 117658213859356) (lf 99516071190661) (lf 99516071190661)) (lf 91882494582086001678942224) (lf 53331750395977) (lf 974899)) (node (node (lf 1269787) (lf 125355600674856) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 12765696389844703002650) (lf 8389402689)) (node (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 1135011022429847708) (lf 130307766132933) (lf 3522871))))) (node (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 126457259802696) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 1062977070778040484)) (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 99135754527527676485877828) (lf 876643)) (node (node (lf 12147990677) (lf 131951865233436) (lf 12147990677) (lf 12147990677)) (lf 132503030833297) (lf 123709085573321) (lf 679987)) (node (node (lf 87421711769747) (lf 136350717116456) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 1843419) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 15033262176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592305) (lf 128108608413863)) (node (node (lf 17043571204103) (lf 92368640737296) (lf 17043571204103) (lf 17043571204103)) (lf 3288702989) (lf 1044949476249731208) (lf 132507057823917)) (node (node (lf 87421443301523) (lf 10604077086) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 8855446076609906966672) (lf 8121147479)) (node (node (lf 86441664369572614550765582) (lf 12214337590) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297241) (lf 1135030266031079580) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3244383) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 16107044971) (lf 127005875314855) (lf 127005875314855)) (lf 11953940561512599404548) (lf 57731273269289)) (node (node (lf 7674638247921714299016) (lf 10200834072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 12249124497688531337228) (lf 16175194319)) (node (node (lf 6715326495144419672198) (lf 13422362659) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828761849185206420) (lf 52232775721031) (lf 13946297033705294348346)) (node (node (lf 35736342749209) (lf 14362001472) (lf 35736342749209) (lf 35736342749209)) (lf 12819325083) (lf 15101321375) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3506535) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 118211393167559) (lf 128108608430249)) (node (node (lf 29139004497941) (lf 136349643374616) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 16040730831) (lf 1085498367919587536)) (node (node (lf 101715094462613) (lf 16644333688) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 66526963769431) (lf 16040845503)) (node (node (lf 123705863938201) (lf 15302418532) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 15101206689) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (lf 34638307647519) (lf 1892455)) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1433773) (lf 99135754527527676485861384) (lf 1925347)) (node (node (lf 17044108140563) (lf 10940039198) (lf 17044108140563) (lf 17044108140563)) (lf 8855234388183685070992) (lf 123709085573265) (lf 2056371)) (node (node (lf 981886983818403986) (lf 12080144436) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 1794205) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 56628003282983) (lf 138553498501216) (lf 56628003282983) (lf 56628003282983)) (lf 565315) (lf 1044962122311188646)) (node (node (lf 87420906365063) (lf 9664225296) (lf 87420906365063) (lf 87420906365063)) (lf 90673421238059478307602444) (lf 1695949) (lf 139104127590573)) (node (node (lf 100615985504407) (lf 138549069316126) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 6107586579) (lf 7986667575)) (node (node (lf 87421577519247) (lf 117659958689846) (lf 87421577519247) (lf 87421577519247)) (lf 136901614182553) (lf 53332690001951) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 127005875298439) (lf 16912449643) (lf 127005875298439) (lf 127005875298439)) (lf 13490495621) (lf 57731139051561)) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 7449468943) (lf 1679557) (lf 16040911023)) (node (node (lf 7896026205551489900678) (lf 15033172003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772698647) (lf 103366625961301253300994070) (lf 2056411)) (node (node (lf 18143888220177) (lf 876608) (lf 18143888220177) (lf 18143888220177)) (lf 9224227824150620029082) (lf 14967038159) (lf 3424553))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716705222821) (lf 118210990497927) (lf 136904835899593)) (node (node (lf 10268876947) (lf 10940022812) (lf 10268876947) (lf 10268876947)) (lf 26941055115281) (lf 13893165199) (lf 1085498367650955440)) (node (node (lf 101715631349909) (lf 100066832859176) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552431766) (lf 66526426882073) (lf 15973728446)) (node (node (lf 1008894837821505688) (lf 1925187) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021021) (lf 8634112179769926238370) (lf 3473717)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552453) (lf 126458199326806) (lf 95119098552453) (lf 95119098552453)) (lf 12819325087) (lf 61029808136231)) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (lf 1532079) (lf 128106595147913) (lf 62129722662989)) (node (node (lf 30238650343447) (lf 10603724830) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 132506252353741) (lf 137454121795762)) (node (node (lf 10478020867438799962132) (lf 123157382692916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 66524816023593) (lf 1843357) (lf 3482023))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 131956697071716) (lf 56628540203047) (lf 56628540203047)) (lf 1614019) (lf 62129454243941)) (node (node (lf 113810124955783) (lf 123154966773776) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (lf 93091568007182266614972436) (lf 14698602707) (lf 16712007864)) (node (node (lf 8191210140627843104910) (lf 12214689846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228358203) (lf 123710025195735) (lf 3490077))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 138555109113976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8412634141899923931268) (lf 132506789404901)) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 5436465223) (lf 1974385)) (node (node (lf 48929945329673) (lf 15435874339) (lf 48929945329673) (lf 48929945329673)) (lf 93696104730989123407855638) (lf 103367511432038389123694614) (lf 8389615725)) (node (node (lf 53330676293661) (lf 16912449600) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 8265145767599913156766) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (lf 128105521160357) (lf 127007486173319) (lf 136905372803241)) (node (node (lf 86321931657349) (lf 10469507100) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 8781650092566125265038) (lf 958515)) (node (node (lf 828746454143238280) (lf 109962437656616) (lf 828746454143238280) (lf 828746454143238280)) (lf 31339772813353) (lf 66526426767385) (lf 8389599297)) (node (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3408183)))) (node (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 136353804124246) (lf 99517413499013) (lf 99517413499013)) (lf 12819226783) (lf 108203214782563847118569510)) (node (node (lf 95118293049477) (lf 83572547584016) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064430754) (lf 936859236700815496) (lf 110016382146554406048989228)) (node (node (lf 47832447000599) (lf 117658348077086) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 123709085524113) (lf 8389566565)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 2072781) (lf 3457287))) (node (node (node (lf 4764917767) (lf 3473751) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 15772467302) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 62129454243913)) (node (node (lf 44531361898505) (lf 136349106503696) (lf 44531361898505) (lf 44531361898505)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 13503521126143666798638)) (node (node (lf 100615985488007) (lf 1335360) (lf 100615985488007) (lf 100615985488007)) (lf 101716973740181) (lf 1613973) (lf 2056315)) (node (node (lf 18144022470681) (lf 138550679928886) (lf 18144022470681) (lf 18144022470681)) (lf 12819341499) (lf 15101321431) (lf 3522847))) (node (node (node (lf 40133852209159) (lf 3539301) (lf 40133852209159) (lf 40133852209159)) (lf 89464347826474012186542088) (lf 47833655336967) (lf 132506789404873)) (node (node (lf 15944596496403) (lf 126454038577176) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 7449731143) (lf 132507192107241)) (node (node (lf 84628054252196339615170568) (lf 1925283) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107957911) (lf 118211594469526) (lf 16980484285)) (node (node (lf 53330676293649) (lf 14362894422) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311925) (lf 6510288929) (lf 3309867))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 9150634525732254580904)) (node (node (lf 10268876933) (lf 123155772080156) (lf 10268876933) (lf 10268876933)) (lf 91882494649641645491191824) (lf 44535388905489) (lf 1007715)) (node (node (lf 17044376608787) (lf 126455112319016) (lf 17044376608787) (lf 17044376608787)) (lf 35737953558553) (lf 1827035) (lf 8121098337)) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 1135011022027194524) (lf 130307766132901) (lf 3359035))))) (node (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 13422649416) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211743) (lf 1044961022799544484)) (node (node (lf 6198790635083801870468) (lf 3506553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 876591) (lf 99135754491495030974873608) (lf 1007723)) (node (node (lf 12147925125) (lf 136349911810076) (lf 12147925125) (lf 12147925125)) (lf 132503030800529) (lf 132505178595529) (lf 111830139851395718072385586)) (node (node (lf 102815008792731) (lf 138549740404776) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 16980386011) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 15772418144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362575921) (lf 131407143297191)) (node (node (lf 25840603766799) (lf 98965710602256) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 876623) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 15771877406) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 1728595) (lf 8121147447)) (node (node (lf 105014166282395) (lf 12214362166) (lf 105014166282395) (lf 105014166282395)) (lf 101716973658265) (lf 1826911) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 16108052592) (lf 127004935774343) (lf 127004935774343)) (lf 13758963909) (lf 62129454227497)) (node (node (lf 7674638256168252850316) (lf 10939990040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243495) (lf 14027432133) (lf 16175194287)) (node (node (lf 7895918115861830975622) (lf 13423108168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846776247694688404) (lf 48934106488855) (lf 2072827)) (node (node (lf 53328528793625) (lf 15033172032) (lf 53328528793625) (lf 53328528793625)) (lf 16845889723) (lf 14967070935) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3539303) (lf 40133852274697) (lf 40133852274697)) (lf 101716705222823) (lf 127007486189767) (lf 136905372803301)) (node (node (lf 29138736029701) (lf 138548666662936) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 14027448463) (lf 1085498367919587504)) (node (node (lf 88520954929289) (lf 16912449571) (lf 88520954929289) (lf 88520954929289)) (lf 855785096552530086) (lf 53332287348761) (lf 16779165918)) (node (node (lf 123705863938193) (lf 15435874371) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810909) (lf 123709957996704) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 138551887888456) (lf 55528894275589) (lf 55528894275589)) (lf 11732417495893935505438) (lf 57731273252903)) (node (node (lf 24740957921293) (lf 3277179) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 128106595147973) (lf 2056427)) (node (node (lf 30238247673875) (lf 92369580261406) (lf 30238247673875) (lf 30238247673875)) (lf 1080961229026328720) (lf 132505178595473) (lf 1859795)) (node (node (lf 981886983952621714) (lf 13087703092) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 16980336797) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546759) (lf 126459138850916) (lf 30239321546759) (lf 30239321546759)) (lf 581699) (lf 1071984270166769830)) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 1679555) (lf 130307497500845)) (node (node (lf 118208171548823) (lf 11274616867) (lf 118208171548823) (lf 118208171548823)) (lf 93089501971846011145191444) (lf 1761491) (lf 2039929)) (node (node (lf 105014032031895) (lf 123157516910646) (lf 105014032031895) (lf 105014032031895)) (lf 833265998702641304) (lf 52232909938719) (lf 3522841))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 16913358972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125907571875973) (lf 66528037642281)) (node (node (lf 82814444134824463330082835) (lf 10201071640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 15906480325) (lf 131407143362735)) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 103367511432038939215151126) (lf 2056379)) (node (node (lf 35736342732825) (lf 1925184) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 122609976598687) (lf 3457321))) (node (node (node (lf 110510650499207) (lf 3244399) (lf 110510650499207) (lf 110510650499207)) (lf 97318121808009) (lf 127007083520135) (lf 136904835899561)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 16040845519) (lf 1085497268139327664)) (node (node (lf 101715631349897) (lf 11274813480) (lf 101715631349897) (lf 101715631349897)) (lf 855784546461073558) (lf 66526963769417) (lf 137454927200446)) (node (node (lf 1335331) (lf 1597547) (lf 1335331) (lf 1335331)) (lf 103915996946589) (lf 1876069) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 14362173526) (lf 125905692598437) (lf 125905692598437)) (lf 105015642808479) (lf 108203214782563847118798918)) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 1925295) (lf 128107132035269) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 10603749406) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 123709085556881) (lf 8389599349)) (node (node (lf 10478020867438799912972) (lf 125356405981236) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 66524816023577) (lf 16980385997) (lf 3514795))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 56628540137479) (lf 136354743648356) (lf 56628540137479) (lf 56628540137479)) (lf 1630403) (lf 66527500755045)) (node (node (lf 113811198828687) (lf 125353990062096) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 100615985488019) (lf 12214255651) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025196665124454420) (lf 14430134419) (lf 2039992)) (node (node (lf 8191210140627843072142) (lf 15772074038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8254906427) (lf 15101321435) (lf 3359007))) (node (node (node (lf 22541129293831) (lf 3424613) (lf 22541129293831) (lf 22541129293831)) (lf 1384489) (lf 1630279) (lf 136904835916005)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 6376005711) (lf 7584211053)) (node (node (lf 48930482233353) (lf 15436374118) (lf 48930482233353) (lf 48930482233353)) (lf 93696104703966975552176150) (lf 122609976631447) (lf 14020088513050675347516)) (node (node (lf 35736342700049) (lf 13422362691) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860085) (lf 1843297) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (lf 128105521225897) (lf 127008023044231) (lf 132506789159081)) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 1712209) (lf 1007735)) (node (node (lf 828750302635278472) (lf 117659019165736) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772813337) (lf 6376087635) (lf 8389533793)) (node (node (lf 811043) (lf 16643981379) (lf 811043) (lf 811043)) (lf 851282596235411612) (lf 107598678076771388835266596) (lf 3473719)))) (node (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 128108608643271)) (node (node (lf 918820095555379332) (lf 85771570872336) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 8560226109437932765320) (lf 110016824881924623630434348)) (node (node (lf 47832446984211) (lf 123155906297886) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 132505178546321) (lf 8389566517)) (node (node (lf 52231030431771) (lf 131953475846196) (lf 52231030431771) (lf 52231030431771)) (lf 136901614297269) (lf 1679517) (lf 3178761))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 96218610196615) (lf 131956831289446) (lf 96218610196615) (lf 96218610196615)) (lf 55530505183301) (lf 62129454243881)) (node (node (lf 97317584773257) (lf 138548129792016) (lf 97317584773257) (lf 97317584773257)) (lf 1433647) (lf 5436448837) (lf 16175194343)) (node (node (lf 118208171532423) (lf 1597475) (lf 118208171532423) (lf 118208171532423)) (lf 103916265447573) (lf 14094467220) (lf 8389615707)) (node (node (lf 18144022470673) (lf 548928) (lf 18144022470673) (lf 18144022470673)) (lf 12685107355) (lf 123710025162911) (lf 3227941))) (node (node (node (lf 22541666164741) (lf 3359079) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678582280) (lf 56630687883271) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 10201423896) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 5302181903) (lf 132507192107217)) (node (node (lf 84628054252200188107210760) (lf 16107044899) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091735) (lf 122060220711062) (lf 139105000063164)) (node (node (lf 88521357631633) (lf 15033172035) (lf 88521357631633) (lf 88521357631633)) (lf 35738221912093) (lf 12986944728738332016672) (lf 3326251))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 1646665) (lf 9150666052579047833768)) (node (node (lf 12147957909) (lf 125354795368476) (lf 12147957909) (lf 12147957909)) (lf 132503030849705) (lf 62128917192777) (lf 1007699)) (node (node (lf 32437673631771) (lf 11275165736) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023607) (lf 2056411) (lf 8121098305)) (node (node (lf 1859747) (lf 117661166649416) (lf 1859747) (lf 1859747)) (lf 1564735) (lf 128108474179749) (lf 3391803))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25b2343c6870e89 0x152a3a2c39506fe 0x241a52bc45b0ac6 0xfbc1a44a598b42) (w 0xda252dc101043a 0x8641a44a5d8642 0xadc0cd4a5f8202 0x225442a4a61856a)) (q (w 0x154c37c854c90ab 0x1e943cd883b0a9b 0x159c37cc15f0aa7 0x17342ac4a638b5a) (w 0x299e44d883a94cb 0x1c0c1ab4a699046 0x1e5c43187f90c36 0x153441e883f0f2a))) (q (q (w 0x1cb422d86450462 0x29ae44d87f28f2b 0x22544494a6d8f4a 0x28405780c49127) (w 0x1c2c3b340a1897a 0x153c53387a494df 0x1bec382854e94e3 0x48418b835494e7)) (q (w 0x29de097855a94eb 0x29e607580fb0029 0x29ee092812b0029 0x29f62dd84650abd) (w 0x29fe083844d0a7d 0xf6c540c0e50665 0x2a0e38286f30712 0x2a164e983ad12dd)))) (q (q (q (w 0x185a543c3a712dd 0x22543d94a898bd2 0x2a2e44a880a8f67 0x1c1a546c89b1091) (w 0x261243cc79b10f2 0xa72547c3a70756 0x19843994a91883a 0x1fae44187ea9527)) (q (w 0x2a5643188771079 0x1da254bca6b0fcd 0x19e439d4a998d7e 0x2a7620d83689537) (w 0x269254fc6710c05 0x20ea550c96f0742 0xde419a483b951a 0x2136427884c951b))) (q (q (w 0x2a2e2148a8b0fd1 0x11ac2ae4aa3865e 0x2a1654288ce954b 0x2a3c4b583ad1341) (w 0x2a9e3a3875e951f 0x2882554c3a91535 0x29ac4044aab8c6e 0x20343f58338955b)) (q (w 0x1fae55184290dea 0xa72551c6730e75 0x3fc4784aaf8426 0x2ac63f9835291e3) (w 0xcba546c3171519 0x25aa197c3390dea 0x3fc4d0433981fe 0x2ad607f81749567))))) (q (q (q (q (w 0xa723cbc7970f69 0x3fc4d147b58572 0x2a1e543898a956f 0x12ac3ee88471069) (w 0x1b1c14e48358516 0xc941a14ab98d16 0x3cc00a4abb81e6 0x2afe2368014957b)) (q (w 0x1b9a560c2130691 0x1f7a561c6a10d8e 0x17d23efc28b0f26 0x174453b4ac58e06) (w 0x23c607c88f094ef 0x131e25084c70945 0x1fa2563c2af0539 0x27e400a4ac9912a))) (q (q (w 0xe844da4acb92ca 0xeb45064acd92fe 0x213c3f74acf92ea 0x2b4e1f9834295a3) (w 0x2afa56ac4130539 0x226c42f4abf886e 0x186c56cc85315af 0x1f763ee828a95b7)) (q (w 0x2b760f085c50bcd 0x2b7e4bc83ad1455 0x52267c4cf0dc9 0x4a448cc90d1232) (w 0x2472570c12f0266 0x2b844a589dd14f6 0x2b4e1908ad294f7 0x2b8609881270029)))) (q (q (q (w 0x2af2571c883112d 0x14bc2ad4abd820e 0x2b9e19e871495cb 0x2ba6465839f1199) (w 0x2ba41d283ab1311 0x2bae312873295d3 0x2bb63f488950f95 0xbdc323833104b6)) (q (w 0x3d40bc4aef8412 0x1f34441880c81eb 0x2bce225860695e3 0x230a3a8c7510e29) (w 0x220c4134af58396 0x2bde3a38766904f 0x1e2a57cc0691139 0x2bee00087d910fa))) (q (q (w 0x180c30382b90d69 0x2bfe1f8829c95fb 0x2bfa3e6c8830f99 0x2abc1a24aff87d6) (w 0x2c0610e8344955f 0xd12581c3170661 0xc5c1a94b058642 0xa72584c373160f)) (q (w 0x1e421f6c3ed07ea 0xc9406c47918f26 0x2c2e19387148f27 0x1fe441fc84f107d) (w 0x2c3e104825a961b 0x1d2438a4b118c8e 0x82432685f49627 0x138435584bc962b)))))) (q (q (q (q (q (w 0x2c5e21b86ed0dce 0x2c6637682b30dc9 0x29d258dcb0d0a99 0xf0c38a4a758e5a) (w 0x1b9458c86b6963b 0xb3c133824e963f 0x2c8e3a7829c9643 0x298a586cb0d06ad)) (q (w 0x213c4154a63822e 0x1ebe3cc87ae9057 0x1e2e3c6878b0001 0x12223c6c79b1561) (w 0x14d43a84ab18c9a 0x2ac60358ab08ea3 0x23e2592c7df10e9 0xd02593c8ef00d6))) (q (q (w 0x1e643e94b298642 0x1fee3cc87fa8fa7 0x122a595c2410539 0x2cb603584ff0ca2) (w 0xa2a3ccc7990fe1 0x1f641454afb95f6 0x2cbe03584888fb3 0x12aa598c64d1469)) (q (w 0xfa414e48339066 0xf045574b3387de 0x1c52557c68f0e1a 0x22543d34b358676) (w 0x2cde0b087e98fd2 0x2c4259cc8551049 0x21543e54b1185ee 0x2cf601683429677)))) (q (q (q (w 0x262259fc2b50685 0x262a5a0c38906fa 0x2d065a089a506ee 0x1eac414c8771051) (w 0x2d161cf8b289687 0x2d1e03580671149 0x18125a4c39f14b9 0x74447a4b4b8d5a)) (q (w 0x1e140004b4d83b6 0x21dc3e747858f0e 0x15423e7c7ab0f0f 0x42c2a64b0d961a) (w 0x2c8e3478b22969f 0x2d464d2839312d9 0x2d441be838112dd 0x298e0e38a6296a3))) (q (q (w 0x1ea640688830f51 0x2d4e396840706b1 0x2c825aac7470ed1 0x1bec1a84b2183f6) (w 0x45c489435186b2 0x2d5e3f4833486b3 0xd5a5acc0e51209 0x162c25e4b5b862e)) (q (w 0x11e4297853f099a 0x114c3034b5d886e 0x2d86382855096bf 0x15425b1c39f0e69) (w 0xf041fd4b658de6 0x9725b4c2bb16cf 0xd5a5b5c2090c9a 0xcca3cdc79b0fe6))))) (q (q (q (q (w 0x1bc43f9c7ad15a2 0x2d0e5a1815e95a3 0x31a5b6c1171235 0x1ac48740c7860a) (w 0x1ac5b54b6f9236 0x14cc194871496e3 0x2dd620a876e96e7 0x1f225bbc89b1045)) (q (w 0xbd445f4b799136 0x2c363968b0c96f7 0x1c525bec4071611 0x3021e4c3cb0792) (w 0x1d3c5ba43cb85b2 0x2dfe042817896eb 0x1ce25c0c3e711e9 0xad41fd4b838756))) (q (q (w 0xfe414783fc970b 0xff63bc89c687f3 0x28a25c3ca970665 0x1f4c12d4b898ef2) (w 0x2e36297853e9717 0x2e3e19a87030be5 0x205444187f110ae 0x1b9a3f8c899112e)) (q (w 0x2ea5c8c6ed0996 0x1f3c0b040bb85b2 0x1ac3288b9384be 0x2e5e035825e972b) (w 0xdc439b4b998ca2 0x154438086169737 0x2e7e333873a973b 0x2e860bf81811069)))) (q (q (q (w 0x18b25d1c65b0e69 0x51a5d2c6570bd6 0x215a5d3c0050006 0x16ec2ac4ae395c6) (w 0xc8459e8b449753 0x2eae297855c967b 0x188e37586230ddd 0x2eb603580651161)) (q (w 0x1ce25d7c5c50ed5 0x8941a04bb18cda 0x26ea5d9c28f0646 0xdaa5dac3710e6e) (w 0x2b2a5dbc04f00a2 0xd0c59480d1005a 0x2ce42444bb98642 0x2eee380861a9673))) (q (q (w 0x122255ec4371579 0x17ac3154a6994d2 0x2efe3308738977b 0xdc41cc873713a5) (w 0x2f0e2c0818c9783 0xd125e2c04502ed 0x2f1e07d8179004a 0xd125e4c6d70ead)) (q (w 0x220c42b4bcb81fe 0x28243398a4690af 0x216e427885a9107 0x218a5e6c6910ebd) (w 0x142c2f3486390ee 0x142c2dd85e6979f 0x2de65bc885e97a3 0x7ec167813104a5))))))) (q (q (q (q (q (q (w 0x3d25e9c36706d2 0x29c5d040f580fe 0x2940538afa97ab 0x68c0d2817f02fa) (w 0x115c31840a7837e 0x17e4571875697af 0x8a4085836a8bf3 0x216643b885895c7)) (q (w 0xd141a183bd1709 0x2f6607f8342970b 0xd9a170c0b105c1 0x2eec2a84bdb8492) (w 0x61e0c383cc97bb 0x233a1e6c43d0be9 0x1345e24bc19782 0x2f7e5e38ae0978b))) (q (q (w 0x293a5f0c6a10ebd 0x2f8e34786890ebe 0x2f9650d845b1415 0x14fa563c2d1158d) (w 0x2acc0b94be781fe 0x2fae388834497d3 0xd125f6c52f17cd 0x1e440004bef864a)) (q (w 0x65c0478ba08f23 0x157a5f8c1bf032a 0xacc3044bf38b7a 0x2fde126836a97eb) (w 0x2fe64dc81211251 0xd9c36386bf04a5 0x104c1e08bfb8ed2 0x2ff458083fa97fb)))) (q (q (q (w 0x95c0b1813115c2 0x7943a9832113f2 0xdc44e9837b1376 0xd1255ac371156a) (w 0x29741de83fb056a 0xdc455a816702d6 0x1d4c1bd89bb0642 0x2b5255ac9d303ca)) (q (w 0x4c45dc4ad58832 0x94c28d86229773 0x87415c80450112 0xa7407f834902ea) (w 0x29741b584190826 0xdc412b8ab51772 0xdec4dd83211496 0xfea55ac1e913a6))) (q (q (w 0xac41848bfd852a 0x2b1c559834897ff 0x2ffc5dc8a5d0826 0xcb41b88257156a) (w 0x1d4c1bd89bb1496 0x2ad64e981e503d2 0xd125dcc77913a5 0x2ee45284c018442)) (q (w 0x2f7a55acab51773 0xcb45f4832113f2 0xdec4dd8371156a 0xb6c1b34ab593a6) (w 0x2f7e3a384190ed2 0xc8452e82d706d5 0xfac5ef829c9807 0xdc4603c3f1180b))))) (q (q (q (q (w 0xdec4dd83211496 0x302655a8a5513a6 0x29743af84130f69 0xd040b1874717be) (w 0x292c1b88c090686 0x274c1bd89bb0642 0x2fa23dacab514aa 0xdc43da8bc715c2)) (q (w 0x26ec19089f9065a 0x1baa3dac9d306f6 0x178c3b549f98d22 0x30141fd84130782) (w 0x269419089cf1602 0xd0c1b883950706 0xdc41c189a50642 0x17a430c4ab5872a))) (q (q (w 0x2b840f28ab49603 0x26944e0813114f2 0x2f1c3da83950706 0xc844e0837115c2) (w 0x1ed41ca8383134a 0x2ad659f834494f3 0x297456a832101fe 0x16f42ad4ae1939e)) (q (w 0x26941b88ae0967f 0x29e43da83950706 0x14001814e8f6b 0xdc439b87b4829f) (w 0xbdc17a88ba8f6b 0x274c1c189a494f3 0xe541bd89ba95c3 0x20544094ae195c2)))) (q (q (q (w 0x2f7e56a8a5c9027 0x116c5f4c5e90c35 0x1ed45e04c058e52 0x301e1908c069783) (w 0x302645f82f914a5 0x302e28d865d0945 0x283242dc85b0f59 0x2c0a44c0d8ad6)) (q (w 0x2ddc2444149829a 0x2e6c472414d90be 0x2f041c987b5072a 0x217e02683668f6b) (w 0xdc40fc81fd1795 0x1cdc4b24b778f6a 0xdc45bb88c70732 0xe544c543998f6a))) (q (q (w 0x18a23dac38f0732 0xe1c4e94b778bd6 0xe663da83991342 0x27423dac45b0a95) (w 0x303e4558bc185f2 0x1ef21cccb9b0731 0x11bc60547bd902a 0x26f41f088f29817)) (q (w 0x1dac3638b229823 0xf844804c138eda 0xf8447c4c159486 0x1dfc5294c17941e) (w 0x4b454e4c198eea 0x2a446094c1b8642 0x1822548c6bf16ea 0x10543b54c1d8e12)))))) (q (q (q (q (q (w 0x89260fcb23053a 0x2ea014c029056e 0x7e401440bb8092 0x9460fd82508053) (w 0x11f215bc1fd0655 0x1a2c369432b886e 0x11ee21b847a88fb 0x11e22f6c43b0bd9)) (q (w 0x10d422a4479886e 0x93e0fd824e88ab 0x94a12ac1fb04a9 0x1a24358425383f6) (w 0x1ace34486b28d63 0x1ada35ac6890d69 0x7e411246b78d12 0x88e0fc8222844b))) (q (q (w 0x2da2113c1f9044d 0xe7460d46d38eb6 0x2b1e0fc8ac68eb7 0x1a7234fc6810d3d) (w 0x7cc11c469d8d02 0x8ee0f9823a8473 0x1182222c42d0889 0x10bc2314461885e)) (q (w 0x1af634186bc88c7 0x842221c42d0885 0x1c6c546421183e2 0x2cf61cf8b3c951b) (w 0x295a5b4c6391809 0xe1c5884a578e52 0x2c563908b149623 0x2d4a596c5711659)))) (q (q (q (w 0xa4458b4b538242 0x1fc639087f0962f 0x2bba5d9c2991765 0x1c742fc4aef870e) (w 0x28600780a08bf3 0x23c7c78f0001 0x1e7401f40018f12 0x33e3d180ce807f)) (q (w 0xa2a3c4c7d50515 0x1f6c145479d8fae 0xab63f082ac8517 0xeea3d1c7fd0775) (w 0x20041dd47d58ffe 0x1f5e41784aa8777 0x12aa3edc8310955 0x20e426244ab906e))) (q (q (w 0x15ee421857a898b 0x1a1a383c87b0e0d 0x226c3db4687911e 0x33e44d80ce8f6f) (w 0xab23d1c89b0f45 0x22543ea42ad912a 0x131644a84c48fab 0xfa2bdc8950af5)) (q (w 0x213c3d6403f90ee 0x1eee42787ba8f5b 0x1e221ddc8150775 0x222c3eb47899116) (w 0x644680008faf 0x1f6a3cec88d0f39 0x21f43df47db911a 0x1f0e43e87c28f7f))))) (q (q (q (q (w 0xa2a3f0c87d1031 0x211c3d0428b90e2 0x1ec642387b08f43 0x1e3a3fec8471035) (w 0x201c3e3478f908e 0x1ffe4f880148f8f 0x52259c4b30029 0x10d400a44398872)) (q (w 0x200649f8014886b 0x52403c9ef0029 0x10dc00a442b8856 0x10ee21d8014886f) (w 0x52257c4af0029 0x25cc00a44b98972 0x20664f28014902b 0x5240dc9d90029))) (q (q (w 0x27f400a482f9382 0x20de4fa80149063 0x5241cc9dd0029 0x27a400a48439352) (w 0x213e4698014908f 0x52438c9e10029 0x22bc00a4877931e 0x5647b801490f7)) (q (w 0x12f2009c0130979 0x2425e487d9286 0x3e00784bc8013 0x1ffa25ec95d10f9) (w 0x7fc2f647ff92ba 0x20060f788008bdb 0x10aa403c95b100d 0x7fc21d442b9282)))) (q (q (q (w 0x205649888148877 0x206a40cc9531031 0x24f4417481b928e 0x20c64b48830905f) (w 0x20e241bc961106d 0x24e442148399296 0x211e4ab88469087 0x21c2427c8c7109d)) (q (w 0x24d443b4871929e 0x21ee451887a90ef 0x2bba00ac8ed0029 0xc050487d8e42) (w 0x222e1048b8e8143 0x29d4446caad0851 0x2b14198488f880e 0xf7448448958412))) (q (q (w 0xc6457d489b87b6 0x112c25248a38636 0x892457c51b0cd2 0x234e1a28ab5004a) (w 0x1c8456488551129 0x3c0098aca912b 0x17ca47bca4b0012 0x113c252493f90aa)) (q (w 0x2b2a4a0c6690a36 0xd524a1c131024e 0xfea4b9c4070242 0xd1430283230d4a) (w 0x19ac10d8beb0692 0x1a8c28a86e4931f 0x16dc2e0800e9353 0x2ad41fd83429383)))))))) (q (q (q (q (q (q (q (w 0x2fba4ecc70d0e9e 0x2b541b449dd8436 0x279621e853e93c3 0x27a628d86770945) (w 0x1a0415384c11069 0x26624f7c5f30bea 0x1b9a4f8c99108b6 0x107a4fac65f0d7e)) (q (w 0x1d1c57b876b05ba 0x1dd41c589a293fb 0x11743c54aad8e62 0x2b162a7854d0a56) (w 0x10fc04884fd0989 0x8641a244c58d32 0x28e25c7c32115df 0x26aa5f7c7170e32))) (q (q (w 0x283a602c91b080e 0x69260dca390c92 0x69405481a317aa 0xf6c1b9888e8153) (w 0xc5c5c38a74911f 0x20525eac40706e6 0x18aa610c131024e 0x309635f8c23848a)) (q (w 0xd02613c10b0ab9 0x2ecc1918c29805a 0x30ae40b84429767 0x2bea246c4ff0919) (w 0x1daa27fc22d0466 0x2ecc1a14c2d8e8e 0x43c3c54bb38646 0x30c60718160985f)))) (q (q (q (w 0x1c52619c2311601 0xc8c0c345578aae 0x57c1a7825e830f 0x1ae42d38766986b) (w 0x7cc0f8825a986f 0x14dc09c80d89873 0x6160778185064a 0x30d63e987af1869)) (q (w 0x30ee087831f06a9 0x28da61ec7871109 0x30b261fc64f0c8e 0x171c47b4c418ba2) (w 0x2d5461684ef1887 0x311e3828354988b 0x43e08780dd02b5 0x17a4624c2310c35))) (q (q (w 0x3136234849c9897 0x311655384d11889 0x23da627c46514c9 0x314655384d10b16) (w 0x274a629c0dd0f1d 0x315e3be8c558f06 0x240078013105d 0x316e117835698b3)) (q (w 0x7c40fb85f312a1 0x46608c8c2e98bb 0x2452617c06b02bd 0x1a4c2f84c5f8282) (w 0x103c145880498c3 0x36c29f4805876a 0x4e409f8aca98c7 0x319e3bb8a5498cb))))) (q (q (q (q (w 0x30b2634c6a9154d 0x1e243f14c6b8836 0x11ac2ac42fd85fa 0x1a7e153869e8fc7) (w 0x31b622187911039 0xb82637c42d0042 0x1afc57b42e1882e 0x31ce0a08ae498e3)) (q (w 0x186a63ac6850be5 0xb0c1a94c778e06 0x31ee2e8891498f3 0x2c0201ec03d0c35) (w 0x221263ec2c50582 0x17a439885f310b2 0xf2442c7190e46 0x1ebc444403b8076))) (q (q (w 0x31fe398815f007b 0x24b2640c6bf16a9 0x1afc3764c838ba2 0x321e2f485f0990b) (w 0x21aa644c06b04b9 0x1a7e340869f0fbe 0x24b2435c46b0c51 0x1c8c5f44c8b8836)) (q (w 0x3236035848a97d3 0x122a63ac68118e9 0xc421a4c8f89f2 0x324e00f825c9923) (w 0x24009800f1031 0x82c02f8260992b 0x32660838830992f 0x1eac64dc78704bd)))) (q (q (q (w 0x5843e78260993b 0x328635f862e993f 0x3162648c1f91921 0x1dcc4ea4c59939e) (w 0x4541ab4ca38f02 0x14fc26685a4994b 0x32a632e8ca0994f 0x1734655c6c515ed)) (q (w 0x16742c58c59195b 0x1e0465189d1195f 0xfc46344cb198ae 0x2ece5d9829c9967) (w 0x271265ac013086d 0x2bfa658ccb10f02 0xbac3ee4cb78d8e 0x3c41c4cb985ca))) (q (q (w 0x32ee50c80130012 0x32c465ec77b13a5 0x32cc56a876a997f 0x32dc6224cc18e8e) (w 0x25946598ad516aa 0x2eca622ca551496 0x13243754bb395fe 0x173416888f70d4e)) (q (w 0x1b1c57b87690b8e 0x25943a38cb31766 0x31141d88a551496 0x287412b8151197e) (w 0x2ece62b8cb114a2 0x97a622c72b1865 0x8c46198c5796f2 0x11042444cb18e56)))))) (q (q (q (q (q (w 0x17d459d825c996f 0x23da65fc5e90462 0x8c412e4cc38b3a 0x30cc26e861a998b) (w 0x8c439585e90c76 0xc7c2068afa89bb 0x4546528351063a 0x96c15385f2998f)) (q (w 0x329466386f5040a 0x21843fd87d310aa 0x8145924cc790ce 0x97418e840d0d7a) (w 0x1e1c65283511866 0x1e943d58a6b15ae 0x1036118872b022a 0x23da3f1c52f0fc5))) (q (q (w 0x2592c5070a26 0xe7c39b4c3382fa 0x14fc26684549993 0x333600280f31997) (w 0xa7457f874b0ebd 0x31418283010dc6 0x2d7439980b30a1e 0x14fc015877b141e)) (q (w 0x33340a2881b020e 0x14bc2ad8559009e 0x307a5aeca09128e 0x32cc6168af705ba) (w 0x2ecc0a88b5c999f 0x33460358bad00aa 0x1eb440f810f0001 0x186c26e87f908c2)))) (q (q (q (w 0x1cac1188cc706a2 0x18cc32d8a050bd2 0x283c2d08733164e 0x16c02f82570ef6) (w 0x1ac4eb8a07128a 0x95c5b78c05022a 0x33442e8806b1356 0x270c5018bb31992)) (q (w 0x30cc0d1410f80d6 0x1fe423087bb103e 0x331c1a8861b09ba 0x28142f4872b0462) (w 0x1ccc59386330cb6 0x30143bd8a0f0b42 0x16c02f825716de 0x26ac4eb8a07128a))) (q (q (w 0x2d742d385d100d6 0x270c08781531992 0x1540358bad1406 0x26aa087cbb302a2) (w 0x216c0b041539992 0x2ca459e822488c3 0x1aa43af481f873e 0x51242dc29d15fe)) (q (w 0x2c9e2ad8559009e 0x54459ec52f199a 0x12225b7cbb31992 0x20a429f8c33887a) (w 0x57c21b87ab020e 0x1564085813f08ae 0x331e2978ccd0ab6 0x26c449c864d16de))))) (q (q (q (q (w 0x2ecc08781531992 0x2dbe3bd89bc82a7 0x14fc19e87150e8e 0x334e004845499a3) (w 0x17b46688cd5899a 0x173439b87330cb6 0x269429789b70b8e 0x335666a853e99a3)) (q (w 0x2ecc0a98cc919a1 0x28144ab8cc682a7 0x1db41ff83510462 0x18cc32d847b0d8a) (w 0x2cf409f85590e66 0x1e9453581510696 0x14bc2ad810b02be 0x335e384862a99a3))) (q (q (w 0x336632d86bf0ece 0x336e3b387090c51 0x196c66c86bf15d6 0x33763fd886699b3) (w 0x337e0af8a6d06a1 0x54c0878cd11765 0x1e363c687c899a3 0x97c578caf10851)) (q (w 0x338e08a8cde99c3 0x14fc06d84251725 0x1a245534b938a5e 0x167423d800f19cb) (w 0x1ccc641833f0cb6 0x15f43bd84e90e6e 0x454297853f0aba 0x10f45c98cdf0216)))) (q (q (q (w 0x2e4e3198732867f 0x1744602433f867e 0x57c22b8c269907 0x1f4441687ad1562) (w 0x1934297825f186a 0x309e1a584251906 0x332a61ac5d11235 0x20b43d7816101b6)) (q (w 0x11ec0018c351562 0x157432d845709d2 0x42c08a852f0e66 0x2ecc19f8c2719be) (w 0x2ac62e88920867f 0x4545584c27880e 0xcfe19f8c2719be 0x2814558c65b0e65))) (q (q (w 0x339e3bd8a0e984f 0x17b43a38ae719a9 0x28f452185c70b9a 0x14bc39b87330cb6) (w 0x2ecc19f82310ef6 0x2b5c26e840c867f 0x57c32d87a51396 0x1b5463d81150e66)) (q (w 0x270c32689cd1276 0x43c5d9833f1392 0x338a0a9ccd102a6 0x173c62c433f880e) (w 0x315c30d440d8b92 0x18ec2f4872b0462 0x22c417a8c2715cf 0x41c29f802716ba))))))) (q (q (q (q (q (q (w 0x2cf409f84571036 0x3334501855b0ab2 0x2d7666489ab0a5e 0x1fe462bc7ad02b1) (w 0x33541a880db18f7 0x171c2e681150462 0x28246418c35184e 0x33245ae89ab0a5e)) (q (w 0x43c0a985711386 0x24a2087cbb302a2 0x20a45968961198e 0x115c085815f0f56) (w 0x54e29785590ab6 0x57a596c6511661 0x2cc612f87cf8f9e 0x26925aec7831415))) (q (q (w 0x2d744e14c359992 0x1e0c66489b896bb 0x43c5d98c83986a 0x33460358b5c998f) (w 0x54459e819d02a5 0x2d74668834b165a 0x3a0a9c10f198e 0x335408388370b3a)) (q (w 0x1dec52985c70b9a 0x2744523852f199a 0x316259ec153021e 0x27542e385cd0b3a) (w 0x54c59e87830eee 0x2cf6275876e82a7 0x43c0a9857116b9 0x54e3478766821f)))) (q (q (q (w 0x331e0fe81f90681 0x1db20a9c68b02a5 0x13840614cd18d9a 0x156404980270166) (w 0x1634206845518b2 0x14bc082853f099a 0x6ec5a689151156 0x43c0ec81c703b6)) (q (w 0x11942368cb4821f 0x32d63958c48881b 0x338e1a380290335 0x20da674c00f0869) (w 0x33ae5238013001e 0x128a676c52f14fd 0x163425e4cef80de 0x93a678c015086e))) (q (q (w 0xb6e316862905b6 0x2f022f6c68d0bd9 0x3cc29f4bc185ea 0x30a6614834299e7) (w 0x2a9c29f868919d1 0x7f4192833b067a 0x1d1c2ce87150b16 0x1ccc33085ed0e6e)) (q (w 0x123c67984368677 0xcf6676852f08da 0x33a63c1877b14a5 0x275467ac77713a1) (w 0x313c19d8cf799d2 0x1ccc339852f19da 0x33e616e847c8677 0xd4267dc4d1154d))))) (q (q (q (q (w 0xcec5d94cfd8216 0xf3c5e6410f821e 0x26943c189b88677 0x11b40a1855e979b) (w 0x340629b843899ff 0x1da2681c6c5163d 0x1dec50f4d058d8e 0x34263c18a1a9a0f)) (q (w 0x1da2685c7331765 0x2712686c6c7083a 0x207a687c10f1a0e 0x1da240fc39f180e) (w 0x2bfc20a8aa70dba 0xcfc48e8d0d10b6 0x32cc40f89ad0462 0x196c50a8d0f0e8e))) (q (q (w 0x76c4a58a1904ae 0x27fc685806b0ae2 0x34245d9810f138a 0xd0a687c10f138a) (w 0x2d12688c1051666 0x301c40f875f0572 0x342240fc39f0e8e 0x1c4c1a34d138ce6)) (q (w 0x345e29e83469a2b 0x27146878d131a15 0x2472087c10f1766 0xcf42ac4bb3822a) (w 0x1a642f8433d8a5e 0xd52685c71d087e 0x185a687c115080e 0x8d41a94d138d7a)))) (q (q (q (w 0x185a68cc72b080a 0x1af226cc4d909aa 0x171c2ac4d1b90da 0x309632f8c249a3b) (w 0x347e08a840706a1 0x34863148aeb0c55 0x1884691c4eb08f5 0x34400484369a4b)) (q (w 0x13c29f85910b0a 0x34a606b818e9a4f 0x179a695c0fd02f1 0x34be2e18d2d8a0a) (w 0x2612698c4e90655 0xce40b94d338e6e 0x30046108a5c9a6b 0x188a69bc321170a))) (q (q (w 0x260c2f285910d6e 0xd9c09882530ef2 0x2ffc14a8d3714ba 0x2ad45c2834307f6) (w 0x1d144b583390642 0x25bc0f483710716 0x34cc2c9898703ca 0x234c0bc462386e2)) (q (w 0x25ac190896b0672 0x30046108d3497ff 0x30864b5832101ee 0x2ffc61083391a6d) (w 0xdc41c5874512d6 0x2f9a19cc6230b26 0x188e5e380270e26 0xce61b883391a65)))))) (q (q (q (q (q (w 0x1bba3a2cd250ecd 0xce44b74bc78d46 0x1c041a6861a8673 0x299c56b854b0a9a) (w 0xdac0228174869b 0x308609a855a97ff 0x5e2699c4c3032d 0x1cc21c4d3580ee)) (q (w 0x156c274847a9a6f 0x25ba69cc5370aba 0xce469dc9790f02 0xce61b88737130a) (w 0x34f60b9804302f1 0x295a69fcab50449 0x87c3024a579776 0x17ac3024bbb8d4a))) (q (q (w 0x350e3bd89869a83 0x217e190885f1691 0x1baa5a4cb9b1309 0x116c2a64d4589ee) (w 0x352602682529a8f 0x34826a5c22906d9 0x185a6a6c6570bd6 0x31826a7c54d152a)) (q (w 0x186a630c5e90e3a 0x2b5c5ce4d51952a 0xb543b64b9d94ce 0x354e167825285ab) (w 0x23244b783971691 0x40460043398672 0x35560a18baa9693 0x355e2f486350be5)))) (q (q (q (w 0xd4a6acc51b0bcd 0x15426adc1f303ea 0x17ac38a4d5d823a 0x35863398d249abf) (w 0x358e33c866308f5 0xd241a183251921 0x359e072815a9acb 0x35a61be81db02b5)) (q (w 0x18a26b5c6c70ed9 0x35be3658d6d88ce 0x35c61d3821b0691 0x26fa6b9c6bf0ecd) (w 0x1e044ef4d758f02 0x14bc53b4d77937e 0x35ee2c989fa9af3 0x1b146bec5c10ed9))) (q (q (w 0x4c004842a9aff 0x179c27381b68857 0x360e3508aa69b03 0x18c26c2c2b90445) (w 0x10bc6244d878d96 0x112c29f4c498866 0x362e2e2876c9b13 0x363636285d30ed9)) (q (w 0x27ec6c7c775137d 0xeb454d4d918b26 0x2e2e5c5885c9537 0x21726c9c7471a19) (w 0x13a42ae4d958f32 0x164c4ef4d978ab6 0x366e1d583429b33 0xcca6cec6730e65))))) (q (q (q (q (w 0x14fa6cfc8790fce 0x36541984da1899a 0x36962388a649b47 0x369e39586451891) (w 0x1cca6d4c6b90c2d 0x1ccc4fb4dab8cae 0x36be1d787369b5b 0x1cda6d8c82b0911)) (q (w 0x78c2f34db38752 0x347c29089171b6b 0x219c17a87fb115a 0x31241188ae70cf6) (w 0x95c319842f0c1a 0x1562456c9e30702 0x13c2ad4c498a5e 0x11cc2af4db78ab2))) (q (q (w 0x36da6ddc13f1b73 0x14d40074dbd8a5e 0x131c2ae855f09c6 0x131e022804d0946) (w 0x57a6dfc783137d 0x33e43b54dc180ce 0xeb439b4dc38ece 0x1c7c1b983329b8b)) (q (w 0x9440294dc7862e 0x3726329873084a3 0x27da6e5c6c50ed9 0x11bc2504dcd9aea) (w 0x37463858db69b9f 0x2cfa6e9c3170665 0x14dc06c4dd58a5e 0x375e09480eb064a)))) (q (q (q (w 0x37661c1864b0e61 0x10aa6edc52f1549 0x1c9c6ec442b801e 0x10ae4f6842a9bb3) (w 0x36e24f6c2d10dd5 0x14cc6c44db98266 0x138c272876c9bbb 0x37862978ba89bbf)) (q (w 0x2142514de388e2 0x379e1d587369bcb 0x196c4eb8da713cd 0x1de46bd4de98ce6) (w 0x36446d64d7b937e 0x36d62e28db49b5b 0x10ae2db85c10855 0x199c456806b13ad))) (q (q (w 0x26fc399872b0ce6 0xea41d5897111a2 0x369c56c8b14915b 0x19d44eb89e312e2) (w 0x26346d686730cce 0x10cc216842b115a 0x35ec4f98ab113ce 0x269c6c889f70b22)) (q (w 0x10ae6c889f70e6e 0x36da456c2bb0d69 0x19d439949e78a6a 0x364633187389af7) (w 0x369e2158dbf13bd 0xcc26d6c3dd0661 0x131c3164dbf9592 0xb6e330846b05b6))))))))) (q (q (q (q (q (q (q (q (w 0x36744f944c78bd6 0x379c4c64deb9b4e 0x37a44308855162a 0x10cc6f589d7134e) (w 0x199c4f1867512e2 0x1ccc2168da713e6 0x353635f8d4c9bdb 0x1ccc319814d1bd1)) (q (w 0x269c216842f00d6 0x23442b88da713e6 0x277c6f589d71bda 0x35ec4b8414d8856) (w 0x5366d389f3029a 0x126a4d3c5070dd9 0x119428386690896 0x37a636486e69b4f))) (q (q (w 0x127233ec2570cf9 0x4cc2af807309c6 0x37b623d85589bd7 0x313a6f7cddf0dd5) (w 0x10ac6bb4df18a5e 0x34120a6c14d13ee 0x14d42ad442b8e8e 0x35de09a8ae49a0b)) (q (w 0x29ba6f9c70f0c05 0x36143014df58d7e 0x37de3878d858c0e 0x37726fcc51b0949) (w 0x4c45ff4ddd81da 0x37ee16486bc97ff 0x35d66ba873713ed 0x5346ba83a51b99)))) (q (q (q (w 0x37361d287369aeb 0x363c4fb4dfd829a 0x35d46cc4d8f9bfa 0x5d26bacd8f13f6) (w 0x3752017c027005e 0x3ac1a24d8f826a 0x1ae45aa4d998436 0x32ae2e08caa9bfb)) (q (w 0xd0a6ffc41b06dd 0x1ec24e4e018736 0x380e3bc8a5480f7 0x340a702ca5113a6) (w 0xd5a681c4ad0a16 0x10540c34e0794e6 0x156c23b8d00830f 0xbfc1414d018abe))) (q (q (w 0x11c1954e098482 0x382e24d84a509d6 0xad4706c0310445 0xb2411c4e0f8c06) (w 0xd12708c6170c36 0x384e190839f020a 0xd5257ac1db15e9 0x213a37ac6f50de2)) (q (w 0x2384004800f0026 0x14cc07987929c2b 0x38661e2818c9c2f 0x386e2828511001d) (w 0x1cc270ecad516a9 0xd5270fc3910e36 0x4743968e2194e6 0x267a711ca6714d6))))) (q (q (q (q (w 0x258457f83ed16b2 0x16844824b59948e 0x33aa713c0e51c4b 0x359a675ca470012) (w 0x228c1994d67837a 0x347629a8d1c9147 0x30b4714ce190361 0x157a715c4b50ba6)) (q (w 0x316c1084e2d826a 0x1f643c787bf0246 0x13cc23e47bf8fba 0x2de461c42df85be) (w 0x257c22d82f70c36 0x18cc32b866712aa 0x36b2279c1f703e6 0x316e38f81f103ea))) (q (q (w 0xf60ad803d0e61 0x116c5b48a950a99 0x36b63bd894c952b 0x298e035845b14c5) (w 0x186a717c77912bd 0x7dc0f9872908b6 0x38ce34985f29c63 0x1a4c61c8b3b18b9)) (q (w 0x254417b83990e3a 0x18cc3318657125e 0x38d60838aee9677 0x258c71bc7751275) (w 0x38b62de8e2c9c73 0x2e3a71dc7811275 0x31725c7c39b01f6 0xa0271ec8550d22)))) (q (q (q (w 0x38d271fc2190046 0x1db2720c39b0642 0x9245de4e438b4e 0x14840f480c8977b) (w 0x391e03281609c8b 0x270400980091001 0x33042cb85870b82 0x1dfc4a6896712be)) (q (w 0x25640f787810eea 0x7be49d8cc912c6 0x39264a2867312bd 0xd5a725c7130689) (w 0xffc6fe4e4d823a 0x18626fecd5b0c32 0x19cc4aa895f0db2 0x30e403589450cc2))) (q (q (w 0x1fdc3c3886304ba 0x7cc1c0811d06ae 0x24bc0fb81f103ea 0x1cb439986331b66) (w 0x2512727c1ef126e 0x196c33989551c62 0x393c6f388c49c63 0x39463c1895e9c9f)) (q (w 0x231449d810f0cce 0x393c39b83710756 0x25346d9892f0e66 0x14bc6c44e538b26) (w 0x242c1ff8c409cab 0x7d40f98ca51ab6 0x164c71d894c994b 0x394e7298e3b92c6)))))) (q (q (q (q (q (w 0xd5c08e8ca51291 0x24ea652c1f503e6 0x395e72989670ef6 0x24ec59dcb3b12bd) (w 0x395c4a687330cb6 0x7bc49b872b12aa 0x2cea72bce5312ce 0x394c4b387330cb6)) (q (w 0x115c5f94b3b9276 0x2b5c1ab861b0216 0x7dc0fa81f314d6 0x1ac17b8e489cb3) (w 0x39643e4825d1872 0x2cec4aa87330c66 0x7bc49b81f103e6 0xea449783711cae))) (q (q (w 0x7be1d588c51276 0x36b259dc6b91c85 0x394c4b3893b03de 0x36b633a873483df) (w 0x25220f7c1ef0e6d 0x1f2a0f7c1ef1c9e 0x1ddc4a6493f927e 0x39263ba89629c87)) (q (w 0x7be729896703de 0x24ea727c1cd02c1 0xe2c49d41ef83de 0x7bc4998b9b12c6) (w 0x18ac27584789ca7 0x394c62d893a9caf 0x394e0f789331592 0x254462e869312bd)))) (q (q (q (w 0x1c7c319866f0cea 0x316a62ec1ef1266 0x39660f789330712 0x32260f881f31911) (w 0x257a4d3c6c5134d 0x19444a889551a9a 0x32244a24d4d8c8a 0x257c39986330ce6)) (q (w 0x258c1d1892f0ef2 0x394c3e5893b0eea 0x393449b4e5b86e2 0x1fd40fa81f31cb6) (w 0x1db272dc3711ca6 0x2b742e287330dc2 0x1dd44a6895f12c6 0x38c2370c77b0ef2))) (q (q (w 0x24ea718c7330c66 0xffc72d88c50dc2 0xd5c090890b1ab6 0xdc472987f5126e) (w 0x2b72370c1f503e6 0xe9471c4e538a36 0x1b8672d88c50dc2 0x1cda71cc4cb0c05)) (q (w 0x1b8671b89630dc2 0x3932718ce3112bd 0x24cc0fa81f306ee 0x1afc6904e3783de) (w 0x396e1bc87309c9b 0x251272ec3a30e71 0x168447544f389e6 0x397a730c3db1cbf))))) (q (q (q (q (w 0x1eb40b08e5f81ca 0x259c03581ef1266 0x2dac6a64e638dc2 0x7cc73187d11912) (w 0x1f4603581ef1266 0x13ce399866d09e5 0x1f444a286731ca1 0x2314399856703b6)) (q (w 0x164c4a647d19b9a 0x1b844b387d1129b 0x353672f83348fa3 0x1c845b488670f32) (w 0x198c4a2895112aa 0x7d40f986790cde 0x259c0f7893303e2 0x24ea728c7330dc2))) (q (q (w 0x2314728892f0fa2 0x23123e8cb9b1b9a 0x2e6c7288e5f9b8a 0xcc4210893a9ca3) (w 0x1f4c3cc8d5b1872 0x24cc0f881f50ff6 0x24dc5cd863303de 0x394449787330fa2)) (q (w 0x24ec43e8e308843 0x7cc385875f079e 0x259c728892f03ea 0x17cc34888670dc2) (w 0x7c40fb842110ba 0x24cc39087330c66 0x5b47154d5b83de 0x7cc1ab810b0e6e)))) (q (q (q (w 0x48448580b503ea 0x1f9c0078a6b06ae 0x16742c583351002 0x14fc06d80fd01da) (w 0x17d421e8d5b0b42 0x7d40f9842110ba 0x2e6c0fb81f112b2 0x1b844b387d1126e)) (q (w 0x24cc39087330c66 0x2b246a6442183de 0x10844628e370fea 0x24cc0f881f50e42) (w 0x1f4449b8b9b03de 0x24ea210c6e112ce 0x24bc210895109e6 0x24ca210cb9b1ca2))) (q (q (w 0x2532279c1ef1cc2 0x258c37089670f02 0x2a9a210c93b0842 0xf3c4b387cb1c7a) (w 0x24bc43e87791622 0x18cc32b866312a2 0x7bc49981f503e6 0x2e8c4af893b0de2)) (q (w 0x1ca44aa872512c6 0x1c944b187350842 0x1de449d46e18842 0x21f46d589508fa3) (w 0x7bc49981f503e6 0xe8c497872912aa 0x24ec39689370dc2 0x13cc210872512c6))))))) (q (q (q (q (q (q (w 0x1b8649d87d112ce 0x25543708ab112bd 0x108439289630e52 0x1b8632d8e4c8843) (w 0xe9430d872b126d 0x32242fa88c50906 0x2b5c3c3885904ba 0x7c40f987e70fda)) (q (w 0x7bc499872103ee 0xcc473089668fa3 0x255439087d118b6 0x19cc32d8951128a) (w 0x1cdc39986330cce 0x24cc0f881f5070e 0x35ec49747d183de 0x10f463147d18fa2))) (q (q (w 0x1f463e8893a9003 0x16842ca8e4312cd 0x7bc49980e511d6 0xcba485c7d112be) (w 0x259c0f8890b09e6 0x7bc499838d1cb2 0xbdc49d490b9276 0xe3461c87d112be)) (q (w 0x1fb43c381ef1266 0xd845d2490b9216 0x25546ed846b098e 0x18fc39c8951128a) (w 0x242c31986470ca2 0x10844a4895904ae 0x3172210c7d112be 0x36fa263ce591b2a)))) (q (q (q (w 0x259c65287f509e6 0x24ec49b872b098e 0x7d439b83710746 0x1c84331895503e2) (w 0x24bc399866f12a2 0x10860f789330842 0x373446244c79cbe 0x37f449b44218842)) (q (w 0xcc421089550de2 0x29ac56b87ed0cae 0x21f43e4878712a2 0xe1c17b83db1872) (w 0x23ac263892f1276 0x7c40fa81f30b42 0x257c0f7893303ee 0x38ba0f7c6330fa2))) (q (q (w 0x24ec0f789670fa2 0x7c671d81ef8e66 0x7ce0f485210bcd 0x39220f8c1f112cd) (w 0x7be49d81f103de 0x23420f8c79b0fcd 0xe7c42f41f59aea 0x108631b8be883ef)) (q (w 0x3762263c37d1a3d 0x14bc6cb44f38e32 0x1e6e32f8e088de3 0x25ca3e8c3a71b31) (w 0x704447485f8e5a 0x223e3a389d890fb 0x343a442c6371109 0x2c69c48c586fa))))) (q (q (q (q (w 0x23ae3968d5c91a3 0x2e72485c4b71a05 0x1c84445492f8e52 0x24ce31d8cbe9117) (w 0x381a1a6c72b0699 0xc04649378e5a 0xa34189408b8116 0xe5419c408d8622)) (q (w 0xc4e19287d08623 0x33323e8c63b1889 0x1c842fa493b8a66 0x314a4a2c5e90412) (w 0x23524a4c1ef01c6 0x26924a6cbad15f2 0xec57d495198be 0xcc416183b5019a))) (q (q (w 0x2c1c1ab825b066a 0xc5c3fd87d30f32 0xb0e0f782310e56 0xb0c12d82a30661) (w 0x8c418b87d30f32 0xb2c3c6825a8587 0x8c4395863b18fa 0x3343c743b58fa2)) (q (w 0x17d41ab80210076 0x2b2442a8a6b066a 0xc5c39087cb0f92 0x1cac2f4834b029a) (w 0x7bc118863b0412 0xb0c00c8334819b 0xd2c0a683170f32 0x120c26084428587)))) (q (q (q (w 0x21742fa85f30036 0x1ff4066825d0586 0x18ec30d87210fba 0xed42f4872b0462) (w 0x1f443418209062e 0x14b438340cd83de 0x1f8422143b58e86 0x31b2296c4c11066)) (q (w 0xa9c066852d076a 0x17d42f984830982 0x53439082c310ba 0x1f4434184dd0696) (w 0x186c12e803704b6 0x17a439582310c76 0x1a5c35e43b583de 0x7bc43786830fb2))) (q (q (w 0x14b610783348907 0x1c1e119805b04b9 0x169c2d68ccf1229 0x1c523a1c9cf127a) (w 0x164c4e3478d8bda 0x1cdc4678371021e 0x47461a47e19bce 0x271c5a687430df2)) (q (w 0x1f8422d85a10b26 0x1ac32d89cb0cce 0x19d44b786731386 0x233c2b588cf1736) (w 0x25bc4e187e11bce 0x1ccc33a86670ce6 0x29ac53389368e87 0x14ac08885508fc3)))))) (q (q (q (q (q (w 0x1ff6394845b0ad6 0x17d2419c6751cb9 0x24de39083351b2a 0xc601885ff08a9) (w 0x17fe39287291481 0x17a44aac45b0c2d 0x257e08e815c92b3 0x1c524b1ca331929)) (q (w 0x16f40f949678e8e 0x1ca422d855092e7 0x2da466e835693b3 0xc7c1ab4af98e5a) (w 0x3ec69a4afb823e 0x13cc3f0887e973b 0x2e961c1856d023a 0x2fa607f8d3f1795))) (q (q (w 0x30d63b9877d14a5 0x30e639287271359 0x30e44dd872d1439 0x177c41d854c9873) (w 0x222e42a888a9077 0x24ea622c3211c01 0x20d24eec0f313ba 0x17d42f984c10d2e)) (q (w 0x4841a84c5383de 0x1ee226807a98b7 0x317608b85af0a9d 0x22231c82108c5) (w 0x57a410c5170a1a 0x29a62fc117038a 0x7bc5d040a783de 0x2fc60f78bf09743)))) (q (q (q (w 0x27ba27fc1ef09fd 0x7bc3c249ef83de 0x60f780008f0b 0x1e2a3c8c1ef0f21) (w 0x7bc3c7478b83de 0x1f760f787dc8f1f 0x1f7a054c1ef0151 0x7bc3ec47df83de)) (q (w 0x1e260f787888fb3 0xa2a3cec1ef0f39 0x7bc562428b83de 0x20d60f78834958b) (w 0xbf2631c1ef1971 0x7bc63742fd83de 0x1a7e0f7869e98db 0x462402c1ef1009))) (q (q (w 0x7bc451411983de 0x7be0f787be9147 0x1f723dfc3870671 0x1e2c4374c6f8f1e) (w 0x322607e843698fb 0x376c23583610c5d 0x284c1048976992b 0x198464a8bbe994b)) (q (w 0xae415786e88cc3 0x1e7e3c2879e977f 0x846108878f0f81 0x8e63ec87c30471) (w 0x4c004800f10e1 0x144c37247c1944e 0x1e4425547c38d4e 0x32e61c78dc8992b))))) (q (q (q (q (w 0x186265fc58b1c29 0x333656b83570e06 0x340e29b813b0ab5 0x396a687c2090669) (w 0x132424e4d1f8e4e 0x111e2238da10046 0x17c2595c1fb1655 0xe746014b399672)) (q (w 0xccc00f82109807 0xa541fb42118662 0xe6c5944d35851a 0x3ec1ce8c009a73) (w 0x1dfc3b889d49a7f 0x2f5e1148bd69a9b 0xd526adc381021d 0xc5c3968377023a))) (q (q (w 0x1a2c28d86e49abb 0x8a43184d758d12 0x36fe32a862a9b33 0x18a26e4c20904c1) (w 0x1a34345862b00a2 0x1cc461e825e9bb3 0x5dc0688178987b 0x38061188b069bfb)) (q (w 0x381e118811506a1 0x1ffa704c5bd02a5 0x38ae6fe81770266 0x38be6de852f1bd9) (w 0x2e92718c70312a9 0x3f47154ba58462 0x35241b44e2b82f2 0x2e2c2f94d4986ce)))) (q (q (q (w 0x38de3d68d669717 0x1ffa71dc45b0909 0x93c28e813b00f6 0x199432e804d061a) (w 0x376c235886b0c62 0x15cc5048cbb144e 0x1a2c14885750ada 0x12ec25b84b1052e)) (q (w 0x2bb4130430d8d1a 0x98457683308963 0x12ee3908209062e 0x2d3a231c79108c5) (w 0x1ffe318836f08ae 0x23aa435c2091339 0x289a5a7c3570e0a 0x38343014d759aea))) (q (q (w 0x114c3044ddb8c0a 0x38f61cc83389c1b 0xc2a644cdfd1911 0xa5c148865d0cca) (w 0xc244b9830a8ccb 0x38aa721c2970522 0x197c13b830f03d2 0x28645138e4304f2)) (q (w 0x199450485690ade 0xc3447082970522 0x7a42b78a2684f3 0x38ae2358e2b1412) (w 0x289c0f48c8916fd 0x38ac50c84790aca 0x11e24aec4b712ba 0x12dc2a085651aea)))))))) (q (q (q (q (q (q (q (w 0x164c3ba8a4e96ff 0x11ac504856f144e 0x25741878b7f1432 0xa5c148826904ce) (w 0x18ac18688e1139e 0x1a2c13c86291bb2 0x148437242698d1a 0x28242b78a27061b)) (q (w 0xc3e344868b08d6 0xc2c1878b7f1431 0x376431482690612 0xa5c345829104f2) (w 0x1cea134ca4b0d1a 0x1a2c331862b04ce 0x348213cc2690d1a 0x9a413c830b0cb6))) (q (q (w 0x1a3414b868b0522 0x1a343458d2084d3 0x1a24345830c84f3 0xa5c14883090616) (w 0xc343c08a26861b 0x9e64e782791496 0x289a186c781139d 0x292c187c30d1c12)) (q (w 0xa4418582790cb6 0xe745e5456f852e 0x804104899d0642 0x13c6ff495d84b6) (w 0x18c44ce84790642 0x98449382290412 0x1a2c0358c5f04be 0x2604171868d096e)))) (q (q (q (w 0x1f4c3d786651412 0x286439287311112 0x28cc38c86330ade 0x273c18882690caa) (w 0xc2c13c865b1496 0x2fa2504c2970522 0x2f8a5bfc321073a 0x54a5f1c3cf07ba)) (q (w 0xcc4382854b0b4e 0x23845bf899d17c6 0x11e40018b7f10d6 0x26044e784b708ae) (w 0x21ae4708a191466 0x21ac318822912b9 0x1e645338a0911c2 0x1cc4444887f0fa6))) (q (q (w 0x1a2c2b78a190e4a 0x260413482e30d1a 0x273c18886650c66 0x292c32a8a330e32) (w 0xa4418582790cb6 0x17145134269852e 0x1d9c3c08311883e 0xa6c345868f0ed2)) (q (w 0x196c5258269139e 0xa5c148830b04f2 0x9e63c08a4a84d3 0x15be346868b1845) (w 0x474435cc4711d5 0x21fc53388890ff6 0x292c3bf8a4692bb 0x9a44e786630cbe))))) (q (q (q (q (w 0x1a2c028862b1413 0x1cec5254b7f8d1a 0x28243158267061e 0x11e4134868d0d16) (w 0x18ba187c4b716fe 0x18a225bc68b1412 0x1a3434584b704d6 0xc443b4426b84d2)) (q (w 0x1a3c5758a4b0f02 0x273c14d82970d16 0xc3c332856f02a6 0x1994315826904d6) (w 0x1a34345826b061e 0x9ae136834684d3 0x17ca187c32106cd 0x289a154c2a90556))) (q (q (w 0x1dd43c08a4f0b26 0x16841fb4311939e 0xc443998a4a896f 0xc6418d84fe8adf) (w 0x1a3622d8a568ccb 0x2f72036c79f00d9 0x28623cfc45f0246 0x8c439585d10d1a)) (q (w 0xa6c14b89b7083e 0x9a451e86450b4e 0x2672504cad714ce 0x96c10487370756) (w 0x2824118837b0f92 0x273c1718dcd136e 0x1da43198269147a 0xc2c2b786671466)))) (q (q (q (w 0x1d9c14b829104ae 0x267252bc68b0d1e 0x1f3413082091992 0xb8c404880d1412) (w 0x1ac4e783931466 0x1dec5538a4e9413 0x76c5048429079e 0x273c17186890726)) (q (w 0x295c4704a0987fe 0x199c3b487671412 0x15bc319868b0d1e 0xa5c14882570616) (w 0x9e2504c9cf04f2 0xc2c36a8a091106 0x273c14b829104ae 0x1e0c52342798ade))) (q (q (w 0x26041868a4b0cea 0x9e62b789cf04f2 0x1e52186c41b175d 0x31dc1a94a098242) (w 0x9de13b873694af 0x2bae0e281170df1 0xe94470856b00d6 0x1b54441845b0e6e)) (q (w 0x2e6c13b89810616 0x169c2e28927083e 0xc4452587690ece 0x9e45138e091432) (w 0xa5c345868f0522 0x9a451e89cf0536 0x1f7c43a42698ade 0x11ea13cc6bd04ef)))))) (q (q (q (q (q (w 0xe4c5cb430b80a2 0x2c3c5bc8b008adf 0x1a3c1ff87689603 0x17143b34b7f8d16) (w 0x2762347c68b0d1e 0x1e3c3e24b9794ce 0x16925eece110f8b 0xcc25f4c53f01f2)) (q (w 0xe7c1fb4c23952e 0x311e347859b083e 0x31de10487210661 0xa6c14884b719c9) (w 0x322639b8371021e 0x308a025c04b08f5 0x3232611c2090e42 0x177c22d884b104e))) (q (q (w 0x289c0ed85711912 0x28f433386330bc2 0x1a2c37584f70cb6 0x220c4e782690d12) (w 0x1ccc52386751302 0x116c57542698b4e 0x1a3c50c89270ad6 0x293c3bd8a271c12)) (q (w 0xdc40a985a704d2 0x273c32d8a3d0e6e 0x19d44c0888300d6 0x308a0a9c733148e) (w 0x1cac7008be3062e 0x273c4db899d16fe 0x54c47083a50756 0x199c4c08a3d1466)))) (q (q (q (w 0xdc452386750cb6 0x38ca0a9c7330e6e 0x9a638f85e90412 0x289c5538c4716a9) (w 0x273c3bc8783149e 0xa6c14b868b0522 0x54e0a987370d12 0xcc2148c3cf0665)) (q (w 0x1e2443442978632 0x1a2627f861a8537 0x1a2e10282eb04c1 0x1a3e119845f0841) (w 0x54e0a983111495 0x1e2a188c2c90fbd 0x1e42117c7d9045e 0x1e2a434c1110236))) (q (q (w 0xe6c52e488380be 0xdc01a8b4e91c3 0x12443054035823a 0x29cc42f4037892a) (w 0x952248c5ad0242 0x1256142827b0cbe 0x18623cfc2370f3d 0x972163c2c70596)) (q (w 0xb0e10485e90586 0x249e02d811b02b9 0x15424c0c5c518d5 0x2676434879108be) (w 0x26de4798dff11d1 0x28a4482859b1831 0x260449449cf8efe 0x1dfc60c8a291372))))) (q (q (q (q (w 0x289e20d876c9433 0x8ea519c6bf0b8a 0x8ee12e82610582 0xcba51ec06504c1) (w 0xcba523c20907b6 0x239a525c3d9041a 0x293e46c88c10b36 0x246a52ec75b123d)) (q (w 0x2b4a575c9ab0eb6 0x26ba569c0f7073a 0xe741b54a5d94ba 0x2dfe126862c969f) (w 0x2d3a00cc0191925 0x1afc5bb4be38642 0x24f456a4c238caa 0xb9c3ec4c4782a6))) (q (q (w 0x19a430542e785de 0xf5c14b42ef8d42 0x100c20487d8852f 0x32263ae860887af) (w 0x21e20c9c1930851 0x94a1dbc353076e 0x7ec1b340498092 0x1afc6df4c9383fa)) (q (w 0x8c430e4ce58bd6 0x36fe09888709aeb 0x20c2660ccc11489 0x33044da4dd98262) (w 0x2362660c15312b6 0x1c243014a5d94ba 0x38ae32a86029c13 0x38aa719c6ad0445)))) (q (q (q (w 0x54c14e4e2b8bd6 0x2860a980a0853b 0x2cca1f6c15307d9 0x54c57e4b3382a6) (w 0x2c7e0a98b1e95fb 0x2b1a548c1531521 0x54c56a4ac782a6 0x2bfe0a98afe95ab)) (q (w 0x301a60fc153183d 0x54c5ef4c0782a6 0x27860a989e097bf 0x3a004c1530011) (w 0x54c009400f82a6 0x27060a989c08027 0x216a667c153199d 0x54c66a485b82a6))) (q (q (w 0x334e0a98cd299ab 0x349a688c1531a21 0x54c40f4d2782a6 0x10360a9840c903f) (w 0x387216dc15305b5 0x54c70d4e1d82a6 0x20860a988209c37 0xeda0a9c1531655)) (q (w 0x1dcc52643b7863a 0x390e0938dbe9657 0x254c4b08ce512ad 0x4944184e4983f6) (w 0x297652e89949c9b 0x23a2728c00910ed 0x1f7272cc8f30eb6 0x4c4214e5b880a))))))) (q (q (q (q (q (q (w 0x4c4184e5f8012 0x141470d80091cc3 0x3c4234e638a22 0x1d9a732c0090026) (w 0x197c6504e678e12 0x21433b8df89cd3 0x4c0078e509cd7 0x22243fd8a749cdb)) (q (w 0x2400988149cdf 0x34366868c1e9ce3 0x17ca739c41d1ad5 0x107414e4e758bd2) (w 0x31166038c449cef 0x307a73cc32313f9 0x84c26886b31b26 0xd0c1a48aa71cf2))) (q (q (w 0x6da622cc451ae2 0x35c609580b51c52 0x1c341918ab90edd 0xee01d8e109573) (w 0x3982708c6bf163d 0x1f72714c009001e 0x23ba1e8c3d107b2 0x2144f44e6187c2)) (q (w 0x39f63638afe9cf7 0x28a273fc1d7113d 0x7e41a24e81999e 0x3a0448f4e8383fa) (w 0x17a42fa4e819d06 0x3a1e20e8c2c9d0b 0x2f7a744c6b90ed9 0x253c10982191c86)))) (q (q (q (w 0x2b545998ac09c87 0x90c5a74ac18832 0xbfc181829c969f 0x3a3608b8d669d17) (w 0xf2747cd731445 0xe44748c117037a 0x86c69c4e938e4a 0x105c208829c9a73)) (q (w 0x105e27587668823 0x175274ac32b09d2 0x3a5e6168b5509de 0x189e02886270655) (w 0x3a662e585d318b1 0x2bfc74586c70dd5 0x1a9c3af84c907d6 0x3c00a4e9b8e8e))) (q (q (w 0x213a74ec0090026 0x3be46080ef0202 0x2d3a2bdc73f0af5 0xfc41a0473f8642) (w 0x253c1908bdf1c86 0x174c3e043f1874e 0x3a0474d8b4f8b96 0x3a0648f894f1452)) (q (w 0x2e3c1a280d11b7d 0xe9c1908e4307e2 0x146c33b86ec87e3 0x36fe6ec89bc971f) (w 0x37665008677134d 0x8361ec820d0661 0x397a1ecc00f1ce1 0x4f44384e43801e))))) (q (q (q (q (w 0x170c7364e5f826e 0x1a8470445b98b72 0x33066608a4c9c13 0x39c609681e102e5) (w 0x2f7a72bce570c59 0x2740cd4e9b9286 0x2d2e10b8b4a813b 0x61a361c6c30c55)) (q (w 0x23da0c3c29d1646 0x3a7e2e085b70b32 0x23aa750cb191645 0x98c1a04d519aa2) (w 0xbfc36486ea84c7 0x23da751caff0eba 0x3a1c57f4ea58b96 0x1c44184e878692))) (q (q (w 0x2ccc1a44ea780fa 0x3a1c4fe40f781ee 0x3a1e1a483eb1d06 0x3aa667d86b3154d) (w 0xd2419182130539 0x16640094eab8686 0x3abe3fd86f49d5b 0x122a475ca6911d5)) (q (w 0x53c0174a699052 0x1a8c224860a805f 0x16dc2e088f69d63 0x3a962e98ea49d67) (w 0x33a275ac4151d15 0x38c41aa4eb79b5a 0x210441e87fb10c6 0xffc35c872d13b2)))) (q (q (q (w 0x39b2718cc2d15ee 0x393275cc5870b2e 0x13841954e4d8256 0x367a75dc4a1094a) (w 0x1fa40ad4ebd8636 0x2ede5db84369d7f 0x3b0609b813d1061 0xcaa14dc29b0d39)) (q (w 0x142c47b469d934e 0xf5e3c583d69d87 0x56a762c3ad1b59 0x19bc72e4ec7838a) (w 0x1ca439689b29cbb 0x3b2e05980c89d93 0x1af2766c78314a1 0x35cc5208a891a32))) (q (q (w 0x1f0c7524ecf94a2 0x1d1c6b986bf0f87 0x396e2008e5a9da3 0x3b4e366841d16a9) (w 0x20ba76ac3a31b21 0x1cda76bc1250256 0x45c7634ed98746 0x172c2e98e429d8f)) (q (w 0x3b6e56b83b49c87 0x3b7632d8667145d 0x3b7e4d886671371 0x3b864d5866d1361) (w 0x217442987d31db5 0xc5c2f482090be6 0xede53583b69db7 0x1d1c3b484ef1859)))))) (q (q (q (q (q (w 0x3b961c683389dc7 0x2552773c66d0e65 0x1b0431749558e52 0x3bae36086ec9dd3) (w 0x181a776c57d11ed 0x2b2a719c6031c66 0x8843034eef80e6 0x192c510444f889e)) (q (w 0xe3c19c4ef192f2 0x3bce366862a871f 0x25ea77ac0850505 0x2445f84ac39586) (w 0x45c4954091832e 0x3bde1048a3697e3 0x4c004800f1035 0x3bee3f4832e9df3))) (q (q (w 0x31626c0c5c31b01 0x2f8437387490d82 0x180c15a82af099a 0x1a842f586051bb6) (w 0x190c4e489d11396 0x18cc12b864b0c9e 0x1d262338ee88c9f 0x374a6edc10b0371)) (q (w 0x54c7794ee986f2 0x141c7754153853a 0x3bce20a829c9dd7 0x3bf632d865d1419) (w 0x3bfe35482b10dcd 0x35b2777c07f1ddd 0xd6c38a4d6d8d82 0xfd43638e1c9e03)))) (q (q (q (w 0x18ec73a43ed87da 0x3c0e1ff87ea9ceb 0x1daa782cd9d1321 0x387456a86c51dda) (w 0x259455386a90d4e 0x3a946354eed8e8e 0x3c2636e8e1c9e0f 0x3c22785c1cf11f9)) (q (w 0xc643444f098d52 0x105473b46898636 0x3c3620881b69cef 0x282a6a0c6551a81) (w 0x37344dc4f0f9526 0x2d52789c8e31e23 0x2d3c635447d88fa 0x3c562d38c2c969f))) (q (q (w 0x3c5e2e585d31df1 0x399278cc05b02bd 0x3b8c23e4f1b8b96 0x1ed639487b488fb) (w 0x1ea60b087a90851 0x60a78ec3bd07ed 0x1b345de41838af2 0x2ef610183308af3)) (q (w 0x34fa78fc6cb14dd 0x19a47584d3f8642 0x1d2632e87489d63 0x2bea4a2c63b1289) (w 0x1c6c68f4afb8e5a 0x273e3c089ce9a3f 0x3ba250cc7811431 0x19746b64ee98e36))))) (q (q (q (q (w 0x333e2e88cce9adb 0x317234fc2a70d3d 0x1c842964c5d8a52 0x256639489588a5b) (w 0x381a65cc71b1971 0x1cac7004e078702 0x1b60fa806c9c03 0x35d2231c42f08c5)) (q (w 0x18d41344d758e56 0x836390820c84d3 0x3aaa0c3cb33030d 0x26045a74cc7998e) (w 0x3361ba80cc969f 0x1e7a4aec72d12b9 0xc8473c479f8e5a 0x35c60058d709cf3))) (q (q (w 0x353a560c39b1581 0x1ca43464d4f8e52 0x2c0631d8b008d1b 0x3a4a01ac72d0069) (w 0x18ec76d4e9381ca 0xed610483b49d57 0x2a24cec7291339 0xe9c62240a9837e)) (q (w 0x314e63a8c52988b 0x25620f7c72d03dd 0xdd470049598c72 0x2ae60fe8ab89c03) (w 0x3a4a6b8c4b51ae1 0x1c847554e938ada 0xed61ba83b49d57 0x34324afc06b12bd)))) (q (q (q (w 0x105442d4e439c86 0x34be0f08d2e9db7 0x28fa790c4e10c51 0x1bb2791c6510c8a) (w 0x267a364c5070d92 0x3802792c9991746 0x1e1c1da4f27952e 0x151c6ba4f2995ae)) (q (w 0x8c43fa886106ae 0x3cb640484289e57 0x21841a885470c35 0x35d2797c7290fea) (w 0x3cce1a88f3199ba 0xdba446c88d16a5 0x3ad43b64f358e1a 0x128a79bc6c5134e))) (q (q (w 0x337430d4f3980e6 0x3bb473e8e1c9e77 0x3b4273eccb312ca 0x3b6c6404ed18cba) (w 0x96a769c7471da6 0x73c0ad4edb8c7e 0x6260c481b29e7b 0x1d2477582cf049d)) (q (w 0x76c46041b38cba 0x6cc0044f3f83aa 0x1c0c5864f418006 0x354608e872d1aa2) (w 0x4c0078c1f1231 0x1b1436384bd0012 0x169c2d68f4395ee 0x2bfc67d8f169e8b)))))))))) (q (q (q (q (q (q (w 0x1d1c48d8d931a1a 0xb5c6724d939966 0x2ad474d4f479902 0x25941ce83211a7e) (w 0x195c3658d209d37 0x169c57b4d218bd6 0x20240c981a29e93 0x7043fc8a6b0f76)) (q (w 0x1fec4318a568327 0x394252bc841107a 0x17042db89c10026 0x3d2e7528f369ca3) (w 0x1b1c20e87c30ed9 0x3d3657f8cc68f87 0x3d3e4bc86431445 0x2b543548eff0ebd))) (q (q (w 0x3d463a38c810d7e 0x383e2f58e0f1a81 0x54e7458b1702a5 0x18aa555caab1445) (w 0x3d4e0fd81ff0d7e 0x3c00980090875 0x1dfc3c08a289eab 0x197439989649eaf)) (q (w 0x3b1c08b8a709eb3 0x44475f833494e3 0x154c0ad4ebf8636 0xcbc10788a28aa7) (w 0x222a451c7211496 0x168447c488b9592 0xce41c988ca9eb7 0xf6c7ad4f5d8f7e)))) (q (q (q (w 0x30ce22b8c329eb7 0x3d7e2c5859d07b1 0x8ec08884410f89 0x2094493815d091a) (w 0x1ac2b387a70f96 0x154426d84628477 0x123605981b688c7 0x136e2f5865915e5)) (q (w 0xa723e2c58b1985 0x29a43d5492785a2 0x162c2ce8e9c94d3 0x228a7b0c5a11987) (w 0xf7c3ee48a387a2 0xf8c3ee43d387a6 0x168447e4f6387aa 0x47479e8d691ecb))) (q (q (w 0x1bcc1488cfa9ecf 0x169c2e5854f0f82 0xa4648f8c2d1dc6 0xa42687c7211a1d) (w 0x299c6ae885f07fe 0x1e9c3d28ac914d6 0xa4618b811d0e5a 0x30327b4c7991a1d)) (q (w 0xbd41304c0d8ada 0x3c00984349ed7 0x3db62298451097a 0x274a7b7c43d1129) (w 0x1be27b8c3910712 0x12227b9c05d08ba 0x46c78c4f75897e 0x82410181ee8237))))) (q (q (q (q (w 0x282c3238a0283df 0x75c6e04b2d965a 0x53418b81ee9e33 0x4741ac41ef8696) (w 0x3dde2e98af686b3 0x16747364f798d96 0x30a7bec58b1ef7 0x3a43c740ad815a)) (q (w 0x2bb41974f7f81c2 0x3d8e7bf8f6295db 0x3c3a7bfc31718ed 0x3ce40d94f0f9562) (w 0x162c3e28b2508ce 0xb8c4d387c49e73 0x32041ff8f818852 0x274c7a889bb06e6))) (q (q (w 0xf6c52c4f8392ca 0x29ac4048f831f0b 0x48418b837306aa 0x24ac4e98c391376) (w 0x3bf476883ff1ea2 0x28344b285411902 0x3d4662a8a509da3 0x17742b185651da2)) (q (w 0x3e0e3c189c29da3 0x158c7688a931e1e 0x29ac4048f809da3 0xdcc33b840714ea) (w 0x3d2c3e24f0f9376 0x3d2e33b89650b3a 0x3e147a58f0f1255 0x17a41048b8a9e1f)))) (q (q (q (w 0x1a8451b87210c76 0x269c37282e30d22 0x109412d4f4b8d8a 0x1fb456487871e5e) (w 0x28dc2f4820918ee 0x2c947a586330cd2 0x2614118858b0f8a 0x26ec18b83731e1e)) (q (w 0xac470e4f4b9f0a 0x1d7459286c50dd6 0x3bb44b2858b0f8a 0x158c50685dd1e96) (w 0x3d2e76885651482 0x13412a86c90f89 0x3d2c4e9425582ea 0x1b6458746c98aca))) (q (q (w 0x1fb456487871e56 0x1b6611883170c7e 0x1b262b286c91ea1 0x1e0c4718a9b1305) (w 0x3aaa795c737150a 0x168434888f501d2 0x31dc68783cf154e 0x19b418b89c90db2)) (q (w 0x1cdc39989a506e2 0x272c4e88dcd0e52 0x1b247958ed1119e 0x2c3a36cc5670aca) (w 0x2b243c38f2f084a 0x17a411883870fda 0x31dc1ed8e249e97 0x18cc3368a351e96)))))) (q (q (q (w 0x3c4c51f8733062e 0x3cac36c8783070e 0x1b2476885650ace 0x31da36cc6c91b3a) (w 0x18cc3338a031e96 0x1cdc3998acf1eb6 0x3e0c50589c306e6 0x23546e689ab062e)) (q (w 0x3b4436486d9140a 0x1b262b185650ace 0xbfc3cd82550505 0x26147a68677010a) (w 0x268473e8965151e 0x19a46f98d8884ab 0x24236cc6a10896 0x2d4c0c98f2f0f66))) (q (q (w 0x174c4958121080e 0xb4c18084f5117a 0x123c26986eb05c6 0x2f9c3e2875d092e) (w 0x26ec2d089071492 0x2bfc36382bf1cfa 0x1d74375409192ca 0x14c45aa8b2505a2)) (w 0xdec57f86c70122 0x26ec118896513a6 0x28dc2f4863b1cfa 0x918db2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,89464347826474012186419205),(20,125355601207437),(23,64684800195310100008870021),(24,1049450876786745509),(26,6937351633872806237982882082660359),(27,8707894637619850805385),(29,59488916131983744046680402108340305943),(30,20106967047813607907177487843408920596),(31,128450951049373550557331463),(36,1035923583082487951),(37,1035941177416278159),(54,21761550277852453192908804),(61,936859236700397701),(69,900812294652559497),(70,131953274978448),(72,852710346734873480373887988822276640786737958040639627760212906418208),(78,56825896815999337094086789),(80,4422080338314117699579800034803847),(83,389300641935207681905832873525591345864708),(84,389300641935232441916208542080267184160785),(86,62870046294216368882516103),(93,113260906135695),(99,72845455256526777146785932),(102,886396201694690895436865437737),(103,124824616366432827151122451),(119,6678405983748827086872),(122,7416419867934143488133),(123,55617266207344130883035289),(135,68915449876284992429301785),(140,14647012062339038109700),(141,693273021577830168732083888135),(164,963870386419859607),(166,1491011),(167,963870386419851397),(169,40047821160980261802197494974159069346),(193,10404391531424638009371),(194,968373436358566035),(195,6678505075586893078685),(196,67103463518288104782012566),(201,51675645043592293339710339081073508373),(217,72846303959899097588367494),(247,3456759799952352037430425803351889702669139972),(248,93393873249063318258499606),(249,1085491220153835665),(250,548888),(251,1121500773102297223),(262,93091014645394101443641389),(264,3434472668208656014158568672651578567322386438),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(279,17613609726801645310645872814238875652),(284,262460819745340580137078677510),(285,2550157146140466595173713965930391906035306468292612530196),(295,819750800968704134),(296,4665444488107986224187216522969223),(297,1035923583082487942),(298,5132063720828555077906158458404904),(305,56826302738956097294770343),(308,107599010140683813456879657),(309,56826339632444244713873556),(315,1652879341253935148),(316,33854018603818425759678508),(325,1806001728584532012),(328,3133599103369207752314131803209620333290266644),(331,93091900318794869966807076),(333,277331515939669825596911108140),(334,102266259734690),(340,107598678058756990325727277),(342,126034501461787381667758092),(347,837769598330101906),(353,39555880296571695595952518348562627324733364183078),(355,108203214755541699262930991),(362,122058542817455),(365,75264155684704446714396840),(367,131957436235919),(368,71937838568131166416920721),(371,14610330271413866733609),(375,9335137994714801275044),(382,277330607695589446404865884176),(389,1035941177416278183),(390,137454054465695),(391,855785096552554662),(392,15089936610131060293671),(393,1031423831812808851),(405,1035945575865442438),(407,11363464596172608667668),(412,11274756136),(413,139104999022653),(414,8597182655676917653666),(415,1785012994253444884350391602585608),(422,8376892688969619483514553105850423),(424,11437260579666835849238),(428,819741999438700567),(455,92367097372725),(460,15099961385),(474,7261835529744121302002566739337220),(475,8376927355219875934825392908984358),(477,130870721258093759498174490),(484,124258908332187),(485,53199193175658590463164552),(486,107601666485341776270606372),(488,14905446628856040955950),(489,14905446628856040898589),(491,2150098845719631791801134055735300),(492,981897982156013608),(502,9335137972723360481437),(504,76472823056228566133055584),(508,138551150149788),(510,123153691844704),(518,65894390187793823386845316),(520,860288145685758111),(523,137453853335751),(528,13208413748962578186278),(533,139104395706543),(538,887298196832829572),(539,896305396087570564),(540,950348591616016516),(541,124804368744580),(545,1459208065542299652),(546,1459221259950268420),(547,945868635180155013),(551,8560320698774204096645),(554,1026932878649892996),(560,107899876279781799720288264),(561,3813588059175507233231130902045238543733800964),(572,963883583378350214),(573,1035941177416278150),(574,1139542662556663982),(577,119687751809980541771923502),(582,67103020796430335752716433),(584,6937351636592926365221033232228383),(586,4888516331427128422211278550925446),(597,15053020595190753755202),(599,923326993851793540),(600,93393356740225405496360968),(601,932334193106534532),(603,1139514622057283756),(604,986377388634980484),(605,2109620680803662948188856632287240),(606,119860593524899),(610,126035128835749417312296977),(611,11437274089914821238809),(615,8892402627796627202245),(620,108203214755541699263078479),(621,127008962584740),(622,13208332683068297371689),(633,13872496534515737878569),(639,2150190453584585897409895756611588),(662,93091014604860055328292869),(678,12617996333166656798742),(681,1906764406486890619787100750528532),(683,9224389972980537901207),(695,732891938021772498227228360729),(700,1044962122512392367),(701,15385147559110341443610),(732,8302039248048468779060),(758,15436906723),(764,309521886043808464727020372004),(767,136354877857879),(785,6789217058628868055173),(787,1076477972511776935),(807,9334863215757460242473),(816,9187550532426693943479),(818,2150190453584401461496005454520324),(830,9150634525732254580777),(835,1801508028924248122),(836,32702415023542671729326757736682542253991788879876),(837,732891939054790170753278222344),(838,7261949420530040988041536411869222),(839,108203325431501441642864647),(846,596757225119557095734436561030),(847,37480832969660160073408558),(856,1135039063399366860),(857,1080994217999302828),(858,1135039063399170220),(859,1135037413527748780),(862,1648379043718479918),(865,8892375605650314879142),(868,1139464038012084277),(873,138004615635100),(876,1139543212245459092),(880,136905372786914),(888,14430101654),(890,11437508280944943357974),(892,1906764406486890619787100750528520),(899,732891939128536606404528775175),(927,6752323575429251383431),(929,1139547611097112640),(930,9224421497627167219846),(932,1085494517682479270),(936,1017933926738911410),(941,100617461948569),(962,1751936540138848260),(963,3481897),(964,1751958533056086060),(965,1787965337157812228),(966,1126026365982359730),(967,1823994134176776196),(968,1842008532686258180),(969,7748447747163028619411),(970,2089320948503085798942478038278166),(971,3514653),(972,3547445),(974,1769972931565568044),(975,886468435123296014099766763527),(976,3318031),(977,124826092160020613624643610),(980,14622826463781012785452334390976872456),(982,3514649),(983,3547417),(984,3318043),(985,3416349),(986,103366958029716727928602697),(987,3383583),(989,3514655),(990,3547423),(991,92363339276341),(992,1008926177124515936),(993,626472622171594115262006419576),(994,139104865599608),(995,3350823),(998,3449129),(999,89765988985562362099712008),(1000,13208364209366676987945),(1001,3547433),(1002,126035017979635242799349786),(1003,14352044320389790793794),(1004,1783483730447679532),(1005,14499618272979467206722),(1006,1819512527466643500),(1007,1842030525603495980),(1008,1022566885453503851782761398294),(1009,127008492937417),(1012,2531609),(1013,1318510146938183532983522861252628),(1016,943342954769967026144683524116),(1017,84931318742799567664070676),(1021,3547447),(1022,12618036865012607426579),(1023,465545827166514644037136952800634645184599),(1024,14093426709),(1026,32038895686789422668677150),(1027,80273342496875),(1033,3547457),(1034,756685010740740136),(1036,1026900988382969956),(1037,900800198816596040),(1039,76473745596095335159365794),(1040,1013429776952729733),(1043,3449161),(1044,3481929),(1045,3514697),(1047,80273342496832),(1048,1134987379439861884),(1049,136905372393641),(1050,262470492037476332793191841836),(1051,1080944183911415920),(1052,963850593599782998),(1053,240188780625143531241661005846),(1055,3514711),(1057,819735405523927094),(1059,1035908187637710950),(1062,3514721),(1063,684627416702812184),(1066,3416421),(1067,3449189),(1068,3481957),(1069,76473782548131927001776290),(1071,93694961046367352297766943),(1073,3481959),(1076,15089828501747556081668),(1077,465557787926222720482502222486873475063830),(1080,1008886589873487968),(1083,810728206269186100),(1084,124826092412252981700476978),(1085,657604719426961424),(1086,26296534901074886576562205),(1089,119988322751631005075972102),(1090,36573991003988746660413476),(1093,1032474637598514405937420509204),(1094,14456672964307898301370892502798958623),(1095,1130504673687732372),(1097,3416445),(1098,1032473428561865710277509947433),(1101,1134992872366907445),(1105,549947482372259778042607226537179384807430),(1110,1135039063399170237),(1111,1085493419378811016),(1122,93696104744499372198453273),(1128,1035946125218201747),(1129,68915560935102388437680265),(1136,855784546662424726),(1141,17281749012675380203244990994883747848),(1144,84122639171612),(1147,1117012568181407864),(1157,9298244508218461790415),(1164,711649014467035166),(1171,860289795288826018),(1175,1022571721747150195846537592854),(1177,2353014560199572512209739983388680),(1179,2109620692288900960889202582781972),(1181,125357748822163),(1183,89767022237457257977364516),(1184,8892362091551219843205),(1185,9150409303414520447096),(1186,13134545706772720951337),(1188,14942159953224739758086),(1190,900803498021822473),(1192,968356937307963422),(1194,108202919607636519910301769),(1196,13208364209366677250121),(1198,933433389199257004003780124697),(1199,5679292592766211999118377204523028),(1201,1026940575633997924),(1203,139103389237426),(1209,1085491219684073617),(1216,139103321907359),(1223,623994626029900987564490457236),(1230,67963718123630520544414784668303507460),(1235,1085495067438293168),(1236,8892402627798036652237),(1243,53803323994527478711566364),(1248,123710025072775),(1255,131949516038172),(1260,103366958002694580072947734),(1262,900821092691943571),(1264,6789226075725002719382),(1266,14094073925),(1267,122060489285767),(1268,8892344063958369771656),(1270,8892402629995650343087),(1271,3969690553638714945877731433676775144420655140),(1272,8486403092793753395252),(1274,1085497268071956649),(1276,1085498366040080493),(1278,1139532763999158430),(1284,2089320948503085798942478038278175),(1292,1080930435384918046),(1299,130856783372447),(1305,1085494518890291359),(1310,732891937394506634678811959313),(1315,762601591975068479025706147860),(1317,93091014645394101443600404),(1319,684615319523917848),(1323,6957158679337665959704388629356582),(1324,139104864895004),(1325,828761848849604741),(1326,8264573720276410548248),(1327,6936804533563372576901),(1328,6383316631413488566420),(1329,255044967753976253774043537433),(1330,118211594543302),(1331,3383639),(1332,84930876147055783683080200),(1333,3383607),(1334,2547993),(1335,15973728467),(1336,19608019702233996458713344600103395348),(1337,12617996333166656643094),(1338,93694961032856553415680031),(1339,118211594150041),(1340,1080943079768596521),(1341,689133764974657566),(1342,1013428127551529110),(1343,115462211281029),(1344,762606125262424593148619759641),(1345,11363568183911840456729),(1346,833231906056503320),(1347,833250047998459944),(1348,108203214782563847118823494),(1349,93391917921215851992055840),(1350,11363739315200122454036),(1351,833250051756556328),(1352,8892371097099261198495),(1353,16711999689),(1354,255046176938117856474140295190),(1355,2548021),(1356,137455128600766),(1357,136902687924377),(1358,828762948696793238),(1359,8707894651363880632489),(1360,833250047998476328),(1361,136905372541112),(1362,1040449725517078678),(1363,16980476092),(1364,136902688022697),(1365,8486529217774857560160),(1366,7626809987158954437275400899592257),(1367,621503028255454755554388623508),(1368,16712081639),(1369,1116976830227611700),(1370,828761849185280148),(1371,1134991228737126452),(1372,8892330547111032938668),(1373,103366442524819),(1374,896315842521899142),(1375,7933005284632488460420),(1376,57732960210173972947640468),(1377,626470506219116180460924600360),(1378,65969876167093161339265914265216925700),(1379,105015844151461),(1380,3416373),(1381,1116972980930379896),(1382,833250050884157480),(1384,84931429423264009921380372),(1385,1139511323186667673),(1386,105015642783906),(1387,3383655),(1388,2941285),(1389,107900983300638041969311782),(1390,123709018071193),(1391,8264974595073636040744),(1392,136351656124457),(1393,828762948695810071),(1394,14899929238),(1395,255046176052530008154142220296),(1396,1121498015665127448),(1397,7379512865133846511646),(1398,10957636226550998532116),(1399,6789217068525546537093),(1400,89765140462371964467937312),(1401,1044961022799585444),(1402,711652310518341665),(1403,16980492510),(1404,2089338279360887753966861708214294),(1405,11437373169657520111635),(1406,76171182117838041390874820),(1407,1139514621721690274),(1408,2393596711173106243296563449634854),(1409,93091568025198314727579684),(1410,828762948898160788),(1411,93696104730989123407880230),(1412,93696104744503220824875046),(1413,1126024165750956215),(1414,1785067471473744751977227037753366),(1415,732891939054749636707565772838),(1416,89464680070542517336350758),(1417,1139534965237235890),(1418,107598124629397786098835497),(1419,72846562326915467196104877),(1420,1085498367650955437),(1421,11474298200596664598550),(1422,1126024165750988987),(1423,76171219038349435975893196),(1424,833265998501306502),(1425,138000387637410),(1426,9150670547930928717944),(1427,67103316034419602213765266),(1428,846777897297813668),(1429,138546586148961),(1430,1080989268317118505),(1431,812120101089475198925517692953),(1432,17281748935912820717348933904443293704),(1433,851279847053607069),(1434,9224389965831967547573),(1435,93392766444406249623814152),(1436,19275996696640531701773550594036367368),(1437,12751593567),(1438,1126021966526472382),(1439,123709488251030),(1440,100067638190105),(1441,99437395542479395497361416),(1442,1121499673590669476),(1443,756683907134595081),(1444,8449437547608159789189),(1445,9335097462319832473769),(1446,85768416796697),(1447,1139522868192993376),(1448,100066832883737),(1449,93694961046367352297668639),(1450,16980492478),(1451,84931318724783519685705748),(1452,76473413379056670485979157),(1453,93696104703966975753502742),(1454,131954817900616),(1455,1044961022799282309),(1456,103367511405016790554009622),(1457,136904768413877),(1458,103367511535621730644574230),(1459,1135045107491635356),(1460,13208332683068834390054),(1461,732891031327367257607480066056),(1462,7379409246058533036055),(1463,1135007168165584950),(1464,732891031327367257607480066073),(1465,137454121574547),(1466,130856783405215),(1467,1071984270167023814),(1468,2941225),(1469,9297807599670038765609),(1470,93696104744499372399837215),(1471,8560329705973257527431),(1472,702630265642000437),(1473,136904768397465),(1474,76169374120719644240347284),(1475,93998262389909286474366996),(1476,1080987064260624449),(1477,19275996696640531701629421660118761508),(1478,14430011540),(1479,8892402623947866505385),(1480,1085498367650930864),(1481,2039913),(1482,18777130473263230519975806581998821396),(1483,124825391300854247923982358),(1484,732894658104826098746225115161),(1485,2039865),(1486,6789217058628868120709),(1487,136905372770488),(1488,2150128559605231334346751075393563),(1489,136905372786872),(1490,299612623073582792313586130969),(1491,963857191877664901),(1492,1013428127752904902),(1493,14430027926),(1494,900799093062967305),(1495,137454054523039),(1496,136904567234744),(1497,7895918079571503816727),(1498,100063611658294),(1499,60150848751903525773131908),(1500,136355548995704),(1501,8892375604550803300525),(1502,762606125262424593148619890729),(1503,8892402627796626940069),(1504,131944684003345),(1505,102265051635858),(1506,828754151395762311),(1507,8892375604549595537584),(1508,114852565098911132782813244),(1509,828761849185206425),(1510,131953609941046),(1511,1085491220154278048),(1512,1085491219684516000),(1513,569509848836932697064733999257),(1514,287228385649131817761157406740),(1515,1071983720074371111),(1516,846777897163571353),(1517,8523251547150365376687),(1518,3991994021096221501340137090413146846458331140),(1519,6789226077374270161046),(1520,1139548160853319868),(1521,824258248752439446),(1522,8855401035659521876039),(1523,115461875736729),(1524,76170591758966841065111705),(1525,1022418282630906004),(1526,118210654806169),(1527,138553766912117),(1528,9150296695277598482455),(1529,123709488152726),(1530,8449626707038779580580),(1531,8523224525002509566087),(1532,8855256897381701705751),(1533,5071199145442618817049924732207238),(1534,1135011021691650204),(1535,6789226075723727536263),(1536,8449437547608159715461),(1537,824258249356419222),(1538,7379517371482253041727),(1539,9334903782793958301858),(1540,9298239956233342033961),(1541,8892371098750474584199),(1542,1117002664724062233),(1543,1080943079701487657),(1544,9297978754048064987190),(1545,1085489568739066018),(1546,9298194926832661831741),(1547,9298059818841827450941),(1548,138554572218433),(1549,9298185943824139755625),(1550,1130533264211607716),(1551,999894786331918495),(1552,999917328870596761),(1553,132506655170758),(1554,1085494518957400233),(1555,1121528811789008968),(1556,846777897163571333),(1557,1747438441694011396),(1558,16980361406),(1559,693273021061321334668216442902),(1560,693273020434023943173495128069),(1561,99139259899807235830259720),(1562,138554572218465),(1563,16778125407),(1564,136353804632183),(1565,93696104730989123407650835),(1566,20106967047813607907177496640575815688),(1567,1117018059497611305),(1568,139102650876063),(1569,9150589481488167305336),(1570,626464762198182047185103954068),(1571,105015642783808),(1572,14899929286),(1573,886400735277397602011667947561),(1574,7674777890300112208007),(1575,118211594543305),(1576,1139547058992545912),(1577,3969690555134157295794631275832246199942234148),(1578,136347495833697),(1579,129659360333134167904780296),(1580,119860593524800),(1581,93694961032856553415557151),(1582,103367511418528140332621849),(1583,693273021577870709375000322056),(1584,107599010140684363347304516),(1585,14905446628855839596585),(1586,9150553421901131186296),(1587,1135043453593198689),(1588,139104395690157),(1589,139103120580767),(1590,2804229396311583113222),(1591,262463237744553761983627837444),(1592,139104396042462),(1593,122060220588191),(1594,13134604256868827963428),(1595,93091014622876103306788905),(1596,767558489734897463724165423142),(1597,93996048654502607250948104),(1598,1652857348336697348),(1599,20106967047813607907177487843408920584),(1600,139104396042430),(1601,1121528260758085686),(1602,1085495069048963248),(1603,107598678076773038438522948),(1604,9335083949869669785764),(1605,1135012121739755550),(1606,812120101089506725772310945817),(1607,812120101421584151194838286344),(1608,108312969494662),(1609,104465954168995),(1610,262470492037476332790507159556),(1611,732891939054749633958316810245),(1612,9297974246605583335548),(1613,128452205509049651562856456),(1614,84930876002923001273434120),(1615,17281748935912820717339926705188536328),(1616,1085495069048881318),(1617,16912425057),(1618,8412679160296561352741),(1619,9298167939327006572692),(1620,1085494517279801510),(1621,139104395993295),(1622,139104395911375),(1623,139104395911232),(1624,2231322579063421455342786161483784),(1625,139104395632813),(1626,108202698242201285109932073),(1627,812120101569158100485777981445),(1628,113643491687314119574593577),(1629,981902380337037398),(1630,136347831435361),(1631,1139523969113849880),(1632,8191169588436832968758),(1633,139102046617628),(1634,732891939128536614101445804040),(1635,6936804533563708219540),(1636,16711606453),(1637,1026936177184374916),(1638,68627683121560512525266279196591964182),(1639,9335137987016877424799),(1640,127008492732591),(1641,8412697195593711812805),(1642,8412697197792869286036),(1643,1130534363924848806),(1644,136905372786910),(1645,1071984270166966470),(1646,2941239),(1647,1785005566613209172068741805162504),(1648,17281282455350844531259953460212400136),(1649,4624854909797813294788254985568404),(1650,132506655170726),(1651,1135017063770292289),(1652,138554572021825),(1653,1080983771162443888),(1654,118210990350469),(1655,8560226109437932347527),(1656,62267206878032075183652892),(1657,115461875736723),(1658,131949784735808),(1659,16913399905),(1660,1080995317645164735),(1661,16980222140),(1662,11437661403332273954854),(1663,999917328266616967),(1664,8523395679379461947524),(1665,122060220588179),(1666,122060489285782),(1667,1135024760351801409),(1668,1080981564823355457),(1669,107599010100150317097787465),(1670,9224457526422306832543),(1671,93091014604860055328464916),(1672,6789217068525882196125),(1673,60819442201985711515046592591381970990),(1674,950362887616233620),(1675,887312492833161380),(1676,93695551342177711003418671),(1677,1765472634030112814),(1678,14698602694),(1679,13872496536165005320245),(1680,136904701681871),(1681,1076486768202145926),(1682,1076488417469587590),(1683,68009825913684786888851607),(1684,981886983952621719),(1685,828750302635163781),(1686,1013431975842226336),(1687,1013423729102020761),(1688,1035950524204638342),(1689,85836574302007384460206100),(1690,103915929854108),(1691,63778253305456582278062212),(1692,1031427681043259561),(1693,123156577591336),(1694,828750302635262087),(1695,1031424932129742981),(1696,1085497268072390820),(1697,1134999471584190504),(1698,1085498367919128657),(1699,103366958029716727928528918),(1700,69520245219352135872135336),(1701,855785096552300583),(1702,16912425073),(1703,2231322579063310946033274303594518),(1704,17282053251296826546188015769621938201),(1705,1035925232349929606),(1706,118210789040263),(1707,107598678099293235598630948),(1708,1085491220154228896),(1709,68915449876284992362192921),(1710,11437373172956055117849),(1711,1126026915805282482),(1712,9187564047624830509190),(1713,9187528000683587739782),(1714,7268863942938726662278),(1715,693273020434118519865450110998),(1716,693275741697858329887904022548),(1717,132506050871471),(1718,1085494518957596873),(1719,1044962122311262409),(1720,67103020661321796974485639),(1721,137455128600798),(1722,108202919607636518030991401),(1723,122060220588185),(1724,14429708441),(1725,16712081577),(1726,130856984895678),(1727,132506252337342),(1728,8301967182756507279510),(1729,139104396026044),(1730,70126147164355531113824388),(1731,1040455772629680294),(1732,125908175888532),(1733,130856984756383),(1734,132505044238495),(1735,123709488029849),(1736,136904701313193),(1737,76473450322088265452683294),(1738,2924853),(1739,118211594543254),(1740,1071983720075411495),(1741,9187325324955051303060),(1742,16712081609),(1743,20273120547284908781218140492195577876),(1744,14094540948),(1745,107900909315477521983488036),(1746,127008023134415),(1747,1085493418707771593),(1748,108207678930658481849253958),(1749,16711999717),(1750,136905372401833),(1751,1121496374854353048),(1752,129661131472793214655168520),(1753,16711590057),(1754,123709018071185),(1755,122060220809351),(1756,999917328669024391),(1757,999917328669073543),(1758,14899929223),(1759,76167972019532010070442038),(1760,693273021061321329719944331281),(1761,1126031863674814670),(1762,16711491737),(1763,93091900089111838659616788),(1764,732891939054749636707565772808),(1765,132506051010750),(1766,16711606425),(1767,8560329692229227577479),(1768,138003609215111),(1769,93091568025198314727579668),(1770,15101255830),(1771,968373436022988947),(1772,72846045705468320886292552),(1773,8191210140077751648279),(1774,125907571515539),(1775,14027448510),(1776,123709488226502),(1777,127008694264015),(1778,8560226109437932544153),(1779,16711590041),(1780,8892393620597305114799),(1781,64987400661665223802036359),(1782,69521425950599287018160262),(1783,8892402629995583226032),(1784,14430101705),(1786,132506655113427),(1787,70126147096801536703266948),(1788,8892375602350102446216),(1789,1648379043718479911),(1790,828750302635253896),(1791,824256599485046934),(1792,11437445230550093045801),(1793,1135043453593198657),(1794,138555110064248),(1795,93695551328666361425813529),(1796,9335183037310225391812),(1797,72241878047169870420320452),(1798,1062975421308764293),(1799,596758434119240263244606505128),(1800,76171219011327288455856332),(1801,1121496924677243037),(1802,981897982155882520),(1803,99516138307731),(1804,981889732597473426),(1805,1013429776953188487),(1806,1139541559890772130),(1807,113643491687322916674248729),(1808,56830784658964547859598668365763633174),(1809,1022566885453503855081363529753),(1811,9335133426783810166805),(1812,1135026966690889852),(1813,1085497268072390852),(1814,1013428126947401881),(1815,1035949974515990728),(1816,344402643510498397467852830119988245749782),(1817,626467786025566774630070681732),(1818,828761849185247365),(1819,1062179152141161841785389129750),(1820,8560320698774741164228),(1821,812120101642945084477869203524),(1822,15100870713),(1823,70124486754712069675851909),(1824,100617462030469),(1825,619042864950413250631889575990),(1826,72846082459332233862955144),(1827,693273020434064477219409002513),(1828,89617714692196),(1829,950360688592978068),(1830,9297875169613139968124),(1831,693273020434010430175254290440),(1832,1013432525396541492),(1833,1085491218744598681),(1834,125908511432852),(1835,70126220951341722898841734),(1836,6678424000340991131676),(1837,14905446628856175190060),(1838,136904567087273),(1839,8264965591174996852832),(1840,6198808639032118452264),(1841,9298172442926567202940),(1842,1035947774888738918),(1843,15973769438),(1844,1085494517078237350),(1845,8892344063958235553945),(1846,981897982156111924),(1847,113944468511401592092008479),(1848,8301863596116719902868),(1849,132506050748575),(1850,107598678076772488547999780),(1851,105014904504479),(1852,1139532763663589534),(1853,8892344063958369771673),(1854,9335169526508054552696),(1855,5756032705080064180249),(1856,5132004282478738652439142680231966),(1857,101167217795220),(1858,107598678058758090038738980),(1859,76472749273756421483430036),(1860,14899724399),(1861,1085469776657326242),(1862,693273021577830175329086578713),(1863,9224457527525173411936),(1864,164716274055689075976741786635465931300884),(1865,299616552193145460409961259033),(1866,1126026365042745478),(1867,9335061427474694389918),(1868,122609238007872),(1869,74961850249151015686406264),(1870,981897982155915292),(1871,1117016417612570744),(1872,75868987583445777339760802),(1873,626470505333812084208768983202),(1874,1117015316825890936),(1875,9297920205609078169724),(1876,1139542662422429868),(1877,267426182051991750788048560132),(1878,1013429776751501459),(1879,15975407323077493055510),(1880,1085493418036633764),(1881,1117016417612955768),(1882,8892190928374953427103),(1883,9298280510623241216065),(1884,1139534414608760884),(1885,70126184003803232857030790),(1886,20273120547284908781218140492195332115),(1887,19275591006344895256750301366733406227),(1888,9297983259302731743356),(1889,74962293160180313788874872),(1890,136905372278937),(1891,693273021577870709375000322068),(1892,126456051982423),(1893,62871780364728738858016904),(1894,1117024657037074497),(1895,150581646514742065849918770543962661489020129554410679414720749618),(1897,9335137995812970447007),(1898,136904701305001),(1899,716156463525953600),(1900,16711606441),(1901,732894659211630743168798212132),(1902,1121528814003601508),(1903,9187527987483609169974),(1904,9187527987482803634230),(1905,16980238526),(1906,92362802372633),(1907,16711983305),(1908,11363739317949035880468),(1909,8892375605649040023728),(1910,9335169526508390113400),(1911,9150490368207477612664),(1912,8412724196295184293984),(1913,860283197883433119),(1914,70125113957525223174881433),(1915,9150611947249232846885),(1916,981897982156275784),(1917,10367340416192292880404),(1918,1085495618804056136),(1919,9335137999664683917485),(1920,9224389965832101765303),(1921,3874101184638529718682525918035988),(1922,1121528810446585908),(1923,9335169506167089258616),(1924,9335137999114995163298),(1925,8264843959344669401113),(1926,549700692145365843807275499662),(1927,344406966280417478805200748223944808898592),(1928,1121528258879160374),(1930,16980099167),(1931,1004414880512729160),(1932,693273021061361875310730199057),(1933,8486506689886686535782),(1934,860291444757594268),(1935,127008492904655),(1936,8781695141208057848015),(1937,1080990361453142057),(1938,9187307310002356404276),(1939,11400551742402673942569),(1940,8621046651157975999391358970568708),(1942,124521757776292553240739872),(1943,69121965406459675224003245069211983910),(1944,93998041227164625228193833),(1945,18278994567678179608431527191204118550),(1946,1130507972356915350),(1947,596757224824377665355678761119),(1948,42041866001036895251240063838943649912),(1949,93998336375069806460190758),(1950,693273020766173422891324063764),(1951,702645111263600673),(1952,596756922445335298310699024517),(1953,76473450421187801039339550),(1954,626470505702733445532591317079),(1955,1139543212379906223),(1956,16980492383),(1957,51343540962837332118279538259043721257),(1958,76471347307691621823561876),(1959,8486511172590022500448),(1960,136355548954721),(1961,132506722295971),(1962,124809201172684),(1963,131956428709953),(1964,1085494517279514744),(1966,810740302104502329),(1967,139102046715944),(1968,16980230172),(1969,262463237855265752723526688774),(1970,139103254085660),(1971,46528111856725516602158624352296443924),(1972,130869946467817217038032916),(1973,732891937726584056802602786824),(1974,125908712800453),(1975,1032501536198000833635782402089),(1976,136343267483673),(1977,1906764406487001300251543007838215),(1978,812120101089511231571163136008),(1979,139104194519199),(1980,139103724757151),(1981,1139530566318063668),(1982,139102046814260),(1983,93091014622876103441031209),(1986,9335169459979681243189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742959,get4 s2742959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af40bf82eb04ed 0x68c21482c5092f 0x218c3dd88090fa2 0x2d4c3fb87f914d6) (w 0xffc2e9892b0242 0x134c3628b5515ee 0x241c524809118a2 0x28dc4e9837b0b42)) (q (w 0x39f44dd82310db2 0x29c036409194a2 0x68c105845f02fa 0x1eec12d825f0c36) (w 0x1fdc3fc878710c6 0x174c495812116a6 0xf7c62886c515ee 0x7d41e78423084e))) (q (q (w 0x30e42d089071492 0x26ec118837b0a82 0x28dc2f4863b1cfa 0x68c24b842880db) (w 0x1eec40487d109ba 0x1fdc3fc8a6b10c6 0x24ac090840716a6 0x294452482bf0f86)) (q (w 0x892162c23106f6 0xd1c18484e900f6 0x2c9436289a715ee 0x216c2c587c50646) (w 0x1b404882c515fe 0x274c2d0890703ea 0x32cc3a388e512ca 0x28dc12b8e7d1376)))) (q (q (q (w 0x1b65068a510db2 0x1b45208efd1e71 0x294473e825504ae 0x26845068ab318aa) (w 0x158c2b2856711ca 0x1b636485d90bba 0x267a048c3ab1315 0xeac04882558f06)) (q (w 0x1e0c46742c58e6e 0xb16162842791c6 0x367424bcde71321 0x17766ce88d48bb3) (w 0x1b2403682c50bb2 0x14b2036c5670ac6 0x1df44e842c581d2 0x1b5c5c5452d93a6))) (q (q (w 0x17a410487211602 0xcbc18d8c6c8bb3 0x1b5e3c08ecc8d93 0x8c43f0452d8a5a) (w 0x343c07483b48f37 0x1fdc564878710c6 0x1f0e1ba83170fea 0x29c43d38ac91505)) (q (w 0x28da538c0e51d1a 0x7c4c286d9076a 0xccc1988f0f01b6 0x153c22d86f3141a) (w 0x1e1c431883f0a9a 0x1fd43fb87f91592 0x16b40e5812110be 0xdcc18b834b1f0a))))) (q (q (q (q (w 0xccc4008484959f 0x21444258799104e 0x13dc51b85df0e42 0x1b9c37586330cd6) (w 0x1054745829d0d52 0x1b143b68a6f083a 0x162c50688f708b6 0xd2c7c289651e1e)) (q (w 0x24ac7528373062e 0x1b9a425c59d159e 0x1f14362876d1d6a 0x3a944b286a10cd6) (w 0xa2c34348518b3a 0x152415288790772 0x30b41ff83550852 0x202c68c8197032a))) (q (q (w 0x1fbc5648a6b0f2e 0x29243a983330fce 0xc5c2ff8a411f0a 0x31f4767428b86e6) (w 0x1fec5338ad70f3e 0x116c242882d1046 0x14fc3198a0d087a 0x1bac53786e7164a)) (q (w 0x162c3e286a90d8a 0x107420a8e8b053a 0x36c07080e9185a 0x28dc39085e90516) (w 0x176c2d585a910a2 0x27dc3a386d51096 0x3a941b9831712ca 0x29042ff8acf1256)))) (q (q (q (w 0x754296859d00da 0x143c45e428b93a6 0x10a415882f50dd6 0x29ac3548809154e) (w 0x107420a8e01053a 0x1f14362876d07fe 0x25940ea828b130a 0x24ac75283731f0a)) (q (w 0x274c52085ff159e 0x2964296859d00da 0xa9627186ea8517 0x3c1c1dcc58b1d2d) (w 0xa9457b44858b3a 0x1aa415887c50d8a 0x1526776896515aa 0x150414589bb090a))) (q (q (w 0x2612145c52d0bae 0x28dc37682090cbe 0x23dc611833109c6 0x162c22b86f305c6) (w 0x20242a6854f0852 0x1fe45358ac9107e 0xdcc53a81210fea 0x1afc7c2872d062e)) (q (w 0x72c2d38c8107fe 0x1d1c6b98ea51256 0x15244dd44858b3a 0x274c1458c81090a) (w 0x3ba2145c52d00da 0x12161bc815b0fd2 0x22042a6860f1a3d 0x1f9c5648a670fc2)))))) (q (q (q (q (q (w 0x168447a45a986f2 0x176e38d8e930b57 0x1b641e780db0909 0x19044e489c317c2) (w 0x4840e385db0c6e 0x70c27b85de8bb7 0x21433b88f50946 0x115c22d89c30b42)) (q (w 0x221c533884d0a9a 0x16b4392873110fe 0x36c774460f8242 0x270c5f086d9079e) (w 0x1a1e31b86411392 0x183c43f879b12dd 0x176c46786870e62 0x1c942d681210b52))) (q (q (w 0x1daa2d4c3790e36 0x176e3a3859d1d32 0x13dc2838e3b1385 0x14fc15886eb087a) (w 0x1e644158ee901b6 0x18cc3988889110e 0x2a9c5378eff079e 0xa7462c86a90d8a)) (q (w 0x39cc2ed84150b16 0x272c2d489151d32 0x16743a38379127a 0x177a2d4c71b0e4a) (w 0x321a307c75d1a8a 0x1752343c691087a 0x1db42c5875d1bde 0x1d7415882a48f3f)))) (q (q (q (w 0x1b1462382a595ee 0x2a9c425cc591d2e 0x162c74b8c470d52 0x26942ce85d70a82) (w 0x106c2ed48518b52 0x16a62d489a510a2 0x18c432e84e908f1 0x340fd81ff1ea6)) (q (w 0x233c27b8de490a3 0x23d40e18e8d0bbe 0x272432485a11386 0x18cc3278c2312de) (w 0x21fc2a68d1f08ae 0x29ac3d6883f109a 0xde453a81210ff2 0x169c64083ff065a))) (q (q (w 0x35cc2ce8e99122a 0x212a327c5a90e8e 0x311c3548aa70b16 0x35cc74c864f134a) (w 0xa2c3c085a91902 0x175c2a087470b3a 0xcca145c52d00da 0x299c2a78a730de6)) (q (w 0x56c3d387a51592 0x1a8432a8e0e8a5b 0xde47378d1e8b53 0x1e6e090879a8c9f) (w 0x35741bb8e370ff1 0x2c6c42f484b8242 0x21e618b83730242 0xe0c279879b10fd))))) (q (q (q (q (w 0x24f42158afe94b3 0x1fec5338e208857 0x1c94398888910fe 0xd34424860e959f) (w 0x2c060e185ad08b6 0x2c044e186771de9 0x2b3c1b88385119e 0xbfc21583ff05ae)) (q (w 0x1c6431b8a5912de 0x4842d088f50b5a 0x262c57f86c7122a 0x270a215c9d1127a) (w 0x25bc33483830f2a 0x1e7c6ef82ff0dca 0x1b1c48a81210a82 0x16742c58c590d42))) (q (q (w 0x299c6a389c28f3f 0x183c37388490cd2 0x2724350879f05a2 0x70c2d685d70856) (w 0x245409085a111ea 0x24f44c58aff0d8e 0x192c567442b93a2 0x27d23cfc7190706)) (q (w 0x1e7c4b789f58eba 0x3d1c1ff82d11392 0x2bfc21589cb1902 0x262c2d689d1127a) (w 0xd32215c9150242 0x19dc42989c308b6 0xbfc10086ed0be6 0x233c07f8cc70692)))) (q (q (q (w 0xffc5678371070a 0x25bc57b8b5509c6 0x48431b8a590bd2 0x272438c8aa70d22) (w 0x3164362874717c2 0xd362ce898b0b16 0x1bb4388826704c5 0x197c131c6290c5e)) (q (w 0x13a4271879f12de 0x272c6408d7307fe 0x272462c86c5069a 0x4842158be10b16) (w 0x16b44e8859d0e8e 0xee21a6c9151316 0x32cc1a689a5188e 0x175c2a0898b13a2))) (q (q (w 0x1df43c0828b00da 0x10ae68b8608869b 0x316452cc4151b19 0x3a64739858b10b6) (w 0x274449e87470b3a 0x1e043be834d1316 0x1e84631434d8516 0x5fc26f80390156)) (q (w 0xbd40d181a50a9a 0x1fe421487bb107e 0x8c43cd8b531012 0xe61bd84070242) (w 0x2ae5358a670921 0x290464082d10c1d 0x2bfc15f86c70072 0x16b44b28a49079e))))))) (q (q (q (q (q (q (w 0x21242d089070386 0x274c4c2837b0156 0x12464958e7d1376 0xe435e83df04ed) (w 0x68c0d2817f059a 0x1fe443187bb0fa2 0x4841188b530fee 0x107a01cc37b080e)) (q (w 0x1c44191863105ae 0x1b8c5908ca084ef 0x283428088bd018a 0x8940018f41004a) (w 0x13dc1a383430052 0x2acc7b388e4859b 0x13a413b82cd01b6 0x29046408d7309e2))) (q (q (w 0x1b1451b85df0072 0x2a9c5f084b509a6 0x1e94424849118a2 0x175c4c2837b0156) (w 0x24ac0e185ad1492 0x1b543a385a1120e 0x39f44dd8cb30b3a 0x283213bc9d31342)) (q (w 0x21242838a671a8e 0x16b43e2860f1d46 0x3a2c2d089070386 0x2832166c96507d6) (w 0xb321efc8bd00ce 0x1b1c73e89bb0242 0x268457f892b04ee 0x27d452042cd92ca)))) (q (q (q (w 0x25941f58e8b059a 0x20ea166c2771342 0x283445e845b0a02 0x1bb403886770142) (w 0x86427183251596 0xd24622834305fe 0x259454780ff198e 0x168448381c30b5a)) (q (w 0x26ec0908cb30b3a 0x1b1425a82571cfa 0x1af2050c9a118a2 0x353c11a894910e6) (w 0x283422d8a951ee6 0x1b544fb86330cee 0xc8c13543eb8bd2 0x1bb417f8e8b198e))) (q (q (w 0x177c06d84f707d6 0x388c3d288491d8e 0x259405088e506fa 0x168448381c30b5a) (w 0x39f44dd84070242 0x268462886c509a6 0x2863a38be1146e 0x197c27484e304c5)) (q (w 0x1b140508a411ae6 0x274c13b82cd18a2 0xa2c4d0892b00da 0xd347a88747069a) (w 0x1f1452c829c8143 0x16746598ea51ce6 0xd344d08f5112ca 0x1c52050c0a10516))))) (q (q (q (q (w 0x7fc25e82638a62 0x10e458e426b83fa 0x4c004800f13fa 0x3a5c3a3826b0baa) (w 0x107c2d08d3484ef 0x21e2145cdcd077a 0x25bc487897508b6 0x23e40e18038859b)) (q (w 0x270c48d8a03140e 0x1fe4431883f0d1a 0xb341188e010fee 0xf6c3f38c768073) (w 0x24044be8edd0156 0xc5c01c89cb1246 0x19cc33a86330daa 0x1c143da40398cce))) (q (q (w 0x214c3cc8a6718ee 0x8241ed8e7510ba 0x25b447989ab0e42 0xe44d28edf1366) (w 0xe633986750daa 0x26644b58a091311 0x168401c8f051222 0x169c1458aa70d22)) (q (w 0x9dc26986c515ee 0x162c2f68e9707fe 0x373433a866706e2 0x150439987371562) (w 0x9da01cc59d0bae 0x2e8c5cf85ed0b16 0x14b20e1c59d075e 0x39408b87290b5a)))) (q (q (q (w 0xe1c66c88471232 0x240078e1503aa 0x3d7c62c85d50026 0x70c1f6858b1986) (w 0x9ac01c85d70a82 0x35ec1e787470b3a 0x3d0c42588428387 0x3c70a83ff15aa)) (q (w 0x3a5c2ea80130012 0x1aa42d0858b1986 0x150413581c3154e 0xe42ce87470bae) (w 0x1aa415886ea8387 0x138c77183bd096e 0x9ae0e186c515ee 0x1b405080391b5d))) (q (q (w 0x255c3948a7084ef 0x243447688c710a2 0x9dc6238ad50f7e 0x169c77180390a82) (w 0x1aa40e186c515ee 0x28413585a1154e 0x70e0508d7b00da 0x162c73686c50549)) (q (w 0x9ae1de859d07ee 0x3c144c487951e49 0x3d744b586d5075e 0x9ac55342779316) (w 0x24d456a86a90b42 0x9ac6bd827684d7 0x232c2d681170772 0x150401c81c31222)))))) (q (q (q (q (q (w 0xe6050806d0bae 0x272a0e1c3750671 0x24a2135ca3f0f06 0xee213bc9150f06) (w 0x1cca145c5410bae 0xa3c20f434d8cde 0x1e5416643eb851a 0x19b41358b5d0242)) (q (w 0x2f3478e8ea91b56 0xdc41d685a107d6 0x16b439987371b9a 0xe403680a104ee) (w 0x3c7475442cd8516 0xfde3c188f487db 0x12de5ac849181ca 0x14b40ad86fb15a1))) (q (q (w 0x12de1e784b709bf 0x28c27b80c9113d 0x6942ef8055017a 0x1ef4424815f1ace) (w 0x71c4208a670f5e 0x259c1ad8736817b 0x17b4394854f0a4e 0x326050806d04d6)) (q (w 0x13c6675878318b1 0x241471383db09bd 0x222c11d450193a2 0x270c4e486470412) (w 0x10bc064860d1526 0x1a4415980bd0a9a 0xfac1a584b7154e 0xa2c1ff83ed051a)))) (q (q (q (w 0x3944b785d703da 0x3b94280878311ea 0x9dc2d68117038e 0x28416684270b42) (w 0x311a05ec03900da 0xf3c4d28aa70d5a 0x39426f80bd1096 0x1684280878311ea)) (q (w 0xa2c1ff85ad1dca 0xb3421381c7022e 0x2f601c806d04ee 0xa2c1f68ed907d5) (w 0x168405e80390142 0x140442583f68193 0x32472e8b41179a 0x45c0e380bd0b42))) (q (q (w 0xa2c1ff82cd084e 0x1b405082770b5a 0x9544c540bd8072 0xe601c80bd0193) (w 0x206c27b86731c15 0x2b5c42689550bbe 0x18ec63b87e70fde 0x2f635c85410bd2)) (q (w 0x2f44b186671c65 0x7541ed8715062a 0x1efc21c84350876 0x3c6618e6507b2) (w 0x169c25e80130012 0x32046c68b550bb6 0x16842ce8747185a 0x1b147bb40bd8b16))))) (q (q (q (q (w 0x105420d82b683db 0x8ec6bd80bc8477 0x10ec25e84390e2a 0x4c3a38009001e) (w 0x39b42ce858b03da 0x1b42ce858b03da 0x260a05ec0390142 0x272211dc96f0f06)) (q (w 0x35d212aca350f06 0x3b9c5ae863308b6 0x218c3e882550e66 0x3b8c1ff8e010fee) (w 0x2f3457b86b90192 0x3de413585d318d6 0x8ec2c5859d09e2 0xa2e05e80a10072))) (q (q (w 0x1eb40ad84911c4d 0x2d046ae811d0ff2 0xa2c6e28427169a 0x3b8c63583ff179a) (w 0x162c2ce84f10ba6 0xe405e80c90b42 0x343a01cc0a100da 0x21743e987990032)) (q (w 0x18ec1048eab1cea 0x6611883170e42 0x2a5205ec0e509bd 0xd9c1b482290216) (w 0x244c53189aa8193 0xace33387328517 0x31da166ca6902c1 0xcee18b80190676)))) (q (q (q (w 0x1e64700842318ed 0x2daa1fbc3170ff6 0x582211cb6916f2 0xf6c07284919df6) (w 0x14065a1848a896f 0x8c400c86db0bb1 0xd5c3808f3a8a4f 0x1b6c445452d961a)) (q (w 0x169c3828e308a9f 0x8c43ca86450a5a 0x1cda2eac45b0e5a 0x176639788c9151e) (w 0x167446181ed197d 0x1e5455888dc8bb7 0xcb42ec837b0242 0x176c2d68d9d11aa))) (q (q (w 0x332446645d99bce 0x17663a18de70bb2 0x134c18a826307b1 0x21cc1ff86bd06aa) (w 0xb244a487fb16aa 0x154c54a88410d72 0x1d1c7b9854d1a9e 0xd2c0a6811d0e5a)) (q (w 0x18e430685ed08b6 0x243a131c97b0bd2 0x24c42d385ad1a1a 0x3b8c1688ac28bb7) (w 0x199c5f08f5f15fe 0x23bc2ed82630bde 0x1d1c36a85d51262 0x16845a68cb30b3a)))))))) (q (q (q (q (q (q (q (w 0xd2c2ec8b51023a 0x68c0bf8c6284c7 0x35a43dd89490326 0x337c3d287f900b6) (w 0x16b420380ab098e 0x281c47c82311b26 0x36741318975128e 0x4743a185a1169a)) (q (w 0xd2c2ec8b51029a 0x98e558897c8327 0x32047718f1b1245 0x14c43c645db985a) (w 0x169c7a2831519b2 0x176c1ff8e2306aa 0x57c3d28a6b0156 0x16743a3826300d6))) (q (q (w 0x1d0c2d08b4d1966 0xd2c5a8811d0e5a 0x7fc37089568157 0x36740558c2684c7) (w 0x2ae15985d90326 0x25b449c8e430515 0x32cc3a38cc916a2 0x207c55889b28327)) (q (w 0xacc055819304c6 0x2ae2ec859d1b3a 0x337c3d584251935 0x14b20c9c38102be) (w 0x2aa145cd510e0a 0x2ae050803900da 0x1e941ff8f150fc1 0x176608e815f19be)))) (q (q (q (w 0x1ae41a88cdd0fa1 0x8c46168af707fe 0x14e459a8ea88bb7 0x174c274849d07d6) (w 0x177c27884f71dc6 0x1f84424858b0b3a 0x9542f685db0b4e 0x1cdc306834b0e8e)) (q (w 0x15408e85d516ba 0x16845a682310bb2 0x19b403680a10072 0x1b42ea8b5d0e66) (w 0x8ec5a8811d0142 0xe40508de7084e 0x16b471142558696 0x3de4771827707fe))) (q (q (w 0x162c2ce84f084ef 0x1ac0af87a504ee 0xe041358a9316ba 0x1b408e82550476) (w 0x2846f38427169a 0x28464180390b42 0x36b2036c0ab0072 0x36cc03640ab8752)) (q (w 0x280201cc0390142 0x286398806d8ad2 0xee211dcd95065d 0x16744a78b4f15aa) (w 0x9ae42f891e84ab 0x9de36282a51c39 0x247c7a585d31d1d 0x29ac440885f0e62))))) (q (q (q (q (w 0xc5c19887e71592 0x162c3e08277135e 0x1c6c392894f079e 0x8244e3859d0e8e) (w 0x9aa152c039132a 0x1f9c6b98a6b0ba6 0xc5c00c83311446 0x23f43e089af07b6)) (q (w 0x1aa42d0858b04aa 0x8241528aa70d22 0x25e42a08a211de2 0x1d1c4ca871b071e) (w 0x9ae01c89c70b3a 0x1bac48f82e310f9 0xa963628ddf1b1a 0x29ac334887f0141))) (q (q (w 0xffc78e8b091dfe 0x9dc4d78231054a 0x1f045118f4f0d8a 0x16842c585a911fa) (w 0x167413586a117c2 0xe3c392871b0e8e 0x253c5158979138e 0x35ca050c039132a)) (q (w 0x1ac62f426b8b6e 0x2862c980a0854b 0x1e7a1c7c23116d1 0x247c1ff85a70242) (w 0x288c7698c811ae6 0x1cc443f8ad7071e 0x1c64392894f0ad2 0x101c44643b98e8e)))) (q (q (q (w 0x288c0e9891f0462 0xb4432e88b51b1a 0x1bac37282e30602 0x1f041dc8a010a0e) (w 0x38744d7858b0eba 0x253c1e78aff0d8e 0x32cc2ce85a111fa 0x2f9a2d4ca2b072a)) (q (w 0x17cc21e82011a2a 0x8c479788550be2 0x128a2ecc0ff0bd2 0x32a432e81b3008a) (w 0x48456785d91446 0x169c2e984e9123e 0x1c645aa8af707fe 0x28042838aa70d22))) (q (q (w 0x1b1470e89af0772 0x271c1ca894f1966 0x1f044bc8a211de2 0x388a0d9c59d0b16) (w 0x2bdc43f83ff0b4e 0x23642b6873116aa 0x1b1470e89af0366 0xe542d4858b0f82)) (q (w 0x253c2ce8cb3138e 0x1c64778872512f2 0xe40508a2b1442 0xee62e98e728367) (w 0xbd4375850f1169 0x29ac404842905c6 0x247c0e0840716a6 0x288c4d782310772)))))) (q (q (q (q (q (w 0x1f043638f4704ee 0x2a9c2c583cf15fe 0x1a844e383950b3a 0x28ac4bc88fd0366) (w 0x2842d08039129e 0x6ce2b68e908143 0xe565358e071481 0x17d2050c5930141)) (q (w 0x16a6326820b0882 0x19245558eeb1401 0x2da22ecca210c66 0x299c56b854d15c6) (w 0x256450045df88b6 0x1b9c43686770d7a 0x8dc11a86a90002 0x2c1c745829d1446))) (q (q (w 0x174c1ff84151ae6 0x38448f83b91b1a 0xc5c774885f01d2 0x1c944a789df0daa) (w 0xe2c36284d30e8e 0x22243cc87fb07b6 0x31a220ac87f15ae 0x9564a7825504ee)) (q (w 0x119c04285070945 0x18cc3248aab1402 0x3cdc48f42779442 0x128c17184e910fa) (w 0x19dc0428507134e 0x105439885691402 0x26541c58255135e 0x1c64392894f0a82)))) (q (q (q (w 0x27bc2144415938e 0xf3c1008703063a 0x21546228e8710be 0x169c2d788130ff6) (w 0x1cc456788891102 0x3d3415f87190e4a 0xdfc2038121074e 0x17c42b48dd88be3)) (q (w 0x3a044d782ff0382 0x3fc1d383f11e9a 0x1f042698277082a 0x1b542d0858b11fa) (w 0x271c510894f13be 0x47424242778b3a 0x9541ed80e5135e 0x73c2b68541132a))) (q (q (w 0xa843ee4255938e 0x10a4381831d13de 0x247c20388c518ba 0x277c15f83b907a6) (w 0xafe26981cf144a 0x1bb451184e31ae5 0x80413a826d110a 0x2a9c1918691068e)) (q (w 0xafc57f8f4d10b6 0x299c0af80351292 0x204c3fd87af10aa 0x2224440887f01b6) (w 0x1c944ef8731007a 0xe5c2b687470e32 0x38744d7811d039e 0xd6362894f1966))))) (q (q (q (q (w 0x99c70b8c2910e1 0xf143888aff048e 0xbfc74587490292 0x28047698c811ade) (w 0x18cc3248aab0bb2 0x9546598e1d006a 0x162c47e87c10d8a 0x167413b88d90b42)) (q (w 0x2842a08a21138e 0xd601c8a2b129e 0x162c123c59d0f81 0x3a2c6f4829c84ab) (w 0x1a84384874b1696 0xef474542678cd6 0x1b1437286e71bbe 0x19ac12a826717c2))) (q (q (w 0xe44a780350d42 0x7346e040358142 0x15b42b488d48143 0x6040be8c9484cf) (w 0xd62c9803482fb 0x271a136c11d0515 0xe451582759eae 0x8c41364035806a)) (q (w 0x8c422d826c84ef 0x92c23a86308517 0xffc744424b8d9e 0x47443f895d125e) (w 0xd62c98034857f 0x35721e2c0d10211 0x1e9462f43d3970e 0x219c1c743f19c46)))) (q (q (q (w 0x265451183f787ee 0xdec01a8de71562 0x288a20ac03912f2 0xa440ad44858462) (w 0x4741be81cf01ca 0x257a2ecc9950523 0xe44e345f196ae 0xd476284148c1f)) (q (w 0x18bc2748af6882b 0x8c4511865b0d82 0xd403581930452 0x105446c811d0ad6) (w 0x15ac2ec41938072 0x2ac01c841511b2 0x23640e7819312f2 0x23f412a8035082a))) (q (q (w 0x12da055c0390b42 0x64e0e783930412 0x15ac0c98cc91329 0x37344bc88d900d6) (w 0x183c05589af1066 0x168447e8a21006a 0x3de41f540ab8072 0x371439983ed0cf6)) (q (w 0x10567718de71b9a 0x1e943658f491c45 0x4742ea815f1446 0x64c4ca881f135e) (w 0x253c4bc839300d6 0x17660e7856b1442 0x15ac1488db31329 0x271c77183ff0bb2))))))) (q (q (q (q (q (q (w 0xa4612a85a111fa 0x17641488ed9135d 0x3b8c1ff841511b2 0x95447e80ab138e) (w 0xe450080350b42 0xa4601a82b30157 0x9de394838104ed 0x2bdc70086b91e61)) (q (w 0x95477185d307fe 0x36ac5118dcd135e 0x247c43e8f64882b 0x26bc511845b082a) (w 0x1ea220acdcd1b56 0x3941ed81cf07fe 0x168412a88fd1dc6 0x105446c856b00d6))) (q (q (w 0x25e417b89950f7e 0x348412a44159452 0x15ac08e85d51446 0x332446c89af16a2) (w 0x28044bc84151bce 0xa4430780ab0072 0xd4055834d006a 0xa466ce8a288157)) (q (w 0x26bc4ca81c30a4e 0x2a6c6e68de712f2 0x29ac1e78f2c869b 0xffc1f583511d52) (w 0x176c12a8ee30ba6 0x73c6ce8a2905ee 0x47411885a111fa 0x271c4bc83930696)))) (q (q (q (w 0x288c394834d11b2 0xd40558a211526 0x73c78144158072 0x23f477180e507b6) (w 0x82417b85a104aa 0x33246ce89951452 0x25e41c98415135e 0x1ca41a688d9138e)) (q (w 0x2ac5108a931446 0x1cca01cc039006a 0x2ac01c834d8cf2 0xd40558ee7006a) (w 0x269201ac0351726 0xd201cc8cf1b9a 0x12f421c40358b26 0x282c31f8a048157))) (q (q (w 0x18f44e544159e46 0x27622eac9d11386 0x48442f85d98e0a 0x15ac396828a8c1f) (w 0x299c22b886a8517 0x8a43d2862f14d6 0x4743968cdf02be 0xa2e322828a8c5f)) (q (w 0xafc53385a70a99 0xb0a15fc11d10fe 0x149a161c7d30462 0x179a0e1c6470386) (w 0x3c9c19d45278b82 0x36341dc8ef28c7b 0x1a361ff8b3a8c93 0x3daa036c56500d9))))) (q (q (q (q (w 0x1a4473a456580d2 0xc06180829c8d5b 0x10be21784310a95 0x3db4009843b1911) (w 0x16742c5800f0012 0x1b3e05981b48863 0x225236dc6b912b1 0x1b261048c770d92)) (q (w 0x2212370c05f1861 0x1e1440b44c18982 0x1b9e57589908dc7 0x1c4634189591475) (w 0x2da43ed82c91a35 0xafa388c71112b2 0x112c24f42bf88b6 0x19c4579449f8ce2))) (q (q (w 0x272c31b89c88e87 0x1d2e00484388e93 0x20723aec45b165d 0x1b840af844510d2) (w 0x11c24d478d839e 0x39401e4795894a 0x144c004403d8722 0x18465b43918a0e)) (q (w 0x116c3fe8bdc8f37 0x24bc1a7861c8f3f 0x6f40af434f95ae 0xbe451e47a1822e) (w 0x9141cd830e85f3 0x1ea61108e0c861f 0x1ef651585631419 0x1e7a3f0c7470675)))) (q (q (q (w 0x15623cfca6715ae 0x1e044e6481f8b7a 0x29146388a4c9077 0x28942de877f0eea) (w 0x28ec50b89cd1076 0x21263c08a24907f 0x33c2425c393021d 0x1574004800f0026)) (q (w 0x1bc42978da10b8e 0x213606d80e515ca 0x114c2c68da519a5 0x14bc29f8da1089a) (w 0x237c40380e51206 0x36c09a813b0286 0x21346e688de90a3 0x285c664899b10a2))) (q (q (w 0x1e0c5124851936a 0x1e6452389030b2a 0x129c3238c5310ba 0x1a1425482870512) (w 0xa1e104872113d6 0x27341438ab11489 0xa1c6d58a30850f 0x25fc6e688df1dca)) (q (w 0x266a143c9b51daa 0x26d442882871992 0xa260838c00850f 0x28ec143883f1491) (w 0x129e3c18a44850f 0x292450389cd1b3a 0x2922254c5730ae2 0x237c6e6883f9076)))))) (q (q (q (q (q (w 0x26d2254c9b50952 0x113469348519b1e 0x207c67f8465100e 0x15d4503852f15ca) (w 0x16f4681895b10b7 0x11ec3398a4490d7 0x293427587790e66 0x36dc1af8c2d0eda)) (q (w 0x222e2978b3f0ab2 0x18344358a49139a 0x1dd44e6486b8b7a 0x1cdc42d8a48911b) (w 0x340c42888df10d6 0x256c2548a250b7a 0x12a614389b5142e 0x17b415a80371281))) (q (q (w 0xd8c35489670ebe 0x1dac5228a4d15aa 0x27344ad877f0eea 0x36dc40385590c1a) (w 0xde59f85bd1a06 0x1d1c15ac88d1499 0x2bdc15a4037806e 0x36dc01b847b09d6)) (q (w 0x14bc2de860d0ab2 0x20ec5124037936a 0xde1438a17006e 0x17f415c8f090d65) (w 0x301c5a28aa719f6 0x1cdc52442b596c6 0x3da201bc03706c7 0xc541ae885d109a)))) (q (q (q (w 0x1c84104896718ea 0x25fc1b88a310bda 0x17f61cf899b0746 0x2932253c667094d) (w 0x18cc25385fd0ef6 0x20fc4e6852f0e66 0xa1c30689b5142e 0xeca253c8df006e)) (q (w 0x1cbc3ba877f1982 0x2440343b3939a 0x222c52445fd801e 0x16f44da82570766) (w 0x165c2fe43b3939a 0x17f62de8d031a0a 0x30b4354c35f15c9 0xe8c5248775149a))) (q (q (w 0x16f430683b312fe 0x17f21d9c9b5139a 0x2fcc2de8af709d6 0x129c1d98a248bfb) (w 0xde1438a17006e 0x185c22b8e2d1091 0x1c6c398887f15ae 0x266c4e686430e46)) (q (w 0xe941ce8acd1492 0x26d4342868306e2 0xecc39b883e8767 0x129c2fe8a24894f) (w 0x2892253c9b5026a 0x129c1b18d8f1656 0xa1c25480370766 0x2dda01bca17136a))))) (q (q (q (q (w 0x2b6463a42878d82 0x1c8431d82091512 0x8ac11743638d06 0x1e640f78330845f) (w 0x283a1d9c3170ff6 0x129e5168a39115e 0x136426b87010a95 0x15742e7847a8953)) (q (w 0x4641ab44d98ab6 0xc5c06f80e7045e 0xd44e2411986ee 0x17f63bf8a1a8a97) (w 0x1a160fe81ff0e29 0x1ace1cb83851349 0x201e0eb81c51141 0x17b241dc71b1d25))) (q (q (w 0x13ac375461f8c3e 0x21262dd8d2c907f 0x2136270800f08f5 0x182a428c0030289) (w 0x28aa338c44b0ce2 0x18a242dca550eee 0x9b2435c6cb08e2 0x222e396823708be)) (q (w 0x3392446c0911341 0x2ef2028cc2300a2 0x165470c43e587ca 0x10e42ac489f8b02) (w 0x35842ac4903886e 0x2bc413049358e66 0x153249cc2f500d2 0x2506533892f186e)))) (q (q (q (w 0x342c4ec85770e21 0x135c42a8a6715ae 0x57c28087a70f4a 0x17a4306856b0df2) (w 0x42c26bc45b0c72 0xf4e18b83d28aef 0x2b245338a8313b1 0x39479e87a70f4a)) (q (w 0x264a4a3c3890ad6 0x199c6c2495d806a 0x259e3bc896892c7 0x1f2c4b48ac90fc1) (w 0x19b440c8b0f0ef2 0x8c431f82f70e66 0x210c6ce884712c2 0xe9440a82db10ee))) (q (q (w 0x7fc1b883ad0756 0x340038011105e 0x1f863bc896085b7 0x1a1216dc2db0e6d) (w 0x25a4342c7470a5e 0x20bc13187e11337 0x98e0088007001a 0x2bdc4d3cd250abd)) (q (w 0x27ae39985d1025e 0x11f431e866712a5 0x27ac48c841f080e 0xa6414987470e66) (w 0x20541b882db105e 0x210c1d58877075a 0x340038737074a 0xa4e131860d0022))))))))) (q (q (q (q (q (q (q (q (w 0x31dc4a986670fc1 0xc5c5be87f51592 0x269c3b3429987ba 0x29ec53b85d10e16) (w 0xdc42a08299121a 0xeac43b83ad102a 0x3400383a51086 0xa4c4b487330022)) (q (w 0x210c13182310e56 0x1cdc1d683a5102a 0x340038011105e 0xeac5e5426385b6) (w 0xe3a0fec1f903fa 0xeca149ce0119ba 0x219c08f806307ba 0x108c4b484050802))) (q (q (w 0xd4149838f15f2 0xc5c1188d9d1036 0xeb41d288151086 0x20bc4ad873706e2) (w 0x21dc39082631296 0x44003800d03fa 0x11e47ac895680c7 0x196c316862b0d82)) (q (w 0x7fc0fd806312ae 0x18e006896504c6 0x259403182b312a5 0x47e01a896880c7) (w 0x98c4a580630fc2 0x4441788c712ca 0x20e20fec00d000e 0x98e4b480350d0a)))) (q (q (q (w 0xa66008800d000e 0x7fc0fd800d1cad 0x20bc3ba829883f7 0xb6e008800d000e) (w 0xece01a877512d1 0x20ba202c5bd1891 0xecc41746858eea 0x7f400680070022)) (q (w 0x1f863ba899a8767 0x1c008882f1072 0x7f60fe83b3001a 0x2bca1d9c6430e61) (w 0x20560ff81f90cd2 0x1c2c362847b0ac1 0x11ea43bc76b0eda 0x1ddc08f48c789c2))) (q (q (w 0x20e43bb899a823f 0x340088007023e 0x1f9c79487ec823f 0x259c417494b862e) (w 0x164c00680070022 0x391a08fc11f129e 0x161425e495383ae 0x16fc63944bd8b22)) (q (w 0x47c21b84048b7f 0x101427887c0880b 0x47c25c84af0966 0x16c44144058daa) (w 0x97418d831905ce 0xb9e1048d0f161e 0xd4418877918b1 0x12bc25984051976))))) (q (q (q (q (w 0x2bf2278c11f0972 0xc8438a48838cda 0x256e1578bf492af 0x25962e181e11ae1) (w 0x18a24b3c5bb1b6d 0x1c243a6874f02a6 0x54e6b986bf0cbe 0x1bfe37b86ff0aa1)) (q (w 0x11c438a85830025 0x14cc1e4499b8bd6 0xd452a43c99c2e 0x27ae01a8e04934f) (w 0x14fa4f7ce3915f9 0x4c439f49f581fa 0x33ac00484f08e7f 0x144470d801313fb))) (q (q (w 0x3684018853e9413 0x174394879e8063 0x1f3c130479f80c2 0xa1e23882868f9f) (w 0x28f611885e91715 0x2d6a25bc1cf096d 0xc5c2f84a598462 0x29a62258df68be3)) (q (w 0x29c60ed83dd0921 0x47458187e902bd 0x29a65348d8894f7 0x3412555c2f71db5) (w 0x116c29645c98b92 0x2132296c72d0462 0x21362f385850b22 0x2ace27584ef0abd)))) (q (q (q (w 0x22561c06b1989 0x2ea2566c59f0b1a 0x15d470f4acf88e2 0x34406b819a95a3) (w 0x3941f3832e95b3 0x63e2c0818e95c7 0x1112575c53319e5 0x15c46174445897e)) (q (w 0x27d622689f495e3 0x17a44a2823115b5 0x11044a54adb8c76 0x1cac18b8c7715b6) (w 0xb4069843695fb 0x101c1b98a749603 0xd7c3108bf2960f 0x18862de876b0ece))) (q (q (w 0x3494586c35f0ed9 0x1c2c6e88b3f103e 0x1cdc2de8a930c42 0x2c6e3bc899e8c43) (w 0x268c1af876d126a 0x1c2c6e88747167e 0x24d639b898b0b7a 0x1cdc49a86a90ed5)) (q (w 0x15ac3ae46a98b7a 0x12b425a85a48ebb 0x10342328008926b 0x138c2648e6c881b) (w 0x161473644e38afa 0x16442dc85e70a16 0x1de44d145b983c2 0x2c863338b1a963b)))))) (q (q (q (q (q (w 0x1cbc590888d0e6d 0x22342c989a2911b 0x5a453e488d8e66 0x2ba439b48499092) (w 0x27c44c8806915ce 0x54432d86731332 0x38f44b5888d132e 0x229c17a87331d8a)) (q (w 0x29f62c88e6c8cb7 0x2c72590c5b70b82 0x1cdc4cf80910b26 0x2c840f9865a963b) (w 0x2c740488ec512d6 0x29ac67e465b8e6e 0x97c22b87c90abe 0x2644118806915ce))) (q (q (w 0x1ccc6ce89990c66 0x101c32d89931562 0x1cdc0488ae905ea 0x25ac71e8911114e) (w 0x2c7476285b903e6 0x2c84446899702a2 0x16e673386308123 0x1aa432dc7831329)) (q (w 0x196a446c98b075e 0x267c4c5888d0122 0x1cdc39986670cde 0x2bdc2e68e6c8cb7) (w 0x33ec55386dd0b16 0x16841f58f1d07da 0x1cdc39983a51af2 0xada36ec65b1346)))) (q (q (q (w 0xf0c1f58d970272 0x162c38a83ed1cda 0x198c2f685a10b3a 0x1ccc3a383af0cea) (w 0x196c29789a30e6e 0x187c2ae42b78dba 0xadc1ad835f0e2a 0x268c39b87330e8e)) (q (w 0x3dea15bc65b0a5e 0xadc6168ee30b8e 0xade4d1895d1346 0x240a16ec2dd0539) (w 0xd6e680813f0272 0x332a1e1c0030211 0x145473643ed878a 0xbd412f461f8a16))) (q (q (w 0x156446385e68cb7 0xada36ec5bb12ce 0xeba446c98b0ef2 0x267c04886a91af6) (w 0x349440f46a9911a 0x16f4453c70b1ba2 0x1bb415d82dc92cf 0x244216ec3bd0dde)) (q (w 0xc741174ae9822e 0x82c49f8c96963b 0x2c86558899e927f 0x23c2595c513178d) (w 0x1a8c7154b2f8322 0x18402e878a966b 0x1dcc57b89a280bb 0x13942718593132a))))) (q (q (q (q (w 0x14423c40619efa 0x1dc44d144e39846 0x187a59dc99f00c2 0x265259dcb3b0b0a) (w 0x1844d18b3b0ee6 0x2cee5378a6480c3 0x26225a0c5851329 0x45c08e89110836)) (q (w 0x2d0430f8b1a9223 0x26844ca898b056e 0x138459d461f80c2 0x1c3c441498989ca) (w 0x187a441cd890896 0x268415b898b0ef6 0x16d4717406180c2 0x14746da461f896a))) (q (q (w 0x1fe03f8d368a3b 0x179a143c655050d 0x11dc2ae406180c2 0xca409d836a9637) (w 0x1d4234849e9683 0x2d0e17a8ae6893f 0x10da5a2c77b1329 0x31246de8ae501a2)) (q (w 0xf0e00583c29697 0x29f25a8c74d1b85 0x1aa439b4a7d8b0a 0x1aa615b898b168a) (w 0x128c19588af1215 0xeb44734b558a36 0x1d3c7454b57930e 0x12a25acc6ed0ece)))) (q (q (q (w 0xac449344a989aa 0x39447d43bd877a 0x183438844d591ae 0x249e00d84428e23) (w 0x2cf25adc0351831 0xf5a274c47909d2 0x1e22089c10d0226 0x385a1ebc4090806)) (q (w 0x2bc0d0883102f6 0x312427a81490146 0x186c35c845700f6 0x1fe443187bb0fa2) (w 0x101c26381150fee 0x6ec0f1892d13aa 0x161471485e50bc6 0x1cac11885e90b22))) (q (q (w 0x261c31d8cc9137a 0x379c4738a931486 0x6ac3b6417b9552 0x2b5c3e886b909ea) (w 0x97c57387c908ae 0x18ec11882f503d6 0x275447388bf00ca 0x261c71e8de702f6)) (q (w 0x16546648aa9137a 0x161471485e50bc6 0x5ee5498a430b22 0x39403284b1148d) (w 0x287a0d0c2f50412 0x24b442484b190fa 0x37346978737137a 0x18ec17a81a111ce))))))) (q (q (q (q (q (q (w 0x6865498a430732 0x5f23c4c34d130d 0x65c0ca801d0986 0x21643cb8707128a) (w 0x291c3f687ef0f0e 0x78c473892d01ca 0x8240d088bf03d2 0xf6c3c483990c76)) (q (w 0x5ec52189a313aa 0x6ec4fd8a4d1526 0x38a426985951212 0x1c520bdc5910b0a) (w 0x17ac19085331646 0x5f614782950022 0xaec0cac0f3068d 0x92414e821f0c0a))) (q (q (w 0x5f400883210bd6 0xdbc3b187148343 0x18ac19080d101aa 0xd1a06ac5eb0342) (w 0x68610f86050576 0x3540d085790539 0xc842f5801102fa 0x258440a81fa81ab)) (q (w 0x2d7c21a417d823e 0x10dc11081fb8c0e 0x17ac3158629049a 0x20da261c17d01aa) (w 0x7ec11084f189e2 0x68429d86068af3 0x1d8c56a8715043e 0x934316804f06de)))) (q (q (q (w 0x35419085eb0af2 0x130c35f84c302fa 0x10dc35f862882fb 0x3540fd85790442) (w 0x47c72440d58bd6 0x35630685ef01aa 0x5f406a847716fd 0x47c4b040d58bd6)) (q (w 0x5f63578ad4823f 0x27120d0c5351625 0x10da0fdca1d0efe 0x10441b7804f026e) (w 0x10461908221043e 0x195432b8b5b14a1 0x195450d89d101aa 0x1dfc4f544c381aa))) (q (q (w 0x130c06a86550cae 0x130c06a865703f6 0x274c2a58d4c83f7 0x35432b84c303f6) (w 0x15fc268800883f7 0x10440c544c38f52 0x11440be86090b3e 0xf241b7899b0b06)) (q (w 0x130c21b813b1c2e 0x11dc238852f0e2a 0xc842f5862503f6 0x5f606a8655023e) (w 0x160c2cf85d10315 0x7ec2e6801283f7 0x385c1e485610b06 0x14bc38a817d0276))))) (q (q (q (q (w 0x20da0fdc5eb0642 0x1344456436f880a 0x8843d483470eb2 0x15843b086308793) (w 0xf22202c143049a 0x7ec1b743c9820e 0x14bc38a84050792 0x35432a83210bd6)) (q (w 0x15d44ff417d82fa 0x7ee6068a1d04ce 0x23a21b7c9eb1439 0x4c45fb43c9838a) (w 0x353460c89d0880b 0x152a23bc36f0823 0xdbc23b80350bfa 0x35432b865502fa))) (q (q (w 0x5f62088e0481ab 0x10461908ab513c1 0x31223bca79181d 0x28b2261c0b30a1a) (w 0x14d661a8a290ee2 0x180a29dc85b14a1 0x11d46c3454b9eda 0x16341e1424d849a)) (q (w 0x12ca2c1c5310a7e 0xf622fec0ed01fa 0x2b1a304c5850b22 0x3947274625864e) (w 0x1b8408d878a8c53 0x27440a9896e8237 0x37ec5444153927a 0x1572316c7230842)))) (q (q (q (w 0x164447b465788f6 0x3d4c08f46af8b0a 0xb6c031811e8dc3 0x1d6640a811e80c7) (w 0x1ef212ac59304a9 0x7e4580476180da 0x7ee0a881fa8ec7 0xa2a00cc3750031)) (q (w 0x19a4595428b8702 0x1e262e08f1e8ee3 0x12da3d4c5cd1311 0xe1c52344b78712) (w 0xece39183b28f7b 0x1d721f2c71f07c9 0x1cac56d475d8c8a 0xb761de82dc902b))) (q (q (w 0x2cea41bc39312a5 0xc5c1da48498b9a 0x216e3958a56876b 0x12ea456c38112bd) (w 0x95c0e144bb86ea 0xf4e1bb83d28387 0x2bf2254c7290951 0x1914561495386ea)) (q (w 0x1046741841092bf 0x6ca4b0c42f1589 0x37c75f41b38e4a 0x9b6394826c9313) (w 0xd3a01ec71b0079 0x15ac475434f8e56 0x266e31d8a3c91d7 0xcea296c6450a59)))))) (q (q (q (q (q (w 0xdd431e433b86ea 0xb0e31d82c28c7b 0x1e7a51ec37714f5 0xdd40f7479f80d6) (w 0x1b2656486c883df 0x290a3c6c42d0f19 0x28e2523ca0f0c82 0x321252bca430c6e)) (q (w 0x112459a4a7b8a36 0x9ae3a6826a9553 0x2b52561cad51825 0x192c4c34ac585b6) (w 0x192c4e44adb9472 0x192e56d877512de 0x1afc267c4cf163d 0x146c319864b1cd6))) (q (q (w 0x2c8c167862a8c97 0x142c27a42cf8e12 0x2b6e1468bfc8c57 0xcca57ec2a10be5) (w 0x2c0618b83770e3e 0x2a0212dcc7904b5 0x21c2540c71f07ce 0x36da589c1290266)) (q (w 0x164477c4b2b8b7a 0xea46c84b358b0a 0x2cf601a89089677 0x111624584450911) (w 0x42c0968a591379 0x1d342648e28825b 0xffc6c08add175e 0x18c4521448983c2)))) (q (q (q (w 0x2d5c27284e11c02 0x1c243a687371c52 0x16147144b5d82a2 0x13245ae876709ca) (w 0x2c2411485c515ba 0xada244c72d0912 0x140444b5d9bce 0x17f40d88171113e)) (q (w 0x139c2868d8112ca 0x398c2f084c91c52 0xeb44b481e10b0a 0x3124258489f8e6e) (w 0x142c28684e11812 0x16142ca8e291212 0x26f449685e10992 0x27540a88b571b9a))) (q (q (w 0x12c639b83ab1346 0x1ccc39b8679075d 0x178619681510696 0x1406884551719) (w 0x12b436e81a9028a 0x36dc6928d630eda 0x16f41a58b3f0ab2 0x1ccc331866f02a2)) (q (w 0xd2c39b83af0a5e 0x179a36ec151065a 0x35e439b81690962 0x2dae47385bd15ca) (w 0x1fba2f0c5e10db9 0x1ea42f346dd98ae 0x6a41f583fa96ef 0x1c343a785e7068e))))) (q (q (q (q (w 0x1d9c3b680310f52 0x16146928abd1c52 0x36f419e85950b22 0x25a42978c4915ca) (w 0xd2c39982b70b7a 0xcf64de8b6b0bc2 0x1d344b3840d0ab1 0xd7c3b5876d0e16)) (q (w 0xcf42de87330e6e 0xcf64b485bd15ca 0xcf22f0c4c90bcd 0x19c45f433d8b22) (w 0x2dae2ca890892cf 0x283c3318a43128e 0x268c4ea834d0e66 0x287c5ab811d0752))) (q (q (w 0x1cdc1d189bd067a 0x15ac1f8434d930e 0x21f21f8c40700d6 0x2d5e48481e916f6) (w 0x16dc5bcc5911c51 0x19346e44b7b8b82 0x2e1e1ff8dde96ff 0x2c1c496812d0911)) (q (w 0x2d74396834d0732 0x2b742ca889e825b 0x14fc35c8a6e8913 0x18cc22d861d08a6) (w 0x1cdc3998a0f02ca 0x5c1da8a391dce 0x122409581251062 0x8c45ae872d0b8a)))) (q (q (q (w 0x1fdc4318787069a 0x2dec2f34017825a 0x1cdc2588169025b 0x1a425d8a388c3b) (w 0x290c45f8dab05ea 0x226c00b8821141e 0x16544ea88311cc6 0x2b7409581250b0a)) (q (w 0x1ccc30e89bd0c66 0x287c5ae834d1b9a 0x12c40964017867a 0x2d5a092c0170912) (w 0x24b44ea812503ca 0xd346e68489137a 0x5c19e8a1f16ba 0x325c345822e802f))) (q (q (w 0x283a092c2f70c8e 0x2ac46ce8a430516 0x337c3848d98825b 0x13940e783ff0ece) (w 0x38a44848ddf09c2 0x179c52185850b2a 0x1ac2b5828b0b22 0x4741a6839916f6)) (q (w 0x5c473833d143e 0x398c2938e288913 0x122450785850b22 0xd5418e81248913) (w 0x1b2c71441259876 0xffc3b5876d0e9a 0x1e1c51c8b99024a 0x1e943d58dab14d6)))))))) (q (q (q (q (q (q (w 0x294c0af8a4305ee 0x2dec2b5828b0b22 0x287c396811d025a 0x27ec526806b067a) (w 0x5c473834d0732 0x28e2092c4890376 0x283c2448ee702f6 0x36745294125824a)) (q (w 0x5ee19e8a1e825b 0x122603281d71661 0x2b2468780e70769 0x1fdc43187870fea) (w 0x4944ea44b186ae 0x149e2b585f0824b 0x17c6186870d1539 0x18760928cc91379))) (q (q (w 0x20864d180e516d5 0x33244d1819316d5 0x28e400b88e700d6 0x26f44ea8a0f069a) (w 0x15ac0bd489f824a 0x5c4738a0f113e 0x73c1148b94913f 0x106c4848f3501ca)) (q (w 0xe647608595061a 0x4944de89d505ee 0x15ac30e89a3069a 0x2d5e00b88e7141e) (w 0x251c0c682df1bb5 0x1d343a7876d1486 0x171420d8dab1212 0x5c4738595061a)))) (q (q (q (w 0x26f444f89d5141e 0x1b545ab8005024a 0x111216fc61d1346 0x116c3fe82330dc6) (w 0x20a42b78dab1486 0x1eac1038a670f0e 0x71462f87cf0f4a 0x15ac16f892d022e)) (q (w 0x239c035839913f6 0x283c32885ef002e 0xd3444f89d505ee 0x5ee0bd861d1346) (w 0x227c0bd82b314a5 0x2daa096c12d02f7 0x239c1a683991e7a 0x118a16fc9d5002e))) (q (q (w 0xc6c539866500b6 0x325c13086fb0e0a 0x1e1c6878a4b05ce 0x1e943d58ac914ce) (w 0x27ec52682df0f4e 0x4b432382f708fe 0x2754104801711ce 0x16e1a6839902f6)) (q (w 0xd3416fc7bd16d5 0x8a46ff42e793aa 0xb9c3f687871622 0x16c0858117125a) (w 0x26f44ea801711ce 0x16e1a6812d024a 0x30aa173c51d02f5 0x355c34b869507ae))))) (q (q (q (q (w 0xf5e3908209128a 0x1fac1eb8d950f79 0x165452189091136 0x55c173892d1526) (w 0xbe464b8261117e 0x239c1cc8a4d0f96 0x824323847f002e 0x4b40bd89d505ee)) (q (w 0x2b2416f4157869a 0xd3450f805b02ae 0xf5c3f5405b93aa 0x24b4521889b038a) (w 0x325c1868a930b2a 0xcd43f6878710b2 0xbdc02d83150e1a 0x191c104872113aa))) (q (q (w 0x239c1a68399149a 0x11fc09289bd002e 0x5ea02dc12d02f6 0x16e02d8a391dce) (w 0x26f402d8cc9056d 0x239a02dc33d024a 0x332402d80171042 0x2e3200bc125137a)) (q (w 0xe6c577405b88a6 0x2adc0bc41258642 0xb0421f869e825b 0x28e421485f50be6) (w 0x263c1e78201141e 0x294c5ec8bcb13d2 0xc54381831d0efe 0x101c1aa83510dea)))) (q (q (q (w 0x36fc027872706fe 0x22243fd88131062 0x55e085888110aa 0x2f2c57582010799) (w 0x287c1bf885f0e06 0x4a44de8a3917de 0x55c09383250626 0x7840f28163125a)) (q (w 0x22243fd812d0376 0x4b64d1888110aa 0x55e04289dd1d4d 0x266a0bdc1e102f1) (w 0x1af420782f3040a 0x21d440187dd0906 0x43c7878b058e 0x2bec1a886190f22))) (q (q (w 0x1cb45358ad7076e 0x1daa000c5e90462 0x228a160c74d0b96 0x49c6df42c78f1e) (w 0x3adc4ea42df824a 0xb9e1d38017145a 0x295a16fc2df1379 0x2d52179cc1b0c96)) (q (w 0x39ec267804f0d7e 0x283c33b8e6b0a36 0xbcc09687310ad2 0x2fbc3c08a2d02ae) (w 0xcb44ea898f06fe 0x5f452a8725074e 0xb7c1a5814f05ce 0x3a2c24a412d8a82)))))) (w 0x38d41a4832315b6 0x3934095807d0432 0x25a416f834b025a 0x4ae173817d074e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,169904171343680903468113975956262015715228625947328081498650755076),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,138555177050236),(12,3984960646211910934569),(20,125355601207437),(23,64684800195310100008870021),(24,1049454175321366676),(26,2072663),(27,7181353014),(28,136893493067800),(29,59488916131983744046680402108340305943),(30,2454463747326441646688199405412374),(31,128450951049373550557331463),(36,1035923583082487951),(37,1035941177416278159),(40,132506655170695),(45,125908510998661),(46,14647043593583743614985),(48,1013431974029951028),(49,1335449),(54,1008916275814670423),(61,936859236700397701),(63,7785431311701242953865),(69,900812294652559497),(70,131953274978448),(72,1121520014354227252),(78,56825896815999337094086789),(80,693273021061321328070676889617),(83,389300641935207681905832873525591345864708),(84,389300641935232441916208542080267184160785),(85,65894242622850078675615876),(86,62870046294216368882516103),(93,113260906135695),(94,15620214017937585642841472216328249366),(99,72845455256526777146785932),(100,31572897316398679266729650016733552713),(102,886396201694690895436865437737),(103,124824616366432827151122451),(106,127008962437301),(119,6678405983748827086872),(122,7416419867934143488133),(123,55617266207344130883035289),(135,68915449876284992429301785),(137,2150098845719631791801134525636612),(140,4427119891651573693960647503465179189317148693),(141,540414923435370218672915406966763999666194),(143,1966243),(146,824258248953725061),(149,5111615405497314206497066867195991),(164,963870386419859607),(166,1491011),(169,1040453567229984808),(189,8301863582922177675400),(190,16913465584),(193,10404391531424638009371),(194,968373436358566035),(195,6678505075586893078685),(196,67103463518288104782012566),(199,102265185853586),(201,250090486701993780275893706760),(202,846776247694688403),(208,1139534965237276850),(217,2454458795566247625189201516109844),(225,35667481106718509660282921),(246,139104395845791),(247,421967749017621098016838501415330152333316),(248,93393873249063318258499606),(249,1085491220153835665),(250,548888),(251,1121500773102297223),(253,1117010368754556953),(254,1335320),(262,93091014645394101443641389),(264,3434472668208656014158568672651578567322386438),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(279,2150098843603716459575852614696964),(284,262460819745340580137078677510),(285,13171245515396144726036),(291,1139533865658466400),(293,1040455772629491847),(294,1040455772629557383),(295,819750800968704134),(296,4665444488107986224187216522969223),(297,1035923583082487942),(298,16980230240),(301,421999318811389578267941264858316764659748),(305,734167012603887740),(307,900803496478711895),(308,107599010140683813456879657),(309,132506655138011),(310,2109625641027444592700574591664153),(314,131956428709984),(315,257522661258232982507327135769),(316,33854018603818425759678508),(323,1085494519158989007),(324,1031425481885761669),(325,3800421132487614603289),(328,1121519466007363680),(329,255046176679795871702692831273),(331,93091900318794869966807076),(332,1335420),(333,277331515939669825596911108140),(334,102266259734690),(338,5679292592766212039651323606720537),(340,107598678058756990325727277),(342,126034501461787381667758092),(345,16712081637),(346,9335173998771600531618),(347,136901278269492),(351,7646725943237937982812270396629017),(352,14698397855),(353,71951726661730808367842515239909629993),(354,93091014604860055328366597),(355,3434459057080132688472545014616032333994704900),(358,17281748995341499459411999600389816328),(359,75868876875959185482023074),(362,122058542817455),(365,1335417),(366,8892375593003582464162),(368,71937838568131166416920721),(375,9335137994714801275044),(382,277330607695589446404865884176),(384,8892168410377017901201),(389,1035941177416278183),(390,137454054465695),(391,1040435979809628329),(392,15089936610131060293671),(405,1035945575865442438),(407,11363464596172608667668),(412,11274756136),(413,762647537981720837778584281129),(415,1785012994253444884350391602585608),(423,8376907544552654404374835960995895),(424,11437260579666835849238),(428,819741999438700567),(429,8523395679379462021252),(433,35667259745789626152296489),(439,136355549724792),(455,108202661339699891323461673),(456,1085487370991116421),(458,8377249254085287559378848803184665),(460,15099961385),(473,113643491678315167663718441),(474,886454532439467932373360123908),(475,8376927355219875934825392908984358),(476,132505044115615),(477,130870721258093759498174490),(478,105016045478050),(481,810733705035423879),(482,6641530511650326749316),(484,5829873724570430832665),(485,53199193175658590463164552),(486,107601666485341776270606372),(488,14905446628856040955950),(489,287228385538451353318900047892),(492,981897982156013608),(495,9150485859658302169097),(498,93091900048575593386975273),(501,105015575683230),(502,564564133899171536574528807044),(504,1906761926375387212947257202827289),(507,2089338279360887794499808446029865),(508,138551150149788),(510,123153691844704),(514,8523224525002509590663),(518,8043748802220925706402),(520,828762948898046100),(522,1080990367828746281),(523,137453853335751),(528,13208413748962578186278),(529,2089338279360887753965761592606728),(531,131951596675096),(533,71335072983965762309210276),(535,12618104422856315822147),(536,1139536613632090276),(538,887298196832829572),(539,896305396087570564),(540,950348591616016516),(541,124804368744580),(545,1459208065542299652),(546,6653432566578965880624837587697668),(547,945868635180155013),(551,8560320698774204096645),(554,1026932878649892996),(560,107899876279781799720288264),(571,131951059410985),(572,963883583378350214),(573,1035941177416278150),(574,1139542662556663982),(578,8486511133003174191143),(580,17281748958198159534392939240327659537),(582,67103020796430335752716433),(584,1785000614852978234564148115701768),(587,1121506268646277172),(591,8449545648294411444359),(595,76171218578922891765350472),(596,886468435123296014099766976591),(597,15053020595190753755202),(599,923326993851793540),(600,160630393045790721424480726408645058961430),(601,932334193106534532),(603,26598766346961997491544072),(604,986377388634980484),(605,257522055762161382530610438152),(606,15101182115),(608,299612623073555765219203416100),(609,68009715098090362155139208),(610,126035128835749417312296977),(611,11437274089914821238809),(615,76171219038349435975893189),(618,7895909108658213396501),(619,1393949038524403711302006833300558317315342344),(620,69521167673658756234920070),(621,127008962584740),(622,13208332683068297371689),(623,15620214017937585642841472216059789332),(625,8892371100950370828488),(628,9224335917139552092294),(632,131951194325124),(633,13872496534515737878569),(639,2150190453584585897409895756611588),(640,17281748995341499459411999600389832712),(654,123708548309137),(659,19275570689272970578952772159350710292),(662,2089306092919866334079714331009046),(666,138554573062265),(669,1135043461647171704),(676,9335169526508591439992),(677,8707908163813708087502),(678,12617996333166656798742),(679,8458044610607422867242098339684372),(681,1906764406486890619787100750528532),(683,9224389972980537901207),(690,732891938021772502625274855441),(695,732891938021772498227228360729),(699,1683876422283803795685861525340969428261740552),(700,594281345004146879235148103814),(701,15385147559110341443610),(705,986396082614501511),(724,107598678045244540498288645),(725,16979066908),(732,1071983719806976166),(735,123709488029855),(740,120410952949910),(746,1080990367828746304),(748,103366958002694579468787734),(749,626464759061875204554702004246),(750,1121528808567537688),(751,68625127698903209223923271822048157769),(752,123709957972128),(758,15436906723),(760,1013411083510341782),(764,309521886043808464727020372004),(766,932334193576419462),(767,136354877857879),(772,123708883927080),(775,56830784621824533255351301282092998687),(783,1035951624051941576),(784,9187528014429228294327),(785,6789217058628868055173),(786,860288146155643045),(787,1076477972511776935),(788,693273020434118518765669982216),(789,72846562295392469364818062),(790,7424248316578778289887558092046406),(791,323987365606065701964321156655131144691720),(798,626473221542612510257459929129),(804,1085481321193816223),(807,299612924825390811113144623135),(811,69521167673662057521266822),(813,732891937726584056802737004552),(816,9187550532426693943479),(818,2150190453584401461496005454520324),(824,1062975419631083684),(830,9150634525732254580777),(834,657599221734547577),(835,107603142589665840122880101),(836,32702415023542671729326757736682542253991788879876),(837,732891939054790170753278222344),(838,7449862207),(839,108203325431501441642864647),(846,596757225119557095734436561030),(852,136903627538484),(854,107603142224867123278454820),(855,136354543026296),(856,1135039063399366860),(857,100063678767129),(858,1135039063399170220),(859,1135037413527748780),(862,1648379043718479918),(865,8892375605650314879142),(868,69288118900974379831655920396889563142),(871,67103020796430335752749201),(873,138004615635100),(875,136355548766273),(876,1139543212245459092),(877,13208945173718608044105),(878,93391585744695292663595016),(880,15571148963),(883,7379386719812851236894),(888,14430101654),(892,1906764406486890619787100750528520),(895,12618126937555850543126),(899,732891939128536606404528775175),(904,59485224696296771090072243376925253698),(927,824258248953766023),(929,1031448572972048548),(930,9224421497627167219846),(932,1035953266741813312),(933,65894242622850079749456006),(936,1017933926738911410),(940,15369576611),(941,100617461948569),(942,99135717629532080812924953),(944,1117015866312695895),(945,896314743211597958),(952,1085493418036633776),(962,1751936540138848260),(963,3481897),(964,127008694231247),(966,3122240455364328326657720545377612233307267080),(967,1823994134176776196),(968,1842008532686258180),(969,7748447747163028619411),(970,1044949476249731207),(971,3514653),(972,3547445),(973,812120101569158100485778120709),(974,1769972931565568044),(975,68623504908040331697814292930874253321),(976,693273021577830163234324422664),(977,124826092160020613624643610),(980,14430118095),(982,3514649),(983,3547417),(984,3318043),(985,3416349),(986,103366958029716727928602697),(987,3383583),(989,3514655),(990,93091014645392451370721300),(991,92363339276341),(992,1008926177124515936),(993,93997782959210404992327709),(994,139104865599608),(995,3350823),(998,3449129),(1000,13208364209366676987945),(1001,3547433),(1002,126035017979635242799349786),(1003,14352044320389790793794),(1004,1783483730447679532),(1005,14499618272979467206722),(1006,1819512527466643500),(1007,1842030525603495980),(1008,118208439722049),(1009,127008492937417),(1012,2531609),(1013,1318510146938183532983522861252628),(1016,943342954769967026144683524116),(1017,84931318742799567664070676),(1021,3547447),(1022,12618036865012607426579),(1023,465545827166514644037136952800634645184599),(1024,14093426709),(1026,32038895686789422668677150),(1027,711647910324084761),(1033,3547457),(1034,31133566412668951580811305),(1036,1026900988382969956),(1037,900800198816596040),(1039,123709488251078),(1043,3449161),(1044,3481929),(1045,3514697),(1047,80273342496832),(1048,1134987379439861884),(1049,136905372393641),(1050,262470492037476332793191841836),(1051,84628054292737532555853841),(1052,963850593599782998),(1053,36573843357952170841579545),(1055,8892393607403165769904),(1057,819735405523927094),(1059,1035908187637710950),(1060,130856313807046),(1061,68915449876284993033281561),(1062,8486515705881766191264),(1063,684627416702812184),(1064,6715326495144419672197),(1066,3416421),(1067,3449189),(1068,3481957),(1069,849258302821425414186044153894),(1071,93694961046367352297766943),(1073,3481959),(1076,15089828501747556081668),(1077,1044962122311327951),(1080,1008886589873487968),(1083,596756620361503886289763745926),(1084,232759326963731770060076130335),(1085,657604719426961424),(1086,26296534901074886576562205),(1089,76171514195260163705348244),(1090,36573991003988746660413476),(1093,257522661258232974810745610247),(1094,136901278179380),(1095,1130504673687732372),(1097,3416445),(1098,1032473428561865710277509947433),(1101,1134992872366907445),(1107,75868913773947637013864648),(1110,693273021577906737622934560788),(1111,1085493419378811016),(1122,93696104744499372198453273),(1123,1035942826683719814),(1128,1035946125218201747),(1129,68915560935102388437680265),(1136,855784546662424726),(1141,2109586025132282222282367259844616),(1144,84122639171612),(1147,1117012568181407864),(1153,8191322731717166416004),(1157,9298244508218461790415),(1160,7047466931922221080599),(1164,711649014467035166),(1171,1459208065542299657),(1175,1022571721747150195846537592854),(1177,2353014560199572512209739983388680),(1178,138553499181212),(1179,2109620692288900960889202582781972),(1180,17281444722055918590855415388765945873),(1181,125357748822163),(1183,19275996696640531701629421660118654981),(1184,1022614034150836707867652309014),(1185,9150409303414520447096),(1186,13134545706772720951337),(1187,255041944922882352690147565590),(1188,14942159953224739758086),(1189,93393320049403090404974596),(1190,900803498021822473),(1192,968356937307963422),(1193,255046176163273525740431646761),(1194,108202919607636519910301769),(1195,1126024165750923445),(1196,13208364209366677250121),(1197,1031448572636569773),(1198,139102583685172),(1199,732891635790277066021579030553),(1200,8052963399303364421297108674592772),(1201,616566985794377865346520776836),(1202,8301967165713808564359),(1203,9297807599670575439881),(1209,1085491219684073617),(1216,139103321907359),(1220,2352977417766710846771277022306323),(1230,67963718123630520544414784668303507460),(1235,136347764326487),(1236,8892402627798036652237),(1243,53803323994527478711566364),(1248,123710025072775),(1255,131949516038172),(1260,103366958002694580072947734),(1264,6789226075725002719382),(1266,14094073925),(1267,122060489285767),(1269,136355548954711),(1270,8892402629995650343087),(1271,76171182117838041390915780),(1272,8486403092793753395252),(1274,115462211051653),(1276,1085498366040080493),(1278,8855419053362740609158),(1284,8855450585157538005193),(1292,1080930435384918046),(1299,130856783372447),(1305,1085494518890291359),(1310,19275591006346104256433455683904675848),(1315,9298194951023394496617),(1319,684615319523917848),(1323,9298194966416557285481),(1324,767558491468895913001538101270),(1325,828761848849604741),(1326,8264573720276410548248),(1327,6936804533563372576901),(1328,6383316631413488566420),(1329,255044967753976253774043537433),(1330,118211594543302),(1331,3383639),(1332,70126147051756743531069572),(1333,3383607),(1334,2547993),(1335,15973728467),(1336,20771155045767958751222821135197569032),(1338,93694961032856553415680031),(1339,118211594150041),(1340,1080943079768596521),(1341,8892375605650247983280),(1342,123708884025396),(1343,115462211281029),(1344,93091900048575593386844185),(1345,11363568183911840456729),(1346,833231906056503320),(1347,833250047998459944),(1348,108203214782563847118823494),(1349,93391917921215851992055840),(1350,11363739315200122454036),(1351,833250051756556328),(1352,8892371097099261198495),(1353,16711999689),(1354,255046176938117856474140295190),(1355,2548021),(1356,137455128600766),(1357,136902687924377),(1358,828762948696793238),(1359,8707894651363880632489),(1360,833250047998476328),(1361,136905372541112),(1362,1040449725517078678),(1363,16980476092),(1364,1085494519158907081),(1365,732894659211671279963491057700),(1366,7626809987158954437275400899592257),(1367,621503028255454755554388623508),(1368,16712081639),(1369,131406069620886),(1370,828761849185280148),(1372,8892330547111032938668),(1373,103366442524819),(1374,896315842521899142),(1375,7933005284632488460420),(1376,57732960210173972947640468),(1377,1085489568269303970),(1378,105015642783865),(1379,105015844151461),(1380,3416373),(1381,1116972980930379896),(1382,13825712261),(1383,1040455223410835663),(1384,113643491687322915667615769),(1385,1139511323186667673),(1386,105015642783906),(1387,3383655),(1388,6936696433976968110220),(1389,138551150108828),(1390,123709018071193),(1391,8264974595073636040744),(1392,136351656124457),(1393,93091900048575592447320089),(1394,14899929238),(1395,255046176052530008154142220296),(1396,6641539483108808794135),(1397,13154820243),(1398,10957636226550998532116),(1400,693275741144415467583859531798),(1401,1044961022799585444),(1402,711652310518341665),(1403,16980492510),(1404,2089338279360887753966861708214294),(1405,11437373169657520111635),(1406,881448370804924729788666880045),(1407,1139514621721690274),(1408,93091900066591091609247764),(1409,93091568025198314727579684),(1410,828762948898160788),(1411,11437373174605322559519),(1412,93696104744503220824875046),(1413,1126024165750956215),(1414,1071978769521500311),(1415,732891939054749636707565772838),(1417,8265109703064537825376),(1418,107598124629397786098835497),(1419,72846562326915467196104877),(1420,1085498367650955437),(1421,1040449725516660871),(1422,2150098842696874520912291057254404),(1423,76171219038349435975893196),(1424,1121523312888774708),(1425,138000387637410),(1426,9150670547930928717944),(1427,67103316034419602213765266),(1428,846777897297813668),(1429,123709488251015),(1430,1080989268317118505),(1431,86321931657268),(1432,17281748935912820717348933904443293704),(1433,851279847053607069),(1434,123708884189256),(1435,93392766444406249623814152),(1436,19275996696640531701773550594036367368),(1437,136904701288617),(1438,85770229178396),(1439,123709488251030),(1440,968375087236694163),(1441,2089338274222657872699507758735368),(1442,1008905280966631476),(1443,756683907134595081),(1444,8449437547608159789189),(1445,999917325649092740),(1446,85768416796697),(1447,1139522868192993376),(1448,1080990369306075342),(1449,93694961046367352297668639),(1452,72846562326917666823282850),(1453,131949516218433),(1455,1044961022799282309),(1456,103367511405016790554009622),(1457,136904768413877),(1458,103367511535621730644574230),(1459,1135045107491635356),(1460,13208332683068834390054),(1462,7379409246058533036055),(1463,1135007168165584950),(1464,732891031327367257607480066073),(1465,137454121574547),(1466,130856783405215),(1467,1013431976379146400),(1468,1135030815786909820),(1469,138553566421116),(1470,93696104744499372399837215),(1471,732891031327367257607949852680),(1472,702630265642000437),(1473,136904768397465),(1474,76169374120719644240347284),(1475,14027448383),(1476,1080987064260624449),(1477,19275996696640531701629421660118761508),(1478,14430011540),(1479,8892402623947866505385),(1480,1085498367650930864),(1482,18777130473263230519975806581998821396),(1483,124825391300854247923982358),(1485,2039865),(1486,6789217058628868120709),(1488,2150128559605231334346751075393563),(1490,299612623073582792313586130969),(1491,963857191877664901),(1493,14430027926),(1494,900799093062967305),(1495,137454054523039),(1496,136904567234744),(1497,7895918079571503816727),(1498,100063611658294),(1499,60150848751903525773131908),(1500,136355548995704),(1501,8892375604550803300525),(1503,8892402627796626940069),(1504,131944684003345),(1505,102265051635858),(1506,828754151395762311),(1508,114852565098911132782813244),(1509,828761849185206425),(1510,131953609941046),(1511,1085491220154278048),(1512,1085491219684516000),(1513,569509848836932697064733999257),(1514,287228385649131817761157406740),(1515,1071983720074371111),(1516,846777897163571353),(1517,8523251547150365376687),(1519,6789226077374270161046),(1520,1139548160853319868),(1521,824258248752439446),(1522,8855401035659521876039),(1523,115461875736729),(1524,76170591758966841065111705),(1525,1022418282630906004),(1526,118210654806169),(1527,138553766912117),(1528,9150296695277598482455),(1532,8855256897381701705751),(1533,5071199145442618817049924732207238),(1535,6789226075723727536263),(1537,824258249356419222),(1538,7379517371482253041727),(1539,9334903782793958301858),(1541,8892371098750474584199),(1542,1117002664724062233),(1544,9297978754048064987190),(1546,9298194926832661831741),(1547,9298059818841827450941),(1549,9298185943824139755625),(1550,1130533264211607716),(1551,999894786331918495),(1552,999917328870596761),(1553,132506655170758),(1554,1085494518957400233),(1556,846777897163571333),(1558,16980361406),(1561,99139259899807235830259720),(1564,136353804632183),(1566,20106967047813607907177496640575815688),(1567,1117018059497611305),(1568,139102650876063),(1569,9150589481488167305336),(1571,105015642783808),(1572,14899929286),(1573,886400735277397602011667947561),(1574,7674777890300112208007),(1575,118211594543305),(1580,119860593524800),(1581,93694961032856553415557151),(1583,693273021577870709375000322056),(1584,107599010140684363347304516),(1586,9150553421901131186296),(1587,1135043453593198689),(1591,262463237744553761983627837444),(1595,93091014622876103306788905),(1597,93996048654502607250948104),(1599,20106967047813607907177487843408920584),(1602,1085495069048963248),(1603,107598678076773038438522948),(1605,1135012121739755550),(1606,812120101089506725772310945817),(1607,812120101421584151194838286344),(1608,108312969494662),(1609,104465954168995),(1612,9297974246605583335548),(1614,84930876002923001273434120),(1615,17281748935912820717339926705188536328),(1617,16912425057),(1618,8412679160296561352741),(1619,9298167939327006572692),(1621,139104395993295),(1622,139104395911375),(1623,139104395911232),(1624,2231322579063421455342786161483784),(1626,108202698242201285109932073),(1628,113643491687314119574593577),(1629,981902380337037398),(1630,136347831435361),(1636,16711606453),(1637,1026936177184374916),(1638,68627683121560512525266279196591964182),(1639,9335137987016877424799),(1640,127008492732591),(1641,8412697195593711812805),(1642,8412697197792869286036),(1643,1130534363924848806),(1645,1071984270166966470),(1646,2941239),(1648,17281282455350844531259953460212400136),(1649,4624854909797813294788254985568404),(1650,132506655170726),(1651,1135017063770292289),(1652,138554572021825),(1653,1080983771162443888),(1654,118210990350469),(1655,8560226109437932347527),(1658,131949784735808),(1659,16913399905),(1660,1080995317645164735),(1661,16980222140),(1666,122060489285782),(1667,1135024760351801409),(1668,1080981564823355457),(1669,107599010100150317097787465),(1671,93091014604860055328464916),(1672,6789217068525882196125),(1673,60819442201985711515046592591381970990),(1676,93695551342177711003418671),(1678,14698602694),(1681,1076486768202145926),(1684,981886983952621719),(1685,828750302635163781),(1688,1035950524204638342),(1689,85836574302007384460206100),(1692,1031427681043259561),(1693,123156577591336),(1694,828750302635262087),(1695,1031424932129742981),(1696,1085497268072390820),(1697,1134999471584190504),(1700,69520245219352135872135336),(1701,855785096552300583),(1702,16912425073),(1705,1035925232349929606),(1706,118210789040263),(1707,107598678099293235598630948),(1708,1085491220154228896),(1709,68915449876284992362192921),(1710,11437373172956055117849),(1711,1126026915805282482),(1714,7268863942938726662278),(1717,132506050871471),(1718,1085494518957596873),(1721,137455128600798),(1722,108202919607636518030991401),(1723,122060220588185),(1724,14429708441),(1725,16712081577),(1726,130856984895678),(1727,132506252337342),(1729,139104396026044),(1732,125908175888532),(1733,130856984756383),(1734,132505044238495),(1738,2924853),(1739,118211594543254),(1741,9187325324955051303060),(1742,16712081609),(1743,20273120547284908781218140492195577876),(1744,14094540948),(1745,107900909315477521983488036),(1746,127008023134415),(1747,1085493418707771593),(1748,108207678930658481849253958),(1749,16711999717),(1752,129661131472793214655168520),(1754,123709018071185),(1755,122060220809351),(1756,999917328669024391),(1757,999917328669073543),(1758,14899929223),(1761,1126031863674814670),(1762,16711491737),(1763,93091900089111838659616788),(1765,132506051010750),(1766,16711606425),(1767,8560329692229227577479),(1768,138003609215111),(1769,93091568025198314727579668),(1770,15101255830),(1771,968373436022988947),(1774,125907571515539),(1775,14027448510),(1776,123709488226502),(1777,127008694264015),(1779,16711590041),(1781,64987400661665223802036359),(1782,69521425950599287018160262),(1784,14430101705),(1786,132506655113427),(1787,70126147096801536703266948),(1788,8892375602350102446216),(1790,828750302635253896),(1792,11437445230550093045801),(1793,1135043453593198657),(1795,93695551328666361425813529),(1796,9335183037310225391812),(1797,72241878047169870420320452),(1800,76171219011327288455856332),(1801,1121496924677243037),(1802,981897982155882520),(1803,99516138307731),(1804,981889732597473426),(1805,1013429776953188487),(1806,1139541559890772130),(1807,113643491687322916674248729),(1812,1135026966690889852),(1815,1035949974515990728),(1817,626467786025566774630070681732),(1822,15100870713),(1823,70124486754712069675851909),(1824,100617462030469),(1826,72846082459332233862955144),(1829,950360688592978068),(1830,9297875169613139968124),(1832,1013432525396541492),(1833,1085491218744598681),(1834,125908511432852),(1836,6678424000340991131676),(1837,14905446628856175190060),(1839,8264965591174996852832),(1840,6198808639032118452264),(1844,1085494517078237350),(1848,8301863596116719902868),(1850,107598678076772488547999780),(1851,105014904504479),(1852,1139532763663589534),(1855,5756032705080064180249),(1858,107598678058758090038738980),(1860,14899724399),(1862,693273021577830175329086578713),(1866,1126026365042745478),(1869,74961850249151015686406264),(1870,981897982155915292),(1871,1117016417612570744),(1872,75868987583445777339760802),(1875,9297920205609078169724),(1878,1013429776751501459),(1879,15975407323077493055510),(1880,1085493418036633764),(1881,1117016417612955768),(1884,1139534414608760884),(1885,70126184003803232857030790),(1886,20273120547284908781218140492195332115),(1888,9297983259302731743356),(1889,74962293160180313788874872),(1891,693273021577870709375000322068),(1892,126456051982423),(1893,62871780364728738858016904),(1899,716156463525953600),(1904,9187527987482803634230),(1905,16980238526),(1907,16711983305),(1911,9150490368207477612664),(1915,9150611947249232846885),(1920,9224389965832101765303),(1925,8264843959344669401113),(1926,549700692145365843807275499662),(1928,1121528258879160374),(1931,1004414880512729160),(1932,693273021061361875310730199057),(1936,8781695141208057848015),(1943,69121965406459675224003245069211983910),(1945,18278994567678179608431527191204118550),(1946,1130507972356915350),(1951,702645111263600673),(1962,124809201172684),(1963,131956428709953),(1968,16980230172),(1969,262463237855265752723526688774),(1970,139103254085660),(1974,125908712800453),(1975,1032501536198000833635782402089),(1976,136343267483673),(1978,812120101089511231571163136008),(1983,93091014622876103441031209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad41df8adb0539 0x14cc19287931576 0x4b47538174825b 0x4ae1d3812b12d2) (w 0x3932096cde714a9 0x3d8c546414f8c46 0x55e1bc871b1606 0xb7e09981291061)) (q (w 0x161456e850b1c51 0xb9e1d5817d0b22 0xc22179c3ab02f9 0x17ec35b42f985a2) (w 0x14fc17c86eb0dda 0x7cc3b68a6f07d6 0xbe628585c10d8a 0xe741d382e705e6))) (q (q (w 0x16142c88e2901fe 0xbe40be42e7945a 0x164471480ff0696 0xbce0ce80170b0a) (w 0x4c45c28bfb16b5 0x35dc2088321143e 0x29544b482f3137a 0x164471485c1002e)) (q (w 0x3fc44789d50b0a 0xbce1738a2d0b2a 0x7840bd814f02e5 0x53e1738a2d01fe) (w 0x53e0a782f31259 0x2b6c557841714c9 0x4ac50f85bb12d2 0x14bc2dd8db91aca)))) (q (q (q (w 0x53c0958a1f17da 0x1644714859505ce 0x4ae07f8a2d0b0a 0x4ae0958ca30259) (w 0x2cfa096c32106d5 0x26820a7c1290a6e 0x21d20bdc9911b3a 0x3dd424542e78622)) (q (w 0x21b443787db00ba 0x394403042f38d7a 0x1ccc4d042f98b22 0xc4e2378cee8623) (w 0xd5218ec459191d 0x1cb45358a6716c2 0xd362818500867b 0x169c2e28ae90df1))) (q (q (w 0xdfe21e875c86f3 0x232c397856b02f5 0x5ee446899f0122 0xf5e4468d7b133d) (w 0x2c82180c3050601 0x6ec1bc440f911a 0x1ac71e817b05f2 0xf5c4b580911196)) (q (w 0x5ee23f840f13e2 0x263426b89111b95 0x1840dd8a7d133e 0x1ccc333899702f6) (w 0x267c15b840f1332 0x232c0358e3d111a 0x1861eb896b0122 0x1844c886730621))))) (q (q (q (q (w 0x186397888d133e 0x264a048c4eb163d 0x512030c0610d52 0x2d2c665417b800a) (w 0x9457942f98a5e 0x2d12188c70f1bee 0x1864c582b700c2 0x31a15bc6531919)) (q (w 0x3cd43b740c7812e 0xa745918b0a86f3 0x25746568eb887af 0x1e044cf89a3132a) (w 0x1844d0877f0eea 0x1ae4114837880c3 0x15321bcc6170c36 0x12d45a8440f822e))) (q (q (w 0x186030898a887f 0x96a025c4ed0095 0x96e11587fb0fa6 0x284222cc5c1179d) (w 0x1e0450f84638b26 0x32ea237c9c50eea 0x23c15644838b82 0x1a6c154820505da)) (q (w 0x16dc241408f90aa 0xab60798c988553 0xbb62f586551775 0x289a241c74d0ed5) (w 0xe7420844958d7e 0xf061e0829c89db 0x13c2280c5cd1885 0x4cc58d45039636)))) (q (q (q (w 0x17ee44780608beb 0x2c7230cc1670c45 0x379c030431f863e 0x12c611884b08c3b) (w 0x188e54087e90c51 0x12c2325c03511cd 0x12c618b83770e56 0x1a562068ab31091)) (q (w 0x33aa34bc5c71a09 0x11a424d469f8b0a 0xd43b98a528d53 0x1bd672080608dc7) (w 0x1bee0a1813b09e1 0x2b0a393c5951209 0x134435b47738b7a 0x1dfe2328de089a3))) (q (q (w 0x1e2e39287231429 0xdb23c9c57d0bcd 0x239a3e7c0450086 0xd450848038256) (w 0x6262e581889043 0x271a446c0171459 0x16dc241488f9712 0x227e5e689ae8907)) (q (w 0x1cca451c7791371 0x1de44d248cb8cc6 0x327c2a787a69223 0x164c44f454f82c2) (w 0x26e44d28779137a 0x1b2c2388848913f 0x2e342c58cd308e3 0xe9446748498b3a)))))) (q (q (q (q (q (w 0x227c3bc895d8e6e 0x25ae3bc89c892d3 0x25ba4c5ccc9113d 0x2a4c4e1498d8ef2) (w 0x1de447a498f8ef2 0x17cc37e87569323 0x2b8c3f887ed10b2 0x1de44e486930412)) (q (w 0x19444c880e507ce 0x38f46d5898d131e 0x1c7c2ca89691196 0x5a328c98b00c2) (w 0x194632887f18b26 0x286c2b581930e4d 0x1ac4e887330c42 0x37344718a0b1306))) (q (q (w 0x332451a80611526 0x227c4658dab0ca2 0x194620c8bda8c43 0x294c4e8877b1451) (w 0x140e37d85028e4f 0x111c2be84ef19d5 0x14bc23587e30cc2 0x24142d08cf6888f)) (q (w 0x282c2b8806b0326 0x111e4e88a35088e 0x1ac07881931209 0x2a945058ccb0ae2) (w 0x14bc22386fb0a06 0x33da223c9d1146a 0x238c2238a1b006a 0x33240308737074a)))) (q (q (q (w 0x232c6d58a291306 0x109a223c621113e 0x153a277c89f074a 0x824072857100d6) (w 0x25bc4e488f51386 0x2a4c3198783169a 0x232c6d585a10e66 0xe7c0308371088e)) (q (w 0x13be67b84ef113e 0x182281cb371a1d 0x13bc39b454f9096 0x19860c7819a89df) (w 0x1bee2978da504a9 0x1de451680351422 0x188422384ef138e 0x2d8c03044479562))) (q (q (w 0x16642c4800889df 0x1f8e6ce8a028c43 0x652425c2bb0d6d 0x15ac4564195864a) (w 0x22b65668cca913f 0xd6a4b4c59f1c29 0x7c3c7435b8ba2 0xccc1068e5b0246)) (q (w 0x2c241ab8afb0662 0xd2c0a687fb0f32 0x7e3968373062e 0x238c2c9877911cd) (w 0xd42091c8cf1562 0xd2c0a68355063e 0x48e09188d8841b 0x35f24c5c59118b1))))) (q (q (q (q (w 0x120c4c5498d8d96 0xd4446498f931a 0x1714494891d0ef2 0x1de449449938b7a) (w 0x17843bc8cea932b 0x30b4446899503c2 0x26344c784071326 0xffc22384831562)) (q (w 0x223462088208907 0xffc5588a290ef2 0x111c4e38407123e 0x2232241c1230906) (w 0x2a2c63b498f8ef2 0xc5c7b281c107b6 0x2234223837b05ee 0x271c5148a210ef2))) (q (q (w 0x157c00187449327 0x284409785d106b6 0x2a4c4c9891f006a 0x1de444687470e66) (w 0x1844bc8ab11452 0x36ac4e387370756 0x232c241812303fa 0x7a453c8428825f)) (q (w 0x13842dc435b8376 0x1ea434f45b98d96 0x286c2de85e70bc2 0x16e434f47458e5a) (w 0x286a34fc5e70bc2 0x1a7c2de85c517f2 0x1d1458483550452 0x2b24535880b06b6)))) (q (q (q (w 0xd2c51a8f7f0fce 0x2ac41ee83171c7a 0x120c4658593111a 0x36ac091812f088e) (w 0xd54558898286ab 0x1de4091861d1196 0xd560978593111a 0x262a1adc59511e9)) (q (w 0x1d5a241c5c10b6e 0xf9c63b87991132 0x1c7c223831706b6 0x25bc349812f1c7a) (w 0x274234fc8cb06aa 0x1a7e1aa869f1562 0xd5434f8dab1391 0x17cc1f38da28d3f))) (q (q (w 0x1a4c323835b0412 0x2ac46d589d11392 0xc5c38f869f0dfa 0x25bc0978e3d088e) (w 0x48c30e88cb06aa 0x48c2c989d48247 0x3162091c12f06aa 0x14bc2c5859d1b4a)) (q (w 0x1ddc4ea8035138a 0x4be558812313a2 0x1821aace1700c1 0x3fc030435b9b36) (w 0x48c3c18a3481ff 0x1a7e6d58ab1025e 0x48c0978ab119d1 0x1a7c2f788488e8b))))))) (q (q (q (q (q (q (w 0x17d4278469f8e8a 0x1a7c29780fd01da 0xd468445f59562 0x1d14558812f0246) (w 0x1e1c587412f8bea 0x2ac421381228beb 0x6d2091ca93025e 0x61a097c0b1083a)) (q (w 0x6d6097819b012e 0x1d2a20ec11d1765 0x144628885051c36 0x10da055c0090155) (w 0x39844c3469f8dc2 0x132403785248dc3 0x25da292c49b0942 0x263c51447459ab6))) (q (q (w 0x1dde67b874b938e 0x23aa424c98f138d 0x25bc4e18b2d175a 0xbe62de82f89133) (w 0x307a465c7791435 0x1b844b742bd857a 0x27141f088fa8dc3 0x2bc05a81ea91d7)) (q (w 0x107a05ac5e709ea 0x139c125804d0362 0x386438485e50b72 0x26343b380b5078e) (w 0x111c1a584751382 0x6c6365812302a2 0x474050833d0f49 0x286c48288bb0ad6)))) (q (q (q (w 0x1c0459c40a19416 0x2eb438e86930ad6 0x27244e189c51132 0x115c050877912de) (w 0xfac12784c30c62 0xd1c1fd8adb077a 0x1c3421e80270056 0xc41ff83c70e12)) (q (w 0x1e244c687670a7e 0x38f409184470696 0x18cc2eb888d023e 0x41c59d86cb0e66) (w 0x2ac46d5893b09e2 0x16442c281b10b82 0x36ac49d85930b2a 0xae00789fc804f))) (q (q (w 0x24ec0158de3004d 0x16442c28ab11b56 0x2863a28a10804f 0x167405084710055) (w 0x24ec3bb80350b16 0x111c59d8123004e 0x1845498ab11b56 0x1c340188346804f)) (q (w 0xaa050c76714de 0x1de44c1402b8026 0x29ac10641b192de 0x4160828060841b) (w 0xaa055c00f0155 0x140a125c58f0b46 0x198c1d743c780d6 0x111c1a587330e6e))))) (q (q (q (q (w 0x9c196812302a2 0x162c2ce802a804f 0x56c3f48b008247 0x67c0c1444786ee) (w 0x7bc4b0852b019e 0x4643d88527040e 0xd2c0a687d90fba 0x8ac6ae8a670ad6)) (q (w 0x4743968a6b06ae 0x111a067c377062e 0xf940674119837a 0xddc18b8a810e3e) (w 0x60e20b8dc2819f 0x175c3bc85931119 0x1ccc33c86751416 0x1dac453876c833f))) (q (q (w 0x1de4505422b8b7a 0x19e40cf89c287cb 0xea4030419f8e66 0x14dc09c855a8753) (w 0x11d60e78e7e882f 0x4fe09c813f105d 0x29a2261c2311555 0x1fc5c18ebb0006)) (q (w 0x112c33680270a7e 0x342c38844e79bba 0x149e54287368a07 0x14de013884d1891) (w 0x163e01385b7087d 0x24da2dcc63518c1 0x13ac57b420f841e 0x18231ac5cd14ca)))) (q (q (q (w 0x174c24646639852 0x1d16385853e891b 0x1dde2f385c10c11 0x1dde3bb850b0c11) (w 0x29ea232c4651bd5 0x1c7c6e947898cba 0x1cdc0b487768f63 0xd7c0d4817a8fb3)) (q (w 0x375459582f90456 0x6c41598d9d0eee 0x14bc39b87331262 0x1f762c9898682f7) (w 0x1a6c57e417b82f6 0x3b1c4a487e505f6 0x20243d288530852 0x1b844878407067a))) (q (q (w 0x2d1c0f381e311de 0x9b426b823500ce 0xce44b8811d1116 0x6ec22d856b12de) (w 0x25f42f489870e3a 0x363430446e1804e 0x79c5a346098836 0x45c4a384d711de)) (q (w 0x33240308609121e 0x6ec4bd86e112da 0x1ccc3bb86330cce 0x25c44648d9d12ea) (w 0x1de4013897d0672 0x25dc01a89870362 0x16c4255460992de 0x8dc05487910b5e)))))) (q (q (q (q (q (w 0x2be417884c50f76 0x3a407087f50ff2 0x2c1c203812110fa 0x243c45288ef17aa) (w 0x7840f481e512f6 0x36743bb866712ea 0x25fc19c89710e66 0xf7438f802712fa)) (q (w 0x1cbc547831712de 0x182439b83a512da 0x25dc01a89870362 0x6c43ec8dd48153) (w 0x1e8a054c0a902f6 0x2a43ee417b82fe 0x1f743ba896e8153 0x34ec054c0a9130a))) (q (q (w 0x1b1c4f68768846f 0x12ae2e38e2e8673 0x3674656802707b2 0x25e44b787831306) (w 0x25dc11b89850152 0x25bc6a1859d006a 0x12aa054c0a912f2 0xc940304237896a)) (q (w 0xf6620d82c0864b 0x182255c1210a59 0x87403043ef87de 0x84e1098060843b) (w 0x1821d5c3ab00c1 0xd1403043418682 0x12d652d8060868b 0x1821a1c34300c1)))) (q (q (q (w 0xd1c030439f873e 0xd261a48060868f 0x422296ca5f00c1 0x4040304109865a) (w 0x3ae07580608203 0x182079c0f300c1 0x41c03040fb81f6 0xe9e1d38060820f)) (q (w 0x18210cc21900c1 0xe74030439b8736 0xc861908060873b 0x182191c32300c1) (w 0x86c03043e987d2 0x87e10f80608437 0xeba110c22100c1 0xcb411143af865a))) (q (q (w 0x89e19682268447 0x1821fcc32d07f1 0x2ca403043f387e6 0x1b8659980608c13) (w 0x1823bbcb8300c1 0x2f9c030475b8eb6 0x1f765f680608fb3 0x182426cab500c1)) (q (w 0x2bfc0304899970a 0x229e6038060914b 0x182464cbdf00c1 0x61403048ef97d6) (w 0x243e1968aac830b 0x182469c8d300c1 0x24ec0304931999e 0x24ee53f8060926f))))) (q (q (q (q (w 0x182087c10f00c1 0x7dc03049619a22 0x25b6671806083ef 0x1824b7cdd700c1) (w 0x38fc03049719692 0x25e65e5806092eb 0x1824bdc32d1bed 0x2c14030497d99da)) (q (w 0x2616709806092ff 0x1824c3cb9d00c1 0x300c030498f957a 0x265669f80609327) (w 0x182470c8e100c1 0x2f8c030499795a6 0x266e73c80609333 0x1824cfcab900c1))) (q (q (w 0x61c03040ef81de 0x268669c8060830f 0x1824d1cac100c1 0x3dc03049dd9cb2) (w 0x27a61968e3281ef 0x1824f6ce9b00c1 0x10ac030444f889e 0xc3e18780608857)) (q (w 0x18215ac2b500c1 0xcb44b149f19992 0xf1619683c492c7 0x1824fecbd900c1) (w 0x1cfc030495792ae 0x292e57580608e7f 0xfb252dcabb00c1 0x35403043ed865a)))) (q (q (q (w 0x1046208806081ab 0x1822bcc57900c1 0xcb42c14a5f9776 0xf0e19683c28b07) (w 0x182144c28900c1 0x4ac030412d825a 0xc4619683108257 0x182539ce4b00c1)) (q (w 0x356c0304125824a 0x200e401806094f3 0x182276c4ed00c1 0x18640304195832a) (w 0xab615680608c33 0x182196c32d14d1 0x6d403042ed85da 0x1860508060836b))) (q (q (w 0x18a2050c46f1439 0x38245f0462980ce 0xacc50d4a698cce 0x239c3bc88ce94f7) (w 0x295253ec8e30b26 0x2a063f88a7f8b26 0x2a043a9888302f9 0x1d4c0be48838b22)) (q (w 0x1c52546ca811517 0x94238ac74f0646 0x13c405a80af0da2 0x126438a818b06aa) (w 0x7ac2268539091e 0x170428285e70b2a 0x127403784f0815f 0x1ee53784eb00f6)))))))) (q (q (q (q (q (q (q (w 0x7ac057853f1496 0x67c0138149075e 0x1dfc399873708fe 0x17042ca85050bce) (w 0x2be2c8858f0056 0x272a05ac7791155 0x6c45e087791962 0x244405a896b1c7a)) (q (w 0x22ec5e08cb08293 0x260c51a8a3f1372 0x13ac24e80550292 0x9c29f8a6f0d72) (w 0x18cc23f819f1c7a 0xac2e085050e66 0x20a4c5910b1e 0x150c3e4845f0416))) (q (q (w 0x2cc412f8ae71266 0x2f0438e823100ca 0x29144dc88bb023a 0x286c4c18a35147e) (w 0x16e44b54001829a 0x8c412f87cb10aa 0x12663bc89ca84a3 0x11dc03282511221)) (q (w 0x405a81b10932 0x67428e8149087a 0x38f401385ed015e 0x1ccc319847f033e) (w 0x179c0dd877f09a6 0x163c01585c10a0a 0x89c15e40018b22 0x1db422686d1013e)))) (q (q (q (w 0x234186841b0e8a 0x11fc0cf811f03d6 0x17042ca85050bce 0x27c42c8858f0056) (w 0x1a4c10485f8811b 0x26441f387791392 0x3654571409f8362 0x24141048945015f)) (q (w 0x2d64c18a35147e 0x27c39e8f010ed5 0x17b421e8539016a 0x14fc299807a813f) (w 0x27c41fc808d013e 0x170428285950002 0x38f4399802b0c66 0x9c0cf87370b1e))) (q (q (w 0x164444186b1151a 0x2a043a98a7d08fe 0x1ee2828a088003 0x1d5c10083cf068d) (w 0x27e4d1830e811b 0x2d619183e9068d 0x36220a4c5810315 0x11c4c785790e1e)) (q (w 0x62e525849b094a 0x67e4e98f711d8d 0x6c60da812f0dc1 0xd40dac77b14a9) (w 0x1c7404685f6844f 0x4a046c89310aa 0x9462c885851be2 0x12f40048437103d))))) (q (q (q (q (w 0x16441288df1001e 0x7ca128c52f0b0a 0x1c0c65a42bd8b4e 0x21fc3fd8ad706a6) (w 0xa9c57e430f9112 0x1d342e38766854f 0x4842d68a9487d3 0x16442c28c5887f3)) (q (w 0x12f62de8b768933 0xc3e118872b061d 0x2b5c1ff8e891ae9 0x56a187c87f061e) (w 0x19a430145058fe6 0x1292224c4490d46 0x232a1c8c6690722 0x166c50f45398566))) (q (q (w 0x15e61ed83dd11f6 0x216412e801b1289 0x3dfc3f6894b0f0e 0x6e31d82310af2) (w 0x6c2bccdcd1359 0x9c50a8977194a 0x187450e8dc51426 0x271450e8b9b143a)) (q (w 0x164c29c8a1e8037 0x6e50e801b138a 0x287229cc5331995 0x36744ff45819b8a) (w 0xed22dcca1d0b37 0xc5c68789450042 0x28743c18a7a8043 0x1fb21dac01b1422)))) (q (q (q (w 0x18f419d84250bea 0xed450985790462 0x28740138a150e8e 0xed62c087bf12ee) (w 0x341a212c4010199 0x6e00d8a11076a 0x18fc32285b91435 0x28740138a150036)) (q (w 0x187400dc58112ee 0x36221dac9c5143a 0xd4237457981f2 0x16e601a8a1c8b03) (w 0x129432c84691d29 0x377403f844b093a 0x17d63ac870b0a5e 0xf7444d85951459))) (q (q (w 0x17e601a89348bef 0x19a4336859d02f9 0x12942fa85310156 0x37743ac807f0896) (w 0x17d626485a480ff 0x3774298807f0a22 0x132c35a46b18eb2 0x2a6c54f8217164a)) (q (w 0x14c4387844b0e86 0x2c9429d421780fe 0x144435880f909ce 0x3774298875900fe) (w 0x14d210bc2170a5e 0x2ac28387590a22 0x1fc6ee85310992 0xd41da407f842e)))))) (q (q (q (q (q (w 0x1fc29782178b02 0x386c626802a80ff 0x1cc22585850b22 0x1fc4fa8ddd09e2) (w 0x139e2848c4c8997 0x17d2284c6591b9d 0x157c24e81230afa 0x1cc099846d08ca)) (q (w 0x11bc01a853488cb 0x377427884cb08ca 0x112c03f857913ea 0xac2be843e88db) (w 0x13c4039850909c2 0x132422589f51bba 0x48c633443f80fe 0x17e4284ca511456))) (q (q (w 0x1cc21f84a10cda 0x132c232846d076a 0x15e44fa8ddd09e2 0x142221fc44b00fe) (w 0x129424e866d08d2 0x1cc265846d087e 0x27d42258ddd09e2 0x1cc21b443f80fe)) (q (w 0x258a232c4a50936 0x2b2c21d84a1010a 0x1f646ee8759086e 0x19a403f89f50896) (w 0x19a4399446d887e 0x32f45154509887e 0x162c284851194aa 0x146c264846d001e)))) (q (q (q (w 0x27d433484650a0e 0x1d642258ddd00fe 0x1dd44e3446d887e 0x17bc65184a70a13) (w 0x3c2c5851b08fe 0x27d423285070992 0x19a403f87591bba 0x11b42258073087e)) (q (w 0x169404289e888db 0x10dc25c843b0942 0x1194264851b08da 0x15e44fa843f0cd2) (w 0x1d646ee807f0fb2 0x1a842a5407f8896 0x1d9a21fc5a51eaa 0xf9c51e44658dbe))) (q (q (w 0x241c4dd81d10e3e 0x2ec41b588e514aa 0x19c4100827304ca 0x99602a807f08ca) (w 0x9942b38d9d11c9 0x1ccc50e426580fe 0x9946ce8a2a88cb 0x99628d866908ca)) (q (w 0x328c232c5091459 0x34c2af826508db 0x8c0848087078a 0x15f42c5857f1b12) (w 0x147c283843f0a62 0x128424d84c90a36 0x34e334807f0896 0x15fc6c487631abd))))) (q (q (q (q (w 0x2aa42d282658a62 0x129e49a832b09b6 0x175c0698541006a 0x16742c5843e8a13) (w 0x328c298cda70cd2 0x1426284846f0bae 0x34a29ac5931041 0x129e2848535094e)) (q (w 0x35b40128013086d 0x14263ac85eb09b6 0x1bb229ac51b16b1 0x21c05fc5e7017e) (w 0x34c403f87590a6a 0x112c334851b1c16 0x22bc2c285910a12 0x3622284c0d3094e))) (q (q (w 0x112c04080230622 0x2063ba88ce8047 0x129c45780230a11 0x9bc11143118cd2) (w 0x16947588771055e 0x8c1e28ae50afa 0x1fc2988e550cd2 0x2b92157c31104a2)) (q (w 0xfa2253ce5501a2 0x12e4016860b0dbe 0x12942fa857d094e 0x39541288531055e) (w 0x19a422587590622 0x28ac6ce8cbc805b 0x9442988d9d14aa 0x2aa419542af805a)))) (q (q (q (w 0x9bc5c74311895a 0x24d42758bbf0446 0x3aec19584930046 0xabc06986690896) (w 0x1abc132843e84df 0xc44334826f08ce 0xd4157802d01a6 0xb6157802d143a)) (q (w 0x13ac05f8b59010d 0xcac2498023126a 0x136c1778ebb1a62 0x1fc2258759005a) (w 0x367415780d30cd2 0x112445785a4805b 0x1b64196870f00ea 0xc1e185831b12))) (q (q (w 0x19a403f844b005a 0x10e4283849e805b 0x1d6429980ab12f6 0x1aa205fc6690896) (w 0x2b2a069c00f0a0e 0x21c1398aa31946 0x128424d8af30a3e 0x3c421b843b10e2)) (q (w 0x1fc3ac80bf1b12 0x163406985a10b2a 0x112c334802d0b3e 0x21c0118390810f) (w 0x19a4225802d0b1a 0x34c22784b28047 0x36242c6870f0156 0x19a43ac81050b3e))))))) (q (q (q (q (q (q (w 0xb622580231496 0x12cc24d851b087d 0x19a43ac8437095e 0xb422580231496) (w 0x34c2898794805b 0x113c387893a810f 0x112c043802c8157 0x8e33480230156)) (q (w 0xb61ac841d1359 0x1614399846d0a21 0x8e33480230b16 0x1da2043c11d088d) (w 0x1bc27340ab95aa 0x8c464e8158817f 0x8c4f540d3823a 0x274a078c251143a))) (q (q (w 0x1e0c51542658726 0x274c0118a5101e2 0x9be1cf82b481e3 0x48a10ec21d068d) (w 0x9c30f41238c6a 0x16002885084e7 0x3c82157c5b511ed 0x1432b42b589ca)) (q (w 0x102c53a42ef8006 0x1b44365847c8623 0x2a2195ce1d15aa 0x29bc2ad432d9342) (w 0xd6639b85bd06be 0xd641af8ab319f1 0x1d7a1acc0270e6e 0x1a8433386050e12)))) (q (q (q (w 0x64c2d088fa8723 0x153c4ff806b0ae2 0x284433386731426 0x1cbc1da88d70b26) (w 0x39c02f84908817 0x102e2058732883b 0x29ac46281ed1239 0x9c50a872b0fce)) (q (w 0x102c0548833135a 0x10fe39783b511ae 0x102c223cd7b0151 0x118c4e28d09138a) (w 0x2eaa224c0a10817 0xa140544047808e 0x86e10d80a8850b 0x113e07583250689))) (q (q (w 0x2b2a231ccdd1969 0x3a12233c1290266 0x1c341a1447d90aa 0x5e401284f08927) (w 0x1c4054449b9a7a 0x127e349801880e3 0x4a6013812911a1 0x23fa017c02f08a9)) (q (w 0x2062250c8f312a6 0x2882253c84312a6 0x2dfa26dc9af12a6 0x1baa273c20915da) (w 0xa0405445078d4a 0x16742c5840c8503 0x14260138a14881b 0x14461a5872b1872))))) (q (q (q (q (w 0x324c1b3823d0dc1 0x248a289c39b0642 0x30228fc8dd0eb6 0xb6448c809300ee) (w 0x2f4c1b38131024e 0x2b1446482d98a26 0x1d6c19083ef0dc2 0xe7419089fd073a)) (q (w 0xb62298c75b1142 0x213420886e115aa 0x2cbc298892b06b6 0x1d6c1ce89dd1142) (w 0xb660fe83210696 0x25a2060c8d30181 0x106c0c4835b891a 0xb843688acc8a63))) (q (q (w 0x14d62e98acc85c3 0x377c1a380250185 0x6c40d68acd0332 0x3bc42780930a6a) (w 0x106c298813d026e 0xb6457a889d1e7e 0xc840ea81cb03ba 0x2392012c1fd0376)) (q (w 0x260440189f10eea 0x2302061c02511b2 0x30c46181c10b2a 0x1982061c02511b2) (w 0xa3c1f7809715b2 0xc841098978812f 0x2ec72240ef873a 0x13c443884b3060e)))) (q (q (q (w 0xd9c09386f50106 0xc840778ad51192 0xe743ad802503fa 0x246205dc0c30e7e) (w 0x13b2077c87b0392 0x1bd4077812701d6 0x30c05d873f0eb6 0x26645e282528177)) (q (w 0x6b61ce80ef9326 0x4c409389871231 0x74c0e088a1035a 0x30c1ce875b0376) (w 0x15a461e41b18176 0x2284495805505ea 0x261c4f881790dce 0x1c741b3822901ea))) (q (q (w 0x12d44908ad50c76 0x247448c8729132a 0x4d409881271006 0x38f40d68997165e) (w 0xd2c48f851f11d2 0xe743ad81fd0642 0x165400a40f58152 0x5e430c81270262)) (q (w 0x6c40bcc39d11e2 0x35220d6c0c30376 0x2b545e983670796 0x2cbc049809700ee) (w 0x6b447e88b510e2 0x7f41908131024e 0x3d40e4839d0eb6 0x9406180bb0362)))))) (q (q (q (q (q (w 0xe7405d80ef0376 0x122012c1bb0186 0x106c0db88e10162 0x11d447489b70b8a) (w 0x7140dd83210696 0x1262ca8025039e 0x123403bc59f0f81 0x247c20d81890177)) (q (w 0x6ec02488fd116a 0x73c0e281db03ae 0x2c40604049804a 0xd846a9825312e2) (w 0x24c080813d0642 0xb5417040b19cbe 0x1b8410e40c18836 0x2c429a80c1030e))) (q (q (w 0x397c080894f0642 0xe6c289852c8163 0x247c72f841b0162 0x1654058c8fd116a) (w 0x76c0e281cf0092 0x3060dd802503ae 0x30e2e288ed183d 0x161474e818d0d9d)) (q (w 0x4ba077c28f0b22 0x30a07ac2951786 0x106c2e280f501de 0x30423a88e9026e) (w 0x7140e780490162 0x6ec01281d703b6 0x171424a817c804b 0x9401380499302)))) (q (q (q (w 0x71450c892a8163 0x2c401280270696 0x3044e788e48183 0x3060c88025004e) (w 0x2cbc328849b01ed 0xc8408f80c1073a 0x2aa060c0250376 0x66c2498d29051e)) (q (w 0x194407b86e10052 0xc841ce8063165e 0x16644e0402981aa 0x13c31887090ece) (w 0x9ac0148147009a 0x940dd80c10d7e 0x25d409240298162 0x39a432f81ff176e))) (q (q (w 0x9141cd8321184a 0x13c08f8960809f 0xc84014839b0ca2 0x29841a44029804a) (w 0xd7c20c8ad50dc2 0x16dc2e08eac809f 0x25b437086cd0eda 0x34406b809f009e)) (q (w 0x6ec19080290022 0x230a014c02501aa 0x2302027c1cf0382 0x5e204fc04f0792) (w 0xa404f81bb0382 0x261c45040ab8162 0x6ec4ee891903a6 0x101409380ab013e))))) (q (q (q (q (w 0xd2c014809f073a 0xa605880250642 0x63c365874f0edd 0x24e049819b0c42) (w 0x24e0498cd10dc1 0x7144728081149d 0x13c2eb8025004e 0x13e0588029026a)) (q (w 0x40404b8ad50125 0x230c4868919100e 0x4ec0a1809f009e 0x2c401481350b7a) (w 0x2362014c0250376 0x13e57a891f038a 0x28b2040c1350282 0x25e41080938eea))) (q (q (w 0x20401381db1456 0x2972040c0250052 0x67404088e50f02 0x94013834b009e) (w 0x19444b040818052 0xc84040839d00c6 0x72c4744063804a 0x70447e408183aa)) (q (w 0x5443ad808114ba 0x20603180290696 0x2ae79f8f0b11b1 0xa601480630102) (w 0x9c04f80490155 0x18e2ca8049804a 0x23640ee835b1139 0x20602781bb0312)))) (q (q (q (w 0x75c0ed80bb1169 0x13c20d81890102 0xa40dd804900c6 0xe7459784108093) (w 0xa4276804880c7 0x540e089188103 0x18c04080fb01d6 0x1243ad839d080a)) (q (w 0x9619080250052 0xa649581c511c9 0x2392024c0990159 0x247a031c907039e) (w 0x27c449587810b26 0x17340154081925a 0x1f8449e402b8b8e 0x13c41598acb086a))) (q (q (w 0x2642c884548133 0xb6c565409984a2 0x115421a84f11b3a 0x1dd441840ad899a) (w 0x2b41598acb006a 0x20e421a84f1127a 0x35ec27840998132 0x21c43bd893c815b)) (q (w 0x2a204cc4350132 0x26414c40ad815a 0xd441c4099886a 0x1cdc0b2855c8163) (w 0x3063c08aca8177 0x164c4388b8d0176 0x98c21c84370132 0x20c4058882f1062))))))))) (q (q (q (q (q (q (q (q (w 0x2ee01a88308163 0x30e29f85a10211 0x30c1b8810f0151 0x1ccc39b86670cea) (w 0x10e4058884f0182 0x164c43884f104c6 0x2ec4188099105e 0x2ee33b80a88163)) (q (w 0x1442060c5d11205 0x146c03d40c38e5a 0x35e01a840a80f7 0x36ea075c5bd0551) (w 0x9c71740ef8b9e 0x49638f829681eb 0x70a097c3751efd 0xe044af41378e56))) (q (q (w 0x51e2b1831c827b 0x14da0b2c575056d 0xdec261417984a2 0x6361c68b708313) (w 0x243a0c7c6810535 0xdec1f841918e36 0x6762b183f88337 0x18b20d6c3750585)) (q (w 0x1c8400f41b18c6e 0x23e38e808e803f 0x820dbc38d078d 0x1cbc000402186ea) (w 0x72610381ee8387 0x34a0e5c25105f1 0xf0424940d38702 0x2a20eac70d109a)))) (q (q (q (w 0x7be39d81dd875a 0x2a20ffc6750151 0x854054421d8606 0x84e10980a8842b) (w 0x2a2131c66f0151 0x19ac05442958cf2 0xa6e32f80a8852f 0x2a2154c3a30151)) (q (w 0xbfc05442b7860e 0x9c613880a88587 0x2a2041c0830151 0x1f40544085810a) (w 0x1e603c80a880fb 0x2a203ac0750151 0xe8405442198432 0xb661cd80a885ab))) (q (q (w 0x2a211ec23d0151 0x904054423f847e 0x91612280a88483 0x2a2121c2430151) (w 0xea405442e1874e 0x9f613e80a885f3 0x2a213dc27b0151 0x9fc05442838506)) (q (w 0x93e12b824e8153 0x892129c25704a5 0x95c111422584ae 0x22e12b808a8447) (w 0xec213fc2570611 0x95c33f42ff84ae 0xc1e12b867a8607 0xeba044c2570111))))) (q (q (q (q (w 0xe4c3c6425784ae 0xbce34182f28613 0x42218ec7750161 0x181a1adcb8d0b2a) (w 0x1dec05843618436 0x150407585588737 0x10e421b839b10e2 0x88a075c82f095e)) (q (w 0x88e30186070572 0xe6e4e4807f1385 0xe864d28243105d 0x93a1d1c6850161) (w 0xe744fe424f85ae 0xa5c1b043a78642 0xea60ff873a86c3 0x2b2c27883ad83ba))) (q (q (w 0x100470043af8746 0x1a6c5358ad7019a 0x206409780190fce 0xeac421822307ba) (w 0x10ec04c80b1074a 0x2b2c4178027108e 0x2b2c39d83af0746 0x2643ec40cd8746)) (q (w 0xec60a881fd0872 0x211c22d8dcd094d 0xf74339881b004e 0xebc1d8882f0162) (w 0x2b2c27880cd0cce 0x207c5f440cd8746 0x12e41d880cd0036 0x20bc21c8437095e)))) (q (q (q (w 0x2640a883a303fa 0x88a00dc0b10ea6 0x2641ad40cd8cce 0x367440d42238036) (w 0x15cc2b88acb06b7 0x213c278822310e2 0xe341d442238036 0x29c441743af86e2)) (q (w 0x1ccc339881b00d6 0x2b406688190412 0x4242ca8871075e 0x13c40588b8d01b6) (w 0x6c427843b0132 0xc7456540cd8446 0x12da066c82f019a 0x2064104806b0ad6))) (q (q (w 0x367433381ff1036 0x543ba8acb0e66 0x6c42784f10162 0x165441780cd1072) (w 0x2c43bd882e802b 0xd6a00ac01510e2 0x213c27880ad0516 0x2c601388470036)) (q (w 0x5405889f11085 0x2b456540b19596 0x199c0fc8606815b 0x10ec04c84f101d6) (w 0x26605888391596 0x33600a89f11595 0x5e4075c1a90289 0x14bc2de8b3f0456)))))) (q (q (q (q (q (w 0x21c427887331b3a 0x2b4066884314f2 0x20e400d884f0132 0x26600a8acb0162) (w 0x267443a40ad8746 0x15b438881b10a52 0x299c3fe845b15ae 0x2e9434683508163)) (q (w 0x33608e82310fa2 0x272084c6a51a81 0x6a473b81af07de 0x9c51d409d8202) (w 0x9c4e541019492 0x874161829c835f 0x88e1ee8dc683f3 0xc7604280bb0945))) (q (q (w 0x182a157c5bb055d 0x1be21adc6a308a2 0xe8e2d385c517e2 0x37f40bb81310159) (w 0xebe5b688d482ef 0xec62c285911c29 0xcd606f831b0669 0x4c609881270159)) (q (w 0x4ba1e0c82108c9 0xffc79943c7952e 0x8c41f4876b0d72 0x288c4d786430706) (w 0x115c235810b026a 0x347434b85c70e9a 0xf262d08464826b 0x2bdc1e5c7791459)))) (q (q (q (w 0x271c2e68a6509d6 0xfc60ee873687df 0x1f043bc85a31119 0x9c11b89c707de) (w 0x1e1c431802087df 0x1fd43fb8ac910aa 0x1ccc0ff8e010043 0x271c0138a23080e)) (q (w 0x10166e689ae87f3 0x18741598a2107f2 0x29dc48f83ef1452 0xfbe1e48a2b0a5e) (w 0xfe62978c4f1599 0xfe4589869700ed 0xfbe1f7852f189e 0x28ac1fcc2950e65))) (q (q (w 0x92a21bc3c9086b 0x223451085db0b9a 0x23641c087791dce 0x367451480271446) (w 0xf2451583ef0216 0x30b21c0c9c7086e 0xa4221bc7470aae 0x10dc51684398ef2)) (q (w 0x17b439b835f06ba 0x26bc4e380271dce 0xd761e48a2b0702 0x2a9c1fa832b0495) (w 0xcd40aa82c68657 0x8b43e9879904c2 0x355c5c5885d0466 0x22341958691127e))))) (q (q (q (q (w 0x17a410487210ef2 0x253c4ef8ee71442 0x288c31f86d5144a 0xbdc1e48a2b004e) (w 0x184430a837882ab 0xdc40aa42618c26 0x236439b8257138e 0xa441e48a2b07de)) (q (w 0x271a0aac3c91456 0xcae51582c78872 0x1a5412543358792 0xcd444683f319f6) (w 0x28ac4a781551b3a 0xfe41ae86970792 0x223a0aac3c91456 0x1da125c73303fe))) (q (q (w 0xd7601382370de2 0x2d2a03bc5cd00ed 0x2c3439b41038206 0xde62f78ccb000a) (w 0xde451082b3111d 0x312429780f509d6 0x2884258824a86f3 0x50406089af08a6)) (q (w 0x40c5c683790272 0x288c4a780771b6e 0x14bc013823711b2 0x2e2203bc35d0216) (w 0x332c002809d1b1a 0x4141ae894f0bde 0x14bc03b859f0f82 0x2e2204ec027046e)))) (q (q (q (w 0x40e51080c18566 0x276515834b013a 0x4e609d8c911309 0x4e44d7809d138d) (w 0x2e343e08a6508e6 0x8dc03b81050b3e 0x28ac1ae852f004e 0x2762d0888c80ef)) (q (w 0x28ac1f7815500ee 0x35c44641398792 0x15ac500832b02ab 0x28ac09c8a1111b2) (w 0x151c65a424b8792 0x1ca45358ad706ae 0xcd404e432b8462 0x136a19ac3c91456))) (q (q (w 0xfc430e83dd1b9a 0x284422d809d138e 0x28040138a230272 0xf24515824b066a) (w 0x72620081c88273 0x2744e380c10271 0x91a04ec3c91456 0x14bc3ba8a2d0c6a)) (q (w 0x284411b89c70183 0x18343998a2b0ec2 0x954232413988fe 0x14bc09c8a231b4a) (w 0x1ccc51587611422 0x91c232413988fe 0x1f9a123cdf1026a 0x17a418b812f0656))))))) (q (q (q (q (q (q (w 0xf04515424b8c76 0x28ac12387330657 0x4e609c8a010e66 0x9546f88cad0605) (w 0x1cbc09c84650df6 0x101451542478782 0x34640e481888607 0x29ac3c3835315f6)) (q (w 0x1cac1c387e70fda 0x2e220c4c231062e 0x72651589c70cce 0x35e442c85a91809) (w 0x1fb44a583531b3a 0x4bc3e18a291422 0x28843bc85e90496 0x23f41ed871f0392))) (q (q (w 0x1cac1a589c7070e 0x4e41818231062e 0x28ac0138a23013a 0x32b421f4139848e) (w 0x28843e0824b025e 0x288c159859d0b16 0x27447e83db004e 0x48a19ac317070e)) (q (w 0xcd406b81238a5e 0x271c1818139111a 0xd9a09cc2471456 0x2ffc44c8adb04a6) (w 0x3fc1ce8321074e 0x24e37d8092848f 0x14bc6538135046d 0x9546568f56826b)))) (q (q (q (w 0x271c07f8093026a 0x28ac04b861d1456 0x27409c89c70c3a 0x34742068a2c8127) (w 0x25c4a780c10eea 0x2b7c39b4097886a 0x162c51641359456 0x1b450887750182)) (q (w 0x271c0498097026a 0xbbc1e28da080db 0x312453285d10f82 0x9c11b852f1756) (w 0x36841e1847a8127 0x18d449a4097895a 0x24d204bc0970f82 0x3062e684eb15ee))) (q (q (w 0x9c11b852f012d 0x1ef40818a2c812f 0x5643d38ac904aa 0x25c5d58a650216) (w 0x23f40e7852f01ca 0x280446c806b0726 0x26bc2038e068207 0x21c43d28d5514d6)) (q (w 0x36c08380d102b2 0x17443e0891f1b42 0x2eac6248a650216 0xe4c0138a230a5e) (w 0x45463d84c681a3 0x2eda08ac3930462 0x4544d7839f0642 0x17446d0891f01b6))))) (q (q (q (q (w 0x3d43e0800b0006 0x288c297894f08f6 0x8dc500806b01a2 0x40c06880c1004e) (w 0x236447e81cf00d6 0x30601382371402 0x1cda068c2f90e6d 0x25c04981038552)) (q (w 0x15d451580c101a2 0x1b446c809d1402 0x1dd45154093938e 0x25a04ec733012f) (w 0x1de4514809d0ce6 0x2766f88254812f 0x24c04e80971459 0xb1c5004093938e))) (q (q (w 0x27606b8a2c812f 0x15b4515856b012e 0x1b446c80931422 0x24e35586ea80db) (w 0x1f7204bc4631c01 0x34ac0bb40c188a6 0x3ec10c834881a3 0x2edc6aa809881f7)) (q (w 0xaa414a87388133 0x12628c8048822b 0x9c297804709b1 0xc9410d8344808f) (w 0x94a09ac2e1126e 0x4ec5a0836905ae 0x189414141398652 0xa720bbc36d06d6)))) (q (q (q (w 0x2b54193836d047a 0x624514428393c2 0x28b43a38d9d0676 0x26bc03f8a210872) (w 0x289439b83a50756 0xfc44e380271446 0xa561c383f68313 0x62450089c7080a)) (q (w 0x18740138a2307e2 0x2740e487328313 0x624510872f0a82 0x62610d897e813b) (w 0x2762a0809d0655 0x7261b5804304f5 0xa02163c0f30159 0x90c03a817782ee))) (q (q (w 0x1763fe805c80eb 0x1564177c4e1107d 0x97402b82fc8607 0x55c070822f161e) (w 0x343c12d83e307aa 0xb143e9812f0412 0xce202bc3170f32 0x1a9c67d88a50992)) (q (w 0x32b412a41578e8e 0x271c3ba8a2d1042 0x32bc237422f84ea 0x9561178781006a) (w 0x222443f8ad70359 0xa741098284835b 0x200a022c23f008a 0x6b43fd8ad7019a)))))) (q (q (q (q (q (w 0xe0c279888910fe 0x1bb20d6c719149a 0x291a11fc6c50f52 0x156a12eca570046) (w 0x954236427585be 0xa6c12086c284ab 0x1df412a89d08483 0x2b2117c22f0f02)) (q (w 0x26004800f0026 0x1b94375867d03f1 0x4e2c9822e801f 0xa5c352821d0ddd) (w 0xa5c10d860a84ab 0x16f45958dec858b 0x114c26882ee85bf 0xfac20f8b8d05a2))) (q (q (w 0x35dc13a816305a3 0x1d9c3a781a90a5e 0x1b4c1a3427589d6 0x1bb4177898f0062) (w 0x239c1808575007a 0x2424391827503d6 0x2cac5218a0f148e 0xb6c0dd84e10216)) (q (w 0x12f46ea8d7f0352 0x1c34397817d0b2a 0x312427587670e9e 0x16f4128852f05be) (w 0x2b2018c013045e 0x53c6bb816305a2 0x35fc0d4852f1656 0x1d9c3a784bd1baa)))) (q (q (q (w 0x53e2de8c4909d6 0xbbc4c786d300c1 0xc042ba803d0dda 0x19040a781eb119e) (w 0x270c4e588f50e46 0x16543a780310eea 0x6ec3b382db0352 0x42c27084eb1afe)) (q (w 0x312459582df097a 0x16f429782511baa 0x4c397817d045e 0xb8c2838ac28063) (w 0x24b43278429137a 0x1b140e98add07fe 0x38a459e850b1afe 0x16142c885950bee))) (q (q (w 0x5f42eb81f3117e 0x5440fe822f0e5e 0x64444488130716 0x1dd4095846f0ad2) (w 0x2dec00980310f16 0xf60098775045e 0xc640bf86ff0775 0x1f1c3ef860f0076)) (q (w 0x10a443a892d05e2 0x74c0d88add0cfa 0x2cf4269850b1216 0x16442ca85f71c52) (w 0x1db445f83ff0b0a 0x1cbc0be85d703e6 0x116c526822f1a9a 0x22243fd88130716))))) (q (q (q (q (w 0x2da416485e914ce 0xf451c89590d72 0x15a40c8887f15ae 0x11bc3c5812b148e) (w 0x1dd45218a0f0062 0x4c3ba8b7b0026 0x10f46d8403b845e 0x32e4034895b110e)) (q (w 0x1d9c12a85070e12 0x15a432789a51586 0x86c16e8348807b 0x269213aca87052e) (w 0xe641d9830f048e 0x1e2c01e80ff04ea 0x116c2b4815103fa 0x275438b803108de))) (q (q (w 0x7cc45589cb0c82 0x24541ff872f02fa 0xf6117801315ba 0x177c42b85af0a05) (w 0x1d5c448889715ae 0x3c386873d0d22 0x269455084130ece 0x7d439783e70c9e)) (q (w 0x1c5c2b4815103fa 0x17a41ff89c30c82 0x22620fec9cb1392 0x3fc543802f0642) (w 0x242c33e81fd0fb2 0x2b745378915007a 0x142c6bf86c511ea 0x12642c8859509a6)))) (q (q (q (w 0x8bc6a6872f02fa 0xc4237801313aa 0xec241803b1386 0x259c245402f845e) (w 0x2cf201dc4f70a42 0x1d742ca84bf0612 0xec12a806b02ca 0x1ebc41589bd1586)) (q (w 0x2b444448887057e 0x1e2c397817d045e 0xc4237845b0532 0xe5c00987751486) (w 0x299c5b2403b8bde 0x317c08b87a518fe 0x36347b6403d872e 0xf6420d830d183a))) (q (q (w 0x1cbc0be822f02cb 0x148445f41fd8026 0xf4035806704aa 0x1a940fe8025125a) (w 0x5f41178ac3043e 0x116c14c878b0e5e 0x1dd4521803108de 0x3aba01dc03b0026)) (q (w 0x15446bf884107fe 0x16142c886f31c52 0x8bc08e82bf0e62 0x116c3c5872f02fa) (w 0x1dd4521803108de 0x24b20fec3970026 0x256462f86b9144e 0x21fc3d78ad70f3e)))))))) (q (q (q (q (q (q (w 0x28e439885e91112 0x1e2c237803b17de 0xe5c52189fb0062 0x1dd400981fd137a) (w 0xb640c48bee8077 0x36c43f81910e62 0xf42a98a6700d6 0x24b40e28117081e)) (q (w 0x26f401d85a70b8a 0x192c22d839703fa 0x1dd45218a0f148e 0x99c3c58013045e) (w 0xee018846f005e 0x269435982bf0e61 0x20ec215403d8c82 0x2b1c15887090e1a))) (q (q (w 0x106c2838767122a 0x142c6bf86c511ea 0x8bc35284990b2a 0xf4561828f0c82) (w 0x272c46789d50e2e 0x1e2c01782671386 0xec49e803108de 0x646009872f02fa)) (q (w 0x1e6c24584a90161 0x2b5c3cf882b1a16 0x21fc443885514ce 0x17a4320845b1102) (w 0x2b41d081c88163 0x874109810701e6 0xc841b88399109a 0x27240588e1f0e62)))) (q (q (q (w 0x5f41178ac30322 0x24f44df8d4d0e5e 0x1c5c01e834b0c82 0x270c4e588cf13aa) (w 0x1e2c01782670076 0x2c6009803108de 0x6467b686a30589 0x104c62386ab001d)) (q (w 0x27244ac80c90d72 0xc841b883990322 0x218c43f8e1f0e62 0x103c28a883d14ce) (w 0x17042db891518b2 0xf405885a70b8a 0x233c22d87170c82 0x270c4ea893d1396))) (q (q (w 0x8bc01782670076 0x11bc009872f02fa 0x1b22017c0310f16 0x17dc10489450982) (w 0x8bc1cc80130bae 0x1a1c375403b90aa 0x7ac06d83050a7e 0xec401812b1d8e)) (q (w 0x215456b892d0d1e 0x21fc561841b0f5e 0xecc4de88891102 0x11fc018846f035a) (w 0x974521829917de 0x165428d85e71472 0xe643628a6f1afe 0x1614714890b0176))))) (q (q (q (q (w 0xbc01185910eea 0x8bc009872f02fa 0x36c4f288948077 0xbd421487eb1016) (w 0x7cc2fb8209117e 0xec2b688e71006 0xffc53780bb0732 0x38a46bf86c51216)) (q (w 0x16442f385850376 0x146c018846f0bae 0x1dd451c825d045e 0x1cbc0be802f0046) (w 0x8bc3ba8b7b0026 0x1a64442403b8026 0xf61f382090d92 0x91c4d2823118b5))) (q (q (w 0x16544e58e53122a 0x2ec1cc8d7f07fe 0x2c601184991216 0x14fc348843d0119) (w 0x6cc18280db0dd6 0x255c48a81eb0e7a 0x2694561841b0642 0xf405888cf019a)) (q (w 0x21fc3fd8ad70d1e 0x11bc1d988891102 0x17b45f7847f0062 0x17a43a4893d13aa) (w 0x146c2f389cb1392 0x29bc2ca88f51afe 0x242c05d83990d8a 0xbc011803b0932)))) (q (q (q (w 0x8bc009872f02fa 0x5fc3d187e6807b 0x2361f38319024a 0x108454482e70361) (w 0x2254400832e8163 0x82443388610f32 0x12747b787b88193 0x28c05c8041034a)) (q (w 0x115c2a285470c56 0x1cf404680c90162 0x2b0c20c8767053e 0xf9c104824b134a) (w 0x27544e6878b1a9a 0x27243a489cb127a 0x134c28d85e70376 0x35fc1ff859511ea))) (q (q (w 0x2ec1cc86c514de 0x7cc01184991216 0x15b44678e53122a 0x5f4018846f007a) (w 0x8bc009802f0e5e 0xb4c13f40418076 0x134431586eb0163 0x91c3ec83eb091e)) (q (w 0x233c72981f30082 0x29bc05d803d0ada 0x16546bf86c51216 0x146c018846f0932) (w 0x5f40178023045e 0xbe01d80130e5e 0x16dc2e0803b1315 0x38a2017c22f005e)))))) (q (q (q (q (q (w 0xc632a82871352 0x11e427082d71d41 0x1446118ce50062 0x35cc14c826b0caa) (w 0x2de2018c6bf0eda 0x5f4017877504d6 0xee009822f0e5e 0x17cc38185f718ed)) (q (w 0x22fc18086eb0d22 0xa642eb82090aca 0x28e46b9874f0d7e 0x22243cc87d30a16) (w 0x1c94398888110aa 0x2fbc485829b0732 0x15a4397817d0062 0xbc01d847108de))) (q (q (w 0x1dd40098a0f045e 0x227c06d884c807b 0x28cc32489bd05fe 0x4ac0358c5f125a) (w 0x22243d7803d1006 0x11bc39285690e62 0x242c14d839908e2 0x1c3450782990076)) (q (w 0x1dd40188bef1ae6 0x8bc397817d005e 0x8bc0188c1b0026 0xbc009872f02fa) (w 0x17045bc40318eea 0xbc13580310077 0x4c397817d045e 0xec3b340318eea)))) (q (q (q (w 0x19743c48b19059e 0x1dd414c80310a36 0x5f435f822f04d6 0xc6009802f0e5e) (w 0x8ba01dc6551351 0xb3a01ec0310932 0x1afc64280419632 0x2b6c07f8060819b)) (q (w 0x26fc4d2841f00ae 0x1d3c35f876d139a 0x194c39287311112 0x165447a85690732) (w 0x35340a9847108de 0x27244ea87171386 0x24f46b980cd0caa 0x142c56e8031005e))) (q (q (w 0x4c397817d007a 0x30cc3154125845e 0x10642fe80b90a7e 0x22ac0348125049a) (w 0x29bc49e8add03e6 0x35cc38486bf0eda 0x20ac397817d0a16 0x194c3928731110e)) (q (w 0x1c5c6a681530732 0x11c4237856913aa 0x8bc009802f007a 0x75205cc0311386) (w 0xbfc02b889f01b6 0x245451983b9134a 0x2e4467806b0f42 0x23d406686551392))))) (q (q (q (q (w 0x1cc444487af0b2a 0x11c423787250ad2 0xe64329803d0a16 0x5f41178d7302a6) (w 0x26fc0178d4d0e5e 0x275438b893d139a 0x120c01889c30026 0x262a01ec22f0062)) (q (w 0x197406687670b82 0xc449e803d0a36 0x5f4017826b0d7e 0x4e009822f0e5e) (w 0xbe521828b1379 0x31243b684eb05bd 0x19f2018c5bd0a5e 0x142c36286ed0a0e))) (q (q (w 0x116022827c807b 0x2202bc311019d 0x145404940b98a16 0x33e2c880088127) (w 0x54e5e881258b0a 0x6462c285c30011 0x220d6c58500f5 0x6b42f341b18b82)) (q (w 0x17042db80088367 0x520d9c5910366 0xca400ac07100fa 0x90c0a1812c8393) (w 0x274508412d85b2 0x37446918558813b 0x7563b5876d0e16 0x7f60ed80251199)))) (w 0x114142807d0159 0x2cbc07b80b50586 0x86c170844f052e 0x8b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8855450575807863488632),(2,819742003801809029),(4,14631420108),(7,41210956519377665922317673113608208546),(9,121),(10,689131016530862120),(11,138555177050236),(12,3984960646211910934569),(13,84122438516868),(15,8782545832198088765692615363829798),(16,11474338740137988890665),(17,16175112393),(18,100609676443681),(19,2040039),(20,9150296712871999447073),(21,131956362371276),(22,963870386418819095),(23,623991299749632836744430034969),(24,1035951623783383230),(26,2072663),(27,7181353014),(28,136893493067800),(29,8892402627248280838349),(30,5030634338326086413460852381687849),(31,128450951049373550557331463),(32,621518746283587820613986033826),(34,72846229970236628315570216),(35,9187446932589075677321),(36,596749062287482804495784673415),(37,126457260597391),(39,1008893188150665249),(40,132506655170695),(43,37728468048358351206900720697088166418755809959961),(45,125908510998661),(46,983027758150590121552694681609),(48,71939683449717865602777140),(49,9150287705672744706081),(54,15033172057),(56,84121834545192),(58,70125113957529070190256168),(59,554662124742059427669539225696),(60,79723788017704),(61,123709689569481),(62,84121834528808),(63,15369576601),(64,6752219967892903854110),(65,84122371432488),(66,110511187370024),(67,2535519104199723463555937063870484),(68,7379346223155702169641),(69,900803498022608937),(70,2535603276566571607838650339155997),(71,8458074321168365905515481684746257),(72,623994626140779625236309573831),(73,8892402623948134940845),(75,257522661627091298389806456873),(76,532369834232725851930268565624),(78,123159664861280),(79,711654513232584737),(80,16644751446),(83,389300641935207681905832873525591345864708),(84,8560081975006121230376),(85,1008892088639037473),(86,9798992004),(87,107901241338854799837470745),(88,797231701709414441),(92,1085491219885859020),(93,132506789158952),(94,15620214017937585642841472216328249366),(95,932355636938809479),(96,1031442522436575284),(97,14362271799),(99,72845455256526777952116878),(100,888904420649810469292301787177),(102,9261351020071243874466),(103,15101280462),(104,828762947488784520),(105,17282053248811273806551123588829839368),(106,127008962437172),(107,16980582614),(117,57732923226604486394003590),(119,118211392823431),(120,136354811420792),(121,10000425012),(122,1121518367436030152),(125,6936804518167793008680),(127,10268876852),(128,8053940326),(129,16711606312),(130,10537312308),(131,10000310324),(132,1085494519158644900),(135,68912350773724520380702745),(137,2150098845719631791801134525636612),(138,136902688038952),(140,20770972434753861260879126160298131476),(141,540414923435370218672915406966763999666194),(143,1966243),(145,16980508887),(146,1843406),(148,1121514518138265747),(149,138548733771828),(150,968374534258720808),(151,11363649245956488470569),(152,100615582834820),(154,7379386761600534216744),(155,4169428086949006450729),(156,69521167556555819269013545),(158,89464311009554755215458329),(159,968361341193584704),(163,99135754568063921825587208),(164,102265185861787),(166,1491011),(167,9298244504369298530457),(169,132506252402848),(170,136903559970912),(171,1139543210634526772),(178,72846488526432220692643999),(187,70124486763717618589302824),(188,1121520017173307552),(189,1022575346974888866813080494109),(190,16913465584),(193,1126031863674814663),(194,968361341596360756),(195,6420241645857945133108),(196,8449437548705657290792),(197,594281345004065825439253545012),(198,89464237222577360865640473),(199,33853944789819433645621292),(200,123710025072799),(201,250090486701993780275893706760),(202,103365100068916),(205,232759024215745508842280312857),(206,255046177048793809618980880415),(207,5679688743552974874559735167918100),(208,1139534965237276850),(214,15101206729),(215,16710942784),(216,123710025187532),(217,15101141152),(218,1135043453593067585),(219,2048741269480584727788373781192724),(225,9187559536326473875604),(228,6752314559432829083688),(229,1026944424528330884),(234,1035949974515941566),(238,136901614051368),(246,139104395845791),(247,136904768167976),(248,93393873249063318258499606),(249,1085491220153835665),(250,548888),(251,1121500773101920308),(252,1085469776657268776),(253,1117010368754556953),(254,5608247083309310836769),(255,136905372803112),(262,68623788869191541580756768720429432836),(263,2109620692288900960889202582650885),(264,3434472668208656014158568672651578567322386438),(265,95118829191208),(266,95118829854760),(267,16980295833),(268,90718635196456),(269,125905154768936),(270,132503030833192),(271,125905692565556),(272,125905155432500),(273,11363757335096324431892),(274,1026915284114505769),(275,1116958684795822145),(277,1049462422665494718),(283,126458535796936),(284,262460819745340580137078677510),(285,13171245515396144726036),(286,100617059360808),(287,1085495067975213232),(288,1085494518957334568),(289,100616522227752),(290,127005875298344),(291,76170812962240048384081961),(293,2089338279965867190623188763975721),(294,1040455772629557383),(295,860287595594170409),(296,15101255881),(297,1035923583015108649),(298,1085493418237730856),(299,833265996822650921),(301,8782575543664582236356120462827556),(304,7261652340915469336242008647065639),(305,136904835899432),(306,1116958682111090713),(308,107599010140683813456879657),(309,132506655138011),(310,2109625641027444592700574591664153),(311,1139547607204642868),(312,128104984256552),(313,1121520016971981000),(315,257522661258232982507327135769),(316,33854018603818425759678508),(317,6789194543930004275240),(318,8560118009300832780328),(320,8560118003803140194344),(321,6789226072425796649000),(322,8560118009300698333224),(323,1085494519158989007),(324,1031425481684066356),(325,3800421132487614603289),(328,1121519466007363680),(329,255046176679795871702692831273),(330,255046176679795873351960272937),(331,132506789388328),(333,132506789404712),(334,102266259734690),(338,5679292592766212039651323606720537),(339,107598678058756990325628973),(340,136901614297128),(342,1134989028707237940),(343,9150598493086072537208),(345,16712081637),(346,1044962122311278799),(347,132503030603816),(350,1085491215523258463),(352,14698397855),(355,81922609938484),(358,17281748995341499459411999600389816328),(359,75868876875959185482023074),(362,101717107744808),(364,101717106917416),(366,8892375593003582464162),(367,8486515702034146640072),(368,101715093651496),(374,1085494519158644788),(375,1085497266461532336),(377,29962032558117280240548112107304732894605932175378),(380,136901613223976),(383,1116994424628510761),(384,1085469776657268881),(385,72846488494901527555203248),(387,8855486620552901754921),(389,1035941177416278183),(390,137454054465695),(393,8560329696077853892743),(398,8892267502764704342056),(399,262463237633895815541051154436),(400,12282388532),(401,12550823988),(402,12013690932),(406,1031427681042202664),(407,11363464596172608667668),(414,1022565072027804383796517068822),(415,1785012994253444884350391602585608),(416,846777896962129972),(417,846777896961998900),(418,828760198978109492),(419,846774597487591476),(420,846777896022474804),(422,153824911597242194917143757599635736240136),(423,8376907544552654404374835960995895),(424,11437260579666835849238),(426,84672462872628),(428,9187559536327413719223),(429,1085495068914720932),(432,8892362092100639424552),(433,35667259745789626152296489),(439,136355549724792),(447,99139185689483229163495449),(455,108202661339699891323461673),(456,9335174030110768988324),(458,8377249254085287559378848803184665),(460,15099961385),(461,84119351001152),(462,101717107744820),(463,136901614297140),(465,337597497046226880337922106225526971768840),(467,103366375186484),(468,136905372401704),(470,136905372147752),(471,7379409281793667956759),(472,123708883795992),(474,117658012811350),(475,8376927355219875934825392908984358),(478,105016045478050),(483,11474329710398745780265),(485,1135030258983764033),(486,107601666485341776270606372),(488,14905446628856040955950),(489,287228385538451353318900047892),(491,8338874177855457427618),(492,14698340511),(495,9150485859658302169097),(498,1080973870120894529),(500,15973703895),(501,105015575683230),(502,564564133899063447984381394997),(508,16711753768),(510,123153691844704),(517,139104932773974),(518,1139528916715233442),(520,828762946817654836),(522,1080990367828746281),(523,122060220391571),(526,1785000614852978257084345745612805),(529,2089338279360887753965761592606728),(530,7261357684283166105865730734260265),(531,131951596675096),(535,12618104422856315822147),(536,1139536613632090276),(545,1459208065542299652),(546,6653432566578965880624837587697668),(547,16712081448),(548,16980295766),(551,828752501658509364),(556,132506252337312),(560,107899876279781799720288264),(563,9150553418602596302968),(568,15503909071),(571,131951059410985),(574,126034796807881184953008164),(578,8486511133003174191143),(580,17281748958198159534392939240327659537),(582,7637807818416556523665),(584,1785000614852978234564148115701768),(587,1121506268646277172),(588,15101182016),(591,37783101291044110716018729),(592,37886689664686391772209301811915726876),(597,2089306092919866334079714331009055),(601,932334193106534532),(602,828757449729155124),(603,26598766346961997491544072),(605,257522055762161382530610438152),(606,123709488226464),(610,126035128835749417312296977),(611,11437274089914821238809),(613,1080989819751440537),(615,76171219038349435975893189),(616,138554371768492),(618,7895909108658213396501),(619,1393949038524403711302006833300558317315342344),(620,69521167673658756234920070),(622,13208332683068297371689),(623,15620214017937585642841472216059789332),(625,8892371100950370828488),(627,2048704127350507946611672023728136),(628,9224335917139552092294),(631,136904768413748),(639,2150190453584585897409895756611588),(640,1117015317564457080),(642,19275590939496133135402816916963901460),(644,136903559790678),(654,123708548309137),(658,594281344819589377503037784199),(659,1121462282208215064),(666,122606218092677),(668,1026930676136566916),(676,9335169526508591439992),(678,12617996333166656798742),(679,68912350773729468183027737),(690,732891938021772502625274855441),(695,732891938021772498227228360729),(699,1683876422283803795685861525340969428261740552),(701,15385147559110341443610),(711,136905305628891),(717,1121528812728401992),(724,107598678045244540498288645),(725,16979066908),(732,139104865665144),(735,123709488029855),(740,120410952949910),(746,1080990367828746304),(748,103366958002694579468787734),(750,1121528808567537688),(752,123709957972128),(758,15436906723),(760,1013411083510341782),(765,1130504672009945140),(767,136354877857879),(772,846777897297674292),(782,16711360564),(785,2535519094830290084594336279961608),(787,1076477972511776935),(788,693273021061321341265084882961),(789,72846562295392469364818062),(791,323987365606065701964321156655131144691720),(798,626473221542612510257459929129),(813,732891937726584056802737004552),(817,846777896961876020),(818,2150190453584401461496005454520324),(830,9150634525732254580777),(836,32702415023542671729326757736682542253991788879876),(837,732891939054790170753278222344),(846,596757225119557095734436561030),(847,8560329691126360490116),(854,107603142224867123278454820),(855,136354543026296),(859,1135037413527748780),(862,1648379043718479918),(875,136355548766273),(877,13208945173718608044105),(878,93391585744695292663595016),(881,1080930438539386967),(888,14430101654),(892,1906764406486890619787100750528520),(899,732891939128536606404528775175),(906,124258908332084),(915,138554573062256),(930,16845930644),(933,1135044011402985568),(936,1017933926738911410),(942,99135717629532080812924953),(953,8892344071653944557730),(955,136904768167988),(962,1751936540138848260),(963,3481897),(964,1085494518890438832),(967,1823994134176776196),(968,1842008532686258180),(969,123709756670112),(971,3514653),(972,3547445),(974,1769972931565568044),(982,3514649),(983,3547417),(984,93091900066591641499508756),(985,3416349),(986,103366958029716727928602697),(987,3383583),(989,3514655),(990,93091014645392451370721300),(993,93997782959210404992327709),(994,139104865599608),(998,3449129),(999,855785096552194183),(1000,13208364209366676987945),(1001,3547433),(1002,126035017979635242799349786),(1003,14352044320389790793794),(1004,115461875507252),(1005,14499618272979467206722),(1007,1842030525603495980),(1009,1121528813668040776),(1012,2531609),(1013,1318510146938183532983522861252628),(1016,16711950460),(1021,3547447),(1022,12618036865012607426579),(1023,465545827166514644037136952800634645184599),(1025,138546787024920),(1026,32038895686789422668677150),(1033,3547457),(1034,31133566412668951580811305),(1043,3449161),(1044,3481929),(1045,3514697),(1050,262470492037476332793191841836),(1051,84628054292737532555853841),(1060,1135044010328334432),(1061,1135037413527748797),(1062,828760199582089268),(1066,3416421),(1068,3481957),(1069,849258302821425414186044153894),(1071,93694961046367352297766943),(1073,3481959),(1076,15089828501747556081668),(1077,1044962122311327951),(1083,596756620361503886289763745926),(1084,232759326963731770060076130335),(1086,26296534901074886576562205),(1093,257522661258232974810745610247),(1094,138555176222816),(1095,131956428742752),(1097,3416445),(1098,1032473428561865710277509947433),(1100,76169374120717993496444980),(1101,1134992872366907445),(1105,1080963974516187190),(1106,1139514621251829812),(1107,9334903782793958146100),(1110,8412661166796424061076),(1123,1035942826683719814),(1125,1080981566702403649),(1141,963856090553565245),(1143,1022418281489924148),(1147,1117012568181407864),(1157,9298244508218461790415),(1160,100063947661366),(1171,1459208065542299657),(1175,1022571721747150195846537592854),(1176,9335137987015602331700),(1178,138553499181212),(1179,125357748543540),(1180,17281444722055918590855415388765945873),(1181,115462210887732),(1184,1022614034150836707867652309014),(1185,9150409303414520447096),(1186,13134545706772720951337),(1187,255041944922882352690147565590),(1188,14942159953224739758086),(1189,93393320049403090404974596),(1190,900803498021822473),(1192,968356937307963422),(1193,255046176163273525740431646761),(1194,108202919607636519910301769),(1196,13208364209366677250121),(1197,1031448572636569773),(1198,136901479104536),(1200,6789203555527171481652),(1202,8301967165713808564359),(1207,968358592548855860),(1209,1085491219684073617),(1212,828760198978150452),(1214,118210989957172),(1220,2352977417766710846771277022306323),(1222,127008694198462),(1223,896305396288897076),(1224,85770296500252),(1229,1139532763529199668),(1230,67963718123630520544414784668303507460),(1231,8892330547110898663476),(1235,136347764326487),(1260,103366958002694580072947734),(1267,122060489285767),(1269,136355548954711),(1270,74961850249135622187843636),(1271,76171182117838041390915780),(1272,16711606324),(1276,1085498366040080493),(1278,846777896962039860),(1305,1085494518890291359),(1317,13154541620),(1324,767558491468895913001538101270),(1325,103366442246196),(1327,8892375604550803234868),(1329,255044967753976253774043537433),(1330,118211594543302),(1331,3383639),(1332,9335174030110769053884),(1333,3383607),(1334,2547993),(1335,15973728467),(1337,950360687451996212),(1340,68912350773723970624888857),(1343,136354542354552),(1344,15100510328),(1345,11363568183911840456729),(1346,833231906056503320),(1348,108203214782563847118823494),(1349,16644964477),(1352,8892371097099261198495),(1355,2548021),(1356,137455128600766),(1358,828762948696793238),(1375,7933005284632488460420),(1377,1085489568269303970),(1379,105015844151461),(1380,3416373),(1381,1116972980930379896),(1382,13825712261),(1383,1040455223410835663),(1386,105015642783906),(1387,3383655),(1389,138551150108828),(1390,123709018071193),(1392,136351656124457),(1395,255046176052530008154142220296),(1400,693275741144415467583859531798),(1403,16980492510),(1404,2089338279360887753966861708214294),(1408,93091900066591091609247764),(1409,93091568025198314727579684),(1411,11437373174605322559519),(1415,732891939054749636707565772838),(1418,107598124629397786098835497),(1419,72846562326915467196104877),(1420,1085498367650955437),(1427,67103316034419602213765266),(1429,123709488251015),(1432,17281748935912820717348933904443293704),(1434,123708884189256),(1441,2089338274222657872699507758735368),(1445,999917325649092740),(1446,85768416796697),(1447,1139522868192993376),(1449,93694961046367352297668639),(1455,1044961022799282309),(1459,1135045107491635356),(1460,13208332683068834390054),(1463,1135007168165584950),(1465,137454121574547),(1466,130856783405215),(1470,93696104744499372399837215),(1472,702630265642000437),(1475,14027448383),(1478,14430011540),(1480,1085498367650930864),(1482,18777130473263230519975806581998821396),(1483,124825391300854247923982358),(1485,2039865),(1488,2150128559605231334346751075393563),(1491,963857191877664901),(1494,900799093062967305),(1495,137454054523039),(1498,100063611658294),(1500,136355548995704),(1508,114852565098911132782813244),(1511,1085491220154278048),(1515,1071983720074371111),(1522,8855401035659521876039),(1538,7379517371482253041727),(1541,8892371098750474584199),(1542,1117002664724062233),(1544,9297978754048064987190),(1546,9298194926832661831741),(1547,9298059818841827450941),(1550,1130533264211607716),(1552,999917328870596761),(1553,132506655170758),(1558,16980361406),(1564,136353804632183),(1567,1117018059497611305),(1572,14899929286),(1573,886400735277397602011667947561),(1574,7674777890300112208007),(1583,693273021577870709375000322056),(1586,9150553421901131186296),(1591,262463237744553761983627837444),(1595,93091014622876103306788905),(1603,107598678076773038438522948),(1605,1135012121739755550),(1615,17281748935912820717339926705188536328),(1619,9298167939327006572692),(1621,139104395993295),(1622,139104395911375),(1626,108202698242201285109932073),(1630,136347831435361),(1637,1026936177184374916),(1638,68627683121560512525266279196591964182),(1642,8412697197792869286036),(1643,1130534363924848806),(1645,1071984270166966470),(1648,17281282455350844531259953460212400136),(1650,132506655170726),(1651,1135017063770292289),(1652,138554572021825),(1658,131949784735808),(1659,16913399905),(1673,60819442201985711515046592591381970990),(1689,85836574302007384460206100),(1701,855785096552300583),(1708,1085491220154228896),(1717,132506050871471),(1721,137455128600798),(1722,108202919607636518030991401),(1723,122060220588185),(1724,14429708441),(1727,132506252337342),(1729,139104396026044),(1732,125908175888532),(1733,130856984756383),(1734,132505044238495),(1739,118211594543254),(1742,16712081609),(1743,20273120547284908781218140492195577876),(1744,14094540948),(1748,108207678930658481849253958),(1754,123709018071185),(1758,14899929223),(1765,132506051010750),(1766,16711606425),(1770,15101255830),(1784,14430101705),(1786,132506655113427),(1788,8892375602350102446216),(1792,11437445230550093045801),(1793,1135043453593198657),(1795,93695551328666361425813529),(1800,76171219011327288455856332),(1833,1085491218744598681),(1848,8301863596116719902868),(1850,107598678076772488547999780),(1851,105014904504479),(1862,693273021577830175329086578713),(1871,1117016417612570744),(1881,1117016417612955768),(1886,20273120547284908781218140492195332115),(1888,9297983259302731743356),(1889,74962293160180313788874872),(1891,693273021577870709375000322068),(1892,126456051982423),(1893,62871780364728738858016904),(1899,716156463525953600),(1904,9187527987482803634230),(1905,16980238526),(1907,16711983305),(1911,9150490368207477612664),(1915,9150611947249232846885),(1926,549700692145365843807275499662),(1928,1121528258879160374),(1931,1004414880512729160),(1932,693273021061361875310730199057),(1943,69121965406459675224003245069211983910),(1946,1130507972356915350),(1968,16980230172),(1974,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2205ac5970011 0xb0400440f78b32 0xef413d422f9afe 0x171c004425d86ca) (w 0x9d604e88d884cf 0x33443585150011 0x9ac2de8d730e12 0x55c1f4800884ff)) (q (w 0x7e458b4299995a 0x17145ba8a9119b6 0xafe135829b0d7e 0x22160c3230ea1) (w 0x55c13342c38b96 0x1020abcc2d195a 0x1afc54c87890cba 0x322c4de40418a36))) (q (q (w 0x3394028824e84cf 0x32ac2c380b4849f 0x1dac3a68008816b 0x2292162c5bd1afe) (w 0xb466c182990d8e 0x362a07bc58901ed 0x22169c6b907fe 0xee35f826b0076)) (q (w 0x1674015840d1891 0x162c004411f823e 0xb6e2ce8cad05af 0xb9e185804d0ac1) (w 0x44003800d0159 0xa5c1f584d0800f 0x1d3c0fc823f05de 0xc436281a90ece)))) (q (q (q (w 0x94416d852f05be 0x1c0a98c491baa 0x1c14d827e801b 0x25403c80c48023) (w 0x7e412a81eb07da 0x104c56a841b1aee 0xc40a98dd5001a 0x312459588c70096)) (q (w 0x94429780110b2a 0x1d3466a400d800e 0x1e632d88b08097 0x368200dc0fd0035) (w 0x2e0204ac52f01fe 0x173c78640c587ba 0x50428780b3018e 0x1cd2059c00703be))) (q (q (w 0x8ec4a240c784c6 0xb9c79a40fd8412 0x36343b588770e16 0x1744013841b0282) (w 0x77e13187328283 0x4e211dc2b31441 0x22005c0270016 0x54a09cc50d0a2e)) (q (w 0x1ac230423f83ca 0x3216dc38d128a 0x1634004400d8b7a 0x32b43e242e78b3e) (w 0x1b5c3bd8a5505df 0xbf651582f193a6 0x2ce05985c90011 0x1ec2184c5cd1b95))))) (q (q (q (q (w 0xf9c07283770dba 0xa76003829c8617 0x229a187c00715a9 0x1c2594311800e) (w 0xc9e00389308633 0x263a195c00712c1 0x1c0c34335800e 0x9be003826e830f)) (q (w 0x2d2a16ec00705b9 0x1c73b4339800e 0xd4e00383bc8677 0xb3a1abc0071585) (w 0x1c1eb42cf800e 0xc06003830086bb 0x72a1b4c0070ee5 0x1c0c541cb800e))) (q (q (w 0xde60038abe8317 0x262022c0070089 0x1c12e4099800e 0x7e600381f884bb) (w 0x3a066c0070199 0x1c13f400f800e 0xa0e003828284ff 0xafa14cc0070531)) (q (w 0x1c0ab42bf800e 0x106003804082af 0xbf2003c00705a1 0x164c17e400d801a) (w 0x341c0c17d05a3 0xe0e2ca82fc801b 0xc3c0f583050079 0xb1423889bb0836)))) (q (q (q (w 0x42c2c886af0616 0x1de45288dd502a6 0x241c03182d114aa 0x3403589d305fa) (w 0x9441c188e5141a 0x3b400a400d85fa 0xc2e05a838085a3 0x14bc185814f05bd)) (q (w 0x341788a2b0702 0xe0417e8011029f 0x28dc25d89ba85e3 0x1954610806905ea) (w 0x9fc53788bd0c66 0x53c35f85bd12e6 0x274c1ed82fd05e2 0xe04483800d141a))) (q (q (w 0x53c12882fc829f 0x53c2d081b4829f 0xe0213fca2b13a6 0x53c006827f047e) (w 0x53e0918cf6801b 0x1cca077c0ef0631 0x140e5423f860e 0x12f40ea82630352)) (q (w 0xb7c2de87330397 0x9c1a583fd1baa 0x3213fc00d0a5e 0xaa448842f19092) (w 0x48c446827f0e6e 0x72a13fc00d029e 0xb7c2de87330552 0x9fc51487371baa)))))) (q (q (q (q (q (w 0x53c00680270a5e 0x33e2dd80ce8397 0x53c09182f11451 0x1cdc1ac825684ff) (w 0x9fc01385bd03aa 0x365a0e5c00d0396 0x271a0eac3190266 0x1e0c1e5414f829e)) (q (w 0x5e20a7c14f0246 0x1cdc2de8dd502d2 0x33a20a7c14f02f3 0x53c4e88a290246) (w 0x53e00681cb02f2 0x271a0bcc11f19ed 0x94444741cb84a2 0x53c0bc811f111a))) (q (q (w 0x1104107414f801a 0x34223814e82f3 0x19943c3818c841f 0x6dc22082a30f56) (w 0xb6c2488c9f02c2 0x6de035838d0412 0x136402380490165 0x2d3448a89511156)) (q (w 0x9c0dd81c703b2 0x22023c34b0a5e 0x252a024ccad0b3a 0xd7c37840b382f2) (w 0x6da0bcc7370612 0x271c06d8571008e 0x95c0bc82df19aa 0x27242978737046e)))) (q (q (q (w 0x272c4e686450566 0x83c4e188cf137e 0x11e0a7800d004e 0x6da0e3cd9719a9) (w 0x1dec51c8a4313f6 0x6da0eccce70ae2 0x280451189df00da 0x13c06d81d91442)) (q (w 0x5e401b82df19aa 0x95c024834b0282 0xacc11b863303fe 0x150429787330e6e) (w 0x340a78047004e 0x7663bd88d8806f 0x1240bc88e705be 0x1cdc11b81ff04ae))) (q (q (w 0xdc013852f0e66 0x36740a7800d008e 0x71a01bc00d029e 0x54c39b816902da) (w 0x11e29782730566 0x299421e84571029 0x14bc07c88ad171a 0x26944e480271396)) (q (w 0x2cc19840f99b9a 0x3e465380c501b6 0x1c8410485e9062e 0x272c4e489a513aa) (w 0x14bc01382371386 0x1dec52140b39b9a 0x28e40108b7c81f3 0x1dec3958231125a))))) (q (q (q (q (w 0xdc405980f916de 0x12439b863303fe 0xacc6bc8dcd0e66 0x862eb8027046e) (w 0x101c1ee83c71c01 0x288c11d89c7135e 0x124023891f111a 0xeb401382371af2)) (q (w 0xdc6ce80211b9a 0x2872006c00d029e 0xde0068021934e 0xdba023c0e50231) (w 0xf6c05e4049801a 0x2ce0ed85670712 0x14143d28705172d 0xf7438f8389033e))) (q (q (w 0x2f60068a1d022e 0x1a2208cc00d0b71 0x1c0c103820315ae 0x18a431184910f4a) (w 0x394322806b039a 0x29ac02b414f87ce 0x11e1f3804680af 0x3940de83e709bd)) (q (w 0x4640da4179822e 0x1dec010419f93a6 0x71e00689d31456 0x1ae412a8959146d) (w 0x2904117876d0a2a 0x2b5c15f83570836 0x71c50680490f4a 0x39404389bb0b4e)))) (q (q (q (w 0x7ec0318a1d120e 0xdc1ee88e5001a 0x26c11741cd93a6 0xadc06583570836) (w 0x22f402a81e30a42 0x1240e6862902c2 0x169c0e38a0d0712 0x241c07280871376)) (q (w 0x340fd8063143a 0x274c01b83dd11ca 0xa6c1228cd68137 0x2f452086bf1ae6) (w 0x21c4dd809b1256 0x2874483806301ca 0x340fd8a0d0092 0x274c01b83dd11ca))) (q (q (w 0x16540e3409b8b4e 0x106c2cc822e817b 0x26e05e809a8197 0x2b2453385d90665) (w 0x5760ae87a70f4a 0x29040e6c37f1839 0x28cc18688290d4a 0x8044dd87ab06ae)) (q (w 0x12dc0438161146e 0x241c03180e50326 0x340fd8389143a 0x169c4e9803707ba) (w 0x2394506809b00d6 0x80e05e81c70092 0x28dc10081091481 0x1ac0c984b7128e))))))) (q (q (q (q (q (q (w 0x15c4dd8357022e 0xa943d287a71592 0x2924506809b03f6 0xe2449585a70092) (w 0x28744e9820311ca 0x23da02bc037001a 0x1654483409b8e9a 0x15e0e380570213)) (q (w 0x2a0c3da8a331481 0x1e9c3d28ac914ce 0x21c0b0892b1376 0x241c03180e502f2) (w 0x28341c48049143a 0x71c472800d03f6 0x15c4e9803707ba 0x12343574203817a))) (q (q (w 0x26ec08581e30836 0x5e404384df1256 0x2874483806301ca 0xf7400681fb0712) (w 0xf7c02b89d3006e 0x16540e388e50406 0x1ab43754037838e 0x29043f682e310b2)) (q (w 0x2ec10487bd0fd6 0x35fc48583ff0cba 0xf6c03183890d8a 0x146c48380e513a6) (w 0x28dc08c8a550e3e 0x12401b88e50046 0x28ac357819f1456 0x16545154037833e)))) (q (q (q (w 0xde05e803680af 0x5da043c3750495 0xa6c122836b0392 0x3b400d40bd85aa) (w 0x152477187c48037 0x16bc0c0857a82f3 0x16442c28ec28303 0x28ac02481c795ba)) (q (w 0xfa0e4c037033e 0x29402c803f8452 0xa5c10880a908ba 0x1d043ea40598bde) (w 0x28dc26288351742 0xba42d785b100b2 0x5c40f488bd014e 0x28ac01b8a4913ee))) (q (q (w 0x101c0248317033e 0x1eec17187f70242 0x3a407080db0ff2 0x2c0c15082010446) (w 0xdcc58387f51592 0xf6c01a8a550e3e 0x28744dd89d310fa 0x29401f4203801a)) (q (w 0xa5c108827d08ba 0x2f3c357403f8bde 0x332c01f816f014b 0x14cc45e80a70b4e) (w 0x15400a807d0106 0x12418b8a4913ee 0xdc0cf8a2b141a 0x1fdc1718121080e))))) (q (q (q (q (w 0x38406d87f90f76 0xa84100822301d2 0x2c1c3fa8ac91606 0xd452a871f06e6) (w 0x724495887d07b6 0x3450e89bb13a6 0x28dc57c8a40807f 0x9ec02c829b0452)) (q (w 0x7a40b488bd050a 0x67c515803713ee 0x1fdc0908049062e 0x1fd45648b030402) (w 0xdcc0068a1d160e 0x29202cc9bb13a6 0x80c02c85911d66 0x2c0c07082a1007e))) (q (q (w 0x2954564871f0446 0x21f401a87f505c6 0xf6c0e4892b160e 0x274c1b9800d143a) (w 0x28ac50680491376 0x67c5158109033e 0x2a42758626807f 0xd41718201099e)) (q (w 0xdcc1ed887d1606 0x42458387f51592 0xc740118a370e42 0x2ec042851b094a) (w 0x28ac01b803f0092 0x274c0e4892b033e 0xfe0068a1d1376 0x78473882d101a1)))) (q (q (q (w 0x1d040bd405985aa 0x255430d82c90472 0x17a419b87e715ae 0xa5c13d8a370402) (w 0xa7c10e83150c66 0xffc141836b02ee 0xcc121845b06da 0x36c00d8a410bfe)) (q (w 0x28745248175017a 0x24ac024834b001a 0x79448383db00b2 0x28ac01f82d501a2) (w 0x1c7c4e98037033e 0x35fc04d876a8037 0x87410a827b06ca 0x250c2c88eb306ae))) (q (q (w 0xb5408c8a550036 0x28ac01f8a0d0092 0x52200dc037033e 0x5cc0f28283051e) (w 0x14cc093832901b2 0x16400d801501da 0xfc16a819f1456 0x87434e4015806e)) (q (w 0x3405e828300ea 0xc7405d803f05aa 0xdc00a80490a36 0x250a00dc19f1456) (w 0x2ec6fc801b089a 0xfc0248015010a 0x560cf8a2b006e 0xbd475981f31179)))))) (q (q (q (q (q (w 0x3450e887d0b22 0x274c0e3892b002a 0x42401b819f1456 0x1244dd819f1456) (w 0x63c5d087d48037 0x97c27e822d0cca 0x209c3e68757090e 0x824103843d1126)) (q (w 0x19f44ad880b101a 0x10a449c87090e7a 0x1d9c58c829f007a 0x35fc362835707fe) (w 0x24ac26985c10a16 0x29244fb81c70d5e 0x12436a8399006e 0x287422d83db0036))) (q (q (w 0xbd450680690c8a 0x241c4e981d3002a 0x29042c98a550e3e 0xce006819f1456) (w 0x22f42c88eb303e5 0x28ac01b8033007f 0x24e2019c049033e 0x33431986551dee)) (q (w 0x142c6bf8d7307fe 0x283400a83990b82 0x28cc49581c107b6 0x28ac024801b0066) (w 0x1abc48389d3033e 0xdc01f819f1456 0x1654024819f1456 0x274a00dc19f1456)))) (q (q (q (w 0x3450e89bb10fa 0x1660f281b28067 0xffc3c38d4b161d 0x37e43f587ed0c66) (w 0x28dc29e82090f7a 0x36c0b1816d0046 0x274c1ed80150732 0xdc00d8049120e)) (q (w 0x12203ac19f1456 0x11f2041c01b0046 0x1d14520880b087a 0x1d9c319865d0852) (w 0x35fc362890b07fe 0x28dc1048a370d5e 0x6fc1cc80750106 0x5e452a871f07b6))) (q (q (w 0x544e982f50066 0x1244838e531256 0x67c51580370036 0x3646fa825280eb) (w 0x59c0b5832906d6 0x1d40398eef02de 0xd5c146828f0292 0x544e982f50066)) (q (w 0x6c0248e531256 0x241c0cf8a2b006e 0x542c88eb2802b 0x6c0d9819f1456) (w 0xdc01f819f1456 0x560cf8a2b0092 0x540f28e9f1ab1 0x67c515801b0092))))) (q (q (q (q (w 0x3406b4015806e 0x4744a3401b802a 0xde00d8cf68067 0xdc00a801b0e95) (w 0xe34103841c806f 0x12608a8014807f 0x552039c77b19e9 0x1cdc00a4075801a)) (q (w 0x21600689c48107 0xdc03ac5d700e9 0x1aec2d9409b802a 0x11c2a688450a52) (w 0x57402e89d9069e 0x17544e5856b08b6 0xf4c08e83771386 0x2c043f38a670e3e))) (q (q (w 0x175c01383e701ca 0x26c4e8814d134a 0x11e01b8085002a 0x36d202ec1030029) (w 0x22ac48a858f0272 0x116c0ae814f022e 0x27342b5806b0e52 0xe644df89c31396)) (q (w 0xf9c38f802700ba 0x5407280850fe2 0x52023c037008e 0xed446b405d80ea) (w 0x296293801480eb 0x48435c8d8b1229 0x380452c8d7507fe 0xe643948a6b15ae)))) (q (q (q (w 0x5c42868088814f 0x78456e89651dae 0x2a6537853e8113 0x2b7404484e508a6) (w 0x1bf45e440898b82 0x1fdc4318cb51aea 0x22448a812114b2 0x1ec406d85910012)) (q (w 0x163c05388910fce 0x2941cc849f1392 0x17541f3871f0e52 0x1d44e1845b004e) (w 0x11c46781af001a 0x1744d28037002a 0x257400a4089806e 0x11e02389d10112))) (q (q (w 0x11c044c7790135 0x282c01989b8814b 0x340528a3f1436 0xce0238015004e) (w 0x17c202ec77900b9 0x45c494810b0552 0x29e0138a3f128e 0x1eac40e88290889)) (q (w 0x1ac01f816110d2 0x15ac0538415036e 0x286c5058be5128e 0x17451f89f3148a) (w 0x3940e783890066 0xdc00a8027001a 0x179a019c04707b6 0x7a409c85910362)))))))) (q (q (q (q (q (q (q (w 0x148c5c38e0080bb 0x171456e8a6b0bc2 0x97c49487c903c2 0x22ec23b806910fa) (w 0x1054118858f00ba 0x28fc1b9873703ba 0x238c00a8a0b004e 0x340198075014a)) (q (w 0x238c7888037008e 0xce00a8033014a 0x7c2023c3f90029 0xc5c11887b1023a) (w 0x11fc770873280bb 0x8240578268814b 0x6bc02e80a5014f 0x3b241cc83e701ca))) (q (q (w 0x3b9c4e4405d804e 0x2960d788cd093e 0x2941cd81371349 0x21423f805d035e) (w 0x1764e88015008e 0xe6477380a71391 0x544ae80271396 0xcc4e8805d0092)) (q (w 0x224024c09b006e 0x11e023803280bb 0x19b426582570e71 0x380443384248113) (w 0x643e1801f0d36 0x286c4dc8a350462 0x2243bc8a3f148a 0xdc00a8027001a)))) (q (q (q (w 0x12404d83e70066 0x14ac75e401f808e 0x7422188170f0a 0x17cc34c8755032e) (w 0x1e1c42c87970e0e 0x1ef407e87ed0fde 0x18cc51a85e90412 0x3940e787331dce)) (q (w 0x1c7c23f8dcd11c6 0x1ca44f9839907ce 0x17450d8027147e 0x26c0248047003e) (w 0xdc00a800d0066 0x24144c8809a803b 0x102c50f401d803a 0x9c06b8a42803f))) (q (q (w 0x9d2019c015001a 0xdd425540478f06 0x6bc00a4049862e 0x226024891480bb) (w 0x7600e8595006d 0x21201bc015088e 0x3400a801f0ef6 0x13fc37b808c8137)) (q (w 0x1ae408681131512 0x1a446da86eb123a 0x63473a81590a42 0x1e1c42c87ad1166) (w 0xb8c17582f515ae 0x11043f387ed0fde 0x139c0e784b70902 0x135447d80fd065e))))) (q (q (q (q (w 0x276c322806b0b2a 0x1c7c0138a15142e 0x1ccc3338a130412 0xe34042801f07ba) (w 0x5404d8a1102a2 0x166c01b800d003a 0x2160068015003a 0x1cd204dc0d71379)) (q (w 0x3c5c61640a58552 0x2802053c3ff180a 0x159c03640af8ef6 0x2bdc36282d6817b) (w 0x2f3c00440d18b3a 0x3662c885850322 0x244c0de859511e5 0xca076c1bb01b2))) (q (q (w 0x1dec01740338ef6 0x54412b80828207 0x36745024083806e 0x288406c89208213) (w 0x215458a89e2821b 0x1d7439988250cce 0x21400e842d0866 0x270a089c015006e)) (q (w 0xacc3f141159b3a 0x1f5c294899c8233 0x1ff42228817103a 0x13ec27c8a671052) (w 0x58416687a50f56 0x3940e881b7007e 0x116c322806b071a 0x4de2d589d4824f)))) (q (q (q (w 0x21401b805d024e 0x272453489d48273 0x1eac414875d087a 0x7400a81b702c2) (w 0x1914035838d010a 0x74409b4155806e 0x554072813682c3 0x17409c83cf02c2)) (q (w 0x4e66c682e6826f 0x7448a88f50836 0xe340aaca630106 0x1740938085006e) (w 0x1720b0c085006e 0x21401b838d02aa 0x273409b816107ce 0x4de15989c880bb))) (q (q (w 0x20c20d8d8d0931 0x6f447a4155803a 0x245408b84d70b2a 0x271c2c9888d02aa) (w 0x26fc02e81af026e 0x21400e86d500d6 0x45400a8037071a 0x45202ec015003a)) (q (w 0x21400e805d0ad6 0x167407c405d802a 0x106c6c683d90012 0x9c00e805d0106) (w 0x168407c4137802a 0x45c2d680b31202 0x17404281371246 0x49a07cc015004e)))))) (q (q (q (q (q (w 0x7b4218412787b6 0x8044928a310722 0x1dec25b8127149a 0x298c035805d003a) (w 0x21401b838d01f2 0x7b47b04127802a 0x4e209bc8e91212 0x4dc2d0892d04ce)) (q (w 0x49c00e80830696 0x3e43bd838d14c6 0x49e042803700ba 0x1e64345866518ed) (w 0x51c68941378fa6 0xf4409b882d10ce 0x39c3c8878f10ea 0x6dc4c4822d0466))) (q (q (w 0x8242f4842306c6 0x7436a81270e42 0x1740ed806b071a 0x116c01b86450e52) (w 0x982073c08501f2 0x185c30d810b0b4e 0x299c56b8af1085e 0x106c41688230f5e)) (q (w 0x10b421989170eba 0x191422d8a6301ce 0x2140ed80f90e52 0x1740418037071a) (w 0x64c2ca890081cf 0x9c51182b3145e 0x1ac02e8015003a 0x248207cc0e7006e)))) (q (q (q (w 0x27c37c81170566 0x16740688b4f0b4e 0x22da093c1510b42 0x32c0f188ff029e) (w 0x28c45108921021a 0x49c44687290566 0x17403580f908b6 0x21401b838d0106)) (q (w 0x32e00a80e7003a 0xbcc38082c90c35 0x2b5c497882913b2 0x16c42d780df14ce) (w 0x1be40ae87a50f56 0x32c08b81c5054a 0x49c446871f07ba 0x1ac02e838d0daa))) (q (q (w 0x116c01b86450e52 0x20c073808501f2 0x1da2065c015003a 0x4dc79a88671b52) (w 0x191426b803f0216 0x1ca422d83630bd2 0xe3403584230452 0xb9c47e403f87ba)) (q (w 0x223401f81bb01b2 0xf646c680090b3a 0x64c04186d50836 0x1ac07380f90196) (w 0x74042803700ba 0x1654474403f802a 0x34444640df923e 0x71437c84d70b4e))))) (q (q (q (q (w 0x64c01f80df022e 0x7436a80150196 0x39c035805d071a 0x21407c845b006e) (w 0xc3a01fc0f90226 0x32e6bf86c51632 0x339a06fc0270211 0xf646c680090b3a)) (q (w 0x20c6ce805d0836 0x39e01f801d002a 0x2cc47c85a119cd 0x39c48d83af0b5a) (w 0x21401f81511b3a 0x2ce00a801d00ba 0x78c47c8bad0325 0x17401b80d90b2a))) (q (q (w 0x7400a8d9d007e 0x3a343f487bc81cf 0x23e207cc38d01ca 0x246c07c81098b2a) (w 0x4646ce8a0101ce 0xfc02e8037010a 0xfe0598015003a 0x106c6c68d9d1669)) (q (w 0xc6c3aa8d9e8167 0x249c40b87850a56 0x39d40ac869900be 0x1e1c42c87ad0e0e) (w 0x3f419787ed0fde 0x1c840e28729071a 0xf742f4863b0412 0x17c072810880bf)))) (q (q (q (w 0xebc5018593111a 0xdc0a889d71236 0x2cc15980df00ba 0x2142b580bd0ace) (w 0x5400e8083007e 0xfe00e80151b3a 0x1760f780a51199 0x237202fca850751)) (q (w 0x20e0ff802703de 0x21e446181ed0585 0x1d42ce80d10b4e 0x21600e800d007e) (w 0x214052c77b11cd 0x17c0ff81ef00ba 0x5400e808308b6 0x176006803f00ea))) (q (q (w 0x201202fc03f119d 0xa4c155886704b6 0x8244a98019071e 0xdc44e483170092) (w 0x373439b82b3134a 0x1ca4322845b00be 0xfc03a89cd035e 0x17400a801d001a)) (q (w 0x20e29c80ac8033 0x22019c0330031 0x6c052408583da 0x162c042401b807e) (w 0x1dec51c40858b3a 0x26c40248921010a 0x3734006803f00ea 0x64019801b0566))))))) (q (q (q (q (q (q (w 0x29600e801500ba 0x29414a877b0135 0xfc03a801b1b9a 0x17400c8015001a) (w 0x29c31e40198066 0x6e4d587470b3a 0x235450183a519ce 0x367439b80df1386)) (q (w 0x6400a801d0566 0x233a00cc037007e 0x6bc04480d903c2 0x54006803f00ea) (w 0x78406c4033803a 0x22654b8b0680bb 0x9c5178923025e 0x3401f8075002a))) (q (q (w 0x12414a89208137 0xf7412b805d0136 0xd2c2c98033111a 0x9d403a801d002a) (w 0xce01b800d007e 0x1c2c6c580c90db5 0xfc03a830d0836 0x1ccc3198399001a)) (q (w 0x1b140544049802a 0x10f41d885e301b6 0xe645648895065e 0x236c10487330c66) (w 0xfc00e80150566 0x21d404687de814b 0x1af41ff873d053e 0x134c6bf876706ae)))) (q (q (q (w 0x79c46083b10bc6 0x2da444e86b90592 0x1f2c430856512b2 0x3403a86d5014a) (w 0x237c39986330732 0x236c02488c30412 0x9c46e801d0566 0x29e01f83dd002a)) (q (w 0x233405384590761 0x5401f801d0072 0x3a40478c6e814f 0x1024201823301c2) (w 0x24e421184e70f96 0x22a403482f50aca 0x6ec0f281e90942 0x26d41ee839903ea))) (q (q (w 0x3401f807508b6 0x26cc4d885e90412 0x22054c015004e 0x2a42c884590b0a) (w 0x373402e80a99226 0xe405a888d014e 0x1ccc39b86330066 0x9d400e80370566)) (q (w 0x54006803f0032 0x2c0c044891a8067 0x1c8410483dd00ba 0x270c46a8371111a) (w 0x1cdc05a811903fe 0x9d403a87331b3a 0xcc006803f0032 0x26aa00cc015003a))))) (q (q (q (q (w 0x642ee8dcd1b3a 0x7400a803f0066 0x79422c80f68033 0xde2b181148067) (w 0x2d404380c51119 0x27241d681af0072 0xdc13a80330566 0x3401f80750032)) (q (w 0xde00a801d00be 0x2344ac82e504f1 0x1cf4064880b0852 0x29bc05283ff053e) (w 0x35fc36283570ece 0xec426985c108b2 0x237c36a88c1013e 0x230c10483710c72))) (q (q (w 0x2d444683dd0092 0x237401b873704ae 0x7fc15988db004e 0x9d400a801d0e66) (w 0x3400c80750ac6 0x158c13a8595007e 0xfc00c800d00ea 0x7400a803f0bba)) (q (w 0x280c00d8a0e8073 0xeb415980371b3a 0x158c06f80391b9a 0x64006803f00ea) (w 0x280a00dc015003a 0xeb415989ab010e 0x158c06f80391b9a 0x64006803f00ea)))) (q (q (q (w 0x6c1ee8015003a 0x5400e8d9d006e 0x1c0415e85548037 0xbd404b885b116e) (w 0x248443e8121080e 0x116c04382310942 0xeb41c382b30136 0x9c03a8dcd1d92)) (q (w 0x226c399863300ba 0xcc01b8019016a 0x3401f801b04ea 0x2a400a801d0072) (w 0x1ccc05a8633111a 0xeb4159803700ba 0xfc6e6801b04ea 0x5401c801d001a))) (q (q (w 0x26ac60b80868093 0x37346ce80b501be 0xeb401b80750232 0x6c13a80330032) (w 0x7401c800d007e 0xd9a006c049002a 0x112450f4015847a 0x6e28a80b88033)) (q (w 0x2442585bb0605 0x2634065824e803b 0xce27186550a16 0x3201bc2511415) (w 0x242c092400d8026 0x2201cc0bb0046 0xf6420d85911afe 0xadc2cf81ea807f)))))) (q (q (q (q (q (w 0x1e2448580090366 0x8c05d826b057e 0x17040668d728093 0x2201dc03b0a16) (w 0x2202fc59108b2 0x21e22c85910f26 0x21a044c22d16d1 0x752046c1e90a42)) (q (w 0x14bc03f80ff026a 0x187204bc00d0182 0x34003409b801a 0x164c51589d30dae) (w 0x3409580130136 0x27c10b812a813f 0x34160409f801a 0x9041b08f6d053a))) (q (q (w 0x342f582ed050e 0x2a741448ec0814b 0xb1a053c00d0642 0xb6409681890512) (w 0x33da054c00d0642 0x4c52a888d0566 0x2e00580988167 0x28aa02dc10700b5)) (q (w 0xacc09140998b26 0x3400380b28173 0x26400989d30dae 0x2cc05c80b30026) (w 0x1c0098020800f 0xba04cc1df0043 0x8c3338a0f09de 0x1c010801f004e)))) (q (q (q (w 0x3404c809f11ce 0xab449a85248167 0x9dc29f8457020a 0x13bc4f789bd0e1e) (w 0x283c225866d0316 0x27c4738567002e 0x18fc4468007003e 0x840138a4314a6)) (q (w 0x24b205cc00d0132 0xbc531839f014e 0x1c00f80b30172 0x290c446809f11ce) (w 0x3404c8021004e 0x1e003802101ae 0x1a00fc37d1375 0x279a003c0211736))) (q (q (w 0x113c00480ad0afa 0x86c17080970182 0x860068095001a 0xa5c0228a5f07f5) (w 0x1340ba402f801a 0xac4056807104f6 0x1f6419183fb08a6 0x29cc1a28595089e)) (q (w 0x1d4c07f82e10692 0x116006821b000e 0x274a026c01311c9 0x33dc04e40718026) (w 0xc8c0178021008a 0xd24003875312f2 0xb8407f821b11de 0x2f5c1a84097801a))))) (q (q (q (q (w 0x119c2ad4099867a 0x14bc04a80c10a02 0x27204fc00d00ea 0x3382053c5410ef6) (w 0x1a417a82310c8a 0x22f40dd8a4107c2 0x7cc22c8033120e 0x23dc759817d0b2a)) (q (w 0x101c05385850b22 0x1fc50680070ea6 0x2d7a019c54113a6 0x1a034c00d0442) (w 0x150404e807f997a 0x29c0e389ea814f 0x4c04f80331256 0x14a40c04033812e))) (q (q (w 0xce019804c812f 0x274191802f19ed 0x1141a2834911de 0x3fc570821b0042) (w 0xdc41a580070ea6 0x86026800d0066 0xbe19280f30689 0x16a019c0371435)) (q (w 0x1dec0034037801a 0x4c03f8a2a808b 0x231c16e819480b7 0xb145958c491596) (w 0xa5c1ad80a5055e 0x14bc078821b14a2 0x4c50e805b006e 0x1de4003409d801a)))) (q (q (q (w 0x27600989d3013a 0xba04fc0451455 0x8bc495402f801a 0x1aba052c3ff080e) (w 0x148437680a78d8a 0x1e9478c88bd056e 0x474506845b067a 0x84078809d181a)) (q (w 0xa5c10d835b014a 0x296006801300b6 0xa5c052803b1481 0x15041b7805b0026) (w 0x4c4e98013013a 0x16e009807e8077 0x4f410082ff005d 0xffc1a887f70f0e))) (q (q (w 0x8c40a8834b1afe 0x42c63281451772 0x18346ea8b2b05be 0x840a8834b000e) (w 0x14bc0788a0d0076 0x287402d8a2b006e 0x2b3c357407f8026 0x16c515807f1482)) (q (w 0x16e0098a1d0a5e 0x292c16786010dd1 0xad434f84e9005e 0x144611824f05fe) (w 0xbb432a86c100d2 0xa2c52085eb0696 0x16340048a0d0076 0x54402d85410b3e))))))))) (q (q (q (q (q (q (q (q (w 0x3400980f10042 0x1a600980071772 0xbfc19a85fb09d1 0xd2c0288c23049e) (w 0xa2c520854102a2 0x283401d802100b6 0x34034801301e2 0xee00380131772)) (q (w 0xec1c2837d13a5 0xd4c3e740218042 0x90c16c827d0502 0x50c056403b801a) (w 0x1466ea80370276 0x26ec47280ff13d9 0x16e00680130042 0x2b2c01d829706dd))) (q (q (w 0xcb4017828900d3 0xc8410d82d90152 0x3400980211376 0x2874028809e80ff) (w 0x274c00980211376 0x20a40e640518026 0xa943d287ab1282 0x27622d8645022e)) (q (w 0x1a9404e81651255 0x1ac1d18357043e 0x116c02d8c0d00fe 0x29040788a0d00a2) (w 0x844dd802501aa 0x3400980451456 0x4c028854106de 0x2a2028c01313a6)))) (q (q (q (w 0x26ec028805b04ca 0x1a203fc0210026 0xe4c10d832d005e 0xc8402883710512) (w 0x844dd807f00b6 0x4c4e9800d0026 0x2b40158dbc8043 0xae0068129012a)) (q (w 0x3b9c01b82b3119e 0x109c46c40518042 0xacc77380370056 0x1de4471402b8042) (w 0x36f4056812900b7 0xacc0158273019e 0x1d401b8ee700a2 0xae010872f000e))) (q (q (w 0x340c280ef05cd 0x1a6159802080a3 0x17440288339194d 0x15c419f82371252) (w 0x14bc01381db0f06 0x2e52028c06b0462 0x8dc0558ca701b6 0x1b4514807705ee)) (q (w 0x1d4c11880af00a2 0x14bc0a8872f004e 0x1fe3bc8a3e80a3 0x1fc028877b135d) (w 0x2d9c0304051804e 0xc4399818307d6 0x9c2ca87530063 0x3407a8c4909d6))))) (q (q (q (q (w 0x9c2ca8030812b 0x3407a8c4909d6 0x2b420b80948063 0x9cc0678dbd0672) (w 0x77c01b806900a2 0x14601080071dce 0x3401082f9018d 0x1c03488ca812b)) (q (w 0x1a015c02b00a2 0x4fc018405180e6 0x9cc0678dd50672 0xdc77380070ea6) (w 0x1444e340318042 0x271401580690062 0x1dec13a402b8056 0x19b40d6818a8063))) (q (q (w 0xde00680210896 0x16c006861d0041 0x1492028c069000e 0x414056893508ae) (w 0x18fc6c4893b04ee 0x27bc05e8a290e1e 0x19b40c580371496 0x8400387530896)) (q (w 0x29ac666405b801a 0x11402d83e480e7 0x1441458069000e 0x1a403f80950056) (w 0x1460108027000e 0x1c02880691145 0x1c0348cf480a3 0x272a034c05100b7)))) (q (q (q (w 0x1874467407f8516 0x1fc04ec00d0042 0x9c01189c3012a 0xdc4e340238042) (w 0x274011828b1386 0x14403480950056 0x14401080271396 0x2b2011c051134a)) (q (w 0x86c196802f0076 0x841cf83210512 0xae0108263001a 0x3401189f10041) (w 0x28fc53189288047 0xc84397800a806f 0x16a005c00d073e 0xdec4d7403b808a))) (q (q (w 0xec01180950732 0x2541cc89c6808b 0x116011803b008a 0xe6400383930061) (w 0xdc419082890016 0x84022802b0046 0xec4e34007801a 0x1140158399000e)) (q (w 0x4cc2ae40078046 0xd02005c0ad06f2 0x341a24021801a 0xae00684b48047) (w 0xd1a018c00d0685 0x34082403b801a 0x14600680f2808b 0xc8202dc00d020d)))))) (q (q (q (q (q (w 0x341914069801a 0x2760068608812b 0x1f6204fc00d0eed 0x3442640a5801a) (w 0x2ae00688988153 0x17ea057c00d0621 0x3419340b3801a 0x2f600689368173)) (q (w 0x43a060c00d1275 0x3419540c5801a 0x32600681f6818f 0x25ba065c00d0cc5) (w 0x344bc40cd801a 0x3460068354819f 0x266a06ac00d12f9 0x344cf40e1801a))) (q (q (w 0x39e006818681cb 0x153a074c00d04dd 0x344fe40ef801a 0x3ce0068a5a81e3) (w 0x125a07bc00d0821 0x3453c40f9801a 0x416006880281fb 0x3fa083c00d0329)) (q (w 0x3403040ff801a 0x426006839c80c3 0x1c52085c00d073d 0x3417c410d801a) (w 0x44e00682e0821f 0x862040c00d0101 0x340124115801a 0x46600689f0804b)))) (q (q (q (w 0x84a091c00d05b1 0x341d34125801a 0x3ee00680fa824f 0x4b2094c00d048d) (w 0x340fe412b801a 0x4be0068156825b 0xcfa006c00d0531 0x1b40a8891f009e)) (q (w 0x3e4506404f86fa 0x223452a406d91aa 0x4ce2848a1c81f3 0x94a09ac0131455) (w 0x894083413795b6 0x3340a4828f077e 0x32c05640cd800e 0x16c05640cb81e6))) (q (q (w 0x45401140f380a2 0x4ec07b405b80b6 0x4ac02d80ad00a2 0xbea028c0690246) (w 0x24d407a4107854e 0x45623480ac81eb 0x892048c0910011 0x26c46a412b8152)) (q (w 0x4ee3898cca8273 0x2c9a09ec013146d 0x4fe003852f017a 0xc7a0a1c09b13a5) (w 0x50c47241458d16 0x1c09580228287 0x1644048831c8047 0xe5c00f40918b0a))))) (q (q (q (q (w 0x2ec28d8090803f 0x4c5284091800e 0xd9c09b80ca8177 0x42c03480270192) (w 0x43c08988e48193 0x4ae003813c8197 0x4de03a82ef14a1 0x4f608280350026)) (q (w 0x44c07880fb0275 0x3840d040f1800e 0x32b42ce87650012 0x4d2070c00d025e) (w 0x164c52881138f06 0x287452a82ef025f 0x2e407041478026 0x295401a81468173))) (q (q (w 0x1dec09a40e18026 0x38450e8251028f 0x1dec07041498026 0x242c00e8060829f) (w 0x312427584ad03f2 0x14bc59580f30b7a 0xb7c11b817d000e 0x18342f6852f021a)) (q (w 0x4d40a480e10ea6 0x1c0098a1d029e 0x1c15d84d0803b 0x4d4048817c80c3) (w 0x4c4728753029e 0x254067410d81c2 0x1b94375800f04e2 0x32c306801b014e)))) (q (q (q (w 0x5f400388e50b0a 0x53c09a80f100c2 0x2394070875301fe 0x2a2a007c013021a) (w 0x1dec51587530072 0x41a01cc01301c2 0xf844a484290fca 0x56c3bc8595120e)) (q (w 0x20243d288531e32 0x101c3bd833d1456 0x1c742f4814d038a 0x8d408e888b01c2) (w 0x7c606845b04da 0x283431c801d001e 0x4c4dd812b0072 0x19c1a684d680c3))) (q (q (w 0x19e22d863903ae 0x5440ed805700c5 0x1abc02a8eca80af 0x148415b84d703c6) (w 0x89c4f587791456 0x24ac03388bd00ae 0xe45068c0d00c2 0x26ec007801f023a)) (q (w 0x4ac070801d0026 0x2cc5b9400f829a 0x106400a401d815a 0x7200ac12300d2) (w 0x97404e401d81e6 0xd9c021830f024a 0x31c00e824306d6 0x54091806900b6))))))) (q (q (q (q (q (q (w 0x1c30685ed001e 0x6c5c88e10801f 0x1c14d86bf04d6 0x766f882e6802b) (w 0x4d435f800d0369 0x4c5208a1d0022 0x2954097800d801e 0x3452887790026)) (q (w 0x4c113800d8026 0x1da416e80f08023 0xa6c35f801b0122 0xe62c280ff0b26) (w 0xe452885931c05 0x23942ca80ff0166 0x28ac0078a410196 0x18ba01cc0130022))) (q (q (w 0x24ac01483df080e 0x1afc15f8c0d056e 0x27ac02480150536 0xe40a8801f006a) (w 0x340078a411376 0x3600980111456 0x4c403e825d01f5 0x10c12e40118246)) (q (w 0x1a40178021015a 0x440288ba70246 0xd9c187841b024a 0x4c520824506d6) (w 0x3c00680690246 0x3e3bc8104801b 0x34008c10f0e6d 0x3134357400d80e2)))) (q (q (q (w 0x4400640158bca 0x367404d88e2801b 0x1c2008c13d0272 0x2a00fc011028e) (w 0x7406a8d79019a 0x1c9a005c00d0a5e 0x1d4c00f81391b3a 0x17c50540118022)) (q (w 0x762c281e500b2 0x123c37580b109e9 0x29bc1f580a50d6e 0x394c6bf86c51216) (w 0x242e0807b011a 0x1c00685850b22 0x1974094401f8b26 0x29442c9890b003e))) (q (q (w 0x1b42c880090136 0x442c2801d0026 0x132008c007001a 0x4446a88e31b3a) (w 0x3417a84888023 0x3f45da80c4803b 0x89a00fc00d000e 0x274c008801f1b3a)) (q (w 0x35c67b40219b3a 0x15040108a51005f 0x860098011003e 0x8401cc2911455) (w 0x5e452a40218026 0x3a452940439b3a 0x4c3bd804314a2 0x36744e940218042))))) (q (q (q (q (w 0x8401c404393a2 0x3ba010c0130086 0xe6003800d006a 0x280400889c319ce) (w 0x14d45d340218042 0x8c07b84191ad6 0x42c0348045018e 0x9440504043801a)) (q (w 0x21b40bf879c8093 0x13742a286bd0346 0x218c3dd8c4b0fa2 0x18ec70387f70ff2) (w 0xbac17287891482 0x47451b8a4905c6 0x146003800d080e 0x197418980f30155))) (q (q (w 0x381c18a8a410082 0x10a44048a6b10be 0x24ac0f5840700a2 0x6cc0dd851b0732) (w 0x5442c98a5507c2 0x1060068d9d120e 0x18ac06880c10229 0x6a40d581a714de)) (q (w 0x17143578d7f0d8a 0x1d9a028c1b31b3a 0x2cc75986af0d8a 0xe5202acd9d0b22) (w 0x3b1c03787a51816 0x101c02a80db01e6 0x14449581eb0082 0x165402480131376)))) (q (q (q (w 0x36740d98c3905fe 0x9441cc801102a2 0x1272020c00d0042 0x10a422b8259079a) (w 0x1eb44048c4b02b2 0x1fe4535885510c6 0x131c0378f2f0fee 0x54449481eb080e)) (q (w 0x8c451a85e9023a 0x126003800d0376 0x22ec028c06501a5 0x131a02ac00d08ee) (w 0x24a40248ec714da 0x1c741f080550a3a 0x164c11881bb002e 0x6cc319807b120a))) (q (q (w 0x36c02280f3147e 0x401387330b1e 0xcc061801314a2 0x5440208a351372) (w 0x8412883990022 0x1c2000c007001a 0x600089d11b3a 0x1bac15c82bb0075)) (q (w 0xd5c35783050d8a 0x46403485911d66 0x14f400a40338a36 0x4c01980f300de) (w 0x6cc2ca803f03d6 0x408c801102a2 0x408c80bb0042 0x8ac59580ea8003)))))) (q (q (q (q (q (w 0x1ccc2978dd502a6 0x2cd200ac007017a 0x2eb403c403388b2 0x2524699403f801a) (w 0x21b44398c870fb6 0xb9437586bd0d22 0x305c04b842905c6 0xfc29081e711f2)) (q (w 0x1f4426e845f0d72 0x1e1c43188091896 0x1fdc53587b310aa 0x30140e28b530fea) (w 0x281c50583991236 0x1cac118863b13ae 0x34501871d1356 0xb2c6374041800e))) (q (q (w 0x37422f83b706a2 0x23c535807301c6 0x1f240698ae70a86 0x23e417a801d0f96) (w 0x16545d688b1007e 0xcc02081bb03c6 0x1c7400a89ff023a 0x17a431d82310e56)) (q (w 0x28342c980df002e 0xe6400881510026 0x282c4eb8a071406 0x3400089ab0042) (w 0x4c5064011800e 0x400889c2802b 0x4408c80148023 0x51c08240018002)))) (q (q (q (w 0x563bd81048023 0x26c09a8227026e 0x1d405c8014803b 0x17b446e8231033a) (w 0x233446188e5004e 0x3400e88db11b2 0x26c0a3401d800e 0x3d2010c085020a)) (q (w 0x840ec40338ba2 0x4c00e8085020a 0x2bc008401d8002 0x4608481270136) (w 0x236447280e90029 0x4600e80130022 0x34003813b0045 0x2dc0cc81b8802b))) (q (q (w 0xcec07280e70062 0x2b34015814b0ba6 0x2f402280150006 0x89c0774003800e) (w 0x40a00ac007001a 0x3bc00a801d804e 0x3400380010043 0x13c01384848047)) (q (w 0x8c015c9af1456 0x8e006800100d6 0x7400682ff0005 0x54423f80ef0a82) (w 0xe003800d0b42 0x288c14580771421 0x26bc515888d004e 0x11fc2d080230006))))) (q (q (q (q (w 0x4008801302a2 0xe40154003801a 0x4009806b0046 0x8200ec00d0022) (w 0x2842010c00d000e 0x9c0198a230516 0x21401089af1456 0x11fc0098003003a)) (q (w 0xe00680110002 0x1dec0408a631485 0x3bc1c98015004e 0x5e200ec007001a) (w 0x464515402181d2 0x32200ec021003a 0x150400a80238086 0x106c010815101de))) (q (q (w 0x56003800d003a 0x5451581410045 0x4c010801d0836 0x11fc00881510006) (w 0x233a001c00d0002 0x4600981430136 0x1fc4d240158006 0x764e98027001a)) (q (w 0x544e38013003e 0x274a00ac0030002 0x54010c0130232 0xa2c07e40038006) (w 0xc1a00ac007001a 0x2944011c09f004e 0x3400388e30026 0xc000802b88fe)))) (q (q (q (w 0x9c3718a508063 0xc407e8015147e 0x340018a290002 0x15dc54e4015800e) (w 0x3a451f803714a6 0x4c52880270216 0x27cc096839301de 0x5444dc8069146a)) (q (w 0x28a400a802b00d6 0x1c00680010006 0x19f2001c00313a2 0x11c448580050136) (w 0x20c16280090352 0x2cac2c8858501e6 0x14bc6ea80b502a6 0x1c006801300ea))) (q (q (w 0x814105820c800b 0xf8421489391012 0xbd40908407120e 0x24ac0dd81e50c9a) (w 0x26ec61c8a55117a 0x6c0438a49146e 0x26c046805d0b26 0x342a083990b0a)) (q (w 0x25345a14015800e 0x230c06c81e3113a 0x116c43387fb16a6 0x9c46e8231071e) (w 0x5446d88cd11ca 0x423f80050026 0x1c00680030732 0xd5c2f18086800b)))))))) (q (q (q (q (q (w 0x161408480a90036 0x464026806901fe 0x262002c003000a 0x35cc3b6870907fe) (w 0x1400840158d7e 0x16440d482c4800b 0x37542de8153027e 0x321c29089f88023)) (q (w 0xbd424086b91166 0x97c62587d105c6 0x1fdc42a878710c6 0x71419f84c70fea) (w 0x18e4061806b0732 0x284c00c871d0462 0x10a2015c007001a 0x203c3e8803185a6))) (q (q (w 0x15bc3e4878715ae 0x6ec0f188b305ea 0x24742ca80d911d6 0x6431c82310056) (w 0xe644d681331426 0x3423f81510022 0x29ac00a4019800e 0x57c0cd87a50b4e)) (q (w 0x54452080291256 0xa2c08e856b00d6 0x18cc0a24015801a 0x1e1c42f87030b52) (w 0x1e943d5885514d6 0xcfc62f871d0f4e 0x1ccc4918a2f038a 0x1ac1cc8015004e)))) (q (q (q (w 0x3414581010ad6 0x29ac04c4015800e 0x362c38487a507fe 0x18c35f8d7302be) (w 0x4740a883991482 0x8ba014c00d0b8a 0x204421483ff0b22 0x57c45c87ad05ea)) (q (w 0x36460a81bb03c6 0x542ca8029004e 0x474145859301f2 0x15ac03583990bae) (w 0x134c0254015801a 0x1ae435e876714de 0x1c23f89590112 0x1d145d74029801a))) (q (q (w 0x10a43ae83ff087a 0x219c43288131056 0x46c06d886f0052 0x17142b58399106e) (w 0x2562014c00d05ea 0x1eb456b88110062 0x22a417a80290f4a 0x36460888f303c6)) (q (w 0x135c01681110b2a 0x164c00b80ed1366 0x544d889bb004e 0x11fc00980110032) (w 0x53403581510732 0x140008007001a 0xb8c04940158006 0xc14238803c802f))))) (q (q (q (w 0x16fc0a981eb0d5e 0x3408c859506d2 0x19f448586ae8033 0x3408c859308fe) (w 0x5c1ae4029800e 0x1ffc11482491662 0x242d387090e16 0xe646bf876d1532)) (q (w 0x3413586bf00d2 0x934079803a802f 0x1bac00482b90576 0xf8421482e30126) (w 0x35cc3848595120e 0x46401280690732 0x1afc2eb859301f2 0x26006826b0036))) (q (q (w 0x8a41af805301e5 0x2cc4045809d0076 0xb8c1808ac706a6 0x69404984570146) (w 0x242d38eb30746 0x5c1ff8413061e 0x1eb43db8a671022 0x24ac08b8c5f0f4a)) (q (w 0x7ec01486bf1466 0x28dc3268019143a 0xe6423f81190026 0x4002806b02a2) (w 0x5401280690006 0x4c007001a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,917576),(1,1835120),(2,16174153752),(3,229),(4,16174153793),(5,14430052505),(6,40),(7,138546048933912),(8,8892344071655085490328),(9,121),(14,6715155322619216527385),(15,819721109389361177),(16,1499200),(17,9187559537975674216489),(19,2040039),(23,136905305538657),(26,2072663),(35,1008923971858997272),(40,17282053248811273806551123588829839377),(56,2031680),(77,2039961),(79,16712007833),(93,16644964464),(95,932355636938809479),(119,8412152194058772881433),(121,1220742),(130,16912449560),(137,136354475155521),(140,2039991),(143,139104328802505),(217,15101141152),(225,9187559536326473875604),(229,118210989654080),(287,9187559539077065277481),(387,8855486620552901754921),(571,131951059410985),(588,15101182016),(1343,136354542354552),(1344,15100510328),(1567,1117018059497611305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x444e280130039 0xc000815108fe 0x240108009000a 0x16013823e8007) (w 0x2ec004c00d000e 0x6000847f0006 0xe36a811f001d 0x1c46a80231419)) (q (w 0x11c36a8003001a 0x28ba001c0010026 0x30fc323863f004e 0x412007c007001a) (w 0x400187790b26 0x284408f8a2c8007 0x3400380ef1402 0x29540178a2c8023))) (q (q (w 0x1b5400885410026 0x4401a80030002 0x1de400180010daa 0x4c54040038002) (w 0xe00087790006 0x1b5400281130001 0x1c001847f0002 0x4c53f4005801a)) (q (w 0x1600280010ef2 0x11fc00086d50011 0x1c4001c0050006 0x27c0058306800b) (w 0x436a89c5119e 0x1c00280270006 0x72c0044007801a 0x1b544e28119003e)))) (q (q (w 0x1439780030002 0xbc4e34007800e 0x1c2a080010daa 0x22aa005c003000a) (w 0x3c36a847700a2 0x9c4e580070002 0x1e0068003000a 0x1c07980bf0931)) (q (w 0x233c0d981bb01b6 0x240e18119134a 0x2c00180050136 0x70c29e80010daa) (w 0x1b54005809b0012 0x50002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h96 h106 h108 h110 h122 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742959 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z4105,Z883,Z883⟩,Z1554,Z2586⟩,⟨⟨Z183,Z3859,Z183,Z183⟩,Z1039,Z1820,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z502,Z3954,Z502,Z502⟩,Z1218,Z2029,(R u57 Z2926 57)⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,Z1402,(R u110 (R u101 Z2311 101) 110),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z4133,Z929,Z929⟩,Z1608,Z2626⟩,⟨⟨(R Z298 u69 69),Z3897,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1077 21),(R Z1868 u108 108),Z2790⟩,⟨⟨Z531,Z3973,Z531,Z531⟩,(R u121 Z1265 121),Z2057,(R u57 Z2955 57)⟩,⟨⟨Z745,Z4047,Z745,Z745⟩,Z1428,(R u110 (R u106 Z2374 106) 110),Z3388⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,Z4151,Z969,Z969⟩,Z1728,Z2655⟩,⟨⟨Z400,Z3918,Z400,Z400⟩,(R u21 Z1130 21),(R u37 Z1911 37),Z2838⟩,⟨⟨Z557,Z3991,Z557,Z557⟩,(R Z1336 u122 122),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z780,(R Z4066 u96 96),Z780,Z780⟩,(R u85 Z1482 85),(R u127 Z2416 127),Z3495⟩⟩,⟨⟨⟨Z156,Z3786,Z156,Z156⟩,Z1015,Z1787,Z2681⟩,⟨⟨Z465,Z3935,Z465,Z465⟩,Z1180,(R u101 Z1985 101),Z2891⟩,⟨⟨Z591,Z4010,Z591,Z591⟩,Z1375,(R Z2222 u123 123),(R u127 Z3251 127)⟩,⟨⟨Z810,Z4086,Z810,Z810⟩,Z1516,(R u110 Z2463 110),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4109,Z898,Z898⟩,Z1561,(R Z2592 u122 122)⟩,⟨⟨Z190,Z3864,Z190,Z190⟩,(R u21 Z1057 21),Z1842,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z506,Z3959,Z506,Z506⟩,(R Z1229 u96 96),Z2044,(R u121 Z2939 121)⟩,⟨⟨Z648,Z4034,Z648,Z648⟩,Z1406,(R u110 Z2359 110),Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4137,Z936,Z936⟩,Z1627,(R Z2641 u123 123)⟩,⟨⟨Z309,Z3902,Z309,Z309⟩,(R u21 Z1081 21),(R u37 Z1885 37),Z2794⟩,⟨⟨Z542,Z3977,Z542,Z542⟩,(R u121 Z1277 121),(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨Z756,Z4052,Z756,Z756⟩,Z1435,Z2383,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z4156,Z980,Z980⟩,Z1750,Z2661⟩,⟨⟨Z404,Z3922,Z404,Z404⟩,(R u21 Z1142 21),(R u110 (R u101 Z1933 101) 110),Z2842⟩,⟨⟨Z561,Z3997,Z561,Z561⟩,(R Z1340 u122 122),Z2183,(R u121 Z3137 121)⟩,⟨⟨Z785,(R Z4071 u96 96),Z785,Z785⟩,(R u85 Z1490 85),Z2421,Z3508⟩⟩,⟨⟨⟨Z160,Z3810,Z160,Z160⟩,Z1021,Z1798,Z2685⟩,⟨⟨Z476,Z3940,Z476,Z476⟩,Z1190,(R u101 Z1995 101),Z2908⟩,⟨⟨Z597,Z4014,Z597,Z597⟩,(R Z1390 u123 123),Z2231,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z821,Z4090,Z821,Z821⟩,Z1532,(R u57 Z2490 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4124,Z906,Z906⟩,Z1591,Z2607⟩,⟨⟨Z262,Z3873,Z262,Z262⟩,(R u85 Z1064 85),Z1848,Z2753⟩,⟨⟨Z516,Z3964,Z516,Z516⟩,(R Z1233 u96 96),Z2048,(R u121 Z2943 121)⟩,⟨⟨Z671,Z4038,Z671,Z671⟩,Z1410,(R u110 (R u106 Z2366 106) 110),Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z4142,Z945,Z945⟩,(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123)⟩,⟨⟨Z334,Z3906,Z334,Z334⟩,(R u85 Z1104 85),(R u101 Z1892 101),Z2800⟩,⟨⟨Z546,Z3982,Z546,Z546⟩,Z1310,(R u121 (R u106 Z2096 106) 121),Z3076⟩,⟨⟨Z772,Z4057,Z772,Z772⟩,(R Z1445 u96 96),Z2400,Z3447⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z984,Z4162,Z984,Z984⟩,(R u106 Z1755 106),Z2666⟩,⟨⟨(R u65 Z434 65),Z3926,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),(R u110 (R u101 Z1939 101) 110),(R u127 Z2852 127)⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,Z1362,Z2194,(R u121 Z3150 121)⟩,⟨⟨Z790,(R Z4075 u96 96),Z790,Z790⟩,Z1501,(R u127 Z2427 127),Z3514⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,Z1028,Z1808,Z2689⟩,⟨⟨(R u106 Z492 106),Z3944,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1196,(R u101 Z1999 101),(R u57 Z2914 57)⟩,⟨⟨(R Z613 u108 108),Z4020,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1394,Z2241,(R u64 Z3275 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4094,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1544,Z2562,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z4128,Z923,Z923⟩,(R u127 Z1597 127),Z2616⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,(R u85 Z1069 85),Z1860,Z2770⟩,⟨⟨Z520,Z3968,Z520,Z520⟩,(R u57 Z1242 57),Z2053,(R u57 Z2948 57)⟩,⟨⟨(R u110 Z707 110),Z4043,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1414,(R u110 Z2370 110),Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z957,Z4146,Z957,Z957⟩,(R u101 (R u65 Z1703 65) 101),Z2650⟩,⟨⟨(R Z347 u69 69),Z3911,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1898 101),Z2806⟩,⟨⟨Z551,Z3986,Z551,Z551⟩,Z1314,(R u110 (R u106 Z2148 106) 110),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z776,Z4061,Z776,Z776⟩,(R u21 Z1467 21),Z2412,Z3462⟩⟩,⟨⟨⟨Z148,Z3780,Z148,Z148⟩,Z1001,Z1770,Z2676⟩,⟨⟨Z455,Z3931,Z455,Z455⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u64 Z2868 64)⟩,⟨⟨Z586,Z4006,Z586,Z586⟩,Z1366,(R (R Z2217 u108 108) u123 123),(R u110 Z3192 110)⟩,⟨⟨Z795,Z4080,Z795,Z795⟩,Z1511,(R u64 Z2441 64),Z3521⟩⟩,⟨⟨⟨Z179,Z3833,Z179,Z179⟩,Z1034,Z1813,Z2693⟩,⟨⟨(R u106 Z498 106),Z3949,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1201,Z2016,(R u57 Z2921 57)⟩,⟨⟨(R Z617 u108 108),Z4025,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1398,(R u37 Z2291 37),(R u64 Z3279 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4098,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1549 u96 96),Z2567,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3608,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z4106,Z894,Z894⟩,Z1556,(R Z2588 u122 122)⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,Z1040,Z1822,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u106 Z503 106),Z3955,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1221,Z2030,(R u57 Z2927 57)⟩,⟨⟨(R Z642 u5 5),Z4030,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1403,(R u101 Z2322 101),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,Z4134,Z930,Z930⟩,(R u64 Z1610 64),Z2627⟩,⟨⟨Z300,Z3899,Z300,Z300⟩,(R u21 Z1078 21),(R Z1869 u108 108),Z2791⟩,⟨⟨Z532,Z3974,Z532,Z532⟩,(R u121 Z1268 121),Z2060,(R u57 Z3001 57)⟩,⟨⟨Z747,Z4048,Z747,Z747⟩,Z1429,(R u110 Z2375 110),Z3401⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,Z4152,Z970,Z970⟩,(R Z1734 u42 42),Z2656⟩,⟨⟨Z401,Z3919,Z401,Z401⟩,(R u21 Z1131 21),(R u37 Z1912 37),Z2839⟩,⟨⟨Z558,Z3992,Z558,Z558⟩,(R Z1337 u122 122),Z2172,(R u57 Z3124 57)⟩,⟨⟨Z781,(R Z4067 u96 96),Z781,Z781⟩,(R u85 Z1484 85),Z2417,Z3501⟩⟩,⟨⟨⟨Z157,Z3789,Z157,Z157⟩,Z1016,Z1788,Z2682⟩,⟨⟨Z470,Z3936,Z470,Z470⟩,Z1182,(R u101 Z1986 101),Z2898⟩,⟨⟨Z592,Z4011,Z592,Z592⟩,Z1379,Z2228,(R u127 Z3252 127)⟩,⟨⟨Z812,Z4087,Z812,Z812⟩,Z1517,(R u110 Z2465 110),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4110,Z899,Z899⟩,Z1565,(R Z2593 u122 122)⟩,⟨⟨Z192,Z3866,Z192,Z192⟩,(R u21 (R Z1059 u5 5) 21),Z1843,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,(R Z1230 u96 96),Z2045,(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),(R Z4035 u96 96),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1407,(R u110 (R u106 Z2361 106) 110),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z4138,Z941,Z941⟩,Z1659,(R Z2642 u123 123)⟩,⟨⟨(R Z323 u5 5),(R Z3903 u96 96),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨Z543,Z3978,Z543,Z543⟩,Z1282,(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨Z758,Z4053,Z758,Z758⟩,Z1436,Z2387,Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z981,Z4157,Z981,Z981⟩,(R u106 Z1752 106),Z2662⟩,⟨⟨Z405,Z3923,Z405,Z405⟩,(R u21 Z1144 21),(R u101 Z1934 101),(R u127 Z2849 127)⟩,⟨⟨Z562,Z3998,Z562,Z562⟩,Z1341,Z2191,(R u121 Z3138 121)⟩,⟨⟨Z787,(R Z4072 u96 96),Z787,Z787⟩,(R u85 Z1493 85),(R u127 Z2424 127),Z3509⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,Z1022,Z1799,Z2686⟩,⟨⟨Z488,Z3941,Z488,Z488⟩,Z1193,(R u101 Z1996 101),(R Z2909 u128 128)⟩,⟨⟨Z602,Z4017,Z602,Z602⟩,(R Z1391 u123 123),Z2232,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨(R Z824 u96 96),Z4091,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1533,(R u121 Z2516 121),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4125,Z920,Z920⟩,(R u127 Z1592 127),Z2612⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,(R u85 Z1065 85),Z1851,Z2764⟩,⟨⟨Z517,Z3965,Z517,Z517⟩,(R Z1234 u96 96),Z2049,(R u121 Z2944 121)⟩,⟨⟨Z677,Z4040,Z677,Z677⟩,Z1411,(R u110 (R u106 Z2367 106) 110),Z3328⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z946,Z4143,Z946,Z946⟩,(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨Z335,Z3908,Z335,Z335⟩,(R u85 Z1106 85),(R u101 Z1894 101),Z2802⟩,⟨⟨Z547,Z3983,Z547,Z547⟩,Z1311,(R u121 (R u106 Z2100 106) 121),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z773,Z4058,Z773,Z773⟩,(R Z1446 u96 96),(R Z2406 u63 63),Z3452⟩⟩,⟨⟨⟨Z139,Z3775,Z139,Z139⟩,⟨Z985,Z4163,Z985,Z985⟩,(R u106 Z1758 106),Z2667⟩,⟨⟨(R u65 Z440 65),Z3927,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1158 85),Z1958,Z2855⟩,⟨⟨Z574,Z4002,Z574,Z574⟩,Z1363,Z2195,Z3158⟩,⟨⟨Z791,(R Z4076 u96 96),Z791,Z791⟩,Z1503,(R u127 Z2428 127),Z3515⟩⟩,⟨⟨⟨Z176,Z3824,Z176,Z176⟩,Z1029,Z1809,Z2690⟩,⟨⟨(R u106 Z495 106),Z3945,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1197,(R u101 Z2000 101),(R u57 Z2917 57)⟩,⟨⟨(R Z614 u108 108),Z4021,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1395,Z2242,(R u64 Z3276 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4095,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1545,Z2563,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z4129,Z924,Z924⟩,(R u127 Z1598 127),Z2618⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,(R u85 Z1073 85),(R Z1865 u108 108),Z2771⟩,⟨⟨Z521,Z3969,Z521,Z521⟩,(R u57 Z1245 57),Z2054,(R u57 Z2950 57)⟩,⟨⟨Z718,Z4044,Z718,Z718⟩,Z1422,(R u110 Z2371 110),Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z962,Z4148,Z962,Z962⟩,(R u101 (R u65 Z1704 65) 101),Z2651⟩,⟨⟨(R Z352 u69 69),Z3914,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1901 101),Z2812⟩,⟨⟨Z554,(R Z3987 u96 96),Z554,Z554⟩,Z1315,(R u106 Z2152 106),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z777,Z4062,Z777,Z777⟩,Z1470,Z2413,Z3465⟩⟩,⟨⟨⟨Z149,Z3782,Z149,Z149⟩,Z1011,Z1773,Z2678⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R u64 Z2874 64)⟩,⟨⟨Z588,Z4007,Z588,Z588⟩,Z1368,(R (R Z2219 u108 108) u123 123),Z3193⟩,⟨⟨Z796,Z4083,Z796,Z796⟩,Z1512,(R u64 Z2443 64),Z3522⟩⟩,⟨⟨⟨Z180,Z3841,Z180,Z180⟩,Z1036,Z1814,Z2696⟩,⟨⟨Z499,Z3951,Z499,Z499⟩,Z1205,Z2022,(R u57 Z2922 57)⟩,⟨⟨Z618,Z4026,Z618,Z618⟩,Z1399,(R Z2299 u46 46),(R u64 Z3280 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1550 u96 96),Z2579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4107,Z896,Z896⟩,Z1558,(R Z2589 u122 122)⟩,⟨⟨Z187,Z3862,Z187,Z187⟩,Z1041,Z1839,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z504 106),Z3957,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1224,Z2042,(R u57 Z2928 57)⟩,⟨⟨Z645,Z4031,Z645,Z645⟩,Z1404,(R u110 (R u106 Z2356 106) 110),Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4135,Z932,Z932⟩,(R u64 Z1615 64),Z2630⟩,⟨⟨Z305,Z3900,Z305,Z305⟩,(R u21 Z1079 21),(R Z1870 u108 108),Z2792⟩,⟨⟨Z539,Z3975,Z539,Z539⟩,(R u121 Z1271 121),Z2061,(R u57 Z3002 57)⟩,⟨⟨Z749,(R Z4050 u96 96),Z749,Z749⟩,Z1430,(R u110 Z2379 110),Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3753,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,Z4154,Z971,Z971⟩,(R Z1737 u42 42),Z2657⟩,⟨⟨Z402,Z3920,Z402,Z402⟩,(R u21 Z1133 21),(R Z1931 u46 46),(R u127 Z2840 127)⟩,⟨⟨Z559,Z3993,Z559,Z559⟩,(R Z1338 u122 122),Z2175,(R Z3129 u63 63)⟩,⟨⟨Z783,(R Z4069 u96 96),Z783,Z783⟩,(R u85 Z1487 85),(R u127 Z2418 127),Z3505⟩⟩,⟨⟨⟨Z158,Z3791,Z158,Z158⟩,Z1018,Z1796,Z2683⟩,⟨⟨Z471,Z3937,Z471,Z471⟩,Z1187,(R u101 Z1987 101),(R Z2906 u128 128)⟩,⟨⟨Z594,Z4012,Z594,Z594⟩,Z1384,Z2229,(R u127 Z3257 127)⟩,⟨⟨Z816,Z4088,Z816,Z816⟩,Z1518,(R u110 Z2476 110),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z4111,Z901,Z901⟩,Z1570,Z2594⟩,⟨⟨Z193,Z3868,Z193,Z193⟩,(R u85 Z1060 85),Z1844,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,Z1231,Z2046,(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),Z4036,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1408,(R u110 (R u106 Z2362 106) 110),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z4139,Z943,Z943⟩,(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123)⟩,⟨⟨Z331,Z3904,Z331,Z331⟩,Z1102,(R u101 Z1889 101),Z2797⟩,⟨⟨Z544,Z3979,Z544,Z544⟩,Z1288,(R u57 Z2083 57),(R u57 Z3015 57)⟩,⟨⟨Z761,Z4055,Z761,Z761⟩,Z1440,Z2389,Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z982,Z4158,Z982,Z982⟩,(R u106 Z1753 106),Z2663⟩,⟨⟨(R u1 Z408 1),Z3924,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1145 21),(R u110 (R u101 Z1936 101) 110),(R u127 Z2850 127)⟩,⟨⟨Z563,Z3999,Z563,Z563⟩,Z1349,Z2192,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z788,(R Z4073 u96 96),Z788,Z788⟩,Z1496,(R u127 Z2425 127),Z3510⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,Z1026,Z1800,Z2687⟩,⟨⟨(R u106 Z489 106),Z3942,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1194,(R u101 Z1997 101),(R Z2910 u128 128)⟩,⟨⟨Z603,Z4018,Z603,Z603⟩,(R Z1392 u123 123),Z2233,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨(R Z826 u96 96),Z4092,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1536,Z2537,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4126,Z921,Z921⟩,(R u127 Z1595 127),Z2613⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,(R u85 Z1066 85),Z1854,Z2765⟩,⟨⟨Z518,(R Z3966 u96 96),Z518,Z518⟩,Z1235,Z2051,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z694 u46 46),Z4041,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1412,(R u110 (R u106 Z2368 106) 110),Z3335⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z954,Z4144,Z954,Z954⟩,(R u101 (R u65 Z1692 65) 101),Z2648⟩,⟨⟨Z344,Z3909,Z344,Z344⟩,(R u85 Z1107 85),(R u101 Z1895 101),Z2803⟩,⟨⟨Z548,Z3984,Z548,Z548⟩,Z1312,(R u121 Z2102 121),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z774,Z4059,Z774,Z774⟩,(R u21 Z1449 21),Z2409,Z3456⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z988,Z4165,Z988,Z988⟩,Z1761,Z2674⟩,⟨⟨(R u65 Z441 65),Z3928,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1159 85),(R u37 Z1959 37),Z2859⟩,⟨⟨Z580,Z4003,Z580,Z580⟩,Z1364,Z2196,(R u64 Z3160 64)⟩,⟨⟨Z793,(R Z4077 u96 96),Z793,Z793⟩,Z1506,Z2430,Z3517⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,Z1030,Z1810,Z2691⟩,⟨⟨Z496,(R Z3946 u96 96),Z496,Z496⟩,Z1199,Z2009,(R u57 Z2918 57)⟩,⟨⟨(R Z615 u108 108),Z4022,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1396,Z2243,(R u64 Z3277 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4096,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1546,Z2565,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4130,Z926,Z926⟩,(R u127 Z1599 127),Z2619⟩,⟨⟨Z290,Z3895,Z290,Z290⟩,(R u85 (R Z1075 u69 69) 85),(R Z1866 u108 108),Z2776⟩,⟨⟨Z522,Z3971,Z522,Z522⟩,(R u57 Z1248 57),Z2055,(R u57 Z2951 57)⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,Z1423,(R u110 (R u106 Z2372 106) 110),Z3345⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z967,Z4149,Z967,Z967⟩,Z1712,Z2653⟩,⟨⟨Z360,Z3915,Z360,Z360⟩,Z1128,(R u101 (R Z1904 u69 69) 101),(R Z2830 u63 63)⟩,⟨⟨Z555,(R Z3988 u96 96),Z555,Z555⟩,Z1317,(R u110 (R u106 Z2161 106) 110),Z3105⟩,⟨⟨Z778,Z4063,Z778,Z778⟩,(R u85 Z1475 85),(R u127 Z2414 127),Z3467⟩⟩,⟨⟨⟨Z150,Z3783,Z150,Z150⟩,Z1013,Z1774,Z2679⟩,⟨⟨Z460,Z3933,Z460,Z460⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z2886⟩,⟨⟨Z589,Z4008,Z589,Z589⟩,Z1370,(R (R Z2220 u108 108) u123 123),(R u110 Z3204 110)⟩,⟨⟨Z797,Z4084,Z797,Z797⟩,Z1513,(R u64 Z2454 64),Z3524⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,Z1037,Z1817,Z2697⟩,⟨⟨(R u106 Z500 106),Z3952,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1206,Z2024,(R u57 Z2923 57)⟩,⟨⟨Z619,Z4027,Z619,Z619⟩,Z1400,(R u110 (R u101 Z2304 101) 110),(R u64 Z3281 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1552 u96 96),Z2580,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4108,Z897,Z897⟩,Z1559,(R Z2591 u122 122)⟩,⟨⟨Z188,Z3863,Z188,Z188⟩,(R u21 Z1052 21),Z1841,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z505 106),Z3958,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1227,Z2043,(R u57 Z2929 57)⟩,⟨⟨Z647,Z4032,Z647,Z647⟩,Z1405,(R u110 Z2358 110),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,Z4136,Z933,Z933⟩,(R u64 Z1621 64),Z2639⟩,⟨⟨Z308,Z3901,Z308,Z308⟩,(R u21 Z1080 21),(R u37 Z1880 37),Z2793⟩,⟨⟨Z541,Z3976,Z541,Z541⟩,(R u121 Z1274 121),Z2064,(R u57 Z3003 57)⟩,⟨⟨Z753,Z4051,Z753,Z753⟩,Z1434,Z2382,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,Z4155,Z972,Z972⟩,(R u106 Z1749 106),Z2660⟩,⟨⟨Z403,Z3921,Z403,Z403⟩,(R u21 Z1140 21),(R u101 Z1932 101),(R u127 Z2841 127)⟩,⟨⟨Z560,Z3994,Z560,Z560⟩,(R Z1339 u122 122),Z2179,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z784,(R Z4070 u96 96),Z784,Z784⟩,(R u85 Z1488 85),(R u127 Z2420 127),Z3506⟩⟩,⟨⟨⟨Z159,Z3792,Z159,Z159⟩,Z1020,Z1797,Z2684⟩,⟨⟨Z473,Z3938,Z473,Z473⟩,Z1189,(R u101 Z1988 101),(R Z2907 u128 128)⟩,⟨⟨Z596,Z4013,Z596,Z596⟩,(R Z1389 u123 123),Z2230,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z818,Z4089,Z818,Z818⟩,Z1519,(R (R Z2486 u108 108) u128 128),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z4112,Z903,Z903⟩,(R Z1577 u63 63),Z2604⟩,⟨⟨Z261,Z3870,Z261,Z261⟩,(R u85 Z1062 85),Z1847,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z515,Z3963,Z515,Z515⟩,(R Z1232 u96 96),Z2047,(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),Z4037,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1409,(R u110 Z2365 110),Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z944,Z4141,Z944,Z944⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123)⟩,⟨⟨Z333,Z3905,Z333,Z333⟩,(R u85 Z1103 85),(R u101 Z1890 101),Z2798⟩,⟨⟨Z545,Z3981,Z545,Z545⟩,Z1309,(R u121 (R u106 Z2093 106) 121),Z3052⟩,⟨⟨Z762,Z4056,Z762,Z762⟩,(R Z1441 u96 96),Z2395,Z3439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z983,Z4159,Z983,Z983⟩,Z1754,Z2665⟩,⟨⟨Z429,(R Z3925 u96 96),Z429,Z429⟩,(R u85 Z1156 85),(R u101 Z1937 101),Z2851⟩,⟨⟨Z564,Z4000,Z564,Z564⟩,Z1358,Z2193,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z789,(R Z4074 u96 96),Z789,Z789⟩,Z1500,Z2426,Z3512⟩⟩,⟨⟨⟨Z174,Z3821,Z174,Z174⟩,Z1027,Z1801,Z2688⟩,⟨⟨Z491,Z3943,Z491,Z491⟩,Z1195,(R u101 Z1998 101),(R Z2911 u128 128)⟩,⟨⟨Z608,(R Z4019 u96 96),Z608,Z608⟩,(R Z1393 u123 123),Z2240,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z830,Z4093,Z830,Z830⟩,Z1543,Z2541,Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z922,Z4127,Z922,Z922⟩,Z1596,Z2615⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,(R u85 Z1068 85),Z1856,Z2766⟩,⟨⟨Z519,Z3967,Z519,Z519⟩,(R u57 Z1239 57),Z2052,(R u57 Z2947 57)⟩,⟨⟨(R Z697 u46 46),Z4042,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1413,(R u110 Z2369 110),Z3337⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z956,Z4145,Z956,Z956⟩,(R u101 (R u65 Z1698 65) 101),Z2649⟩,⟨⟨Z346,Z3910,Z346,Z346⟩,(R u85 Z1108 85),(R u101 Z1896 101),Z2804⟩,⟨⟨Z550,Z3985,Z550,Z550⟩,Z1313,(R u121 Z2106 121),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z775,Z4060,Z775,Z775⟩,(R u21 Z1462 21),(R u127 Z2411 127),Z3460⟩⟩,⟨⟨⟨Z147,Z3778,Z147,Z147⟩,Z989,Z1765,Z2675⟩,⟨⟨(R u65 Z443 65),Z3930,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u64 Z2861 64)⟩,⟨⟨Z583,Z4004,Z583,Z583⟩,Z1365,Z2209,(R Z3183 u46 46)⟩,⟨⟨Z794,Z4079,Z794,Z794⟩,Z1507,Z2435,Z3519⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,Z1033,Z1811,Z2692⟩,⟨⟨Z497,Z3948,Z497,Z497⟩,Z1200,Z2011,(R u57 Z2919 57)⟩,⟨⟨(R Z616 u108 108),Z4024,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1397,(R u37 Z2287 37),(R u64 Z3278 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4097,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1547 u96 96),Z2566,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z4131,Z927,Z927⟩,(R Z1600 u96 96),Z2623⟩,⟨⟨(R Z295 u69 69),Z3896,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,Z1867,Z2777⟩,⟨⟨Z528,Z3972,Z528,Z528⟩,(R u57 Z1251 57),Z2056,(R u57 Z2953 57)⟩,⟨⟨Z740,Z4046,Z740,Z740⟩,Z1424,(R u110 (R u106 Z2373 106) 110),Z3351⟩⟩,⟨⟨⟨Z113,Z3722,Z113,Z113⟩,⟨Z968,Z4150,Z968,Z968⟩,Z1724,Z2654⟩,⟨⟨Z396,Z3916,Z396,Z396⟩,Z1129,(R u37 Z1906 37),(R u127 Z2837 127)⟩,⟨⟨Z556,Z3990,Z556,Z556⟩,Z1326,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z779,(R Z4065 u96 96),Z779,Z779⟩,(R u85 Z1481 85),Z2415,Z3491⟩⟩,⟨⟨⟨Z155,Z3784,Z155,Z155⟩,Z1014,Z1785,Z2680⟩,⟨⟨Z462,Z3934,Z462,Z462⟩,(R u85 Z1171 85),(R u37 Z1971 37),Z2888⟩,⟨⟨Z590,Z4009,Z590,Z590⟩,Z1373,(R (R Z2221 u108 108) u123 123),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z805,Z4085,Z805,Z805⟩,Z1514,(R Z2457 u46 46),Z3525⟩⟩,⟨⟨⟨Z182,Z3858,Z182,Z182⟩,Z1038,Z1818,Z2698⟩,⟨⟨(R u106 Z501 106),Z3953,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1215,Z2028,(R u57 Z2924 57)⟩,⟨⟨Z621,Z4028,Z621,Z621⟩,Z1401,(R u110 (R u101 Z2310 101) 110),(R u64 Z3282 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4104,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1553,Z2583,Z3591⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
