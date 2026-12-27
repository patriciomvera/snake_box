import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2752635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 15435915366) (lf 55528894341157) (lf 55528894341157)) (lf 14430101703) (lf 62129454243941)) (node (node (lf 15944059559941) (lf 3539321) (lf 15944059559941) (lf 15944059559941)) (lf 1925307) (lf 16040730831) (lf 69826438291503)) (node (node (lf 5838659603) (lf 131951999451166) (lf 5838659603) (lf 5838659603)) (lf 92484965266054652776169490) (lf 712789) (lf 17249018089)) (node (node (lf 121508719730829) (lf 117659958689846) (lf 121508719730829) (lf 121508719730829)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 139654083887216) (lf 30239724216359) (lf 30239724216359)) (lf 114362498449544) (lf 16712016103)) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 15101206735) (lf 13577312605488510795824)) (node (node (lf 118208171532423) (lf 14362632278) (lf 118208171532423) (lf 118208171532423)) (lf 103366241058964) (lf 14967070875) (lf 14020088509751603462204)) (node (node (lf 105014166282391) (lf 15301640259) (lf 105014166282391) (lf 105014166282391)) (lf 69823216705591) (lf 140202699579551) (lf 3227943))) (node (node (node (lf 1543577607) (lf 3375461) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 1925339) (lf 909419)) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 5839167571) (lf 958563)) (node (node (lf 17044376608787) (lf 98967321215016) (lf 17044376608787) (lf 17044376608787)) (lf 136351858475188) (lf 105181121531399715726983196) (lf 1153061708313116862)) (node (node (lf 270367) (lf 125358553464916) (lf 270367) (lf 270367)) (lf 1441185969645944864) (lf 141302345474209) (lf 3391797))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 128105521225897) (lf 14832738445) (lf 139104396091621)) (node (node (lf 5704687637) (lf 136349911810076) (lf 5704687637) (lf 5704687637)) (lf 91882494582086001678942224) (lf 120960574849172) (lf 8389566517)) (node (node (lf 51131384569883) (lf 12080144436) (lf 51131384569883) (lf 51131384569883)) (lf 68723570860085) (lf 139103053717709) (lf 3195139)) (node (node (lf 123705863938193) (lf 139652339056726) (lf 123705863938193) (lf 123705863938193)) (lf 11953868503918561476612) (lf 130307766132933) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 138553901154406) (lf 99517413531813) (lf 99517413531813)) (lf 14430036103) (lf 62129454243881)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 16040845519) (lf 140203907735783)) (node (node (lf 3691175943) (lf 11274616867) (lf 3691175943) (lf 3691175943)) (lf 11363464594523139899412) (lf 8120967253) (lf 8523849851)) (node (node (lf 8117414155484147122316) (lf 12214689846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 851282596235411612) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 647245) (lf 16175145189)) (node (node (lf 44533509398543) (lf 92368640737296) (lf 44533509398543) (lf 44533509398543)) (lf 4228259887) (lf 123709085573265) (lf 141303419363505)) (node (node (lf 963870386419851410) (lf 15302156388) (lf 963870386419851410) (lf 963870386419851410)) (lf 1396149973036711958) (lf 68725718605909) (lf 140754468831452)) (node (node (lf 105014031999119) (lf 1925187) (lf 105014031999119) (lf 105014031999119)) (lf 69823216607263) (lf 1843297) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3539301) (lf 4764917767) (lf 4764917767)) (lf 57727649128485) (lf 6241787981) (lf 1958123)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 5839151123) (lf 1007699)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 123709890978005) (lf 141304358969569)) (node (node (lf 2214830097) (lf 131955623329876) (lf 2214830097) (lf 2214830097)) (lf 175926021586976) (lf 1153045214564941984) (lf 3522869))) (node (node (node (lf 2751537157) (lf 3457393) (lf 2751537157) (lf 2751537157)) (lf 8560118005452542083208) (lf 5436465223) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 5839151175) (lf 2089209)) (node (node (lf 85837127663781805736230924) (lf 123157382692916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8389107765) (lf 9298167940976811278492) (lf 3318163)) (node (node (lf 303139) (lf 15772418144) (lf 303139) (lf 303139)) (lf 15369674949) (lf 1062977070777794724) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 16643981419) (lf 99517413499013) (lf 99517413499013)) (lf 13356277897) (lf 66527500738601)) (node (node (lf 17043571204103) (lf 3506557) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 12214255651) (lf 47832446984211) (lf 47832446984211)) (lf 11363716799950764670996) (lf 1549304248956272724) (lf 8523833403)) (node (node (lf 86440483642843358226989070) (lf 138550679928886) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 4228341791) (lf 140202833862863) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3293535) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 1695949) (lf 15638241449)) (node (node (lf 97317584773257) (lf 116557896908816) (lf 97317584773257) (lf 97317584773257)) (lf 7449468967) (lf 14027432081) (lf 132506789224625)) (node (node (lf 2214780937) (lf 16107044899) (lf 2214780937) (lf 2214780937)) (lf 12416639127) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 8191210140627843104918) (lf 16643981379) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015642808479) (lf 12986944728738600452128) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929608) (lf 7315628109) (lf 62129722662957)) (node (node (lf 1946329107) (lf 13087506460) (lf 1946329107) (lf 1946329107)) (lf 7583703087) (lf 6241820693) (lf 679987)) (node (node (lf 102815008776339) (lf 126455112319016) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 121510733455517) (lf 141304224686305)) (node (node (lf 53328528777233) (lf 123159664394326) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 6913040483) (lf 3473719))) (node (node (node (lf 9731907719) (lf 3391859) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 117108525670533) (lf 10603749406) (lf 117108525670533) (lf 117108525670533)) (lf 797232803100295312) (lf 52232641470535) (lf 2089191)) (node (node (lf 86322065875085) (lf 15772057652) (lf 86322065875085) (lf 86322065875085)) (lf 33538661785629) (lf 53332690001951) (lf 3449251)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (lf 125908377182341) (lf 57731273252903) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 17046683755) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027366537) (lf 128108608659625)) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (lf 12684992677) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 100615985488019) (lf 1597603) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 6376087635) (lf 14020088513050675347516)) (node (node (lf 88521357615255) (lf 14362001475) (lf 88521357615255) (lf 88521357615255)) (lf 8523341879) (lf 122610245099679) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 1695939) (lf 16712016041)) (node (node (lf 7674638256168252850316) (lf 126453501706256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91277957943850287122137102) (lf 15101206673) (lf 9445818464107209818288)) (node (node (lf 172041) (lf 16912449571) (lf 172041) (lf 172041)) (lf 136901614297269) (lf 68725718556701) (lf 1720444884832075838)) (node (node (lf 1318945) (lf 17046683715) (lf 1318945) (lf 1318945)) (lf 1144019321196298398) (lf 123710025113761) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (lf 128104984289445) (lf 14832738501) (lf 68726792429613)) (node (node (lf 3557007381) (lf 125354795368476) (lf 3557007381) (lf 3557007381)) (lf 3288670225) (lf 121510330671253) (lf 8121131093)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124085) (lf 123709890928797) (lf 1157564759124345056)) (node (node (lf 6509830161) (lf 15772336214) (lf 6509830161) (lf 6509830161)) (lf 1630403) (lf 107598678076773038304280644) (lf 3211583))) (node (node (node (lf 11342520453) (lf 3408249) (lf 11342520453) (lf 11342520453)) (lf 1433763) (lf 6375989263) (lf 62129856897071)) (node (node (lf 954848892909928580) (lf 123155906297886) (lf 954848892909928580) (lf 954848892909928580)) (lf 3959857203) (lf 14967038103) (lf 1892535)) (node (node (lf 103914654638229) (lf 139650057355316) (lf 103914654638229) (lf 103914654638229)) (lf 95509714816837451367415836) (lf 69825364451359) (lf 3178761)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (lf 47834057990151) (lf 13208364209916567142438) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 15772467302) (lf 55528894275589) (lf 55528894275589)) (lf 15503843527) (lf 66527500755045)) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430754) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 2080563207) (lf 136350046027806) (lf 2080563207) (lf 2080563207)) (lf 1482805) (lf 8120967255) (lf 17249018041)) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971885) (lf 105785658223678075989245982) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 127556637982856) (lf 136904835915945)) (node (node (lf 783713206245908614) (lf 85771570872336) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218125) (lf 16174948559) (lf 13577312605488242360368)) (node (node (lf 118209782210711) (lf 15033172003) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 122060556427418) (lf 141304224653501)) (node (node (lf 105014166282383) (lf 15302418532) (lf 105014166282383) (lf 105014166282383)) (lf 69823216705567) (lf 140202699514015) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 1053962173398220994) (lf 876643)) (node (node (lf 5570207763) (lf 139647641436176) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 6107603027) (lf 958547)) (node (node (lf 32437673631771) (lf 100066832859176) (lf 32437673631771) (lf 32437673631771)) (lf 136351858475176) (lf 105181121531399715726917660) (lf 141304359002353)) (node (node (lf 6509830175) (lf 126458065109076) (lf 6509830175) (lf 6509830175)) (lf 175926021685296) (lf 141302345375905) (lf 3424565))) (node (node (node (lf 1140924423) (lf 3375473) (lf 1140924423) (lf 1140924423)) (lf 6789194545579406164104) (lf 15906480269) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 97318524493969) (lf 120960574849172) (lf 7852564565)) (node (node (lf 51131384602653) (lf 13087703092) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860061) (lf 121510330736797) (lf 3227907)) (node (node (lf 88521290514576) (lf 125359358771296) (lf 88521290514576) (lf 88521290514576)) (lf 14295867589) (lf 130307497435301) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 139653412798566) (lf 99517145063557) (lf 99517145063557)) (lf 15503777927) (lf 66527500754985)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 16040714383) (lf 140203907735759)) (node (node (lf 5838659591) (lf 11275624488) (lf 5838659591) (lf 5838659591)) (lf 11363716799950764785700) (lf 794709) (lf 8389615707)) (node (node (lf 8117414157133615890572) (lf 15772074038) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1135011022429847708) (lf 123710025162959) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 745549) (lf 132506789388457)) (node (node (lf 82209907429036952849072136) (lf 98965710602256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449485359) (lf 132505178595473) (lf 141303419347153)) (node (node (lf 963870386419851398) (lf 15435874339) (lf 963870386419851398) (lf 963870386419851398)) (lf 1396146124410372118) (lf 68725718605853) (lf 140754468831420)) (node (node (lf 122606218043535) (lf 1925315) (lf 122606218043535) (lf 122606218043535)) (lf 96114251522628260181950494) (lf 6510338141) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (lf 10920688686960707141640) (lf 7315529805) (lf 1941613)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6107586579) (lf 1007667)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 8254890043) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 270365) (lf 136353669906516) (lf 270365) (lf 270365)) (lf 175925887369248) (lf 9445746397716005126304) (lf 3359031))) (node (node (node (lf 2751602697) (lf 3482023) (lf 2751602697) (lf 2751602697)) (lf 8560118009301034123400) (lf 6376005711) (lf 139104127590573)) (node (node (lf 117108525670547) (lf 92369580261406) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 6376054855) (lf 2040039)) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (lf 4094009373) (lf 1826911) (lf 3326211)) (node (node (lf 319523) (lf 131956428636256) (lf 319523) (lf 319523)) (lf 14295801989) (lf 127558718357668) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 16644923512) (lf 125906229502117) (lf 125906229502117)) (lf 15638077639) (lf 66528037642281)) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 62127843434513) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447573) (lf 1794139) (lf 8255135803)) (node (node (lf 86441664369572614550798358) (lf 139650191573046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341883) (lf 123710025097375) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 1679555) (lf 16712081641)) (node (node (lf 6493974569610265067656) (lf 117657408552976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243471) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 270359) (lf 16107462768) (lf 270359) (lf 270359)) (lf 12819292327) (lf 68725987057693) (lf 2089087)) (node (node (lf 8191210140627843104910) (lf 16644595832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200551833759) (lf 141302345490653) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331913224) (lf 14027432133) (lf 68727060930637)) (node (node (lf 3556941843) (lf 116558702215196) (lf 3556941843) (lf 3556941843)) (lf 3288703017) (lf 5704818709) (lf 13651140117477859147826)) (node (node (lf 120407194820755) (lf 11275165736) (lf 120407194820755) (lf 120407194820755)) (lf 12819325083) (lf 139103053766813) (lf 141303956250849)) (node (node (lf 6509830173) (lf 125358687682646) (lf 6509830173) (lf 6509830173)) (lf 680003) (lf 1876069) (lf 3506487))) (node (node (node (lf 11342520455) (lf 3539315) (lf 11342520455) (lf 11342520455)) (lf 1417379) (lf 7449731143) (lf 1957999)) (node (node (lf 117110136348821) (lf 13087522846) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328744) (lf 47834326425623) (lf 2089175)) (node (node (lf 103914386186381) (lf 131953475846196) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810925) (lf 69825498701903) (lf 3514795)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 8412670172895966150788) (lf 13208364209916567371846) (lf 3162439)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 17047576702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15637979273) (lf 136905372803303)) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (lf 11611185293) (lf 12396716473473078771788) (lf 62129722695729)) (node (node (lf 118208171532435) (lf 14227767331) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524836) (lf 104576584825608357357961242) (lf 14020088513050675216444)) (node (node (lf 105014166282395) (lf 14362894422) (lf 105014166282395) (lf 105014166282395)) (lf 4228243487) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 1794255) (lf 9150666052579048063144)) (node (node (lf 7674638256168252850312) (lf 15771762704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 16174948497) (lf 9445818464106941382832)) (node (node (lf 270345) (lf 16912769148) (lf 270345) (lf 270345)) (lf 136901614297257) (lf 68725718491165) (lf 1720444884831944766)) (node (node (lf 2214846493) (lf 17047249022) (lf 2214846493) (lf 2214846493)) (lf 1144019320927797406) (lf 141302345490593) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (lf 101716168319113) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 5704491029) (lf 126454307012636) (lf 5704491029) (lf 5704491029)) (lf 7583703081) (lf 14765695172) (lf 8121131061)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124061) (lf 139103322218701) (lf 1157564758855909600)) (node (node (lf 88521357631633) (lf 131955757547606) (lf 88521357631633) (lf 88521357631633)) (lf 1613893) (lf 107598678076773038304280612) (lf 3277119))) (node (node (node (lf 11342585993) (lf 3424633) (lf 11342585993) (lf 11342585993)) (lf 1532079) (lf 7449731087) (lf 69826572574799)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 122060220711062) (lf 1761463)) (node (node (lf 103914654638221) (lf 12214362166) (lf 103914654638221) (lf 103914654638221)) (lf 103916399665309) (lf 69825364418639) (lf 3227913)) (node (node (lf 29139809902597) (lf 136354743648356) (lf 29139809902597) (lf 29139809902597)) (lf 56630687883271) (lf 13208364209366475784230) (lf 3342663))))) (node (node (node (node (node (lf 548883) (lf 3293515) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 131956831289446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13893165191) (lf 57731273498665)) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (lf 3288703013) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 3691241495) (lf 138549069316126) (lf 3691241495) (lf 3691241495)) (lf 33538661834789) (lf 794711) (lf 16712016057)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 123710025195735) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546759) (lf 139654620758136) (lf 30239321546759) (lf 30239321546759)) (lf 127557309087880) (lf 15638257833)) (node (node (lf 927837191354310790) (lf 86871082516496) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 14027448465) (lf 13577312604388730732592)) (node (node (lf 118209782145159) (lf 15033720928) (lf 118209782145159) (lf 118209782145159)) (lf 34638307581975) (lf 1810525) (lf 141304224522429)) (node (node (lf 87421577519247) (lf 15435874371) (lf 87421577519247) (lf 87421577519247)) (lf 69823216672815) (lf 9371954918371161129118) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3424613) (lf 4764852231) (lf 4764852231)) (lf 22542605918217) (lf 1679437) (lf 1007723)) (node (node (lf 1812127763) (lf 86871887822876) (lf 1812127763) (lf 1812127763)) (lf 11745419407) (lf 5704933395) (lf 958515)) (node (node (lf 50029859676187) (lf 11274838056) (lf 50029859676187) (lf 50029859676187)) (lf 136351858458792) (lf 105181121517887267174711324) (lf 141304359002337)) (node (node (lf 2214846481) (lf 14227955796) (lf 2214846481) (lf 2214846481)) (lf 175926021685280) (lf 1153045214564942032) (lf 3473717))) (node (node (node (lf 2751537159) (lf 3408241) (lf 2751537159) (lf 2751537159)) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 1761367) (lf 7852564533)) (node (node (lf 51129237020685) (lf 116560312827956) (lf 51129237020685) (lf 51129237020685)) (lf 4094074925) (lf 139103053717661) (lf 3252619)) (node (node (lf 123156108132508) (lf 126458870415456) (lf 123156108132508) (lf 123156108132508)) (lf 15369609413) (lf 129757943210180) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 16107044971) (lf 125906229469349) (lf 125906229469349)) (lf 118211393151111) (lf 66528037642341)) (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 8781650092566125265038) (lf 132507191861423)) (node (node (lf 5838921751) (lf 12080021539) (lf 5838921751) (lf 5838921751)) (lf 11363716799950764785684) (lf 991317) (lf 8389615675)) (node (node (lf 1302559) (lf 131953610063926) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 140202833862871) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 745551) (lf 16712016101)) (node (node (lf 82209907429036952849055752) (lf 100065222246416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243495) (lf 15101206733) (lf 141303419347121)) (node (node (lf 2214780949) (lf 15436374118) (lf 2214780949) (lf 2214780949)) (lf 1396149973036613654) (lf 68725987057749) (lf 140754468700348)) (node (node (lf 7010483411371519295630) (lf 16107044931) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105015911309471) (lf 53332690051153) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3408231) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929636) (lf 6241755205) (lf 68727060930661)) (node (node (lf 84672462880915) (lf 100066027552796) (lf 84672462880915) (lf 84672462880915)) (lf 3288719401) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 120407194837147) (lf 123156577386536) (lf 120407194837147) (lf 120407194837147)) (lf 8254906427) (lf 123709890977949) (lf 141304224751857)) (node (node (lf 6509830173) (lf 138552693194836) (lf 6509830173) (lf 6509830173)) (lf 1597507) (lf 1153045214564843680) (lf 3408183))) (node (node (node (lf 9740061023700435124228) (lf 3539313) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560118009301034107016) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 117110136283283) (lf 98966650126366) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833297) (lf 6376054807) (lf 2040023)) (node (node (lf 103914654638235) (lf 126455917625396) (lf 103914654638235) (lf 103914654638235)) (lf 8389107757) (lf 69825498701915) (lf 3350935)) (node (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (lf 15369543813) (lf 129757741613220) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 16912449643) (lf 125906229436549) (lf 125906229436549)) (lf 14027382921) (lf 136904835916005)) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 62128917192781) (lf 1974385)) (node (node (lf 47832446984199) (lf 1597475) (lf 47832446984199) (lf 47832446984199)) (lf 101716973625493) (lf 6376104027) (lf 2072701)) (node (node (lf 86441664369572614550798350) (lf 14227767363) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228309039) (lf 140202833862815) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (lf 96218610196615) (lf 1794253) (lf 136905372803241)) (node (node (lf 7674566190327676371080) (lf 123154966773776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 188425) (lf 16643981347) (lf 188425) (lf 188425)) (lf 855785096552431766) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 8191210140627843072142) (lf 16912449603) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551768223) (lf 123710025212065) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3539303) (lf 10134610055) (lf 10134610055)) (lf 101716705222821) (lf 14832771277) (lf 68727060930605)) (node (node (lf 5704425491) (lf 117658213859356) (lf 5704425491) (lf 5704425491)) (lf 3288702993) (lf 51132995510293) (lf 8389599349)) (node (node (lf 120409073901723) (lf 15771959336) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 123709890928845) (lf 1157564759124410608)) (node (node (lf 270353) (lf 126458199326806) (lf 270353) (lf 270353)) (lf 811075) (lf 59930430971941) (lf 3522871))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 5302181903) (lf 69826572574823)) (node (node (lf 117110136283269) (lf 116558836432926) (lf 117110136283269) (lf 117110136283269)) (lf 1080961229026328720) (lf 52232641372183) (lf 2089143)) (node (node (lf 121506572230797) (lf 136351522422836) (lf 121506572230797) (lf 121506572230797)) (lf 68723570810909) (lf 69825498701855) (lf 3547567)) (node (node (lf 1351717) (lf 15301697636) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 13208364209916567371814) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15638077577) (lf 16175145191)) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 12396644407632502292496) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 14228414548) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524820) (lf 14967087323) (lf 14020088513050138345532)) (node (node (lf 122606352326811) (lf 15033172035) (lf 122606352326811) (lf 122606352326811)) (lf 8523341871) (lf 140202699579599) (lf 3309861))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 1925327) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 131951059927056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 132506252353681) (lf 9445818463007429755056)) (node (node (lf 1261025489326342152) (lf 17046683683) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614280873) (lf 105181121531399715726983244) (lf 1720444884026638398)) (node (node (lf 18144022470673) (lf 117661971955796) (lf 18144022470673) (lf 18144022470673)) (lf 4228358193) (lf 141302345474257) (lf 3227955))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (lf 128105521160357) (lf 13758931085) (lf 110016824881924623630434348)) (node (node (lf 3556941829) (lf 15771861020) (lf 3556941829) (lf 3556941829)) (lf 62125695639569) (lf 14765695124) (lf 8389566565)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 8389107771) (lf 123709890863261) (lf 3162371)) (node (node (lf 123705863954589) (lf 136353804124246) (lf 123705863954589) (lf 123705863954589)) (lf 55531042086981) (lf 107598678058756990325784612) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925295) (lf 14027448519) (lf 69826572574767)) (node (node (lf 2080563219) (lf 126454441230366) (lf 2080563219) (lf 2080563219)) (lf 3959873587) (lf 6510272597) (lf 2039929)) (node (node (lf 103914386137229) (lf 13087719478) (lf 103914386137229) (lf 103914386137229)) (lf 139100906021045) (lf 69825364418591) (lf 3457297)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 12027664488512300269574) (lf 1071984270166769830) (lf 3162443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15503909063) (lf 66528037642343)) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 13893165199) (lf 110621361574202983892762670)) (node (node (lf 5838725143) (lf 139648580960286) (lf 5838725143) (lf 5838725143)) (lf 33538661720085) (lf 991319) (lf 140754200363192)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 140202833862875) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3195229) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (lf 127557309071496) (lf 136905372803301)) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 132506252353743) (lf 141303419363561)) (node (node (lf 819742003734659206) (lf 15301640227) (lf 819742003734659206) (lf 819742003734659206)) (lf 1396149973036711974) (lf 68725987057755) (lf 139104127525053)) (node (node (lf 105014032031887) (lf 15436636262) (lf 105014032031887) (lf 105014032031887)) (lf 69823216672799) (lf 9371950412022486253726) (lf 3424553))) (node (node (node (lf 2617434119) (lf 3457381) (lf 2617434119) (lf 2617434119)) (lf 26940786663433) (lf 5436448837) (lf 1941739)) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 6107619411) (lf 1007715)) (node (node (lf 10404369013426366930962) (lf 13087604776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 105181121531399715324264476) (lf 141304358969585)) (node (node (lf 6509830175) (lf 15772319828) (lf 6509830175) (lf 6509830175)) (lf 1441185969645944864) (lf 1013431976714698912) (lf 3506485))) (node (node (node (lf 1140924421) (lf 3441009) (lf 1140924421) (lf 1140924421)) (lf 8560081976655523119240) (lf 1695823) (lf 139104396091565)) (node (node (lf 46732801122309) (lf 10603487262) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849681) (lf 6376054867) (lf 7852433461)) (node (node (lf 85837127663781805736280084) (lf 117659824472116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094074909) (lf 139103053652125) (lf 3293443)) (node (node (lf 1335331) (lf 15033262176) (lf 1335331) (lf 1335331)) (lf 13758931077) (lf 129757943210148) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 16108052592) (lf 125905424130181) (lf 125905424130181)) (lf 8486466157489704943750) (lf 62129454227497)) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 30238650327059) (lf 12080930868) (lf 30238650327059) (lf 30238650327059)) (lf 11363716796102272647188) (lf 991329) (lf 8523833435)) (node (node (lf 52229017165847) (lf 136351656640566) (lf 52229017165847) (lf 52229017165847)) (lf 4228341815) (lf 123710025162911) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3244383) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 136904835899561)) (node (node (lf 114908697043081) (lf 13087408144) (lf 114908697043081) (lf 114908697043081)) (lf 3154436111) (lf 16174948557) (lf 141303419314353)) (node (node (lf 188437) (lf 1925283) (lf 188437) (lf 188437)) (lf 11437260579116744491030) (lf 53332555767837) (lf 139104060407996)) (node (node (lf 8191075032088930599054) (lf 16107724912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200551866527) (lf 6510338081) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (lf 10920940888539839889416) (lf 7315497029) (lf 62129722662989)) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (lf 3288719377) (lf 1744981) (lf 811059)) (node (node (lf 120407060603027) (lf 125355600674856) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 139103053766869) (lf 141304224751841)) (node (node (lf 2214830097) (lf 139652204838996) (lf 2214830097) (lf 2214830097)) (lf 565315) (lf 1153045214430625952) (lf 3424567))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 5436465167) (lf 9298240007368015970476)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (lf 132503030800529) (lf 5839052823) (lf 2039991)) (node (node (lf 121506840682651) (lf 12080472116) (lf 121506840682651) (lf 121506840682651)) (lf 8389107741) (lf 69825498701911) (lf 3416479)) (node (node (lf 811043) (lf 138553498501216) (lf 811043) (lf 811043)) (lf 125908377247941) (lf 1892455) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 16913358972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15637995657) (lf 15638257893)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 62127843418129) (lf 62129856946281)) (node (node (lf 84023517546408279781031942) (lf 1335363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 6241869907) (lf 14020088513050675347548)) (node (node (lf 86441664369572614550765582) (lf 14228676692) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228309023) (lf 140202699612375) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 1925325) (lf 16175145129)) (node (node (lf 7674638247921714299016) (lf 125353990062096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468943) (lf 16175079633) (lf 8892402629997261095088)) (node (node (lf 270357) (lf 16644333688) (lf 270357) (lf 270357)) (lf 101717107974313) (lf 51132995575837) (lf 1720444884832075870)) (node (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1144019321196298414) (lf 141302345490641) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 15906513101) (lf 68726792429645)) (node (node (lf 1946329093) (lf 123155772080156) (lf 1946329093) (lf 1946329093)) (lf 7583703085) (lf 102762974726246480931749908) (lf 8121131109)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 139103322218709) (lf 1157564759124410592)) (node (node (lf 794657) (lf 14362173526) (lf 794657) (lf 794657)) (lf 1614019) (lf 59930162274341) (lf 3277117))) (node (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (lf 1925293) (lf 7449862223) (lf 62129856897103)) (node (node (lf 810733704834072708) (lf 117658348077086) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691421747) (lf 12617996332616565440534) (lf 1892567)) (node (node (lf 121508719730843) (lf 138550545711156) (lf 121508719730843) (lf 121508719730843)) (lf 68723570745373) (lf 69825364451415) (lf 3383707)) (node (node (lf 29140078370853) (lf 15772450916) (lf 29140078370853) (lf 29140078370853)) (lf 56630687948871) (lf 13208337187768711561254) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3178841) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 127557309087940) (lf 132506789404841)) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 12396716465226540220432) (lf 13577312605488510992432)) (node (node (lf 100615985488007) (lf 14362001443) (lf 100615985488007) (lf 100615985488007)) (lf 101167217803412) (lf 14832853147) (lf 114852565098911132447113276)) (node (node (lf 88521357582479) (lf 15033983072) (lf 88521357582479) (lf 88521357582479)) (lf 8523341855) (lf 122609976598687) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (lf 8486322024707295297670) (lf 1794243) (lf 893035)) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (lf 11879702671) (lf 8855446076609906966672) (lf 1007733)) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (lf 101717040857256) (lf 105180088500219139439820828) (lf 14093884496544365527102)) (node (node (lf 2214846493) (lf 123159530176596) (lf 2214846493) (lf 2214846493)) (lf 4228358177) (lf 123709890896033) (lf 3375413))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716705222793) (lf 15906611405) (lf 110016824868412175078228012)) (node (node (lf 5704425477) (lf 131951865233436) (lf 5704425477) (lf 5704425477)) (lf 7583703057) (lf 14295793812) (lf 8389566549)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 139103322218653) (lf 3187075)) (node (node (lf 123705863954577) (lf 138552827412566) (lf 123705863954577) (lf 123705863954577)) (lf 55531042021381) (lf 107598678076771388835266596) (lf 3408193))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (lf 1532067) (lf 14966989007) (lf 69826438291535)) (node (node (lf 3691175955) (lf 15771877406) (lf 3691175955) (lf 3691175955)) (lf 3691405331) (lf 8120885333) (lf 206716307144808)) (node (node (lf 121506572181645) (lf 116560447045686) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021021) (lf 69825364353055) (lf 3293463)) (node (node (lf 55528088969221) (lf 139653278580836) (lf 55528088969221) (lf 55528088969221)) (lf 12027736546106338197510) (lf 1908841) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6fc514c3970789 0x1cbc2b288e09457 0xc62516c35706ce 0x84607782110702) (w 0x28be077820b0631 0xe9c518c7090e75 0xa6414d81829467 0x28de364873a946b)) (q (w 0x164c0da805b0919 0x9ec15e82c102ba 0x210e44588429473 0x3841864a3b90ca) (w 0x205a51ec2f70dce 0x225c3e54a3f912e 0x290e2ba8a329483 0x1ce2522c88b1111))) (q (q (w 0x26c05b4a478cea 0x55a524c443011a 0xca2525c16b0192 0x1f4c526c73b0d96) (w 0x206c3b887731136 0x162422147719032 0xbdc1944a4f8b26 0x2252529c11314a3)) (q (w 0x295e4438a55912e 0x1c242be871b0e76 0xc8412d831c94b3 0x162c20084fa94b7) (w 0x72c06d813c94bb 0x29861f584de94bf 0x29144324a6381ea 0x299e34e871714cb)))) (q (q (q (w 0xd9c534c0d90619 0x2702361c6d10d86 0x29ae4e489cd0cc2 0x21da536c5d10be5) (w 0x1e3a537c895112e 0x1f7a3c7c7c310fa 0x18cc5104a719116 0x1ffa539c7070dd2)) (q (w 0x225c41b4a75910a 0x21bc3694a77912a 0xe0c396486f8eee 0x1bac4f64a798e8a) (w 0x21f43e14a7b93ca 0x29f630386a28f87 0x1c1a53fca410f7d 0x222c4084a818c72))) (q (q (w 0x2a0e31885e49023 0x1f0241dc83d1075 0x2a1e1e08a8594e2 0xf8c26d4a898612) (w 0x8344fb82829517 0x13ea546c1f10412 0xe6439d4a8f8812 0x2a4e19e8a809523)) (q (w 0x1f7254ac5570b89 0x1d143964a97912e 0x2a6e30189e29533 0x221a54ec4b70849) (w 0x29043ee4a9f912e 0x2a8e1e483271543 0x1b143f087c30621 0x1c1a544ca890782))))) (q (q (q (q (w 0xabc1934aa58c66 0xf8c27142b38566 0x2aa63e58326954f 0xc3a555c4b70b9d) (w 0x192c3974aad85ee 0xbe439b83aa955f 0x1b141844ab18d96 0x1bb44f043098622)) (q (w 0x218a559c6e90623 0x2ade4258ab5912e 0x19843984ab98d46 0x1da63b4877e9577) (w 0x1a923b9c7730f21 0x20cc402477f9476 0x1e46137842f0f6a 0x6255ec0ed0639))) (q (q (w 0xd5c3964abf8812 0x9bc3b687b69583 0x1f0444588788f6f 0x2b1602e82689587) (w 0x1cb2563c6cf0bb9 0x29dc5194ac9870a 0x159426e4a778b62 0x2b3614882829597)) (q (w 0x62567c88b0f81 0x1cc24d9c9371366 0x2b4e2b38ad18cca 0x2b56409883d0f8d) (w 0x225256bc2330669 0x2b6e1e48ad9952e 0x2afa409c83d1025 0x16ec3964abf87b2)))) (q (q (q (w 0x2b7e43e887a95bb 0x2b8e37f8ae18fc2 0x16145474ae58792 0x2ba62c784fa95cf) (w 0x1cea575c8971095 0x19843594aed8e1e 0x2bc62ad85c495df 0x2a623dac7b504dd)) (q (w 0x2ad444a4a998aae 0x9aa55ac739112b 0x2b22579c6250472 0x12143494af58abe) (w 0x2be622d86b295ef 0x120c28e84590885 0x148a57dc5cd0b9e 0x2b645234afd829e))) (q (q (w 0xca43b787cc95ff 0x1b6c55682f70f82 0x23a44798018955b 0x2c0655083c491e7) (w 0xc343e1c7c31119 0x14cc1ba871b1607 0x2232582c6e101b2 0x1f0c38d4b0790fa)) (q (w 0x1c6a585c3091613 0x158c5534b0d8a66 0xb2c0dc83ca961f 0x7460e885b09623) (w 0xc9a589ca41110d 0x1f741e24b158732 0xe645808326962f 0x29c653888889633)))))) (q (q (q (q (q (w 0x21f43f04b1b878a 0x116c3374b1d8f4e 0x13dc3ba881c963f 0xfa42f54b218faa) (w 0x2c963ba88929647 0x2c9e2178a7510b9 0xf2240cc87d1031 0x1c62594c1c7073e)) (q (w 0x1f3a592c7d5164a 0xc9c3e7c89b10fa 0x21d43b14b2b8e76 0x2cbe00387b1165b) (w 0x17942f5829d0cdd 0x2cce1c182829663 0x2cca3d3c87d0f4d 0x2cb44004b3386fa))) (q (q (w 0x1c6a596c42f000e 0xdbc59ac76f1112 0x2ce617b830a966f 0x176a59dc8890e31) (w 0x1ddc5544b3d8d8e 0x2a8e1cc8aa28eef 0x2aa60a685530a45 0xc9a59fc3990791)) (q (w 0xbdc1934b418d9e 0xdfc1c382829687 0x6bc1a983b6870f 0x1db43b54353836a) (w 0xa5c3568b1e8ed7 0x8342f3826d0bd6 0x20f440d476d867a 0x2c7e074831c9037)))) (q (q (q (w 0x183c5a2c1fd0499 0x2d263848716968f 0x1c6a5a5c3991685 0xda451e4b4d910e) (w 0x2614326898c969f 0x2d4e32689da96a3 0xf125aacb1b0e35 0x2d661868b57950a)) (q (w 0x19c435d82970d65 0x29c438c4b5b8d66 0xda437083cb16bb 0x2d8616d825096bf) (w 0xda45b1c6550e31 0x2cee3b78b3a96cb 0x1e225b3c6990e31 0x29405d47898eea))) (q (q (w 0x2dae06d88ca96d3 0x1d8e3b28763000d 0x21823b2c14b0361 0x2db61b6835d0f6e) (w 0xf225b7c44f0e2d 0x1dd43d54b718596 0x1f563ba87d48f57 0x1dd43e44b73864e)) (q (w 0x2cbe597826e8f93 0x9ba109c2130635 0x1b1c2ec47b18f62 0x2006400842e96eb) (w 0x2dde1c0837b0505 0x20e4434c86b10d1 0x2de60a685229073 0xb6c5a3459b8b36))))) (q (q (q (q (w 0x2dee42187a4968f 0x1f9c352877510d9 0x2df614c831c8eeb 0x2dfe37380e1061d) (w 0xcb25b5c0e116d5 0x1b2c39d4b81820a 0x1a5c2cb151707 0x2e023aec75f0eba)) (q (w 0x21ac3d4475f874e 0x7a40f68b7e8f53 0x2e261b783c4970f 0xcb23c2c87d0f09) (w 0x41c4774b8b872e 0x205e54b8816971b 0x33c54bc52509b9 0x2e461f885ea971f))) (q (q (w 0x2c641cc86c516a9 0xda438c4b938e12 0x5240c24b958dc2 0x2e6604480b8972f) (w 0xc345cdc6cb0e35 0x1dbc3e08889173b 0x1f0617680b88edf 0x3ac444c1490199)) (q (w 0x2e86365830c973f 0x1b8444887c71739 0x2e9644b87a29747 0x1d3435d4ba78f96) (w 0x2eae0a681849753 0xc2a5d6c0c9035d 0xe7c39d4b5796ae 0x2ec63268716975f)))) (q (q (q (w 0x20b62178a751059 0x1a7a53ac2d90795 0x2a425d9c737112a 0x14044b34bb58e12) (w 0x29fc1864bb792ca 0xf24550832c9773 0x2ef628089cc9777 0x2c0c38c4bbf93be)) (q (w 0x2f0628089ce9607 0x179a5e1c58f0b8d 0x138a5e2c5eb08b6 0x15644724bc787b6) (w 0x2f2e3d5824c9793 0x2f361b781cb0795 0x1f2e3e588971081 0x176a44bc57d175d))) (q (q (w 0x2ad434f4baf8d9e 0x2f3e06380f8956b 0x2ea14bc2970e55 0x19d439b4bd1813a) (w 0x2f5625c842097a7 0x2f5e0a181450f21 0x226a5ecc8950d45 0x2c1c4224bdb90fa)) (q (w 0x212a5efc71917bb 0x19342fa8719153e 0xc6a54fc6dd0ba2 0x1e425f0c2750432) (w 0x17ca5f1c67f0d02 0x219a5f2c69f156e 0x17d4427869f10fa 0x1c2433a8a9e97cf))))))) (q (q (q (q (q (q (w 0x19d43268be6953f 0x1b4427b4be98ba2 0x1cfc365832e97d7 0x21f4435889b0fa2) (w 0x1a7a197c84f10a2 0x1b1c2f94bed9476 0x2fc625685ce97df 0xcbc2fa4bf38ab6)) (q (w 0x211643e884497eb 0x7e438f8bdd0bb5 0x283a5fbc6dd0cb2 0x2f6c4274bf98c66) (w 0x25c452788ec97b7 0x21ac4284a4f92c6 0x2fee25385cc90a3 0x2fda5fec58f0b99))) (q (q (w 0x162c2e64bf786ee 0x15742e74bff894e 0x16142a685c89803 0x212e5d2884a9807) (w 0x5040488093165d 0x6f40c981970286 0x24e32687188123 0x211a0decad509ad)) (q (w 0x186c383484790d6 0x2c1c43d4ad58ea6 0x2c1e1fa85f690f7 0x17725d2c14b06a9) (w 0xb418c4c0587b6 0x52c0c24c078056 0x302e330872a9813 0x30364e486751385)))) (q (q (q (w 0x1a92566c2bd1599 0x1aea607c71714ca 0x232608c629096e 0x1dac0034c1388c6) (w 0x30561138a068ed7 0x13ea60bc58509f5 0x2740da4c198b1a 0x29661cf8a589837)) (q (w 0xc7a60ec27b0715 0x123c2e64c1f842a 0x308e56c873c9843 0x17d2612c675078e) (w 0x2df418f4c278ba2 0x227c40d84f696fb 0x87c1c683349853 0x30b633a869e9857))) (q (q (w 0x62a3f3c7e90fcd 0x1c2438d4c2f8066 0x30ce04f848c9863 0xc7c26f83e90431) (w 0x12dc30e8424986b 0x4ac0078128986f 0x4ae43e884e8253 0x1722427c55709b9)) (q (w 0x11f4213487d8ad6 0x1e5e3f487969873 0x30da61dc7090e71 0x1c2444b4c3d8816) (w 0x26441b788cc987f 0x28241b788da9883 0x30fc1cf8ada9887 0x311e2be8a30988b))))) (q (q (q (q (w 0x7c4019829b0431 0x1a4e32486929893 0x1a3a207c3d9081d 0xf5c1f9468f8c92) (w 0x8fe0f9823e87e7 0x1a4211ec1f30479 0x191c33646918c92 0x19be323866e8cdb)) (q (w 0x862338c6470ce1 0x7c410b421983e2 0x86e0f8821a842f 0x2bda10ec1f10439) (w 0x7c45664af78c92 0x312e3a98aa4959b 0x197232fc63f0cbd 0x18fc32d465d8c7e))) (q (q (w 0x8be0f5822e8cb7 0xc02118c1eb0461 0xf4c266430183da 0xff61e883fc899b) (w 0x8121ffc3d107fd 0x1904342420583d2 0xf861e783e08d0b 0x1a0a343c6410d0d)) (q (w 0x7a410346838c82 0x2bce0398af2840f 0x2bea14bc383052d 0x9fc5f04afb87ae) (w 0x2fa63008be897c3 0x2f8a54fc601153d 0xafc51c4be38c82 0x28e60098a48857f)))) (q (q (q (w 0x1a524c2f71561 0x1d8400347678ece 0x1d863d6826e800f 0x9ba3d6c7af04dd) (w 0x1ee415c426f8f66 0xc063de83008573 0x10ba3d7c7fd085d 0x200c21747b38ffe)) (q (w 0x1ef6402842e8f73 0x1332217c807085d 0x203c26647fd901a 0x146e411851a899b) (w 0x1b4a3ffc8710da5 0x222c28d46d390e6 0x1ffe44587fe8a37 0xae23bec86b0ef9))) (q (q (w 0x20f43c342b990d6 0x1e5641e87948f0f 0x1fca3c9c7e90f25 0x220c3b047e99106) (w 0x1ebe44187ae8ec3 0x1a3f9c885104d 0x22143d64007910a 0x1ece44287b28f5b)) (q (w 0x1e6a3bdc8750ef5 0x21d43d0479b90ea 0x1fb643a87ec8f43 0xc023fbc8750fed) (w 0x217c137430190ea 0x1ee642f87b884df 0x1fba3c6c8330f19 0x20cc3fc47ef9066)))))) (q (q (q (q (q (w 0x200e419880a8ff3 0x20c2402c8331055 0x20cc3b348079066 0x1ef641987bc8ecf) (w 0x62405c9ab0031 0xf5c00c44398872 0x203648a801887af 0x621e6c3cd0031)) (q (w 0x10cc00c43d987b2 0x10fe21f80188867 0x62407c9470031 0x265c00c48239346) (w 0x20ae4db8018904f 0x62418c9bb0031 0x266c00c4833935e 0x217e4be8018907b))) (q (q (w 0x62435c9a70031 0x258c00c4871933e 0x21d6457801890e7 0x110a00cc8d10031) (w 0x24642214017802e 0x3600684429107 0x220a009c0130885 0x24bc4054443925e)) (q (w 0x79e0f3880c9017 0x203a1e6c9170799 0x24a4411480d9216 0x208e48e8826901f) (w 0x20c2413c93b1055 0x24cc419482b927e 0x20ce490883c9063 0x21aa41ec91310bd)))) (q (q (q (w 0x2494438485f925a 0x21c6487887290d7 0x62439c8a710e9 0x3c15f4019918e) (w 0x1db6317876c857f 0xf2a43ac0091471 0x2a841e0488395c6 0xc2a442c39714a6)) (q (w 0x2b92445c1fd158e 0xda447148a7873e 0xbe459748af86ce 0xc340fd88d185f6) (w 0xfa421349158612 0x86248cc4b70c52 0x251e18f8b7d005a 0x1b9456788431115))) (q (q (w 0x4c00b89b29117 0x1f7a4b1ca13001a 0xd9c29c83cb0ede 0xc2a4bec0e50dce) (w 0x22343e48845175e 0x183c32687191126 0x24a4cbc6e103fa 0x1f5419440938dba)) (q (w 0x161c2c880129337 0x19b4150872c933f 0x269e1d38a529347 0xbdc37f8ac30619) (w 0x26be57083c49357 0x1bfa4dbc3671105 0x26ee1cf89af935e 0x28e625b86370849))))) (q (q (q (q (w 0x2ac636c86d71381 0x18fc144844f0f21 0x25b2561c5db0bba 0x264a563c9730cea) (w 0x2b92570c39f072e 0x2b8c5154ae585be 0x313e105831e989b 0x31464c2860d1319)) (q (w 0x314e301860d1409 0x31561b4836f1195 0x27f24d1c9a30e51 0x171262bc6d50dae) (w 0x1b6c4b54c59894e 0x116c4d14c5b8dae 0x155c62ec72909b6 0x22161b3888498bf))) (q (q (w 0xe5c17b8bb914a5 0x1f1442385da98c3 0x183c4cb830b0d8e 0x1b2c32681fd0dca) (w 0x19cc39c4997932e 0x319601b831a98c7 0x1fac1f04be197c2 0x17643d781ff0fd7)) (q (w 0x14b429884910bb6 0x1c8435286c70e16 0x210c52288690126 0x183c1e587df0fc6) (w 0x319e16d864d0dba 0x29142ed86c70e2d 0x2cb2634c6dd1086 0x19b2596c4c50986)))) (q (q (q (w 0x75c6334c6b853a 0xc6c22f8c6a98db 0x2cba635c72b0e5a 0xc72637c2230452) (w 0x3fc3b14be197c2 0x19d411385f498e3 0x15b45764c738ba2 0x124424a842e95db)) (q (w 0x31de074882298eb 0x309a63cc64f0d39 0x4145264c7b844e 0xb6c1e54c7d874e) (w 0x320628789ca98ff 0x320e31f86410d3d 0x32160f581e90499 0x21b2554c5991551))) (q (q (w 0x46c0664c878f12 0x3a4645c1491913 0x1a4032876a991b 0x193c33d842e991f) (w 0xca2648c6a50d46 0x1edc3b582fd01fe 0x7fc0fc82250442 0xca2649c25304a2)) (q (w 0x325e07f8c9585fe 0x323e64b8c8f1925 0x324e309860f13f5 0xca22cbc59712c5) (w 0x1841294c998da2 0x9bc3eb4c9b83ea 0x142c640437986f2 0x327662483208faf)))))))) (q (q (q (q (q (q (q (w 0x323c5768c751921 0x327e14882189923 0x17da22ec45d0119 0x328e2e88ca1844e) (w 0x329607680f50799 0x323e3ea87ab191d 0x1594653c0f309b9 0x32ae2b08a8a9953)) (q (w 0x32b62cf859912c5 0x2892068c0d10ecd 0x281a657c6f30732 0x32ce6398cb18dee) (w 0x31d4576889b0256 0x24d46498caf191e 0x28944fd89b11422 0x21546594c8f8de6))) (q (q (w 0x28944fd8c93191e 0x2ae46394c8f8de6 0x324c6478cb10cea 0x2ae63798a2513f6) (w 0x1744647c6750be5 0xfd42038a07195f 0x32d637d898e9967 0x2ae628789dd1572)) (q (w 0xcaa65bc6cb064d 0x4c4154cb9844a 0x2f265dca1b001a 0x2f265ec08700ee) (w 0x2240594cbf894a 0x176c4934cc1812e 0x31c2661c1e903de 0x4944154c718212)))) (q (q (q (w 0x33160828328824b 0x240a663c121151d 0x1e5c0c94cc98aea 0x2932666c8a11997) (w 0x20dc3ea8a4d94aa 0xb6c55c483f907e 0x333e32685d89573 0xf3c1ea89a1136a)) (q (w 0x334e384809299a3 0x1c6a66ac6450e2d 0x33661b18cd78e1a 0x4f2664ccc91449) (w 0x1bcc5124cdb80c2 0x46c09089b299bb 0x338633a8cb099bf 0x14cc4e58ca711c1))) (q (q (w 0x1ce2671c5250a5a 0x1cf2672c2a90556 0x1972673c2a90556 0x33a631f87af10ae) (w 0x1fc2675c2890cb9 0xf3c01283e10ed6 0x190e32185da99db 0xcb2677c6cf0bed)) (q (w 0x3352678c2a9054e 0x7a41274cd58c7e 0xd7466b4cf383d6 0x12602485f699af) (w 0x33d615582a7184d 0x12267bc84710fd 0x1a2435d4049808e 0x33e62e885d88d13))))) (q (q (q (q (w 0x18fc67587b710b5 0x1914320873699f7 0xe4c388873a99fb 0x190e31f864299ff) (w 0x1c62680c3930789 0xec1eb4d0396ea 0xd741c883c49a0b 0x3426011824e9a0f)) (q (w 0x3400b8013101d 0x7fc03482529a17 0x343e07a88269a1b 0x13ea682c1f11a09) (w 0x1cea688c3f50ad6 0xe6c1e44d138ae6 0x345e38887389a2b 0x15a268cc1050655))) (q (q (w 0x21fa68dc4df08b2 0x12ac05c4d1d90a2 0x4844074d1f813e 0x348e00b83d89a43) (w 0x196e3de88590cb5 0x200242cc8610d05 0xd746804d258fee 0xb3416987b49a03)) (q (w 0x3400988329a4f 0xeaa694c9d9002e 0x29c468043ab8fb6 0x2c7412847db99ae) (w 0x8841ca8b1d8792 0x1af425d88be99af 0x30d2695c2cb05b2 0x30d653180ed16fa)))) (q (q (q (w 0x13ec37981211991 0xd0c61a89b30812 0x298c49b856b0df6 0x281c2ff8c7a9993) (w 0x1ae469586730c3a 0x16c4165864b091e 0x4ac41d83c90e2e 0x226c44f87e7148a)) (q (w 0xe6454888a11132 0x1bcc51287570e12 0x338c66486fb131e 0x1c5436e850b1396) (w 0x27744fd82410b52 0x338e2878ab9143a 0xf22695c7e70789 0x2f6c39e4c239846))) (q (q (w 0x23c3ca81969a5b 0x4143af80bb0fa6 0x7961cc890303ca 0x337e66f8cad09f5) (w 0x10940f2861d1829 0xb6445f84bb00e2 0x290452641e58596 0x7941e487dd149b)) (q (w 0x102466f8903020a 0xd0c1cc8c351366 0x298c6548cab131e 0x142c4e58cc90df6) (w 0x338c51186f3144a 0x277449b82410b52 0x79655c850f143a 0x93a55cc84b04a1)))))) (q (q (q (q (q (w 0x174411385dd16f6 0x332652a873a982b 0x1c5c671cbdd0bb1 0x111e36e8657088e) (w 0x181463d84730bed 0x13ea697c2270ba2 0x1092698c0fb07ea 0x19cc39f4d33880e)) (q (w 0x128c25789629a6b 0x1d7c3e78a429a6f 0x2c1e5758b069a73 0x2d20f2c1d703c9) (w 0x27c255856903b6 0x2c6c61844ab8876 0x2ea269dc3991637 0x341269ec6730596))) (q (q (w 0x1f5442a4d3f8026 0x14cc1b78b549a83 0x2d765ae83c496ab 0x335a6a1c7cf192d) (w 0x15b44004cd7859a 0x1ddc3d1456d8ae6 0x286c00b8cba8eef 0x273c2d088f49977)) (q (w 0x2e1652a8b849a8b 0x228439e4d479482 0x352e52a8a309a93 0x17441138ab90bed) (w 0x1e1c09e4ab98c0a 0xc6a6a7c7d31a9b 0x3d400c4d5183e2 0x10246914d5381e6)))) (q (q (q (w 0xdbc6364d238802 0x355617380b898db 0x11bc24f88030f69 0x16c417e86570cb2) (w 0xca40cb8cd50e2e 0x1f543cb8a451076 0x8844508899113e 0x1c2469c8a3303d6)) (q (w 0xe9c08285750dba 0x5c009883088df 0x2db4343449f941e 0x89c1108c670922) (w 0x330c64186a50d3e 0x210c434832d19a2 0x1f743ef87e31482 0x183c16d864d0792))) (q (q (w 0x29041944b6d8dba 0x3b41ec4cd58fba 0x1a9441c85b09a73 0x12c41f384269073) (w 0x356638587169aaf 0x10926adca710795 0x357e2048d5d80e2 0x29326a9c0ed1aa5)) (q (w 0x1dc6ab4a4d8732 0x1c425d84249aaf 0x1094017841e9ac3 0x35961f9841e9ac7) (w 0xcb26b3c2271775 0x3b426f4d699482 0x3196632831c9ad7 0x2eea6b6c04f0841))))) (q (q (q (q (w 0x12c42104d6f872e 0x2db21f3c07707ce 0xf226b8c105072e 0xcb257fc70915fe) (w 0x1bb40f24d739a82 0x309c121869e9aeb 0x1cda6bbc8690bb6 0x1a2c5ad4d798e12)) (q (w 0x19942b087289af7 0xb9c04e80b89afb 0x3cc5bb831c9aff 0x360e09587e09b03) (w 0x7946c2c6ef1301 0x75c6b84d879aea 0x1e44110824a9ae3 0x3272125c6570baa))) (q (q (w 0x154469484ab0302 0x23dc21383e309ba 0x1ac459846f0976 0x1a5412085a900c2) (w 0x2d5446a80f3152e 0x1c241cc89d30dba 0x142c4de86e913c2 0x35d40eb8d8713be)) (q (w 0x327405c44ab83ca 0x158c2a88d29013e 0x12ec47b81db194e 0xb2c16c88b308de) (w 0x235407986950482 0x142c4de870916aa 0x361c1cc8b1b06ae 0x75c4ef89d30dba)))) (q (q (q (w 0x34343b1446f9aea 0x335c3d88b1d044a 0x92c1e487e10f4e 0x325c5768d130e2e) (w 0x290452a8a450f4e 0xf243ee87df0fc2 0x12ac58d836d08de 0x23540798a970fb6)) (q (w 0x2784384839916aa 0x266448f81e50dd2 0x1b746c381d713ae 0x142c4de89d313be) (w 0x5d405a424b9aea 0x168c252809f0366 0x329c2b185511a52 0x22cc5b681db071a))) (q (q (w 0x26f4030806b026a 0x75c63688d50a16 0x35c447b899913ae 0x274c6c389df0e66) (w 0x89c343446f9aea 0x1eac43482510d3e 0x1c5c2488893111e 0xf842ec44ab981e)) (q (w 0x10a43d588431a1a 0x1a942c1886d10ca 0x1b1c3858c751072 0x1fc441a88610956) (w 0x35c42378cd70f6e 0x2a5c36e891f0e66 0xdb463688d501e6 0x26644eb8c6706ba))))))) (q (q (q (q (q (q (w 0x274c30782db0c9a 0x361c4ef850b137a 0xf22237cd7503ae 0x1c241cc871714e2) (w 0x3cc54b846f13c2 0xb6c3268c6d11aa 0x361c0eb89d71332 0x26f44e989df0dba)) (q (w 0x92a237cd750a16 0x79423789db0c66 0xc4c26e424b9aea 0xc82237c7070e5a) (w 0x121410c841f09b2 0x1af45d486670e4e 0x128c3a68a6308de 0x1f7409a8d688957))) (q (q (w 0x12ac16583c9163a 0x153c30282271a52 0x11bc1cc8cab13aa 0x1ba44de89e10dd6) (w 0x75c4e982410a16 0x92c3a68d871aea 0x1ba40f2424b83ca 0x1e9c4348c9088df)) (q (w 0x1f843f18a4114aa 0x27841cc83c90fba 0x276c30782db08de 0x275c4cc891f0496) (w 0x361c6ba81d713a6 0x31cc6c183c88497 0xb6c37489e10732 0x18cc31089db13aa)))) (q (q (q (w 0x75c6c3824b0bfe 0x7966ba89d303ca 0x1a42125c10511ed 0xb3c68a446f8902) (w 0x160e67a83c88957 0x168e08283970651 0x65a343c04b07f9 0xc9a3edc105072e)) (q (w 0xcaa41ac3950456 0x1d9c6388839845a 0x17ca430c7b50f62 0x2e254bc46d08d2) (w 0xf2a014c0bb0052 0xa3410242d585aa 0x2e2e0828b8a96db 0x1732607c3e90431))) (q (q (w 0x31b62c98c678942 0x2eca648c7ff1131 0xeea5d9c6750e12 0x2321dcc3b904f6) (w 0xa54018846102fe 0x103a018c0b50176 0x1c2455a43bb8906 0x16d456e44618c9a)) (q (w 0x2b763a88728956b 0x1ca264ec55709c5 0xec10c4cd78cc2 0x345632b871e9a27) (w 0xda43268ce30e41 0x192c2ec4ce38dca 0x8ee11d83349ad3 0x1c826b8c6750e79))))) (q (q (q (q (w 0xfac6074d7597ba 0xc7c5be8218981f 0x174436e8cce9b0f 0x362644a869c999f) (w 0x8f26c5c3e909b5 0x12dc35e4d8d8576 0x5860b081929b1f 0x84a6c8cbdb0e71)) (q (w 0x3bc60f42138702 0x174430085da9b27 0x12846b68a5c9b2b 0x152426c85550026) (w 0x12dc2e64d6d8812 0x7ac0f683269b2f 0x366e52088769b33 0x26e26cec3eb09b5))) (q (q (w 0xda44cb4d9f8732 0x36860e58d3a932f 0x22843cb83a70325 0x13726d1ca430aea) (w 0x1d246cf4da5994a 0x14044ca4d9f8b92 0x36a61cb83c89b4f 0xf326d5c77109ed)) (q (w 0x147c6ce84dd0192 0x36be282899c9b5b 0xf0c5b3cb670e71 0x21bc3ef8899110e) (w 0xf4c17b83690ffe 0x36c61cc870907aa 0x44c61f857d1851 0x2652614c3d307a2)))) (q (q (q (w 0x1bb44cc85011b5a 0x36ce25b85c49b5b 0x136c064803901ed 0x36de28f84dd1b6b) (w 0x36e607883eb09c5 0x36dc28f814f079a 0x36de1b388ce829f 0x36ca6ddccf70bb1)) (q (w 0x147c2908dbd8ea2 0x36ee6dd86fe9b7f 0xf541e786d70c1a 0x370e25c85c69b83) (w 0x77c6e14dc583c2 0x1d4425e85ca9b8f 0x372e28689949b93 0x2c5a6e6c64d1b81))) (q (q (w 0x26e4384839910de 0x171c2e281b90e96 0xda417b83d507a6 0x53a6e7c4b7162f) (w 0x147c28689951b4a 0x6d20a7cdad1362 0x332c40e40a18142 0xda44378b4c9997)) (q (w 0x2d361ea83d305ee 0x36962c584a10b8d 0xf4c1e88ccb09ed 0x1a2c2c887409997) (w 0x5c00683cc9b5b 0x137a6e9c4a71ba3 0x155c4ca4dd587d2 0x1b5436c89b51baf)))))) (q (q (q (q (q (w 0x376e52e89989bb3 0x17726eec0e50619 0x21e437f4ddf99ee 0x32826f0c7090ffe) (w 0x374a6f1c3d507a2 0x37544ca4dd38966 0x164c0504de58a1a 0x143453189948143)) (q (w 0x13742aa80169bcf 0x1bdc4d24de994ba 0x15943974deb8c06 0x35966b18d649bdb) (w 0x37be6c784b70cca 0x37c606480f10799 0x59c2928db51bc9 0x265418687c70ee6))) (q (q (w 0xc0c17b850d01b2 0xdbc0e586d5027e 0x379c07c4db5919e 0x37946f9c0c9194a) (w 0xf326dacdb512c2 0x37c46f24df581de 0x36d66da850d132a 0x1c246fbc6f31371)) (q (w 0x37ac37f88790ffe 0xf541e9896105ee 0x268436a85071332 0x379c6dac97b1b6a) (w 0x37a44ca4de7936a 0x141c4cc89a90a1a 0x143c4ce4de98196 0x379c1e68de91bd7)))) (q (q (q (w 0x37d46f94de7829e 0x26d46da8de70192 0x1bfc35f87389b6b 0x2bac4288877113a) (w 0x269430386750be6 0xf4428389990dee 0x266c40e4de787aa 0x37a628389989337)) (q (w 0x26526efcddf0dfd 0x143c4ce850d109e 0x36726f9cdb50192 0x14344ca8df58aae) (w 0x37ac6f983cd1b6a 0x37ce37689989b6b 0x37d41e64df98a0a 0x44c2b88cca9bf7))) (q (q (w 0x37ec6fc899c8ae3 0x37f631089a49bf7 0x26525e5cbcb1091 0x26c46fd8dff8a16) (w 0x163c2e44e019b6a 0x7742af85011332 0x1d3c1a8815d02b6 0x1d3c2af872c82bb)) (q (w 0x376a702c15d1c07 0x3463681990a02 0x38140ac872d0ab6 0x38044ce874f02ba) (w 0x53c4d48dfb132a 0x5761e68db51362 0x17326edc74f15e9 0x1f244244dfb8952))))) (q (q (q (q (w 0x37ee2c98dfa9c03 0x59e186878f02cd 0x1e3e43787bf0619 0x135a702c2f71989) (w 0x6f41864e078a4a 0xf3c1e986e701ca 0x26544278dae837b 0x32437689990a02)) (q (w 0x5766da89b102ba 0x1b841ba80d902cd 0x116426f416785ee 0x346e68d84dc9c13) (w 0x346a704ce0909b9 0x7340b38961194a 0x26d4467899d0a66 0x1ba44dc4d1b827e))) (q (q (w 0xf346f88a609c17 0x25ec0a7815d1a36 0x7d41658266879b 0x15c46f94df1843e) (w 0x52447881c3072e 0x4fc4bd8d1b079a 0x5746da89b1029e 0xf364ce8dff133a)) (q (w 0xf222b8ccd50789 0x26a46e94d1b85b2 0x206c44f8bb49ba7 0x14946e98b169bff) (w 0x1b846d88b4d135a 0x2c845294e0d8e12 0x23c44cc83970226 0xf4c1e885950b1a)))) (q (q (q (w 0x32445da4e0f8ad6 0x15ac70789b90e12 0x1b8417b83d507a6 0x291c5ed85f29c23) (w 0x384e1ea83d10cea 0x258270ac6eb1349 0x22745da4e179c22 0xcf470b4e1990a2)) (q (w 0x15ac70c8de3128a 0x38543a986330e0e 0x2e4c1138e149c2f 0x258419e894506de) (w 0x5bc29288cf02ce 0x4fc2e685c50372 0x385c62581678ea6 0x15f46654e179ba6))) (q (q (w 0xe6439c4ccb874e 0x17cc428889d1c33 0xf4437589a50cea 0x386e4da870907aa) (w 0x17aa610c1b91841 0x26b270ec21507da 0x53c1e68e171c36 0x36d44d8815d136a)) (q (w 0x43427b4e1792f6 0x381270dc3d307a2 0x386c6f94e1f874e 0x59a6ffc56b1bfe) (w 0x182470a4dd39ba6 0xcf46e98945135a 0x5744da8e171bfe 0x26c44bd83cd029e))))))))) (q (q (q (q (q (q (q (q (w 0x32946ea4dd39b6a 0x140430089951342 0x1bac4d68999134a 0x374c38387530dda) (w 0x26c41e68e170bfe 0x38344b04dd39b6a 0x53c4bd8dff1ba6 0x5744da8db51362)) (q (w 0x156426e414f879a 0x3644ca88cf02bb 0x382a1e6c0cf01c2 0x53e6da89b1029e) (w 0x19b26dac1df0b99 0x103427d4dd388b6 0x4c706c1211bff 0x3c2af855b02b2))) (q (q (w 0x38863048e129c2f 0x64c711c7950fa5 0x389608285a3072e 0x1a72713c6610bcd) (w 0x36c251dc5d91476 0x7742e44db18dc2 0x38ae1cc83289c53 0xc4c4274e2d85ee)) (q (w 0x38be2ab87070e5a 0x148423f86e90b4d 0x26e22d3c5c90b9e 0x169c0dc86e91996) (w 0x23c4089899d027e 0x30a44dc45a79332 0x4c25085cd133e 0x157c2ae816f136a)))) (q (q (q (w 0x26a42d3851f02b2 0x2664478899d001e 0x26e461489b482df 0x23c40b787490e9e) (w 0x26820b7c99d1332 0x251430080730eda 0xe644b08e211c26 0x26d44d687091b62)) (q (w 0x1d243a787531372 0x15ac6d545a79352 0x12dc625810d02ce 0x2a4c4a28e21135a) (w 0xe6438483d307a2 0x26b42928dce82cf 0x1b847088db1169a 0x59e384816712c2))) (q (q (w 0x1db642a87d51629 0x19d471085fb0d96 0xe6411383d507a2 0x140471789949997) (w 0x332c4d686331b57 0x17126e7ca93128a 0x6742808dd79bae 0x1cc51c842715f6)) (q (w 0x53c4d484b7067e 0x38462ab8d8a833b 0x140430089951342 0xca43e888510be6) (w 0x6744d68675021a 0xbdc1ea83d10732 0x26d43838dcf12c2 0x26742d3816f02ce))))) (q (q (q (q (w 0x1bb44cc86eb134a 0x25120b3c97b029e 0x18e44d6816f9996 0x1bac4d281670c66) (w 0x17920b3ce0b12f6 0x37e40b3419d87d2 0xbdc370830c82cf 0x373e067830c8b4f)) (q (w 0x13726fcc3670619 0x143c4d84e318a3e 0x102c2114e3382ce 0x59c28389b09c6b) (w 0x14842c781589c6f 0x38e428f8e169c73 0x37044d04e17801e 0x192c00989ad0cd2))) (q (q (w 0x1cb4397840d0ea2 0x56c090835109f6 0x385c0078e3902b2 0x379c4d64dc19352) (w 0x1bcc4dc8dbf0732 0x34742f94dbf9b82 0x181c33a8dc18dfe 0x258437b86db134a)) (q (w 0x26b428689951952 0xf443a287511372 0x379e4cc899d07aa 0x157c2e4816d0e59) (w 0x38dc4cc8dbf1bce 0x59c4d88e33133a 0x2a426dfc97b029e 0x38943ca86cb113e)))) (q (q (q (w 0x4140e083970326 0x163c2c688f11372 0x25ec09f8dbf0ad6 0x38dc4cc8e33133a) (w 0x64c71183289b7f 0x291c35f86fe9c2f 0x72c1e24e238732 0x233a71bc36f1c4b)) (q (w 0x12dc1b785c702d6 0x373430189ad1376 0x362c47889a10382 0x14344ca8e31198e) (w 0x1bcc37b89b9134a 0x148428f85071332 0x147e4d889b50daa 0x25841b48b011c09))) (q (q (w 0xe5c0e08559194e 0x331a0acc8f102b2 0x26540ac8e398b1e 0x141c4cc800f0a1a) (w 0x38ee25b89ac82b3 0x147c4d881591369 0x59c719899d1b7e 0xc320a7c97b029e)) (q (w 0x12b42e3415985ee 0x147e0e083c482cf 0xfa42714dbf872e 0x14346c589949c67) (w 0x38fe43b86fe9c7b 0x25146f18e4195d6 0x2b9c0094de3934a 0x16342e24ae794ba)))))) (q (q (q (q (q (w 0x28e42ff8de29c87 0x2b9c0278425186e 0x136c65283e30812 0x26544cc84b709ba) (w 0x25ec4d4850d0a0e 0x2b9e71e89a10dae 0x37464d480131ba1 0x141c6f1c6f71331)) (q (w 0x1c2459b4e45934a 0x1bcc37f89b910f2 0x15644da88cf1bd2 0x37642928dcb0aae) (w 0x37663018e44966f 0x2b9e57389a1166e 0x107c0298ca51bc9 0x18a425b891907d2))) (q (q (w 0x612573cae71b96 0x35b426d4b3786ae 0x37944d48ca51bd2 0x3296286899507d2) (w 0x148a6b6c5930b8d 0x32bc4d24de58b0a 0x2bac37986f71372 0x141c37f899910ee)) (q (w 0x268430686d707a2 0x2b9e57389ad194a 0x32962c2858b1ba1 0xc32722c3990785) (w 0x10046f44e47959e 0xfa46ec89a09c93 0x15246e88e49083e 0x37826ecc5ff0aaa)))) (q (q (q (w 0x37a26f0c3d507a6 0x37646f089b90de6 0x1b6c17b8557136a 0x2d363848b4c9bb3) (w 0x372a0dec3750379 0x12846e84dd99bb2 0x392622a854b1bd3 0x233c250854d1ba1)) (q (w 0x26d422a8525037a 0x15246f441bd9c92 0x376422a81bd132a 0x379c4da41bd85ee) (w 0x3dc4d086031bc2 0x13746ce8e3d018e 0x1bdc37989a51372 0x1714283899914ba))) (q (q (w 0x128436d82f70b52 0x269a6ecc961037a 0x26644d3c1131642 0x16442c588f11372) (w 0xf446ec856b0b26 0x28ca590c96107a6 0xf541e987091922 0x28cc65589b49467)) (q (w 0x161447889b91ba2 0x141c4cc858f0b1a 0x258436d82f70ad6 0x28ce4bd8ae71642) (w 0x3742229c45309b5 0x12cc58b4dd98a46 0x2c5e36d8dcd135a 0x374458b8e3d1341))))) (q (q (q (q (w 0x6f45908a330a46 0x53c4bd8ae712c2 0x26d46558dd8962f 0x53c5908a33162e) (w 0x25ec5738961037a 0x36c44d641bd9b96 0x1d3c3a989b9136a 0x4344cd4a338e92)) (q (w 0xe646f982f71c36 0x6f44d88e0f1372 0x369a4cdc56b12f6 0x2a2c4ca4ae78aaa) (w 0x2b9e6f98ae70a02 0x2d8a58bc08b030d 0x7742e34b2186da 0x2b9c4d84b638aba))) (q (q (w 0x14046f94ae7837a 0x323c4d24da7932a 0x17fc37486eb1372 0x6f44d883d507a2) (w 0x4347164c8f95d6 0x251419e89611b97 0x269433a85fb044e 0x1bb437589b91332)) (q (w 0x17ee1ea83d10dd2 0x29045758c8f0e0e 0x323e0de89b112f6 0x37360de86eb1361) (w 0x1ffc3ea884d0bf5 0xf4c37087090da6 0x375a1eac2f707aa 0x1bb44cc85011336)))) (q (q (q (w 0xf544da81bd1362 0x6f44d8897b0e0e 0x258419e816e8bf7 0x26c438385fb1baf) (w 0x25ec6e689a5037a 0x17ee0de89b11c16 0x26c26dac5951b69 0x36da6e6c1bd1c16)) (q (w 0x1714668830d0abe 0x26844cd86e5079a 0x323c42087bf0c5e 0x17ec2ff81bd1362) (w 0x37340b7897b05ee 0x6f44d88dd712f6 0x25120b7cdcd12f6 0x37340b78ccb1502))) (q (q (w 0x37f40de89b112f6 0x5be0de89b10bf6 0xf364dc89a711e1 0xf4c1e885870b12) (w 0x16441e645fb8ad6 0xf442fd8dd10b26 0x32944cc856b07a6 0xcb41cc8e0a879b)) (q (w 0x43470d881d0faa 0x258419e8945044e 0x15ac6528999079a 0xdbc0ee88ce879b) (w 0x26d46148b9311e2 0x1bb44dc89991b56 0x251411386330dd2 0x2d321e9c1b9067a))))))) (q (q (q (q (q (q (w 0x1ba44da89b90dc2 0x26c46d385250aae 0xf4c4bd8961037a 0xf342e285cd0a4a) (w 0x5bc4d686eb134a 0x25ec0de89b115ce 0x26c40b789ad1896 0xa84337416f837a)) (q (w 0x8342f3831b079b 0x18044a289a1067a 0x26b47098e210bfe 0x38541e9c9b50e12) (w 0x28cc4dc89610732 0x5bc3a4874f0ea6 0x6f44d8897b15ce 0x12dc66589ac82df))) (q (q (w 0x1ba437589b9134a 0x5bc0de89b112f6 0xcf42fd8960903b 0x148c2a589b48bf7) (w 0x2a044b08dd107aa 0x53c4bd8a930942 0x26e440e894502de 0x38ec0de89b10dd2)) (q (w 0xf4c4b0414f82de 0x16f42e18a331b3e 0x25ec0a7874f0ea6 0x269437489b902de) (w 0x53e0de89b10dd6 0x16dc6e885fb1501 0x1bb44cc814f08fe 0x26c44bd881d128a)))) (q (q (q (w 0x5bc256816f037a 0x1a8a0b7cdaf029f 0xda439041bd85b6 0xf561b4830a87a7) (w 0x108a2fdc7d51a91 0x5bc6f9481d84b6 0x233e04580bc82df 0x992478c3851575)) (q (w 0x159426d497b843e 0x26c40a78dea9337 0xfa420f414f82de 0x1004251862902df) (w 0x28ce2018424934f 0x109a573c1d30789 0x1d4455d4b4d896e 0x30a62ab84da9577))) (q (q (w 0x1692647ccf70dfd 0xda41e24ca5886a 0x334603b84209997 0x107c6b1845b07e5) (w 0x10c42538d7a9a93 0x5c4114d7b8e96 0x367e4e38013001a 0x103a348c2c10d21)) (q (w 0x107c213848500a6 0xe426c83f29b4f 0x17dc158822e9b57 0xcec5404daf8be6) (w 0x30ce2528c329b6f 0x1cba6e6c6c50651 0x3b40664dd1870e 0x2eb60638bac9baf))))) (q (q (q (q (w 0x4a6ecc54b1bc9 0x127a6f3c4a1095a 0xc3224fca0f001a 0xdd458648d191a2) (w 0x15545454b0d8e12 0x45465c82069517 0x1ed43d887670f36 0x247c2d087409973)) (q (w 0x239c1c6810d0ce6 0x36641958c27127a 0x29045758b151716 0x24ac16d8c850f46) (w 0x17fc31986211262 0xf52473c1ed03d6 0xf5637081e903da 0x1afc3ee8a55112d))) (q (q (w 0x366616d8c84912f 0x248a6f4c501123d 0x2dec6614deb8a0a 0xb6c36e864d190a) (w 0x188c30a8909124e 0x18cc49846158bfe 0x330e07a8c4e96f7 0x26ba6f9c507123d)) (q (w 0x246a6fec36f037e 0x1bec6f94e0b8a1a 0x24d26f9c6ef126a 0x6fc1e24e0f8a0e) (w 0x385625d84269c27 0x248a70dc0ed03cd 0x2e9c58a4e218a1e 0x36663098d989c77)))) (q (q (q (w 0x7ac58a86f31279 0x290471f4e3d83da 0x17d433a8b7a9c93 0x392e2ff81ef03d6) (w 0x24c449e8e3b1b31 0x7b40f587510e8a 0x24ac37b891e9b33 0x290443b8e230a0e)) (q (w 0x7b458a87d51142 0x2c8c7054e3b83d6 0x17fc3068927041a 0x24f46cc89091c76) (w 0x1d443a289351262 0x36666f989110e9e 0x38f4195810d123d 0x30f2705c1ed03d6))) (q (q (w 0x24ac49881e700e6 0x180c30680ed1212 0x298c493884f0c22 0x143448d85571b16) (w 0x30a436b8c0483cf 0x155c0f38d8b124e 0x1f34421850d1236 0x24440f781e91c16)) (q (w 0x1ba449e41e79be6 0x246c3768de8980b 0x79c49a8d991c5e 0x18b447389269bd3) (w 0x37a40f389351b32 0xcaa473cdf31222 0x18e44844d99821a 0x79c49a8de911ce)))))) (q (q (q (q (q (w 0x247a473cdeb03cf 0x239e4738de98dda 0x2dee64282db16f5 0x24f2642c2410685) (w 0x79c7104e0b962a 0x2c520f3c8e7126a 0x247a473c1ed03d6 0xd5c3974e218de6)) (q (w 0x1ff63dc87fc9c5f 0x24c2696cd2d0be9 0x1ce230ac61b0c2a 0x1ba4705461b8f9e) (w 0x37cc48881ed03d6 0x24ac7258c049c17 0x1bac49546158c2a 0x1c1c3a989310cea))) (q (q (w 0x24f438483990e72 0x214445086150dd2 0x244470587d10faa 0x18560f389391be6) (w 0x7b436f84c10ffd 0xc546ea44c183de 0x382e30289271646 0x33cc1fa80611539)) (q (w 0x291c4988e0b0bee 0x130448d86eb1256 0x24e40f787090732 0x1f3419e890903ce) (w 0x22843e888510f52 0x247c086832b0faa 0x37cc48886150dda 0x7be60281ed03d6)))) (q (q (q (w 0x1ea40f785ff16f5 0x2424086832b0fa2 0x7b40f58615067a 0x1bb448f8df31222) (w 0x7be376891f1bd6 0x24f471084c19c1e 0x244444087d511ce 0x1cc70d46159be6)) (q (w 0x24c449389191baa 0x182c30386031212 0x246c53186f71256 0x1bfc287850d1246) (w 0x79c49c86d50c2a 0x130448f81ef126a 0x243456783d483cf 0xf5448641ef83ce))) (q (q (w 0x1bbc49a43d583ce 0x366448844c18a0e 0x1f340f681eb0982 0x184c37f41ef83de) (w 0x185622b85e48983 0x239e23182a30cd9 0xf6c1fa848f083d 0x1efc5208b4a9213)) (q (w 0x24f41ab80cf0612 0x1ba439684dd1222 0x7ac3a785570dde 0x246c0f3890d03d2) (w 0x7be0f789390a02 0x37aa493c0cf178d 0x159439641ef83de 0x24c623f85ce9257))))) (q (q (q (q (w 0x151254ec39f0789 0x7bc7074b7b8892 0x363c58885ce83df 0x30160f78de89623) (w 0x1a4a488c6fb1221 0x33ce35a86bd0902 0x366633284b30d79 0x2e1c067884f1235)) (q (w 0x1b6c0f481ed061e 0x79c4868c05126a 0x24f40f78e2083cf 0x243630386fe83d3) (w 0x244248dcbdb17a5 0x7b40f58a41162a 0x248a0f5c1ef123e 0xf5449c850f03ce))) (q (q (w 0x7ac60289350f7e 0x12e465e41e783d2 0x11646d541e983c2 0x7b63018c2683d7) (w 0x31ca0f7c45508a5 0x180465743d58c12 0x22160df888488a7 0x1f6a488c0151869)) (q (w 0x71425547db8382 0x247e21e8d7a8957 0xafa491c6e11619 0x1d1462f42bf8876) (w 0x24e61cc8d46926b 0x111a49ec1d316a9 0x181c71144478892 0x26de36d89b6961b)))) (q (q (q (w 0x30525aac6dd1a05 0x1d446f74b878c0a 0x30563028c7a980b 0x37824d5c6db1355) (w 0x18444f94c358daa 0x1ec45f4c5f8c16 0x1cc4d94c7392b2 0x1b942ee4c7b92b2)) (q (w 0x342657c5d103fa 0x23c2068c1e701ae 0x5c69f48f18abe 0x2b262b28ac89a07) (w 0x2cba473c8e70315 0xaa41a380c10092 0xcac126830f0616 0x1f543d587c91686))) (q (q (w 0x2cbe0f3822705ee 0x2cbc12682870615 0x89c17b87ab0f92 0xad43bb824c965f) (w 0x3054113860519ea 0x12406087668eef 0xc3c2ee832b004a 0x1e8c56788431482)) (q (w 0x53c17b86e50f4a 0x18140fe85d10646 0xc3a012c1e7044e 0xbdc3e48b2f003a) (w 0x1b4a597c323029e 0x1d9c1f0870b098a 0x84227869919d6 0x21242ee85db1586)))))))) (q (q (q (q (q (q (q (w 0x93c1268043165e 0x1d843f78857004a 0xc8c0a786e50f6a 0x89c30285f71a5e) (w 0x7f417b87770ba2 0x960f38c150c82 0x132e38984cb0da5 0x1c341f08b2d0da5)) (q (w 0x113c4008ce90fda 0x130c3f5477783ce 0x1c4c26586d30eba 0x1a6414480250eee) (w 0x21242ee85db089e 0xc8c0a786e5165e 0x93460a86411a5e 0x18142fb824f0086))) (q (q (w 0x130e0f385d1044e 0x93a265c203061d 0x1af2369c22900ca 0x1cc2389c66705da) (w 0x12e42e7477788b6 0xc3c70085dc8fdb 0x2d042fa48578dca 0x2cb615582a91587)) (q (w 0x342a237c2c108dd 0xe0c3984b2f93ee 0x193c2ec4b418cce 0x33ae07a8d3899d3) (w 0x342e08882ff0655 0x365259ecb3d0125 0x24c42e44d399aea 0x34fe2af872e9263)))) (q (q (q (w 0x351e15382b10d45 0xf0a16ac1d505a9 0xe6417b8cd599aa 0x13c02984fa9aeb) (w 0x36ae53786fe9af7 0x1e425eccbd90e79 0x17742ed844f0ca2 0x44c1964de183ce)) (q (w 0xfac6684de9874e 0x1c3c2bb873699a3 0x37be0ef81ae9bd7 0x79c2bb857b0f21) (w 0x224c3f383c29be7 0x12d4254800c9c17 0x268c33587289c1f 0x2460f380909c37))) (q (q (w 0x2f8a5ebc1e717ad 0x79c48a4be383ce 0x31be0f38c6e922b 0x1a3aec1e70eb9) (w 0x79c3b5400783ce 0x1d8e0f387628ed7 0x1ed23b3c1e70ecd 0x79c3db47b583ce)) (q (w 0x1ec60f387b08f6f 0x1eb23b0c1e70ec1 0x79c13747ad83ce 0x1e460f3879084df) (w 0xde2693c1e71a4d 0x79c676437983ce 0x33ee0f38cfa99db 0x2182638c1e718e1))))) (q (q (q (q (w 0x79c468486183ce 0x79e0f38cb891a3 0x252a28fc39f0a3d 0x1bb44ac4cb98a0a) (w 0x1bbc37589869c43 0x19ec33f8a049c47 0x2e0c0e38b589c77 0xe7c2ba873b0d7e)) (q (w 0x261430189869c7b 0x39363dc88289c97 0x2b2c4704b7b96f6 0x143c5118e4f9396) (w 0x15d451880e101b2 0x394671e80cf073e 0x23322d2c51d0b49 0x1bbc4bf4e538dde))) (q (q (w 0x395e7298acb1cab 0x395c72cc6ed13bd 0x38406c85051c0a 0x1ed272bc0cf073e) (w 0x1d345404e5b8ece 0x1f745208e569cbb 0x15d451881c7078a 0x38f67288e3d073e)) (q (w 0x2282728c0e116b1 0xe7c71e8d2b9a56 0xa4435b41c7838e 0x18046964e3d853a) (w 0x1de272bc5d10cea 0x1e723bcc06d0eba 0x8ba72fc2070ece 0x1cf2730c7b10f42)))) (q (q (q (w 0x1bac5054e638af6 0x4c4354e658dd2 0x399e4f48017001a 0x2bac19586cf0be9) (w 0x347668e8c149cd3 0xc3a3bbc4590eed 0x195c3c84e6b83fa 0x39be06c88d29cdb)) (q (w 0x14fe3d788250a7d 0xc2c18680231cbd 0x1cdc235869c904b 0x21a443b8a550cf6) (w 0x9ec1c44e5f90fe 0xcdc18d4e7184e2 0x1a0e15586829ce7 0x2b3c29c80e51739))) (q (q (w 0x2a845154b9d948a 0x39de1cb83291ceb 0x377637383671bb9 0x138c73cc02b0841) (w 0x1e9c44d4e7b87d6 0x18241138739049a 0xca273ec7090cea 0x94273fc2f7021a)) (q (w 0x89c5a14e81974e 0x2e061138b809d07 0x672742c709148d 0x19d4230419d8c8e) (w 0x1cae323872a88c3 0x28c4743c57917c5 0x155c3944e898e72 0x3a3632a87909d17)))))) (q (q (q (q (q (w 0x286a747c62d0e0d 0x89c1284e918dd2 0xe8414780249d27 0x2b3c17b8e830616) (w 0x176c3d18aeb1482 0x17440fe87a51086 0x2f2c2ed47a58c0a 0x1e963d2824c9797)) (q (w 0x10dc28386f71a51 0x237221bc441087a 0x1ffa21eca171bda 0x2b7c37f44c98992) (w 0x109425c82f49bdb 0x1bac21b8a129d2b 0x16c02c8352886f 0x6dc0ed815a9d2f))) (q (q (w 0x3c02d80591d2e 0x9f414083b70882 0xe406483d880b7 0x11060e088a682b7) (w 0x9f44fb8a8d0bcd 0x2e12140c6470502 0x2a3644088770faa 0x2e161cf81c10791)) (q (w 0xa3c54b88350f21 0x1b2c363870f0896 0x291c61686a31a2e 0x26a431e86070cea) (w 0x290421b8a030596 0x18f61cc8a5515d6 0x283c17781d51175 0x3a5e72283c90c7a)))) (q (q (q (w 0x22043f382cb0732 0x10f274cc87f10d2 0x191c1ab836706d2 0xa2c14785da887b) (w 0x3a763798a1a9d37 0x22ea74fc2cb1c8a 0xc6a750c1d500f6 0x95c750888306ae)) (q (w 0x33aa750c2cb04be 0x3a8e21184df0812 0x262c752c3991d39 0x220c1e483571ce6) (w 0x1bfc44087e70596 0x3a9e2ac8ca69ce7 0x7d473981cb11ba 0x210c75183db0bba))) (q (q (w 0x271c4f486ff10f2 0x141c286850f13b2 0x180c75085d1125e 0xa0436b84371406) (w 0x3a8628389d89ce7 0x180c0cec19d13ed 0x3aa637d898a9d47 0x1bfc44087e71d3e)) (q (w 0x10dc501843d1d46 0x3a8473989710db6 0x39cc28689c69ce7 0x39cc3748a129ce7) (w 0x3a8e54283c29d3f 0x285c230c60108c1 0x27a43a9874f141e 0x1bb41cc89d90a0a))))) (q (q (q (q (w 0xa0438386ef1316 0x39cc50982cb067a 0x10dc5018e9f1436 0x271c21e8d748503) (w 0x10f61658501021a 0x10f4755c6ed13b1 0x3a7c50d86ef1316 0xa044b88e731426)) (q (w 0x141425e89e88503 0x1bb438189d90d66 0x1e9221ec6470c92 0x181411381fd0dca) (w 0xbcc21e82f08f4b 0x276221ec27d04ee 0x1d4c37689e90a0a 0x9dc179843d0e0e))) (q (q (w 0xbec637443d84fa 0xa0421e4c6f85f2 0x39ce1b48308887b 0x1f541138cef1629) (w 0x33be43b8aeb1102 0x11cc1fe876b0ff5 0x10400f82ff09ea 0x33bc126832d0e72)) (q (w 0xe645da8e93162a 0x1eac3ea8709044e 0x1bfc43b8a551102 0x285c754860b0daa) (w 0xbc425e86b30ea2 0x9dc17986490c8e 0x10f450989e904fa 0x10dc501828112aa)))) (q (q (q (w 0x284c75089a90596 0x140c4ec4041887a 0x13d6020843d1426 0x1b6436b819d138d) (w 0xf241cc8ea8833b 0x1bfc44087e703ae 0x182c16584f5033a 0x10dc501828112aa)) (q (w 0x106020843d1426 0x192425e874b0d65 0x143c4f4419d8c8e 0x10450d819d087b) (w 0x9dc14082f105e6 0x12ec359419d84fa 0x286c0ce8a130e8e 0xa0417882f30082))) (q (q (w 0x191c13e864904ee 0x6760eb83c88083 0x284a140c6d70dfd 0x136439742f18a1e) (w 0x8143cd87b089eb 0x1c2c29487168a07 0x1fee3798ea08e8f 0x3a7e179869517f1)) (q (w 0x9dc3fd8a130c72 0x3a7a3fdc04104fa 0x18e4020827d04ee 0x18dc5074e9f8082) (w 0x280c1658c230cea 0x286c1cc8041086e 0x163c4f481d70ff6 0x3a6443b4ead8ad6))))))) (q (q (q (q (q (q (w 0x1fec50d8e9f1426 0x33ac02d82f49d33 0x271c4fb831f0c56 0x1b6436b84fb12e2) (w 0x3ab474c86ff0db6 0x9f4497827704b2 0xc8c3fd80410bfe 0x27da02dce9f1426)) (q (w 0x33bc37f86290dae 0x280c02085ff07ea 0x284c3fd8a1b086e 0x9dc17989551d3e) (w 0x96602d84fb04fa 0x1bfc36286bf1655 0x96413bc56b151a 0x17fc02d8955044e))) (q (q (w 0xe6421b8a030082 0x3a7c50987fb1436 0x3a4c09d83c880b7 0x1f4452087a90fba) (w 0x285a12cc227065a 0x1b544f489c71bea 0x9f637f850f0a1a 0x21fc3f388691d2d)) (q (w 0x255413e888110ee 0x46c090880b04b2 0x17fc165805b01f6 0xe6421b8a030082) (w 0x3a7c50987fb1436 0x15ac1138a8c80b7 0x1ac417785cd12aa 0x27a450788bb0d5e)))) (q (q (q (w 0x2ca431e81b9038a 0x1f9c4348e450792 0xb2c440887710fe 0xe6421b8a030082) (w 0x3a7c50987fb1436 0x283c315895484b3 0x295458a8b0d044e 0x6fc1e487dd1482)) (q (w 0x271c4fb8ca911ba 0x1b6436b8a1712e2 0x1bfc36286d50db6 0x1042ff82cb04b2) (w 0x286c1cc84371406 0x96674f8a130ff6 0x23fc02d82610685 0x3a7c020832304b2))) (q (q (w 0x141c50940419d52 0x1044ec8e9f00b7 0x96633c87908083 0x309a130c6470bcd) (w 0x3aaa13ecb451096 0x280c33a873d0ade 0x10435a8a0f0dd6 0x3aaa179c6470c92)) (q (w 0x27a42ab89c70a02 0xf143ee8a5505e6 0x191c394872b06ae 0x286c377898b0732) (w 0x2372179ca170dd2 0x75c0e589e90abe 0x191c50b872905e6 0x10de5808e7e85e7))))) (q (q (q (q (w 0x3aaa31ec3991d21 0x18f40eb86b1886e 0xcf44b883691316 0x1ac2395c6ef05e6) (w 0x25c41b4898b0c7a 0x1ac637782f3067a 0xc344e380cf02b9 0x1b844c582f7147a)) (q (w 0x27a419e897106d2 0x1ac40e588dd0e56 0x3aaa358c6ef05e6 0x1ac43df8a411cfe) (w 0x262c31e833d12e2 0x7d413046b18dde 0x286c5f48e7d13ee 0xb6c50182270dd2))) (q (q (w 0x18f435889550dd6 0x10435a8a0f05e6 0x1bbc4c586470c92 0x18f6384871885e7) (w 0x27a2179c2f30e0d 0x3aac179874f0a0a 0x1ad60fa82648d63 0xc3419480c11049)) (q (w 0x24c11682f71d06 0x1b841b48b4b1642 0x22843e487d50e12 0xe647428899148a) (w 0x255435a85da8183 0x1934300846105b6 0x210c02086dd0ba2 0x1ad63848a471132)))) (q (q (q (w 0x25c44aa820d04c1 0x1ad4060822713ee 0x22843ea832d043e 0x27a43a98a0f148e) (w 0x27641cc810d0a0a 0x1bbc3768a031316 0x1ba450d87090dd6 0x1ac450b82f31352)) (q (w 0x35da130c2f30e06 0x22344478aeb108a 0x291a179c5d1110e 0x2274049869f077a) (w 0x2bac4288a4510c6 0x1c2433a864d109a 0x98431c89548d63 0x1cae5fc82608d6b))) (q (q (w 0x1fee328864f0f21 0x31ac3f383570785 0x11844b88855142e 0x262c1cc87a507aa) (w 0x1bac38086ef1406 0x1cac16d869504c2 0x27dc3748a1b0d6a 0x98438282610c5a)) (q (w 0x7f4372830a84c3 0x1c1670580928d6b 0x1cae7428ad90785 0x4144ec8ae911fd) (w 0x21823d2c0fb021a 0x7d42f6480b81a6 0x17745b685d8904b 0x237617e83269097)))))) (q (q (q (q (q (w 0x24be2b9867f0e6d 0x10f24b8c5591785 0x18dc35b89a9896e 0x284c02086470c92) (w 0x9841784a8d84c2 0x2ba608c8b9e85e3 0x33bc19683f50f49 0x1bec4c582270732)) (q (w 0x22043ea850713b2 0x17fc30e86ff1406 0x12dc3a586b71436 0x2a344aa82f113d2) (w 0x283c02086470c92 0xbc61308a130daa 0x1ae413089a91425 0x191c32482f10f4b))) (q (q (w 0x10f2178ca0f0082 0x9845098a0f0ea2 0x19243d282f1142e 0x10650780410c8e) (w 0x1d8a178c3931a2d 0x1a9221ec7b1044a 0xb6c1e1464985b6 0x1c2c28a87168f4b)) (q (w 0x16e130805a92ab 0xf0a4d4cea51d51 0xd5c36b860d15c6 0x155c6c5872f13ee) (w 0x284c323850d138e 0x27644d4804104c2 0x283e50b89e900b6 0x147c0dc8bc311fd)))) (q (q (q (w 0x1bfc44087e7078a 0x27dc1ab86d70c1a 0x155c6c584b90e5e 0x22ec4d4850d138e) (w 0x286c020864705be 0x191e1308a130de6 0x276245dc2870f21 0x27a4507805b0c8e)) (q (w 0x1c245e9405b942e 0x1b546d58a308c8f 0x26a66d5864691ff 0x271e1b682d70785) (w 0x181c4ecc6f71405 0x1ec24f4c2611426 0x332a036c06d0ef6 0x143c02d477b83ae))) (q (q (w 0x1e7a02dc2611426 0x112435249f78f5a 0x1c5c224869c9407 0x21a443c8a450ca6) (w 0x3a845094a0f90fe 0x3a144ec4a1784c2 0x10437d898b1d4a 0x1bfc43b8a5500b6)) (q (w 0x984509805b0daa 0x16e50b8e9d142e 0x1ed2118c9f70461 0x3a824c5c39d0726) (w 0x284c020805b13d2 0x2fbc523404184c2 0x98636385f480b7 0x2d0a4ecc67517a6))))) (q (q (q (q (w 0x17d24f4c3c30486 0x1d9a15ac2ad056a 0x14b438d49f7844a 0x11dc23586a29427) (w 0x285e0ea8ae488d7 0x150a50dc75115e9 0x173a2a1c7b91052 0x196438c47b983be)) (q (w 0x23c63a888f09053 0xc22546c70d0e31 0xc22571c1fd06ce 0x20a2580c3650402) (w 0x90c613482986da 0x187425b841e9653 0x198431486bc9657 0x2db61ae8a8c968b))) (q (q (w 0x1a7200ec01d1a11 0xc225cfc46908e6 0x10ba5fcc1f706ca 0x1cf439d84730e1e) (w 0x332e33e873c98d7 0x2002684c09700bd 0x1ec26bbc5350a52 0x280a1cdc3910736)) (q (w 0x11ac28a854308a2 0x37d603082509407 0x39f60fb83710611 0x3a464b4875112e5) (w 0x85a088c1111929 0x1041414c958cd6 0x21d602088748507 0xe1a57dc04115f5)))) (q (q (q (w 0x1045bb43878082 0x2cc60208b3096ef 0x2b325adc04116b5 0x1045994acd8082) (w 0x36020800c9667 0x5a009c0410025 0x1044cf40178082 0x36060208d80933f)) (q (w 0x379a691c0411a45 0x1046e84de78082 0x383e0208e0e9ba3 0x21c2020c0411a05) (w 0x47c19a4d03801a 0x3a5e1ca87b49d27 0x1ca425b84ad0cd9 0x29e63a28a790b8a))) (q (q (w 0x3a6600680171079 0x3474ec017104d 0x3a7e25684a11bce 0x3a8625684a11975) (w 0x3400b801310bd 0x5c0098d029d4b 0x3400b880c9a07 0x3aae2e885da9d53)) (q (w 0xc2a1dac3b50505 0x4c74e4ead8d96 0xd943da4e9d801a 0xdbc4644eaf86b2) (w 0x3ab6756871a9d63 0x1772451c1d51145 0x18dc6c74eb38ba2 0x3ade3a285c89d6b)))))))))) (q (q (q (q (w 0x3ae617282eb0505 0x22a275dc63704ce 0xeb41414ebd9b86 0x4c00c4ebf8762) (w 0xf1a760c00d002e 0x1c2c28d4cf599ea 0x12dc31b86ba8a37 0xd94100830a9d87)) (q (w 0x3b1e16883c29d8b 0x3a62754c0131d51 0x30241414e998026 0x8dc7494c09870e) (w 0x3b2e33e87389d93 0x87256bc3b115ad 0x99c65e80bd0536 0x1ce434183c29d9b))) (q (q (w 0x1ec25c8ecc8d07 0x3afc3b282829d9b 0x3b3e67283c28ecb 0x2b32768c67d0d3d) (w 0xa2c10343ad875a 0x26ca145c30f061a 0x2382566c11f0232 0x299404940db81b6)) (q (w 0x3b4e2a6896294cb 0x3b5625484b512c5 0x1d4476bc4bd0b9d 0x3b6e2c989629db3) (w 0x330276ec68d0d71 0x19d45f74cc180de 0x198431585e697df 0x18d43a987069dbf)))) (q (q (q (w 0x2dd65ba8bb09dc3 0x3b42771c7e710d9 0x1f341944ee599ca 0x3ba6142869e9dcf) (w 0x25ee16581f512f5 0x1c4417e8c911a2d 0x3bae36587389923 0x1f5452a8eed8652)) (q (w 0x33061748cc09ddf 0xf362f383e50799 0x312c18d8ef18bd6 0x17d2779c20d0c72) (w 0x3a3277ac6790456 0x1d3c5404e8d8ca6 0x3be632c8df29def 0x3bee2a6855d002d))) (q (w 0x3bf6352846d0d3d 0x38a277fc7d51b99 0x15747694f018abe 0x161c2c889629da7) (w 0x152c2ad8d029e07 0x1e0b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,10920940888539839766533),(18,886396201694690895436865437737),(20,7674638256168252850309),(24,66800826099900788803485832),(32,981897982156251301),(36,13208337187768711176199),(45,7748766872050630666602952947974206),(54,2150079032935904588249800676261892),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(80,68009715161149554038136982),(96,38388006967746290856157237),(104,1823994134915096582),(109,1116978477548609557),(136,1396163717401862163),(146,76774722469722402436710526),(148,117659959279767),(149,3449191),(167,1491011),(172,11363716799950899027988),(173,7342691439533838475398),(174,123709353599124),(176,5801001907481576369783034735730710),(179,1013431976714674336),(183,1044961021927227590),(206,175928370511920),(222,13577312605488242360361),(227,572010483016966175),(232,106389051217826614903808017),(242,1026920227353051177),(243,28317776298909169624835092882556359134184931999748),(244,1013406683718885509),(245,125359158239381),(246,13208413752811003355174),(247,14295900365),(258,10773132750418941878276),(259,10773348923201055662084),(264,828761848849604741),(265,1031425481885720733),(267,810742502202318980),(268,1026915284316102788),(269,1026919682362613892),(270,1026919682631049348),(279,10846928735012546469894),(280,262474118076930293647676858374),(285,7010591510958125006983),(286,1035923583082487942),(287,1035927981531652230),(293,963857187447693335),(300,18777597050402363529304283675741339692),(304,13208422760010325221414),(311,1806001728584532012),(315,67402300461503032393654310),(318,272378244514577812723161440294),(320,206716307046501),(321,102266259734690),(325,6247705149970195509013553187291140),(331,1153060604975915181),(345,1396146124410445839),(346,13208337187768711503919),(348,128452426897000134244352014),(351,557135889458790364289495687303),(362,175925887344657),(376,210015244632123),(377,7727885295236613814003110897295401),(384,14646976032994075500562),(388,1387141674136010772),(392,139654687866966),(407,888879335660382870523494055958),(425,628940642055360348704992313486),(444,307041168527758110209454997532),(451,1139514621251829917),(461,1783483730783207455),(469,120897230824728158263427102),(470,860288146021327007),(474,9408699767386824523935),(476,139650796011678),(477,1035950524204638342),(486,76171182117838039444594852),(489,14020088509751603462197),(490,108203546837467422882455593),(491,887298196832829572),(492,896305396087570564),(496,1459212463857246212),(499,112713230590085),(505,1026937276964839556),(510,1468220762757849094),(511,1468229558850871302),(519,1035945575865442438),(535,15053020595190753755202),(537,923326993851793540),(539,3210012724991399206944),(540,932334193106534532),(542,17613609726801645310645872814238875652),(543,986377388634980484),(544,4686017994055792066591),(545,119860593524899),(547,37783433336941040001228877),(553,13208440776058035019846),(558,887303695062114436),(560,38388006967746293205024816),(565,13577312602189103489072),(567,1144046262788169905),(591,1080983771162443888),(597,175925014814737),(608,1693419988130340905),(609,59488956659663841706005026728650768388),(612,126035018222850515277332499),(613,93091568209844249846513669),(614,15052948535398095282194),(634,9335115467920302899349),(641,262460819671553603842240454660),(653,126035128804232467466305562),(655,175930383761439),(671,2150173130585465956269840052797468),(673,2515281263158786803703400460992540),(694,119688342092277903713206338),(696,2287666511357552099350),(705,886461786031288140784453672992),(715,77078171589914098054824056),(717,1148538865956675741),(721,170427993702431),(722,9371954918371362455710),(723,11363757332347545362452),(765,1400689310483333182),(778,1044961021658767556),(781,1400689311288770622),(798,14020097521899197530172),(801,13134604256868827963428),(803,14093884498193834369118),(804,13577312604388730732585),(813,2271899778577775274351287710793772),(814,13429788193594314162220),(815,13429788191944442740780),(822,1080994217999302828),(823,1135039063399170220),(824,1135037413527748780),(833,63478060952964682481458105457817665596),(834,13503584177088541343790),(835,1468220762757849127),(836,77380661380308928101482672),(839,1144046262788341934),(840,1144046262788145329),(841,1144045712428351662),(856,108505778346419773464436837),(858,11363649245956354228265),(865,169330361147421),(873,10920940922624901677063),(898,37783433377473434231472176),(905,77380587593332631719485585),(917,38388006967746290587762736),(931,14020088509751603454037),(942,1751936540138848260),(943,1396185707164516383),(944,1751958533056086060),(945,1787965337157812228),(946,4503148070659668846165739286274198),(947,1823994134176776196),(948,3318039),(949,1842008532686258180),(950,1616862088905768998),(951,126035128903311657187844116),(952,12655038443398636167190),(953,3514653),(954,11843318661460032880688),(955,1153060606586691772),(956,19948751844240868136501252),(957,1441220606745362485),(958,3481873),(959,13171484234767120597040),(962,3449113),(963,3514649),(964,3547417),(966,3318043),(967,302092432050332777926875299860),(968,262470492037476332793191841836),(969,3547421),(970,3514655),(971,3547423),(973,3252517),(976,3252519),(978,1441214007326769193),(979,3449129),(980,3481897),(981,3547433),(982,1769972931565568044),(983,14352044320389790793794),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(988,9445746396615687790737),(990,14942340130748496445506),(992,72845455256526777146785932),(993,3121461),(996,3547445),(997,2924855),(999,3137847),(1002,3547447),(1003,16644735073),(1005,1288081174165708814),(1011,3547457),(1012,3187015),(1013,1747442840008957956),(1014,1153045214430232721),(1015,3318085),(1017,3219805),(1019,3252551),(1020,3318087),(1021,2292182188181463838263381710028846),(1022,2150158273189152981948456065581074),(1023,15385134060406556999730),(1024,14610298737421724516418),(1025,3318097),(1026,3318109),(1027,3318111),(1029,3456759802610970293228846919682433648594952196),(1030,756685010740740136),(1031,1026900988382969956),(1032,3416405),(1033,3514709),(1035,2810177),(1036,3449175),(1037,3514711),(1038,8560181070692007354533),(1041,954843394345042004),(1042,129757741613093),(1043,1134987379439861884),(1044,14020088513050675290157),(1045,1143994578694602878),(1046,12950091770787864870978),(1048,1080944183911415920),(1049,963850593599782998),(1050,1396172513025081391),(1052,11437445226701466550279),(1053,3514721),(1054,819735405523927094),(1055,13023973324872827199510),(1057,3416421),(1058,3449189),(1059,3481957),(1061,59156568563266547544185103954687098884),(1063,139103322153108),(1064,3481959),(1067,257522057164172478927826354196),(1068,15053047628335000698926),(1071,1035908187637710950),(1072,421967749342159459622661963987299036446724),(1076,3481969),(1077,1008886589873487968),(1079,15237560107816880586802),(1080,810728206269186100),(1081,657604719426961424),(1082,4422080338314117699579800034803847),(1085,3121529),(1086,1153045214430232671),(1089,4464634540573118038048),(1090,3209981195945246973981),(1092,716158662482231443),(1093,126034354072493372836585513),(1098,3137905),(1099,1445725307226742815),(1105,85771570913308),(1107,38387859407305048609521695),(1111,138548934582325),(1117,2150158270771006118243477641109550),(1127,62871706577752443885592712),(1128,419247152002633912475140212974032112369668),(1134,1396149973305188390),(1139,594282856124500891624589729940),(1144,9335137994716411764893),(1145,711649014467035166),(1151,4686036011203080994878),(1156,127548785221701),(1158,1693419988130340967),(1160,959367887847751827),(1162,419247152002633912475140212974033521770502),(1164,1085493419378909320),(1165,13245334269153927553118),(1167,77078319244940828349309135),(1169,14020097521897922011165),(1171,120960573808661),(1173,1153060607123488925),(1175,14093884496543895789647),(1176,1153045214430617760),(1178,9408979020254294057173),(1180,1860056471401062438),(1182,4612235521360111583261),(1187,8412544059460069523593),(1194,14020088509751603486811),(1201,1117012568181407864),(1208,68010010412655666762342557),(1213,8560118005444689322021),(1214,4612068853535994019869),(1221,1819524075560099884),(1227,563012082606710825),(1229,139102516707485),(1231,1148541615004549255),(1233,9445872508401713119436),(1235,1085493418707820751),(1236,314474553374984092509960724574),(1237,4464580473187998277652),(1239,4464634540573252354080),(1241,1116972980930379896),(1243,4464580469339237646365),(1245,38387859407305049414828063),(1251,1441220607819104301),(1260,945894393560867997995703713830),(1268,792375319181330021054232731685),(1275,122406174453919455710953476),(1281,500916249433730844350698202408922258997276),(1287,933444573054567718107344601165),(1289,114852565098911131708858428),(1291,4464634545523873267729),(1293,1139543211976859805),(1300,1441184869798641695),(1301,1441184869798633501),(1302,76473708738652473339125813),(1303,6936804533563372576901),(1304,1720444885033271358),(1305,1044962121103302792),(1306,6383316631413488566420),(1307,1720444882952806462),(1308,1085491218543353992),(1309,2353039321721917269672125079879748),(1310,1387155418501275701),(1311,3383639),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,14093884496544566927422),(1316,7748667831708851914846762539794462),(1317,837758051981418645),(1318,1860056471401062422),(1319,8302039248048467902494),(1320,1396149973036736534),(1321,11437373172956055117855),(1322,3383679),(1323,3137917),(1324,38388006981251043833643039),(1325,846776247090577545),(1326,123709488226454),(1327,1261054626854256648),(1328,14295400581),(1329,14295670917),(1330,13614260143428863828028),(1331,2535603292889062664220725840937040),(1332,11363716799950764785693),(1333,8744711522236567945300),(1334,13208364209916567396422),(1335,3137913),(1336,3121473),(1337,1153058406153568368),(1338,1441184868859117585),(1339,2576175533993503016825790451154975),(1340,77078356079878331919204533),(1341,123153356210272),(1342,111225640025578959729721392),(1343,2548021),(1344,140754199969961),(1345,129757741613225),(1346,2629941),(1347,1391646373744869408),(1348,18740564052032768300023828),(1349,15101239501),(1350,14020088509751603200059),(1351,122060220317831),(1352,1720444884831944759),(1353,140754199945385),(1354,9445872500154973200592),(1355,13208337187768711651407),(1356,1148557008301629628),(1357,8412724170455587283040),(1358,1441221703773716511),(1359,38388006967746293205008422),(1360,2629943),(1361,4685720720192743718944),(1362,140754200436920),(1363,120960574922900),(1364,1139531116677685405),(1365,1153054010859290784),(1366,36572293687334791498874900),(1367,139102986403949),(1368,125358553636981),(1369,16711139414),(1370,1139534415749677217),(1371,3023207),(1372,31133566412661804285370376),(1373,9335137994716412084412),(1374,959370087072440467),(1375,968383332164452484),(1376,140754468700221),(1377,886458763938104537795170590758),(1378,70125040170545079710187655),(1379,8855473082259450224692),(1380,1153060607123431581),(1381,139102516387988),(1382,9150409306713055330424),(1383,3416373),(1384,9445872508950931939516),(1385,9445872508949925167261),(1386,1121528813870391480),(1387,6789226074075533926550),(1388,3137857),(1389,210560637861920),(1390,1139543212715417820),(1391,3449209),(1392,139650191056927),(1393,11363649242107258052628),(1394,36574286196931569809358865),(1395,1441205211233746973),(1396,959367336615452819),(1397,3383655),(1398,1720444883154198590),(1399,77380587593335931865440464),(1400,9445872500154973159629),(1401,1040432680804884615),(1402,1153060607928737949),(1403,1144045712428294318),(1404,77380144857964063808397509),(1405,9445746390018014355616),(1406,999920078253432979),(1407,38388006967746290587664416),(1408,1387164214124453908),(1409,309521886338974361763887595540),(1410,4612235510911798231069),(1411,15237906878391454023718),(1412,11400650854583918886972),(1413,309521886338902304169849552916),(1414,115466288296764196480933943),(1415,117111746961556),(1416,6491004971315137190306890821271612),(1417,3121463),(1418,1396185707164614694),(1419,66498484090639526938230929),(1420,4685743240939793858592),(1421,38388006981251042155921440),(1422,31434358922440823179313160),(1423,846777897163399315),(1424,14020088513050675388461),(1425,127558718496932),(1426,11474437830878757224508),(1427,13540387581146570522690),(1428,886398317425758372751909134373),(1429,1085494518890414276),(1430,886458763716739078921877053478),(1431,1026940575633997924),(1432,9298240004618901356740),(1433,1139514621721690274),(1434,15385147574505182036028),(1435,8117288054694580748349),(1436,11363716799950899028004),(1437,15385147574505182167100),(1438,63145550647122476797166260155119534116),(1439,1441221703438303264),(1440,9445872508950931742893),(1441,1396149973036736550),(1442,9445872508951535943856),(1443,10920981453922841731110),(1444,14020097521899197530204),(1445,1396185707164639270),(1446,1085495068646211720),(1447,1387177410411552821),(1448,8855464076159572877366),(1449,8855400994427634491478),(1450,940942028867007175288410374204),(1451,35061136435334504106983456),(1452,35061136435334504106950676),(1453,633901471333153050184327495884),(1454,37783433390988081404280864),(1455,4612235516959112167456),(1456,10920981455571303841800),(1457,8302034746649542385821),(1458,114852565098911132782338093),(1459,63478344428853673977795467738436042801),(1460,4219251282054889275498432847478918),(1461,98966516178965),(1462,1711436585663037499),(1463,114852565098911131373248581),(1464,175933739221024),(1465,1950092727203282982),(1466,63145550647122476797166260155119796292),(1467,851279847053607069),(1468,999920078253449373),(1469,20605184100368234344513846969725632540),(1470,101167217877140),(1471,1387155418031472676),(1472,11437445230550092947487),(1473,1720444882952634419),(1474,175930383663135),(1475,287233222680611878381157646344),(1476,1441220604396306461),(1477,170427993604127),(1478,819741999438938135),(1479,14294949909),(1480,1044961021926867077),(1481,38388006873147058443042848),(1482,1711436586065690677),(1483,66497856775239681491239059),(1484,62870636653085369849487502),(1485,14020088509750529458227),(1486,126035128903307808897146909),(1487,13577312604388730724423),(1488,11363748355934951743508),(1489,15790975927630359339028),(1490,855787295844065437),(1491,2548009),(1492,76473745654672370307825840),(1493,66499000599473590939918484),(1494,8191075032088595030158),(1495,107598678076773038303895588),(1496,114852565098911132782731356),(1497,314474553079800153585719427120),(1498,1720444885033271351),(1499,117661972725812),(1500,11474397264393022095380),(1501,2287643989510319243286),(1502,138552693194839),(1503,138552828133500),(1504,139652204838999),(1505,8302025743298779676831),(1506,127558718431396),(1507,120960574455877),(1508,9371959420870940672028),(1509,2353026940507877404979661744947236),(1510,175930249445405),(1511,954848893044170884),(1512,62870636662092569238446216),(1513,14093884496544566927454),(1514,1013418780964036744),(1515,2150128559605231334346751075393563),(1516,314470926191642825358326612016),(1517,3137895),(1518,3121509),(1519,13171538285660035973180),(1520,8412562077158187901096),(1521,314470321470415540720478142508),(1522,279807698323500495343442247728),(1523,279807698323500495343442067494),(1524,38388006967746293204910118),(1525,12617996332615759978518),(1526,13171484235866900856880),(1527,108203546882508916916019270),(1528,1153045214430601376),(1529,1153060607928934560),(1530,21103725755664602793293956060455157782),(1531,2535603289261842429467073706270749),(1532,1387137825308483604),(1533,9445818456959444705440),(1534,9445746393866908729503),(1535,9445818456958974943392),(1536,9445746390018416705693),(1537,9445746396066401747101),(1538,626470506219350395132292153520),(1539,846777897163235461),(1540,5131994375935777747448446611333268),(1541,1153060609002873020),(1542,8855473099851636269140),(1543,959375034069352613),(1544,9445818464106740195504),(1545,1067447680156934276),(1546,13208364209366676987945),(1547,1013430327111630998),(1548,1148541614467629206),(1549,67102393539577835217404049),(1550,1135011021691650204),(1551,1031425481885515909),(1552,1153045214563803169),(1553,4685968442362444513312),(1554,314470925933343354736590848032),(1555,13208364209916567396390),(1556,139103322153156),(1557,828762946816958503),(1558,111225861386506744800010288),(1559,66497856797758229383905413),(1560,14020097521899197399100),(1561,8781650092015765151889),(1562,4686036011203080773682),(1563,1085494518890414216),(1564,1044948926359699592),(1565,1720444885033402430),(1566,1085494518889906311),(1567,1720444885033213983),(1568,1135007172124975158),(1569,1135033560404377661),(1570,4686035992507624718367),(1571,14093884498192089202719),(1572,125355601207437),(1573,136905372737720),(1574,36574286156374983437443101),(1575,828761848581095557),(1576,8855464076159304409142),(1577,1080990362527146085),(1578,98966516506685),(1579,138553766912117),(1580,9445818456959444811983),(1581,125356406153333),(1582,9445872508401713119445),(1583,1035953266741813289),(1584,35062058772539289297477652),(1585,1720506457818873918),(1586,103366442524805),(1587,1153045214564835488),(1588,126035128867289459990429732),(1589,8276168942867201469388755357417534),(1590,1153045213557817503),(1591,2150190453584401461496005454520324),(1592,1787965339640979460),(1593,1116968032187777040),(1594,123314603042287727034376258),(1595,64079746868077093224218708),(1596,111225344864159682825683021),(1597,9150242661430939549736),(1598,14094708658023879335967),(1599,1441214007192395808),(1600,136353669718100),(1601,1657386792460812336),(1602,136351858475049),(1603,3023129),(1604,968361341395042451),(1605,968361341596369043),(1606,968373436358566035),(1607,196270946680936),(1608,314471832885980508134165667895),(1609,1117018059497611305),(1610,76473302878739515617616004),(1611,170428463505427),(1612,1396161518378606614),(1613,10921215660898096906281),(1614,1139534415078654100),(1615,1026918033095172228),(1616,108202698242201285109932073),(1617,108202698242202934377373737),(1618,9371954918370355814558),(1619,120960574726301),(1620,139102516584605),(1621,16980287693),(1622,9150589481488032718968),(1623,107598235332395619655786537),(1624,136353871233126),(1625,7261716721353888740840251425882213),(1626,136353871233078),(1627,1396183508611162150),(1628,117659019255848),(1629,1144034165945630846),(1630,7674638256169058181253),(1631,7637744768020833730696),(1632,52292277418492987725455495),(1633,959367887847760005),(1634,1396149973036711967),(1635,122060220391559),(1636,1860056473280430142),(1637,14093884491595489198127),(1638,115758115495227372037423126),(1639,107599010140684363347304516),(1640,959381083127947397),(1641,14020097521898996146236),(1642,2287666511357552230422),(1643,1153060609002873052),(1644,14020088509750529450013),(1645,1261083214357905428),(1646,136353871282296),(1647,74961333834901890245099640),(1648,9150553404306864611439),(1649,309519165813126866775161995317),(1650,1720444884831576111),(1651,1720444882952527919),(1652,881448370989392170525762625604),(1653,7859209291242790887558),(1654,3099395315889445421062),(1655,113945944440104512735600681),(1656,1396146124343336982),(1657,633902075796053850299794063534),(1658,7261894951168312449306245361688608),(1659,3088741),(1660,107598678076773038438522948),(1661,307042983687456031321362907180),(1662,210015244607582),(1663,210015244501051),(1664,1441221708136013856),(1665,981897982156111924),(1666,108312969494662),(1667,1441220604194979871),(1668,59847953106111429574983815),(1669,1396163716931960851),(1670,10920940921525859852293),(1671,76170185763930494244798588),(1672,118207567093831),(1673,1026929028479910053),(1674,940872213290279993158461399100),(1675,1720444884026376251),(1676,1396146124410372127),(1677,1441185968370745361),(1678,13909340484167639949353),(1679,72845418376549429549342860),(1680,68916704534140921744228452),(1681,8043748802220791185540),(1682,12064648055249806393410),(1683,1819512527466668073),(1684,981902380337037398),(1685,210560637960224),(1686,314470019275912684102266372134),(1687,13208332683068297371689),(1688,122060219670551),(1689,1044962121573073032),(1690,14094388902452215398462),(1691,1117025213370474616),(1692,2535588436701712375976671587041316),(1693,38388006981251042021662752),(1694,76473745654669070161535025),(1695,1139540463197847709),(1696,2941239),(1697,210560637919251),(1698,8228216247351033626654),(1699,13577312602188096593959),(1700,8744801651410431770822),(1701,1860056473481756734),(1702,1932061833804546056),(1703,1400637077774827528),(1704,103366442524835),(1705,959366236432547868),(1706,72845455265533976401526924),(1707,127557107327109),(1708,14020088509751603462235),(1709,209460992016416),(1710,1044949476047986823),(1711,1044953325009772679),(1712,1085495066833854599),(1713,127557309087877),(1714,8560316187478465282246),(1715,31132127499066211769253910),(1716,107603142224867673034735684),(1717,117111143178387),(1718,8302025739450421870751),(1719,2029358041783033126934),(1720,14093884491596093440062),(1721,1616826354777767958),(1722,4685743240939995267094),(1723,119688268305299409180672066),(1724,1720444885033402462),(1725,122060220211335),(1726,1153060609002741965),(1727,72845455265533977341075596),(1728,7859141737249185743005),(1729,2941249),(1730,136903559659574),(1731,8412544059460069523588),(1732,14130714927699797540944),(1733,15369732309),(1734,1035925232349929606),(1735,9445818463007429894320),(1736,1616862093402554430),(1737,1031425481885589637),(1738,107598678099293235598630948),(1739,1153054010859307168),(1740,77380587593332632860598448),(1741,3088695),(1742,14765695109),(1743,981901280825409620),(1744,38388006981251042021662749),(1745,314474552489265612859512143894),(1746,1013430876867518624),(1747,8818588628804915822788),(1748,1441182120549810207),(1749,210564597842024),(1750,9445881516150522241214),(1751,7261830578286269596025549368918022),(1752,4686036006802551136309),(1753,1153054010859307228),(1754,9445881507353287975057),(1755,140754199961769),(1756,120960574529669),(1757,36574286174413574290292804),(1758,1139543211977195740),(1759,175925887426591),(1760,36574286183420773679251526),(1761,1013431976714305681),(1762,1013431976714281105),(1763,1013431976714297489),(1764,76473450434700800018350225),(1765,1396185709312139317),(1766,1396180210076278806),(1767,11363865449525263376434),(1768,9335115471767049879709),(1769,1080994217999245484),(1770,15369674900),(1771,959366236768223379),(1772,1139534415481462938),(1773,1139547610023370909),(1774,1387155418031472669),(1775,36574286156397526311796772),(1776,32519705027659348935003224510071125509804759826468),(1777,15502852163),(1778,1013430877136019610),(1779,123709689569415),(1780,11437553330685045162015),(1781,1720444884026613847),(1782,231455318769768),(1783,68010268423848631332905102),(1784,8560050433308336906277),(1785,2576128491667288936085707345477676),(1786,10921089541962830520358),(1787,14429438019),(1788,11363716796102272589844),(1789,9445746389465640984721),(1790,37783396497497734961684509),(1791,999917328668999815),(1792,2924853),(1793,1139547610023428253),(1794,1396149973036736543),(1795,102766848650588350994481172),(1796,14295867540),(1797,209461126332464),(1798,999917328669073543),(1799,1013429776952729733),(1800,139103590686933),(1801,1441185969645805597),(1802,1085495066699636872),(1803,232751467765222564116929134614),(1804,1720444884832075831),(1805,9445872508401176117421),(1806,127558718234757),(1807,1396185707164639263),(1808,118208775258152),(1809,16710942774),(1810,175926021685277),(1811,1139543212447015076),(1812,9445746397716004724893),(1813,1396185707164614678),(1814,1396185707164639254),(1815,139104060407869),(1816,120410818699412),(1817,125908847075476),(1818,1044962120297414791),(1819,175930249560093),(1820,123709487833223),(1821,1080990362929848399),(1822,8892402627796626940069),(1823,226507516444776),(1824,197370458308712),(1825,9445881507354093740240),(1826,1441221703773904944),(1827,15385107008019447037972),(1828,170982179242088),(1829,8486529194685113376822),(1830,12876304794493026664514),(1831,9335169475376535207964),(1832,35061984994572942493237280),(1833,136899667083292),(1834,136903425425462),(1835,38387564200851427920691238),(1836,138555176222806),(1837,262463237744553761983627837444),(1838,1139547611097137321),(1839,113945944521174806136946767),(1840,262460819745340580137078677510),(1841,14093884489945752133694),(1842,16711139430),(1843,1008926177124515936),(1844,1022632168259496368033604354070),(1845,93091568209844249846685716),(1846,20771398479259925572409333558976823340),(1847,954848888547090453),(1848,103915929854108),(1849,1387177408263913492),(1850,1400652473152299037),(1851,2213857014314522877974),(1852,936857587298771077),(1853,990909029970133125),(1854,11363433064927097757716),(1855,1396163717401862197),(1856,11474343214599618478088),(1857,11437445230550093045801),(1858,14093884498193834369086),(1859,2576140873485828577022894038941727),(1860,519972560685230346670207241320874834755615),(1861,1153060608667295957),(1862,2535581007852476998544656895000622),(1863,140754200338616),(1864,9482765963555997745204),(1865,7010591510957521100935),(1866,594281344856446823657687580808),(1867,14905446627756328017964),(1868,981897982156128310),(1869,107598678058756990325727277),(1870,1135026966690889852),(1871,1135030815786934396),(1872,1144038015041675390),(1873,169878707732528),(1874,1035947774888738918),(1875,123709353795741),(1876,981897982156013608),(1877,107598678076773038438522916),(1878,940927521757207821935511511076),(1879,1819512527668027438),(1880,756690507694317608),(1881,107598678058758090038738980),(1882,9445818463006959730857),(1883,9408979012007554154656),(1884,1085469776657326242),(1885,72844643581776435227148424),(1886,68010268698575905854128144),(1887,860288145685758111),(1888,981897982155915292),(1889,9445818464106471358633),(1890,11363716822490753155117),(1891,1441214007326769199),(1892,7010591510957722427527),(1893,14093884496544566591535),(1894,38552236824279618729385960291882475665),(1895,115464222261428487344062511),(1896,111225861386506744799559727),(1897,9150598491985956544632),(1898,9150598490336890331256),(1899,9445818456959310102673),(1900,9335137992517052792977),(1901,74961702855362755492569208),(1902,77380144848943670346776751),(1903,1139543212245196964),(1904,1121528813467402409),(1905,3023169),(1906,945897415875457571913424764975),(1907,1873531533537984534),(1908,111225344864161882049978405),(1909,1720444884026376243),(1910,115463853326540416083222550),(1911,130881457555906122228359190),(1912,9298240004618901233828),(1913,76171514145718367438676137),(1914,108203030288100962167349295),(1915,1139547610023395497),(1916,172884213794315999365151217887529065201710),(1917,1013431426018943123),(1918,13577312604388730724400),(1919,1950122964242849814),(1920,9445872500154972758173),(1921,9408956494009484279928),(1922,9335065932723052249140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752635,get4 s2752635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b42767c39d1d9d 0x11f42074ed185a2 0x26ca783c423084e 0x12b44b14f098292) (w 0x3c361ce8e609e17 0x8fa787cd91184d 0x1f0c1e94f118576 0x3c4e37385391bba)) (q (w 0x3c5629a85290f21 0x173a1cdc7630735 0x12bc35e4f178966 0x38a62ca8e289e33) (w 0x3c6e0f881f304c9 0xf2272dc22d1cb5 0x2ea78ec1d905be 0xb3c6114f1f813e))) (q (q (w 0x152c2ad89629e43 0x3a5e1c78e969e47 0x3092792c39f1ae1 0x58c0b04c2585be) (w 0x3c9e3658a4682c3 0x97c76f8d9907e5 0x28e46b1841f04b6 0xb5c7304f29896e)) (q (w 0x17aa795c393073a 0xe1c396481d903a 0x1eac57584c29e5b 0x7f42ed88491082) (w 0x3a62797c2f70ba2 0x39f448a4e998b12 0x28d60a48a34922b 0x39f64b48c4b12e5)))) (q (q (q (w 0x32562f28c950bd5 0x3cc64f5860d13c5 0x3cce4a886131409 0x3cd65758a5513b1) (w 0x27ca5a2c4b71689 0x2f4279bc9f90c0e 0x2e941414bd185ce 0x3aae3028eaa9e73)) (q (w 0x2e0a79dc68d0d65 0x2c641e28f3d95b2 0x154c3974f3f8732 0xebe1d783b48aa7) (w 0x36521daca551521 0x164c2e24bed97da 0x3aba7a1c4a11e83 0x2e9c5a14f458ece))) (q (q (w 0x2e9e1ca8221168e 0x1cbc3358ebf1e71 0x19a42b387288cd7 0x3d1e57088ee9e73) (w 0x268a7a4c7cf1ae1 0x78405d445788ae 0x37d63d58df49e97 0x377222bc4570e51)) (q (w 0xb447574ddd85ee 0x3d3e2af8f2c9e9b 0x119212cc67704b1 0xf942b384b10116) (w 0x3cf45ac45678cd2 0xe64751830c9e7b 0xd422e4ea385ee 0x11763028cae806b))))) (q (q (q (q (w 0x2d22657c7511b31 0x7744b84b498daa 0x36663a98d9692e3 0x5625a2c7511689) (w 0xa2467d41598db6 0x3d4636a84c099f7 0x30b2265c6e50995 0x18043584f538c0e)) (q (w 0x2d963708b648d63 0xf4a762c6e51d89 0x1b745d843d38dc2 0x3bce77b8ef29763) (w 0x20725cec6e11739 0x18fc746481d8c62 0x1fee31f87fa9d1b 0x301212cc64104b1))) (q (q (w 0x8ac5964c05968a 0x9f6302827c965b 0x3cba728c6e71ca1 0xe846484f2f8c0a) (w 0x2fb63008bec9923 0xbca261c1fd0985 0xf4463542f38c12 0x31ae0f08ecc87a3)) (q (w 0x3782501cc831405 0x1d4479446438c86 0x37861c28b1e9907 0x3b361c280f30639) (w 0x1cb41508aa50cd9 0x136c22d87070bc2 0xa863a785570e52 0x33022f0c33d1de5)))) (q (q (q (w 0xdd45ce4cc183b6 0x3bce3728f2e973b 0x19aa1e8ccfd07a1 0x18dc6414387870e) (w 0x3d0c74c85c48cd7 0x21f60dc887c9907 0x33f62c4854b0b89 0x34b445086cf16e5)) (q (w 0x3aa25b9c6751ae2 0x1a3435d4d2d8952 0x18b44ff4e998946 0x3cbe2be8f249e53) (w 0x3cba703c3db1c0d 0x3a0a529ca530f9e 0xe645294f5594fe 0x3b6e2c48eda94a7))) (q (q (w 0x1d927abc28f0d3d 0x9323b2cebf1836 0x7ec1874c1b8c12 0x3cf679e83c49eb3) (w 0x4ac71684ef08a5 0x13be450889b0faa 0x13b42f98d411c59 0x18042778d7109d6)) (q (w 0x13be1cc85d10cea 0x35061138d7307a9 0x2e9c5a389f71d5d 0x2d1e0ee85ca93ef) (w 0xe142af88e71a7d 0x281a5d3caf50ea2 0x3b6c2e54d3f8ba2 0x17ec41a45cb83ba)))))) (q (q (q (q (q (w 0x1eda2fdc3990d02 0x38b26b9c2d705a2 0x180c4a84f5b8faa 0x255a62fcc5f129e) (w 0x2e827aec6070c16 0x16242e443bf877e 0x35b27afc54b1743 0x180c5054f618942)) (q (w 0x180c4b64f6393fe 0x2a6c4f24f6592d6 0x3d9e599872c9537 0x3da649486031259) (w 0x24a279bcc531e6d 0x25b27b5c9330c1a 0xffa7b6c9730c0e 0x3ec71643ff8ff2))) (q (q (w 0x3dc603588be9edf 0x234267dc35919f5 0x1b9458083090406 0x3dd64c58f3c9ee7) (w 0x3dde37586f9131d 0x32727bcc6eb12e9 0xfa45918c95006e 0x12a42e34c958c2e)) (q (w 0x3dee0758aca993b 0x1ee27bec03709c5 0x3d341e447b98972 0xe747654f4d878a) (w 0x69470780b49eff 0x141c7bb41a5829a 0x164c04f81b49eef 0x3e0e1f085dc9f03)))) (q (q (q (w 0xeaa7c2c5570e59 0x15844b143ab84de 0x1bbc4f64f878a9e 0x147c44b8f3c9f13) (w 0x7042be8897873e 0x3c4473872e9f17 0x4f2473c55703ba 0x157c4694f8d89da)) (q (w 0x7740d24f8f8aae 0x3abc7b941a5810e 0xd6c1b587b49f23 0xd7c1b887b486b7) (w 0x34260378d0886d7 0xc327c9c39f1e79 0x3d6c4404f9585f2 0x3e5e25c84269eb7))) (q (q (w 0x3ac4384f9987d2 0x52c58b866c9f37 0xba417182831ba2 0xba60758b9685c7) (w 0x98c11c866d9366 0xd5c0fa88e705c6 0x27ec372830d061e 0xd0445f890311c2)) (q (w 0x188c30f8619126e 0x3ac4d942e38aae 0x187e2548d9e8c33 0x1bac311c6f11449) (w 0xc2414283ca91cf 0xf8c76d4b1786ca 0x12e42e38427172f 0x272c48188bf05c6))))) (q (q (q (q (w 0x72c63986eb1f1e 0x27b412081b903aa 0x2bcc0ee866c85c7 0xd5c1b382cb11c2) (w 0x240c17184370792 0x3674191834105ee 0x14144f689cb0aae 0x1f3456783990a02)) (q (w 0x141c7168a410fba 0x3aba171cf77021a 0xfc23d84f707fe 0xf2439e8a3719ce) (w 0x3e2c2be8197027a 0x1f7445082e30382 0x1f543c387951036 0x38b41cc87d31482))) (q (q (w 0x28447bb810d0bde 0x70421b42e38a0e 0xb8c47343ff872e 0x141c7bc86eb0a0e) (w 0x19b63728e6a85c7 0x188a473cc9513f6 0x2b3c4734a379c5a 0xbdc0868a370f9a)) (q (w 0x239e4ac85011396 0x239c51bc50513d9 0xb8c2838f770dd6 0xb8c2838f7885c7) (w 0x239e75c8cae85c7 0x3722579c0cf109d 0x5c1eb4c9583c2 0xfbc673c4430026)))) (q (q (q (w 0x141c4e543ef87e2 0x372607d8c2a87e3 0x79a6e8c56516f1 0x53c17b81fd03ee) (w 0xbdc2d141e78646 0x2e360868b8c9cd7 0x33c28085071c9d 0xb8e37582e301b2)) (q (w 0x393e1d282211685 0x22a27bbc6e516b1 0x2d27bcc2db05be 0x249c1844f8b812e) (w 0x1edc42c4f9d9116 0x132e07184ca90b3 0x33b618482fb19d9 0x130a7cfc54f09b5))) (q (q (w 0x1ea4428866d01c6 0xbdc3e687d1159e 0x3e8603d826a81c7 0x19b27d1c3671199) (w 0x21243d587c9003a 0x18140fe8ef31d56 0x7611382f70dca 0x2da700ce010611)) (q (w 0xb9c03880998132 0x3e9625184249de7 0x3e9e2a785611ccd 0x17127d4c0d902b1) (w 0x31c07b4fab8942 0x3ebe25685c49f5b 0x3d025dccbb91cfd 0x113c1f04e7f894e))))))) (q (q (q (q (q (q (w 0x3ec6033876a9e83 0xc27d9c64b1d55 0x90c0f64031813e 0x399a7dac6d71d56) (w 0xb9c1414fb787c6 0x3cd61138f349f73 0x235a6a8cd51121d 0x39342a24fbb8396)) (q (w 0x1ad4676888a8a8b 0xfdc536488b83fa 0x19d46f54ced8cee 0x28ce2528a329f7b) (w 0x17ca78fc4a51e3d 0x3982278c6cd09e2 0x18c459146cd85a2 0x346068835a9f7f))) (q (q (w 0x107a1adc6cf0569 0x384a7e0c42700a6 0x3bfc4504e1386ce 0x114c2758d709dff) (w 0x3f165758a551f87 0x3f1e25184af0019 0x268a7e4c2d70d3d 0x9ec7b34fcb97e6)) (q (w 0x1d843dd4fcd84fe 0xe644a14fcf85c2 0xda45ae4fd192ba 0x21ee43d86fe9fa7) (w 0x3f564c486fb13ad 0x3f5e31f86451729 0x2e526e0c60b1b81 0xe7c7e94fd994ae)))) (q (q (q (w 0x18245f24fd38382 0x88421e4be585b6 0x3f6e3258b94887b 0x3f764f78753143d) (w 0x224c39c86991729 0x3a8c3df87c914aa 0x1c2437082f7061a 0x16242a485c69fbf)) (q (w 0x32762c98c9c9fc3 0x1ea412681f50bcd 0x273448c89fc9fc7 0x8ac7874fe593de) (w 0x5b40ab4f0f874a 0x32e0cc80cb06a2 0x38744d94fe78e5a 0x12dc71c841308ae))) (q (q (w 0x12dc6c584569fd3 0x3fa41c44feb8a96 0x55427d872d1c36 0x10d46ec8fe702a6) (w 0x171425b85c903ba 0x3fac4e541558a96 0x14040aa89dc9c37 0x5562a585c51c36)) (q (w 0xf2470dcee30d41 0x260433a82df0732 0x2acc4ed88b313aa 0x1bac25b86ed0dde) (w 0x152c394864b091e 0x19d470d83c69dc7 0x27244e7839905be 0x3fac4bf88b11386))))) (q (q (q (q (w 0x1bac25b86e90dde 0xd5c3258ee30a02 0x6e40aa872d0e52 0x17240ef85c5091e) (w 0x38744b241558a96 0x181c20989b708ae 0x66421f89c309f6 0x38e437b82df02a6)) (q (w 0x22c44de89c91bb2 0x554283891d11a6 0x17240dc81dd03be 0x6662a585c5096e) (w 0x3fac0cc850d02a9 0x268a0aac54b0b8a 0x9fc0ab4199886a 0x12e40f185c8878f))) (q (q (w 0xd9c4dd44138b8a 0x5b425c81e2886b 0x17140aa85c90a46 0xeda0aac54b0e5a) (w 0x28a44c9416d858e 0x7044524457920e 0x541e34a2983aa 0x37662808822878f)) (q (w 0x33e2771c58b1f55 0x98439c4fe79086 0x319e2c58c669fd3 0x3a941eb8d231655) (w 0x4c00b800d093e 0x2484280891c9fd7 0x277430889d29fdb 0x14046cf4fef9296)))) (q (q (q (w 0xf5c6144ff19a52 0x367c00980170886 0x5526cfc4b51c1e 0x1afc3904e0f8b0a) (w 0x19ec39e471d8e3a 0x15442cd45738ae6 0x1c861ba8fa88b37 0x2c6c1e28aa11b99)) (q (w 0xd746f94fa98732 0x3a5c66a4ff386da 0x4ac59485da99ab 0x2ecc44c889b1086) (w 0x1b742e886470cea 0x5441c54b298c9a 0x5dc1a8838a9767 0xe64379882a82ef))) (q (q (w 0xe6438487048717 0x3fd636b8dec8e0b 0x223436b8c8f16a9 0x14044bf4c8f9fea) (w 0x1bfa7fbc9811feb 0x1f845208adf1b9a 0x16240aa4ff98fba 0x1edc42d865e9ff7)) (q (w 0x31e624a8c788cbf 0x1afc664ccc90fb9 0xd9c0e34ffd878a 0x71e1b481c69fff) (w 0x4006386870b1d19 0x1caa801c3690785 0x75453a472b85b6 0x1b2c7ed85e8a00b)))))) (q (q (q (q (q (w 0xda4184830d03ea 0x2ee617b8bb89fb7 0x259a803c1e51295 0x1bb47f650098a0e) (w 0x1fdc3d84fed8542 0x1ce2806c3fd2017 0x403e36a87091b56 0x14fa808cc551861)) (q (w 0x20b42c0501388a2 0x138c292871c905b 0x33ea2ebc3db0bae 0x19fc4164cfb85b6) (w 0x59e2ae8166a02b 0x2c8a80bc4710f21 0x2fc280cc1f10c52 0xe9c7424bf18aaa))) (q (q (w 0x2ca63028b28a037 0x35461ab83691aa1 0x179c33781f11789 0x446a9831e8cdf) (w 0x9cc3374bc583e2 0x354c190466f83e2 0xe8468b501d921e 0x407e37688328743)) (q (w 0x4400580150a0a 0x408e28789b2a043 0x4400580152042 0x17d434385f2a043) (w 0x40963f883e08d0f 0x3562813c5310f6e 0x18b43374d598a4e 0x2474280901ea053)))) (q (q (q (w 0x2c00a8b232057 0x40b631681f10022 0x231a817c55901ed 0xe5c1b788e903ba) (w 0x40c60dc83c90796 0x2fa4819c6e9127d 0x203441e82db044e 0x1bac42f833d0672)) (q (w 0x2fa6008800b002a 0x19d43848a650d3d 0x992532c64d0c02 0xb2c16d890b0c72) (w 0x3544374893f14ca 0x217c0f981f117d2 0x4400580150dd6 0x1bbc41e4be99276))) (q (q (w 0x217c48b80c11aa3 0x4400580150dd6 0x24ec5f488712066 0x245e008800b002a) (w 0xd5c1b4836f2039 0x24a25f4c1f10022 0x245e34a89172052 0xc4c1c481791f95)) (q (w 0x155c816884f1f0a 0x3fb413f82730d2a 0x408449289170e9e 0x4400580152056) (w 0x208c708892884ff 0x2c44186d90dae 0x3e21c4c011002a 0xd5c48bc3211f0a))))) (q (q (q (q (w 0x408449281f10712 0x26cc30380190396 0x4400a800b04fe 0x2c00a89169f97) (w 0x106c132491783e2 0x30a426e831304c6 0x7cc0f8855704c7 0x4076286891c9fdb)) (q (w 0xb6c48589171fda 0x40844928fcb0596 0x54008827f1366 0x40744d949178016) (w 0x1bdc4194fcb84fe 0x2c13f89b30a0e 0x24b27f6c011002a 0x20cc48b90298dee))) (q (q (w 0x2c13f89b30a0e 0x249248bc011002a 0x1cba815d0211c22 0x155c614902b1ba6) (w 0x9cc34a832101f2 0x54810892503e2 0x7c413140f98016 0xb6c485901d03e6)) (q (w 0x217c30383890596 0x3e41ab87251fda 0x408449289170396 0x4400c827f1366) (w 0x3daa07cc00b002a 0x17220f9c5ff0cde 0x141c4d942638a92 0x54005827f0713)))) (q (q (q (w 0x1934647466f8022 0x136c407891787b6 0x2c13f89b31b16 0x20f27b5c011002a) (w 0x1bec49f80fb1f52 0x152422186f314ba 0x545458f6b0a4a 0x408449280110016)) (q (w 0x24ec1b7869503e6 0x9fc4d981cb01f2 0x4400c866f1066 0x26cc80e800b002a) (w 0x4400a800b04fe 0xb7c0ea83ca8033 0x540058fca81f3 0x181c81441f38022))) (q (q (w 0x54005827f1366 0x3a9c0f94f6b8022 0x6600c9021124a 0x1c241cc8b671c89) (w 0x141c49041f38daa 0x15542a4844296cf 0x19bc37988329f97 0x3fb600880150016)) (q (w 0x7cc80ec6fb1079 0x291444087e706d2 0x1bfc43b8a5510f2 0x24fc33788331ed6) (w 0x6443886db1fda 0x54005827f1366 0x36945b441f38022 0x157c25c807b03c2)))))))) (q (q (q (q (q (q (q (w 0xb6c46388731216 0xe7c7098ae50596 0x9e40c681c10882 0x22043f39021124a) (w 0x19bc4198f6b0dfe 0x21c436d8fed127e 0x2c13f89b30032 0x7cc49d8011002a)) (q (w 0x231c2af8bc295cb 0xd9c25c81df16d3 0x249450b83c510e6 0x1bfc44087e72042) (w 0x1b6c33788331ed6 0x9fc4d9801910e2 0x24ec00880150016 0x3fb657288e903e6))) (q (q (w 0x2c00a838b2039 0x12e45b4438b8022 0x3fb443981b90396 0x2b94474838b142e) (w 0x20cc7b581f31276 0x6443886db0cde 0x4084492827f1366 0x6600a800b0022)) (q (w 0x15c20f9c4b91785 0x208a13fc2f706d2 0x14344138e671852 0x181c33a900f0a1e) (w 0xf5c21f86f710be 0x26cc00c84330872 0x1bcc41583990dda 0x37c3b3438ba03a)))) (q (q (q (w 0x1fdc34340d581aa 0x23a63048f348cdf 0x136a572c62d1661 0xf5c26d4b698ab2) (w 0x14147334f358032 0x10e41c58d291ed7 0x3fb600c843f0866 0x107c211807b097d)) (q (w 0x137c8178fec897f 0x6479a830307ae 0x10fc1c58d291bb2 0x3cd600c84330872) (w 0x12fc2de84db1bb1 0xf5c34a8a93083e 0x18e41c58d2907b2 0x642198439087e))) (q (q (w 0x34a41c48f3510e2 0x10cc21c843f0716 0x141c69444bf8032 0x10fc21c84330716) (w 0x1ba44b14f358032 0x10fc21984391e6a 0x1bac42f4fed8032 0x2ec44438aeb07aa)) (q (w 0x20347f6882b0e12 0x258c572880f097e 0x10e421f87151e6a 0x1a5400c83d70866) (w 0x10fc79a89631aa2 0xf5600c84330872 0x208c1c585011a51 0x10fc1eb84db097f))))) (q (q (q (q (w 0x149400c84330872 0x30a47b543d587aa 0xf5c1ea88271fe2 0x10e421f838b1a52) (w 0x1e421c5c0190866 0x14ac1b183771dca 0x71462243638a76 0xf560e08c4486ef)) (q (w 0x5526a8c5011395 0x18545984ee58e8a 0x35e279ac41f0c2b 0x1ed27b5c46b0cf6) (w 0x24a7f6c98b1996 0x1c245a48e5f06c6 0x295443c8a450c9a 0xd8e43f886910ee))) (q (q (w 0x1f9c2e882b519e9 0x33d643b8aeb1102 0x160e2e882b50b05 0xe2a714c7491c51) (w 0x5c7f8c49f001a 0x3e2a256c4ad1bce 0x18841dd501d80e2 0x28821f3c3e71aae)) (q (w 0x18863198f29132e 0xfa42138c9b0bd1 0x1c74325864d13fe 0x1f7c3f08a450f4e) (w 0x288416d860918fe 0x31fa2f4c95d0ea6 0x181451085f71b06 0x37544ff8b5b0ba2)))) (q (q (q (w 0x264c19f822719d6 0x24fc2f487070dde 0x17a61fa871512ba 0x326e3ef8a450e39) (w 0x3ca45108c7f0c9a 0x121450585e90c66 0xdbc0e58403080a 0x15544728ea11976)) (q (w 0x257429285590a92 0x1c745388c7e8bd3 0x360e1b781cb1aaf 0x1ad2756ca451d59) (w 0x2e6e5678a451736 0x3ab20ecc1d914e9 0x12d465d4a75959e 0x14144f84ead8952))) (q (q (w 0x2884814cee12043 0x223c38e864d2057 0x1b742e885dd108e 0x40b4300902aa05b) (w 0x149439283db144e 0xc7426e84df06ae 0x282c31c87071566 0x40ae4ff833d0dd6)) (q (w 0x180451090291565 0x1e42814c6eb1416 0xb5c295902d8a76 0xf2c676871d151a) (w 0x1f9c575888f0b06 0x176c4248841108e 0x288432681cb06de 0x1b7428289f10ea6)))))) (q (q (q (q (q (w 0x2acc2e889b91432 0x289c1509020a05f 0x282c0fa8ab3205e 0x239454090290dd6) (w 0xcf40fa902b01e6 0x25e44e7820d13fe 0x303c26f5029944a 0x1092607c299062e)) (q (w 0xa74679502b80c2 0xc42679c2710522 0x40ce512902f8a0a 0x5341f78ead1ad9) (w 0x138c0c581851892 0x241c461855901e6 0x72c0e081d511ca 0x17445e54d6d8372))) (q (q (w 0xb6c36e864d1797 0x264c1138a731e52 0x289c2ff86ef1cca 0x89c5e54a738542) (w 0xdbc3f18c7e9797 0x29ca81ac8e50f52 0x2f2a380c95d0e02 0xb6c51386dd0c9a)) (q (w 0x18cc5058a21109e 0xc544c98f290dd6 0x7d42ff87010672 0x3a84815470192ba) (w 0x17a44ff86dd170e 0x375451383db0a92 0x399442784df09ba 0xce418a899312ba)))) (q (q (q (w 0x40d41264a7383ea 0x89c30480f305b6 0x399418e8a211326 0xa846258a270dde) (w 0x35b44ae81f514e6 0x303c81989f10e02 0x273c51289792052 0x38cc01d821a8e03)) (q (w 0x362c10d4a7389c6 0x86a539ca73006e 0x17a420f8d6307d2 0x1524750895d0c42) (w 0xc0c5398557144e 0x17a481789f08bd3 0xec7be45e9944a 0x29ce16d8c1a8c43))) (q (q (w 0x2d5e370836916ad 0x2f2e4c98ae105ee 0x303e26e85592041 0x215c67986011441) (w 0x306e4ff821d0ba2 0x303c47280d91baa 0x7d426f83db0076 0x306a607c2f70606)) (q (w 0xc0c0fa83db07d2 0x3dc2a88cba9837 0x109c007840508aa 0x306c26d8f070846) (w 0x96c60780cf006e 0x264c17b8a8104ba 0x1bac3778ab31cca 0x28d2607c3030dda))))) (q (q (q (q (w 0x28d6660882b01d6 0x188451a8d8b0439 0x27c447288c30ab2 0x6e40eb81cb03aa) (w 0x3e6410e4a358606 0x54c2914c1b93e2 0x16f42db8ead1056 0xa6c05980bd012e)) (q (w 0x3e446181df1836 0x264c59c8acf0fbe 0x97419d825b04aa 0x1d4c510830303ea) (w 0x1d3c51383690dc2 0x24a059cc0f13e2 0x1f24447830b0d96 0x19346ca8849108e))) (q (q (w 0x3e84461425d8dc2 0xf2c07c821f0596 0x2b3c52087df0656 0xbdc59c810d0f7e) (w 0x1bbc376899313c2 0x282c12e89ff0c5e 0x16f61b486e10dd6 0x1f24326889307a5)) (q (w 0x188459c89ff0a4a 0xcec0598993041e 0x289c37083690b7a 0x27c43a9874f1442) (w 0x2ce6078a3503ea 0xec107c03709bd 0x17a481780b28b7b 0x2ce4e78a250e02)))) (q (q (q (w 0x17a608d81211055 0x28d6559874f2041 0x264c5708ac1086d 0x28d437689e10dde) (w 0x241c51285650382 0x7043778bca946b 0x28940fa8a35144e 0x6ec22b4a35920e)) (q (w 0x2b3c3ef86ef120e 0x3640fa83670612 0x1c040598a3511ca 0x2cc2059c9cf144a) (w 0x13c09344578aaa 0x10842f480c70df6 0x348c65d8ea114ba 0x1c0649f8a8b0a92))) (q (q (w 0x1c0451ac50f13e1 0x37541f48d8b006e 0x303e6148a349797 0x2f2e0598bcb139d) (w 0x148a08ec11d0249 0x137465380c702ae 0x4962f485850a92 0x15403580b71185)) (q (w 0x20ac5c38ea11af6 0x137426d80c707b6 0x162c08e899313fe 0x136438045e99976) (w 0x1c041a1831c8e03 0xa6454581250bd2 0x86c10c82750522 0x1b5c37e81f5023a))))))) (q (q (q (q (q (q (w 0x282c4ae8c4913fe 0x86a08ec5bd0dee 0x4744f885bd03ca 0x377a08ec95d09ca) (w 0x143c05941258ba2 0x20ac2c58dfe8523 0x15542a480ed1976 0x83c10d84db09be)) (q (w 0x16145458040841f 0x3b44158a8f0b16 0x27c4107803b0436 0x2f2c059811d0522) (w 0x2974020403b939e 0xec26e8e090a92 0x47414889f1041e 0xee5e589cf0166))) (q (q (w 0x27fa020c54909b9 0x21e437b8f630502 0x3d8c2e885dd1086 0x1b5c0fa86f71416) (w 0x2cc5e583db13fe 0x83e2e88856823b 0x28d210dc6f71ec5 0x38f2148c41f096e)) (q (w 0x8722dec27115ee 0x101c20a85bd1ad6 0xb4039882b0522 0x1d5c679402d8c6e) (w 0x1bf44158d6b043a 0x29d41b588e48523 0x25e429285510fde 0x6c105862107c2)))) (q (q (q (w 0x29b422782b10522 0x2bac2ee85db0bee 0x1bfc43c88771086 0x32ec2e88f9f144e) (w 0x101c20484af1416 0x109c5a683f50802 0x286431b802d0846 0x86c4ff86d703ea)) (q (w 0x2cc5e5803b023a 0x33dc6ca402d939e 0x1b5c513864d0dfe 0x1bdc5058c0f1442) (w 0x86c4ff81f5005a 0x273c0598bcb023a 0xee2aa8f16805b 0x47606c83750611))) (q (q (w 0x278210dc5591c65 0x2cc01682918a0e 0xd614d8034805b 0x2ce1b781cf0795) (w 0xdae3a986270e0d 0x3f6a107c1fd041d 0x220443c87c9148a 0x17a602e84248b7b)) (q (w 0x1886817850f1449 0x171a380c55109b9 0x3b426e47578ab2 0x16140648522946b) (w 0xa141844a8f8082 0x3645ac4b87850e 0xe645e5c2f70396 0x346a607c36f0dc2))))) (q (q (q (q (w 0x1d2c3444c1b838a 0x367454780f68d13 0x15a2547c54909ba 0x5ba21dc4310876) (w 0x14144b3416f8c5a 0x348c200800c9893 0x33de37b8f6c99e7 0x37a2691c5491a05)) (q (w 0xfa45724d6d8f9e 0xb240524ae59516 0x36466c88c14814b 0x2c6a64dcc9b0165) (w 0x37a61b78ddf873e 0xdda6ffc67b1e29 0x1ac4229437785b2 0x3ab61cc8e569ccb))) (q (q (w 0x1ecc2b6870f17a5 0x1ec2794c7f50fee 0x32dc6c8466f8cde 0x305442a87d5044e) (w 0x1a7c11187fa996f 0x29544348c271a2e 0x1f8c2bc857f15d6 0xe7c1e48c230fba)) (q (w 0x2eda7b6c2db0382 0x2dca7bec4cf0dda 0x2dce3048399044e 0x3e127edc6ed12cd) (w 0x25a41ab90218e9e 0x3df44b285050a3e 0x25e4376896712ee 0x29343ee50298dd2)))) (q (q (q (w 0x23b4089857d2052 0x1bbc4af86e912f2 0x268a814c6ed12ce 0x32ac6c58a4f1b66) (w 0x25944bb874f0aae 0x3df6814818d1efa 0x3df44b486ed1891 0x40a600480f69efb)) (q (w 0x2b0a815c39912bd 0x340a561c7d50256 0x383c5ff8f051e2e 0x40be0f085ce9e2f) (w 0x19447a982851b29 0x180467c4f538dae 0x101c229896ca067 0xbf421e503587ea))) (q (q (w 0x2284561889a887b 0x3ca43434ac38e72 0x40de5758a551e53 0x362c4d38a8b1a45) (w 0x25a467b86f71eca 0x21ec5a44cf78a1e 0x29624580a49693 0x25a2245c50d12c9)) (q (w 0x12846814d238a1e 0x2cc27b2c4550a92 0x15d453b503987d2 0x143c7b2896894ef) (w 0x40f61d3900ea077 0x25d281dd03b0915 0x2eda81dd03b0dda 0x25e27b2d03b1eca)))))) (q (q (q (q (q (w 0x3d944b4503f8dd2 0x410637489749ecb 0x31267b2903b1891 0x219e3528ded10cd) (w 0x16a6f6c50f12e9 0x16e33a8aeb14aa 0x3d9636a887b1861 0x1cba0e8c49903a1)) (q (w 0x36ac6b844998d56 0x20e60248838a077 0x25d48048cf70915 0x340a821c7151efa) (w 0x383a822c5990b3e 0x25d480489691d22 0x21c2823c7151efa 0xfd42f950498236))) (q (q (w 0x25d4708848aa097 0x25d469187151efa 0x4022245c7151efa 0x1c547be89750df6) (w 0x257c1cc8eeca09b 0x3ec5208a55209a 0x3df44ba900909f6 0x316c8218e3f0e2a)) (q (w 0x1c547be89750916 0x390481a4e3f8ad6 0x25ac82190091c7e 0x3df44ba848b18b6) (w 0x1bdc8044e3f8e2a 0x390638a8f7d12ea 0xcd473082410689 0x17cc7a9821f0096)))) (q (q (q (w 0x48c720896d03da 0xe7c1ce86c711da 0x1cf439b8cff071a 0x210c5758a5510d2) (w 0x1bfc43c887710fe 0x410c804896f0646 0x25d42458c5b12d6 0x390671f87151efa)) (q (w 0xe6437f8a6f0e79 0x410c71f8e4112be 0x3df44ba848b18b6 0x1bdc5634a6f8e2a) (w 0x25d434a900914de 0x25a2537c7151efa 0x14342878965126a 0x122c38a8f7d12ea))) (q (q (w 0x29be53789790d2a 0x1712652c4311949 0x25a474884b71e0a 0x37b271fca6f12e6) (w 0x23b2720c7151efa 0x1cc42c783571376 0x10c4332855b1c7e 0x6e42458c5b2086)) (q (w 0x29bc4b98e911e2e 0x3df44ba900912d2 0x14344ba448b8e2a 0x259438a8f7d1c7f) (w 0x340c77189690aae 0x29bc74890470916 0x3df44ba900912d2 0x1bcc4bc448b8e2a))))) (q (q (q (q (w 0x25d4804848b14df 0x122e72087151efa 0x172214fc29f0119 0x1ff2624c5cd1892) (w 0x37b228cc5190186 0x158c07b47fd8dda 0x41141f18e0909b6 0x33dc47f83a711da)) (q (w 0x1bb42b5897912ea 0x122c4bb84fb0de6 0x257c2048009001e 0x2e044a04ded8df6) (w 0x22045638a390faa 0x1ff437f900f12d2 0x25b41d386d519ee 0x1bb437b897912ea))) (q (q (w 0x102424589770de6 0x23b402786fb12be 0x23fa245cded0242 0xe9c47f4ded99ee) (w 0x3a467f388649c83 0x3e6a55bcab70d39 0x4848244f0581e2 0x5460a88c889e2f)) (q (w 0x3e6e3768d2312e9 0x15e4340828f1cd9 0x403c67c871b19b2 0xe9c4218a451bda) (w 0x3c5c37f88ed10f2 0x137c4af83db07d6 0x375452e86fb12d6 0x340c23386f712da)))) (q (q (q (w 0x14942ac85491196 0x1b5467b896f12c2 0x25dc38486ed12ea 0xa3e26e8f9b109e) (w 0x15546914cf7954e 0x1bb44ba828f19ee 0x33de5458f9a851f 0x122e465848b1e09)) (q (w 0x40a25bcc55116f1 0x56c2914d23801e 0xe473c415b89b6 0x33cc52e84a11f5a) (w 0x25a4147890f1a06 0xe60af8cf70ffa 0x25a401c815f151d 0xe6147848b0ffa))) (q (q (w 0xa3e6b88c2b13b1 0x18f2245c0970171 0x1d0c6be463d8daa 0x1ff601c8a6e8e87) (w 0x19d456186c717cd 0x29145aa490f8732 0x3a4434f49d99086 0x114a537c6750c02)) (q (w 0x1ef2547cf2517b6 0x1c6c2bd898b08a2 0x37ac6bc87390e32 0x1efc3e48a551126) (w 0x12c480e4b558e12 0x30ae06c88d497b7 0xf8267bc6dd1ab1 0x3f9450f4d038042))))))))) (q (q (q (q (q (q (q (q (w 0x3f4081839a9ab3 0x7842ac87ec81fb 0x10146758dd48207 0x4fc6eb439b82de) (w 0x23c04d8191104e 0x3344376848d0252 0x30542fb867307ea 0x1f443e988510f2a)) (q (w 0x24141cb8b8b020a 0x16fc2da81b903be 0x17442aa85491d3a 0x18143778991044e) (w 0x2a4c3758a0912b6 0x1d0451341918b82 0x123419681a30732 0x30544ef8673021a))) (q (q (w 0xfd45208aeb0dda 0x78c1288ab90f46 0x1ac302822705b2 0x26444ad81911182) (w 0x16d42ac86ef1526 0x15542a48e9d0b7e 0x6462e086eb1412 0x277c06c83991771)) (q (w 0x264437486ed144e 0x25dc37283670dde 0x6462ac88e30322 0x15062a3842b0a81) (w 0x27422a3c36f11a5 0x26f22dfc9bd0a16 0x406449947418a1a 0x2e441eb47ed8032)))) (q (q (q (w 0xe2c4184ab98bd6 0x85655c82151063 0x277200cc0191265 0x16246f749338a1a) (w 0x15843974ab9829a 0x252c5b089da9723 0x35f62be8c2296c3 0x20c26f5c1c11189)) (q (w 0x17926f6c0e901de 0x14044ee43ef87de 0x348a736c9cb1bdf 0x39e626f84db0aa2) (w 0x3a462a485551d51 0x109a782c2d90165 0x3e6e1f18f17895e 0x2c527f2c3e91505))) (q (q (w 0x3f9e36586bf1c92 0xe9c37f8d9b0659 0x11445934d9b8daa 0x1b547b287190d06) (w 0x1c2438d85150e12 0x21e452288810fce 0x1b5437f887714aa 0x1a0e80788ff08ee)) (q (w 0x1c62593c12d0789 0x40261b683c30512 0x40662a4855512c5 0x3cca814c14b0365) (w 0x155c7d34f339eba 0x3b962c38ee49ebb 0x3eba7c0c1df1f01 0x157c64a4fa78aaa))))) (q (q (q (q (w 0x7ce0ef81f2992b 0x3023a3c6df0e8d 0x12a46cf40c19b62 0x197e31f865e9b3f) (w 0x130a42cc64110b1 0x76c3b244c385ee 0x36c62218fea8ecb 0x83a53ac6e114e9)) (q (w 0x11245bd420f8c0a 0x2e6e36e8b9a96f7 0x3f4a64dc36f1935 0x18341b14faf8dc2) (w 0x222e567888a86c7 0x3f4e504860313f9 0x2d1a344c4b70d11 0xb525a3c54d0b12))) (q (q (w 0x2be45ad42d586da 0x3fae253848c95f3 0x40d64e1860b1291 0x270260ec2711839) (w 0x41164e990438a02 0x30fc823cad90a3d 0x3b5e3a98ed6a093 0x62a826c2850bb5)) (q (w 0x2ec2827c55f070a 0xdd453450518e12 0xd1c1944a698dc2 0xe646a050538692) (w 0x2f6e0458bdaa0ab 0x2b0a714c5591c51 0x163475b50578732 0x295463186b69d6f)))) (q (q (q (w 0x2d743ee85ff0c96 0x1b5438483c5135e 0xe646958e1898c7 0x3ac26e50598396) (w 0x346e0e78d1aa0b7 0x26444c98e651309 0x355625e8d54a0bb 0x367a82fc4b51d49)) (q (w 0x7842af85cf1806 0x30a41f18ea49b3f 0x16146e150619386 0x141c4ea906120c7) (w 0x418a830c55f03c2 0x78428089d50abe 0x417e254905ea0c7 0x202416b849d10cd))) (q (q (w 0x38ec3d987910ff6 0x1cec39e870f0cfa 0x16a450089a519fe 0x23f41cf8a05014e) (w 0x27cc79b8dab1416 0x1d3c50386d90ace 0x162c2c78ea5088a 0x417c2e385cf0ad6)) (q (w 0x157c76c8eb720c6 0x219e28089d503c2 0x4184254858b0b8d 0x157c6cf874f140e) (w 0x40a500c86703c2 0x27542838a070e9e 0x219e43389c31402 0xd5c0e280cf112d)))))) (q (q (q (q (q (w 0x1cb450588fd109e 0x3a942b58ee50b12 0x22e42af89310b92 0x1d3c564896d10ce) (w 0x14044e18507140e 0x1284752489793aa 0x225c2dc81551403 0x141c503874f03de)) (q (w 0x7be4ea85011386 0x7bc2e781791c05 0x141c503855f0e9e 0x14044e184dd13aa) (w 0x3a920f7c55f13aa 0x1bb40f745b99dc6 0x2ac416f8440912f 0x19a45028c291e6e))) (q (q (w 0x157c3988ad30eee 0x225c50388671172 0x3cdc4738c5e8eef 0x7141cf89af0bfe) (w 0x282c3bb835706fe 0x24b42c7858d11fa 0x316c0f788671172 0x2bd444b8a071e72)) (q (w 0xb7c2208a0a8eef 0x23f450286f318a6 0x1ddc2e28f010966 0x2bd479c89f318b6) (w 0x7bc43388b90abe 0x383c2dc8897140e 0x25b22dcc1ef0abe 0x1b6436d89c31d4e)))) (q (q (q (w 0x270a36cc897140e 0x110479b850d1b16 0x225c503855f0eef 0xb7c3a28a0b0db2) (w 0x22e42dc8751140a 0x28042e348e790ce 0x239c47e81dd1552 0x3a92500c1ef0abe)) (q (w 0x7bc500858b0b0a 0x163c3bb88fc9403 0x225c50381ef0abe 0xb7c3a28a0b0db2) (w 0x22e42dc8751140a 0x7740b341ef90ce 0x28040f788e711fa 0x11c42398d7883df))) (q (q (w 0x16e61cf8d7c88e7 0x287a131c58904c5 0x1bac1b58a0916e6 0x277c2c7890486d7) (w 0xe2a36ccdcb1c3e 0x16cc2128a3500e6 0xfd454086390b6e 0xca43688cc309ee)) (q (w 0x3df437689df021a 0x226c3ea88190db2 0x287c5048d711142 0x15ac1cc8ee10dd6) (w 0x35c43758a088eef 0x219e2b587d51142 0x122433882710d25 0x5bc12f8b5b1d6a))))) (q (q (q (q (w 0x2a2c25b86eb1472 0x34d457c48978c6a 0x13dc5a689190d92 0x225c1fa83bb00a6) (w 0x206c2b58733096e 0x13943ea88a10fa6 0x3f74473c6350dd6 0xe643bb8867143e)) (q (w 0x43428089cd0b52 0x282456a8a1e8eef 0x34c06e802513ee 0x3b1435a866d06b2) (w 0x256c19f836b13fa 0x28542838a230eee 0xbdc2b58323136a 0x21443d487cd159e))) (q (q (w 0xdae4bb86d90fa2 0x277a35acd4d0f8d 0x3f7454046d98a02 0x26423bbc5a90c02) (w 0x277c08688678dde 0x1f5444e8eec93ef 0x28061cc885510a2 0x1a7c0fa82cb04c9)) (q (w 0xc7a50ac7fb0c86 0xe2c0fa8ab181da 0x10941ed80730bba 0x28542898e9f083e) (w 0x22843ea8dcd1922 0x330c1fa84e9043e 0x17d46768ef51f86 0x3df4420886308a6)))) (q (q (q (w 0x17443bb8fc51402 0x26444fe839909de 0x273431c86ef15ca 0x289c33a89b50a02) (w 0x287c3758a090dd2 0x277c4fb895b1dc2 0x1dde17b8b5889d3 0x2cfa274c6ed09d1)) (q (w 0x37124dac1d505be 0x22bc4e689f78ab2 0x25dc17b85710a02 0x1bb44ef810d067a) (w 0x256c274833b1322 0x2b562ac8dc2915f 0x22bc0e588e30372 0x29043ee89b51182))) (q (q (w 0xcf41b589771b96 0x26441cc86ed13be 0x2ef44ad84e90676 0x289a457c6ed13be) (w 0x22be45789778dd2 0x27f46ac825b1f7d 0xdac6cc8db30322 0xcf44e686e9144e)) (q (w 0xcec4c886ed13be 0x287c2d48fdd09d2 0x277c280895b115e 0x192c7f141918dda) (w 0x182411382db121e 0x27f43e8862d06d7 0x28241139055065a 0xe640c8810d0dd6))))))) (q (q (q (q (q (q (w 0x2b944fe44e99cb2 0x287c5048675196e 0xe640c88c4b0dd6 0x25da457c6e9144e) (w 0x19cc5ad44e989d2 0x3a72487c5d3182a 0x27f41cd8d8b0a92 0xcb43e88851121e)) (q (w 0x28241cc82271516 0x1bac31984b7144e 0x13a450f8fdd0dd2 0xcfc2d4893b021a) (w 0x6441208323115e 0x19d465b41919cb2 0x107c22c8d648737 0x273437686d889d3))) (q (q (w 0x37426141918322 0x1ea43e68acf0cda 0xcac261c7d110a2 0x22be3048c2c8db3) (w 0x219a487c5591b71 0xcdc62741918322 0x325c1a687fe90cf 0x1d843ae82fd0186)) (q (w 0x8c146884b0f32 0x210c2e88eb319f2 0x59e0b38cf28187 0xd360a6854d0a45) (w 0x27a23aec5491b15 0x2da4bbc7d50fce 0xb6458e42c98592 0x2bd628689cc93d3)))) (q (q (q (w 0x109258ec2d91775 0x17446dd4b73880a 0x33125dec6d70c06 0x7d469c4c2d874e) (w 0x193418e831f06ae 0x259c01c8978989f 0x259428785052082 0xa8c23186708073)) (q (w 0x314e3a58db288c7 0x2d72059c2df0165 0x14ac36282fd1d1a 0x3ea42b8867d0cf6) (w 0x1c241cc810d20b2 0x3da62dc1cb06de 0x382c5464bad975a 0x1faa69ac35d0726))) (q (q (w 0x102c6ae47af8f5e 0x19e411185f48fd7 0x193467b8c748cf3 0x18241138ac298eb) (w 0x312c375896d158e 0xe6428289691cfa 0x90419f895f0e12 0x15c24b6d03f1efa)) (q (w 0x25aa563c35d05fa 0x2d74325864d1fca 0x3df438485710d8a 0x3b2c742823092d7) (w 0x1c245208a55065a 0x109402e8c6a9a73 0xb2c45584b91f32 0x34e43ee83c9136a))))) (q (q (q (q (w 0xf4039896b06da 0x156482d8db91062 0x1ba44bc8c5b1196 0x25bc5638bb70c72) (w 0x434272869512c2 0x3df44b6894112be 0x171a4a0c50512d2 0x156425c8bdb149e)) (q (w 0x23b647684e5176e 0x293c47683e710e1 0x25942ac905b15aa 0x72c45588cb0a02) (w 0x25040dc81d50382 0x1bbc272850512d2 0x1bbc815897887cf 0xca21f3c3e70dd2))) (q (q (w 0x239c3b883f517d6 0x21c63a9856b112e 0x14942ac8c551f51 0x21c46248db30372) (w 0x257c19f810d0732 0x41043778e7d12f2 0x1bf47be8715176e 0x25cc3a984e50b52)) (q (w 0x97c75a43e787ce 0x1acc33982f090e3 0x2d743ee864b14aa 0xe4c1ae8709078a) (w 0x232e1768fb89157 0x2d6a473c1dd1801 0x21c45a648ed890a 0x1ed222cc45908be)))) (q (q (q (w 0x14e469d40d581aa 0xf9e1f38fda90e3 0xfb44a0c079084d 0x25a4285803887db) (w 0x356c414403987ce 0xf9e36e836d05a6 0x1f024afc39915cd 0x77c05d47c18112)) (q (w 0x25a601c8e3e92c3 0x1d5c2e385252021 0x141c3fe896692d7 0x25a44b2803912ea) (w 0xa8e1518c128073 0x182c6778d310659 0x22043ea8399044e 0x16540ee87568ffb))) (q (q (w 0x2f34165802892cb 0x25a61cc900e92cf 0x34a24b6c75115dd 0x17ca4b7cbf31ebe) (w 0x18344e9497388e2 0xd9c543830c92eb 0x156c694497985ee 0x43c3b34a4f8a96)) (q (w 0x1d8417e83291072 0x9c10287990f3a 0x2bac2ed85d9050a 0x21e443b87d51086) (w 0x2dba087c5d11102 0x16446944205889a 0x3f9c561479d8b0e 0x343a543c399044e)))))) (q (q (q (q (q (w 0x5cc6bf4ae781da 0x2bbe04e81db0366 0x169a578c75115e1 0x15c43e68acf026e) (w 0xda417b83991c5a 0x25c066880e96df 0x2de45974bb7835a 0x6ae045809f0356)) (q (w 0x2de62c48593165d 0x2fae090811b101d 0x278c2828bf393a6 0x2edc0d581b316f2) (w 0x5f4043808b03b6 0x1664597417d82e6 0x14144e941ab8b3e 0x2de44f18bb78356))) (q (q (w 0x141456a89e29803 0x27460081af17e6 0x3afc1d7834f076e 0x76c494817302fa) (w 0x5f6043808b0112 0x17c057c0af0919 0x6d420682c3058e 0x203c0a681210026)) (q (w 0x21c0ed82e9030a 0x22c0d5809d02fa 0x5d45f581ae869f 0x22c0ed81ab069e) (w 0x278a0bac09d010e 0xede2ac834f8a0a 0xafe25482bf0175 0x203c009804f069e)))) (q (q (q (w 0x76c04e83b705d2 0x534045808702fa 0x2be02980ae881b 0x2bc02f847d0175) (w 0x6d416182c7057a 0x203c0a68013081a 0x76c1db82e9030a 0x2740be80870116)) (q (w 0x2eaa163c17513a6 0x2de41a742e98aa2 0x22c0ba89d3058e 0x274c0a88d2082eb) (w 0x2edc0a581af0a0a 0x52c0c2855913c6 0x22449481750506 0xba4597809f010e))) (q (q (w 0x54604581db02fa 0x274c28289f713c5 0x5c40ed81af0242 0x544075880f012e) (w 0x5460458c01010e 0x2de40bac4fd13c5 0x6ac4e981511382 0x6045d2417d8116)) (q (w 0x2cbc141880f15fa 0x24a404f809d012e 0x5f4043808b0112 0x274c15f81748303) (w 0x2cbc4078121009e 0x6d40a681490506 0x24a40c081b32052 0x21c045808903b6))))) (q (q (q (q (w 0x5d60be81511382 0x278c09084fd13a5 0x2ec23e84a900be 0x5b416182bd015e) (w 0x24a41d78ebf0506 0x5b628089d2815f 0x9ec1a981218242 0x24a41d78ebf015e)) (q (w 0x53409081ae815f 0x22c0ed80af165e 0x5d40be81511382 0x46c0b640af8112) (w 0x2bc4078149035e 0x21c0a889c103b6 0x5fc29140af82fa 0x69c597880f019a))) (q (q (w 0x2bc0d4809f012e 0x22c043817d02ea 0x11dc34c865a815f 0x28c439c83c3172a) (w 0x1f2452a87df1126 0x2ce2066c7bf159e 0x165a090c7c912ee 0x2fbc5e941518b3a)) (q (w 0x5d617f843c82db 0x1b62078c0f114c1 0x130c741417d844e 0x31c42b6417f85ee) (w 0xeec0298b4c8303 0x5f20d4c4b715f6 0x16241a6417d85ee 0x6be0758c8a8357)))) (q (q (q (w 0x331c0d780f11061 0x8ac59682b8835f 0x6ce1d282b30d02 0x294419582ad1cb5) (w 0x155455342ad85ee 0xae63ea8c988567 0x132215ec405083d 0x14421042bf85f6)) (q (w 0x21ec31e42c380ba 0xd3622f8670858f 0xd3e30e84071ac5 0xd4e200858b0919) (w 0xb1a1d2c50d139d 0x39ba1d7c6db06ea 0x1d021dbc03916d6 0x100c595440d8a0e))) (q (q (w 0x173428e85ce887b 0x144027833488bf 0x1236339900e88fb 0x10e2261c28d0611) (w 0x141c4ea44c98056 0x15b628389d089fb 0xf2a2cbc50713a5 0x142c4de459d9c36)) (q (w 0x1f7c3658e468c7b 0x14044e4465b96be 0x1d063658b948db3 0x27ba43dd04911e9) (w 0x14044e849778322 0x2b563848fae954f 0x21ee4de887b139d 0x233257dc5011301)))))))) (q (q (q (q (q (q (q (w 0xc3453480cf02ba 0x36e482d838a95fb 0x2cb625a85ce9657 0xcfa5b5c6ed1301) (w 0xdb43db433f8606 0x1b443648b0296f3 0xc32581c3690dc2 0x1f2444887418e82)) (q (w 0xda437088151026 0x1bb4280894a9027 0x2cac25c87ea902b 0x2eae2c78f009123) (w 0x2ede469850111a9 0x2fae0fe8acf1f39 0x2e6e5f585251735 0x277a5f5c50513b5))) (q (q (w 0x79401c4bef8a0a 0x2fce4cb89de83cb 0x1b744218a451679 0x15340064b3d8c9a) (w 0xda48244c018aba 0x14943258b109827 0x1f7c4498c31172a 0x1c2425b8acf0f92)) (q (w 0x7047c94b1186d2 0x316e28289bc9893 0x31ae46980ef18ed 0x40ba638c50b18b5) (w 0x3b41904c778abe 0xbdc0fe88569917 0x210c5228b749933 0x169a5bac64d0dba)))) (q (q (q (w 0xe3c5634cef86d2 0x45401187669a1f 0xc2c1868ec51d2e 0x1f245a1832b1a16) (w 0xbdc191814f0faa 0x34860dc8570822b 0x3f7a69cc3970ae1 0x295470c4d4d8732)) (q (w 0x2f765ee90509ab3 0xcb2553caa7137d 0xc8c0a7832902ea 0x4c00b84be82eb) (w 0x12fe2ad8557001a 0x19344ec85d71679 0x159446a45d7948a 0x92e086824a9ab7))) (q (q (w 0x25da6aec36f20b1 0x2fac4f54bef97de 0x35f6758895a97d7 0x35763848d5d11a9) (w 0x1f9c6cfc2db1799 0x19340e58b5c9b57 0x3f444ab88c90dba 0xdbc46a4dbb929e)) (q (w 0x36ee6be8dba9c17 0x2ec05a82950119 0x386e0098ff0852b 0x2eba71dd00713a1) (w 0x386a122c2450ca2 0x2ebe2ae8efb0a9a 0x2cb270dc0171c35 0x1c3c4164b2d83c2))))) (q (q (q (q (w 0x1f3e3e78e189c7f 0xe6436886c90652 0x396629d8df29c8f 0x24f272dc2cb1775) (w 0x235438486dd0732 0x3a32737c9d313be 0xd9c5e54e7d8cf6 0x3a961ac8b589d3f)) (q (w 0x3ac62a785611c35 0x3ad670f8a7f0cd9 0x193453487c30e39 0x276c4e988d518aa) (w 0xf5a75bc30313be 0x136c6ce85230192 0x1c243e78e2c9dc7 0x34562988d148f9f))) (q (q (w 0x4022776c3691a99 0x1f2406687df1126 0x28f429a8529159e 0xda43708323029e) (w 0x9fa066c3990e12 0x1f0c2d34efb872e 0x2c923e1c6e10e32 0x35d46e587cf0d32)) (q (w 0x1c24370810d06d2 0x2c961ba87c28f9f 0x172449885871c35 0x3645924931965a) (w 0x3ce619e8038964b 0x149429c8d8b12fd 0x2f4c44c8a450e36 0x3e8c4c986e10e12)))) (q (q (q (w 0xe44c3898d119a 0x3d7e37585e10dde 0x1bbc4c2836f19a5 0x3e4e37789929efb) (w 0x3e44614f7d9efa 0x40cc1ed842700f6 0xdbc36e864d0b6e 0x282c4c989ff1b6e)) (q (w 0x22e27ccc6390dd6 0x388a7cec07b01f2 0x29544228f990c8e 0x224c443888d0fce) (w 0x15ac0c88f5f1efa 0x1bbc4c64f5f8dd2 0x334a7afcf5f1efb 0x3e8e3238f9994ae))) (q (q (w 0x236a7afcf5f1ca5 0x3041cc8c551796 0x64401c86e10dd6 0x22c451a88729f5f) (w 0x10946b1807b00e6 0x391c28084f707ea 0x19d44da8d5d021a 0x226c40c88a10fce)) (q (w 0x27ca40cc7091522 0x291440c8c4319a6 0x16dc2d98a911132 0x3ebc54985e10dda) (w 0x18e42b586eb0e12 0x109240ccf5f0322 0x28d41c58073158a 0x14044e7802d1986)))))) (q (q (q (q (q (w 0x1bb42db85b313c2 0x2a4631c833d1526 0x230c5348a8501f1 0x241a542c36f00f6) (w 0x2b163ef85891456 0xf8c24189d91c36 0xdbc213842507b6 0x2acc44289069abb)) (q (w 0x3a84461858905be 0x273c5428d5d0972 0x2a4401c82f71e26 0x282c31c86010c9a) (w 0x25f44e748858dd6 0x230c3ae82df039e 0x2b120e7c4b91d42 0x120c4e78e1b173a))) (q (q (w 0x109c21283e907ca 0xe417b8a85039e 0xdbc44289ff0bc2 0x18e4374881911ca) (w 0x38920e7cf5f0322 0xdbc45088198fce 0x288446f8399176a 0x15ac3748f5f039e)) (q (w 0x1ec46741cf8322 0x162445e849f0972 0xb2c0dc81d50b26 0x36fc1e183c51202) (w 0xc7407986d8893f 0xe419e86ed13b6 0x1f9c24f835706d2 0x15ac1cc8bb51142)))) (q (q (q (w 0x6443748a211efa 0x1bbc5b5449f839e 0x1bbc5728984910b 0x334c44285011caa) (w 0x64424f8899148a 0x2f4c3778986910b 0x127c2b586eb110a 0x1ba47c981910e12)) (q (w 0x10941fa905c910b 0x1cc3778e230b6e 0x1ba431c8a930bc2 0xd5c5178b1f0716) (w 0xda401c833d039e 0xe2e24f8191110a 0x3ab46ca897b08c1 0x210c1cc86dd0c9a))) (q (q (w 0x2a442dbc6471132 0x221619e86390ad6 0x270c4bdc50113a9 0x329c8228885145f) (w 0x2a4c2f086ed0b66 0x221637486eb0072 0x1c72542cf991769 0x29144ec830d09aa)) (q (w 0x29b226ac6e1159e 0x14d478a8259173e 0x193438e8b6d0e8e 0x1f2451e4a918c02) (w 0x219441a8a911126 0x53c26a87cd109a 0x193417b86e10646 0x97410086011432))))) (q (q (q (q (w 0x13561b486eb1416 0x211418689272065 0x249e449888d0f92 0x230c02b84b91e95) (w 0x1cc16582df04ce 0x1a94224825880af 0x373c2eb4a918d3e 0x2a4443688650f92)) (q (w 0x1c745b6870b00ae 0x15645958927172a 0x7d410084d5139e 0x2a14505860104ba) (w 0xc8c0a786eb0c9a 0xda417b86e10c72 0x241c2c789e080af 0x135617b85a30a02))) (q (q (w 0x2b94493cbc11565 0x29fc26a4a858dd2 0x27fa26ac6e9147a 0xe2c4428057150a) (w 0x1ba42b58191093e 0x86c4e14a85839e 0x3f7c4f980cf01c2 0x15c54280c10732)) (q (w 0x1ba4375888506d2 0x127c0e781910ad6 0x164c4b740578716 0x387c45988f703be) (w 0x22843f387d5136a 0x26041cc86750e7a 0x15ac4ed89e113aa 0xe2e6c58c5c839f)))) (q (q (q (w 0x3d246e5449f8aae 0x270c4e788858732 0x140424f89c912fe 0x2a4c01c86ed039e) (w 0x1bac02b874f0dde 0x1a4a02bc56b0dd2 0x97c0f18ec30b26 0x39c41dd8a3900f6)) (q (w 0x1cb455581791a46 0xfca0bcc55709ba 0x2b7466b8b4d0cca 0x103c2da800900e6) (w 0x5e433584830352 0x312c31a86eb0dda 0x2d7a0bcc7531526 0x13544c941cf8e12))) (q (q (w 0xd5c43d81cf09ab 0x3aec13383550596 0x5e40c8864b0bc6 0x443768a930072) (w 0x28e402e8635169a 0x1d4c6db83b900e6 0x179a1aac0570dd2 0x14841aa86bd04aa)) (q (w 0x312c1f980130b12 0x2d340048753096e 0x95602b863500e6 0x2be435e82c115ed) (w 0x28e412a83e508b6 0x18d43758073169a 0x15c0bc84b70ea6 0x36dc26a42558dd2))))))) (q (q (q (q (q (w 0x1d4c549803906d2 0x1ba402b81790322 0x1c247ec873686ab 0x15ac1b4887b06aa) (w 0x5e40c88a930072 0x15c3a986ed0dd2 0x9e41eb80170b12 0x19cc349864b08b6)) (q (w 0x358c12f8ec31b1e 0x9541dd8a39083e 0x312c25b86e90dd6 0x15c31a87530dda) (w 0x28e412f8c1084ab 0x10c424184891aca 0x11646734279896e 0x173c22f841f1ac6))) (q (q (w 0x1bb412a81b90352 0x312c13c84b70dd6 0x6a602b86350ea6 0xb0413886711b1d) (w 0x35945ad8af704ab 0xe647a34279896e 0x2d321aac70916ba 0x12dc35d8af904be)) (q (w 0xee412a86928773 0x120c54580731232 0x6a437688970776 0x1ba43758c4b02f2) (w 0x15e02b87530c6a 0x1a7c3fc82851315 0x21a43438e851b2a 0x223c54b8a55108a)))) (q (q (q (w 0x41445338887111a 0x193433a86b10ba2 0x35da0bcc7090c02 0x6a623886870fee) (w 0x285212acaa11369 0x16dc27885771922 0x309c10f86dd0ba2 0x1ac43008ced1e1e)) (q (w 0x227443488991086 0xee638486751c32 0x18046714459867a 0x152426d44d58ba2) (w 0x1486280831089e3 0x109c75084f1124d 0x249a278c6e90c72 0x23b465d45b58dd2))) (q (q (w 0x28e46d985490aae 0x178e31c8753096e 0x2e54224870b0a7d 0xe45e686a519c6) (w 0x9a4133833d0596 0x223c2fb8ced043e 0x211c3f38aeb10ca 0x40cc42488411086)) (q (w 0x18042e886dd0c9a 0x25dc3a78a948cd7 0x16a421283f50cd6 0x26e43758a0b0c72) (w 0x2884267802d1432 0x5563a781548cd7 0x1b74326877f2065 0x230c16f81550322))))) (w 0x180424784b91d42 0x19c63758a0b1442 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1966243),(14,3984960646211910934569),(18,886396201694690895436865437737),(20,7674638256168252850309),(22,139649050722388),(24,547232369144430752099806093448),(26,108312969576589),(28,1474612),(29,9445818456958840709280),(32,123709756711060),(36,13208337187768711176199),(43,136904298979497),(45,124826276857169123924820030),(54,2150079032935904588249800676261892),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(76,62870636662084321626095751),(80,68009715161149554038136982),(82,131402243891334),(87,8412431456273702166628),(89,1441220607818833937),(96,4686036006804967055413),(97,2556434542301248728372048908394462233072836346617652224006),(101,103914654621847),(102,314474552821509701708244508725),(104,32038969464750270773895174),(106,262468980437398880948345544710),(109,1116978477548609557),(113,93997782959210404992327709),(120,14295474309),(124,175929444237329),(126,32038969473756370651242500),(129,1153045213960446097),(135,2311090086997322888444202589336553335292959058693579931679),(136,1396163717401862163),(138,8782570592510548355729655484293158),(142,1387177408263913501),(144,130870499897164874715144233),(146,36574286156398626024751140),(148,117659959279767),(149,3449191),(167,1491011),(168,9408956492909435781240),(170,1139547610023706843),(172,11363739317949035880468),(173,549711876443420927077513339014),(174,123709353599124),(176,708130115659372115451963482134),(179,557140121105158535093331165341),(182,945894393560867997995703713862),(183,1121522215592526022),(186,767554863178799545422083964932),(187,1135028614817218715),(188,2576175539736601699333122248376406),(190,3800484172986658922518),(191,3800484176835083935785),(192,2576128492272046993798201084141572),(200,138555177050236),(204,9445872508401713119451),(206,175928370511920),(210,557121078272726585324201902213),(212,32702493081595716784536512223674069042535340761154),(213,123709756268701),(215,8855437072709656502429),(217,8620910540316525224013882622099503),(222,13577312605488242360361),(227,572025878662783007),(231,4686036004052832485408),(232,106389641527148872808505361),(236,1441205211099373585),(242,1026874047126208553),(243,421967749017621098016838501415330152333316),(244,1013406683718885509),(245,125359158239381),(246,13208413752811003355174),(247,1139537164662710374),(249,1013430876867125393),(258,14020088513050675093573),(259,10773348923201055662084),(263,31133566403653505653219348),(264,828761848849604741),(265,1031425481885720733),(266,594281345004088332439992287366),(267,810742502202318980),(268,1026915284316102788),(269,1031448024021442708),(270,1026919682631049348),(279,10846928735012546469894),(280,262474118076930293647676858374),(285,7010591510958125006983),(286,1035923583082487942),(287,1035927981531652230),(290,59152998851748664614266525761457676297),(293,117658347823127),(298,1400689310684340241),(300,279808000370424893023302664236),(302,37783101291044111051563044),(304,13208422760010325221414),(305,9445746396066267529375),(311,1806001728584532012),(315,67402300461503032393654310),(316,42540448221151261597998151962686292172),(318,33249260523574189116170278),(319,4611965271844411670550),(320,206716307046501),(321,102266259734690),(325,6247705149970195509013553187291140),(327,63477898356985088577031112086896042078),(328,139652339056761),(330,515044717463179285298995593348),(331,1153060604975915181),(335,918838238302544004),(336,1139547610023633080),(337,130302598029444),(342,421967749342159459622661977496996930535428),(345,123709353992340),(346,13208337187768711503919),(348,1950104272545177622),(350,1044949476652384391),(351,126035018222850515277357075),(353,114362363994247),(355,38388007003782237519675452),(356,72240992360238507778736264),(362,175930249420817),(369,1139537711398051893),(372,66196547783641049131622548),(376,210015244632123),(377,943345372953688209717109497897),(384,14646976032994075500562),(388,1387141674136010772),(392,139654687866966),(407,888879335660382870523494055958),(415,101717040758837),(422,1135037413527888044),(423,1085494518219407493),(425,8781663607213365256334),(426,5152182697259080076888972078841888),(429,13208337187766362595375),(433,7646782895130054720405976321114141),(437,1052319159539291687197358874665),(443,4686035992507154948113),(444,307041168527758110209454997532),(451,626466878998967003451604852893),(452,1116972980930379863),(453,1153060608935690453),(461,38387564200851425773150249),(464,1720444884026351671),(466,139652204839033),(469,311992928758686608703401328670),(470,860288146021327007),(471,38388007003777839204311069),(474,1860056473280430135),(475,116560313417749),(476,315812612174575644729300502540090056654903),(477,1035950524204638342),(479,93091826531820773950365716),(483,89620802142363),(486,76171182117838039444594852),(488,123324527485173324740878398),(489,1711436585126035509),(490,572025877991653407),(491,887298196832829572),(492,896305396087570564),(496,1459212463857246212),(499,4612235513110284541984),(502,1044961021591363717),(503,8707908163813171175630),(504,136353669636180),(505,1026937276964839556),(510,1468220762757849094),(511,391846156621488159),(518,14363033721),(519,1035945575865442438),(521,9445746397716004716700),(535,15053020595190753755202),(537,923326993851793540),(538,314473344264642960957980794909),(539,3210012724991399206944),(540,932334193106534532),(541,1135030266232430748),(542,1085494518890488004),(543,986377388634980484),(544,4686017994055792066591),(545,119860593524899),(547,37783433336941040001228877),(553,13208440776058035019846),(555,623994323909329234525431701700),(556,2776758589330776658346582773108333449946087479),(558,13134545706772720951337),(559,1153045214363517088),(560,38388006967746293205024816),(561,138554371768461),(565,13577312602189103489072),(567,1144046262788169905),(569,1720444885033148487),(574,855785096552194183),(581,62870636594538024132509831),(582,8818115693113439486014),(588,9482765997098351075516),(591,1153060608935731413),(597,175925014814737),(598,1080987620258488526),(607,9335065932723857768561),(608,1693419988130340905),(609,11363685274753373151252),(612,7637681711578803675270),(613,11363649242107862032389),(614,15052948535398095282194),(618,37783101291044113199169589),(628,8560316192426536075462),(631,38387564200851427450871861),(632,9187491966386997100670),(634,9335115467920302899349),(638,126458199482470),(641,262460819671553603842240454660),(652,2150170652589545835751205056823317),(653,126035128804232467466305562),(655,175930383761439),(656,139654687866965),(671,2150173130585465956269840052797468),(672,12839492374438441811996),(673,2515281263158786803703400460992540),(674,2515281262251981731506388558430236),(675,954848891298807869),(681,1139540462795194525),(691,1139536613564719249),(694,123159664599136),(696,2287666511357552099350),(697,14093884491595690663998),(705,108210667240147478122979360),(715,125358687854692),(717,1148538315798208669),(718,34156213174242234534854688),(721,170427993702431),(722,9371954918371362455710),(723,11363757332347545362452),(730,16711843966),(731,38551344259591753506994690251475894327),(732,4685968438513214160927),(734,933476915768205935779273678868),(735,123159665344598),(741,5192910944804508034723052925460600),(747,1032506373524700886170258415676),(752,1121522216397611177),(753,345768261901667567533568104792569565741182),(756,1044949473967538311),(765,4685936917164583174191),(778,9298240004618901397700),(780,74961259836229473207877752),(781,1400689311288770622),(783,68010121088617062100770900),(784,17046683745),(785,136354945024120),(798,117661972045910),(801,3969690555134157295794631275832246199942234148),(803,14093884498193834369118),(804,13577312604388730732585),(813,6510963002844841086945077695348756),(814,13429788193594314162220),(815,37480722248663321169739820),(821,23204115262113762173769350937845618495966350598212),(822,11363649242107862130708),(823,487302628465918862921509093492559708536876),(824,5152348606010939618684446069006404),(828,108203030288100962167283753),(833,21104030033901339282340340698035241020),(834,13503584177088541343790),(835,886463599641382996314285588558),(836,9408924972660920426672),(839,1144046262788341934),(840,1144046262788145329),(841,1144045712428351662),(856,13245334270803194994789),(858,1391629878520086536),(865,169330361147421),(870,2292174746032384111996975356108806),(873,10920940922624901677063),(876,131955623329879),(896,120410818715796),(898,38388006967745190941876272),(905,77380587593332631719485585),(910,1711436585126035516),(912,11363757365882650009629),(917,38388006967746290587762729),(928,940927521757207830731604533268),(929,1148557009375371469),(931,1711436585126027349),(939,8302034749398522790045),(942,125909182669013),(943,1396185707164516383),(944,1751958533056086060),(945,1787965337157812228),(946,549700692145365843257385468049),(947,1823994134176776196),(948,3318039),(949,1842008532686258180),(950,1616862088905768998),(951,126035128903311657187844116),(952,12655038443398636167190),(953,3514653),(954,11843318661460032880688),(955,35061136435335603819905044),(956,19948751844240868136501252),(957,1441220606745362485),(958,3481873),(962,3449113),(963,3514649),(964,3547417),(966,3318043),(967,302092432050332777926875299860),(968,262470492037476332793191841836),(969,3547421),(970,3514655),(971,3547423),(973,3252517),(974,9408852910117939150934),(976,3252519),(978,1441214007326769193),(979,3449129),(980,3481897),(981,3547433),(982,1769972931565568044),(983,262470492258846274375257702404),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(988,1153045214430224529),(990,14942340130748496445506),(992,72845455256526777952116878),(993,37783433354932895636430868),(996,3547445),(997,2924855),(999,4686036006803893313589),(1002,3547447),(1003,16644735073),(1005,1288081174165708814),(1011,3547457),(1012,3187015),(1013,1044962121102794887),(1014,15369674915),(1015,3318085),(1017,3219805),(1019,3252551),(1020,3318087),(1021,279807395833728110513388732462),(1022,933473892936837314568285249577),(1023,15385134060406556999730),(1024,14610298737421724516418),(1025,3318097),(1026,3318109),(1027,3318111),(1029,3456759802610970293228846919682433648594952196),(1030,756685010740740136),(1031,1026900988382969956),(1032,3416405),(1033,1535796199658266644),(1034,136900472643624),(1035,2810177),(1036,238048428654621),(1037,3514711),(1038,1031433179473846441),(1041,954843394345042004),(1042,129757741613093),(1043,1134987379439861884),(1044,14020088513050675290157),(1045,1143994578694602878),(1046,2150173131189928875084353894891550),(1048,131951194325124),(1049,963850593599782998),(1050,1396172513025081391),(1052,886458763716739102561779728391),(1053,3514721),(1054,819735405523927094),(1055,13023973324872827199510),(1057,3416421),(1058,3449189),(1059,3481957),(1061,59156568563266547544185103954687098884),(1063,139103322153108),(1064,3481959),(1067,257522057164172478927826354196),(1068,33854018585804027250196524),(1071,1035908187637710950),(1072,421967749342159459622661963987299036446724),(1075,824258248953725061),(1076,3481969),(1077,1008886589873487968),(1079,15237560107816880586802),(1080,314474553190377011044069670941),(1081,657604719426961424),(1082,4422080338314117699579800034803847),(1086,1153045214429700129),(1089,4464634540573118038048),(1090,38387564200847579160174645),(1092,716158662482231443),(1093,8458022326779394266463513256206342),(1096,574474001996524934583878295665),(1098,3137905),(1105,85771570913308),(1107,38387859407305048609521695),(1109,5192893615759135137032032951427104),(1111,111225861386506744732450857),(1117,2150158270771006118243477641109550),(1125,1085469776657268881),(1127,62871706577752443885592712),(1128,419247152002633912475140212974032112369668),(1134,1396149973305188390),(1139,9445746390018416697501),(1140,124826276857168573564903465),(1144,9335137994716411764893),(1145,711649014467035166),(1151,4686036011203080994878),(1156,127548785221701),(1158,1693419988130340967),(1159,123709353599109),(1160,959367887847751827),(1162,419247152002633912475140212972383449022470),(1163,59544208847036598541131836),(1164,1085493419378909320),(1165,13245334269153927553118),(1167,77078319244940828349309135),(1169,14020097521897922011165),(1173,1153060607123488925),(1175,14093884496543895789647),(1176,633902377990565719612000018577),(1177,136353803845717),(1178,9408979020254294057173),(1180,1860056471401062438),(1182,4612235521360111583261),(1184,1044949475913965701),(1187,8412544059460069523593),(1194,14020088509751603486811),(1199,11806488217657130016797),(1200,68009751991578509574258824),(1201,1117012568181407864),(1202,9408852904619977990301),(1203,792344495188874540259801538589),(1204,4686036011203483729975),(1205,63142893891654086006035815119174213748),(1206,76473450493253093336817872),(1208,8302003224201131188381),(1209,108202919607636519910367311),(1210,8412679134459850465366),(1211,138555176222816),(1212,287220829493792815807532867604),(1213,126458199326805),(1214,4612068853535994019869),(1221,1819524075560099884),(1227,563012082606710825),(1229,139102516707485),(1231,1148541615004549255),(1233,9445872508401713119436),(1235,1085493418707820751),(1236,314474553374984092509960724574),(1237,4464580473187998277652),(1239,4464634540573252354080),(1241,1116972980930379896),(1242,1441221707330674705),(1243,4464580469339237646365),(1245,38387859407305049414828063),(1251,1441220607819104301),(1260,126035128867289459990233148),(1268,31434358890913976117501960),(1275,1013431976244519057),(1280,1616862092596797462),(1281,61147003104702867452716371966354128924),(1287,933444573054567718107344601165),(1289,114852565098911131708858428),(1291,4464634545523873267729),(1293,1139543211976859805),(1300,10604380193),(1301,1441184869798633501),(1302,76473708738652473339125813),(1303,126458200227942),(1304,1720444885033271358),(1305,1044962121035686024),(1306,120960574726291),(1307,136354475212887),(1308,1085491218543353992),(1309,2353039321721917269672125079879748),(1310,1387155418501275701),(1311,3383639),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,14093884496544566927422),(1316,7748667831708851914846762539794462),(1317,837758051981418645),(1318,1860056471401062422),(1319,9335065932723589333078),(1320,1396149973036736534),(1321,38387564200843728721977375),(1322,3383679),(1323,3137917),(1324,38388006981251043833643039),(1325,846776247090577545),(1326,123709488226454),(1327,1261054626854256648),(1328,14295400581),(1329,14295670917),(1330,38388006967746293205008432),(1331,2535603292889062664220725840937040),(1332,1387177408264028189),(1333,8744711522236567945300),(1334,13208364209916567396422),(1335,314471832996706020120186093616),(1336,3121473),(1337,10920981455021548027940),(1338,15385147558008749203492),(1339,314474552489432272435614580767),(1340,77078356079878331919204533),(1341,123153356210272),(1342,111225640025578959729721392),(1343,2548021),(1344,140754199969961),(1345,129757741613225),(1347,38387859380283454536474665),(1348,18740564052032768300023828),(1349,15101239501),(1350,14020088509751603200059),(1351,38387564200851427920756767),(1352,500914421643819640010615308132436888911916),(1353,140754199945385),(1355,13208337187768711651407),(1356,1148557008301629628),(1357,8486529217774857560160),(1358,1441221703773716511),(1359,38388006967746293205008422),(1360,2629943),(1361,4685720720192743718944),(1362,140754200436920),(1363,123159665344608),(1364,1139531116677685405),(1365,1153054010859290784),(1366,36572293687334791498874900),(1367,139102986403949),(1368,959367887847719059),(1369,16711139414),(1370,1139534415749677217),(1371,13245271212161739063376),(1372,68010157743385838343037070),(1373,9335137994716412084412),(1374,959370087072440467),(1375,968383332164452484),(1376,140754468700221),(1377,314473646274736963220564008998),(1379,4611965274043569143830),(1380,1153060607123431581),(1381,139102516387988),(1382,9150409306713055330424),(1383,3416373),(1384,9445872508950931939516),(1385,9445872508949925167261),(1386,572025879400980511),(1387,6789226074075533926550),(1388,3137857),(1389,210560637861920),(1391,3449209),(1392,139650191056927),(1393,11363649242107258052628),(1394,9298280541413594374357),(1395,9298118379386046562428),(1396,959367336615452819),(1397,3383655),(1398,1720444883154198590),(1399,4888610422728648514998616997470353),(1400,9335137992517187403981),(1401,139103322152981),(1402,138552693194873),(1403,1144045712428294318),(1404,633901471333153050184327495877),(1405,117659958681654),(1406,51179841907297550205214891659944697906),(1407,38388006967746290587664416),(1408,1387164214124453908),(1409,563009332619681812),(1410,4612235510911798231069),(1411,15237906878391454023718),(1412,11400650854583918886972),(1413,309521886338902304169849552916),(1414,115466288296764196480933943),(1415,117111746961556),(1416,6267898465674821210111801543262261),(1417,3121463),(1418,1396185707164614694),(1419,11807303344999421444116),(1420,4685743240939793858592),(1421,38388006981251042155921440),(1422,18740379530543337849405457),(1423,846777897163399315),(1424,14020088513050675388461),(1425,127558718496932),(1426,4612235516959246426141),(1427,1441185969645740053),(1428,38388006967746293205286953),(1429,990909026547056753),(1430,9445746396615486447761),(1431,1026940575633997924),(1432,9298240004618901356740),(1433,1139514621721690274),(1434,15385147574505182036028),(1435,8117288054694580748349),(1436,11363716799950899028004),(1437,15385147574505182167100),(1438,126035128889807458127020068),(1439,1441221703438303264),(1440,9445872508950931742893),(1441,1396149973036736550),(1442,1139543212245655728),(1443,9445746396065931976861),(1444,38388007003782237519675484),(1445,1396185707164639270),(1446,1085495068646211720),(1447,1387177410411552821),(1448,8855464076159572877366),(1449,8855400994427634491478),(1450,51344007512732112081928407584877281324),(1451,4611965270744698748960),(1452,35061136435334504106950676),(1453,633901471333153050184327495884),(1454,37783433390988081404280864),(1455,4612235516959112167456),(1456,732933046702085125956226564104),(1457,8302034746649542385821),(1458,14020088513050473570349),(1459,14362632313),(1460,123709353918621),(1461,136901412175926),(1462,1711436585663037499),(1463,572025875844210710),(1464,175933739221024),(1465,1044949476651892871),(1466,126035128889807458127282244),(1467,851279847053607069),(1468,15089999660526044921902),(1469,2515281262251981731508037960089628),(1470,101167217877140),(1471,1387155418031472676),(1472,11437445230550092947487),(1473,1720444882952634419),(1474,175930383663135),(1475,1387137825576951828),(1476,1441220604396306461),(1477,170427993604127),(1478,100066162040855),(1479,14294949909),(1480,1139540462392680636),(1481,38388006873147058443042848),(1482,1711436586065690677),(1483,74961702855360006243737720),(1484,62870636653085369849487502),(1485,1032506372676056076587421311017),(1486,1878069769794920477),(1488,9445746396616425996447),(1489,15790975927630359339028),(1490,855787295844065437),(1491,76472970819332339555082388),(1492,76473745654672370307825840),(1493,9445872500154502996125),(1494,549699785008265762067788710020),(1495,1080987620459790493),(1496,14020088513050473963612),(1497,76169300279688057769386131),(1498,1720444885033271351),(1499,117661972529180),(1500,35062058781549237465686036),(1501,2287643989510319243286),(1502,544994935452770372),(1503,138552828133500),(1504,139652204838999),(1505,8302025743298779676831),(1506,959367887847710748),(1507,120960574455877),(1508,9371959420870940672028),(1509,4279923881266553200669),(1510,175930249445405),(1511,954848893044170884),(1512,72845455265533977341075592),(1513,14093884496544566927454),(1514,1013418780964036744),(1515,2150128559605231334346751075393563),(1516,314470926191642825358326612016),(1517,7563885733583007129735),(1518,13171547294508356771932),(1519,13171538285660035973180),(1520,8412562077158187901096),(1521,314470321470415540720478142508),(1522,34156213174254881468891177),(1523,279807698323500495343442067494),(1524,117108928127037),(1525,131956429471856),(1526,287236245327382478658266857508),(1527,138555176960124),(1528,1153045213960839328),(1529,76170222351147474696445993),(1530,21103725755664602793293956060455157782),(1531,2535603289261842429467073706270749),(1532,1387137825308483604),(1533,9445818456959444705440),(1534,9445746393866908729503),(1535,9445818456958974943392),(1536,1013431426018943109),(1537,9445746396066401747101),(1538,76473450466227646140825776),(1539,846777897163235461),(1540,5131994375935777747448446611333268),(1541,1153060609002873020),(1542,8855473099851636269140),(1543,572025875844210717),(1545,572025877991694367),(1546,13208364209366676987945),(1547,1013430327111630998),(1548,1148541614467629206),(1549,1441185968370737169),(1550,138551150108828),(1551,1031425481885515909),(1552,1153045214563803169),(1553,4685968442362444513312),(1554,314470925933343354736590716945),(1555,13208364209916567396390),(1556,139103322153156),(1557,963856087936049173),(1558,1396185707164614687),(1559,66497856797758229383905413),(1560,14020097521899197399100),(1561,8781650092015765151889),(1562,4686036011203080773682),(1563,1085494518890414216),(1564,1044948926359699592),(1565,1720444885033402430),(1566,1085494518889906311),(1567,1720444885033213983),(1568,1135007172124975158),(1569,1135033560404377661),(1570,4686035992507624718367),(1571,14093884498192089202719),(1572,38387674840760930791579668),(1573,136905372737720),(1574,36574286156374983437443101),(1575,3732411546100996199905200666615900),(1576,8855464076159304409142),(1577,1148550411231936732),(1578,98966516506685),(1579,138553766912117),(1580,9445818456959444811983),(1581,117661972045908),(1582,9445872508401713119445),(1583,1035953269896061033),(1584,35062058772539289297477652),(1585,4888575750733817389420529544822816),(1586,103366442524805),(1587,1153045214095073440),(1588,126035128867289459990429732),(1589,7822234720708013490204),(1590,1153045213557817503),(1591,2150190453584401461496005454520324),(1592,14363033697),(1593,1116968032187777040),(1594,8276163990502839726534314276036674),(1595,9445872500154033217681),(1596,111225344864159682825822285),(1597,9150242661430939549736),(1598,14094708658023879335967),(1599,1441214007192395808),(1600,136353669718100),(1601,633893310308972276956525748278),(1602,136351858475049),(1603,3023129),(1604,968361341395042451),(1605,959370086870974611),(1606,968373436358566035),(1607,37783396461468940560269372),(1608,38387674912839417496821815),(1609,1117018059497611305),(1610,9335137992517186986129),(1611,170428463505427),(1612,257522057164172480027539349524),(1613,4612172457767900258321),(1614,8302025738897511932049),(1615,1026918033095172228),(1616,108202698242201285109932073),(1617,108202698242202934377373737),(1618,1144037465621373086),(1619,120960574726301),(1620,139102516584605),(1621,16980287693),(1622,9150589481488032718968),(1623,9335137996365679403184),(1624,136353871233126),(1625,7261716721353888740840251425882213),(1626,136353871233078),(1627,38387453520386983515840553),(1628,117659019255848),(1629,1144034165945630846),(1630,7674638256169058181253),(1631,7637744768020833730696),(1632,6383334645262242160775),(1633,959367887847760005),(1634,1396149973036711967),(1635,122060220391559),(1636,1445725307562344510),(1637,14093884491595489198127),(1638,115758115495227372037423126),(1639,107599010140684363347304516),(1640,959381083127947397),(1641,14020097521898996146236),(1642,1000287590490664064107285938198),(1643,1153060609002873052),(1644,14020088509750529450013),(1645,1261083214357905428),(1646,136353871282296),(1647,74961333834901890245099640),(1648,9150553404306864611439),(1650,1720444884831576111),(1652,881448370989392170525762625604),(1653,7859209291242790887558),(1654,108203030288100962368938063),(1655,1387177408398270484),(1656,1396146124343336982),(1657,981902929958592674),(1658,113945095885372422286073888),(1659,14020088505353087230043),(1660,107598678076773038438522948),(1661,307042075775538654741461844009),(1662,9445872500154771832991),(1663,210015244501051),(1664,1441221708136013856),(1665,1459212463857246217),(1666,108312969494662),(1667,1441220604194979871),(1668,59848063818106017361830023),(1669,1396163716931960851),(1670,10920940921525859852293),(1671,562982392705581078),(1672,118207567093831),(1673,1026929028479910053),(1674,940872213290279993158796943420),(1675,1720444884026376251),(1676,1396146124410372127),(1677,1441185968370720785),(1678,13909340484167639949353),(1679,72845418376549429549342860),(1680,5940130847900412821526),(1681,98966516703367),(1682,12064648055249806393410),(1683,1819512527466668073),(1684,981902380337037398),(1685,210560637960224),(1686,68010121075103512023670824),(1687,13208332683068297371689),(1688,122060219670551),(1689,1044962121573073032),(1690,4686036008454570074160),(1691,1117025213370474616),(1692,2213857014314590003222),(1693,38388006981251042021662752),(1694,76473745654669070161535025),(1695,1117019159478968419),(1696,314470925933374879933646839830),(1697,210560637919251),(1698,8228216247351033626654),(1699,13577312602188096593959),(1700,8744801651410431770822),(1701,1860056473481756734),(1702,38388006967722650617946132),(1703,1400637077774827528),(1704,136353669906519),(1705,959366236432547868),(1706,72846082454832482526281868),(1707,37783101313557161385992224),(1708,1860056473280561207),(1709,9335047914476721061916),(1711,1044953325009772679),(1712,1085495066833854599),(1713,127557309087877),(1714,8560316187478465282246),(1715,31132127499066211769253910),(1716,107603142224867673034735684),(1717,117111143178387),(1718,14130777965446639697951),(1719,2029358041783033126934),(1720,14093884491596093440062),(1721,1842034377115516977),(1722,4685743240939995267094),(1724,1720444885033402462),(1725,122060220211335),(1726,1134999475543580712),(1727,72845455265533977341075596),(1728,7859141737249185743005),(1729,4612194984565083021341),(1730,136903559659574),(1731,8412544059460069523588),(1732,14130714927699797540944),(1733,15369732309),(1734,1035925232349929606),(1735,9445818463007429894320),(1736,314473646274732458521425010729),(1737,1031425481885589637),(1738,107598678099293235598630948),(1739,1153054010859307168),(1740,1121528813467713696),(1741,314474553374930017424165298198),(1742,14765695109),(1743,1441220607818932253),(1744,38388006981251042021662749),(1745,314474552489265612859512143894),(1746,1013430876867518624),(1747,8818588628804915822788),(1748,1441182120549810207),(1749,1950127365711798301),(1750,9445881516150522241214),(1751,7261830578286269596025549368918022),(1752,68010121102126211715170406),(1753,1153054010859307228),(1754,9445881507353287975057),(1755,140754199961769),(1756,120960574529669),(1757,42208100627671333529714808023734501416),(1758,1139543211977195740),(1759,175925887426591),(1760,36574286183420223587663913),(1761,1013431976714305681),(1762,1013431976714281105),(1763,1013431976714297489),(1764,828762940978290711),(1765,1396185709312139317),(1766,1396180210076278806),(1768,9335052420825128099997),(1769,1080994217999245484),(1770,15369674900),(1771,959366236768223379),(1772,954843394345042007),(1773,1139547610023370909),(1774,1387155418165714973),(1775,38388006981251042021474335),(1776,1139511872942481555),(1777,15502852163),(1778,1013430877136019610),(1779,123709689569415),(1780,38388006981251040142417949),(1781,86871887847452),(1782,1080963426908545158),(1783,136353804124245),(1784,8560050433308336906277),(1785,2576128491667288936085707345477676),(1786,15975497418159247663142),(1787,14429438019),(1788,11363716796102272589844),(1789,9445746389465640984721),(1790,37783396497497734961684509),(1791,172884213875458018691234231915361341915180),(1792,1607818055877165076),(1793,1139547610023428253),(1794,1396149973036736543),(1795,102766849015396963443163156),(1796,14295867540),(1797,963856090553565245),(1798,999917328669073543),(1799,1153060607929049303),(1800,139103590686933),(1801,1441185969176043549),(1802,1085495066699636872),(1803,232751467765222564116929134614),(1804,1720444884832075831),(1805,131956026753228),(1806,127558718234757),(1807,1396185707164639263),(1808,118208775258152),(1809,16710942774),(1810,175926021685277),(1811,1139543212447015076),(1812,9408960997608440193181),(1813,1396185707164614678),(1814,1396185707164639254),(1815,139104060407869),(1816,120410818699412),(1817,125908847075476),(1818,1044962120297414791),(1819,175930249560093),(1820,123709487833223),(1821,8412724221587978780758),(1822,8892402627796626940069),(1823,21103989431939094691250178431488901150),(1824,38388007003775639509983263),(1825,9445881507354093740240),(1826,1441221703773904944),(1827,572017631386066966),(1828,170982179242088),(1829,8486529194685113376822),(1830,12876304794493026664514),(1831,11437553313092724973609),(1832,3136225748696426758176),(1833,136899667083292),(1834,136903425425462),(1835,38387564200851427920691238),(1836,172884213733441533455185046529712706650141),(1837,6530426655509198405654),(1838,1139547611097137321),(1839,113945944521174806136946767),(1840,262460819745340580137078677510),(1841,14093884489945752133694),(1842,4686036006804967432262),(1843,1008926177124515936),(1844,1022632168259496368033604354070),(1845,170427993727007),(1846,136353804877944),(1847,623990696467458787327173378103),(1849,1387177408263913492),(1850,1400652473152299037),(1851,2213857014314522877974),(1852,986405429537308807),(1853,990909029970133125),(1854,2576175538829833561149505236582446),(1855,9445818456959310487711),(1856,11474343214599618478088),(1857,11437445230550093045801),(1858,14093884498193834369086),(1859,2576140873485828577022894038941727),(1860,519972560685230346670207241320874834755615),(1861,1153060608667295957),(1862,309519165997544756919495245870),(1863,140754200338616),(1864,8302030245798761267240),(1865,7010591510957521100935),(1866,594281344856446823657687580808),(1867,1819512527802261548),(1868,9445818460806728515759),(1869,107598678058756990325727277),(1870,1135026966690889852),(1871,522451645326860317),(1873,38387674687635794682052628),(1874,35061136430830904479580180),(1875,123709353795741),(1876,981897982156013608),(1877,107598678076772488547999780),(1879,1819512527668027438),(1880,1139542661952872654),(1881,107598678058758090038738980),(1882,314467297384812425589882609684),(1883,5111761500255745556476194726518834),(1884,1085469776657326242),(1885,72844643581776435227148424),(1886,68010268698575905854128144),(1887,860288145685758111),(1888,981897982155915292),(1889,9445818464106471358633),(1890,1387164214124494893),(1891,1441214007326769199),(1892,7010591510957722427527),(1893,14093884496544566591535),(1894,1139527816062607517),(1895,14094753694022032130095),(1896,13577375657532561621039),(1897,9150598491985956544632),(1898,9150598490336890331256),(1899,9187564039927376380049),(1900,9335137992517052792977),(1901,9150598493085333971064),(1902,77380144848943670346776751),(1903,1139543212245196964),(1904,1121528813467402409),(1905,67103500542409778654257286),(1906,140204712927451),(1907,1873531533537984534),(1908,111225344864161882049978405),(1909,1720444884026376243),(1910,4686036006801745813524),(1911,130881457555906122228359190),(1912,9298240004618901233828),(1913,8892267488467496304775),(1914,108203030288100962167349295),(1915,1139547610023395497),(1916,172884213794315999365151217887529065201710),(1917,4611933745546099154966),(1918,13577312604388730724400),(1919,1724942982874325014),(1920,9445872500154972758173),(1921,9408956494009484279928),(1922,1441220602986995729),(1923,8560325195776425787526),(1924,74959267587872811111186552),(1925,9150598490336890830968),(1926,2576128481994812368921111155761158),(1927,314473646274736963223181254703),(1928,1035927981732978822),(1929,4612172453919945277469),(1930,2535563671855448907461402672087084),(1931,1085495067304034440),(1932,9445818463007429730480),(1933,1044936280432255139),(1934,1441214009675595793),(1935,7637744768021773295752),(1936,38387453479833145385943057),(1937,9335169517714511872120),(1938,14093884491596093440031),(1939,14093884491596093177907),(1940,285879038751113741322322270426359037289875089757143106),(1941,2576145826151499392545709246177286),(1942,9445872497402972487837),(1943,14093884491596093382687),(1944,8855464099249048592480),(1945,1080990365681393769),(1946,9298240004618901307588),(1947,1080990369707925609),(1948,136901614182452),(1949,77380144848956864553672879),(1950,314471832295522556093642571796),(1951,4685896366076239069216),(1952,1459226208289464324),(1953,1153045214430617759),(1954,262463237855265752722788368388),(1958,122113314206249756928679968),(1959,9445872500151751557277),(1960,1693422187489140777),(1961,911231467998003576728762228781),(1962,11400551742402673942569),(1963,111225344864159680141066285),(1964,93091567993669817861308421),(1965,1697926882198462486),(1966,1139532216055480416),(1968,1013430876330262687),(1969,9371981942711529709673),(1970,4686036011203080978492),(1971,9445872497403442348194),(1972,1035953269560516713),(1973,945897415875471082712038236208),(1974,2576145827361938065879353392439327),(1975,1396198906136027189),(1976,1116971880478482441),(1977,6247244631740855176926266120110086),(1978,67128589940392044460472240269846380564),(1979,30527664611779644701802516),(1980,92368641335345),(1981,139102516387987),(1982,136905304703030),(1983,1720444884832100399),(1984,8301967182756440096913),(1985,59157217600373864397638679064431853572),(1986,1153060607929000124),(1987,9335169515514951745656),(1988,123157584216160),(1989,62870046294216368882516103),(1990,10330604571072852557832),(1991,1139534415614607388),(1992,8194856082979735404881305390972934),(1993,139654687866934),(1994,11363716799951167463444),(1995,1044958821762605192),(1996,14130777986341253455932),(1997,1085495067840979080),(1998,96722551832627901526491196),(1999,139102919499972),(2000,8560118009301034123409),(2001,38388006967746293205286972),(2002,1085495067438268552),(2003,1153045214564884685),(2004,38388006873147058442993686),(2005,1153045214564942031),(2006,810733704968315012),(2008,15089733899766565249030),(2009,107603142224867123278454820),(2010,7261984087989334016012984156299305),(2011,8265123246852460290144),(2013,123155772080161),(2014,14093884491596093415511),(2015,125908376952996),(2016,127557309071495),(2018,124826276857168574034927678),(2019,132505782591621),(2020,13577312605488510992429),(2021,1013431426489106595),(2022,1153060607593242805),(2023,277330607474187983474303238160),(2024,1144014372185038888),(2025,9298194966416557285481),(2026,7181353014),(2027,208915598762037),(2032,8302021238599640678559),(2036,945894393560854487196821340198),(2037,72846562295392469364818062),(2038,1000371008844342418965220769836),(2039,9150611998933997396054),(2041,2576175536713622981926657091674158),(2042,116560447070262),(2043,117661972742198),(2044,11843354688055209811990),(2045,1153060607929049247),(2046,4685999967559836205088),(2047,572010482547023901),(2048,37783470270965980770877486),(2049,1441220604396478512),(2050,175925887311889),(2053,1472735356159115308),(2054,262469283111634195767028449286),(2055,4686036011203483729982),(2057,2211045119104011747347490360803356),(2058,172881887584468717800025651669693069017118),(2059,2150170653798176453410861072367660),(2060,9150598491986426708088),(2061,115457101809203891151495199),(2062,7674566198024459092103),(2063,1121476580557750358),(2064,1139547610023633084),(2065,1116972980930379873),(2066,1837514832556367876),(2067,20771337609745775837220521830676529156),(2068,67102393593621030745907342),(2070,20771337599841348607198328976205774877),(2072,96722367338178761611206704),(2073,107598678099293235598630980),(2074,8486457129394494054484),(2075,37726427264749947154101270990001396369246539841602),(2076,9298240004618901430476),(2077,314473344264683521396938883134),(2078,38388007003778938715955231),(2081,125358553464919),(2082,125358688600164),(2083,210565000036383),(2084,572025877991751711),(2085,13208765033582005379170),(2086,881448370804924729788666880045),(2087,76472859940697968619978892),(2088,14020097521898996146268),(2089,1396149423549374486),(2091,38387896273771601955577894),(2092,4686022494353931821085),(2093,120960574529683),(2094,628949710696143916159818317878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c338866b0621 0x16d41f183e913fe 0x1ba402b84f107b6 0x1486374852089e3) (w 0x416a2f1c33d1561 0x434188466b8ab2 0x155c6c589fe8623 0x169c18689770dca)) (q (w 0xc4409e8783159e 0x19ac472836701b2 0xb42f1803905ee 0x20ac0ea8521139e) (w 0x1e403d80731186 0x1ba42d484f100c2 0x109a188c6e91f26 0x77c25c85c71c0e))) (q (q (w 0x1b9c7ce88fd1172 0x40cc484869c89e3 0x13c433a8e650c02 0x2c0c409888d108a) (w 0x384326809301f2 0x147c43287090dce 0x3a12278c3690fbe 0x19c61cf851f15b2)) (q (w 0x27cc4fc80c11309 0x3042808b6a8d3b 0x1dfc6a689868eff 0x1dfe1b480e10dd6) (w 0x26342d380cd1611 0x1b9c070877f141a 0x276a066c3690e12 0x13c23bfc5010dda)))) (q (q (q (w 0x3343bf8093148a 0x1c2431c80570dd6 0x2bea066c3690622 0x1d4c3768b11147a) (w 0x6441b486ef019a 0x33637383110c72 0x172412583571a41 0x2edc2af8f011c06)) (q (w 0x3fdc1cc82f71d3e 0x3343a786ef0dda 0x336373831100ae 0x399430086b10351) (w 0x16dc2e881790cea 0x274c4eb89d513b6 0x64436f85011302 0x1bbc7708ef7029e))) (q (q (w 0xe419e85e10dda 0xc4431c86eb019a 0x27241dc8190819b 0x3b8477b89c112fe) (w 0x18e419e85e10dde 0x5e637589c3132a 0x234c35f83671771 0x22847808739076e)) (q (w 0x25dc3ea88f50e9e 0xe643e78dcb14a6 0x30344e486ef12fe 0xe437589c30b52) (w 0xe6413f41a982f2 0x3e3c1b3843684ff 0xe64086827f12ee 0x36dc0dc85c512fe))))) (q (q (q (q (w 0x6a43a98d99096e 0x5e62d481790072 0x3340bc86ed1379 0x2eb2066c31100ae) (w 0x41744778dd507da 0x18e4375898d130e 0x3a7c46a41798dde 0x147c0bc83991b96)) (q (w 0x25ac44987e70faa 0x156438a86ed06d2 0x386c24383f50942 0xe437085550a92) (w 0x33418880570dd2 0x8fc17a826a82f3 0x104460e8299052a 0x10e426f831d0bc6))) (q (q (w 0x5e419e8cc319d6 0x1c5437786390dd6 0x101425085590032 0x15542a48e1b090e) (w 0x41744c64179819a 0x1b841b48d3b1c46 0x1704549803915ca 0x1ba41fa81790372)) (q (w 0x149418887150dde 0x3e44564179819a 0x372c75b41a9931a 0x1f9c3ea81a905ee) (w 0x1b841b48c311126 0x72c451423f8e2a 0x261436e8c4e8533 0x3ea217ac98d130e)))) (q (q (q (w 0x3ec17a83b78532 0x2df41ab81771bae 0x8fc01c833d157a 0x1ec03981eb0872) (w 0x109420f816f1ac6 0x1c5437786390dd6 0x12840bc85250032 0x15642aa85491c36)) (q (w 0x5e606686ed0622 0x8fe17b839916b1 0x2d7417ac3fb1e55 0x417436e8a9f14ca) (w 0x1c2438a898516a2 0x31040e58989131a 0x1c544c38981119a 0x2b1c72c8fa8867b))) (q (q (w 0x27e408686dd1052 0x291c34089db11be 0x190451887df148a 0xf143ee8a551c32) (w 0x27ca1dcc7090732 0x29141dc8a050126 0xe6438483c50fbe 0x6e46e182988773)) (q (w 0x237c22c88d88823 0x310c1b78c551c16 0x1bac19e84110772 0x1c540a786390482) (w 0xcf637686ef1b16 0x10dc1dcc1371771 0xe641b486e113b6 0x3043e789d48823)))))) (q (q (q (q (q (w 0x37c412e44118822 0x26344c38a9f14ca 0xe41b4869d0822 0x20c40398d8b194e) (w 0x5e419e890f20b6 0x1bbc18886e90dd6 0x15c31c80cd0dda 0x37cc3398a4882f3)) (q (w 0x1eb40428ec30fb2 0xa140b488ad0596 0x47406c81df179a 0x23bc3f3879314aa) (w 0x221c4c48981119a 0xe741cf8afd1126 0x22ac588871b1a76 0x1c240a78c551636))) (q (q (w 0xe437081b9096e 0x36cc54985250ab2 0xc440bc87531b32 0x18e406686ed0dde) (w 0x36cc70d417980ae 0x155c0aa8fa71f56 0x3340bc89770e9e 0x40da02bc0570b52)) (q (w 0x2ec45338887092a 0x174433a864d0c02 0x2adc79440cd8e12 0x24bc06685310b5a) (w 0x1c2430085d10c8e 0x40ca066c6750c9a 0x1bb4638417987b6 0x19441008bec8623)))) (q (q (q (w 0x31e4794433d85ae 0x2bac52a88690ae6 0x11661138a728823 0x3b5a24ac6e912b9) (w 0x157459644f183c2 0x16de2b28db88b5b 0x13722e0cf33201d 0xa22f0c54f02b6)) (q (w 0xae427b469d9196 0xae674287711142 0x215a3bfc601199d 0x6621efc3df0406) (w 0x319401c47cf8a9e 0x8ac11680d48fb3 0x381453f872081ab 0x204e08d84fa8e43))) (q (q (w 0x19463288ee90bb5 0x1a2243dc7011a59 0x143c4a646898c3a 0x23ac1ab8dbe912f) (w 0x20343258cc70e5e 0xf6c063894f177a 0x136c26e8d9d1b16 0x20342ab8896901b)) (q (w 0x250c07d84f91ff2 0x19d42e0895b1e66 0x1a5437b895d12a2 0x225a406c6fb1fa2) (w 0x2b7c140894f1c22 0x13ec2b58d711136 0x19d42e0895b101a 0x1bdc7e889511e66))))) (q (q (q (q (w 0x1bcc34a895d0df6 0x220477788768b83 0x317c140480d8732 0x3a4444b48a3929e) (w 0x269c2e089569157 0x228c6c588ab0802 0x228e283894a8b83 0x14344a445c18b82)) (q (w 0x1bb437b89590b82 0x41243f0894b15be 0x3cc4648d7d1c4a 0x1c54082827f0072) (w 0x17060e08949074e 0x2562455cea70071 0x170440ac50d102a 0x252a476c4950b83))) (q (q (w 0x23b44ac85070de6 0xe22e0c5c112ba 0x35f41b480f381e6 0x1bac4a848ed8e2a) (w 0x25744ab87550cea 0x249e2598af09213 0x250a3b7c6e10edd 0x32e2497c10d0dde)) (q (w 0x352c3ee496b8dda 0x72c06c8b1692df 0x187e25a861e942b 0x1d3c4e5858f0819) (w 0x370c2c4861f18ee 0x187e0af81df1f1e 0x28f6760836f1d39 0x2926133831504d5)))) (q (q (q (w 0xe21c0c3810071 0xc6c01c42098412 0xc7e18f80388637 0xe2108c2110071) (w 0xce401c431d863a 0xc8619080388673 0x3da18cc3190071 0x3bc01c40f78606)) (q (w 0x3a6074803881df 0xe2076c0ed0071 0x3d401c43138626 0xc5618a803881eb) (w 0xe2105c20b0071 0xcdc01c4a5b94b6 0xdee1bd8038866f 0xe21bec37d0071))) (q (q (w 0xc0c1a2420d841a 0xd061818340868b 0x87210bc303042d 0xc5c01c421d8606) (w 0xe161c28038862f 0xe21c1c3830071 0x301c01c4a6796ee 0xa5e14b803894e7)) (q (w 0xe2542cb7d0071 0x307c01c4a959666 0x2ade65480389563 0xe2562cc8d0071) (w 0x251c01c4ac797c2 0x24464888038928f 0xe2531ca630071 0x354c01c4add9b02))))))) (q (q (q (q (q (q (w 0x2bf6653803895bf 0xe2109c2130071 0x2a4c01c4b039bb6 0x2cce6c980389527) (w 0xe25b5ccc30071 0x2d0401c4b779bae 0x23c647880389683 0xe2564cac90071)) (q (w 0x286c01c4b7d99d6 0x29e653c80389437 0xe258fcb1f0071 0x2e9c01c4b9f9d9a) (w 0x2eb66f08038974f 0xb8a5d8ce1d0071 0x3d9c01c42e38606 0x2f867e680389773))) (q (q (w 0x3eb25e2cbc50071 0x28d401c4c078606 0x30466c38038946b 0xe260fcd6b0071) (w 0x85401c4abd957a 0x313e1818e78842b 0x348a62acded0071 0x413c01c43038606)) (q (w 0x219e433803898bf 0xe2632cc8b0071 0x31ac01c4ae795ce 0x31c671d803898d7) (w 0xe22f1c5e30071 0x1bac4e140399492 0x19d43434a499396 0x11dc4164c778ba2)))) (q (q (q (w 0x1c2439c8a311917 0x21dc52a8f6a991b 0xc22653c87f10d2 0x46441941f783ee) (w 0x158c70d4119823e 0x3747ac4ca98aa2 0x2c163848b049987 0xc4465585651345)) (q (w 0x252c46a805713a2 0x174c372801d1d3e 0x3ac2188c3990d2a 0x136c40e825b1872) (w 0x174e31683e91f7e 0x207611582d11545 0x1a5438385d30c79 0x15c4e889d30c5a))) (q (q (w 0x3a0a2e9c0c113be 0x174c4a5836b0fa2 0xdae1cc89d30c5a 0x142c4de85650e51) (w 0x192c46a805713a2 0x5fc1888e9f1296 0x277c1cc836b0dca 0x40e44e943118182)) (q (w 0xdae34a85ff0c1a 0x25541a38ce51175 0x29141638e5f0d3e 0x403c43f886910f2) (w 0x283c43b8a551af2 0x174e38486d50dfe 0x28ca21ac6db0869 0x355a45dc07b0c4a))))) (q (q (q (q (w 0x140447b495586de 0xb6c6b349a391ea 0x28ce4bd8a48941f 0x288c42786f31cd9) (w 0x33444d94aa38dd2 0x3645314c3980e2 0x2d414a807f02d2 0x333e63f895880ff)) (q (w 0x121c50381790841 0x27ec50e807f1176 0x2cc45f407f91c2 0x1e4c4228ccf00fe) (w 0x1c74449888d0fce 0xacc2e385252032 0x28744fd864d0dba 0x1fe47081cb06de))) (q (q (w 0x175c0bcc7df0165 0x258a3c9c8e106de 0x109450384030082 0x22fc3c985ff0c02) (w 0x1bd44c748bb8566 0x175c3ef8dbf19a3 0x240c3788a070c02 0x287403f88bb03be)) (q (w 0x37544fd82b31e06 0x1fe55188e106de 0x333c64985d70fbd 0x27ec053807b18e6) (w 0x1b2c5348a34814f 0x291438e87190a4a 0x26cc05987df159e 0x324c4ac807900e6)))) (q (q (q (w 0x1b7405388bf0f26 0x72c1b789fb0c9a 0x406426e40a791c2 0x3754053807f0942) (w 0x281a03fcaa3143a 0x57403f40a78de2 0x31fc3b787de80ff 0x1e4e1ba80d902bb)) (q (w 0x12b203fc6e900fd 0xd5c19044ad8942 0x2dd238fc71f03ea 0x1d1c78a879107ba) (w 0x3e23a3c64d148a 0xda40ea82df0cb6 0xdee1bd83208cb7 0x2ea45dcaa11715))) (q (q (w 0x299c0f082bb058a 0x300c78585ce8577 0x272a162cc671da6 0x102c10a4aa39b16) (w 0x300e60f8617083e 0x107c21380530429 0x192c6c14053983e 0xc5429288e10bda)) (q (w 0xcd426f8d8b01e6 0x12b4029863112b2 0x272c1f486950eba 0x85649b86e10dbe) (w 0x4341138e810655 0x41c09e45ed8d8a 0xecc3c280cf1206 0xf2451287e100fe)))))) (q (q (q (q (q (w 0x8541c681d515fe 0x281c4ee85ed131e 0x256416e85ff1806 0x1d7425680530c62) (w 0x1b7c4e583e90d2a 0x137a10ac9370dc2 0xece60f89b301ea 0x33da2f6c35d16f1)) (q (w 0x28ec4238259111e 0x1ed43f78d032066 0x97257fc5d10c9a 0x1f0a5bcc3730402) (w 0x1c341b0864d0272 0x333e28289dc98cf 0x224c38d85251b15 0x1b8409c85a70f92))) (q (q (w 0x224c50989ca99c7 0x4e42d387c919c6 0xd843868c6713f6 0x31d457f41398dc2) (w 0x1c743db844d0a5a 0x1b843268b792066 0x14942968aa28e1b 0x11c409d85b08a5b)) (q (w 0x400424886770be6 0x14b438d871d0d8e 0x284409c870d13f6 0x289209cc6e11362) (w 0x238432381af0b42 0x7342d787d71206 0x8ac09c813d0386 0x1e1c41d88930656)))) (q (q (q (w 0x29045758a55108e 0x1efc3e287c70f92 0x4e634a82f70b4e 0x175c44c80cd19b9) (w 0x3844e58dd513f6 0x26c45088139019e 0x3242066c9dd0dc2 0x10bc43084cd0cfe)) (q (w 0x1c6c68a86590a4e 0x4e62e887090e32 0x2a5439282e51d31 0x24dc31b842514b6) (w 0x20fc0e8413b92b2 0x51469241c398e6 0x21a40c98c7718f2 0x226c44e87970256))) (q (q (w 0x281c6b886751142 0x70c21285ff0c4a 0x7944ac813b143a 0x73429289b11422) (w 0x119c08283a713f6 0xfc04887788277 0xc3409e819706e2 0x1e1c3ca866d0996)) (q (w 0x1f343e98141159e 0x1b9406c8e1f1c2e 0x33cc23f813b05ee 0x16941d381050ad2) (w 0x26c45088903194a 0x1ccc28e856b126e 0x27ec47081cd0b52 0x2c1201fc9dd1baa))))) (q (q (q (q (w 0x3824656409185ee 0x256201fc9dd007e 0x346450e82270c6e 0x17fc2038a07019a) (w 0x4f403084270842 0x28942d08903020a 0x29043c388931246 0x29a43df87c70f92)) (q (w 0x7344ee82f706ea 0x7444748836819b 0x281c3798a1d144a 0x79445f86f70c52) (w 0x108420f8c7b1872 0x3b453189b30812 0x32ac22a8a23019a 0x33c292856b13ba))) (q (q (w 0x29045c040cd89b2 0x1bdc09e8a070f02 0x4ee030810518f6 0x4ec0768d4f1c3d) (w 0xe9c08280610056 0x2894481847f0842 0x544656896319e6 0x24dc06784d9019a)) (q (w 0x3360e6851d13ba 0xfc5128e0902a1 0xfe47089dd019a 0x2e4a09dcdb90c31) (w 0xe5c74f4151844e 0x2b3c52287408387 0x70c66841d18dc2 0x70e3848a250dc2)))) (q (q (q (w 0xf6c50e903313f5 0x281c26d8c531b16 0x70c48185950de2 0x1b8451289ed1396) (w 0x1f144238f130e12 0x224c38e85330a4a 0xd9c3658a690f92 0x1bdc6c58f628387)) (q (w 0x27c21b8c9e1139e 0x132e4e884918de6 0x18344ea868913b5 0x10346c589d30c06) (w 0x132c1b885070de6 0x1b840e186ff0a0e 0x1f7c5e682cb10f2 0x3c4c38480d903a2))) (q (q (w 0x224c38e85330a4a 0xd9c3658a690f92 0x2d742ea8b568387 0x1c2436e839905ee) (w 0xfac4a0437186d2 0x23640758040899b 0x6e47e98371181e 0x314c2e385e11ec6)) (q (w 0x10fc2a48585146a 0x3da41f1840919e6 0x34cc5a684251c96 0x10625b85ff1232) (w 0x41446c897111f5 0x1b541cc8e9f16de 0x14b62c68c5286e3 0x28d437d83711309)))))))) (q (q (q (q (q (q (q (w 0x26ea2d0c6ed13f6 0x35ec1b788fb0082 0x22ac40788d91c72 0x6e44c2837114c6) (w 0x1bb44fd8c570b8e 0x36cc3a889fd0b42 0x12dc6c5852d13fe 0x2a2c59743718df6)) (q (w 0x362c1b8858b0b0a 0x2894624890286e3 0x28743388a248b43 0x288c4818a0706d2) (w 0x36c434a8e1a8b4b 0x17642bf87fa8b5f 0x1b3c17e8b831d96 0x210c52a83290d96))) (q (q (w 0x220443c88770faa 0x1b5c79b8a050502 0x2b1a2d8c3a713e6 0x292c065834301ee) (w 0x12dc51c85c702d6 0x23f427d80fb0b62 0x32471c8d7b0812 0x148c50583db1dc6)) (q (w 0x1bcc6ce84db09ba 0x261c49686ed140e 0x362c28986f70b0a 0xa02065c6fb029e) (w 0xd4c2ff8673101a 0x217c6bd8055084a 0x27cc4c384dd018e 0x281c50580fb1cf6)))) (q (q (q (w 0x12842c586f70802 0x362c37686f314ba 0x32c2d745138df6 0x5a065ca8b0a26) (w 0x297427d801502b6 0x2a2c6ce8c0701ee 0x144e71c856b02b7 0x2b9c1cc836f135d)) (q (w 0x26cc3a886d70c06 0x14b43768db31056 0x21cc418883d0392 0x298c51a8adf101e) (w 0x362c71c81f30a26 0x144e2b580cb0df6 0x23cc573836f1899 0xc6a296ca3515be))) (q (q (w 0x1abc05b829f006a 0x28e46b080550686 0x12dc2048d7b09f6 0x1b5c301852c806b) (w 0x78c01a883d1366 0x1bb46d985c70ea2 0x32c37d84b706e2 0x298c289856b1516)) (q (w 0x144214fca3509b6 0x280463b87e9103e 0x240c2bf86750c02 0x27ec4c78a1d144a) (w 0x13ec07d84e50b52 0xdc62b588310812 0x1ecc57587f518ed 0x1bfc31f864f10ee))))) (q (q (q (q (w 0x15fc2bc852d977a 0x289c3268bbc8b5f 0x1bfc77f8b0c8b63 0x27e433a83a7101a) (w 0x17bc79b89ff11f6 0xdbc3978a1e8bab 0x237c0dd89af06ae 0x15fc2bc83a70a5a)) (q (w 0x175e5de864b0dae 0x6ec1cb8e2f135d 0x175c51088e50b62 0x175e5de864b0dae) (w 0x241c48086751019 0x13942ea82810bae 0x102427d80fb029e 0x17bc79b856b1062))) (q (q (w 0x15e436b852c8bab 0x26144c688ef0afe 0xdc479b85d51326 0xf6c14f86ed0de6) (w 0x139453184db146a 0x1bec0a78d8b099e 0xa7e28980cb0bde 0x15ac14f830302b5)) (q (w 0xf1c6f28442853f 0xdc609383d714ba 0x102452e8c170025 0x171c01a81e2878f) (w 0x2a2c37d84b71b66 0x104a01ac4db1b3a 0xd446e9872f0eaa 0x78a0abc15704ea)))) (q (q (q (w 0x1a3c13882c110ea 0x386c2568da506a6 0x15401a81570a46 0xdc41e384f9009e) (w 0x1bcc6ce84db01ee 0x17bc37d8d8b0dda 0x56a01aca8b0196 0x31c52e80170b0a)) (q (w 0x55e545800f146a 0x1d441cc88ff15cd 0x20f441586031b66 0x36744d9880f1062) (w 0x362c37686f302b6 0x38e414f80cb0df6 0xd60ab80350b1e 0x17bc79b8f5b0dfd))) (q (q (w 0xd5c0d441578db6 0x1dfc32589910e5e 0x56e4c2898d177a 0x16c413acaaf1779) (w 0x55c1ab89ff1442 0x1f9c421815b1356 0x1b6c37f888110f2 0x387a0abc5ef1e6e)) (q (w 0x289448188bf04aa 0x33c0ab898f143a 0xf1c07d84f91b8a 0x136c1ed8e391516) (w 0xd445586ed0de6 0x55e6c586fb0196 0x1a9c2918feb0025 0x36cc2e3842502d6)))))) (q (q (q (q (q (w 0x13c02a8157096e 0x2a2c20483c709f2 0x18dc78d4157806a 0x23cc220890b0596) (w 0x180c4b88341041e 0x20ac37284b705ee 0x20c441e83d71366 0x136c1ed8157101e)) (q (w 0x1bec6c586ed0de6 0x22ac6dc80cf0196 0xd626e803501d6 0x220431f87d50559) (w 0x26ac37f8bbd06c2 0x215c10082030db6 0x32e17b85d10c06 0x23944628e491c3d))) (q (q (w 0x180c36d80cb01b2 0x1e1c66d8a388197 0x5f406c87d312b6 0x289c4718e1f0376) (w 0x1c82065c0cb120a 0x23ec46c89fd074e 0x21e2065c0cb13fe 0xdd40abc6ff0ede)) (q (w 0x23344c8815b81b2 0x53c36d80cb1c96 0x387c53f8a688197 0x28944818a2305ee) (w 0x32e065898f11c2 0x1940b5c3fd1941 0x207c4ac85ff0fd2 0x1842888a39084a)))) (q (q (q (w 0x1f4442885a9027a 0x2f5a107c7d30f0e 0x385c0cb873f056e 0x1c2432c86570a32) (w 0x1c7c2ef4255874e 0xa7e52288430dba 0x1b7438482550ffd 0xab63848e8884ab)) (q (w 0x83c12a82b785fa 0x1f4c3ea87951142 0x3ec250846709ca 0x6ec2e88a1114ba) (w 0x83e32b8659074e 0x2f5c3c885790a35 0x1d7c36882fd0456 0x196432b820f0652))) (q (q (w 0x119c0a784cf053e 0x3ec26f83db0196 0x149405f8cf30dee 0x17442ac88e11422) (w 0x1c240638dd513f6 0x240c1d385571446 0x1bcc5128a5d0236 0x152400b86ed131e)) (q (w 0x5401a85550df6 0x35c0038820841f 0x28e4030813d0a22 0x1d7c5c0822d12b2) (w 0x16a410787cd0f06 0x33cc05f84cf09ca 0x23840dd80fb029e 0x46c48183a70ab2))))) (q (q (q (q (w 0x263c3798a2514ba 0x1bec2a480170dda 0x35e00a80350aaa 0xe646318fd3135d) (w 0x2392107ca2918ae 0x83c7b18907189a 0x173405183530d52 0x296c1ab81e3183a)) (q (w 0x315c0078a3900f6 0x137c1ed80cb01ae 0x162c37b80fb0236 0x33cc37686f30942) (w 0x37542928559017e 0x152400b8a5d018e 0x155c2aa80150df6 0xd0c488400f806a))) (q (q (w 0x137c1ed80cb001e 0x1bcc37b80fb0236 0x5437d8cf30dda 0x37542928559017e) (w 0x152400b8a5d018e 0x3e01a85570aaa 0xf6c63281f50249 0x1f9c57083c48147)) (q (w 0x28c1ab871b1126 0x23bc4c887090376 0x264c4c28e4b119a 0x32c06b8c57001e) (w 0x2fc2ac85570a4a 0x1bdc37986ed0df6 0xf6c6ea811b01f6 0x31c00a8cf309be)))) (q (q (q (w 0x15542a4801714ba 0xd5c7d4400f806a 0x28246218d3a8197 0x261c47e86dd0376) (w 0x282446d8a0b13e6 0x15642ab8525001e 0x46c37b86f30df6 0x5c52e80c71baa)) (q (w 0x3e01a85550a92 0x1b743268f371691 0x281c50589f3140a 0x2dbc05140d79412) (w 0x2914384871b06ae 0x27e2051c6ff10f2 0x295405188fb2036 0x35c2051c6ff10ee))) (q (q (w 0x241450f83a70b5e 0xf6c0a780a313fa 0x315c37f887714aa 0x27fc2d88a208147) (w 0x28e1ed80a3024b 0x2644107cbdd0efd 0x9564c98985131a 0xf6c12a8f370145)) (q (w 0x28941078a228147 0x35c05189fb143a 0x375426f83db001e 0x1bdc07d80c70236) (w 0x5c37686f314ba 0x155c29284e50df6 0x3e01a85550a92 0x31dc1d086512015))))))) (q (q (q (q (q (q (w 0x2bac52a884510d2 0x3c3c443888d111e 0x174430090510dba 0x1f2051c7090cea) (w 0x18c46bd802b1872 0xfa46ea8f350842 0x289451180a313f6 0x1394508898f143a)) (q (w 0x1322051c6f308ce 0x3754107c4211af6 0x1364107429f87d2 0x27f481e88fa841f) (w 0x315c40686fe86a3 0x28c79b8255024a 0xf6c00c829f0de6 0xd4c33980d709be))) (q (q (w 0x137c1f5883100aa 0x3ec37d829f041e 0x1bcc52e858b0dee 0x386c2568cf30dda) (w 0x15242ab85250032 0x28e00780350aaa 0x1041a983a70919 0x38e4027805511fa)) (q (w 0x83c26f83eb10be 0x281c5058987125a 0x3c01a85571412 0x1bcc05186ed096e) (w 0x10042c586f714ba 0x347447540418df6 0x35e80783a70dfe 0x256c092c3a7196d)))) (q (q (q (w 0x315c1a880d7120a 0xea48068dc081af 0x1c248078bf70746 0x23bc4c889430ba2) (w 0x35c7ea8985119a 0xd0c60840d798ae 0x264c4ff895d02fa 0x240c092895882fb)) (q (w 0x5f406b898f13f6 0x83c51c84250bfe 0x44004803d009e 0x155c29284e5024e) (w 0x12dc00780350ab2 0x269c37984670dda 0x162c52e80fb0146 0x10602086fb0802))) (q (q (w 0x10041078a610871 0x155c4b4893a81af 0x10471c80d71ed2 0xd400784b70b16) (w 0x24dc05189a70dee 0x38e406b8913127e 0x12dc00780350082 0x162c37980a30dda)) (q (w 0x2fa41e240418df6 0x72444087e70732 0x3da443986dd0dfe 0x231c49b893f1276) (w 0x30cc00589131252 0x3fac02a812701ae 0x15642ab80410ce6 0x1bb425b800f006a))))) (q (q (q (q (w 0x1bdc2c58a5d0de6 0x1bec05189a70802 0x291451e871a8083 0x17fc38486ff10f2) (w 0x1b54379841f1976 0x3474e83d907ae 0x10480c80131f96 0x3c05184b70dda)) (q (w 0x155c2a485550ab2 0x33ca007c0350a4a 0x252201ac54b0ab6 0x17fc31b86ff0ffa) (w 0x25fc1a78d631386 0x13ec08d81231046 0x27344e781670daa 0x272c3a8874b0a9a))) (q (q (w 0x7746cc8bfd0b8e 0x38e425b858f123a 0x1563a58db48083 0x4052051c6fb12fd) (w 0x403c47f80d78a56 0x198c54141259eca 0x49430189c107ca 0x151c37989cf0732)) (q (w 0x33cc2228af1139a 0x16a44ca891d138a 0x272c46984b709ca 0x13ec20389c300ae) (w 0x5f62928da0824f 0x46c09381530a46 0xfb446985471046 0x272425b8e390082)))) (q (q (q (w 0x180c30390351382 0x17bc2c7818d0bfe 0x14ec7b241278daa 0x3032092c36f024a) (w 0x49446985ef0082 0x13942d489c5132a 0x49c1cc900f031a 0x4960a488308083)) (q (w 0x49e4e186f70819 0x1d9c37d81011379 0xc944bf8e611a1a 0x4064e287b5132a) (w 0x197423986f3139d 0x2a5c1f08a7d177a 0x141c4de86870852 0x1fbc43f886914aa))) (q (q (w 0x1edc42d87b50ff2 0x3a6c1de8347138a 0x174436b88791086 0x2bac53687e70b06) (w 0x180c140888110ee 0x38e408d882282a7 0x83e4e788f51832 0x1f5c4068da9137e)) (q (w 0x6c686822f081a 0x1ec43d0810102a6 0x1bf44e283bd068e 0xfd40f6804b0f56) (w 0x22043f3858314da 0x210c74d887715d6 0x1b5c301828110f2 0x65c10741018ba2)))))) (q (q (q (q (q (w 0x10a4238847507a2 0x141c3eb8687137e 0x174437e801b081a 0xfd452a88810f2e) (w 0xa0443b8aeb14da 0x10a47c1401b8c06 0x141c73086870486 0x1fe400d8767192e)) (q (w 0x27143da87b70fde 0x7b402587d5132a 0x21dc575858314da 0x1b5c43c88431d36) (w 0x1f9c08083c90ba2 0x6e30182811102 0x25fc0a9c6f5139d 0x1f5400d90531a2e))) (q (q (w 0xa0443b8a551102 0x26f200dc1010c06 0x1ffc4e784f30de6 0x83e1a583491a2e) (w 0x160212acd4509f5 0x1cf438784710a1e 0x4144de82551c32 0x201c07d83f5021a)) (q (w 0x40400d820f0f6a 0x1f9c2c18a5514da 0x3a6c43b8aeb1102 0x180c14088791086) (w 0x9564e285d10dae 0x113c32e900f02a5 0xb6c1218fb50bba 0x216c12a897f1cc2)))) (q (q (q (w 0xf2400d820f0f6e 0x17444e28e9b0202 0x295443c88430dae 0x160c53681ed0096) (w 0x21dc57588810fce 0x413200dc6030502 0x9c28141018512 0x29146348b7519b2)) (q (w 0x149469d41538c9a 0x179a107c35703db 0x403a121c637041a 0x196432b88ff1d0e) (w 0x192c12189c10c06 0x10447a8399132a 0x229c340810e8487 0x271430182810036))) (q (q (w 0x6e0e086d5132a 0x31ac20480731471 0x6c4e0820d0642 0x7041aa835706de) (w 0x1f5c4df804111ea 0x1ccc19182410dfa 0x90c1cc840d0daa 0x7040828d0f081a)) (q (w 0x270a00dc50f137e 0x23d4206801b0dee 0x40d41138d9a8037 0x6c4a486f71386) (w 0x6e20688f5020a 0x106020850f137d 0x27246068607201d 0x3bec00d410f8bde))))) (q (q (q (q (w 0x43c47a81c1020a 0x49c0208399024e 0x58c2a0401b881a 0x277c37d89908083) (w 0x2ffc79185ce821f 0x198c31485e4824f 0x414c1bc416387ca 0x1f9c3ea83c51c5a)) (q (w 0xd9c2b842438732 0x1b2c82c425585ee 0xe2144c3990ae2 0x91c4ee894b0c72) (w 0xb2c10f850f00c2 0x1e240ce832d027a 0x75c06787e70faa 0x39746e984f48073))) (q (q (w 0xc5c02e8e6f0846 0x9b4135820d0412 0x20cc79c863900e6 0x3852123c0f501da) (w 0xfa445989db00e2 0x31c416c82db0c5a 0x3d441982471296 0x142c4ee89bd01da)) (q (w 0x91e16585a90a1e 0xe6446a81d704aa 0xc5e3a68a92853f 0x277c11389db1296) (w 0x1b2c49e89d5148e 0x27741948dcd0dd6 0x2eec3ee850f1482 0xe4450829f0792)))) (q (q (q (w 0x75c1cc88d504aa 0xa7e079863c8073 0x21846ea8ec513a5 0x1afc11f80cf01ba) (w 0x275c33a8a4705e2 0x3fc58c822b1332 0x1bac4ea82f70ae2 0x2b3c3ee8a551482)) (q (w 0xc961cc83c50fbe 0x9ec66b821d1d75 0x276c3a68f2d04e2 0x75c58c821f064a) (w 0x16dc41989e100e6 0x24847bd86e90aca 0x260417b805713a2 0x277a13dc9bd0dde))) (q (q (w 0x2904522876b0272 0x8ac07f80dd04f6 0x252c3ee87df045a 0x2c642b88b5911aa) (w 0x75c5e5817f078a 0x1bac4ea899913ae 0x274c372839905ee 0x85a09cc6e913c2)) (q (w 0x179426f8037053a 0x356c4ef427b8bd6 0xe6a1a1c36906ce 0x3f1c21343478732) (w 0x19d44ed43498c52 0xd3e7cc8e848697 0xd46365876d04c1 0xdc61cc83559586))))))))) (q (q (q (q (q (q (q (q (w 0x1f44561885104c1 0xe6e1cc8b4b0cea 0x921d1c22720ad 0x12dc4e84025871e) (w 0x29d43ef43a98a1e 0x44c5dd41d983b2 0x185c71a4113844e 0x15a433083ee877b)) (q (w 0xf46287856c878f 0xf441f6cccf13d9 0x2c8c355825b1502 0xfa425b86291506) (w 0xac03e8c0709f6 0x128c1e3851d1baa 0x107c22a84b70976 0xfbe31483e90846))) (q (q (w 0xfa46558f9f078d 0x15b2209c9a70c52 0x6dc47b44298aae 0x275c1e2838d01fa) (w 0x5a404180811332 0x32406381c9027a 0x1ec1ec88b31baa 0x1bfc305894b099a)) (q (w 0x1e1c3b987df10f2 0x121c5d1876f13aa 0x34a41ba843d0906 0x1fb461588d513be) (w 0x12dc36d862907d2 0x20648c80610eba 0x20e2e680b10d75 0x10a429285070101)))) (q (q (q (w 0xfbc1e885550a1e 0x3260158dd48103 0x1794384864b1649 0x1bec379898313e2) (w 0x85a07ec00f07d2 0x18a407e41b784ae 0x3c46b841313de 0x2892040c50f0102)) (q (w 0x27b4470898f0122 0x1bb437d86f31446 0x2040078413001e 0x224c32583d28123) (w 0x47412b87c90d6e 0x3242428e3d042e 0xfa4783840f082a 0x2441f785250c52))) (q (q (w 0x20451181f511c2 0x100c80c8a3681fb 0x2044ee83ef01fa 0x6dc35b40fd8122) (w 0xdc2428f071c7a 0x19847c382e31a6e 0xfa407e8f9f1baa 0x2044ee83ef0c52)) (q (w 0x18a41f485eb0122 0xfa402b827a806f 0x1d3435940818c52 0x1214040843b0cc2) (w 0x1bac783840f082a 0xfa41f78091006e 0xc0c6ea40378c52 0xde1f484db006e))))) (q (q (q (q (w 0x20600984a30579 0x1f412d8aa52045 0x2c8c2f284bb0d56 0xf644358423083e) (w 0x15643f68dd501d6 0x362c2b185510102 0x2461f48629006e 0x154404880c90691)) (q (w 0xde1f480371b16 0xdc048c0f31ba9 0x136c25b83c68193 0xf642198439083e) (w 0xdc60f86290fda 0x3f02064c0c907d2 0x324040c081095e 0x18a401b8bb107d2))) (q (q (w 0x3f628383a88193 0x6de5c6824b1301 0x7262048d7b0845 0x2a940e480fd07d9) (w 0x2c8c2f283150d56 0x375426d851d1f82 0x2ec4064875d087e 0xfa43f68037183e)) (q (w 0x3cec54a40378c52 0x159c3aa40c98e4a 0x40c64e89651c36 0x240c3ae8559095a) (w 0x7044f688e1117e 0xdc0eb81cb03aa 0x3ac6ea40fd8372 0x95e1b4815c8393)))) (q (q (q (w 0x22fc325882503b1 0x105c4ac8c391aae 0x2cc41b4841d0c62 0x158c2b289ed1446) (w 0x28741f485250ab2 0x136c0e480fd006e 0x288a0ecc09107d2 0x10045128f87160a)) (q (w 0xbdc06684fb0de6 0x307c0638cb513ba 0x362c0ec88e107d2 0x31e28289dd1baa) (w 0x1bec6bd803f131d 0x362c01580c71062 0xdc28289dd1baa 0x1f8c059403f83b2))) (q (q (w 0x400459a40b38f52 0x3c141b789550fbe 0x85405982510446 0x155c80c8a2308ce) (w 0x76447089b10a4a 0x14c2ff8a1d05ba 0x12b41f48c03140e 0x1fb407e80610eba)) (q (w 0xfc4f6800f006e 0x13c02888bf1b16 0x3dc63d883100e2 0x375401b81d90056) (w 0x28743b781788057 0x136c29280d9006e 0x23846148a2306ea 0xfa40158c1f03b2)))))) (q (q (q (q (q (w 0x31ca027c03f13da 0x3f450e804f02ba 0x136c29280d9006e 0x23846148a2306ea) (w 0xfa40158c1f03b2 0x20c2015c03f13da 0xdc6ea8a6301da 0x406420283b2807f)) (q (w 0xdc3ae84ad0842 0x362c027c02b07d2 0x35bc48140b3946e 0x89c27d8cc701f6) (w 0x2384503898f019a 0x3cc20483bd0df6 0x2cc4ee8dd5007e 0xac07e83e905b6))) (q (q (w 0x31e1068fbe8167 0x27b406380b312b1 0x362c01b8a1d009e 0x8a41118914809f) (w 0x213444985f90f92 0x19d4384876f0e36 0x288a059c3750dc2 0x15642ab88e10f26)) (q (w 0x18c44ac8d8b0a4a 0x27b43ae84ad084e 0x3f401b8a1d07d2 0x2772063c04f0056) (w 0x31c28280cd8de6 0x2774200842282f3 0x31c01583e90a0a 0x6ba0ecc0371952)))) (q (q (q (w 0x14142d289dd195a 0xdc2b181d90c2e 0x7660bc80c7009e 0x263c28286fb13b9) (w 0x248c44987c90b4e 0x76447080d906ea 0x31c0278179144a 0x4f20bccd8b1446)) (q (w 0xb7407d86a3190e 0x22fc27d867500d6 0x129423f8a0712b2 0x17fc30b8631091e) (w 0x100451284230842 0x362c0678f870de6 0xdc50e83e91baa 0x333c0bc802b01fa))) (q (q (w 0x77c2e3402b818e 0x3f600788a2818f 0x225a0ecc74b1b59 0x1b6c6fc40fd81fa) (w 0x9ee07e8e20842b 0x1f245aa889316c9 0x232215ec6e10e12 0x250c82c80c11156)) (q (w 0x254433a87090dde 0xb7607e89590dd6 0xd2607e86ef12b1 0x25641d4c7531b65) (w 0xedc4a143b381fa 0x17340ef892f0dde 0x14947488559094e 0xb744ab87530766))))) (q (q (q (q (w 0x3f44ac827b1296 0x35f41b488aa85bb 0x256424a871505ba 0x12b42e242dd81fa) (w 0x155c0aa83b3076f 0x256416e81910e9e 0x5541db42dd81fa 0x55607e89590e9e)) (q (w 0x1714338874912b9 0x25446e284b91afa 0x12521d9c95b0dd6 0x256c1d98f79188a) (w 0x9ec4a5895702aa 0xb7447580fd12b2 0x3f44ac83a90372 0x35f425a887a82ab))) (q (q (w 0x16e41e28f7911da 0x30fc45087e7073e 0xea64ad827b1296 0x255c1d481c51d79) (w 0x1d243a9890912ba 0x5542e385c90e9e 0xb7447580fd12b2 0x30fc1cf8d2a82ab)) (q (w 0x23246be81bf092a 0x5542ab855912b6 0x3f44ac82dd11d6 0x32e20aac27b1296) (w 0xea64a682dd84f6 0x12b4029415582aa 0x250c2828885129a 0x1ba47cf895d0692)))) (q (q (q (w 0x2544485862d07d2 0x15ac13d894b0dd6 0x3f44ac869502aa 0xcfc1898ab48693) (w 0x213c3e784ad0b9e 0x554150874f0aae 0xd2407e89590d2a 0x3f44ac86ef0752)) (q (w 0x1cb4189884e8693 0xa842ab833f0753 0x255c3a682dd129a 0x1bbc07e89590692) (w 0x9fa16ec0fd12b2 0x25747e883498772 0xb744ad83690dd2 0x250c08680fd12b2))) (q (q (w 0x3de21d9c27b1296 0x255c6dd84610206 0x25ac4a686eb12a2 0x25743848fd1129e) (w 0x3f44ac82dd12b6 0x3a440dc8aaa8207 0x1840618489027a 0x107c21283db15f2)) (q (w 0x17c40818633096e 0x8ac36884f707ea 0x1f541968329045a 0x1dc445088990f02) (w 0x25747e88a31149a 0x1bac4a8894512a6 0x25ac4a681550ad6 0x250c08680fd12b2))))))) (q (q (q (q (q (q (w 0x1b741d9827b1296 0x30e16e895b129e 0x23ac75485c10565 0x30c2ca85910b0e) (w 0x25344ad81551286 0x3f44ac82dd12d6 0x30e07e89590dde 0x12e40b74103806e)) (q (w 0x26d415c88a907ea 0x252c4a18fd1021a 0x1f9c4b5894d04f6 0x25444ae86471142) (w 0x15ac07e89590dd6 0x1bbc16e895b02aa 0x3f44ac810312ae 0x3f44ac86e90186))) (q (q (w 0x30c2d98d8a8187 0x3f44ac896b129a 0x23b45e3410382aa 0x255c2d98fa30efe) (w 0x24246bc88991086 0x30c3a4895d0ea6 0x5542b5896b129a 0x1bac4a882dd12b6)) (q (w 0x253a061c0fd12b2 0x1a7a061c0c30206 0xd9416b830b051a 0x12e0258e6081fb) (w 0x335a081c3591f29 0x332454e41558e9a 0x20544a4416f873e 0xe7466540c38186)))) (q (q (q (w 0x21c077818a84f7 0xa161428b388573 0xb762bc857f085d 0x1eb436387f50d0d) (w 0x982185cd170e72 0x2942153cce5054e 0x1cba1d9cb43008e 0x1cc21dcc6c71ad2)) (q (w 0xeda1dec751070a 0xede2c687451dca 0x2b421e3c54b097d 0x16144b143d18ab6) (w 0x1f7435f83b487db 0x15c41e2823f09da 0x40921dac2f70732 0x8432783ef8ed6))) (q (q (w 0x114a010c5dd0bb6 0x1f644d944039236 0x24dc56b8a67163e 0x219a209c3371d92) (w 0x104e2098acd01de 0x10566698a57187d 0x2bac52a8261148d 0x2e3c38d44178cea)) (q (w 0x10ee36a8dfc883b 0x10f617b80d90429 0x110e4e7850113c1 0x18447f786eb1465) (w 0x115682282410c0a 0x179a233c4170f45 0x4112239c6610c4e 0xc8c0bf833f1d1e))))) (q (q (q (q (w 0x293a23fc74f0482 0x120e49087270192 0xeec00483f31f81 0x1ca42e286651a92) (w 0x1d3c31984b70dd6 0xb2c6fa8426890f 0x17dc5d481eb10aa 0x120c1fa84850642)) (q (w 0x12dc2438a4f09d2 0x411422a85d10c66 0x1bac4ea847f08e6 0x2d840988a0083d7) (w 0x1f743d18261167e 0xb6c33a84170746 0x1bac4ea89db0c12 0x2d32098c2410732))) (q (q (w 0x2d1425b87131a26 0xb6403088b30c66 0x904126824f0596 0x1e8a126c1f50e9a) (w 0x121c12684e9160e 0x1744113863303d6 0x1bac4ea89d30c0a 0xc4c39641eb896e)) (q (w 0x312c0f5884f0aae 0x1bac4ea89d302fe 0x32460541eb8e9a 0x155c527847f094e) (w 0xe640f5866102aa 0x2754319874d1242 0x30a0aacab30dd6 0x5566c2815500ae)))) (q (q (q (w 0x7ae38386ef067d 0x93631982410e9a 0x27440f280370c79 0x30a126c24d02aa) (w 0x1cb218bc24d062e 0xc5c3a683570686 0x55409c89d088ab 0x11543778981099e)) (q (w 0x11ce3a68cd7062e 0x1f7c374895f13c1 0x30ac46a8309159e 0xc5c22a84730aca) (w 0x26040aa89d103ea 0x30ac7bb43178dde 0x3ce41cc82f70686 0x75c3748e5d13c2))) (q (q (w 0x1bbc4c0815513a2 0xc5c76f89d30aca 0x20ca22ac24d0186 0x3ae45b58265046a) (w 0x3ce42f18be11772 0x99631a874d1242 0x1cb466b83570271 0x26040aa89d10e9a)) (q (w 0x115413284cf0dde 0x4e612680c3062e 0x18f201cc29f0071 0x4e60aa89d10272) (w 0x2aca0aacb2d1c35 0x1bbc4c082270262 0x4e437589d50186 0x1ce2126ca930263)))))) (q (q (q (q (q (w 0xe646c242659b12 0x3ce401c831c853f 0x1d3c4e88d8513c2 0xe612681310dd2) (w 0xb5c4328c790f21 0x1fec3218bed1086 0x2bb468b85730d7e 0x18042e886750e72)) (q (w 0x342462a8246862f 0x114c459821f07ea 0x4ac59f89b5184e 0x19d4450889b0fce) (w 0x91e4ed860103ae 0x207418b81f50635 0x275c12387390d96 0xc6a123c6751332))) (q (q (w 0x91a22acf39041a 0x275414f81d71e72 0x274c18e89db0dd6 0xe407d81b708aa) (w 0x278409c8d850646 0x27440988f390dd2 0xc5a01cc24d0e9e 0x36141cc8e2515b2)) (q (w 0x275c0fa820d13a6 0x278437589d51332 0x2354152835713a2 0xa7e31785e6848f) (w 0x38943ee84110fc5 0x18042e886750732 0xa9414f89d2854b 0x1bac4ea899913ae)))) (q (q (q (w 0x2a541c288d5048e 0xe41ab87231242 0x2784126874f13a2 0x4e44ed81310dd2) (w 0xc446c240399b0a 0x22ca123c6eb13aa 0x2cfc78e82cb1f42 0xc2a14fc39903ae)) (q (w 0x1afc575886d01fa 0x29545678e190ae6 0xa7c3ee87df0fce 0x19d44eb839b043e) (w 0x75c17b881d0732 0xfa41a184da81fb 0x75c28589bd064a 0x274407e860113a6))) (q (q (w 0x278401c863900ae 0x1bac4ea81310dd2 0x91c381813913b6 0x276c37489e10072) (w 0x65201ccd850272 0x228207ec57f012a 0x333439d41318f2e 0x1d0c3ce8c528273)) (q (w 0x3b141be41958aae 0xac476182311d72 0x2e0c39e80470ce6 0x29545268acf19fe) (w 0x1f7c30886031fde 0xf144d78f3f0fba 0x1bf449089d706ae 0x274c36b83990ea2))))) (q (q (q (q (w 0x36cc0dc856b0e5a 0x27843a885571556 0x11e01b8981032a 0xe44ee80370819) (w 0x91e13680c2832b 0x2eea106c20d0185 0x1b2c59d426d8442 0xf142b887df0d8a)) (q (w 0xa9601589fa853f 0x2b3c522841d0b4d 0x9a406143118dc2 0xc5e38587bc84d3) (w 0x5ae2e88d2f02d5 0xe5c19386c50dfd 0xc9643c87cd044e 0xd0e2cf85991ccd))) (q (q (w 0x102465585e119e5 0x6c404b8f088813 0x3e1c39641b1836a 0x104623b8858836b) (w 0x10763658b831c32 0x275222ac44b1c7d 0x13fc45844738dd6 0x37aa23fc8b3117e)) (q (w 0x70447c44838396 0x75c7dd448583ae 0x122628388d4890f 0x1434246c8ab11e9) (w 0x47c11d44958382 0x138418f83b11a0a 0x3cc5e28add15d2 0x1254206815f0ab2)))) (q (q (q (w 0x13fc635423b8df6 0x20ca08cc11f0232 0x3e2a24acc6b09fe 0x6b40098171096a) (w 0x6ac19980511f02 0x12e480e4051812e 0x60a257c0890667 0x60e0438a73034a)) (q (w 0x15b20d2c1d71169 0x8ee11d86fb03ae 0x12fe11d81d71f11 0xa604e84b90051) (w 0x2ac404389470169 0x2b3476a841301de 0xec404e86ef0356 0x60e0778182816b))) (q (q (w 0x299c0c186ef1599 0x6462589368307 0x240a05ac0b50306 0x2d437781838382) (w 0x2d611d81b9097e 0x13260ea86ef117d 0x132205ac23b016a 0x22c7c544c98476)) (q (w 0x3afc3b2847d1db6 0x12f449b80970f82 0x35fc0458962899b 0x3e04209823d0356) (w 0x133425e86f9066a 0x84458f89b289e7 0x8461d88ebf14ce 0x133649b84cd09e6)))))))) (q (q (q (q (q (w 0x26ca108c9370421 0x8f46c688890052 0x84437c83350826 0xc72014c4cd18aa) (w 0xcd423e80510576 0x2e6464f831a80a3 0x3afc53382131982 0x2ae476a80510762)) (q (w 0x24dc0148009012e 0x13240e086ef1206 0x6e411d84bf016a 0x1460e588e08053) (w 0x1bec02881cb0911 0xa601480b58dde 0x8462af86670779 0x11fa109c50d1391))) (q (q (w 0x2e9c62a86fb095e 0x9c455b83870422 0x75401483390372 0x187a108c0b50abe) (w 0x8ee23f8e6d0a1a 0x28470d86691721 0x8ec07982e91812 0x3afc08f855f070a)) (q (w 0x6b40b883328143 0x2e9c55b847f012e 0x28675f811f0142 0xc840c280330249) (w 0x157c1c28c5518be 0xcc37d80a08067 0xce40dc82111436 0xce05a81d50052)))) (q (q (q (w 0x21cc490858f1929 0x4400c89370a0e 0xce401980150016 0x660ea80b50052) (w 0x347c0d38ed3030d 0x299c04482ed0f82 0xce25e83b11d7e 0x2e940458d7f0505)) (q (w 0x6c404b8edb0f82 0x12f415c89b3159a 0x22c76d40a18066 0x299c577809d1aaa) (w 0x40a434e4125897a 0x3b6c7c0809f159a 0x69e25e855d1da6 0x5260a480e90309))) (q (q (w 0xcc09281a70142 0x25c0d64033917e 0x61407984950232 0x2860a482b902be) (w 0x3cc24a81710915 0x3e04009411982be 0x13844114125823e 0x49441983d709fe)) (q (w 0x232c08c818b0116 0x12f4050814d0296 0x61a050c1490572 0x224176818b0232) (w 0xae40a480a11d7e 0xcc40d640a1897a 0x3afc04e8d5502e6 0x103204ec38114ce))))) (q (q (w 0xcc04e80a10ab2 0xa419c80b503aa 0x22ca04ec6fb0372 0x6e4019809d0a0e) (w 0x75405a80290672 0x2d9c49b40338df6 0xa419c86fb0066 0x2ebc5d081548067)) (q (w 0x1d5405a81b91bf6 0xce400c80330dea 0x3cc159409d8052 0x163c2c4847f1c36) (w 0x50cbaf0b92 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1769950938648330244),(6,119860593524869),(7,15101255893),(9,119860593524871),(11,119860593524883),(12,9335065911829176156193),(13,7821991513133123534903),(14,3984960646211910934569),(16,3969690555134157295794631054417257624540094470),(18,886396201694713413435002290217),(20,101167351103521),(21,136354811519096),(22,139649050722388),(24,547232369144430752099806093448),(25,8892344054060146917409),(26,9335065932723656384674),(27,16175112405),(28,139104932773974),(29,9445818456958840709280),(31,125908376666164),(32,105181121531399715324141601),(35,626470505961032921106491580502),(36,13208337187768711176199),(37,262464748901864310168371920935),(39,1117018615964434484),(40,136349911810081),(41,594281345004088347285681094708),(42,9408924968811085684881),(43,16711950505),(45,124826276857169123924820030),(54,2150079032935904588249800676261892),(63,9408920465211793768568),(64,1085495068176449671),(65,5192893617573409751575610742939785),(72,125908376854580),(73,14020088513050473963580),(76,62870636662084321626095751),(78,8301859079322012647457),(80,348490354663245759138218323315695886434320),(81,118211727753270),(82,131402243891334),(83,140204376522854),(87,8412431456273702166628),(89,11602063196714194306022072198582039994469959573524),(90,12282200097),(96,4686036006804967055413),(97,1376296),(99,8302034753246813479057),(100,42041724011790268927789950927698673716),(101,57126431012786485378416662),(102,140204376522838),(104,32038969464750270773895174),(106,2150190459327278751542655389589525),(107,11602063193991935350354824634216382410221104119837),(109,1116978477548609557),(113,93997782959210404992327709),(116,86321663205428),(118,117107988783156),(119,86321663090740),(120,14295474309),(121,117108525670452),(122,117107988668468),(123,702643465285042229),(124,175929444237329),(126,708140088780875086135868735505),(128,107598678058756990325628973),(129,1387172460864380948),(135,138546787303478),(136,1396163717401862163),(137,255041944517008944324290019359),(138,8782570592510548355729655484293158),(142,1387177408263913501),(144,130870499897164874715144233),(147,5192923331156999191128259740041336),(148,117659959279767),(149,3449191),(152,3137823),(156,314473645684251962642765398038),(157,74961518342852483327508600),(167,1491011),(168,314474552710793190325012996128),(169,38091780377421361216578730962790555272452992466973),(171,309521584107501461300740268052),(172,11363739317949035880468),(173,37783396497497736975130653),(174,309519165370220336678976094228),(176,708130115659372115451963482134),(177,16175112397),(179,557140121105158535093331165341),(181,7261909806448783873882737955119110),(182,945894393560867997995703713862),(183,4686022485557838610463),(186,767554863178799545422083964932),(187,1135028614817218715),(188,1135043460908884088),(190,66797837569716713251332125),(191,3800484176835083935785),(192,2576128492272046993798201084141572),(193,136350046027809),(200,138555177050236),(202,1139543212245565526),(204,9445872508401713119451),(206,175928370511920),(210,123154966257680),(212,11806997171149904248886),(213,123709756268701),(215,8855437072709656502429),(217,8620910540316525224013882622099503),(218,77380587624847383616520312),(219,117659959279639),(222,13577312605488242360361),(225,9150148078140572213277),(227,572025878662783007),(228,125908376854675),(231,4686036004052832485408),(232,15385147566804842225684),(236,1148550411231813822),(242,1026874047126208553),(243,421967749017621098016838501415330152333316),(244,1013406683718885509),(245,1153058409375137845),(246,66797837569716713251332128),(247,1139537164662710374),(249,1013430876867125393),(251,11363464594522804396052),(258,14020088513050675093573),(259,10773348923201055662084),(260,95119098552372),(261,92919806599220),(262,125905154768936),(263,66800124974994004050894880),(265,131955623403632),(266,11363739314100409442324),(267,774711505958502453),(268,1026915284316102788),(269,1031448024021442708),(270,1026915284114505781),(279,10846928735012546469894),(280,262474118076930293647676858374),(287,38387674687635794681921556),(289,71947041444919403689405532169012740118),(290,59152998851748664614266525761457676297),(291,8560118009300698333224),(293,117658347823127),(294,9445872513348574822452),(298,2287643992258695634966),(299,37783101241478125596180500),(300,279808000370424893023302664236),(302,37783101291044111051563044),(304,13208422760010325221414),(305,9445746396066267529375),(306,314473646385444452012183388222),(308,8560118003803140194344),(310,18740379562073483647385622),(311,1806001728584532012),(314,76472675504760984815050820),(315,67402300461503032393654310),(316,42540448221151261597998151962686292172),(317,1720444884227964975),(318,33249260523574189116170278),(319,4686035974915774218262),(320,206716307046501),(321,102266259734690),(322,93091568025197764837515309),(324,38387453326706908757991446),(325,6247705149970195509013553187291140),(327,63477898356985088577031112086896042078),(328,139652339056761),(330,515044717463179285298995593348),(331,1153060604707446836),(332,10470162465),(335,37782916638933248909770774),(336,1139547610023633080),(337,130302598029444),(338,136353737015396),(339,945894393560854487196821233711),(342,63473212974265539158703144723340951583),(345,123709353992340),(346,13208337187768711503919),(347,519972560685183296788096161571960277794847),(348,66497856775238581174181940),(350,51344007512731205387563696612996251701),(351,126035018222850515277357075),(353,114362363994247),(354,77380403053824951515848824),(355,38388007003782237519675452),(356,72240992360238507778736264),(362,175930249420817),(366,123315119551120690450546719),(369,139103723774005),(376,210015244632123),(377,943345372953688209717109497897),(378,172882219891467661308025218158220500336679),(384,14646976032994075500562),(385,85771907293237),(388,1387141674136010772),(389,4259929638372505564529667108835480893705797676),(392,126038375570817519389696053),(393,103916265185332),(394,101715899752500),(395,122408351476000664844861506),(396,846777896022474804),(397,103366442385460),(398,103366442254388),(399,101166076821556),(400,103365100077108),(402,125732749820418261667618847),(407,888879335660382870523494055958),(411,101717107875892),(412,136901614297140),(414,35063018228437495063158829),(415,101717040758837),(416,136351858475061),(417,8265145765949974241376),(418,136351858360373),(419,4685981958111746252841),(420,2576175539735642270459263160066070),(421,8855400995527280353366),(422,1135037413527888044),(423,38388006967746293205024828),(424,38387933167259749374681126),(425,8781663607213365256334),(426,38387453524891682654838822),(429,13208337187766362595375),(433,7646782895130054720405976321114141),(437,623986465190412817462295601238),(440,4685968447862754172966),(443,4686035992507154948113),(444,307041168527758110209454997532),(445,842263300809064500),(446,139100906020916),(449,139100905906228),(450,139100905775156),(452,1116972980930379863),(453,1153060608935690453),(461,38387564205356124442370086),(464,1720444884026351671),(465,38387896273771601955577897),(466,139652204839033),(468,77380587521268440947433524),(469,311992928758686608703401328670),(470,860288146021327007),(471,38388007003777839204311069),(473,1396149973036736519),(474,38386604776479519527927828),(475,9408979020254092689623),(476,7221164283057729681927172636057668),(477,1035950524204638342),(479,93091826531820773950365716),(483,1139534415615606897),(486,76171182117838039444594852),(488,9445872508951267483836),(489,1711436585126035509),(490,572025877991653407),(491,887298196832829572),(492,896305396087570564),(495,257522057164249040121491521541),(496,1459212463857246212),(499,4612235513110284541984),(502,74961702855361106359713912),(503,25390246427791075900964868),(504,136353669636180),(505,1026937276964839556),(510,1468220762757849094),(511,391846156621488159),(513,38387896287281850947977286),(516,9335052418626105172130),(518,14363033721),(519,1035945575865442438),(520,33854018585813373099032620),(522,38388006967745192753856543),(523,124826276857169123924754470),(526,63473212942078795389283487209023193132),(532,9335047914476721348704),(535,15053020595190753755202),(537,923326993851793540),(538,38387859353233814460817437),(539,3210012724991399206944),(540,932334193106534532),(541,4612231011161065381917),(542,1387175209375014941),(543,986377388634980484),(544,4686017994055792066591),(545,139652339761278),(547,37783433336941040001228877),(553,13208440776058035019846),(554,172883881487317051625025712916627483803678),(555,623994323909329234525431701700),(556,10920981455022487576612),(558,13134545706772720951337),(559,1153045214363517088),(560,38388006967746293205024816),(561,138554371768461),(563,89767428088344877858275366),(565,13577312602189103489072),(567,1144046262788169905),(569,136903559790678),(574,855785096552194183),(577,10604478497),(578,15033679905),(579,15033663521),(580,117658214146076),(582,8301746488227723116574),(584,123159731748960),(588,9482765997098351075516),(591,1153060608935731413),(597,175925014814737),(598,131956496613585),(608,1693419988130340905),(609,11363685274753373151252),(613,123153758814294),(618,37783101291044113199169589),(628,8560316192426536075462),(631,38387564200851427450871861),(632,9187564039927376355473),(638,126458199482470),(655,175930383761439),(656,16711139413),(671,2150173130585465956269840052797468),(673,2515281263158786803703400460992540),(674,2515281262251981731506388558430236),(681,1139540462795194525),(694,123159664599136),(696,2287666511357552099350),(705,108210667240147478122979360),(715,125358687854692),(717,1148538315798208669),(718,34156213174242234534854688),(720,5152346105344007452123732333994004),(721,170427993702431),(723,11363757332347545362452),(726,1153045213423575185),(730,16711843966),(731,139102516387973),(732,4685968438513214160927),(734,933476915768205935779273678868),(735,123159665344598),(741,5192910944804508034723052925460600),(745,2576175541247758991868556340953154),(756,1044949473967538311),(758,1842040974185308206),(765,4685936917164583174191),(778,9298240004618901397700),(781,1400689311288770622),(783,76472860080309007312625748),(784,17046683745),(785,136354945024120),(801,3969690555134157295794631275832246199942234148),(804,13577312604388730732585),(813,37783212016548397403242513),(814,13429788193594314162220),(815,37480722248663321169739820),(821,123709353599123),(823,487302628465918862921509093492559708536876),(824,4686036006804967096351),(828,108203030288100962167283753),(833,21104030033901339282340340698035241020),(834,13503584177088541343790),(835,886463599641382996314285588558),(836,1148550411634614448),(840,1144046262788145329),(841,1144045712428351662),(856,13245334270803194994789),(858,1391629878520086536),(865,169330361147421),(870,2292174746032384111996975356108806),(873,10920940922624901677063),(876,131955623329879),(896,120410818715796),(898,38388006967745190941876272),(917,38388006967746290587762729),(928,940927521757207830731604533268),(931,4649875533854591027643909413584288548213080108),(939,8302034749398522790045),(942,125909182669013),(943,1396185707164516383),(944,1751958533056086060),(945,1787965337157812228),(947,1823994134176776196),(948,3318039),(949,1842008532686258180),(951,15385147558008749203476),(953,3514653),(954,11843318661460032880688),(955,35061136435335603819905044),(957,1441220606745362485),(958,3481873),(959,13134644792563942072388),(962,3449113),(963,3514649),(964,3547417),(966,3318043),(967,302092432050332777926875299860),(968,262470492037476332793191841836),(970,3514655),(971,3547423),(973,3252517),(974,9408852910117939150934),(976,3252519),(978,1441214007326769193),(979,3449129),(980,3481897),(981,3547433),(982,1769972931565568044),(983,262470492258846274375257702404),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(988,1153045214430224529),(990,14942340130748496445506),(992,72845455256526777952116878),(993,37783433354932895636430868),(996,3547445),(997,2924855),(999,9445872508401713111253),(1002,3547447),(1003,16644735073),(1004,103366442131508),(1005,1288081174165708814),(1011,3547457),(1013,1044962121102794887),(1015,3318085),(1017,3219805),(1019,3252551),(1020,3318087),(1021,279807395833728110513388732462),(1022,933473892936837314568285249577),(1023,15385134060406556999730),(1024,14610298737421724516418),(1025,3318097),(1026,3318109),(1029,3456759802610970293228846919682433648594952196),(1030,1697926885889466390),(1031,1026900988382969956),(1032,3416405),(1033,999917328065093779),(1035,2810177),(1036,238048428654621),(1037,3514711),(1038,38387564200826136200339488),(1041,954843394345042004),(1043,1134987379439861884),(1044,14020088513050675290157),(1045,1143994578694602878),(1046,2150173131189928875084353894891550),(1048,131951194325124),(1049,963850593599782998),(1050,1396172513025081391),(1052,886458763716739102561779728391),(1054,819735405523927094),(1057,3416421),(1059,3481957),(1061,59156568563266547544185103954687098884),(1063,139103322153108),(1064,3481959),(1071,1035908187637710950),(1076,3481969),(1077,1008886589873487968),(1079,15237560107816880586802),(1080,314474553190377011044069670941),(1086,1153045214429700129),(1089,4464634540573118038048),(1090,38387564200847579160174645),(1093,8458022326779394266463513256206342),(1096,574474001996524934583878295665),(1098,3137905),(1107,38387859407305048609521695),(1109,123709353599028),(1111,111225861386506744732450857),(1117,176475307556895),(1127,62871706577752443885592712),(1128,419247152002633912475140212974032112369668),(1134,1396149973305188390),(1139,9445746390018416697501),(1144,9335137994716411568180),(1151,4686036011203080994878),(1158,1693419988130340967),(1159,123709353599109),(1162,419247152002633912475140212972383449022470),(1163,59544208847036598541131836),(1167,77078319244940828349309135),(1171,1139543211977195725),(1173,1153060607123488925),(1176,633902377990565719612000018577),(1177,136353803845717),(1178,9408979020254294057173),(1180,1860056471401062438),(1182,4612235521360111583261),(1199,11806488217657130016797),(1200,68009751991578509574258824),(1201,1117012568181407864),(1202,9408852904619977990301),(1203,792344495188874540259801538589),(1206,76473450493253093336817872),(1207,1445725307763671102),(1209,108202919607636519910367311),(1210,8412679134459850465366),(1211,138555176222816),(1212,287220829493792815807532867604),(1213,126458199326805),(1214,4612068853535994019869),(1221,1819524075560099884),(1227,563012082606710825),(1229,139102516707485),(1231,1148541615004549255),(1233,117661972545566),(1236,314474553374984092509960724574),(1237,4464580473187998277652),(1239,4464634540573252354080),(1241,1116972980930379896),(1242,1441221707330674705),(1243,4464580469339237646365),(1245,38387859407305049414828063),(1251,1441220607819104301),(1260,126035128867289459990233148),(1268,31434358890913976117501960),(1275,1013431976244519057),(1280,1616862092596797462),(1281,61147003104702867452716371966354128924),(1287,34155954712645874571542550),(1290,1441321209106374685),(1291,4464634545523873267729),(1300,10604380193),(1301,1441184869798633501),(1302,76473708738652473339125813),(1303,126458200227942),(1306,120960574447668),(1307,136354475212887),(1309,2353039321721917269672125079879748),(1311,3383639),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,14093884496544566927422),(1316,116556286443604),(1318,1860056471401062422),(1320,1396149973036736534),(1321,38387564200843728721977375),(1322,3383679),(1324,38388006981251043833643039),(1326,123709488226454),(1327,1261054626854256648),(1329,14295277620),(1330,38388006967746293205008432),(1331,851275997957562420),(1332,1387177408264028189),(1333,8744711522236567945300),(1334,13208364209916567396422),(1335,314471832996706020120186093616),(1336,3121473),(1339,314474552489432272435614580767),(1340,77078356079878331919204404),(1341,123153356210272),(1342,111225640025578959729721392),(1346,101166680801332),(1347,38387859380283454536474665),(1348,18740564052032768300023828),(1349,15101239501),(1350,14020088509751603200059),(1351,38387564200851427920756767),(1352,500914421643819640010615308132436888911916),(1354,1139514621251829812),(1355,13208337187768711651407),(1356,1148557008301629628),(1357,8486529217774857560160),(1359,38388006967746293205008422),(1360,2629943),(1362,140754200436920),(1363,123159665344608),(1364,1139531116677685405),(1365,1153054010859290784),(1366,36572293687334791498874900),(1367,139102986403949),(1369,16711139414),(1371,139102516387892),(1373,9335137994716412084412),(1374,959370087072161844),(1375,968383332164452484),(1376,140754468700221),(1378,968361341596360756),(1380,1153060607123234868),(1381,139102516387988),(1382,9150409306713055330424),(1383,3416373),(1385,9445872508949925167261),(1386,572025879400980511),(1389,210560637861920),(1390,7859141733400089698356),(1391,959348643239198748),(1393,11363649242107258052628),(1394,9298280541413594374357),(1396,959367336615452819),(1397,3383655),(1401,139103322152981),(1402,138552693194873),(1403,1144045712428294318),(1404,633901471333153050184327495877),(1405,117659958681654),(1406,120960574529588),(1408,1387164214124453908),(1409,1139547610023174196),(1410,4686035998005518549021),(1412,11400650854583918886972),(1413,309521886338902304169849552916),(1414,115466288296764196480933943),(1415,117111746961556),(1416,6267898465674821210111801543262261),(1417,3121463),(1418,1396185707164614694),(1419,11807303344999421444116),(1421,38388006981251042155921440),(1422,18740379530543337849405457),(1423,846777895552704564),(1424,14020088513050675388461),(1425,127558718496932),(1427,1441185969645740053),(1428,38388006967746293205286953),(1429,990909026547056753),(1433,1031425480274780212),(1435,8117288054694580748349),(1436,11363716799950899028004),(1438,126035128889807458127020068),(1439,1441221703438303264),(1440,9445872508950931677236),(1442,1139543212245655728),(1443,9445746396065931976861),(1444,38388007003782237519675484),(1445,1396185707164639270),(1446,1085495068646211720),(1447,1387177410411552821),(1448,8855464076159572877366),(1449,8855400994427634491478),(1453,633901471333153050184327495884),(1454,37783433390988081404280864),(1455,4612235516959112167456),(1457,8302034746649542385821),(1460,123709353918621),(1462,1711436585663037499),(1463,572025875844210710),(1464,175933739221024),(1465,1044949476651892871),(1467,959351393092788276),(1468,4612194981816908029997),(1469,2515281262251981731508037960089628),(1470,7859209280796557885492),(1471,1387155418031472676),(1472,11437445230550092947487),(1473,1720444882952634419),(1474,175930383663135),(1475,1387137825576951828),(1476,1441220604396306461),(1477,170427993604127),(1482,1711436586065690677),(1483,74961702855360006243737720),(1485,1032506372676056076587421311017),(1486,1878069769794920477),(1487,1139527816062410804),(1489,15790975927630359339028),(1493,9445872500154502996125),(1494,1139511871331786804),(1497,76169300279688057769386131),(1498,1720444885033271351),(1499,117661972529180),(1500,9445872497402972487732),(1501,2287643989510319243286),(1502,544994935452770372),(1503,138552828133500),(1504,139652204838999),(1505,8302025743298779676831),(1508,9371959420870940672028),(1510,175930249445405),(1511,954848893044170884),(1512,72845455265533977341075592),(1513,14093884496544566927454),(1514,1013418780964036744),(1516,314470926191642825358326612016),(1517,7563885733583007129735),(1519,13171538285660035973180),(1520,1153060607593242676),(1521,314470321470415540720478142508),(1522,34156213174254881468891177),(1523,279807698323500495343442067494),(1525,131956429471856),(1526,287236245327382478658266857508),(1527,138555176960124),(1528,1153045213960839328),(1529,76170222351147474696445993),(1530,21103725755664602793293956060455157782),(1532,1387137825308483604),(1533,9445818456959444705440),(1534,9445746393866908729503),(1536,1013431426018943109),(1538,76473450466227646140825776),(1541,1153060609002873020),(1542,8855473099851636269140),(1543,572025875844210717),(1545,572025877991694367),(1546,13208364209366676987945),(1549,1441185968370737169),(1550,138551150108828),(1551,117111142899764),(1552,1153045214563803169),(1553,4685968442362444513312),(1554,314470925933343354736590716945),(1555,13208364209916567396390),(1556,139103322153156),(1557,963856087936049173),(1558,1396185707164614687),(1559,66497856797758229383905413),(1560,14020097521899197399100),(1562,4686036011203080773682),(1563,1085494518890414216),(1565,1720444885033402430),(1566,1085494518889906311),(1568,1135007172124975158),(1569,1135033560404377661),(1571,14093884498192089202719),(1572,38387674840760930791579668),(1573,136905372737720),(1574,36574286156374983437443101),(1575,986405429536940085),(1576,8855464076159304409142),(1577,1148550411231936732),(1580,9445818456959444811983),(1581,117661972045908),(1582,9445872508401713119445),(1584,35062058772539289297477652),(1586,959370085729984564),(1589,7822090597270244720668),(1590,1153045213557817503),(1591,2150190453584401461496005454520324),(1593,1116968032187777040),(1597,9150242661430939549736),(1598,14094708658023879335967),(1599,1441214007192395808),(1600,136353669718100),(1601,633893310308972276956525748278),(1602,136351858475049),(1604,968361341395042451),(1605,2251609938311388875172779078991902),(1606,519972560685190730473846523740230540312606),(1607,37783396461468940560269372),(1608,38387674912839417496821815),(1609,1117018059497611305),(1611,170428463505427),(1612,257522057164172480027539349524),(1613,4612172457767900258321),(1614,8302025738897511932049),(1616,108202698242201285109932073),(1617,108202698242202934377373737),(1619,113945944534685604750417968),(1620,1080985420899664029),(1621,16980287693),(1622,9150589481488032718968),(1623,9335137996365679403184),(1624,136353871233126),(1625,7261716721353888740840251425882213),(1626,136353871233078),(1627,38387453520386983515840553),(1630,7674638256169058181253),(1631,7637744768020833730696),(1633,11363716796102272688133),(1634,1396149973036711967),(1635,122060220391559),(1636,1445725307562344510),(1639,136353804124257),(1640,140204376522806),(1641,14020097521898996146236),(1642,1000287590490664064107285938198),(1646,136353871282296),(1647,74961333834901890245099640),(1648,9150553404306864611439),(1650,1720444884831576111),(1652,881448370989392170525762625604),(1654,108203030288100962368938063),(1655,1387177408398270484),(1656,1396146124343336982),(1657,981902929958592674),(1658,113945095885372422286073888),(1660,107598678076773038438522948),(1661,307042075775538654741461844009),(1662,9445872500154771832991),(1664,1441221708136013856),(1665,1459212463857246217),(1667,1441220604194979871),(1669,1396163716931960851),(1670,10920940921525859852293),(1671,562982392705581078),(1672,118207567093831),(1677,1441185968370720785),(1683,1819512527466668073),(1687,13208332683068297371689),(1688,122060219670551),(1689,1044962121573073032),(1690,4686036008454570074160),(1691,1117025213370474616),(1692,2213857014314590003222),(1693,38388006981251042021662752),(1694,76473745654669070161535025),(1695,1117019159478968419),(1696,314470925933374879933646839830),(1697,210560637919251),(1699,13577312602188096593959),(1704,136353669906519),(1708,1860056473280561207),(1711,1044953325009772679),(1712,1085495066833854599),(1714,8560316187478465282246),(1715,31132127499066211769253910),(1718,14130777965446639697951),(1720,14093884491596093440062),(1721,1842034377115516977),(1722,4685743240939995267094),(1724,1720444885033402462),(1729,4612194984565083021341),(1730,136903559659574),(1733,15369732309),(1735,9445818463007429894320),(1736,314473646274732458521425010729),(1738,107598678099293235598630948),(1739,1153054010859307168),(1740,1121528813467713696),(1742,14765695109),(1743,1441220607818932253),(1745,314474552489265612859512143894),(1747,8818588628804915822788),(1748,1441182120549810207),(1749,1950127365711798301),(1751,7261830578286269596025549368918022),(1753,1153054010859307228),(1758,1139543211977195740),(1759,175925887426591),(1760,36574286183420223587663913),(1762,1013431976714281105),(1763,1013431976714297489),(1764,828762940978290711),(1765,1396185709312139317),(1766,1396180210076278806),(1768,9335052420825128099997),(1770,15369674900),(1772,954843394345042007),(1774,1387155418165714973),(1775,38388006981251042021474335),(1777,15502852163),(1779,123709689569415),(1780,38388006981251040142417949),(1783,136353804124245),(1785,2576128491667288936085707345477676),(1787,14429438019),(1791,172884213875458018691234231915361341915180),(1792,1607818055877165076),(1793,1139547610023428253),(1797,963856090553565245),(1798,999917328669073543),(1799,1153060607929049303),(1801,1441185969176043549),(1804,1720444884832075831),(1805,131956026753228),(1807,1396185707164639263),(1810,175926021685277),(1811,1139543212447015076),(1812,9408960997608440193181),(1813,1396185707164614678),(1814,1396185707164639254),(1816,120410818699412),(1817,125908847075476),(1819,175930249560093),(1820,123709487833223),(1824,38388007003775639509983263),(1825,9445881507354093740240),(1826,1441221703773904944),(1827,572017631386066966),(1830,12876304794493026664514),(1831,11437553313092724973609),(1832,3136225748696426758176),(1833,136899667083292),(1834,136903425425462),(1835,38387564200851427920691238),(1837,6530426655509198405654),(1839,113945944521174806136946767),(1840,262460819745340580137078677510),(1841,14093884489945752133694),(1842,4686036006804967432262),(1843,1008926177124515936),(1844,1022632168259496368033604354070),(1845,170427993727007),(1846,136353804877944),(1849,1387177408263913492),(1850,1400652473152299037),(1851,2213857014314522877974),(1854,2576175538829833561149505236582446),(1855,9445818456959310487711),(1857,11437445230550093045801),(1858,14093884498193834369086),(1861,1153060608667295957),(1862,309519165997544756919495245870),(1865,7010591510957521100935),(1866,594281344856446823657687580808),(1867,1819512527802261548),(1873,38387674687635794682052628),(1874,35061136430830904479580180),(1877,107598678076772488547999780),(1879,1819512527668027438),(1881,107598678058758090038738980),(1882,314467297384812425589882609684),(1887,860288145685758111),(1891,1441214007326769199),(1893,14093884496544566591535),(1895,14094753694022032130095),(1896,13577375657532561621039),(1898,9150598490336890331256),(1900,9335137992517052792977),(1901,9150598493085333971064),(1902,77380144848943670346776751),(1906,140204712927451),(1907,1873531533537984534),(1909,1720444884026376243),(1910,4686036006801745813524),(1912,9298240004618901233828),(1913,8892267488467496304775),(1914,108203030288100962167349295),(1916,172884213794315999365151217887529065201710),(1918,13577312604388730724400),(1921,9408956494009484279928),(1922,1441220602986995729),(1923,8560325195776425787526),(1926,2576128481994812368921111155761158),(1927,314473646274736963223181254703),(1928,1035927981732978822),(1930,2535563671855448907461402672087084),(1931,1085495067304034440),(1932,9445818463007429730480),(1935,7637744768021773295752),(1936,38387453479833145385943057),(1938,14093884491596093440031),(1939,14093884491596093177907),(1943,14093884491596093382687),(1944,8855464099249048592480),(1946,9298240004618901307588),(1948,136901614182452),(1950,314471832295522556093642571796),(1951,4685896366076239069216),(1952,1459226208289464324),(1953,1153045214430617759),(1954,262463237855265752722788368388),(1958,122113314206249756928679968),(1959,9445872500151751557277),(1960,1693422187489140777),(1961,911231467998003576728762228781),(1962,11400551742402673942569),(1963,111225344864159680141066285),(1966,1139532216055480416),(1968,1013430876330262687),(1970,4686036011203080978492),(1974,2576145827361938065879353392439327),(1975,1396198906136027189),(1976,1116971880478482441),(1977,6247244631740855176926266120110086),(1978,67128589940392044460472240269846380564),(1981,139102516387987),(1982,136905304703030),(1983,1720444884832100399),(1984,8301967182756440096913),(1986,1153060607929000124),(1987,9335169515514951745656),(1988,123157584216160),(1989,62870046294216368882516103),(1990,10330604571072852557832),(1991,1139534415614607388),(1992,8194856082979735404881305390972934),(1994,11363716799951167463444),(1995,1044958821762605192),(1997,1085495067840979080),(1999,139102919499972),(2002,1085495067438268552),(2004,38388006873147058442993686),(2008,15089733899766565249030),(2009,107603142224867123278454820),(2011,8265123246852460290144),(2014,14093884491596093415511),(2016,127557309071495),(2018,124826276857168574034927678),(2020,13577312605488510992429),(2023,277330607474187983474303238160),(2026,7181353014),(2027,208915598762037),(2032,8302021238599640678559),(2036,945894393560854487196821340198),(2037,72846562295392469364818062),(2038,1000371008844342418965220769836),(2041,2576175536713622981926657091674158),(2042,116560447070262),(2043,117661972742198),(2045,1153060607929049247),(2046,4685999967559836205088),(2047,572010482547023901),(2049,1441220604396478512),(2050,175925887311889),(2055,4686036011203483729982),(2057,2211045119104011747347490360803356),(2059,2150170653798176453410861072367660),(2060,9150598491986426708088),(2063,1121476580557750358),(2064,1139547610023633084),(2065,1116972980930379873),(2067,20771337609745775837220521830676529156),(2070,20771337599841348607198328976205774877),(2072,96722367338178761611206704),(2077,314473344264683521396938883134),(2081,125358553464919),(2082,125358688600164),(2083,210565000036383),(2084,572025877991751711),(2085,13208765033582005379170),(2088,14020097521898996146268),(2089,1396149423549374486),(2092,4686022494353931821085),(2093,120960574529683),(2094,628949710696143916159818317878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752635 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28208cc6f91171 0x643aa80b50372 0x75404e86f50066 0x462050c0290672) (w 0x164c61081bd0cea 0x1bfc43f88690142 0x230c46086130daa 0x1d5404e88bf117a)) (q (w 0xce437a80190066 0x75401483370186 0x141c37d89d08033 0x64014833913da) (w 0x14340c1401983ae 0x123400c80290672 0x640e08483090a 0x143400788f48033))) (q (q (w 0x240a014c6ed1206 0xa447c850f0dde 0xa8428288f88053 0x268c28389030672) (w 0xa6482802911ee 0xce25b862912d9 0x143c1d2800f13e1 0x2863a883d0813b)) (q (w 0x21aa05ac5071301 0x143441141198a1e 0x143c4358125801e 0x14fa0a4c6ed1366) (w 0x141c419414b8892 0x1aec1659030829b 0x1ce42b586731b32 0x1f543ee88a1176a)))) (q (q (q (w 0x1c241cc832d1482 0x217c11386e91056 0x24dc37587530c66 0x20cc08684b7029a) (w 0x5561eb80c31062 0x4940b8c6ed126d 0x14344d9417387ae 0x390a0c3c6ed030b)) (q (w 0x1bbc49b41a78e96 0x20cc0aa89130a0e 0xe220aac3d702e6 0x5cc419815500ae) (w 0x15c0f583a882ab 0x155c49b8c4b0c66 0x55449d87510a0e 0xf5c0b988331062))) (q (q (w 0x15e0b988331bb2 0xf5c41981710232 0x15e02b886b0a0a 0x30a408cc50510d5) (w 0x5560a480571066 0x208c28081871065 0x408a0aac82702aa 0x30a0b8c86b0dda)) (q (w 0x12dc25641738c6e 0x6b656f8c6a830f 0x38320d8c58d0f39 0x163c1a141eb8b3e) (w 0x6960ea81a48423 0x2f6a11dc60119d9 0x12841a941db83b6 0x9c60ef8c9c847b))))) (q (q (q (q (w 0x20a215dc03715c9 0x182433c42e98dba 0xcc60e08da885db 0x3c3a199c00f1809) (w 0xf3c3d743438d02 0xe060f0893086a7 0xf7a19ec6e50679 0x6fc21a40e781ce)) (q (w 0xa9e15582a6837f 0x742155c67d1cf9 0x182c54341d186d2 0x4563728114870f) (w 0x20a1c4c7091d9d 0x1c9c0644083897a 0xea635f83b88193 0x16f20f3c1fb03cd))) (q (q (w 0xbdc66a43b98dc2 0xf3e33a8f6c877b 0x30a1e8c6350185 0x82406142eb85d6) (w 0xf5e31c80c28413 0x30a1efc62b0185 0x189406144138c62 0xcee19d80c2886b)) (q (w 0x30a177c2ef0185 0xb94061425f84be 0x1ee03d80c285cb 0x30a03ac0750185) (w 0x1cc061406f80de 0x82e10580c280e7 0x30a19bc3370185 0x8d406142338466)))) (q (q (q (w 0x8e611c80c2846b 0x30a03cc0790185 0x8dc061425b84b6 0x11fe79c80c2846f) (w 0x30a135c26b0185 0x90410c40c384ce 0x85e12082168433 0x1f2133c2410c75)) (q (w 0x9041a2407d8482 0x906120833e868b 0x54a19fc6e11621 0x182405941538dba) (w 0x120e31488308167 0x208a245c187083d 0x12364188509006e 0x17942f5829d042d))) (q (q (w 0xa7637689b2842f 0x15c245848d1ccd 0x10e421f843307b2 0x2e6a14ec29d0906) (w 0x10ce140887906d2 0x1d4c374833f1055 0x554319850b10d6 0x7f473981851062)) (q (w 0x85a21fc0e102aa 0x10fc40781850c4e 0x17aa0c2c0571062 0x20c41ef829d03e2) (w 0x312a0f8c18500ae 0x2d3c435883d0676 0x85e41881550a16 0x20ac139834d034d)))))) (q (q (q (q (q (w 0x97c19f83d91b1e 0x312c25b8b4d083e 0x142c43582170ea6 0x7c428689b307a2) (w 0x1c5402b8831030a 0x3c411415582aa 0x137a0aac17102aa 0x15c5b4805701ee)) (q (w 0x3de0aa88330232 0x3762041c3bb0105 0x3de0aa883301ee 0x369c20f808300f9) (w 0x312c25b847f084e 0x1bac07b80570c66 0x141443588310ea6 0x26cc80f89b309ca))) (q (q (w 0x1f66728fce80af 0x1072041c12500ad 0xca419682fd0562 0x15c0a4814c81ef) (w 0x386417480f68233 0x277a07bc7090732 0x12dc69941258a0e 0x5361ef86b68293)) (q (w 0x55617582e50505 0x5c644f885302d9 0x16820c2c0490279 0xfb20d3ca2306d2) (w 0x387c65a41f18b16 0x97e45087d5042f 0x9ce4de858f11e9 0x13605e804d0171)))) (q (q (q (w 0x15ac363904b09f5 0x294481d873901f6 0x2bac44087d5074e 0x1b6c37f887714aa) (w 0x1bec4c140b98cea 0xbae37b89e4853b 0x278c175839902fd 0x184468683ee869b)) (q (w 0x34c17d830e87b3 0x174c33a82ea87db 0x124432689e7133a 0xfbe287850713a2) (w 0x260c47c80b913c9 0x1bec0f589f10dee 0x72465481190de6 0x1a541f789e31b16))) (q (q (w 0x26fc28389d101e2 0x3cd205cc50f0a1a 0x2e42ff8f3107d2 0x143c28689bf0d2a) (w 0x1bdc54d40b98e2a 0x26fc01b850713a2 0x21aa078c50f0a1a 0x107a1f7ca63183e)) (q (w 0x3e7c6798e670946 0x274220ec9251956 0x399a21fc5070de6 0x120e0798b0f0e02) (w 0x1dda219c6110865 0x194128448b872e 0x3846ea89be891b 0x1ba44f64491819e))))) (q (q (q (q (w 0x260a21fc43f092b 0xe3c0f344a18dde 0x55e36d815683cf 0x342c41a81e708b1) (w 0x1f1452087a9064e 0x79e11382f70f7e 0x17f2193c2cb0185 0xbaa22cc40b0472)) (q (w 0x7e454844ad8c0e 0x2cf46c18a8d0e16 0x182436e864d0126 0x21a43ef8a4505b6) (w 0xdbc0e58c7f0fc6 0x18b430a80528127 0x390447c44af87d2 0x21aa25fc56b0422))) (q (q (w 0x46e66384fb0236 0x1eb400381011a19 0x50c0a0816b0fea 0x32840cb8193008a) (w 0x1a043d488510f2a 0x2fd43e887d31086 0x4140dd875f064a 0x15ac10888f9074e)) (q (w 0x17444e889e7133a 0x3312022c2270dae 0x21dc3ea8a551dd6 0x37320a0c3a71102) (w 0x50437f86bf0c36 0x3eda0a0c3a7020a 0x10045be8c891c62 0x331c08d886b07de)))) (q (q (q (w 0x26a20b5ca63124a 0x84465589ef0daa 0x50447c816b0ad6 0x27c433a850713a2) (w 0x32a2192c607087e 0x56a264c0b90802 0x149426488d7095a 0x27920adc9eb0dc2)) (q (w 0x235c33a80b9080e 0x3cc432683af0ba6 0x26740ad8d8b13c6 0x27ac21f89f113ce) (w 0xf943148f168173 0x399c6798fa482b7 0x344402d43af924a 0x3da256ca551ae2))) (q (q (w 0x21dc3ea8a4514aa 0x21c207bc88110f2 0x3ec71544c986de 0x87c165826a899b) (w 0xf247e287dc89c3 0x13cc2708c2689e7 0xc6c10689e30c02 0x2e7c46b828906ae)) (q (w 0x11fc1eb87070eb2 0x14044df8399141e 0x27944f586751402 0x43421f89f10dd6) (w 0x1c1a144c6ef1306 0x11fc1eb8b9f0eb2 0x89c13083a289c3 0xa2424384e10c12))))))) (q (q (q (q (q (q (w 0x27c44f586751402 0x43437589e5087e 0x14044df86ef1306 0xc8410c82ee84c3) (w 0xfac53387c10176 0x3cc2138bd1013e 0x69424384bb0906 0x18cc49281b9090a)) (q (w 0x14044df8261006e 0x22d468d88d68513 0x109425184bb0906 0x21443ee8ca107ea) (w 0x181419687d11482 0x10fc4f88399044e 0x18cc3778983021a 0x98401b89e30ba2))) (q (q (w 0x27944e88501137e 0x19645f144838dd6 0x2d74270c53b0a56 0xe641b790591636) (w 0x32a27ac6dd0e12 0x3cc57e831d0a4a 0x27bc68784f511ae 0x120c23f8aa50e9a)) (q (w 0x98401b89e30512 0x2744280810d137e 0x27c437589e5133a 0x32e3778983087e) (w 0xf5c3198d4113d5 0x32a130c6eb13ca 0x1143fe40cb8dda 0x27c4140850713a2)))) (q (q (q (w 0x153c13a4045887e 0x5cc20e83af07b6 0x1b5c4d78357008a 0x27ac01b89e31536) (w 0x10fc4f88399064a 0x2744655848711ae 0x27b428689bf0a0e 0x260c17585ef0196)) (q (w 0x27b428389d10df6 0x184422c40458196 0x28d44f18a9b0232 0x19cc29285ff1b16) (w 0xdbc82c8b1b135e 0x1144f787090daa 0xe6453188d7090e 0x141c4e886fb1306))) (q (q (w 0x32c4f6850d137e 0x2742022c43f13e2 0x32c4f685070dee 0x1ff40b983ae84eb) (w 0xc9425f828113d6 0x278c13a89e51536 0x2c3c55b8dd513de 0x260c02280f30e02)) (q (w 0x141c4df89d10df6 0x27c406589ed0a1a 0x1bb44f64045887e 0x33cc108811a8197) (w 0x27bc5548cab0b6e 0x4cc242848716de 0x11421f89f1124a 0x46e065850d137e))))) (q (q (q (q (w 0x159437f8d8b1535 0x95452088d710ee 0x102427d80fb14a2 0x27c41cc89250dee) (w 0x26fc02286db087e 0x9d608d80cb0a1a 0x19cc1a684591535 0x1cf46c5886b0bfe)) (q (w 0x3dec2b285b70dfe 0x1f5446b88771142 0x4147358255149a 0x9d42b5821111f2) (w 0x10fc4f883991956 0x14344df80450db6 0x26ba13ac11b0196 0x27bc05c836901e2))) (q (q (w 0x1b6c4df811b04ea 0x27c41cc80cb0a1a 0x1ce205cc045087e 0x2e414e40f195b6) (w 0x27442838f888173 0x399a13ac0b90237 0x26d420288b50962 0x3c1c2118427189e)) (q (w 0xdc31683e913d6 0x27b428089bf0dd6 0x372c52087dd0a0e 0x10fc4f882751306) (w 0xa2602280b913a2 0x30c05b829b0439 0x3584177805900ba 0x235a02cc0090976)))) (q (q (q (w 0xf1412a83571256 0x26fc13f89ef0e9a 0x1f7408683990a02 0x13bc4f58dcb1482) (w 0x9d44c1828913c6 0x1bac4f2843f13e2 0x2e44e8850713da 0x3dec435421d808a)) (q (w 0xbbc02c89ef197a 0x6942438cef0976 0x27ac10e81b9026e 0x278c277817f04c2) (w 0x4343e68acf0512 0x9d44c183991b96 0x27b44df86eb13ca 0x2e44e885070a02))) (q (q (w 0x116022843f13e2 0xc741908c8504b5 0x3cc40648f5c80b3 0x121458d89bb13de) (w 0x27c41cc892511f2 0x14944f186d7087e 0x8440b540b986ae 0x28d407680590172)) (q (w 0x21ac20d841907c6 0x114531803f07de 0x15c201fc32313da 0xbdc1cc823f025e) (w 0x235c7bd89ee80b3 0x69402c836906ce 0xfa4435834d00f6 0x10fc4f88045005e)))))) (q (q (q (q (q (w 0x1bb44f6803f0db6 0x27bc4cd88d6805f 0x1ea05cc36906ce 0x2ab46ba89ab0492) (w 0x1640998137034a 0xfc36d802f0172 0xe6437689ed008a 0xbe14e843f13e2)) (q (w 0x182c45a81a513d1 0xe640398071044e 0x1bdc4f286fb1306 0x27c437689ed005e) (w 0xbe0228061087e 0xbc4df850d0195 0x18242338250807f 0xfc08d40b985b6))) (q (q (w 0x32e01b89ea8193 0x89c0bf80b913c6 0x27c406489830732 0x26fc0228061087e) (w 0x27b437589e50a02 0x46e01f89d10a0e 0x389409e83fb01a1 0x235c2438ca10d02)) (q (w 0x2b242e88605196e 0x1f7401b874d13c6 0x29044f588510f0e 0xcb405c87d10fa6) (w 0x260c1cc810d044e 0x26744f7811b0dde 0x18421f89f113ce 0x279428089bf008a)))) (q (q (q (w 0x274428389ed0dd6 0x18142fb40d1807e 0x2ed44f184eb0ba2 0x27ac42888a1006e) (w 0xcb405c87d10faa 0x1841cc810d044e 0x26fc21f89f1008a 0x27b437589e50a02)) (q (w 0x34401f89d10a0e 0x274428389ed0942 0x1ec02240b9807e 0x83c82d40d18172) (w 0x235c0d6886b063a 0x13d4039807908fe 0x26fc68789ed04fe 0x14040d28507021a))) (q (q (w 0xfc4e88045133a 0x10fc4f880d10172 0x141c53d411b8dba 0x46e01f89d10236) (w 0x27b413f8037095d 0x694283810d137e 0xfc4e889250a02 0x1c54068843f13e2)) (q (w 0x1c1a08dc11b13c6 0x11fc55e8a350e4a 0x21ac7bd88d704aa 0x434039807907ae) (w 0x141c55389ed034a 0x1141cc811b13de 0x10fc4f8803f13a2 0x260a01fc0d10172))))) (q (q (q (q (w 0x9a201fc03f0192 0xaf2022c2471e22 0xd847ca40b98cea 0x349c74b88dc8193) (w 0xad480b40d185a6 0x2f8c39c8a6d1af2 0x176a08dc7090ba2 0x2f7c37086590402)) (q (w 0x4ce37083730cb2 0x279454d86070195 0x5ae0b98f188197 0x3400980170105) (w 0x31620bfc55b0a96 0xb9434941a58b16 0x6b60b9816b0d66 0x8061ef820d1c4d))) (q (q (w 0x5c009800d0231 0x32009c03b001b 0x84613180178b26 0x61a10ec1f902e9) (w 0x9262e685c90a92 0x9242c885870019 0x82418d426197e2 0x9d63b38f4c8413)) (q (w 0x82619b83830411 0x9d2144cd73085d 0x9d6191814f192e 0x2ec045809b1c35) (w 0x12a470d404d809a 0x2292026c04d096a 0x3204dc1e103ba 0x44041429d8aba)))) (q (q (q (w 0x2f0a041c0150016 0x1bcc20642b5830e 0xc341ad83aa857b 0xf7467442eb8192) (w 0x10942a68166864b 0x12e403d8dc503c2 0x87c19340838106 0xb2c030824682cf)) (q (w 0x9a402e8044864f 0xd364ba89da80bb 0x12721adc2390185 0x30bc19043619dfa) (w 0x1314437438381de 0xb6c19842ff85fe 0x1bc03a88308757 0x1d62a7800c80df))) (q (q (w 0x5400580110231 0x46287802e8017 0x3f5200ac0c5028d 0xbe32286411c32) (w 0x31639b83bf0e79 0xe6409083b31e89 0x4863ea8e4f0db6 0x65a1d7c2f91d49)) (q (w 0x12408b4015802a 0x1f9c3e48b168093 0x154c35581b4877f 0x10941ab8d370946) (w 0x2afc4c786e5047e 0x27ec82d80cf18f6 0x13742db81730df6 0x2c3798a250056)))))))) (q (q (q (q (q (q (q (w 0x272c0eb852507df 0xac62e44198a16 0x106e66e87330eb6 0x16a429289cb0832) (w 0x337a20cc6ed0a16 0x32ac6ce8cad0812 0x28947ff89030813 0x107600588e10de6)) (q (w 0xd9c17b81051ced 0x107620e89ca887f 0xa9650386010549 0x1494470852f0839) (w 0x1afc11f44198832 0x106220ec36720b2 0x41469c44198dda 0x120e4b7877a88cf))) (q (q (w 0x9fc24180dd0301 0x1b841b48399047e 0x337465a818183ae 0x288c29889b11422) (w 0x8c40544198832 0x2ce4677838f05ae 0x1f243bd83cb106a 0x1b841b487e70faa)) (q (w 0xbdc233402385ee 0x106637684188907 0x1172242c33b0e0d 0x32243c1fd1c02) (w 0xf6c64c44a18b32 0x263c26d86050ba2 0x137437d89fb019e 0x10642928cb10056)))) (q (q (q (w 0x273a20cc6ed0fae 0x89c5a544a98dd2 0x12d600789c08963 0xfa0f7c1ef13c9) (w 0x61c2e344bb801e 0x22bc44a8bd2897f 0x29047b784ac898b 0x325c3b344db8732)) (q (w 0x1efc4508f910faa 0x39c2fd8d71045a 0xbdc1cc839b09b6 0xf12073c6010ba2) (w 0xe647aa439b9992 0x3c4e544db9bba 0x1bb420c89ed09eb 0x7f41f289fa89f3))) (q (q (w 0x5ec16c84651512 0x16b41ab8127117e 0xe7c56986650966 0x694481818312c6) (w 0x1d440708bab1c1e 0xdfc0aa816a82f7 0x6944b18ad30cca 0x5ae00587511c1e)) (q (w 0x2aa425f417b82f6 0x3c921bfc58f03ba 0x32c416d86091406 0x1f743f18a5510d2) (w 0x26c41bf8903170a 0x287416d871502be 0x10644f684f902f6 0x233a1f2c6ed0a4a))))) (q (q (q (q (w 0xb7c63988bf03c2 0x7c461181870596 0x1a82232c56b0b0a 0x21a42a1844908a2) (w 0x308c3f185150afe 0x371445f82df170a 0x28444f6852508ca 0x33841cf815f1362)) (q (w 0x1c541bf89030306 0x27b427c817b143a 0xf9437685250832 0x134043805687cb) (w 0x13603781e1197e 0x13405e808b0019 0x13603781e11daa 0x77402bc4b71785))) (q (q (w 0x1bb420c89ed0a4a 0xa345f18cb080df 0x29545678c3b0612 0x147c1d787dd0fbe) (w 0x240c0c1839f15aa 0x38437389b100de 0x13e429a852906d2 0x1be37683e51446)) (q (w 0x10644f681dd0589 0x1bb41f2806f0eaa 0x295461d40878e66 0x147c1d787dd0556) (w 0x240c0c1839f15aa 0x14a40378a1d010e 0x26c41f28a2306d2 0x1bb427c80e10dce)))) (q (q (q (w 0x6ac0ee82b480df 0x1bb40378cdc810f 0x288c37081a680df 0xe7c7fe8c488117) (w 0x163c5128903017b 0x1441b3856b0b1a 0x320d3c8e101b2 0x1d444938e0f034a)) (q (w 0x288c29c84f4851b 0x69c470828d056b 0x1bb420c89ed00de 0x19d420e41a78a4a) (w 0x1bec37b898f140e 0xf9647080d900a2 0xf9220ec23f1969 0x1bb40d38a1d00de))) (q (q (w 0x28941db82b488cb 0x27b429281a708ca 0x1bb403788e10832 0x69e33a826480df) (w 0x46a0fbc37303ed 0x1c1a132caeb14aa 0x2c20442b587ae 0x10662bf87908813)) (q (w 0x19ba232c67d1bfd 0x2c242d344b39dea 0x154400644bf8dc2 0x42413a44f58ac6) (w 0x106a084c3991c5a 0x8c65842758aca 0x288c32683d31126 0x1bc01589fb04ea)))))) (q (q (q (q (q (w 0x28740eb89b11422 0x1b8469d427593da 0x75c20e441b86d2 0xd9c01589fb0dca) (w 0x32d227cccdd01b2 0x1f5c27c88e104ea 0x1074512427593da 0xac4fd86e503ae)) (q (w 0x3641b389ed0fae 0x15941f744f98de6 0xda469d8cb487df 0x1bcc51283ef1446) (w 0x1bc13a84f911c2 0xac4fd86e503ae 0x107213ac9ed0fae 0x7343798a2506ce))) (q (q (w 0x27ec37280d913da 0x10220e6c8e10056 0x263c20d8a230aca 0x263a1f7c06f0df6) (w 0x97c37d8b831d6a 0xfbc481839f0aea 0xac37989fb144a 0x73413a89ed03ae)) (q (w 0xfbc0e3890284bf 0x1bcc5658a251446 0x73412f80cf03ae 0x71e4f687d713da) (w 0xdd406c86b50b4d 0x29740d58962839b 0x9d6005828284bf 0x10e2141c00b1529)))) (q (q (q (w 0x2c56e43ef8016 0x10760058cf28813 0x3d3a21cc00b1d7d 0x2c5dc44f98016) (w 0xd6005803489ff 0x2afa029c00b00a5 0x2c25745038016 0x2e0058154895f)) (q (w 0x55650e83e519b9 0x2c0426b83dd0f21 0x295456788111d96 0x15e42bf86cb0da2) (w 0xebc72887dd0fbe 0x1b9c1cf851f017a 0xe644bc43dd81c2 0x2d1437d82cb131e))) (q (q (w 0x3c4e580e10dce 0x1bcc512805111c2 0xcca1f2c1c702aa 0x1d447078caf083a) (w 0x13a601a84e88667 0xbbc0f1858f1b7a 0x5cc09383e50666 0x3c0aa8751096e)) (q (w 0x106c65a4155838e 0x5545118cdd00de 0x7d4193415580a2 0x1f745bf813d170a) (w 0x1f4c5208acf0f0e 0xbdc73581050f9a 0x7d6070898f0682 0x240c0c184130df6))))) (q (q (q (q (w 0x289400789cb06fe 0x71c0aa855f076e 0x39c2bf84b2864f 0x281c42886750ba2) (w 0x39ac2ff84350fa2 0xebc272898f03ea 0xd9407086e7073e 0x71c00789cb07ba)) (q (w 0x1bec0378a111362 0x240c0c1832713f6 0x157c1db8a2506fe 0x39e50e8155038e) (w 0x1d520fac3db09a9 0x784193c2c50de6 0x1dbc3ef80f9117e 0x28740738a2306d2))) (q (q (w 0x3c4e580e100de 0x5aa073c155038e 0x39c0aa81c70abe 0x1c2425f8cb481cf) (w 0x28940738a2306d2 0x272c070806f0de6 0x32d2073c1c7001e 0x272c37b8a0709b6)) (q (w 0x289447080e7001e 0x85a0aac1c70de6 0x240c5c287dd1482 0x157c3798a2506fe) (w 0x287416d8155038e 0x6e4193416b81ce 0x1bc511836902ba 0x71c00789cb01c2)))) (q (q (q (w 0x5ac50e815501ce 0x272c2af817a81cf 0x39c3798a25001e 0x97a0b5c1c702aa) (w 0x240c2c78b630246 0x224c4c787e70a3e 0xda43848c31097e 0x1bcc512816b1446)) (q (w 0x3840aa80e7096e 0x71c00789cb0dce 0x7ac1f7406f80de 0xc440968ee681cf) (w 0x1c2420d8399097e 0x32096c36905ee 0x1ec7cb41558aaa 0x1ba0bdc3db02d7))) (q (q (w 0x1bec4c3406f8dda 0x11442268a3a838f 0x28ea10bc54516f6 0x100a193c44d0892) (w 0xd0638483f70af6 0xc9a1d7ce4d0a79 0x15bc1d7432788a2 0x3dd21dbc5010a2a)) (q (w 0xebc0e9836701b2 0x1b9419382170f7a 0x1043f9880883a7 0x6741e181d5093a) (w 0xe7416885831a8e 0x21a417c8c271cc2 0xfec3f387ff0256 0x228444c889b113a))))))) (q (q (q (q (q (q (w 0x1c3c28b8fbd0806 0x14041db888503a6 0x1b942e88327067a 0x201429e40418cea) (w 0x1c4444e8fed0a0a 0x8ec2bd840310a2 0x676280842d07ee 0x210c15f802104a5)) (q (w 0x228444c82290f56 0x7f43878fbd04fa 0xedc02081d305b6 0x174419e8327033a) (w 0x19d401589fb0dca 0xb8c7368a07054a 0x28444d88a230a02 0x86512806f13ba))) (q (q (w 0x22fc28287b913d9 0x334c44987e701f2 0x1c54292817913f6 0x28941b490491206) (w 0x37ba020c06f13ba 0x1040bcc9cb00de 0x287401087150eaa 0x240c2ab8dc68043)) (q (w 0x15ac2b7857d13da 0x1d5c6e881868083 0x15f44f6890303ba 0x16720cec56b0ade) (w 0x74e0ea82df092e 0x3c32063cedb018d 0x2fb45f38c2303fa 0x174437281d505be)))) (q (q (q (w 0x395a10bc675067a 0xe7c1e785b90d9a 0x12e406389030306 0x13ca114c217117e) (w 0x22fc028898b05be 0x15ec020819d0f7a 0xac4fd8a111362 0x2bac11d87908083)) (q (w 0x30943ee839d0726 0x114a129c1d501f2 0xb44095822f07f6 0x395c5ec889b05b6) (w 0x20244c5849d1ae2 0x20043d987bd0f42 0x4bc186422f8cea 0x1b2c36487c909ee))) (q (q (w 0x5c420188551036 0x94c11783f70476 0xa9450889b10082 0x141433a833d0dca) (w 0xac4fd8a2509de 0x27741718a071cda 0x411c797404180de 0x22fc25c80c71206)) (q (w 0x104222864f03a6 0x28941718a070cea 0xfc2ab802b13f6 0x1bc73689dd0a0a) (w 0x85c3258a2c8083 0xd6401589fb1422 0x39b41b388e1033a 0x4be03789dd144a))))) (q (q (q (q (w 0x2a3c48181db018d 0x22fc11784b907ee 0xcf450889b1025e 0x155c33a802b13f6) (w 0x39b41b388e1033a 0xf403789dd144a 0x11143278228825f 0x674595803d025e)) (q (w 0x1041ac836711c2 0x1414277803f0aae 0x26c401589fb067a 0x19d473682a51422) (w 0x277451182e3140e 0x1065128a1d00de 0x222c730839d1d8d 0x36542b28aae825f))) (q (q (w 0xd5c1b3830511c2 0x1ffc1fd82f9025e 0x174419e8403184e 0x4ac01589fb0dca) (w 0x226444d87e71086 0x131c7de88851142 0x104215870f0aee 0x39b450382a50cea)) (q (w 0x2844511850105c6 0x1bc4ee8a25143a 0x4be01383528083 0x77c5f88edb0491) (w 0x1bc4ee850513da 0x3e445f85011396 0x296444989030fce 0x1b841b48c310eaa)))) (q (q (q (w 0x289401080410e2a 0x8650e806f13ba 0x2592020c06f199d 0x27dc4704171830e) (w 0x1f0c32d81c3117e 0x1fc4fd80cf0c9a 0xffc48185950056 0xae51186e106d2)) (q (w 0xac0cec745093d 0x8450e89dd131e 0x1bd402089ed00de 0x13445f40218042) (w 0xae50e82cb05be 0x77c2e380312031 0x1363ba83ca8063 0x3542018c5950061))) (q (q (w 0x8603789dd0042 0x30c41c48a152059 0x29141b485770af6 0x1e1c3f2878114aa) (w 0x2b3c37080d90192 0x1dcc0b441c38f06 0x15ec400853b1746 0x1c620b4c3690aee)) (q (w 0x74e3848c312026 0x85e73685571b79 0x1d8c217808502d1 0xa5404f901882d3) (w 0x8a645f81df018e 0x15ec2bb876b02d1 0x1e3c61e8d3e82d3 0x8405f82fb1366)))))) (q (q (q (q (q (w 0x5a205fc0d906ce 0x70c7c6806300ce 0x2fc114816981b2 0xfa41f183eb13f6) (w 0x14042738b4d1396 0x1b8425b857d1206 0x70c7c680610e12 0x15bc4f682171446)) (q (w 0x26c450880210ad6 0x277402888e101b2 0x14e41a940bf80de 0x7f42438b0b089a) (w 0x5cc4fd8a0700d2 0x3e3405f86290c3a 0x288c37087090386 0x15dc2bd89ed042e))) (q (q (w 0x277450889b10ade 0x1442b5802100de 0x1a647080d906ce 0x1bc4ee8217146d) (w 0x1ae205fc56b0042 0x1f1416588471f66 0x7f45718a89140e 0x70e1c6861d02e6)) (q (w 0x1a2c0ec891f13f6 0x17144e59019006e 0x27b425b874b0a02 0x2fc51186e10a0a) (w 0xd9c06c8069144a 0x1bc4ee88e100a2 0x3542034c56b0042 0x240c25b81dd0eae)))) (q (q (q (w 0x27742b7857d13da 0x1bc01080690ad6 0x8a62ac8c52817f 0x289402089ed02f2) (w 0x842b58069017e 0x240c3728c4880d3 0x3c0c76d89fb144a 0x39b410b8cab006e)) (q (w 0xd9c034802100de 0x1044f688e101b2 0x1e441fc84f6817f 0x3dcc32b852b0216) (w 0x28fc3f286c3142a 0x1e1c56781d10ede 0x3641b387830f02 0x2f8c30e8a0682f3))) (q (q (w 0x14ec295864b0d6e 0xba45ca86730596 0x224c6bc8bcd1862 0x2b3c3e48a550fbe) (w 0x27b425b89b10f7e 0x272c01b89fb0082 0x1bc4ee80210a02 0x289479e83930e12)) (q (w 0x14405f8a230dc2 0x1a447080d906ce 0x13dc40b8bcc845f 0x4f4031804305c2) (w 0x3dcc3b0810b0f76 0x8bc3618b0115c6 0x3cf41ce839302f2 0x1a5450889b1144a))))) (q (q (q (q (w 0x3641b3805100d2 0x2fc51186e111c2 0x14044e5803713f6 0x10e010806f13ba) (w 0x247a085c17302d5 0x14434581d90386 0x12dc47080d906ce 0x27ec05f8a230dc2)) (q (w 0x277428089cb006e 0x84021874b00de 0xeea05fc04113da 0x1842138bd50c3a) (w 0x2b8c3e38787027a 0xacc083810b0606 0x3c0c48181e307c6 0x2fc80c8db30b2a))) (q (q (w 0x27ec021874b04c2 0x12dc28089cb006e 0x14406c804113da 0x8403789dd11c2) (w 0x262c3408f208087 0x19c3b187670f62 0x240c5608c48817f 0x32ac78185cb144a)) (q (w 0x27b425b82170ea2 0xdc4fd86e50082 0x1bc5118e6d0aca 0x5e602180690042) (w 0xb0c0b983450669 0x26cc76d83e30102 0x2ba43ab8fe1159a 0xe3428089cb121e)))) (q (q (q (w 0x277411f8f3d131e 0x12dc1b486e100de 0x22c0ee8a250042 0x10c0bc871500d2) (w 0xaca040c04113da 0x156406381db0276 0x75445f85011396 0x1bc4ee808b0102)) (q (w 0x5e438a804300d2 0x8402089ed096e 0x240c6308cd080d3 0x1a428089cb12ca) (w 0xda402089ed096e 0x1bc4ee81790dc2 0x2fa034c0430042 0x213c4e5408180c6))) (q (q (w 0x77476d87568117 0x22c6098a22817f 0x12dc15980bf1206 0x2774512804113da) (w 0x33c021802100de 0x22e03480e11396 0x27b41598f030451 0x3844e5808b0082)) (q (w 0x840218069019e 0x1094237826a8043 0x19ac380802a8083 0x334c5898e2a8057) (w 0x1a63398c3a8087 0x2aca045c5571cd9 0x277c4c082f7160a 0x2fe010806f0072))))))))) (q (q (q (q (q (q (q (q (w 0x2fc09dc6ef0041 0x295414740bf8a0a 0x141446a417995d6 0x2fe01f80bf00de) (w 0x2bac52a8df302d9 0x2d7c3ee86550ca6 0xe4c38482db18fe 0x10da0b6c72b073a)) (q (w 0x3fdc22181cb0732 0x1bc01c86e9093e 0x25dc1b380210e9e 0x1bbc01080bf0b52) (w 0xaec4c241c38042 0x8be28089c28453 0x30ac4c08eed13c1 0x303c505423b80de))) (q (q (w 0x4340d44253930e 0x1843c387df027a 0x5ac2138ba30ede 0x362c1f481870a4a) (w 0x3044ff41a98eba 0x1b40e6427d930a 0x4341c788391432 0x1b60e582f70182)) (q (w 0x417405c83fb11a1 0x160c03689891326 0x1f7c3e6884d078a 0x2de432d81d10406) (w 0x1744300864d04ba 0x72c12981a904fa 0xdd4370871501b2 0x1bac374823b029e)))) (q (q (q (w 0x70c01083d7017e 0x84374823a80db 0x3045e041a98386 0x1bac11786e91fea) (w 0x70c010806d0352 0x1ba46078a2080db 0x840e1806d131a 0x6a636c89da80db)) (q (w 0x17d2036c13b00d9 0x1b3c0fd8c6f0556 0x3247eb86091326 0x33bc534811d03ee) (w 0x2b3c52281d104a6 0x1f7c374852b15d6 0x72c5e6815d0fba 0xdd437086eb01b2))) (q (q (w 0x47601082db029e 0x196474188550049 0x89c00e80e3022a 0x28344ed898d13f2) (w 0x1bc15d811d140a 0x1c5405f80210dd6 0x7603681c306ea 0x1bc4de81cb12f9)) (q (w 0x28640f38ddc804b 0x312071c0c1139e 0x2cc05c84eb1132 0x14e45ce897d0cea) (w 0x26244bf899301ca 0xdd4370825301c6 0x9437482db029e 0x6a401086eb05b6))))) (q (q (q (q (w 0x1b40e1806f003a 0xe2a00ec0210dde 0x23542808f8f0e9e 0x962d48977176e) (w 0x92036c6ef0481 0x7405f802100de 0x30437488e4804b 0x394c37588db11be)) (q (w 0x7600e80250042 0xfa012c03913bd 0x141401240398a0a 0x2ce01f802100de) (w 0x1f742e489b50135 0x22145298a410ad6 0x157c1c540b99b96 0x7405981910e9e))) (q (q (w 0x2e44bf40bf8042 0x157c37484430dde 0x7437585a903de 0x272405981910e9e) (w 0x840128501017e 0x1cc08c40b380de 0x1014654407980f2 0x1e46c584231e0e)) (q (w 0xf5c37583e90392 0x342528b728173 0x47c08c40bf83b6 0x1dfc77a9026818b) (w 0x224c5b683d30406 0x9745bc884910aa 0x8c2e886010c9a 0x275c4ea898113a6)))) (q (q (q (w 0x1b8401086eb00de 0x14140a781d706d2 0x8403786ef0172 0xfc05984cf003a) (w 0x95a011c06f17d6 0x14946ea80cf03ae 0x1bc5f989d31b16 0x8c28280b30e2a)) (q (w 0x8e0378beb007e 0x2cac783852503e9 0x1bac037807b017e 0x841eb80b3003a) (w 0x23dc5148482817f 0x27843a48e290702 0x1bac03789d50182 0x7401185590042))) (q (q (w 0x12a071c0b306d2 0x282a072c39d0726 0xc5a021c9f30086 0x2d7c1de84970926) (w 0xda40ea82df009a 0x12e47f080be822b 0x2de40ee81151186 0x286448386010c9a)) (q (w 0xffc02180c104fa 0x1bac17b80e3021a 0x2e43748369029e 0x7401186ef00de) (w 0x392021c0b30042 0x41741a78a9f16f2 0x261c4c489851326 0x2e437483690086)))))) (q (q (q (q (q (w 0x74375806f0dde 0x10e01080b30e2a 0xfdc7468a551f79 0x3e40b681cf0fba) (w 0xe7430482db03aa 0x2e61b4872b0726 0x12e403880af1f15 0x23ec0ee80b9116e)) (q (w 0x26844fa83690ce2 0x1ba44ff40af932e 0x265c4e989f3015e 0x1bac03780431b16) (w 0x15640108b2b0166 0xd2200ec01d0046 0x2634510810d0732 0xda437086ef0dd2))) (q (q (w 0x10e7f0800c8047 0x1bc00e802313b5 0x8200ec0b30042 0x3046c240239566) (w 0x1bac03789d50046 0x3952011c0b30042 0x12a437589c30182 0x7401080230a02)) (q (w 0x7436c40238166 0x76037802313b6 0x75c0c085310835 0x944eb89991b0a) (w 0x2ed2011c06f0042 0x1f7c44c83c510fa 0xe6409683110a4a 0x27443a986ef1302)))) (q (q (q (w 0xda400e87090046 0x1bc4de8021004a 0x8c37489e08047 0x2aca011c02100de) (w 0xcec4c08b4f067e 0xf442df87531896 0x1bc0108025003a 0x312a057c023099e)) (q (w 0x133c05785bf00da 0x74010806f0046 0x39fc67e800c8047 0x1be01c802280db) (w 0x372c38483110f99 0x2f2426e40af86d2 0x32059c0cf01b2 0x1b448340b99cfe))) (q (q (w 0x2aac1ff81b9076a 0x19940678357096e 0x155c745884f0e5a 0x740c886e90046) (w 0x380c469406d8042 0xbdc2b8825506ae 0x72c7c785ce817f 0x12dc1cc80bf0372)) (q (w 0x644374806d139e 0x4340378021003a 0xb9457b406d8046 0xa6205fc4250186) (w 0x1ec03c813d0cd6 0xcac10f80bf00c2 0x1efc3e38a410f0e 0x2a2c5ad80b319de))))) (q (q (q (q (w 0x2bc0168b23096e 0x1bac00e83d10dd2 0x43417b806f0042 0x2be03687150046) (w 0x434010827f0951 0x1b601180af00da 0x234c47a85930539 0x7046cc85cf08be)) (q (w 0x12dc03681b90396 0x1bc00e8021015e 0x15ac05e88ee80db 0x2aac6d98c830372) (w 0x19940678357096e 0x155c745884f0e5a 0x7401086e91326 0x6ac73f8012815f))) (q (q (w 0x1f2009c55903ba 0x22645e68d7902d2 0x19cc17d876f0fbe 0x29a458080c90a4a) (w 0x2a2c19f8c8316b6 0x1a5425b80370452 0x1c243708989029e 0x23bc00988cd01b2)) (q (w 0x2bc4bb83692092 0x1ba44c980230b52 0x72c00e802107a2 0x41244778013119a) (w 0x264c057897706d2 0x16a4036897f0dd2 0x8400e802300de 0x8400e83d1090a)))) (q (q (q (w 0x1b4280802280db 0x1b43a9803880db 0x1b6011801d0042 0x98c1088bfb0019) (w 0x1414011403b8076 0x8c625803e8047 0x1b400e80210482 0x278c01d88fa803b)) (q (w 0x84377801c8047 0x107c7e0840e803b 0x1b61d982308043 0x7436d8b270619) (w 0x2be1438f5680df 0x234c47a861f1161 0x38b407f81208167 0x233205ec7d5003a))) (q (q (w 0x12c2fa40bf8df6 0xb4434c80c18be6 0x30e36782eb2006 0x32600e86db0e81) (w 0x1b2c3678f7f0181 0x1bcc4c940e38cea 0x1bcc4ea40e59302 0x161400640ff9416)) (q (w 0x289c37989de822b 0x2f666180bc823b 0x48647b86f3120d 0x43a096c5570519) (w 0x3d14037410f8166 0x6cc1cc8e2b0766 0x1be06980dd05ee 0x34e4eb86f31431))))))) (q (q (q (q (q (q (w 0x32209dcdf71331 0x40a064c3730986 0x3912081c01d0db6 0xd9400e86db050a) (w 0x4ce2e8813282bb 0x1a9203ac56100e9 0x236a0b4c65f06c2 0xc320b6ca0903de)) (q (w 0x7436d82f906be 0xe640368b4a8303 0x43e08789be80db 0x6a64ff86f313a5) (w 0x11ac765850f08a9 0x9ec1ce84410d46 0x7436d8ed10cfa 0x3c4e141c385a2))) (q (q (w 0x3c05141c989fa 0x73e37c8980839b 0x13ea0edc03f001e 0x25fc47a84070246) (w 0xfc286840d04e6 0x7428781db0a1e 0x22cc21a88908247 0xfc7c7800f11aa)) (q (w 0x1ec25c8d3283b7 0x103445881e7886a 0x11040df82df03b6 0xfc28686db0246) (w 0x277a091c01d0a1e 0x7be57a81db801e 0x1f54081806d0245 0x1b6c37f88810f92)))) (q (q (q (w 0x213c01f406d803a 0x48c051840c8247 0x33c06e81370212 0x295443481c300da) (w 0x21dc43f87e70faa 0x143436d86ff1102 0x2782036c01d0a1e 0x67415e4109813a)) (q (w 0x7240f7806d0212 0x1a54287850d007e 0x1bcc510406d803a 0x3c4e4412393b6) (w 0x103437c8046833b 0x143c01f86f713b6 0xfc0e481ef003a 0x74036850f0a1a))) (q (q (w 0x1bfc6ac887680db 0x19143208fd501a6 0x1b600e86db00da 0x7220e1cde31349) (w 0x143401f81f58dee 0x720fbc01d0a1e 0x30dc1a641fb8a1e 0x46403c840b1b16)) (q (w 0x80e2af890f0cd6 0xd9c0e58059039d 0x274420682030912 0x1b400e86db03f6) (w 0x7dc4ef89d50386 0x80e37889e080db 0x1b60fb89d500da 0x1b20b8c59b02e1))))) (q (q (q (q (w 0xfa036c01d0a0e 0x726287850d0392 0x7540594229803a 0xd9402c81c10396) (w 0x143401f809d001e 0x7437986db0a1e 0x1be44bf409d80da 0x143c286803f001e)) (q (w 0x276114801d013a 0x27428781ef007d 0x3a8a04ec01d09ca 0x7436d8059026e) (w 0xd944ed82d70406 0x143c01f840d008e 0x13f4171806d0646 0x73a02cc01d013a))) (q (q (w 0x27427e805905c6 0x7404e8125003a 0x1b6c3e480bc80b3 0xc8c0a782f7003a) (w 0x3b6416d89c880db 0x43c7c781e1170a 0x139446989bf1162 0x2761cf8c1b1c26)) (q (w 0x276a059c1cd007d 0x1b402388810982 0x744eb86db0646 0x143c01f840d039e) (w 0x7dc27e82e300b2 0x13f41718203003a 0x7dc092801d03ee 0x141c7ea4059803a)))) (q (q (q (w 0x2f628389d680db 0x7209bc2bd0885 0xe747f441cf8a1a 0x7de30586810446) (w 0x1cd404080490279 0x262c03e80c10ed2 0x1b3c17d80e3054e 0x6044db83c50d96)) (q (w 0x10f450a8215037e 0x1f9c06c83670396 0x2bac44087c90f12 0x1bfc43b8a55005e) (w 0x25ca024c01d0db6 0x3864185873d0d8e 0x1cb203ec399005e 0x3e3c0c0c19d0ea2))) (q (q (w 0xd5c03e8675007e 0x57403781590366 0x1f543f3887f05ee 0xbc57588810f92) (w 0x1bfc43b8a5509ca 0xff2037c01d0db6 0x5660608daf0cfe 0x45c1cf84170301)) (q (w 0xc3400f8357027a 0x22043e48789061e 0x7436d86ff10ee 0xe000800309ca) (w 0x1e7c3da87f902b1 0x3c087401f8f5a 0xc0e0810f83aa 0x4730801f0d9e)))))) (q (q (q (q (q (w 0x1ed43b48f8f15d6 0xbc44087c90206 0x1bfc43b8a5509ca 0x1cc2001c01d0db6) (w 0xd5c3a8800f14d6 0x81c0718309033a 0x1d843cc80030516 0x2954272802f15d6)) (q (w 0x22043e4810310ee 0x3e3c00e86db0dfe 0xefc220810e8007 0x1f2401f8003170e) (w 0x7436d86ff1102 0xe272804900de 0xc2a071c49113c5 0x3034792857f06ca))) (q (q (w 0x147c1ab8abb1392 0x270404388f5073e 0x38c7c7884f11a6 0x1f9c2f78003019e) (w 0x29540178aeb1102 0x7436d86ff10ee 0x2ef2001c4e50092 0x3422283e10cba)) (q (w 0x6743a88e0f034a 0x19d4000803f1f1e 0x30400f87ef10b6 0x40c58087b50f6e) (w 0xbc57588810f92 0x1bfc43b8a5509ca 0x62e8801d0db6 0x1fbc7598f410bb5)))) (q (q (q (w 0x7436d8eaf060e 0x21c47a40e38ba2 0x33c7c7884f017e 0x21c25d89be810f) (w 0x406e80e30a3e 0x210c44087e70006 0x21dc52a802f10f2 0x1bc00e86db0dfe)) (q (w 0x1640fd84e50092 0x16043fb882e8003 0x1c3c2f984710d0e 0x1ce439e84410d8e) (w 0x2bac34082a7073a 0x1b6c37f887714aa 0x2c0400f4003803a 0xc2868000803f))) (q (q (w 0x7402c81fb09ca 0x1f4023834a8003 0xc8c6e5815d137a 0x22043e487d50fce) (w 0x1bfc43b8a5515d6 0x7a017c01d0db6 0x2bac44087c90206 0x7436d86ff10ee)) (q (w 0x362c4e98af30ba2 0x3dec4878119007a 0x1244de88d51f1e 0x742b6802f017a) (w 0xa00fc01d0a0e 0x143400e801f0a0e 0x1640fd801d0002 0x72c11f80b28003))))) (q (q (q (q (w 0x740fd86db06ce 0x7e06589be8007 0x13e2001c0d90005 0x3c469833305ca) (w 0x7c0ce87510006 0x181c2ff81fb0bde 0x143402c801d0002 0x6544ed4003803a)) (q (w 0xc2cb801f8a0e 0x7400086030c0e 0x3c4ca400180b2 0x14344ce80039332) (w 0x612017c01d0a0e 0x85448a86cf00ca 0x1e2406c83670396 0x21dc57588810f92))) (q (q (w 0x7436d860b0dfe 0x23d41bf88d28093 0xfc7c7800f013a 0x12c403680490fce) (w 0x29540fb88810faa 0x182c37f887715d6 0x19600e802f0db6 0x22bc53e844b02d1)) (q (w 0x1be30582db0cea 0x19600e850d00c9 0x7e2cb806f003d 0x4f41288dc90791) (w 0x7c03581d505b2 0x2fe408187b51006 0x1f243d587890fce 0x7dc036887f10d2)))) (q (q (q (w 0x2d443b8aeb14aa 0x22043ea84b100ca 0x7436d860b0dfe 0x33c719840c803f) (w 0x12242af8597003e 0x1f54258806d0092 0x2bac52a81f71102 0x1b6c30586ff10ee)) (q (w 0x74032856d005e 0x222c67d83d8803f 0x1b4c1f68eab089e 0xbc00f81fd08ba) (w 0x210c44087c90f56 0x2bac52a81f710f2 0x1b6c30586ff10ee 0x41a2850d003a))) (q (q (w 0x1640fd802f0dfa 0x3c4e74001803a 0x6c200fc6f313e2 0x1d140c385c51516) (w 0x141c21489e11dca 0x7400f81370ada 0x740fd80010a1a 0x9245f882108003)) (q (w 0x27340078124805f 0x40fd89ef003a 0x1282000c01d0a1a 0x1bcc46a40498b3e) (w 0xaf44e7405991ca 0x22043e480c880cb 0x6ba036c879148a 0x23f44ea89c30b1e)))))))) (q (q (q (q (q (w 0x71c4ea406f91b6 0x3d840d5800c80fb 0x33e2043c5590566 0x25fa04ec2050cae) (w 0xc32059c981001e 0x744081806d0186 0x1f243f383690db6 0x3f5c43b8aeb1102)) (q (w 0x743038879148a 0x21e0ee8086816b 0x3c205ec5070039 0xe7c4dd86970d36) (w 0xda436d81c115aa 0x26f205fc709003a 0x1bdc47b8c2b010e 0x2fc03780c3819e))) (q (q (w 0x36407080bd0002 0x245c0d440c98d2a 0xacc71984e306d6 0x16400f80650ab2) (w 0x7ec38a801d0192 0x33c05e800106d2 0x74a064c0d901c2 0xe6c52285790afe)) (q (w 0x2b541cf87df0c7e 0xda436d81c10a3e 0x1c2400e80d901c2 0x236c04389c28197) (w 0x30e06780c311fa 0x278415981b118a5 0x7c03281230ab2 0x32406180cb00b2)))) (q (q (q (w 0x7ec000801d0386 0x36407080cf017a 0x30ac04388f68187 0x26f2064c0cf001e) (w 0x324051c01b0146 0x38400180cb003a 0x32600081fb017a 0x314c3018b53191d)) (q (w 0x138c0d881a907b6 0x15644f082b31c66 0x32402c801f00ca 0xda40fd801d0186) (w 0x38406780bd0002 0x30e0fd803f01b2 0x1434522800303a5 0x1f7c31f85790afe))) (q (q (w 0x1b6c28f8ad51892 0x10a064c369003a 0x1d540b984b71f36 0x3ac0178f6100f2) (w 0x23dc2ac808703ba 0x1bf4051800f11aa 0x324021c7330e2a 0x552064c1cf003a)) (q (w 0x1be403e40cb8a92 0x1b6c0e5823f0166 0x7ec0648369003a 0x406180bd039e) (w 0x21dc1c9826480fb 0x26bc099852b0a76 0x1b6c3018f650dfe 0x366384801d06d2))))) (q (q (q (q (w 0xfa44ed83b91219 0x3644e98413006e 0x73c001800f00fa 0x3240e5823f1faa) (w 0x30c00e86db03f6 0xe05e800106d2 0x2cc00186fb1379 0xda436d81cb047e)) (q (w 0x73c0fd80c9003a 0xfc00080c3017a 0x247c065400383f6 0x1f60b9803718a6) (w 0x196c647817b1165 0x7436d864d0c1a 0x115a064c00f06d2 0x3240d48d8b07d2))) (q (q (w 0x30c0008715086a 0x7ec265800f13b6 0x2d2064c0bd0006 0x3fc30386ff1356) (w 0x165403e89db0192 0xda438a86db0242 0x3c4f080c30002 0xc00e81fb0996)) (q (w 0xf8c0d840b5817a 0x247c03e86f10042 0x3c0b984b7006e 0x36636780c08197) (w 0x1f245758259061a 0x14ac29d82a90722 0x220c440887700da 0x181c37f81570876)))) (q (w 0x32c4ed80c901fe 0x3c4f080b5087e 0x41b487150db6 0x132c09d80d30186) (w 0x740fd80bd0006 0xb58396 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1015861),(1,8523259944),(3,1769950938648330244),(5,132503634845736),(6,14631420108),(7,15101255893),(8,123159732461689),(9,9445818456958840332445),(10,389329884951174371177438968872876080586766),(11,1013432526336262303),(12,12281348129),(13,7821991513133123534903),(14,983093),(15,118205956489300),(16,8560325195777231667396),(17,633898146307421134455954997278),(18,136903559970902),(20,824245601549320222),(21,5030631860934407621115674655858728),(22,139649050722388),(23,1153045213960470687),(24,42374172960363299715951280600187469944),(25,1139543212849668321),(26,1139534415615680711),(27,16175112405),(28,1835095),(29,9445818456958840340639),(31,1835104),(32,5152326322788259173252740257218600),(33,4563856635375000694356705464795164),(34,574473698252265853157117050920),(35,626470505961032921106491580502),(36,122609976574111),(37,262464748901864310168371920935),(38,34156139369251541187166240),(39,1117018615964434484),(40,136349911810081),(41,72544109497569378330771508),(42,9408924968811085684881),(43,8892344074404871012511),(44,85770363387932),(45,124826276857169123924820030),(46,574473698805677192465142054952),(50,116556689252436),(52,1720506457818898494),(54,1697925782552551444),(55,594280740393104620745052635164),(57,9195020328),(58,139103053717710),(60,9799016488),(61,9731907624),(62,77078319244936979655860264),(63,9408920465211793768568),(64,172881056756101831427634025307043572883465),(65,70125999572398986744700968),(67,1013427024818315412),(69,9335169517714511937656),(72,125908376854580),(73,37783101291044111454117917),(76,62870636662084321626095751),(77,1013398437380734992),(78,7708197100479039342841568797958221),(80,1139543211977056444),(81,7821991513133123551316),(82,131402243891334),(83,140204376522854),(87,13577312605488242204717),(89,1013409977488539702),(90,117101545455645),(92,77380144799410672253894815),(94,712757),(95,572025879736524831),(96,487302628465918862921508967378575197306920),(97,434197),(98,824246153117843588),(99,614086269680406192556596142200),(101,77078319244936979050840104),(102,140204376522838),(104,122112945239815046927032358),(105,8456593494),(106,2150190459327278751542655389589525),(107,11602063193991935350354824634216382410221104119837),(108,487302628465918862920033209836630656253992),(109,1116978477548609557),(114,100064014549046),(115,968387730009636996),(116,86321663205428),(118,117107988783156),(119,86321663090740),(120,4686022494354065981472),(121,117108525670452),(122,117107988668468),(123,933445177628139969417761447958),(124,175929444237329),(126,708140088780875086135868735505),(127,126452293746774),(128,107598678058756990325628973),(132,139646433435734),(133,1085491218408939560),(136,1396163717401862163),(137,255041944517008944324290019359),(138,1013432526134952140),(140,9798992004),(141,34897343597550057887119129673395410492580658888748),(142,138546921832534),(144,86869875015710),(145,131949851967574),(147,5192923331156999191128259740041336),(148,117659959279767),(149,3449191),(150,9335137992517187461333),(151,32039855012066195602448421),(152,3137823),(156,314473645684251962642765398038),(160,4686017990757257240607),(164,8892375605650248097928),(165,2150173130585465956271489454456860),(166,72846562344935913623519272),(167,1491011),(168,314474552710793190325012996128),(169,4649875533854591027643909671721600993779318813),(173,132506520756360),(176,708130115659372115451963482134),(177,16175112397),(179,8560027915310200061991),(181,1044958821762605096),(182,1035896090862026780),(183,4686022485557838610463),(184,1148541614333091997),(185,16175145000),(186,767554863178799545422083964932),(187,1135028614817218715),(188,8377090783556487747642057330319454),(190,66797837569716713251332125),(191,1139534415615680718),(193,136350046027809),(195,15101280465),(200,138555177050236),(202,1139543212245565526),(204,9445872508401713119451),(206,1080987620056367188),(211,314473646385435442613838282814),(212,125352782102614),(213,123709756268701),(214,5192925804921273132636621099343912),(218,77380587624847383616520312),(219,117659959279639),(222,13577312605488242360361),(228,15436030054),(230,123709487218742),(231,696373),(232,1878069771338424340),(236,1148550411231813822),(237,1135030815450693718),(242,1026874047126208553),(243,1040455223410303016),(244,1013406683718885509),(245,118211392823431),(246,66797837569716713251332128),(247,1135030809477980246),(248,9150598493086072537208),(249,1013430876867125393),(250,1013428121779355732),(253,794677),(256,1139543212244238376),(258,14020088513050675093573),(260,1139511322648936488),(261,90718635196456),(262,125905154768936),(263,66800124974994004050894880),(265,131955623403632),(267,76473708761177075392102520),(268,1026915284114505769),(269,1031448024021442708),(270,6287809450948010921296975135686660),(279,126458065109079),(280,262474118076930293647676858374),(281,100617059360808),(282,96218475716648),(283,100616522227752),(284,127004801294376),(286,1071980420802404494),(289,71947041444919403689405532169012740118),(290,59152998851748664614266525761457676297),(291,8560118009300698333224),(293,117658347823127),(294,9445872513348574822452),(301,101715899654184),(303,614086269495920712681845342328),(304,1153061707440627872),(307,9150666052579048063017),(308,8560118003803140194344),(309,8560118009300832550952),(310,18740379562073483647385622),(311,1806001728584532012),(312,1013430876330254481),(313,8302039252440206442526),(314,12483674284),(315,67402300461503032393654310),(316,42540448221151261597998151962686292172),(320,206716307046501),(321,139100905914420),(324,279806488733480985624857493553),(328,139652339056761),(331,1153060604707446836),(335,37782916638933248909770774),(336,1139547610023633080),(337,130302598029444),(338,9150621005580275163241),(342,63473212974265539158703144723340951583),(345,123709353992340),(346,140754199969832),(347,519972560685183296788096161571960277794847),(348,66497856775238581174181940),(350,17114497145),(354,77380403053824951515848824),(355,38388007003782237519675452),(356,72240992360238507778736264),(362,175930249420817),(366,123315119551120690450546719),(370,132503030849576),(372,1711436586065633325),(374,13208377720165357707305),(375,132503030603816),(376,210015244632123),(377,943345372953688209717109497897),(378,172882219891467661308025218158220500336679),(383,124826092403235885968449555),(384,14646976032994075500562),(389,4259929638372505564529667108835480893705797676),(393,103916265185332),(394,101715899752500),(396,846777896022474804),(397,103366442385460),(398,103366442254388),(399,101166076821556),(400,103365100077108),(402,881448370989392170525762691149),(407,888879335660382870523494055958),(408,175925551824927),(409,9335137996365679485104),(411,101717106917416),(412,136901614297140),(416,38388006967746293205229647),(417,38387896246749454301323311),(419,4685981958111746252841),(423,38388006967746293205024828),(424,38387933167259749374681126),(425,32039855012066195602448388),(426,38387453524891682654838822),(429,70126220726134249444401192),(433,7646782895130054720405976321114141),(440,4685968447862754172966),(443,4686035992507154948113),(444,307041168527758110209454997532),(445,842263300809064500),(446,139100906020916),(447,9335065932173900243101),(449,8117414157133615767604),(450,139100905775156),(451,4686017990757190131753),(461,4686022485557973057568),(464,1720444884026351671),(465,38387896273771601955577897),(466,139652204839033),(468,881489780646695517812570234948),(469,1441214006856851487),(470,860288146021327007),(483,1139534415615606897),(486,76171182117838039444594852),(487,314470925970277396721535623199),(488,136905372803112),(490,572025877991653407),(491,16712015912),(495,132506789388328),(496,1459212463857246212),(499,4612235513110284541984),(504,136353669636180),(505,1026937276964839556),(516,959367887377899572),(518,14363033721),(520,33854018585813373099032620),(521,15638241320),(522,38388006967745192753856543),(524,21103644603739337658778825546034151455),(526,119861197504711),(532,9335047914476721348704),(535,15053020595190753755202),(537,7858875991880922210345),(538,15638257704),(540,105015642783903),(544,4686017994055792066591),(547,37783433336941040001228877),(556,1071984270166253608),(559,1153045214363517088),(560,38388006967746293205024816),(561,138554371768461),(562,21104030014093996422269803700605632556),(563,270246217567698975),(569,136903559790678),(574,855785096552194183),(575,136901613223976),(580,117658214146076),(581,35061062625840209923923988),(582,10920940892388331929607),(586,140202765910112),(588,9482765997098351075516),(596,136903425769556),(597,175925014814737),(598,1022603457747123634779745738814),(599,9298280541413594275892),(601,3991987216445864941503620972782266136431878188),(602,1026944424527822932),(610,314473646385435442063478226985),(612,38388006981247193395232797),(613,123153758814294),(614,1396198906136027186),(624,21104030009141631691574044039229947933),(628,626467785988668796629268725968),(632,9187564039927376355473),(634,121510330744989),(638,126458199482470),(639,1153060607593136180),(641,118210855846020),(655,175930383761439),(656,16711139413),(705,108210667240147478122979360),(715,125358687854692),(721,170427993702431),(730,16711843966),(735,123159665344598),(745,2576175541247758991868556340953154),(756,1044949473967538311),(758,1842040974185308206),(778,9298240004618901397700),(784,17046683745),(785,136354945024120),(801,3969690555134157295794631275832246199942234148),(804,13577312604388730732585),(821,123709353599123),(833,21104030033901339282340340698035241020),(834,13503584177088541343790),(835,886463599641382996314285588558),(836,1148550411634614448),(840,1144046262788145329),(841,1144045712428351662),(856,13245334270803194994789),(876,131955623329879),(898,38388006967745190941876272),(931,4649875533854591027643909413584288548213080108),(942,125909182669013),(943,1396185707164516383),(944,1751958533056086060),(947,1823994134176776196),(949,1842008532686258180),(958,3481873),(959,13134644792563942072388),(962,3449113),(964,3547417),(966,3318043),(968,262470492037476332793191841836),(970,3514655),(971,3547423),(973,3252517),(978,1441214007326769193),(979,3449129),(982,1769972931565568044),(984,1783483730447679532),(985,14499618272979467206722),(986,1819512527466643500),(987,1842030525603495980),(990,14942340130748496445506),(996,3547445),(997,2924855),(999,9445872508401713111253),(1002,3547447),(1003,16644735073),(1004,103366442131508),(1005,1288081174165708814),(1011,3547457),(1013,1044962121102794887),(1015,3318085),(1020,3318087),(1021,279807395833728110513388732462),(1022,933473892936837314568285249577),(1030,1697926885889466390),(1032,3416405),(1033,999917328065093779),(1036,238048428654621),(1038,38387564200826136200339488),(1046,2150173131189928875084353894891550),(1057,3416421),(1061,59156568563266547544185103954687098884),(1063,139103322153108),(1064,3481959),(1076,3481969),(1089,4464634540573118038048),(1107,38387859407305048609521695),(1109,123709353599028),(1117,176475307556895),(1139,9445746390018416697501),(1144,9335137994716411568180),(1151,4686036011203080994878),(1159,123709353599109),(1171,1139543211977195725),(1177,136353803845717),(1178,9408979020254294057173),(1180,1860056471401062438),(1182,4612235521360111583261),(1199,11806488217657130016797),(1200,68009751991578509574258824),(1203,792344495188874540259801538589),(1211,138555176222816),(1213,126458199326805),(1221,1819524075560099884),(1231,1148541615004549255),(1239,4464634540573252354080),(1242,1441221707330674705),(1243,4464580469339237646365),(1245,38387859407305049414828063),(1251,1441220607819104301),(1260,126035128867289459990233148),(1280,1616862092596797462),(1291,4464634545523873267729),(1301,1441184869798633501),(1303,126458200227942),(1306,120960574447668),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,14093884496544566927422),(1316,116556286443604),(1318,1860056471401062422),(1322,3383679),(1326,123709488226454),(1327,1261054626854256648),(1329,14295277620),(1330,38388006967746293205008432),(1335,314471832996706020120186093616),(1336,3121473),(1339,314474552489432272435614580767),(1340,77078356079878331919204404),(1342,111225640025578959729721392),(1346,101166680801332),(1349,15101239501),(1351,38387564200851427920756767),(1355,13208337187768711651407),(1356,1148557008301629628),(1359,38388006967746293205008422),(1360,2629943),(1365,1153054010859290784),(1369,16711139414),(1371,139102516387892),(1374,959370087072161844),(1378,968361341596360756),(1380,1153060607123234868),(1382,9150409306713055330424),(1385,9445872508949925167261),(1396,959367336615452819),(1397,3383655),(1402,138552693194873),(1404,633901471333153050184327495877),(1405,117659958681654),(1406,120960574529588),(1409,1139547610023174196),(1414,115466288296764196480933943),(1418,1396185707164614694),(1421,38388006981251042155921440),(1422,18740379530543337849405457),(1423,846777895552704564),(1424,14020088513050675388461),(1425,127558718496932),(1428,38388006967746293205286953),(1433,1031425480274780212),(1435,8117288054694580748349),(1438,126035128889807458127020068),(1439,1441221703438303264),(1440,9445872508950931677236),(1442,1139543212245655728),(1443,9445746396065931976861),(1444,38388007003782237519675484),(1446,1085495068646211720),(1448,8855464076159572877366),(1453,633901471333153050184327495884),(1454,37783433390988081404280864),(1457,8302034746649542385821),(1462,1711436585663037499),(1464,175933739221024),(1467,959351393092788276),(1472,11437445230550092947487),(1474,175930383663135),(1476,1441220604396306461),(1477,170427993604127),(1483,74961702855360006243737720),(1487,1139527816062410804),(1494,1139511871331786804),(1497,76169300279688057769386131),(1498,1720444885033271351),(1499,117661972529180),(1501,2287643989510319243286),(1503,138552828133500),(1510,175930249445405),(1511,954848893044170884),(1513,14093884496544566927454),(1520,1153060607593242676),(1521,314470321470415540720478142508),(1522,34156213174254881468891177),(1527,138555176960124),(1534,9445746393866908729503),(1536,1013431426018943109),(1541,1153060609002873020),(1546,13208364209366676987945),(1550,138551150108828),(1553,4685968442362444513312),(1555,13208364209916567396390),(1558,1396185707164614687),(1560,14020097521899197399100),(1562,4686036011203080773682),(1565,1720444885033402430),(1566,1085494518889906311),(1568,1135007172124975158),(1569,1135033560404377661),(1571,14093884498192089202719),(1573,136905372737720),(1574,36574286156374983437443101),(1576,8855464076159304409142),(1577,1148550411231936732),(1581,117661972045908),(1586,959370085729984564),(1590,1153045213557817503),(1593,1116968032187777040),(1597,9150242661430939549736),(1598,14094708658023879335967),(1600,136353669718100),(1601,633893310308972276956525748278),(1602,136351858475049),(1605,2251609938311388875172779078991902),(1606,519972560685190730473846523740230540312606),(1608,38387674912839417496821815),(1609,1117018059497611305),(1611,170428463505427),(1613,4612172457767900258321),(1617,108202698242202934377373737),(1619,113945944534685604750417968),(1621,16980287693),(1624,136353871233126),(1625,7261716721353888740840251425882213),(1626,136353871233078),(1635,122060220391559),(1641,14020097521898996146236),(1646,136353871282296),(1647,74961333834901890245099640),(1650,1720444884831576111),(1656,1396146124343336982),(1658,113945095885372422286073888),(1664,1441221708136013856),(1665,1459212463857246217),(1667,1441220604194979871),(1669,1396163716931960851),(1670,10920940921525859852293),(1671,562982392705581078),(1687,13208332683068297371689),(1688,122060219670551),(1690,4686036008454570074160),(1693,38388006981251042021662752),(1694,76473745654669070161535025),(1697,210560637919251),(1704,136353669906519),(1711,1044953325009772679),(1714,8560316187478465282246),(1715,31132127499066211769253910),(1718,14130777965446639697951),(1720,14093884491596093440062),(1729,4612194984565083021341),(1730,136903559659574),(1733,15369732309),(1735,9445818463007429894320),(1736,314473646274732458521425010729),(1738,107598678099293235598630948),(1739,1153054010859307168),(1740,1121528813467713696),(1742,14765695109),(1743,1441220607818932253),(1745,314474552489265612859512143894),(1747,8818588628804915822788),(1749,1950127365711798301),(1753,1153054010859307228),(1758,1139543211977195740),(1759,175925887426591),(1760,36574286183420223587663913),(1766,1396180210076278806),(1770,15369674900),(1775,38388006981251042021474335),(1779,123709689569415),(1780,38388006981251040142417949),(1783,136353804124245),(1785,2576128491667288936085707345477676),(1797,963856090553565245),(1799,1153060607929049303),(1804,1720444884832075831),(1805,131956026753228),(1810,175926021685277),(1813,1396185707164614678),(1819,175930249560093),(1820,123709487833223),(1827,572017631386066966),(1835,38387564200851427920691238),(1837,6530426655509198405654),(1839,113945944521174806136946767),(1841,14093884489945752133694),(1842,4686036006804967432262),(1844,1022632168259496368033604354070),(1846,136353804877944),(1850,1400652473152299037),(1858,14093884498193834369086),(1865,7010591510957521100935),(1866,594281344856446823657687580808),(1867,1819512527802261548),(1881,107598678058758090038738980),(1893,14093884496544566591535),(1901,9150598493085333971064),(1902,77380144848943670346776751),(1912,9298240004618901233828),(1913,8892267488467496304775),(1916,172884213794315999365151217887529065201710),(1918,13577312604388730724400),(1921,9408956494009484279928),(1922,1441220602986995729),(1930,2535563671855448907461402672087084),(1935,7637744768021773295752),(1939,14093884491596093177907),(1943,14093884491596093382687),(1951,4685896366076239069216),(1953,1153045214430617759),(1960,1693422187489140777),(1961,911231467998003576728762228781),(1970,4686036011203080978492),(1976,1116971880478482441),(1982,136905304703030),(1984,8301967182756440096913),(1986,1153060607929000124),(1987,9335169515514951745656),(1989,62870046294216368882516103),(1990,10330604571072852557832),(1997,1085495067840979080),(1999,139102919499972),(2002,1085495067438268552),(2004,38388006873147058442993686),(2008,15089733899766565249030),(2016,127557309071495),(2018,124826276857168574034927678),(2020,13577312605488510992429),(2026,7181353014),(2032,8302021238599640678559),(2037,72846562295392469364818062),(2041,2576175536713622981926657091674158),(2042,116560447070262),(2043,117661972742198),(2045,1153060607929049247),(2050,175925887311889),(2055,4686036011203483729982),(2060,9150598491986426708088),(2064,1139547610023633084),(2081,125358553464919),(2082,125358688600164),(2084,572025877991751711),(2088,14020097521898996146268),(2089,1396149423549374486),(2092,4686022494353931821085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752635 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d4064c2bd0749 0x39205ac003003a 0x23dc0e0848b0df2 0x741b486db02e2) (w 0x36206ec00f13c2 0x744575830d0d32 0x1b416883910f92 0x26bc440887910ee)) (q (w 0x3fc30386ff1106 0x122c06589db01ba 0x27840b888f70382 0xda438a86db001e) (w 0x164064801d01a6 0x30c00184cb016a 0x400e81fb017a 0x23dc0dc802e8007))) (q (q (w 0x184c16d80bf1106 0x274c01b89db0eaa 0x1b6c37e83690866 0x3c00e87330e2a) (w 0x28a017c0030002 0xbc000801d039e 0x1b6287803e805f 0xbe05e801d005e)) (q (w 0x3c4f080551165 0x10cc0d44055896e 0x742868065006e 0xbc09180030002) (w 0x23540e589b68147 0x7c032817105b6 0x184c2d4850d0212 0x28c017801d0242)))) (q (q (q (w 0xb6c441401f8006 0x184c36d83690382 0x28c0018001003a 0x141c00e806d003e) (w 0x162c08a4001803a 0x5cc03d808302b6 0x7ac40981188007 0x1d41f5841d0b3e)) (q (w 0x7626e84df0a9e 0x2d3461e83eb0231 0x1a4a00fc17300f2 0xeb4135402f8582) (w 0x7203ac33504d2 0x76c4f7401d9956 0x185402940a38a1e 0x2d600083e90c2e))) (q (q (w 0x12b2051c5070145 0xe6443b880d01f6 0x34c42f940bd8cea 0x226c3ea812b1b9a) (w 0xc8205fc6c11142 0x30e000872f09b2 0x410684131645 0x32e0008ab68193)) (q (w 0x184c30586f71409 0x376007806c81b3 0x37428784291b15 0x28e000804f0146) (w 0x28c5f780dd8dda 0xa84189902081c3 0x302a071c001109e 0x92075c00106fa))))) (q (q (q (q (w 0x28c07180dd0072 0x61c02940a381c2 0x41f484130eba 0x37633a83a280a7) (w 0x276a070c0ed063d 0x133c01b8103833a 0x14a087c50700da 0x14e036810f0d2a)) (q (w 0x13a087ce751715 0x382029c00100a6 0x24446f40e18002 0xe6406c89af06de) (w 0x1b5401b812313b6 0x237a048c0010146 0x72c01b89eb1156 0x246000809103ae))) (q (q (w 0x1641ab80f30639 0x184c36a8b3f1106 0x3d4444087e7179a 0x4051809105b6) (w 0x132c079808681b3 0x456000812100b2 0x1c2406e806f13c9 0x184c34a84cf022a)) (q (w 0x1c5405a406f8146 0x3640eb806f0146 0x22043f383ab179a 0x24434a8f5105b6) (w 0x14c1918c850146 0x3cc46b40538a0e 0x1be0008dd5001e 0x14e0008053009d)))) (q (q (q (w 0x24600080f30435 0x14c26780b300d9 0x24403640538a0e 0x1be03788d48123) (w 0x1bc37f8dab1101 0x143c03680370206 0x32405186d5099e 0x2812037c5070122)) (q (w 0x1bc309860b006e 0x13c02986f90192 0x15d40b7404f8002 0x2b1407384f480a7) (w 0x12ba037c00115fa 0x402780a30e2a 0x24600088aa809f 0x13a051ca411cd1))) (q (q (w 0x9dc3fe4037806e 0x13e1cc860b044e 0x37205ac5030849 0x18241a840c98c12) (w 0x36633a80c9044e 0x316a06ec0370fad 0x37428580370dda 0x39e280802481bb)) (q (w 0x1c603880770231 0xc6a03bc0010401 0x418f41178002 0x4ae000831c824b) (w 0xc62099c0010641 0x407941378002 0x3b600080ec81e7 0x3d209dc0010625)))))) (q (q (q (q (q (w 0x418a40f58002 0x55e000838482ab 0x2a120acc001052d 0x4141415b8002) (w 0x5a60008ac482bb 0xde20b7c0010601 0x453141718002 0x60600081e482f7)) (q (w 0x1f620c2c0010811 0x457e419d8002 0x6be0008b02834b 0x2dda0d8c0011665) (w 0x45a041b38002 0x70e00088f0837f 0x2c7a0e3c0011591 0x45d641cf8002))) (q (q (w 0x74e00084fe83a3 0x28d20edc00117c1 0x455e41e58002 0x7de000884a83d7) (w 0x2e7a0fdc00118c9 0x407441fd8002 0x8060008a7881d3 0x3ba101c0010671)) (q (w 0x40a940ef8002 0x81e00082b882a7 0x11fa108c00106f5 0x410642158002) (w 0xa60008028841b 0x82a10dc0010499 0x400c420b8002 0x88e00083368033)))) (q (q (q (w 0xe0a104c0010411 0x5407e40018002 0x3c5416e878d012a 0x12ac0e285ed0f6a) (w 0x14a429a836d06ba 0x25606e803e802b 0x45a07ecd6d188d 0xdb420841c59de2)) (q (w 0x1a0c47f900f06ba 0x147c5508b808453 0x3441e1423b8732 0x323445087e70faa) (w 0x1ef421785ed0476 0xe6411386810cfe 0x2732068c5350a52 0x143411fc03700ee))) (q (q (w 0x1de37680771446 0x90601b850d0035 0xf1415681310029 0x5629a81d505aa) (w 0xb7409e822d1f61 0x29343c28c970ebe 0x543ee87e11482 0x77448181051a1e)) (q (w 0x149429a84d10b8e 0x7540af8a110732 0x3a463d80b48263 0x1a40a640b581de) (w 0x2d743ee864b14aa 0x4cc0058357078a 0x22fc0ea80b50422 0xf7c10684b70006))))) (q (q (q (q (w 0xdc4e586df0e12 0x1dc12083990dda 0x1442644003812a 0x1b7c001806991c2) (w 0x1bb401b82411396 0xaf4084400380ee 0x337403bc4e5006e 0x2bd2001c6ed0006)) (q (w 0xe1c33980370066 0x564160827481d3 0x1d440758033168a 0x1bb40748a230067) (w 0x3ae28681f481d3 0x1bb40748cb101d2 0x3a4019811c81d3 0xc120803389ca))) (q (q (w 0x7a408c40e9812a 0xb640e788bf1abe 0x8ec6b383570596 0x3be1cc81050382) (w 0x38e40b481b10231 0x1bb464280ef1206 0x1a2077c4b70c52 0x272c07780698dbe)) (q (w 0xc01980e9006e 0x3a465880950dda 0x337403b80038dda 0x1032001c6ed0006) (w 0x1de0018033806e 0x2d141cc82cb1acd 0x72c11f8a490952 0x2edc736810d0a02)))) (q (q (q (w 0xdc5df81c3032a 0x3be10a8c4a81d3 0xc03b80371cda 0x6e472d414d812a) (w 0x15ac3398d990d76 0x1f544508bb51876 0x1d4c113810d065a 0xe644e58a49137a)) (q (w 0x18a46f78159896e 0x1dc0748037029a 0x320cac0950006 0x26c0d581b198da) (w 0xf245c082d911ee 0x24e445087dd0faa 0x26e1138399176a 0x7841258b1d1165))) (q (q (w 0x26c2b58d9903ba 0x26e11387530732 0x366422f801711ed 0x1d4c25b81b90382) (w 0x235429c8150802f 0x140400b809b1c16 0x654375816312f6 0x3a401b862902b2)) (q (w 0x53404a800300ee 0x16d401b8e6c802f 0xc03b8017006e 0x5e2af837e8007) (w 0x1de01b80030425 0x1dc04dc6ed1439 0x1ba450e40778006 0x276c01b86d881d3))))))) (q (q (q (q (q (q (w 0x263a001c00300ee 0x1de4bf86ed0a1a 0x6c20a6c0370006 0x2bea0acc1dd168e) (w 0xc01b897f029a 0x2c3413980be8007 0x2f40a0850d0dfe 0xe6427286750c0e)) (q (w 0xc01b80bd8392 0x21a405740bf812a 0x119c40e830b0fa2 0x35c4365857f0b46) (w 0x28040e08399148e 0x12b2057c675020a 0x5061cc8a41099a 0x7cc0ef8f1f078d))) (q (q (w 0x2cfc63988bf0596 0x53600b8051136a 0x14dc1ed80db09ad 0xa240b5808302e2) (w 0x26d419888bf05ae 0x1f3452088110fba 0x15fc2d18467103a 0x1b2c35f870f0ad6)) (q (w 0x28441d08a471ae2 0x41472381c10732 0x31cc0b340db8cea 0x1f544da83311716) (w 0x36e06d88a10fce 0x58e24984790155 0x20b404284970159 0x22fc16f813502c6)))) (q (q (q (w 0x3ec52e817f03e6 0x35c4365870f1c56 0x290452a877d148e 0x238402887dd0fc6) (w 0x36c4818017029a 0x28442728a230732 0x7844da88be810b 0x1a445082c50fce)) (q (w 0x1a541cc8a470eaa 0x21438487150e66 0x104c05f89cb140e 0xc06e814f006e) (w 0x1bdc04a86ed041a 0x3643768a06810b 0x21605f80850006 0x2c5205fc9771445))) (q (q (w 0xe641108ecb0d96 0x21206dca551482 0xce01980858dee 0x17ac08b874f0799) (w 0x272c20982150e0e 0x71206ec20d006e 0x4d6209820d042a 0x37ba073c0e71cd9)) (q (w 0x25401980dd010a 0x1c5409a80030d2a 0xdc01980dd01ce 0x21404a80030d2a) (w 0xdc06c8a48812b 0x37623989dc81b3 0x39c38480c90a02 0x25401980d9006e))))) (q (q (q (q (w 0x272a001c003010a 0xc66e403380ca 0xc01b80330a1a 0x277415e89e080cb) (w 0x196001803700ca 0xdc00185010065 0xc01b85b500ca 0x19628680328007)) (q (w 0x1da042c8bb0755 0x56203bc0370006 0xb6c5c2409591ce 0xdc03b8ff68193) (w 0x142c01f40038006 0x140b78c3480ef 0x36637d8002800b 0xfc44de40e79266))) (q (q (w 0xdc06c80e7026b 0x36401b81350a02 0xd6a001c0030dde 0x137408c807902aa) (w 0x143c511403783ca 0x2a42938a7681b3 0x1eec3c582e1028e 0x33c40cb876104de)) (q (w 0x1f543cb8b3f192e 0x2934450836d0fba 0x14c49e8da31a1e 0x41436e85751486) (w 0x28444fd89030732 0x75c3848011131e 0x12640da40538006 0x140c63d84250946)))) (q (q (q (w 0x2a60b9817b03ca 0x109412d81fb18f5 0x2a47c384a30802 0x36fc1ab817b02e6) (w 0x4142ba8a4d0fba 0x444c78a1d1206 0x3e1a073c05301b2 0x2a42818c7b1f4a)) (q (w 0xd5c0f5817b02e6 0x293406c87dd1b7e 0x240c082857500a6 0x39c008898f143a) (w 0x2772029c0030302 0x14c64040a98a1e 0x462029c03f0152 0x1ba054c17b198e))) (q (q (w 0x124054406f82f6 0x7600e8cab01da 0x288c38486dd1279 0x27ec037801d11c2) (w 0x263c1cc801d8006 0x463eb80530022 0x44024c06d13b9 0x67408c4011807e)) (q (w 0x3d408c405383d6 0x82c092406f81da 0x1bec00840a981ea 0x8dc0ae80528023) (w 0x82421c83350466 0x4402440538446 0x65c23a84b28023 0x22843ea879720a6)))))) (q (q (q (q (q (w 0x17446b88a8f1402 0x284450382a50cea 0x1bdc001839913f6 0x36fc0eb8b3f05ae) (w 0x4142ba8a4d0fba 0xe6400e8903131e 0x3204008806d131e 0x12437d803f0092)) (q (w 0x1e4416780f08023 0x4603b8010803b 0x46407a820b026d 0x1bb4008404983d6) (w 0x3661ab812a80ef 0x1c240eb82150736 0x34ea073c399004a 0x69206cc5ab01b2))) (q (q (w 0x3b6079812b041e 0x85407980d901cd 0x274c01286dd03ae 0x361400885bf0006) (w 0x361206cc01100ee 0x30c444987e712be 0x235470586dd0a66 0x36403b802513a6)) (q (w 0x4601f80030022 0xd5479f865701ad 0xdbc5ae81510476 0xe6430287090dba) (w 0x89c1b840d7844e 0x6044e840d98cea 0x46001801100ee 0xcd203bc4050231)))) (q (q (q (w 0x39e11182330762 0x3c611182371d25 0x1cbc03986ad04d5 0x5cc0ae81d30092) (w 0x9ac0f2807881eb 0x3d60b980f505ca 0x4209ac15b0431 0x165c4fd40118072)) (q (w 0x14ec77c41378006 0xc28684b4828f 0x13a46d941518022 0x4b43a884b702e6) (w 0x5444e9412d8006 0x5fc0ed41598006 0xccc096800b0b16 0x56437689fa8017))) (q (q (w 0x213a0acc00313a6 0x58e2ab872d0276 0x139409b90450542 0x444fe875102b2) (w 0x30020b3c00313f2 0x15c08c8d650802 0x12dc0ee816916c6 0x187402bc0031c72)) (q (w 0x21e079808682d7 0x61457480c501cd 0x141c0ac40c58152 0x8541e8870681cf) (w 0x1f745c488d882df 0x8c52080130372 0x89c07e832d11f6 0x443a985a902de))))) (q (q (q (q (w 0x4341cc86eb13e6 0x39c4fd90430006 0xc0b389f902b2 0x4c37789848027) (w 0x4e00180e713f6 0x8e30186d70139 0x11dc2bc82290f22 0x229c80788ff19ca)) (q (w 0x21dc52a8843073e 0xba444087e71a02 0x1b5c37f8879148a 0xada04ec0130e12) (w 0x63c07b83290046 0x210c44087d5013a 0x1c2443c8a4505d2 0x21dc52a8bb50732))) (q (q (w 0x8e00986d70dfe 0x5fc39384a71db9 0x574173815d0ea2 0x15ac09681ee81cf) (w 0x295444087d518fa 0x273207bc01110ee 0x14340078273025a 0x7d207bc0f70022)) (q (w 0x3dc28682810c06 0x3aa07bc0130022 0x3dc30886ff009e 0x13e00880130dae) (w 0x3ae0ea82d9167d 0x44286800f0035 0x42027c04f0037 0x13e027850d039a)))) (q (q (q (w 0x1ec2005c7510015 0x341c04e8ce5000a 0x22043f381c10882 0x2914174887714aa) (w 0x1c2436b86ff10f2 0x11c20640058026 0xc8c027801113be 0x23547058e24813b)) (q (w 0x26f447b87e7010e 0x1bfc28680231102 0x266400986d70022 0x5f2011c39913ae) (w 0x19ac0f288d51c16 0x275428689bd003e 0x4401186030c22 0x13c04e80130dae))) (q (q (w 0x276037884e8047 0x147c4de83571f09 0x1f9c00887510a1a 0x277c36b86ff1102) (w 0x155c65580b881ef 0x14343a889bd1ff6 0x444ef80f711ee 0x180c37c84fc8173)) (q (w 0x8c00989810172 0x143402140b9809e 0x3c408c40438022 0x2a41c6852503ca) (w 0xdbc4de89af1eca 0x1b5c11180430a1a 0x10e47b89810032 0x23dc00880870819)))))))) (q (q (q (q (q (q (q (w 0x8c05c89d7000a 0x18747cd40f7809e 0x3f8400689d500e2 0x77c138811b03ca) (w 0x22cc292853b0a56 0x14347828f65137a 0x10c07b88d51c16 0x2bac52a8d0105d2)) (q (w 0x21dc47b87e7148a 0x1bfc002888110f2 0x275c4cc80130dae 0x1c2401189810032) (w 0x4425b804f0172 0x10e37c89d4800b 0x260400980050c06 0x40a002c04f0046))) (q (q (w 0x1600280110a1a 0x2fc005c1730015 0x7c46de40238b52 0x1d442af815715a6) (w 0x6745e784fa809f 0x2840f8841d0256 0x13c3a88e0f001e 0x2862d480bf0dda)) (q (w 0x89c339832f184d 0x18743328a070d72 0x36f4199856b03e2 0x2840ae80e705ce) (w 0x3214093804f03c6 0xc8c3a886ed096e 0x28600885a9017e 0x28205cc219022d)))) (q (q (q (w 0xe64011818d020a 0x1a3411e40a18022 0x29740ce819f02ba 0x249c0bf803519be) (w 0x240c5fe858f1b66 0x1d4437684b7190a 0xd62d480bf0646 0x1400980230142)) (q (w 0x1bb465a40238022 0x8e00280230143 0x522073c21b13b9 0x6340f18a070162) (w 0xccc02781270c0a 0x1d4425b800b006a 0x16a405f85ff0dda 0x39c01180a10022))) (q (q (w 0x442d480bf0ea2 0x622005c0050026 0x2d7409c8357027e 0x36cc32584630ad6) (w 0x9e4218855d035a 0x3c38487150e66 0xc0b98011096e 0x1c5c32b82ac8047)) (q (w 0x1e045228a55006b 0x13e36e87090f06 0xf6c17f884103ed 0x18c0338b4d0ece) (w 0x5cc191814f00c2 0x7dc3e5875e80c7 0x4f426980df01aa 0x1ec43cd804f00c6))))) (q (q (q (q (w 0x4c46ef836d0f6a 0x53c36e8083117e 0xe6425b8a110646 0x281c1a185d102e6) (w 0x3c4e580690dee 0x41468787090022 0x2cda031c1831206 0x16ec1cd8139027e)) (q (w 0x19e008856b0b66 0x60c082802300c6 0x2d41cc86dd1206 0x1a437b8173096e) (w 0x1c24008800f1396 0x2862c7805680c7 0x272c034817300c6 0xd2031c011001e))) (q (q (w 0x34401aca451142 0x2e041d187cd0faa 0x1b7438480110b52 0x2c61cc8323029e) (w 0x4141f38d0f1962 0x284438489030306 0x18c008800f1396 0x29043ee80ea81a3)) (q (w 0x7a407d832d117e 0x365c357825f044e 0x15c5b18a070232 0x38e40b5816903ba) (w 0x1a403180d10b1e 0x3c4e584b70732 0xac420c40578022 0xe6c29d852b0cb2)))) (q (q (q (w 0x18e5ae810f20b2 0x2c009800500ad 0x1bb40028cb50dda 0x291417482ac80af) (w 0x543ee87df14aa 0x8c0338083117e 0x12dc37b80b5140e 0x26c450886dd0e12)) (q (w 0x41468783a702be 0x2444e58535131e 0x562ff80130022 0x54068c6051961) (w 0x2c48180570026 0x20200ac0050306 0x4ca040cbb51a86 0x37e00183f30416))) (q (q (w 0x37c2228be30039 0x109c040857f0af2 0x44687809100c2 0x7638483a7020a) (w 0x1d7c3e687d50069 0x22fc00e813d01aa 0x8c02780670106 0x12dc37b80b5140e)) (q (w 0x272c4d88a110e12 0x343c1d380110122 0xdb41ab8903020a 0x263c36e81831a76) (w 0x5406880130bfe 0x1402b800b0026 0x4404880a10df6 0x18a00ac0570bfe)))))) (q (q (q (q (q (w 0x1c241b78de91a1e 0xe9c08281bb0dba 0x26c4508898f003b 0x8e37d88e11206) (w 0xe6c29d852b1915 0xdbc1cc8d3b20b2 0x1c2400885a900a2 0x263c47089b11422)) (q (w 0x8c0c686fb006b 0x2c36e8005002a 0x277200ac6ed0026 0x44002801501de) (w 0x22cc2ac84f08047 0x359c05882d9137a 0x704687802307ce 0x2c38480130022))) (q (q (w 0x5406e89dd13ae 0x26040db83a7000a 0x42011c01511ee 0x12dc04a404f81de) (w 0x277437780230ea6 0x8e0088015000a 0x442d481cb01ad 0x2c01188d5009e)) (q (w 0x3744eb89990026 0x144ee86ef1302 0x1814077400b802a 0x544ee80dd0016) (w 0x2e00280130022 0x14005809b13b5 0xb22005c507000b 0x1cc76d81e30546)))) (q (q (q (w 0x2aac6c786bb0012 0x5cc655809d042e 0x74c0e382e5096e 0x563a8808b1cda) (w 0x238428080911395 0x4c0088903003a 0x8e00289b11422 0x34ec5ae81470735)) (q (w 0x2384028836f1a1e 0xe644d88a11000a 0x15e00986dd0e12 0x1440f2836f03d9) (w 0x44043801f11c2 0x1a0482c401f940e 0x21c470805706de 0x1c24002810d0022))) (q (q (w 0x8c00986dd003e 0x139400a8a23003f 0x88c4c78011000a 0x2c0028d510016) (w 0x27411a80f48047 0x14a030c75103a6 0x1847364053959a 0x442d480bf0116)) (q (w 0x8c00f806189ca 0x238200fc0050016 0xd5c1b7812b01e6 0x13740bb81b280c7) (w 0x124037811902b6 0x1cc03a40678152 0x5cc0338075846e 0x56c5d981b280cf))))) (q (q (q (q (w 0x2a4024806f0232 0x240c56680668093 0x263c05480632092 0x8c0308715003e) (w 0x2c6a880050016 0x340c759401f800a 0x1fc43b381ff049e 0x862011c7b70f6a)) (q (w 0x62c00081330536 0x3bca000c00301e6 0x367476d81e3011a 0x32ac04e82171556) (w 0x74c0df81c7096e 0x1863a8808b1cda 0x6cc08c861d0fd5 0x7a425e8a071492))) (q (q (w 0x23841138501027e 0x3f409c82cb117e 0x15f41ea8377003a 0x4c48181830252) (w 0xe6408689b11422 0x7c0308a230e12 0x4400284e5131e 0xb3413640678016)) (q (w 0x15e1cc805100ae 0x19c02b80871aa1 0x139400880611446 0x2c4c7810d003e) (w 0x7840004057800a 0x41241bb8357117e 0x4406585591446 0x234038809880cf)))) (q (q (q (w 0x79400481e305ce 0x2742e781d3037e 0x12dc3a8808b1956 0x288c1b790488103) (w 0x4403388e10102 0x19e6a8890309ca 0x20600181350249 0x2c00f80670009)) (q (w 0x32ac76d821680cf 0x2b40b2813c8107 0x22fc24d806b05b2 0x1e143be81df1012) (w 0x1f843f185c70f66 0x15dc27686570a4a 0x2c6c1e2856b0af6 0x442d4839b16ba))) (q (q (w 0x1c2400289b11422 0x22e1b780130dba 0x1cdc236847b0155 0x14ac29d842f1be6) (w 0x2954522877d0e36 0x3c143ee87df0fc6 0xdbc384806b05b2 0x2a2c063408d8f6e)) (q (w 0x2b343f38966812b 0x30c404f8f811126 0x77c04a85252032 0xe741c9808d117e) (w 0xdbc1f3808b071a 0x20c51187090dba 0x4c25b808711c2 0x284400f800509ca))))))) (q (q (q (q (q (q (w 0x4403380191362 0x2c6a880570016 0x7e027800b800a 0x2062027c13b0e59) (w 0x364445088db1886 0x401202bc3991c32 0x14944568c3114e2 0x23bc01d8c8303be)) (q (w 0x19cc02b8c412092 0x6445ad87090dba 0x18cc0488a8b02c6 0x140098c4b096e) (w 0x2c00f87530dd6 0x2eea01dc0030022 0x4341cc81cb1a7a 0x2edc302822706e2))) (q (q (w 0x6445178ff7035e 0x1bac00284e50026 0x18cc25b803b003e 0x363a00fc00b0022) (w 0x8422d8af9005e 0x7c38a82790862 0x139439984b70c66 0x2c3a986eb000a)) (q (w 0x7e001803b0022 0x2e00f86ef0015 0x31456680750091 0x141c50e401f8152) (w 0x38c017c00b000a 0x38dc46f403b8022 0x240452080870fba 0x281411380fd065a)))) (q (q (q (w 0x4401d81910dd6 0x14005810d005e 0x3b446f40578732 0x28344d681c1003a) (w 0xec0c880130dba 0x15c10a800b0022 0x138482c4057805e 0xdbc6878b5d1f52)) (q (w 0x1bac50289ad0396 0x4c36e8709005e 0xe64002810d0016 0x4c04388de8027) (w 0xec0c880571202 0x3df4005802f0022 0x4aa009c02f0016 0x4c36c402f81e6))) (q (q (w 0x364002c0050016 0xc4c289f30017 0x2c62187048027 0x2f201dc00505b6) (w 0x14008800f03ce 0x15c28688b080af 0x144da8011001e 0x183414088810fce)) (q (w 0x2ca02bc00502a2 0x15c033c0110a1a 0x72c37b816c80af 0xa0444087e70792) (w 0x16a41cc800b02a2 0x1416d8c930022 0x15e033800300ae 0xf6c2bf816109ad))))) (q (q (q (q (w 0x204421084b301aa 0x32cc64887970486 0x280472388a11132 0x147c05784b905ae) (w 0x22fc6398331020a 0x5344da89030306 0x1b8c2d480bf1422 0x1744008800f1396)) (q (w 0x19d41aa822b13f6 0x19e00180050732 0x1f7452a8f270281 0x32c41cc800500ce) (w 0x19e02b898f029e 0x1403386011961 0x19e001805713f6 0x2cfc481801700a1))) (q (q (w 0x1416d80110192 0x1dac192842e80eb 0x894367857f0af2 0x140428c2d18fa) (w 0x91471540838dc6 0x3ec52f81751776 0x5c27d88e100a2 0x343404189030b1e)) (q (w 0x210c3d38785192e 0x1f7c3f08a4114aa 0x272c37180750fba 0x53c008800f080e) (w 0xb6c1cc8a1113f6 0x14649800b140e 0x2fc0338003131e 0x5e00885a900ae)))) (q (q (q (w 0x1d1c4bf401b8036 0x19f41ae836d0122 0xb1c72f8879119a 0x2d4414083630ba6) (w 0x447ea898518a2 0x1c240a780050d2a 0x5c00d80030daa 0x1a40f082c48037)) (q (w 0x1d54008800f1396 0x1ccc00286950e2a 0x238400e803480af 0x1b744c78a11029e) (w 0x22fa00ec00313f6 0xd600289b500ae 0x2c848288b6d08c9 0x1f7c52a8a451876))) (q (q (w 0x193436e87090fba 0x2444e58035000a 0x28444c78399003a 0x53c00b801b13f6) (w 0x30200bc0030022 0x17442c18f5305e2 0x2bac43c88430cea 0x21fc434887714aa)) (q (w 0x5a00dc0050502 0x2c52440178df6 0x1bb400b400b92fe 0x8c401e809c802f) (w 0xb4416b9053081a 0x229c082875f015e 0x277c4eb81c11376 0x295444087d50022)))))) (q (q (q (q (q (w 0x1b5c30686ff10ee 0x5c4e9802513ba 0x2ea00ec003000a 0x122404b81cb16e2) (w 0x77c25c809d010e 0x1f9c00e88f7081a 0x1bfc459888100f6 0x277436b860d142e)) (q (w 0x14008802513be 0xc1cc801713a6 0x382c0f085c8803b 0xb1c2b588b30a4a) (w 0x183447f8a171692 0x4439989dd0eaa 0x1b7438a83990d2a 0x274c002801d0c9a))) (q (q (w 0x12ca01ac003002e 0x69c16b835d08d2 0x39943588461069e 0x275433a86010ba2) (w 0x1c2432680350dd6 0x275c4e98005003a 0x760018399002e 0x4647c580890171)) (q (w 0x74425c8071040e 0xc00881df0abe 0x14543a3814a806b 0x271c828835d0c92) (w 0x277c32688ff194e 0xd5c0e588d5006a 0x36c43487a5167e 0x21dc43f87e7148a)))) (q (q (q (w 0x22cc47b888110f2 0x285c22086ff190a 0x275406e86eb0dae 0x7416d860f068e) (w 0x442d489810732 0x275c4e98999000a 0x10a00ec003002e 0x1bfc44087e70036)) (q (w 0x944ee86d70c1a 0x5c4eb89d3000a 0xc00e80190646 0x1d1c01789bc8037) (w 0xd5c1ae836d1c16 0xb1c43c8e5f0cfa 0x266430686ff0ba6 0x1c2400e822313ae))) (q (q (w 0x1400d864d0dba 0x6e001801713a6 0x6c017c6ef13b9 0x1a1a00dc01d002e) (w 0x3d4c234898b0ff2 0x19d42e88dc114fa 0x2bac43c884313ae 0xf2443f886910ee)) (q (w 0x183c37f88810fce 0x274c01289dd0dae 0x1400d82db002e 0x10c001801d0032) (w 0x26f201ac017003a 0x149423281dd0002 0x2d2447b83571c16 0x442e984411106))))) (q (q (q (q (w 0xf9c30789d71332 0x34d4384801d0032 0x5c4e986dd0c9a 0xd4002801b05b6) (w 0x5c00e802f0006 0x1433d8e628003 0x141c00040178002 0x1430480128037)) (q (w 0x6c4fd86eb13e6 0x2f3446c40138006 0x1ec13580910596 0xcb445b821f07ae) (w 0x1f9c3ea810d136a 0xa840c88e851142 0xe644f98013042a 0x444fd89850dd6))) (q (q (w 0xc00d8001000a 0x23c3cb87da803b 0x15f4797805f1142 0x139400289030252) (w 0xbe00d898f0002 0x22fc04b84b912c1 0x1f7461189b50596 0x40088fc509d6)) (q (w 0x1433a83990036 0x17cc10f83f5005e 0x19d42e883551402 0x1440868399003a) (w 0x263c04e80050196 0xbe008801b0002 0x10942408691006d 0x1ccc21a840b08b2)))) (q (q (q (w 0x1cc00480050d2a 0x281c152802e806b 0x2740398035005f 0x155c002801b042a) (w 0x10422c40358022 0x1ccc21a82390816 0xde03980050d2a 0xa8404e8073005e)) (q (w 0x6c0028011006a 0x20240138006805f 0x1274088877f0bb6 0xb7c22387d51086) (w 0x11840d388a11132 0x442d483991c32 0xd0432686dd0e12 0x39941fd85d10cea))) (q (q (w 0xf52003c001000a 0x434a80110056 0xae07980050036 0x4401580871205) (w 0xdbc5ae402b8036 0xe6401588e100a2 0x193436e8709131e 0x16a400d802f017e)) (q (w 0xae00e80050022 0xa7a01ac0910021 0xf646d8c430396 0xf4003c601000d) (w 0x19340008399021a 0x442d4801b017e 0xbd41a7403d800a 0x261c54f8a651cca))))))))) (q (q (q (q (q (q (q (w 0xd401e8c411312 0xbc05f802b0dd6 0x400280110b52 0xae00e814f0036) (w 0x3214427874f009d 0x190a017c0110aae 0x343436782fd043a 0x373471580170aee)) (q (w 0x295452688430f4e 0x1f7c3f082211482 0x43459f8bbb0fba 0x28444c780510732) (w 0x401782a103fa 0x183c008814f0036 0x1401582db003a 0x183c048803a802f))) (q (q (w 0x16a400d80bf000a 0x3fca017c0110dd6 0x299417982ed040a 0x17443588a6f1652) (w 0xbc4c489870cea 0x1b74384814f0dd6 0x5c05f801d0c9a 0x1416d85a90036)) (q (w 0xbe008802b0002 0xdbc01ac08711c1 0xbc4c789030e0a 0xb6c00b80bf07aa) (w 0x442d4801d0056 0x5e00d8001000a 0x2003c0070009 0x7600b801b1aa2)))) (q (q (q (w 0x16a405f874f0569 0xae10a801b0022 0xbe00190430001 0x40178007045d) (w 0x53c0008ff50dd6 0x1e00b801d0056 0x5c30785010015 0x4c00280010036)) (q (w 0x3f240254007800e 0x5140a182af0ff6 0x1e5c4348193032e 0x395c450889d07ee) (w 0xa9433a8f2f151e 0x28441918005140e 0x238400c89fb1362 0x41c1cf857d03fa))) (q (q (w 0x88c05480531206 0x2fc28089cb000e 0x400d80110b52 0xdc04e400b8006) (w 0x2c00382230022 0x272c00885a9017e 0x2e000801b0a02 0x61c70d83e30041)) (q (w 0x1434a87cf1e86 0x442ab800109ca 0x3e345e940138006 0x2954067813b0752) (w 0x213c1ed87891086 0x3e7c436886510c6 0x42478187037a 0x4400380190aae))))) (q (q (q (q (w 0x3f0200bc0050cea 0x99c04e85c7172e 0x281c1e780290d2a 0x2c64989b113f6) (w 0x2fc2ab8007000a 0x14044e580110b52 0x7600180010036 0x7425c8f71002d)) (q (w 0x2c64989fb140e 0x442d480bf000a 0x400d85011396 0x13ac26240178006) (w 0x45378be50d7e 0x1744002867505b6 0x55409d80c2803b 0x743258011109e))) (q (q (w 0x5c2e18fc107b6 0xf3c0148013013a 0x324c4d889fb140e 0x1a540058267000e) (w 0x428089cb000a 0x442d4801b017e 0x3e340bc40138006 0x21b4431806b0f12)) (q (w 0x123c25c81bd117e 0xa408f86750032 0x26c44fd8a07079e 0x20406780051926) (w 0x27400480070026 0x2fc00085011396 0x2c00885a90036 0x11f42f440098006)))) (q (q (q (w 0x13ac02d4017866a 0xe3461183c90fba 0x47c0098009002e 0x99c33a83cf0052) (w 0x27ec4d88695140e 0x324c16d80070032 0x272c04e80050016 0x6c05f80010a02)) (q (w 0x1be400180110b52 0xe341a74009800e 0x10d40248a0701e2 0x240c00f80c5159a) (w 0x40028063082a 0x2438a801b13f6 0xc00382230152 0x2e000801b1aa2))) (q (q (w 0x400282db07a9 0x334a009c00b0012 0x27ec1b78d9f14e2 0x2c00280090036) (w 0x4c48180350006 0x46a880110036 0x600386ef0036 0xc4fd85070351)) (q (w 0x2a6408440058002 0x4846df835700da 0x141c000811d01ca 0x422003c00100ca) (w 0x802004c0010de6 0x278403685950aae 0x4001811d0012 0x22043f380070a0e)))))) (q (q (q (q (q (w 0x19400286030502 0x33451240098002 0x4600080090017 0x27b2005c0010015) (w 0x4e2728505002a 0x27b200ac5050021 0x28940098015126a 0x288c00884e51cda)) (q (w 0x2600080030012 0x54c226802707c1 0x48c326877f1b2a 0x3a5c2ca87ef00fa) (w 0x389467a81010242 0x382c0e58bcd1456 0x3c4f0809100b2 0x1b7438a85d1099e))) (q (q (w 0x210c44087e701a6 0x4301828110f2 0x394002800900ca 0x2c000850f0996) (w 0x29423180b68017 0x42c1778af90d7a 0x12dc0b981e300f6 0x141c00540118006)) (q (w 0x2874326829e8027 0x1fc4cf807c802b 0x19ac07981190566 0xf8c7e04017921e) (w 0x5cc13080111e06 0x543a584b700fa 0xdbc4818183072e 0x1c54512801711c2)))) (q (q (q (w 0x14ac09740118002 0x2cf44ec8497152e 0x1f7c0268c9b15d6 0x174407c82df0fba) (w 0x56326860106de 0x5445f84b90061 0x287403f806f00e6 0x44028859500fa)) (q (w 0x1404019801711c2 0x2438a80050072 0x263c0868a251422 0x16000800b0026) (w 0x4004c6f513c1 0x2e00286fb0a0e 0x4008c6f51449 0x1400580108027))) (q (q (w 0x408440058002 0x1407f86f10a0e 0x188a005c5070002 0x140058a070002) (w 0x45c11a815c800b 0xf5c03c804504d2 0x289c10a80e10dd6 0xe2005c001000a)) (q (w 0x85437689e11896 0x3a52008c001000a 0x1d640798293183a 0x49408b805d048e) (w 0x1bac1eb80790e0e 0x1c54002821501c2 0x273c01680110016 0x2e00286e90002))))) (q (q (q (q (w 0x2882008c0010a41 0x5600089f11896 0x2e00280110015 0x2a008c0010c41) (w 0x44a002c0050dde 0xa42005c005072e 0x8a00bc001001e 0xbf41ca82cb091a)) (q (w 0x342c195832d0d7a 0x1f540fc864b0cae 0x1e8c4208eb30bb2 0x305405183db10aa) (w 0x2d6c36e86731b4e 0x89c0b18a8b0322 0x18cc50586050ba2 0x289437580150ea6))) (q (q (w 0x28644c9810d002e 0x288425b89ff1372 0x444f8800f13c2 0x6e0008003000a) (w 0x5c51282030029 0x400889f10036 0x1400181808023 0x1b424a80158072)) (q (w 0x15447b40178022 0xdbc4418c4d05b2 0x235430886d7023a 0x2cc4ee804713a6) (w 0xc0028001001e 0x9840dc85070037 0x7637480910e96 0x64c42e81430f59)))) (q (q (q (w 0x305469784eb0d0a 0x1f4c42887951946 0x281c3028b810fa2 0xb2c16982cd0d12) (w 0xe5c08689fb1422 0x7e00180050002 0x1f745208b81014d 0x240c1cb801f0782)) (q (w 0xdbc3a582610372 0x238400780611446 0x1da00fc0050dd2 0x66c7f581b302f6) (w 0x76434581a10346 0x1ba42ca8c532032 0x263c00f874b04c2 0x2440dc801b003a))) (q (q (w 0x443a586e904c2 0x141c074401b802e 0x5c008801b0206 0xca008c0110dea) (w 0x400880178952 0x182437589f28023 0xc0028c930c1e 0x5600a803e8037)) (q (w 0x44f08a990239 0x72c44183570a0e 0x1f9c00380870912 0x4dc36b82811102) (w 0x24d405f4007801e 0x400185a9144a 0xb6c00d8695000e 0x3d0c4834007800a))))))) (q (q (q (q (w 0x282c545800b001a 0x173c54c81b91326 0x213c0cc8de70276 0x155c04e82a10e9e) (w 0x1c3758191004a 0x416d8695001e 0x22003c0050006 0x1c2838001001e)) (q (w 0x1c00980150022 0xa82004c011002a 0x1c00481910406 0x452003c0150022) (w 0x4416d80b30662 0x141c00280010b52 0x3d4444087e71b3e 0xd4a004c0050022))) (q (q (w 0x2cf443480271dfa 0x14ec3ef87e313b2 0xdbc6c18d9f0a56 0x1fc32680f311c2) (w 0x2894005ca1113f6 0xb6c00d86950012 0x1400a8011000e 0x241a004c0010006)) (q (w 0x89c4728085010e 0x27fc4c98a0b0126 0xc0028001029e 0x5400486eb0dd2) (w 0x2892004c011000e 0x400789e10a0e 0x2447058882801b 0xb6c00d89dd0daa)))) (q (q (w 0x3e0028019001e 0x3400785070015 0x5416d801b0d2a 0x140048011000e) (w 0x5c00486ef0006 0x1626780038002 0x400283a51449 0xa004c6f3000f)) (w 0x1c15e80091bde 0x14040008ab3000a 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h28 h32 h44 h64 h76 h100 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,Z4148,Z901,Z901⟩,(R u100 Z1796 100),Z2648⟩,⟨⟨Z258,Z3864,Z258,Z258⟩,(R u85 Z1073 85),(R u101 Z1987 101),Z2824⟩,⟨⟨(R u12 Z516 12),Z3977,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1256,(R u44 (R u12 Z2227 12) 44),(R u123 Z3083 123)⟩,⟨⟨Z717,Z4055,Z717,Z717⟩,Z1543,Z2404,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z4164,Z941,Z941⟩,(R (R u100 Z1866 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,(R u85 Z1111 85),(R u100 Z2042 100),(R Z2883 u64 64)⟩,⟨⟨Z556,Z3998,Z556,Z556⟩,(R (R Z1339 u89 89) u122 122),(R u101 Z2317 101),(R Z3184 u64 64)⟩,⟨⟨Z756,Z4087,Z756,Z756⟩,Z1566,Z2427,Z3501⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3775,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3916,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),(R u57 Z2067 57),(R u57 Z2916 57)⟩,⟨⟨Z619,Z4017,Z619,Z619⟩,(R (R Z1443 u76 76) u96 96),Z2352,(R Z3261 u125 125)⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4116,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,(R u32 (R Z1627 u28 28) 32),Z2477,Z3564⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,Z1033,(R u101 Z1940 101),Z2790⟩,⟨⟨(R u12 Z475 12),Z3958,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1205,(R (R Z2168 u105 105) u122 122),(R u57 Z2953 57)⟩,⟨⟨Z681,Z4036,Z681,Z681⟩,Z1507,Z2372,Z3319⟩,⟨⟨Z818,Z4132,Z818,Z818⟩,(R Z1734 u36 36),Z2579,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4152,Z920,Z920⟩,(R u100 Z1800 100),Z2654⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2837⟩,⟨⟨(R u12 Z520 12),Z3981,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1309 u28 28),(R u44 Z2235 44),(R u57 Z3106 57)⟩,⟨⟨Z722,Z4059,Z722,Z722⟩,(R Z1547 u96 96),Z2412,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,(R u37 Z1873 37),(R u100 Z2685 100)⟩,⟨⟨Z363,Z3900,Z363,Z363⟩,(R u21 Z1131 21),Z2046,Z2894⟩,⟨⟨(R Z561 u76 76),Z4002,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1364 u28 28) u59 59),Z2335,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z767,Z4092,Z767,Z767⟩,Z1573,Z2435,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3783,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1002,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3943,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z645,Z4023,Z645,Z645⟩,(R u21 Z1452 21),Z2356,Z3296⟩,⟨⟨(R u12 Z788 12),Z4120,(R u12 Z788 12),(R u12 Z788 12)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2484 u108 108),Z3570⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3829,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1039,(R u37 Z1959 37),Z2796⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,Z1220,(R u44 Z2172 44),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z697,Z4041,Z697,Z697⟩,(R u32 Z1513 32),Z2379,Z3326⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u100 Z1752 100),(R Z2590 u113 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4156,Z926,Z926⟩,(R u100 Z1848 100),Z2662⟩,⟨⟨Z305,Z3878,Z305,Z305⟩,(R u85 Z1103 85),Z2019,Z2856⟩,⟨⟨Z528,Z3985,Z528,Z528⟩,(R Z1314 u28 28),(R u44 (R Z2244 u36 36) 44),(R u57 Z3118 57)⟩,⟨⟨Z745,Z4063,Z745,Z745⟩,(R u32 Z1556 32),Z2416,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3755,(R u65 Z66 65),(R u65 Z66 65)⟩,Z959,(R u101 Z1889 101),(R u100 Z2689 100)⟩,⟨⟨Z396,Z3907,Z396,Z396⟩,(R u21 Z1142 21),(R u100 Z2050 100),Z2904⟩,⟨⟨(R u12 Z570 12),Z4009,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u123 Z1377 123),Z2343,(R Z3210 u122 122)⟩,⟨⟨Z773,Z4097,Z773,Z773⟩,Z1596,(R Z2459 u64 64),Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u28 28),(R u37 Z1913 37),Z2766⟩,⟨⟨(R u12 Z460 12),Z3948,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u32 Z1191 32),(R u44 Z2130 44),(R u57 Z2928 57)⟩,⟨⟨Z656,Z4027,Z656,Z656⟩,(R u85 Z1481 85),Z2362,Z3304⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3577⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3835,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1060 85),(R u37 Z1969 37),Z2804⟩,⟨⟨Z503,Z3967,Z503,Z503⟩,(R Z1229 u96 96),Z2181,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z702,Z4045,Z702,Z702⟩,Z1517,Z2389,Z3333⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4140,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1758,Z2604,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z932,Z4160,Z932,Z932⟩,(R u100 Z1857 100),Z2677⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,(R u85 Z1107 85),Z2031,Z2863⟩,⟨⟨Z550,Z3992,Z550,Z550⟩,(R Z1335 u89 89),(R u37 Z2287 37),(R Z3180 u64 64)⟩,⟨⟨Z751,Z4083,Z751,Z751⟩,(R u32 Z1560 32),Z2421,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,(R u101 Z1894 101),(R u100 Z2693 100)⟩,⟨⟨Z403,Z3911,Z403,Z403⟩,Z1154,(R u100 Z2055 100),Z2909⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4013,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,Z1424,Z2348,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z777,Z4101,Z777,Z777⟩,(R Z1602 u96 96),Z2470,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1028,(R u101 Z1936 101),Z2771⟩,⟨⟨(R u12 Z471 12),Z3953,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u32 Z1199 32),Z2161,(R u57 Z2949 57)⟩,⟨⟨(R Z666 u69 69),Z4031,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1501 32),Z2368,(R Z3314 u96 96)⟩,⟨⟨(R u32 Z797 32),Z4128,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2562,Z3608⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3859,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1065 85),(R u37 Z1973 37),Z2813⟩,⟨⟨(R Z507 u76 76),Z3972,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u57 Z1242 57),(R u123 Z2215 123),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z709,Z4049,Z709,Z709⟩,Z1525,Z2398,Z3351⟩,⟨⟨Z896,Z4144,Z896,Z896⟩,Z1783,(R Z2619 u59 59),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z4149,Z903,Z903⟩,(R u100 Z1797 100),Z2649⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2829⟩,⟨⟨(R u12 Z517 12),Z3978,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1288,(R u44 Z2229 44),(R u123 Z3085 123)⟩,⟨⟨Z718,Z4056,Z718,Z718⟩,Z1544,Z2408,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z4165,Z943,Z943⟩,(R (R u100 Z1868 100) u108 108),Z2682⟩,⟨⟨(R Z347 u69 69),Z3896,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1112 85),(R u100 Z2043 100),(R Z2884 u64 64)⟩,⟨⟨Z557,Z3999,Z557,Z557⟩,Z1341,(R (R Z2325 u105 105) u125 125),Z3199⟩,⟨⟨Z758,Z4088,Z758,Z758⟩,Z1569,Z2428,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z415 1),Z3917,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R u57 Z2917 57)⟩,⟨⟨Z621,Z4018,Z621,Z621⟩,(R (R Z1445 u76 76) u96 96),Z2353,Z3292⟩,⟨⟨(R u12 Z784 12),Z4117,(R u12 Z784 12),(R u12 Z784 12)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2481,Z3566⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3826,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1036,(R u101 Z1941 101),Z2791⟩,⟨⟨Z476,Z3959,Z476,Z476⟩,Z1214,(R (R Z2169 u108 108) u122 122),(R u57 Z2954 57)⟩,⟨⟨Z687,Z4037,Z687,Z687⟩,Z1510,Z2373,Z3321⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4133,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,(R u100 Z1749 100),Z2586,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z4153,Z923,Z923⟩,(R u100 Z1801 100),Z2656⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z2840⟩,⟨⟨(R u12 Z521 12),Z3982,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1310 u28 28),(R u44 (R u12 Z2236 12) 44),(R u57 Z3111 57)⟩,⟨⟨Z723,Z4060,Z723,Z723⟩,(R Z1550 u96 96),Z2413,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,(R u37 Z1875 37),Z2686⟩,⟨⟨Z378,Z3901,Z378,Z378⟩,(R u21 Z1133 21),Z2047,Z2899⟩,⟨⟨(R Z563 u76 76),Z4003,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z1365 u28 28) u59 59),Z2339,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z768,Z4094,Z768,Z768⟩,Z1579,(R u44 Z2436 44),Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1010 u28 28),(R u37 Z1908 37),Z2753⟩,⟨⟨(R u65 Z443 65),Z3944,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨⟨Z647,Z4024,Z647,Z647⟩,(R u21 Z1456 21),Z2358,Z3298⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z4121,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2485,Z3572⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3830,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1040,(R u37 Z1960 37),Z2797⟩,⟨⟨Z492,Z3963,Z492,Z492⟩,Z1221,(R u44 Z2175 44),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z698,Z4042,Z698,Z698⟩,(R u32 Z1514 32),Z2382,Z3327⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4137,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u100 Z1753 100),(R (R Z2591 u113 113) u122 122),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z4157,Z927,Z927⟩,(R u100 Z1850 100),Z2665⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,(R u85 Z1104 85),Z2021,Z2858⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,Z1326,Z2276,(R u57 Z3124 57)⟩,⟨⟨Z747,Z4064,Z747,Z747⟩,(R u32 Z1557 32),Z2417,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R u101 Z1890 101),(R u100 Z2690 100)⟩,⟨⟨Z400,Z3908,Z400,Z400⟩,(R u21 Z1143 21),Z2051,Z2906⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4010,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R u123 Z1385 123),Z2345,Z3211⟩,⟨⟨Z774,Z4098,Z774,Z774⟩,Z1598,Z2464,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u28 28),(R u101 Z1932 101),Z2767⟩,⟨⟨(R u12 Z462 12),Z3950,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u32 Z1193 32),(R u44 Z2132 44),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z657,Z4028,Z657,Z657⟩,(R u85 Z1487 85),Z2365,Z3307⟩,⟨⟨(R u32 Z793 32),Z4125,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3578⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3841,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1061 85),(R u37 Z1970 37),Z2806⟩,⟨⟨Z504,Z3968,Z504,Z504⟩,(R Z1230 u96 96),Z2185,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z705,Z4046,Z705,Z705⟩,Z1518,Z2390,Z3337⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4141,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1763,(R Z2615 u59 59),Z3642⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z933,Z4161,Z933,Z933⟩,(R u100 Z1860 100),Z2678⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,(R u85 Z1108 85),(R Z2032 u36 36),Z2872⟩,⟨⟨Z551,Z3995,Z551,Z551⟩,(R (R Z1336 u89 89) u122 122),Z2299,(R Z3181 u64 64)⟩,⟨⟨Z753,Z4084,Z753,Z753⟩,(R u32 Z1561 32),Z2424,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,(R u101 Z1895 101),Z2695⟩,⟨⟨Z404,Z3913,Z404,Z404⟩,(R u85 Z1156 85),(R u100 Z2056 100),Z2910⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4014,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1429,Z2349,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u12 Z778 12),Z4102,(R u12 Z778 12),(R u12 Z778 12)⟩,(R Z1604 u96 96),Z2471,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1029,(R u101 Z1937 101),Z2776⟩,⟨⟨(R u12 Z472 12),Z3954,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u32 Z1200 32),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z2950 57)⟩,⟨⟨(R Z669 u69 69),Z4032,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1503 32),Z2369,(R Z3315 u96 96)⟩,⟨⟨Z805,Z4129,Z805,Z805⟩,Z1712,Z2563,Z3610⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3860,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z2814⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,(R u57 Z1245 57),(R (R Z2218 u105 105) u108 108),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z711,Z4051,Z711,Z711⟩,Z1532,Z2399,Z3353⟩,⟨⟨Z897,Z4145,Z897,Z897⟩,Z1785,(R Z2620 u59 59),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z904,Z4150,Z904,Z904⟩,(R u100 Z1798 100),Z2651⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z2830⟩,⟨⟨(R u12 Z518 12),Z3979,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1293,(R u44 (R u12 Z2230 12) 44),(R u123 Z3087 123)⟩,⟨⟨Z720,Z4057,Z720,Z720⟩,Z1545,Z2409,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,Z4166,Z944,Z944⟩,(R (R u100 Z1869 100) u108 108),(R u100 Z2683 100)⟩,⟨⟨(R Z352 u69 69),Z3897,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R u100 Z2044 100),(R Z2885 u64 64)⟩,⟨⟨Z558,Z4000,Z558,Z558⟩,Z1358,Z2329,Z3200⟩,⟨⟨Z761,Z4089,Z761,Z761⟩,Z1571,Z2432,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3778,(R u1 Z101 1),(R u1 Z101 1)⟩,Z992,Z1905,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z417 1),Z3940,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u57 Z2918 57)⟩,⟨⟨Z622,Z4020,Z622,Z622⟩,(R (R Z1446 u76 76) u96 96),Z2354,Z3293⟩,⟨⟨(R u32 Z785 32),Z4118,(R u32 Z785 32),(R u32 Z785 32)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2482 u108 108),Z3568⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3827,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1037,Z1957,Z2793⟩,⟨⟨Z478,Z3960,Z478,Z478⟩,Z1215,Z2170,(R u57 Z2955 57)⟩,⟨⟨Z689,Z4039,Z689,Z689⟩,(R u32 Z1511 32),Z2374,Z3322⟩,⟨⟨(R (R Z826 u76 76) u96 96),Z4134,(R (R Z826 u76 76) u96 96),(R (R Z826 u76 76) u96 96)⟩,(R u100 Z1750 100),(R (R Z2588 u113 113) u122 122),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4154,Z924,Z924⟩,Z1809,Z2658⟩,⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),Z2009,Z2842⟩,⟨⟨(R u12 Z522 12),Z3983,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1311 u28 28),(R u44 (R u12 Z2239 12) 44),(R u57 Z3112 57)⟩,⟨⟨Z724,Z4061,Z724,Z724⟩,Z1553,Z2414,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,(R u37 Z1879 37),(R u100 Z2687 100)⟩,⟨⟨Z379,Z3902,Z379,Z379⟩,(R u21 Z1140 21),(R u100 Z2048 100),Z2900⟩,⟨⟨(R u12 Z566 12),Z4004,(R u12 Z566 12),(R u12 Z566 12)⟩,(R (R Z1366 u28 28) u59 59),Z2341,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z771,Z4095,Z771,Z771⟩,Z1591,Z2437,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3786,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1011 u28 28),(R u37 Z1910 37),Z2764⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3945,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u32 Z1187 32),Z2086,(R u57 Z2926 57)⟩,⟨⟨Z648,Z4025,Z648,Z648⟩,(R u21 Z1462 21),Z2359,Z3301⟩,⟨⟨(R u12 Z790 12),Z4122,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1659,(R Z2486 u108 108),Z3574⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3832,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1041,(R u37 Z1961 37),Z2802⟩,⟨⟨Z495,Z3964,Z495,Z495⟩,Z1224,(R u44 Z2177 44),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z700,Z4043,Z700,Z700⟩,(R u32 Z1515 32),Z2385,Z3328⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4138,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u100 Z1754 100),(R (R Z2592 u113 113) u122 122),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z4158,Z929,Z929⟩,(R u100 Z1851 100),Z2675⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,(R u85 Z1105 85),Z2025,Z2859⟩,⟨⟨Z532,Z3990,Z532,Z532⟩,Z1328,(R u37 Z2278 37),Z3158⟩,⟨⟨Z748,Z4081,Z748,Z748⟩,(R u32 Z1558 32),Z2418,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,Z968,(R u101 Z1891 101),Z2691⟩,⟨⟨Z401,Z3909,Z401,Z401⟩,(R u21 Z1144 21),Z2052,Z2907⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4011,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1388 u89 89),Z2346,Z3231⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,Z1599,Z2465,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3792,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1026,(R u101 Z1933 101),Z2768⟩,⟨⟨(R u12 Z463 12),Z3951,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 Z1196 32),Z2135,(R u57 Z2947 57)⟩,⟨⟨Z660,Z4029,Z660,Z660⟩,(R (R Z1496 u89 89) u125 125),Z2366,(R Z3312 u96 96)⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z4126,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,(R u37 (R u1 Z1678 1) 37),Z2554,Z3579⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,(R u85 Z1062 85),(R u37 Z1971 37),Z2811⟩,⟨⟨Z505,Z3970,Z505,Z505⟩,(R Z1232 u96 96),Z2188,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z706,Z4047,Z706,Z706⟩,Z1519,Z2392,Z3339⟩,⟨⟨Z883,Z4142,Z883,Z883⟩,Z1765,(R Z2616 u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4162,Z934,Z934⟩,(R u100 Z1863 100),(R u100 Z2679 100)⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,(R u85 Z1109 85),(R Z2033 u36 36),(R Z2880 u64 64)⟩,⟨⟨Z554,Z3996,Z554,Z554⟩,(R (R Z1337 u89 89) u122 122),(R u101 Z2304 101),(R Z3182 u64 64)⟩,⟨⟨Z754,Z4085,Z754,Z754⟩,(R u32 Z1562 32),Z2425,Z3495⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z985,(R u101 Z1896 101),Z2700⟩,⟨⟨Z405,Z3914,Z405,Z405⟩,(R u85 Z1157 85),Z2057,Z2911⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4015,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1435,Z2350,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z779,Z4114,Z779,Z779⟩,(R u32 Z1608 32),Z2475,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1030,(R u101 Z1938 101),Z2777⟩,⟨⟨(R u12 Z473 12),Z3956,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1201,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z2951 57)⟩,⟨⟨(R Z670 u69 69),Z4033,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1504 32),Z2370,Z3317⟩,⟨⟨Z807,Z4130,Z807,Z807⟩,Z1729,Z2565,Z3614⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3861,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z2815⟩,⟨⟨(R u12 Z513 12),Z3974,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u57 Z1248 57),(R u44 Z2224 44),Z3052⟩,⟨⟨Z714,Z4052,Z714,Z714⟩,Z1533,Z2401,Z3395⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,(R Z1787 u36 36),(R Z2643 u113 113),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z906,Z4151,Z906,Z906⟩,(R u100 Z1799 100),Z2652⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z2832⟩,⟨⟨(R u12 Z519 12),Z3980,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1305,(R u44 (R u12 Z2233 12) 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z721,Z4058,Z721,Z721⟩,Z1546,Z2411,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3743,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,Z4167,Z945,Z945⟩,(R (R u100 Z1870 100) u108 108),Z2684⟩,⟨⟨Z353,Z3899,Z353,Z353⟩,(R u21 Z1130 21),Z2045,Z2890⟩,⟨⟨(R Z559 u76 76),Z4001,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1363 u28 28) u59 59),Z2332,Z3204⟩,⟨⟨Z764,Z4090,Z764,Z764⟩,Z1572,Z2434,Z3510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3780,(R u1 Z102 1),(R u1 Z102 1)⟩,Z995,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3942,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R Z643 u5 5),Z4021,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),Z2355,Z3295⟩,⟨⟨(R u32 Z787 32),Z4119,(R u32 Z787 32),(R u32 Z787 32)⟩,(R (R u32 Z1630 32) u64 64),(R Z2483 u108 108),Z3569⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3828,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1038,Z1958,Z2794⟩,⟨⟨Z479,Z3961,Z479,Z479⟩,Z1218,(R u44 Z2171 44),(R u57 Z2956 57)⟩,⟨⟨Z694,Z4040,Z694,Z694⟩,(R u32 Z1512 32),Z2375,Z3325⟩,⟨⟨Z830,Z4135,Z830,Z830⟩,(R u100 Z1751 100),(R (R Z2589 u113 113) u122 122),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4155,Z925,Z925⟩,Z1817,Z2660⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,(R u21 Z1085 21),Z2011,Z2854⟩,⟨⟨Z524,Z3984,Z524,Z524⟩,(R Z1312 u28 28),(R u44 (R u12 Z2242 12) 44),(R u57 Z3117 57)⟩,⟨⟨Z731,Z4062,Z731,Z731⟩,(R u32 Z1554 32),Z2415,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R u65 Z65 65),(R u65 Z65 65)⟩,Z957,(R u37 (R Z1888 u5 5) 37),Z2688⟩,⟨⟨Z392,Z3905,Z392,Z392⟩,(R u21 Z1141 21),(R u100 Z2049 100),Z2903⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4008,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1367 u59 59),Z2342,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z772,Z4096,Z772,Z772⟩,Z1595,(R u44 Z2442 44),Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1013 u28 28),(R u37 Z1911 37),Z2765⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u32 Z1190 32),Z2117,(R u57 Z2927 57)⟩,⟨⟨Z651,Z4026,Z651,Z651⟩,(R u85 Z1475 85),Z2361,Z3302⟩,⟨⟨(R u32 Z791 32),Z4123,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108),Z3575⟩⟩,⟨⟨⟨Z173,Z3833,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),Z2803⟩,⟨⟨Z502,Z3965,Z502,Z502⟩,Z1227,(R u44 Z2179 44),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z701,Z4044,Z701,Z701⟩,(R u32 Z1516 32),Z2388,Z3331⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4139,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1755,Z2594,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z4159,Z930,Z930⟩,(R u100 Z1854 100),(R u100 Z2676 100)⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u85 Z1106 85),Z2027,Z2860⟩,⟨⟨Z538,Z3991,Z538,Z538⟩,Z1331,(R u37 Z2281 37),(R Z3179 u64 64)⟩,⟨⟨Z749,Z4082,Z749,Z749⟩,(R u32 Z1559 32),Z2420,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u101 Z1892 101),(R u100 Z2692 100)⟩,⟨⟨Z402,Z3910,Z402,Z402⟩,(R u21 Z1145 21),(R u100 Z2054 100),Z2908⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4012,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1422,Z2347,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z776,Z4100,Z776,Z776⟩,(R Z1601 u96 96),Z2469,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,(R u101 Z1934 101),Z2770⟩,⟨⟨(R u12 Z470 12),Z3952,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u32 Z1197 32),Z2142,(R u57 Z2948 57)⟩,⟨⟨(R Z665 u69 69),Z4030,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1500,Z2367,(R Z3313 u96 96)⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z4127,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3602⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3858,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1064 85),(R u37 Z1972 37),Z2812⟩,⟨⟨(R Z506 u76 76),Z3971,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1239 57),(R Z2196 u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z707,Z4048,Z707,Z707⟩,Z1520,Z2394,Z3341⟩,⟨⟨Z894,Z4143,Z894,Z894⟩,Z1782,(R Z2618 u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4163,Z936,Z936⟩,(R (R u100 Z1865 100) u108 108),Z2680⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,(R u85 Z1110 85),(R Z2034 u36 36),(R Z2881 u64 64)⟩,⟨⟨Z555,Z3997,Z555,Z555⟩,(R (R Z1338 u89 89) u122 122),(R u101 Z2311 101),Z3183⟩,⟨⟨Z755,Z4086,Z755,Z755⟩,(R u32 Z1563 32),Z2426,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,Z988,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z3915,Z406,Z406⟩,(R u85 Z1158 85),Z2061,(R u57 Z2915 57)⟩,⟨⟨Z618,Z4016,Z618,Z618⟩,(R (R Z1441 u76 76) u96 96),Z2351,(R Z3237 u59 59)⟩,⟨⟨(R u32 Z780 32),Z4115,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1609 32),Z2476,Z3563⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,Z1032,(R u101 Z1939 101),Z2778⟩,⟨⟨(R u12 Z474 12),Z3957,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u32 Z1202 32),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2952 57)⟩,⟨⟨Z671,Z4034,Z671,Z671⟩,Z1506,Z2371,Z3318⟩,⟨⟨Z812,Z4131,Z812,Z812⟩,Z1732,Z2566,Z3615⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z2823⟩,⟨⟨(R u12 Z515 12),Z3976,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u57 Z1251 57),(R u44 Z2226 44),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z715,Z4054,Z715,Z715⟩,Z1536,Z2402,Z3428⟩,⟨⟨Z899,Z4147,Z899,Z899⟩,(R Z1788 u36 36),Z2647,Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
