import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2751260 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138554572243056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 12544308438262509764628) (lf 3326217)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 6510338129) (lf 3342673)) (node (lf 1261025489527685128) (lf 1614019) (lf 1941739) (lf 117657945423896)) (node (lf 8412526040113757855906) (lf 1794255) (lf 8523800663) (lf 117659958689846))) (node (node (lf 4630814725) (lf 3288703017) (lf 16711868629) (lf 3375401)) (node (lf 29138736029701) (lf 136901614182553) (lf 1062977070778040484) (lf 3342687)) (node (lf 6936696433977169445004) (lf 125907571875973) (lf 9298240007368015970476) (lf 131951865233436)) (node (lf 6715398561535624495238) (lf 1695823) (lf 8523833435) (lf 1032259))) (node (node (lf 13355786375) (lf 3959873587) (lf 9224371956933029675162) (lf 3473717)) (node (lf 117110136348821) (lf 33538661785629) (lf 9076843046387410583718) (lf 3195245)) (node (lf 2214830105) (lf 98531217821735768159698950) (lf 1085498367919587536) (lf 1597603)) (node (lf 8560081976655523119240) (lf 62127843434569) (lf 8523604031) (lf 131955623329876))) (node (node (lf 92918464454791) (lf 103916265447589) (lf 995415378645057692) (lf 3260741)) (node (lf 100615582834835) (lf 8523341855) (lf 132506789404873) (lf 3416479)) (node (lf 1351717) (lf 12101424440460528091144) (lf 2056439) (lf 125355600674856)) (node (lf 7315267629) (lf 5704933395) (lf 925793) (lf 16643981408)))) (node (node (node (node (lf 1597573) (lf 16912466044) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 990909030104334484) (lf 3408153)) (node (lf 14161207443) (lf 9076653869361651925158) (lf 1859683) (lf 3490133)) (node (lf 10268876937) (lf 1613893) (lf 1941613) (lf 131951596797976)) (node (lf 30239724216359) (lf 7315529805) (lf 7986667575) (lf 12214689846))) (node (node (lf 11074117765) (lf 132503030849705) (lf 16711852233) (lf 3506473)) (node (lf 46732801187861) (lf 12685107355) (lf 57731273252903) (lf 3514795)) (node (lf 86441664369572614550798358) (lf 7822338331541218279556) (lf 69826438291535) (lf 98966650126366)) (node (lf 26940786663461) (lf 6375989319) (lf 16846119099) (lf 13422559304))) (node (node (lf 1122313) (lf 12148170899) (lf 53332555767885) (lf 3408183)) (node (lf 30238247673875) (lf 139100906021021) (lf 57731273498665) (lf 3285391)) (node (lf 53328528744465) (lf 127007083520135) (lf 1085497268139327664) (lf 1335392)) (node (lf 483373) (lf 62128917192777) (lf 8523849849) (lf 14362083414))) (node (node (lf 92919001391241) (lf 846777897163571348) (lf 53332690001999) (lf 3293511)) (node (lf 118209782161559) (lf 105015911309471) (lf 136905372803301) (lf 83572547584016)) (node (lf 55528894308389) (lf 114912455614661) (lf 2056419) (lf 109963242962996)) (node (lf 12685025453) (lf 14698586323) (lf 3195139) (lf 131956697071716)))) (node (node (node (lf 1335443) (lf 11745419407) (lf 12617996332616565440534) (lf 3522841)) (node (lf 15944596496403) (lf 9076653868811560468630) (lf 1876069) (lf 3424599)) (node (lf 10404369013426501148690) (lf 46734143692805) (lf 132507057823917) (lf 98966515908636)) (node (lf 56628540137479) (lf 14027432133) (lf 16577781943) (lf 14228676692))) (node (node (lf 7231862348606289805445) (lf 132503030833297) (lf 1117010369560772760) (lf 3244331)) (node (lf 99516339626131) (lf 12550824091) (lf 108203214755541699262988326) (lf 3506533)) (node (lf 8191210140627843072142) (lf 47834058006599) (lf 132507192058031) (lf 10603986974)) (node (lf 10920940888539839889416) (lf 16040730831) (lf 139105067180221) (lf 136352864600136))) (node (node (lf 22541666164741) (lf 1482805) (lf 68725718556701) (lf 3244349)) (node (lf 30238247673863) (lf 139100905906333) (lf 62129454227497) (lf 3359091)) (node (lf 88521357631633) (lf 127008023044231) (lf 974947) (lf 16912449571)) (node (lf 1532077) (lf 132505178595473) (lf 1040505) (lf 136353804124246))) (node (node (lf 87420906365063) (lf 1499191) (lf 69825364451415) (lf 3457353)) (node (lf 100615985488007) (lf 4228358177) (lf 136904835899561) (lf 85772107743256)) (node (lf 88255274378863047984037892) (lf 14027399365) (lf 1859763) (lf 125356405981236)) (node (lf 15906218149) (lf 14698569875) (lf 3326211) (lf 131956831289446)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 14430134471) (lf 3178789)) (node (lf 46732801122323) (lf 136901614297241) (lf 107598678058756990325784612) (lf 3178845)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 139104127590605) (lf 117658213859356)) (node (lf 127005338443943) (lf 15906480325) (lf 136905708339384) (lf 16107724912))) (node (node (lf 2617434119) (lf 1466419) (lf 16846135515) (lf 3211569)) (node (lf 99516071190661) (lf 4094124085) (lf 131407143297191) (lf 3457383)) (node (lf 2214846493) (lf 56629748359175) (lf 1974385) (lf 136350046027806)) (node (lf 101716705222823) (lf 16040714383) (lf 139105000063164) (lf 14227865684))) (node (node (lf 40134926016521) (lf 11363716799950764785684) (lf 139103053766813) (lf 3522881)) (node (lf 47832447049751) (lf 4228309039) (lf 136904835916005) (lf 3252619)) (node (lf 1351843) (lf 40136939708425) (lf 811091) (lf 98967321215016)) (node (lf 1053944579064430754) (lf 132505178546321) (lf 1024113) (lf 15435874400))) (node (node (lf 6493974569610265067656) (lf 11437512784544503578646) (lf 122610245099679) (lf 3244363)) (node (lf 1253401) (lf 1441185969645944864) (lf 893035) (lf 100065759117336)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 7852564565) (lf 138550545711156)) (node (lf 3288719399) (lf 12544308438262509879364) (lf 3514795) (lf 16913358972))))) (node (node (node (node (node (lf 1106053) (lf 16107159664) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 14832804051) (lf 3178773)) (node (lf 1543675923) (lf 105015777091751) (lf 6510321745) (lf 3375445)) (node (lf 1261025489527668744) (lf 1630403) (lf 1958123) (lf 10201333784)) (node (lf 8412490009117514285188) (lf 1925327) (lf 8523800631) (lf 12214599734))) (node (node (lf 9463472261) (lf 3288670225) (lf 14430150809) (lf 3408169)) (node (lf 46730922074117) (lf 833265998702641304) (lf 1044961022799544484) (lf 3408225)) (node (lf 8117288054694580748428) (lf 125908377247941) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 8255135803) (lf 1597566))) (node (node (lf 11208351879) (lf 3691405331) (lf 1810525) (lf 3506485)) (node (lf 117110136283269) (lf 95509714816837451367415836) (lf 9076870068535266164902) (lf 3244397)) (node (lf 53328528777241) (lf 127007486189767) (lf 1085498367919587504) (lf 14228414548)) (node (lf 8560118005452542083208) (lf 53331750395977) (lf 69827243532351) (lf 136353669906516))) (node (node (lf 92919001325703) (lf 101716973625493) (lf 1135028616763637916) (lf 3293509)) (node (lf 87421443301511) (lf 69823216705591) (lf 132506789404841) (lf 3383707)) (node (lf 29140078370853) (lf 12101532526851584983048) (lf 2023651) (lf 138549740404776)) (node (lf 7315234853) (lf 6107619411) (lf 14167666970339759226976) (lf 16912449632)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 1761367) (lf 3424537)) (node (lf 14161240211) (lf 9076653869361651925142) (lf 6913040483) (lf 3539285)) (node (lf 12416458905) (lf 46734412161093) (lf 110016824881924623630434348) (lf 136349643374616)) (node (lf 30239321546759) (lf 6241755205) (lf 16712130791) (lf 131953610063926))) (node (node (lf 11074183301) (lf 132503030849681) (lf 16711852185) (lf 3522857)) (node (lf 46732801122309) (lf 16845873339) (lf 61029808365607) (lf 3375461)) (node (lf 7010483411371519295630) (lf 8412634141899923931268) (lf 69826438291503) (lf 13087522846)) (node (lf 22542605918217) (lf 7449731143) (lf 1135045110511911098) (lf 125357748158536))) (node (node (lf 22541666164743) (lf 12550856883) (lf 68725987057749) (lf 3473719)) (node (lf 47830433718291) (lf 103915996946589) (lf 62129454243913) (lf 3309935)) (node (lf 6509830169) (lf 127008023109831) (lf 974965) (lf 1925283)) (node (lf 483375) (lf 62127843385361) (lf 8523849841) (lf 125358687682646))) (node (node (lf 86321394720901) (lf 828761849185206420) (lf 69825498701911) (lf 3342663)) (node (lf 100615985488019) (lf 105015642808479) (lf 132506789388489) (lf 9664462864)) (node (lf 55528088969221) (lf 13490512069) (lf 2056403) (lf 116560312827956)) (node (lf 15906250925) (lf 14295916691) (lf 3227907) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 12618104422856248672278) (lf 3244315)) (node (lf 29138736029715) (lf 101717107974297) (lf 55531981545509) (lf 3473751)) (node (lf 87421711769747) (lf 55531042086981) (lf 139104396091597) (lf 100066027552796)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 16577650871) (lf 14362894422))) (node (node (lf 1105927) (lf 132503030800529) (lf 1794139) (lf 3309867)) (node (lf 117108525670547) (lf 16845856923) (lf 108203214782563847118569510) (lf 3539301)) (node (lf 8191210140077751713934) (lf 56630151028807) (lf 132507191861423) (lf 125354929586206)) (node (lf 10920940892388331929608) (lf 14966972615) (lf 139105067049149) (lf 138551887888456))) (node (node (lf 40133852209157) (lf 29140480991253) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 47830433718279) (lf 851282596235411612) (lf 57731139051561) (lf 3391859)) (node (lf 303139) (lf 7896134315035445444742) (lf 974931) (lf 16912769148)) (node (lf 1925293) (lf 132505178579145) (lf 1040497) (lf 138552827412566))) (node (node (lf 96217938927759) (lf 34638307581975) (lf 69825364418639) (lf 3490121)) (node (lf 118208171532423) (lf 516157) (lf 136905372803273) (lf 86871619387416)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 1728691) (lf 126455917625396)) (node (lf 12684992653) (lf 8043744303020015894674) (lf 3350935) (lf 15436071014)))) (node (node (node (lf 4630585349) (lf 8781505959783715618958) (lf 14430134423) (lf 3211559)) (node (lf 15944596496389) (lf 101716973658265) (lf 107598678076773038304034852) (lf 3277149)) (node (lf 51129237069845) (lf 97926681079912863791333380) (lf 139104127590573) (lf 10469769244)) (node (lf 127005875314855) (lf 15906611405) (lf 2056315) (lf 16644595832))) (node (node (lf 4764917767) (lf 3691421747) (lf 14967070931) (lf 3375413)) (node (lf 117110136316053) (lf 4094074925) (lf 9076870068535266394310) (lf 3506535)) (node (lf 2214846489) (lf 56630687948871) (lf 62129856946257) (lf 138549069316126)) (node (lf 101716705222821) (lf 8781650092566125265038) (lf 139104999932092) (lf 125358553464916))) (node (node (lf 40134926082057) (lf 11363716796102272647188) (lf 139103053717709) (lf 3547567)) (node (lf 47832446984199) (lf 4228309023) (lf 128108608659657) (lf 3449251)) (node (lf 1368227) (lf 44535120437257) (lf 811059) (lf 116559507521576)) (node (lf 1417261) (lf 1080978823360118984) (lf 1024097) (lf 876640))) (node (node (lf 7674638247921714299016) (lf 11437512780695877238806) (lf 122609976598687) (lf 3260747)) (node (lf 18143619768329) (lf 565315) (lf 909419) (lf 13087473688)) (node (lf 125906229502117) (lf 1695949) (lf 7852564533) (lf 12080627764)) (node (lf 4228259887) (lf 12544200348022960848916) (lf 3547567) (lf 1032299))))) (node (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 14832804037) (lf 3211543)) (node (lf 10134659219) (lf 101717107859607) (lf 6510321697) (lf 3391829)) (node (lf 10268893333) (lf 1728707) (lf 1925347) (lf 126454038577176)) (node (lf 8412526040113556504708) (lf 1794243) (lf 7986798679) (lf 125356540198966))) (node (node (lf 11074084997) (lf 7583703081) (lf 16711868617) (lf 3424553)) (node (lf 46732801155093) (lf 4228358203) (lf 1062977070777794724) (lf 3440993)) (node (lf 8117414157133615939732) (lf 125907840311429) (lf 1957999) (lf 10470015004)) (node (lf 8486322024707295297670) (lf 6376005711) (lf 16980599003) (lf 116561655005256))) (node (node (lf 13355901063) (lf 12282405043) (lf 53332555817045) (lf 3522869)) (node (lf 7822230220957885309074) (lf 103916399665309) (lf 1908841) (lf 3342701)) (node (lf 6509830173) (lf 113812943986823) (lf 1085498367919390896) (lf 14362632278)) (node (lf 8560118009301034123400) (lf 62127843418185) (lf 69826438225983) (lf 138552693194836))) (node (node (lf 110512261111943) (lf 103915996881045) (lf 1826911) (lf 3211591)) (node (lf 100615985504407) (lf 69823216672815) (lf 136904835915977) (lf 3506559)) (node (lf 55528357437477) (lf 12101532530700077023240) (lf 2023635) (lf 11275321384)) (node (lf 7315365933) (lf 6107586579) (lf 3162371) (lf 1032288)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 52232641372183) (lf 3473689)) (node (lf 7748434236364146507923) (lf 9076626847213796245654) (lf 15504023779) (lf 3359063)) (node (lf 12416393353) (lf 55530505183301) (lf 139104396091621) (lf 10201579544)) (node (lf 56628540153895) (lf 7315497029) (lf 16712130775) (lf 138550679928886))) (node (node (lf 13221666949) (lf 97318390276241) (lf 16711753881) (lf 3162411)) (node (lf 83417800140907063963435012) (lf 12819325083) (lf 108203214782563847118798918) (lf 3391845)) (node (lf 8191075032088930599054) (lf 8412670172895966150788) (lf 110621361578709332567638062) (lf 109961766567966)) (node (lf 57727112224777) (lf 7449862223) (lf 2072701) (lf 13422649416))) (node (node (lf 40133852209159) (lf 12282388627) (lf 53332555767837) (lf 3506487)) (node (lf 30238650343447) (lf 139100905971885) (lf 57731273269289) (lf 3342703)) (node (lf 6509830161) (lf 118211393151111) (lf 958547) (lf 16107462768)) (node (lf 10994736881380318609442) (lf 101553901283135817486237712) (lf 8523849825) (lf 15772336214))) (node (node (lf 95118293082253) (lf 846776247694688404) (lf 53332690001951) (lf 3375433)) (node (lf 118208171532435) (lf 105015844192430) (lf 132506789388457) (lf 138548129792016)) (node (lf 55528894341157) (lf 14027399367) (lf 2056371) (lf 117659824472116)) (node (lf 12684992677) (lf 14698602707) (lf 3252619) (lf 15301853284)))) (node (node (node (lf 873787397950718084) (lf 12819226767) (lf 12618104419007622332438) (lf 3490077)) (node (lf 46730922074131) (lf 136901614297269) (lf 107598678076773038304280644) (lf 3490135)) (node (lf 102815008792731) (lf 46734412128261) (lf 139104396091565) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 2039929) (lf 786499))) (node (node (lf 1543577607) (lf 797232803100295312) (lf 6376104027) (lf 3326251)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 128108608413863) (lf 3359079)) (node (lf 1318945) (lf 56630687899719) (lf 131407143362735) (lf 126454441230366)) (node (lf 10920940892388331913224) (lf 16040714439) (lf 139104127525053) (lf 13422805064))) (node (node (lf 22541666230281) (lf 11363464594523139899412) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 47832447000599) (lf 1564735) (lf 62129453998121) (lf 3506547)) (node (lf 319523) (lf 8486430125394151096454) (lf 974899) (lf 1032227)) (node (lf 1532079) (lf 114912724066449) (lf 1040481) (lf 14362329174))) (node (node (lf 113810124972175) (lf 11437260579116744491030) (lf 69825364418591) (lf 3539273)) (node (lf 118209782210711) (lf 516145) (lf 136905372803241) (lf 10939990040)) (node (lf 125905692598437) (lf 647245) (lf 1126035161941164210) (lf 131953475846196)) (node (lf 15906349229) (lf 1744981) (lf 3416479) (lf 16107044971)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 14967038103) (lf 3227943)) (node (lf 29139004497941) (lf 136901614280873) (lf 130307497435301) (lf 3342685)) (node (lf 85835946946058649289785356) (lf 125907840344261) (lf 139104127393965) (lf 10469859356)) (node (lf 127005875364007) (lf 15906480269) (lf 8389615707) (lf 16912449603))) (node (node (lf 4765048839) (lf 3959857203) (lf 14967070875) (lf 3391797)) (node (lf 99516339626117) (lf 4094074909) (lf 9076870068535266394278) (lf 3539303)) (node (lf 53328528793625) (lf 56630687883271) (lf 62129856946225) (lf 10604232734)) (node (lf 128105521160357) (lf 1712209) (lf 139104060407996) (lf 126458065109076))) (node (node (lf 79790579942186610048679940) (lf 11363716799950764670996) (lf 139103053717661) (lf 3178821)) (node (lf 84022336846697872777953286) (lf 8523341879) (lf 128108608659625) (lf 3187075)) (node (lf 1466531) (lf 57729259970569) (lf 679987) (lf 117659019165736)) (node (lf 4094042157) (lf 5839167571) (lf 991345) (lf 1925216))) (node (node (lf 7674638256168252850316) (lf 11437512784544503480342) (lf 122610177982670) (lf 3293515)) (node (lf 1261025489527685140) (lf 581699) (lf 876643) (lf 109961363914776)) (node (lf 125906229436549) (lf 1679555) (lf 7852433461) (lf 109963377180726)) (node (lf 7449485359) (lf 12544308438262509879316) (lf 3383707) (lf 1925246))))) (node (node (node (node (node (lf 1335429) (lf 16644030584) (lf 1335429) (lf 1335429)) (lf 91277957943850287122137102) (lf 14832803989) (lf 3375385)) (node (lf 14161191059) (lf 7010591510958326464662) (lf 12986944728738600452128) (lf 3473749)) (node (lf 12416393367) (lf 1859779) (lf 2056427) (lf 15771828248)) (node (lf 1368103) (lf 1053962173398220994) (lf 7986798647) (lf 126456051843126))) (node (node (lf 13221568645) (lf 91882494582086001678942224) (lf 16711868569) (lf 3457321)) (node (lf 46731190509573) (lf 12819341499) (lf 1892455) (lf 3473761)) (node (lf 8117414157133615939724) (lf 125908377182341) (lf 62129856897071) (lf 10940039198)) (node (lf 1384489) (lf 7449747535) (lf 16980598971) (lf 117661166649416))) (node (node (lf 13356032135) (lf 12550840499) (lf 51133398294557) (lf 3359031)) (node (lf 1237015) (lf 139100906021045) (lf 57731273498697) (lf 3211631)) (node (lf 2214797329) (lf 127008023060679) (lf 1085498367650955440) (lf 786467)) (node (lf 8560118009301034107016) (lf 44535388905489) (lf 115457101795695841518534718) (lf 14228111444))) (node (node (lf 92919001325701) (lf 846777897163571364) (lf 53332690034775) (lf 3227975)) (node (lf 100615582834823) (lf 69823216672799) (lf 136904835915945) (lf 3342721)) (node (lf 29139809902597) (lf 12101532530700077006856) (lf 2023603) (lf 100067638165556)) (node (lf 11879686309) (lf 14430150867) (lf 3187075) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 12618104422856248672326) (lf 3490073)) (node (lf 1220629) (lf 9076653869361651826838) (lf 8634112179769926238370) (lf 3408215)) (node (lf 6789122479188201341064) (lf 55531042054213) (lf 132507057823949) (lf 86871887822876)) (node (lf 56628540203047) (lf 7315628109) (lf 16712130743) (lf 12214845494))) (node (node (lf 13221798021) (lf 132503030833321) (lf 117661972889752) (lf 3195179)) (node (lf 99516071190675) (lf 16845889723) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 8191210140627843104918) (lf 1630279) (lf 132507192058063) (lf 117658348077086)) (node (lf 10920940892388331929636) (lf 14027448519) (lf 139105067180253) (lf 131954818023496))) (node (node (lf 40134925950983) (lf 6863008549520194945170) (lf 51132995575837) (lf 3522871)) (node (lf 47830836387863) (lf 139100905971869) (lf 62129454227529) (lf 3482023)) (node (lf 88521357631641) (lf 127007486173319) (lf 958515) (lf 16644333688)) (node (lf 1433773) (lf 132505178595529) (lf 1040509) (lf 131955757547606))) (node (node (lf 112710479126669) (lf 846777897163456660) (lf 69825498701855) (lf 3408201)) (node (lf 118209782145171) (lf 105015844126878) (lf 136904835899593) (lf 9664708624)) (node (lf 55528894275589) (lf 13490512009) (lf 1859795) (lf 12080382004)) (node (lf 11611185293) (lf 14430134419) (lf 3293443) (lf 15435915366)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 12618104422856248573974) (lf 3440927)) (node (lf 46731190509587) (lf 136901614297257) (lf 107598678076773038304280612) (lf 3539287)) (node (lf 120407194837147) (lf 55531042021381) (lf 132507057627309) (lf 109961632350236)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 16712130745) (lf 1597536))) (node (node (lf 4764803079) (lf 1080961229026328744) (lf 14967087323) (lf 3457327)) (node (lf 99516339658901) (lf 1548349) (lf 127008828350631) (lf 3408231)) (node (lf 18144022470681) (lf 47833655336967) (lf 1080995317913600174) (lf 10604077086)) (node (lf 101716168335525) (lf 13893165199) (lf 139105000063196) (lf 117661971955796))) (node (node (lf 40133852274697) (lf 11363716799950764785700) (lf 139103053766869) (lf 3440961)) (node (lf 47832446984211) (lf 4228341815) (lf 132506789404901) (lf 3539315)) (node (lf 811043) (lf 1646665) (lf 1007715) (lf 1335422)) (node (lf 1925295) (lf 132505178579089) (lf 1024121) (lf 15301640288))) (node (node (lf 97317584773261) (lf 11437512784544503578662) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 118209782145159) (lf 499745) (lf 136904835670185) (lf 98966247473176)) (node (lf 99517145063557) (lf 876623) (lf 8389566517) (lf 136351522422836)) (node (lf 1433647) (lf 51132995510293) (lf 3482023) (lf 16912449643)))) (node (node (node (lf 4630683653) (lf 3288719401) (lf 9076798001593970114710) (lf 3309863)) (node (lf 46731190542357) (lf 136901614280857) (lf 1062977070778040516) (lf 3318163)) (node (lf 121506572230797) (lf 125908377215173) (lf 8855504637150434525356) (lf 15771861020)) (node (lf 127005875298439) (lf 8707854109071898083468) (lf 8389615675) (lf 16913031292))) (node (node (lf 11208302727) (lf 3557187603) (lf 14698569883) (lf 3424565)) (node (lf 117108525670533) (lf 8389107765) (lf 8781695141208057757862) (lf 3178861)) (node (lf 6509830175) (lf 98531217785703672605851654) (lf 132507192107217) (lf 12215148598)) (node (lf 8560118009301034123428) (lf 53331750412361) (lf 8523735135) (lf 15772319828))) (node (node (lf 79791760605864921497911300) (lf 101716973740197) (lf 139103053652125) (lf 3227973)) (node (lf 87421443301523) (lf 8523341871) (lf 136905372803303) (lf 3219847)) (node (lf 1859747) (lf 12101532530700077023300) (lf 111830139851395718072385586) (lf 11275075624)) (node (lf 3288702989) (lf 6107603027) (lf 991329) (lf 16107044960))) (node (node (lf 7674638256168252850312) (lf 93696104730988573316399126) (lf 53332690051105) (lf 3342667)) (node (lf 1261021641035644936) (lf 680003) (lf 1007723) (lf 116558433779736)) (node (lf 6641602578041397330052) (lf 1794253) (lf 8523800679) (lf 116560447045686)) (node (lf 3154436111) (lf 12544308434414017740820) (lf 3178761) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a405c335081d 0xa3a406c33b08d2 0xa2a143c2870ace 0x5dc137428f848a) (w 0xf74209480f817a 0x204e37086ac9023 0x104620b85530821 0x40430385fd0d1a)) (q (w 0x104240ac46d082f 0x29412c481788da 0x206e11d857d1033 0x19b440ec6e30d19) (w 0x12c42ad827a903f 0x17dc2fc86b90c9a 0x63420886930d2a 0x20862c48335099a))) (q (q (w 0x181c411c6e30c8d 0x8ec07e8279104b 0x1440004827814a 0x62413b48298096) (w 0x18c40b881cd05ca 0x17ac2f385ed0c32 0x5c62c180010bca 0x181a30cc0d501f9)) (q (w 0x1574209482b903a 0xf741fe482d8aaa 0xaf404e8258905f 0x205a418c55d0a9a) (w 0x14343dd4817819e 0x16da3ddc7c10f8a 0x122c25648338ac2 0x1da4214876a906b)))) (q (q (q (w 0x10b43d447778eee 0x1c0c41cc7e1106f 0x1a3437186829077 0x19563708654907b) (w 0x1b462fe86d10abd 0x1a4a31fc6db0c7d 0x1a1241fc6b90d9e 0x195431e48418dc2)) (q (w 0x210e12a865585f2 0x97206ec60501b9 0xbe42a786570c7e 0x5cc0ec46059086) (w 0x210e2b382688c7f 0x7fe10181ff04ed 0x9da101c14f0259 0x8ec12d48458c8e))) (q (q (w 0x9742a78254908f 0x97628685bc84ab 0x1852424c56d0b71 0x1a7c33e46158bf2) (w 0x212e0e683790c66 0x52426c24904d1 0x1534200484f816a 0xadc2dd43fb87f6)) (q (w 0x7342f9863490a3 0x214e2ad84988c6b 0x76242ac2cf0b75 0x1b8431e485783ce) (w 0x1d3c3cd801490b3 0x117c28985bc8f37 0x2176354864290b7 0x218612d885f8d12))))) (q (q (q (q (w 0x15f411d886387fe 0x1abc367868690cb 0x21a624c83ff10cf 0x1c32435c2cf04d1) (w 0x1aa4344486d8baa 0x21c62be886290df 0x1cc2439c29d0b31 0x56c0e14875829e)) (q (w 0x14242de487782b2 0x21ee37186b490f3 0xe1a43ec4430b75 0x174c3ff487f88b2) (w 0x15741ff4881900e 0x18ce31981cc9107 0x1c9e393872b0029 0x57439f85930519))) (q (q (w 0x914435472b82b6 0xd2c1a187a690d7 0x160c16e827c910b 0x213e061884e910f) (w 0x1dae37f829f0ed5 0x222637b82950df1 0x222414c829f0ecd 0x222616e82768ecf)) (q (w 0x195a445c5db0f89 0x11f2312c6250db6 0x4c409583b3087a 0x10f618f84a28257) (w 0x96232bc5a90ae9 0x4fc379488d8aba 0x223e36c85ea8de7 0x1482448c0010c62)))) (q (q (q (w 0x224e24f84a303e2 0x96a44ac2cd03b1 0x1a3431e840f0aba 0x188431185fd0bea) (w 0x225e2bd8169035e 0x19e244ac2c71129 0x223e1bc8001111e 0x9aa31fc63f04d5)) (q (w 0x11ac2074899848a 0x19ba44ec5811137 0xd7c44fc6850dc2 0x45c22c84409143) (w 0x229612381d89147 0x1282453c519093d 0x8ec13b48a98a32 0x762456c5831157))) (q (q (w 0x21fa457c2c905a2 0xab4176487f88be 0x17c2156c131025a 0x92404642ed8be6) (w 0x17ce2ac84948be3 0x17d434286ad07f2 0x762458c66f0d5b 0x9ac13482e903da)) (q (w 0x15d2459c245051e 0x1aa434a48b58496 0x213245cc64d116f 0x5a40d7484d8162) (w 0x76245ec4d11177 0x2f443548bf8496 0x22b616e88ac9183 0x10ec461c5a50ae9)))))) (q (q (q (q (q (w 0x2a41fe443b88fa 0x76223ec57d089a 0x16942d383870a3a 0x21fc45785bd0b76) (w 0x5a4269849890ff 0xf742c4840e918b 0xebc28b8386918f 0x145e18185470a86)) (q (w 0x23262a381eb0a81 0x10a41b685470f81 0x8240dc81a09197 0x18a411281b2919b) (w 0xf241b286730bf2 0x234602d88cf89aa 0x1044469c8b904f5 0x11ac46ac0d50476))) (q (q (w 0x33c40a48d78b02 0x1d64394805b102b 0x236635486728e53 0x17ec30848db8c52) (w 0x237618783f88c23 0x2388c09f0e21 0x211246fc5ed0bd6 0x227c1b048458bfa)) (q (w 0x1824081436187f6 0x96c2ae83fc91c3 0x1502471c63d0d0a 0x23443f448e5877a) (w 0x134c1b148e78ec2 0xbc1c8832891d3 0x23b61f6865691d7 0x1dc2474c05b11d1)))) (q (q (q (w 0x1df23b4c769061e 0xa2a477c785061e 0xa2e0ad819d117e 0x18aa45fc24504cd) (w 0x19d40d9862b8bf6 0x193e2fd864e91e3 0x203c479c2490029 0x6640ec48f584d2)) (q (w 0x49e08a812691ef 0x1912423c0a5108d 0x22440e645fb8bf6 0x22460bd88be8c8b) (w 0x238a44cc2951131 0xc2425148f9814a 0x23e41fd88fb82c2 0x100247cc0a50d0a))) (q (q (w 0x133c1e4830f1142 0x10063da88030fda 0x9da47ec6310399 0x19e41bc48ff8ab6) (w 0xb2c16281d88cf3 0x23d614e88f51203 0x9bc134817711e5 0x15b4155863e91e7)) (q (w 0x133c1af463f8a0e 0x169c45a4903861e 0x8240dc81d90342 0x24160ad85471192) (w 0xb3c42a856d04d9 0x2940b0877b120f 0x18a408181b1011e 0x19cc2fb85f90c1a))))) (q (q (q (q (w 0x16c26983630ce2 0x21fc0a581990eca 0x1ff43f68725061e 0x56c19783031012) (w 0x17de2268443030e 0x1ed208bc1170881 0x11061a583470bee 0x154c2ae82f504ed)) (q (w 0x1a1431483f90366 0x17f42fa85f90c8e 0xd8c336866f0ce6 0x1d943c7805b09a6) (w 0x15e40c38199033a 0xaf440d45f7861e 0x66c439878f0ef6 0xd84321805b0eca))) (q (q (w 0x241434483bd0bf2 0x1c9404f840107f6 0x15e418785f710fe 0x16643fe87ed0832) (w 0x56c2c5832f0606 0x12dc25c84b5008e 0x1104404834b068e 0x200a1b0c3470f6a)) (q (w 0x128428684018bc2 0x6de2c58599036e 0x128428688d11005 0x1822220c187065e) (w 0x127a2fbc63d0dc2 0x200c482850d11d6 0x6dc3b2844111a2 0x1ed42cc84190ffa)))) (q (q (q (w 0xcbc18183611012 0x12d402381870b16 0xd1c1fa84b70972 0xd86409866e836f) (w 0x21b42ed85d5036d 0x110611288bc836f 0x18f4342888304b5 0x204c31146298afa)) (q (w 0xae01582688cdb 0x96a45ec1ed04d1 0x2222475c57d014a 0x1b3c33848898b06) (w 0x1c42484c60d0ce3 0x227c1ff4711814a 0x243614a88be9217 0x1282487c295051d))) (q (q (w 0x33413e49118a36 0x7a42de49138b06 0x11c48283930a2e 0x162c2cc43938a3a) (w 0x147641281008a2f 0x248ac8410c11 0x1d8a48bc5e70bca 0x1a141fe491991a2)) (q (w 0x1fac30485790bea 0x11340a184a30206 0x2404217872306d6 0x67444c890d011e) (w 0x21b425b84b502b6 0x1f4c1ee87f907ea 0x52c080491b836e 0x105434685fd0c0e))))))) (q (q (q (q (q (q (w 0x1e3448ec58901aa 0xf74436832f1236 0x128a48dc1b70fa6 0x7340b287eb06d6) (w 0x20a42f585ed0c62 0x193413d82410486 0x7dc20a86950bf2 0x1e340d0858901aa)) (q (w 0x11c0c3815b065e 0xf743ce87510fee 0x1d8c02d87b302c2 0x248614a8598923f) (w 0x12dc25a858b123e 0x162c0b0891b10e6 0x6dc3e9886d096a 0x224c26887ea9237))) (q (q (w 0xda41ea81af1002 0x73403f822107b2 0x17b4391863102a2 0x1ecc37685eb013e) (w 0x84410480fd0e76 0xb6c02d80551052 0x1d8c0d0814b05b2 0x9041218517053a)) (q (w 0x1884326827d04f6 0x1a542fe85f90c0e 0x162406a84150d1a 0x61c0ad832f0f1a) (w 0x1fdc25b84b5008e 0xf743ce87510ff2 0x162c49042118092 0x84448e4369896a)))) (q (q (q (w 0xcbc48d83690f1a 0x6dc3e983dd10da 0x105440e863a8423 0xf742c480d5108e) (w 0x1b3c31343698afa 0x20222f5c60d07ab 0x20222f6c32f1136 0xe7409345f98b02)) (q (w 0x23242a081d90a46 0x1244220880107b2 0x17942f3865d0636 0x1ecc376873b02a2) (w 0x33c15b87230002 0x16c02580550196 0x11f422184490036 0x18a408180fd04aa))) (q (q (w 0x188431d868311c6 0x1a3c2fe85f50c0e 0x52c2fc85ed0d1a 0x1e340cd819d0ec6) (w 0x61c0ad832f06d2 0x1d443fc84b9096a 0x2942be83dd0f3a 0x23542358808824f)) (q (w 0x1d8c0cd878d0b12 0xdac25187eb02d2 0x12d40c3832f085e 0x1f4c1fa886d096e) (w 0x5841088779036e 0x1864415841486d3 0xe761ee858901aa 0x8443bc8369024d))))) (q (q (q (q (w 0x49e43681b70fa6 0x2022108c8d30829 0x17ec47543698baa 0xff448a80fc8883) (w 0x179648a83fc8a47 0x6822f3c09f0a45 0x4022f6c15b11ea 0x176c09345f981a2)) (q (w 0x4f609e8814824f 0x23e447181690f95 0x182a313c0a50afa 0x152c2f2460b8db6) (w 0x152e1ee841501fa 0x1e2a2f2c15b1199 0x17942a387cf01aa 0x21b425c80470bc2))) (q (q (w 0x162c217836d0b32 0x18a61fa81b7096a 0x200c318c3dd1139 0x1bb619785e10f9e) (w 0x17543ea88170e79 0x3140188077025e 0x60421f83f1002a 0x143443f8905070e)) (q (w 0x150411a85010a26 0x10ec37685471192 0x67414a82830502 0xc0c06386290336) (w 0x12e4023815b065e 0xdbc1b68599096e 0x49c217834306d6 0xfd40db84b50b16)))) (q (q (q (w 0x189a018c68d10da 0x3f422686090dc2 0x21fc3b687110e32 0x66c0ce82950eba) (w 0x1f342c5859902b6 0x1dc443878080ef 0x61c19783030c62 0x1de0a584b7096a)) (q (w 0x31613e855504e9 0x1c44392844d0a95 0x1ff40ce829510fe 0xf7420a85890f1e) (w 0x1a3401880770faa 0x56c19783030c8e 0x49c21783430b32 0xfd40db84b50b16))) (q (q (w 0x1c92018c86d0296 0x1dec1ee887f08fa 0x67414a87d50ffa 0x17843c5407782b6) (w 0x1dc2f285470303 0xc0c2ea858b0b32 0xd0c1b684b9008e 0x6dc25a8127085e)) (q (w 0xc42fe868307ea 0x1de2ea84008063 0x9c42f281278a8e 0x166425c80470062) (w 0x12d42c5842f06da 0xd4a018c3f5036e 0xc0c3db81b78852 0x1d7446887ce84eb)))))) (q (q (q (q (q (w 0xebc1a588850a8e 0x17543e3427d865e 0x9d41b7c42106db 0x12e4023818704fa) (w 0x10ee43684b50062 0x200a2a5c5e11195 0xebc09345558baa 0x10ec205854b06a6)) (q (w 0x11c18182090332 0x49e25a80310972 0x22bc15481f505a5 0x15d420185bb0b6e) (w 0xebc2a385548553 0xc418188cb06a6 0x12e425a80470816 0x40c2fb825a8877))) (q (q (w 0x189e02981028a97 0x1c8221dc5e10875 0x134c22e8897013a 0x239c2c0846b0b7a) (w 0x7a40f3891103d6 0x8dc3d788030eea 0x27444b41eb843a 0x1c3c2c0846b09a6)) (q (w 0x16c40a873d0e66 0x27430246298e52 0x1c5c17081690c63 0x1ddc3da872d0f56) (w 0x4cc15b88af0c52 0x15ac20182a90b76 0x7ac2a089050a1a 0xa0c1408285030e)))) (q (q (q (w 0x52c10e815b0342 0x18a62ea876483d7 0xedc1d783b303d6 0xc0c21783530706) (w 0x7ae023840b065e 0x16540f5842906d9 0xa54018886d096e 0x11c0ad81270342)) (q (w 0x162c25c84b50b32 0xd4a0f5c5e10876 0x14e42a388cb075e 0x11ac401443b8606) (w 0x1e2c3ba858911aa 0x1784205843b065e 0x7ac0cd829d0372 0x21b425c8047030e))) (q (q (w 0x12d42c585990062 0xd1c21487b683d7 0xdbc21d87ce8ddb 0x12e402381b90bc2) (w 0x12d42c585990062 0xe4c0ec41b983d6 0x1f042d285a7070e 0xd2c20c88d10aea)) (q (w 0x1efc3ad842f0f4a 0x12d40c3832f0606 0x68414084b70972 0x18c21c9c04702b6) (w 0x5a4397871905c2 0x1f2c09982b7115e 0x100c28682a90b76 0x1f3c48285410ad6))))) (q (q (q (q (w 0xecc13e88d1043a 0x1f540a583b7075e 0x9d43e6876d0f4e 0xa041c984210eba) (w 0x68414a82850506 0x49c0f586ed0372 0x11c0c3815b065e 0xc443684b70972)) (q (w 0x49e25a858b0b32 0x92420480270029 0x7a413581c70ae6 0x9e42788f302e6) (w 0x15d40bb83eb0029 0x9c452884f04d6 0xe041c185ed08c6 0x1084214835306f6))) (q (q (w 0x66414e88f30c7e 0x12dc25a858b0336 0xc0c0ad8047109e 0x4ce19384a2804f) (w 0x176c21d85e11001 0x49c01884b9096a 0x66e2108209008e 0x9c0cd89210341)) (q (w 0x12d4023815b0b16 0x49c018888b024e 0x66e0508102804f 0x6e60b484d30361) (w 0x7ae2fe864704f5 0xc609380311115 0x9d63e988d70f19 0x9f6307885d04b1)))) (q (q (q (w 0x2272140c9090201 0x17d4346863d1062 0xaa630386090bfa 0x9361f5824d0ae9) (w 0x20221c1c2971231 0x40a13ac18704ea 0x544391809d0552 0x205411a873b0262)) (q (w 0x52c40485471192 0xe0c3b1880100b6 0xa5c0ce8283050a 0x1de43e987b304ea) (w 0xd2c1a185db0b32 0x61c1d983af076e 0x12e425a832f0b16 0x9e013812710da))) (q (q (w 0x49e1818421036d 0x9e0238031004e 0xc635486b10935 0x145a02cc059119d) (w 0x6de0138299096a 0x191c11ac6e30c41 0xaa6213802684eb 0x1fc40180590ddd)) (q (w 0x42c08687650a8e 0x166415085e50f6a 0xd4c1d783b70baa 0xcbc2c581870552) (w 0x12e425a80470606 0x9c21681b7004e 0x1662c48210804f 0x42e24b886707f9)))))))) (q (q (q (q (q (q (q (w 0x43615982b10ae9 0x162413f88b90829 0x84601387e4836f 0x9fe25183990941) (w 0xc3c0d988db06c5 0x154424a42a980b6 0xe0e37186aa8563 0xe4e12d855b092d)) (q (w 0xb74066851d1225 0x6cc2f581028767 0x10ba20cc05b09aa 0x6ca21dc34b0686) (w 0x171a231c4d500b6 0x12b225ac4ad0aae 0x1c4a25bc4150ab2 0x137c2cc451d813e))) (q (q (w 0x74417745518b16 0x12342604557839e 0xd9a2f6c58b09b2 0xac48645f5913e) (w 0x20f41fe402b848a 0x1aa435d45fd9022 0x18f62bc83fe8c63 0x1ada318c6310ce5)) (q (w 0x11c146463f8dc2 0xed429b4047808a 0xd861b083628c8f 0x12f2339c81f06c5) (w 0x20f420a46ed891a 0xf742c28335105e 0x1aa435d84b08e1f 0x10540db86950ab6)))) (q (q (q (w 0x219c24a41b78b0a 0x1aee28485b88d2b 0x1a1235cc6cf0d71 0x8d435a463f8c7e) (w 0xc60188688846b 0x86a342c6cf0d5d 0x15b4134421b80e6 0xffc221808f0b76)) (q (w 0x1aec24d468987f2 0x9bc13481610ada 0x1ad608a82b48d5f 0x1eba35dc50d0b71) (w 0x1a32389c7cf066a 0xc3c20a84990706 0x215a1c1c48b066a 0x15c413347178416))) (q (q (w 0xbb617680008e33 0x9aa390c2a705dd 0x46c094472982fa 0x1a0c30b83ff07f2) (w 0x1a3434886e30db6 0x15e41ee830f0826 0xa3c107828c8237 0x122c2574129848a)) (q (w 0x1a362c8828e8c2f 0x1a4614781290e41 0xd8a36dc8bd04d5 0x196c32c46e39216) (w 0xcd424584b08cb3 0x8de0f382368cb7 0x9a409488b30d21 0x161432d4721848a))))) (q (q (q (q (w 0xfc02180788cb7 0x1cee2e7870c8087 0x1d46287831d093d 0xfe22fec3dd0bf9) (w 0x177440140318062 0x1774400475b8ba2 0x57412745dd8bae 0x16ae28385aa849f)) (q (w 0x123a1aac30306a9 0xc0c1a9448f860e 0xc1618283f286a7 0xca2196c3010659) (w 0xc0419543298602 0x6860ad81a08657 0x68a0d2c15b0349 0x140c29b41a382b6))) (q (q (w 0x147e280851e87e7 0x60a280c5010a41 0x5640bf418382b2 0x6160ac818482ff) (w 0x2482290c58f121d 0x56438b45378b1e 0x191e28186468e2f 0x64a285c4f90a15)) (q (w 0x5540cb419382aa 0x6560aa8194832f 0xd0218dc2fb0635 0xbf419f434185fa) (w 0x14b627d852c867f 0x211a18cc2fb0631 0xa54015475d8afa 0x196e263865a8057)))) (q (q (q (w 0x20323b1c5851015 0x15ec462476d8b0a 0xa2e2c8828a8eeb 0xaa21d9c13b0765) (w 0x15fc25a42a989a6 0x1dde09488b2896b 0x5c21c1c5850705 0x17bc000417182a6)) (q (w 0x62f480008bdf 0x7322f4c62d0399 0x18dc10341cd8c5e 0x18b633b8378840f) (w 0xde2317c67b06f1 0x19fc1bc46378cfa 0x19de369855e86f3 0x157a33dc6d70abd))) (q (q (w 0x1b8433b455f8daa 0x81e36782068cef 0x17a2307c6a90c1d 0x1b7431645e98dba) (w 0x19f636f86c08c5b 0x732000c6df0001 0x1b6430e41cd8dbe 0x197e36c865e8c3b)) (q (w 0x1982333c6d90ccd 0x1b2431746618d92 0x198e34f86628c5f 0x17ba334c69f0cd1) (w 0x1a7c31b45ef8d3e 0x180632986008c6f 0x52180c3010029 0xc1c00a43038606)))))) (q (q (q (q (q (w 0xdf61be8014860f 0x521c2c3850029 0x1e7c00a46538f22 0x1a7e3d180148cff) (w 0x52354c7990029 0x1bec00a46c18f26 0x563cb80148d93 0xe1a009c013070d)) (q (w 0x241c346cf8e82 0x3e00783868013 0x123a1c3c74b0d9d 0x57c183448f82be) (w 0x194e3a18652860f 0x1a7a33fc7530cfd 0x1d34354469f8eae 0x1b063a286c08d53))) (q (q (w 0x52364c6f50d91 0xa2c14340158e92 0xa2e2638382850f 0x95a1c1c1690725) (w 0x19121c9c16910a6 0x59c367c23f047a 0xe4a369c25504b2 0xe4e2bd88591026)) (q (w 0x1b5616d80d904f1 0x9e236bc5910981 0xe3442546d98c9e 0x125c24c84f903c2) (w 0x1fb418787b48dbb 0x5de0bb826a8dbf 0x1b863208685092d 0xc6237dc3090811)))) (q (q (q (w 0xf7c447465d8cba 0x27c1fd474187c2 0x1d1648a83fa8e87 0x113404f874b8206) (w 0x210444182588ef3 0x32446f479190b2 0x1e5e0c686168f27 0x1e6608082730365)) (q (w 0x9dc0b582410c89 0xfb4451479f8362 0x2323d1c5a508f2 0x44c12483ef01da) (w 0x11141bc40ed8162 0x18ac30887988f4f 0x11fe23f83fc8f33 0x28c04a80d105d9))) (q (q (w 0x9e23d5c1030202 0x1ece06487af8486 0x21e23dfc44507f1 0x169c2dd47cb8886) (w 0x1f3e0f381828f9b 0xd9a3e9c0910bdd 0x1a7a3f5c05b061e 0x1fde3fe8009001e)) (q (w 0x2006038806d00f1 0xfe23c9c0d10f25 0x142a405c2ff05f6 0x203627c862d0d7e) (w 0x784285481583c2 0x86e175821a902f 0x207e17e82fb11d1 0x2252414c4fd092d))))) (q (q (q (q (w 0x140e0ad85030426 0x5560aa81530361 0x185a01dc03b0961 0x40a417c1fd03f2) (w 0xea028c0510146 0xe2440b403b8072 0x20c624584948713 0x20f61c5838f0935)) (q (w 0x1a6c04a809108a9 0x24633c862f11be 0x1156136856d0b75 0x126a1c7c38f0929) (w 0x14242db4847902e 0x214e02d8364909f 0xc02414c4f91051 0x12c2fc4857805e))) (q (q (w 0x7600e81b08bf3 0x6d242ec3d50365 0x215a43fc1030bd6 0x13f424a485782b2) (w 0x47c03e488589f2 0x3c23d83d1025a 0xeea038c0f300e2 0x1d41e8852f0696)) (q (w 0x884319411f88f6 0x67425e412d843e 0x15bc25d43bb8a62 0x17544034887883e) (w 0x1e5a447c5df1117 0x19b40d848978b0e 0x226e245818d0932 0x13243cb83ab0961)))) (q (q (q (w 0xeae0c685870916 0x130425d821303b1 0x16ec28a85690b4e 0x17543da47978b7a) (w 0x16e2451c05b113f 0x20943d948a58b4e 0xb3c0c188be9167 0xac0c148b99182)) (q (w 0x130a015c295117e 0xbd40d948bd8a62 0x2022460c60d07aa 0xef42a285d50b62) (w 0xac24787eb0aea 0x75c10982090ce2 0x4040d1860d039e 0xa2406380f70836))) (q (q (w 0x163426981a7051e 0xa542ed853709be 0x142435640f7848a 0x1fac1de84830a8a) (w 0x82c304860d0ce2 0x31c1778101042e 0x155c0158691054e 0xdbc2bc830f01ee)) (q (w 0xa542c681a709a6 0x75e2ea87ec81ef 0x17ac0d840f781ee 0x22fc04781610206) (w 0x1c8c3fc89010eee 0x91414681870252 0x225428a85b885df 0x22e438f441b83b2))))))) (q (q (q (q (q (q (w 0x107c2b5841b03a6 0x14dc26f81a3008e 0xc3c3bc85db05de 0xa54146812909a6) (w 0xdb429082e9048a 0x163407a81a70842 0x3dc07a872b03ae 0x17543c740f7852a)) (q (w 0x228c44f80f703a7 0x155c01540f7911e 0x69c20e85210d22 0x216a015c2950b1a) (w 0x1c943fe87f71202 0x137c0d1800b0baa 0x176c3bc82ef0a6e 0x4a40d384d3061e))) (q (q (w 0x75c1228295051a 0x3d423c847b0e56 0xdbc14a858d0056 0x3c42b402b913e) (w 0x3dc01581d281eb 0x1af2015c8a3111e 0x209406240f78c9e 0x22cc08042ef8202)) (q (w 0x223a20dc79311be 0x110c3a5441d86de 0x18dc1ef87be8aaf 0x1fac09683bf0786) (w 0x21041ea86710366 0x134c2bc86090c1a 0xefc3f54637861e 0x1e6444d86750682)))) (q (q (q (w 0x23f417a81650552 0x1443d587930cd6 0x18de31b81010bf2 0xb5c18784d30af2) (w 0xbd43cc469185b2 0x1a4217ac8850d66 0xb7417a87550f42 0xbd618784d30af2)) (q (w 0x19c424a83890fd5 0x9dc324864b1026 0x106c36188fd0482 0x122c2c3889b02d6) (w 0x34418784d30af2 0x2114310438985de 0x23f40d982410d23 0x5ac20d81650712))) (q (q (w 0x15e418784d31136 0x9062c382ef01a2 0xb0c0d9862505f1 0x194412081cb043e) (w 0x226c0b581650836 0xc3c26985790b0e 0x221a0e5c2ef01a2 0x216c3fb843b0a5e)) (q (w 0x1e8c16780ed09be 0x2024392873d0fe6 0x94407c85db0396 0x1de41fa85390b1a) (w 0xbbc06680c7061e 0x1e72120c2f50baa 0x584221844b120e 0x40c0d8880b011e))))) (q (q (q (q (w 0x19bc308862b1082 0x15e440f87150cea 0xb0e187877909a6 0x19ac1a085870c2d) (w 0x21ec46c87ab06c6 0x1acc35586b10c22 0x9041bb84fb110a 0x34418784d30af2)) (q (w 0x90616182f505de 0x55c0aa866d0931 0x5940da415382a6 0x199433481cd025a) (w 0x1fac1b183bf0682 0x40430683d50ce2 0xc3c0a982d704e6 0x6240c6857909a6))) (q (q (w 0x4c3fb41558316 0x21541a585a502af 0x216c3fe87570f2e 0x1ff40ab4189859e) (w 0x14bc1a584c282af 0x216c0c4845902ae 0x1c943f982cf09be 0x16342ed85d51012)) (q (w 0x9040c3818d0ef2 0x227c269830f02a6 0x33417741898af2 0x223c0c481d6839b) (w 0x62601588a3083a 0x205c22288b111d1 0x19ac36283790682 0x906269830f0af2)))) (q (q (q (w 0x18da0e6c2db0399 0x134c0a982d705b2 0x1e7a139c579061e 0x6cc11088170562) (w 0x19bc327862b1026 0xdd41df87eb0cea 0x15e418784d302a6 0xf0c35384868563)) (q (w 0x23a412086710892 0x19ac18783410552 0x1fac10f88f08483 0x1b1412083bf0562) (w 0xbbc06880c909a6 0x5ac1ea81b08483 0x9043d582ed0c1a 0x72c17780c901a2))) (q (q (w 0x54c3bc85db04e6 0x72e2bc830f09a6 0x11520d4c1a9108d 0x6d417c8161056e) (w 0x1a9c24384430352 0x19c432c862b1026 0xefc3f586750cde 0xc3c2bc85db06ea)) (q (w 0xf0c24341a989a6 0x1d043df42418892 0x2104353824106f2 0xd04474866f0ce2) (w 0x23c33586c50352 0x54c08180510f56 0x6342bc830f09a6 0x9440e581550316)))))) (q (q (q (q (q (w 0xfe4051874080a3 0x90424183bf0e96 0x210433886a506ce 0x144304860d0c16) (w 0x134c0a981cb0316 0x1fec3d08809061e 0x176c23282510f6a 0x17543f685390af2)) (q (w 0x54e167885a80a3 0xac0c480510839 0x17ac080402b9146 0xac03b40518366) (w 0x5740ac82668057 0xae0a5802a82ab 0x130425d82130341 0x6a6282848e8313))) (q (q (w 0xae44784250055 0xac0e5c5d50fa9 0x90613a81b08057 0xfe2139c3b107e5) (w 0x9da13ac6b110de 0xaa62c382d9031e 0x17bc3c9819104f5 0x12b2158c63311fa)) (q (w 0x1f2161c3a70746 0xac2011c07f0046 0x84425e407d8b0e 0xac628685b68423) (w 0x128217ac6290ebd 0xc21a0c51102f6 0x9c25e4031861e 0x15e446e43758976)))) (q (q (q (w 0xe2624684a086ef 0x127a1d3c4e90b31 0x1e220dc4d9091a 0x2042225c0730412) (w 0x21ec32d44838b0a 0xef61de8544891f 0xdd2282c30f0e85 0x15162c584d9091a)) (q (w 0xe9a0f1c1e31019 0x12c22f5c50d1066 0x14941de460b907e 0x185e2c085fc877b) (w 0x131c312c30f10d1 0x1e231bc5790916 0x21ec25b40798052 0x1a541ff44b7903a))) (q (q (w 0xb2e16588908ca3 0x1052332c30f07f5 0x50c3bc466981aa 0x1a963a280fc8cdb) (w 0x3f2353c09d01f9 0x11341fd46ad8296 0x217c12c46c3813e 0x17ec428881a8e2b)) (q (w 0x1c8e1a184ba8e3f 0x1022395c0a904b1 0x1b6434b449d893a 0x1e542ea87a08db3) (w 0x1d162fd86b28e87 0x9623bcc09f0739 0x12823ccc6d10c76 0xca4251479d8a1a))))) (q (q (q (q (w 0x1eae16e82788f3f 0x9623dfc2610941 0x107a2bbc23b0aee 0x15ac2dd434d869a) (w 0x1fe628688a48fef 0x9a238ac71507fd 0x2022cbc5670b2e 0x150a037c3d700de)) (q (w 0x150a040c5490762 0x110c427480b8a66 0x94c33b481f892a 0x5e4057826a904b) (w 0x65e30e8196815f 0x20120f7c1ef02fd 0x186230ec7ff0bb2 0x91c13347ff814a))) (q (q (w 0x8a42a1483382f2 0x20fe2de88af0a62 0x196c19a81ab06c5 0x211e2c888b4908b) (w 0xb8e17182e51095 0x7b4427c02f02fd 0x221e2508851893e 0x143412e85b70ad2)) (q (w 0x12c410081929123 0x52c3794201895a 0x26405582ec8de7 0x3c00986c89147) (w 0x762383c7070012 0x4dc35348a5854e 0x1a9e3678258826f 0x1b3e32688b71021)))) (q (q (q (w 0x1d1a145c3dd0515 0x4f23a3c7550baa 0x5da3aac05b066a 0x67437640c38186) (w 0x1bb602a810282ef 0x1662458c17b1221 0xe6419448b389ea 0x22e60cc88bc916b)) (q (w 0xd4a45ec0c7083d 0x166245fc4bd076a 0x21e2462c58f052e 0x101420d48c9856e) (w 0x23362fd86bc9197 0xca20bbc59102ed 0x162c1ba48cf805e 0x2be14d80ae86eb))) (q (q (w 0x1b5214dc4e31171 0x162433446d58b12 0x1e462be87908cd3 0x12da3f5c4d30fd5) (w 0x15ec1c144b78b0a 0x226e264889a8707 0x1c241fc4e3107d 0x158c261407182a2)) (q (w 0x92405744bf897e 0x9262648896815f 0x2242145c5790515 0x1e9c1fc44c389d2) (w 0xefc02787411146 0x2ac1af83630786 0x11241bc43c38e8e 0x15ec24c47a7888a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4a448c48b02d2 0x127204dc7470136 0x16ec2de84550ad6 0x127606082cf08ba) (w 0x14cc07ac01301e9 0x6f40dd83710a8e 0xe640c1851f0656 0x102413481d9005e)) (q (w 0x169c2d2815903e2 0x16f4283856b0ada 0x304167885508aa 0x20941ff40c188ba) (w 0x20c01d86448307 0x96c12b81fb054a 0x17ec455827b035e 0x161c11d864f0c56))) (q (q (w 0x95a0ddc747031a 0x17ec0dd81af03ba 0x6ee0c6823b0c56 0x20bc1028691035d) (w 0x9240c685870992 0xec04185ee837b 0x96c24c827b003e 0x188442c88131046)) (q (w 0x1d0c11d857b0c46 0x13240b485870916 0x96a00fc747031a 0x8ec2fd81bb002e) (w 0xf8433d41bb8e86 0x205c2f783190b3a 0x6c1ac838d0a7a 0x1acc24c84970dba)))) (q (q (q (w 0x6c40d780370376 0x17a433186bf003e 0xeac3a1857b0c66 0x161c0c684c90962) (w 0x5a411d81bd0916 0x6e3a3824909f6 0x7762d183e50cf5 0x167c18c87410cf5)) (q (w 0xe3433c880d0cbe 0xf7c32e42a58e8e 0x168c0ee867b122e 0x14f40f0801b054a) (w 0x126424b8359071a 0x1d0c2bd81bb0d66 0x6bc12484fb0756 0x132425881b1006e))) (q (q (w 0x1d1c2458587031a 0x6ee0b7825a8037 0x15220eec5f507f1 0x9520f0c5150462) (w 0x110c15b83fd10be 0x2152152c5b70b72 0x196a18cc5a508b2 0x211424c43e58c7e)) (q (w 0x21ec33886850a0f 0xf741bb86830d0e 0x16f228fc5790916 0x20ac334453d8732) (w 0x167e1cb88ce8b3b 0x17ac24f85a38942 0x228c3d345e98a1a 0x1d1c2be837707fe))))) (q (q (q (q (w 0x188627a88c48beb 0x15ec12d87450931 0x3f441588108c7f 0x7ec47f84ae8c8b) (w 0xcd425641fb83fa 0x35407f41fd8916 0x145416685bc8cbb 0x161419a8414859b)) (q (w 0x196c07b827a8cbf 0x90c13d46638b12 0x180c056469181ae 0x1f52056c747122e) (w 0x1cf2237c46f08da 0x11be237872f08d6 0x35406b80db0159 0x8540f988a48c07))) (q (q (w 0x4bc1018123024a 0x496335833e8247 0x1022097c23d1031 0x4ec08042038ade) (w 0x1d1c3694215819e 0x1afe3a389168cd7 0x1d02000c7470001 0x1d1c17646d38e8e)) (q (w 0x1b763a388de85db 0x18ca2f7c7470bdd 0x1d1c31a46338e8e 0x1cbe3a388fc8c6b) (w 0x4b23a0c7471095 0x1d1c048412d8e8e 0x1d163a387928123 0xb8a03ec74700f9)))) (q (q (q (w 0x1d1c35342e38e8e 0x1d1e3a388a28d4f 0x108e38584230fa1 0x108c210842b0e01) (w 0x1edc21386fe8847 0x18ce2f786328f27 0xec2f7861f0325 0x108c3c941938106)) (q (w 0x1c4c3f844238b2a 0x1c4e27a84e709ee 0x224424b838d0a15 0x1e4e0b4857b0916) (w 0x18923e9c8c50f1d 0x162c3f946258916 0x162406a8644901b 0x100620087e49033))) (q (q (w 0x20962e985d50fbd 0x3c00a482b8802 0x20be3ee80130012 0x211628983d30a81) (w 0x1c1a425c2ed06f1 0xd7a383c45f08b2 0x14f21dfc3bf0662 0x5a412d453d872e)) (q (w 0x228e2b685b6912f 0x1252452c15b11ed 0x406e436186c2 0x4ec067864481bb) (w 0x73c0ea82d28c8b 0x11a423386789173 0x2e4149872891a3 0x15f415e872a8173)))))) (q (q (q (q (q (w 0xc2e185884a8e57 0x8ec2c480d504f1 0x19e4333833e91ab 0x22ae0c688aa91af) (w 0x12fa46dc61101fd 0xbb409248dd865e 0x1284427849e824b 0x111c2278678909f)) (q (w 0x1f72056c6dd015a 0x22423eec7fd0baa 0x159c13347fd861e 0x147e266851e91bf) (w 0x95a471c0a50f21 0x1f2473c1690af6 0x32407e40938126 0x294187879091e3))) (q (q (w 0x59411081b491e7 0x5ac18b849882cb 0x134000863882d7 0xd9a113c22700a6) (w 0x34c176436780b6 0x34c07f46398196 0xf40d9404b8096 0x10520d9c33f006e)) (q (w 0xcfe31c82ed067a 0xe3e189838f07f1 0x17a47ac5d10fc9 0x1a6c229405f828e) (w 0x177c47a462f8c5e 0x1a4427d884a91ef 0x1e9a27dc18d0492 0xf40d848f98c72)))) (q (q (q (w 0x974167872491fb 0xaec0b6825491ff 0x17e01b805e920b 0x21aa483c5d10e19) (w 0x1cba484c0b70526 0x67c2604197832e 0x111c227884a9217 0x5c00e40a7814e)) (q (w 0x13fc27e86d0803b 0x58c15d8254921f 0x9540f2850a9227 0xc6a0f2c1690706) (w 0x1a6c31686610662 0xc6e1c584530d32 0x1f92198c5a502ad 0xdc47e438b8bbe))) (q (q (w 0xe401a81b08a17 0x7ba01ac50b082a 0xb0412a40298052 0x1714259403982c6) (w 0x114a0b1c18d1156 0xd8a0d8c83d086a 0x12ca027c337009e 0x15a424f41ef831a)) (q (w 0x25e04b80a68583 0x127a053c5c30da1 0x35c3d7445389ae 0x5fa053c243014e) (w 0x123422942438a36 0x7663ee81d888a7 0x1dda143c7dd050d 0x1f7445744b38fba))))) (q (q (q (q (w 0x170e3ee89008a17 0x1c5a2e2c7dd1125 0x1f7444a45df8fba 0x19863ee87208c5b) (w 0x3a004c7dd0011 0x1f74009400f8fba 0x1a663ee87968027 0x20fa038c7dd00e1)) (q (w 0x1f74091469b8fba 0x3d63ee80f48247 0x9da38bc7dd1149 0x12c4296855b040a) (w 0x3720f7c18d03de 0x86a041c7430106 0x8160ce822b0a62 0xd7a10dc0130cfd))) (q (q (w 0x125a13bc3a9074a 0xec10043a58916 0x80601b84148077 0x86e004800f0435) (w 0x1c8638180a50edd 0x9aa19bc3370829 0x12620aec15d02b2 0x2a437b47778916)) (q (w 0xcda37bc7110de2 0x21d438d433781b6 0x1ebe22188548f2f 0x7622ebc5d70fc5) (w 0x4da117c229045e 0xba40ec47dd819e 0x22841ff483d85d6 0x20e0558082907f)))) (q (q (q (w 0x16e42a4820d0c59 0x211628983d3108a 0x1be243ac1ed0b79 0x44c091451d8a3a) (w 0x2c405e86c88247 0x1941b948938de2 0xaec0b6825680cb 0x22862268724912b)) (q (w 0x42e22185090215 0x38e03180e3021d 0xc2a06fc0df0245 0x3c400a41238622) (w 0x28c176430b81d6 0x122c1c74311812a 0x43a1c7c8131082 0x229604780a90f2e))) (q (q (w 0x19ce19a8673081d 0xac4276850d0581 0x22be45f84c08583 0x1c3245fc66f06c5) (w 0x1c0a47ec725013e 0x1f4a480c71b013e 0x1f4a48bc7b509ee 0x145a48cc7f309ce)) (q (w 0x5d4488491b89ce 0x584047886882eb 0x12f248ec26704d2 0x1241b1491f8a62) (w 0xffc48a86189243 0x8a40e3491587ba 0x249630586689247 0x2002493c3130c5d))))))) (q (q (q (q (q (q (w 0x13b4250406180c2 0x82c09848018a1a 0x82e48881d88263 0x82a494c3970651) (w 0x82431688330e32 0x48a105c1c3038e 0x13d43e9471981ae 0x248e27a89229067)) (q (w 0x197c1af84670e31 0xcdc19a87630eda 0x1a2238cc3dd0b12 0x1a262bc86af10ce) (w 0xddc13b80170159 0x236443788c706c6 0x36c35586b1103a 0x1894145849901ae))) (q (q (w 0x15e41ee848b066a 0x9d424c4017861e 0x21dc10540ad8af2 0x15e4328420b82f2) (w 0xd7c29288e484eb 0x9e213bc33503fa 0x17c33446518c92 0x183c45b80fd01fe)) (q (w 0x236c34b405f81aa 0x219e16786888d5f 0x21de04f81411229 0xde441180a705d9) (w 0x10d42398607067a 0x206430c839d0a46 0x3542c483dd0282 0x128401688b4814f)))) (q (q (q (w 0x159c13588b58946 0x6440db48db8ac6 0xf3c03248e5867a 0x5cc0ec4065868a) (w 0x5ce134826f048e 0xbb402f864d0f65 0x1861168060868b 0xcfc19e81910c15)) (q (w 0x16241ee87a70122 0x111422480a3012a 0x8b619786688123 0x42e0b0808f0215) (w 0xfe2305c69507f1 0x31234ac579103e 0x17c1a2803d0c9a 0x18bc30081410ef2))) (q (q (w 0xc4c18b83f706f2 0x31202fc0d507ba 0x19c41b2403d807a 0x1ae437284b4868b) (w 0x14a42078693116e 0x1f821fbc33b08e6 0x18843ef44b591ee 0x20aa40fc7830c03)) (q (w 0x24b640f892b8a72 0x20cc3c5492f896a 0x5e446d88728f17 0x188403b48db89e2) (w 0x17543c54931911e 0x223c498878b8bc2 0x1424305492f925e 0x21ec187848b04ee))))) (q (q (q (q (w 0xddc34386710d06 0x18c183437787ba 0x13b4105880100ce 0x219a057c179015e) (w 0x222c25a420b816e 0x1182433c8f7060f 0x173c3f14437886e 0x248a499c7e51263)) (q (w 0x584316826b0212 0xc3c2458017123a 0x1d243ec87d70af2 0x22cc05788370ace) (w 0x246c497874307ba 0x20ac07c8867053a 0xfd421740179266 0x42c2dc40af8816))) (q (q (w 0xb3c42a884311be 0x17a084c5790ac2 0x2064291805f88e2 0x1c6c480814110ee) (w 0xfdc24585790212 0x20ec3ec87d701aa 0x23dc1ee80af06ae 0x246c3a18589034e)) (q (w 0xa7445982dd0b5a 0x21560bc88008217 0xa7445985630216 0x219c49980171056) (w 0x236a00bc7e5125e 0x13dc217410b853a 0x1f8c2e587de91b7 0x237e2ea80168b97)))) (q (q (q (w 0x237c48ec5db1011 0x22841bb48df802e 0x1fb436f85790416 0x13d4459880d0f6a) (w 0xa74216810b07ba 0x17542c4807707ea 0x24bc433801711be 0x1c9422685e686ef)) (q (w 0x4262bc848b0212 0x52c08488550fd9 0x20342b1829d07ba 0x21cc415870d01aa) (w 0x17541bb842f09ee 0x24bc433801711be 0x247a084c40b07ea 0x15a42d381d90e2e))) (q (q (w 0x179e2ea877a86ef 0x42608487178ede 0xa2c34788410305 0xc3c2be83dd0cbe) (w 0x94c24c41838916 0x2104409867707fe 0x5bc43242538afa 0x11cc01b88d68933)) (q (w 0x1a3c07f8811082a 0x3fa01bc3dd0c12 0x158c25148df809a 0x24be2e787e49247) (w 0x8ec23e885f0e55 0xf2419a883e88fb 0x69241fc3dd061e 0x6960e381c30412)))))) (q (q (q (q (q (w 0x70e40e86710e31 0xaa20e3c63b0c82 0x70c34347198c9e 0x15f438a41c38d06) (w 0x217e09d80fc8e2b 0x231249ac5cf0f1d 0x16243c3493789e2 0xa5c48d49398b0a)) (q (w 0x4ec16d88269277 0x9de27a827685b7 0x1662497c5db125d 0x175448e493d89e2) (w 0x24bc4a0c7e3127f 0x13d427387f0925f 0xcf419d884a8fe3 0x5c400c83628677))) (q (q (w 0xaec15c864f0ce2 0xffc38a868b0d0e 0x6611d857d10ca 0x36423686cf0da9) (w 0xffc49383fc82e3 0x15f442c88410e56 0x1054010831a8d9f 0x1cac12d83ff07fa)) (q (w 0x193442c8841116e 0x15f41ee82790c92 0xc5c24c40218476 0x126636c88108637) (w 0x1824347820101fd 0xc5c47c420181a6 0x1b561ee83ff07fa 0x11c416e86cf0ca1)))) (q (q (q (w 0x194611d83dd08e6 0x1b660c8833d00b1 0x8238ac23b0f55 0x862c4847105ba) (w 0x202a3d5c5d50969 0xb26164850b045e 0xb243fc822f0101 0x1912040c4ed0a1a)) (q (w 0x762117c58108ea 0xa442b8824b123e 0x206a164c591107a 0x126417886970bf6) (w 0x162405288191022 0x206a178c0d50476 0xb6442c86350576 0x148c30487a705ae))) (q (q (w 0x52c3568469104e 0x11340a1852285b3 0x77622181dc889b 0x354010c6510041) (w 0x1a5c327871489db 0xa8448d87d88c6b 0xa6c28586988c8b 0x1bc4382858b0ca3)) (q (w 0x1c4c32286f50e12 0x105432f8443065e 0x193442088b707f2 0xf7420587150c92) (w 0x1e0c05485810afa 0x37a20ac0a50c02 0x1c6c39883c703ba 0x1a400a86eb0e92))))) (q (q (q (q (w 0x2294024806700c6 0x23c2be82a10f2e 0x1d1c1bc87210152 0xf7420a80c701b6) (w 0x11d4232874304a2 0x18043c1847108e6 0x219c084846b125e 0xcdc06d863480d3)) (q (w 0x16041ee80690246 0x11c423987430132 0x42423586010f06 0x29447b883b10ce) (w 0x18ba034c46b0212 0x174c03440df878a 0x15942b3808c80d3 0x1c6c39881131166))) (q (q (w 0x19c03180150fbe 0x2a404782a1114a 0x126406380d90e42 0x18043c1823b05ba) (w 0x4242c0886704a2 0x24ec382406380d2 0x17542e9806280d3 0xd7c1e3805c80c7)) (q (w 0x19bc2ff837906c6 0xc6c36786bf05da 0x8ec3a181230032 0x36c06b840d0033) (w 0xf7423984710042 0x24bc2d68109034e 0x1763a180630b02 0x19dc2e384ab1159)))) (q (q (q (w 0x22dc2d0864f0dca 0x231c00c86970d1e 0x35c322833507ee 0x20ec02e849901b6) (w 0x3e440f823b05ba 0x15f40d388f707ba 0x24bc43385ad0212 0x6638180630b02)) (q (w 0x17631089370fd1 0x6440f84ed05e1 0x18c2c085ad0212 0x6649788670e86) (w 0x62031c2a11235 0x1a437c40198baa 0x174c00c40698c8a 0x210440986948033))) (q (q (w 0x197c0c1868f0b36 0x122c187858507ba 0x94c2cd8694811b 0x64a06bc8411026) (w 0x1adc32d88350a4e 0xc3c245808d01ae 0x2ac19a858507ba 0x1e3c49b87d68227)) (q (w 0x1a43a181a70226 0x14ec41a4183903e 0x35c33786b71206 0x64e187848b04ea) (w 0x64c3c789370fd9 0xcd440f81830327 0x1a61ee80690b0a 0x17bc35b861f0075)))))))) (q (q (q (q (q (q (q (w 0x5bc06b80cb01a6 0x1894187848b011a 0x1614052857d07ba 0x1743c7403b866a) (w 0x1a40d387430076 0x24642c283350326 0x6403480a507ba 0xee084892f10ce)) (q (w 0x1fc2034c0cf10bd 0x1e1a065c8c50bc2 0x32e06586f900c6 0x32c0c1c0f9085d) (w 0x32e1ab840b07ea 0x64e0d381131005 0x200a02ec5e100b9 0x188402e8193107e))) (q (q (w 0x1d0c3c780cb0afa 0x24bc43381090076 0x219c00c89170032 0x1c3403187f28077) (w 0x18e433801900bb 0x122c48180d70cdd 0x200c3f686df0792 0x32e3da88b3127a)) (q (w 0x31c3378921021d 0x122c187808d01ae 0x20aa087c33507ba 0xcd406585610d76) (w 0x1ed4047810f0fda 0x11f4392814f085a 0x1f940b8873d07ba 0x18c38682a10476)))) (q (q (q (w 0x24bc433803b0b12 0x55a0c9c0190212 0xac4040845908be 0x19c19441dd8eae) (w 0x58449188a9034a 0x200c1e481c704ae 0x13c40c982b703ba 0x23c071810f0fda)) (q (w 0x9c43a1857d07ea 0x11f4392814f094e 0x158411d81710e7a 0x1ed419a80cb0ac6) (w 0x18c38682a1085a 0x6401d85890fca 0xf74084892f10ce 0x1adc284827680cf))) (q (q (w 0x35c13a88030cde 0xf74245883f061e 0x23ec12d40e38afa 0xf240e181c707fe) (w 0x1fb427881dd1006 0x15842b1806701c6 0x10b43da83350196 0x15f438687250542)) (q (w 0x11f43a1823b0b12 0x24bc43380190fca 0x18c1ee81090076 0x15f41ee82d880c7) (w 0xbc405287430b12 0x32e3f2806781aa 0x42400c803b00c6 0x122c18780d68033))))) (q (q (q (q (w 0x564400874c80c7 0x38e46d88c481af 0x104c221871f0d2d 0x2942be83dd0bfa) (w 0x38c3c141718b12 0x64e43d801a81c7 0x1b620d2c8d30825 0x58c20741c381b6)) (q (w 0x1604411881d10f6 0x5a4187886282c7 0x21841fe41c78afa 0x145c2c7878684a7) (w 0x163c3be42778b32 0x64a16cc599085a 0x125c35986ab0c56 0x64e11d848b02d2))) (q (q (w 0x141a18dc30f0d11 0x1a4c40986710d72 0x22742bc848b0d1e 0x1d643b787710ed2) (w 0xcde19a835707ba 0xffc0d584930ec1 0x17ec42080ff0eba 0x1a3c45b855f0c22)) (q (w 0x20440d2859b0d2e 0xf7406a823b02e2 0x1bb207fc0a50afa 0x156c43441498292) (w 0x15f40b4830f038e 0x696357865e82e3 0x1262091c2fb0245 0x1ffa0e3c47505ce)))) (q (q (q (w 0x190c307886f08fe 0x3fc3f681690eba 0x2942be83dd0b12 0xe601c866a81ff) (w 0x17ec40985090705 0x110c34b868f0b7a 0x15f41ee86170826 0x17ec12a42e78b02)) (q (w 0xb9c40882b70d2e 0xe0a173c1690b02 0x9d21e2c2551192 0x12fa13ac7e7061e) (w 0xcb41b943c78a5e 0x16ea1e4c003007e 0x1ad40ec440d8b4a 0x11ce2978546882b))) (q (q (w 0x71a23ec52f0a81 0x128a06cc23b01b2 0x128a0e3c49f0486 0x6a121c32102fa) (w 0x204c1ea86b902d6 0x122c2bc86490c96 0xe0a190c23b02d2 0x210440983fd0f96)) (q (w 0x5da1c1c57d10b2 0x214143447f841a 0xa440ce84148927 0x5a415244158b22) (w 0x12ae2fb82548933 0xf1a276c4d302e1 0xc7445343c78686 0x11ce1e784728a0f)))))) (q (q (q (q (q (w 0x145a293c5130a91 0x20ea29dc42d0546 0x10b4386455f8baa 0x171e2af88070b43) (w 0x7622fec5d50e05 0xdd4298852f070e 0x14542b485a50b4e 0xa141e345ff8a26)) (q (w 0x1c6c22c8415105e 0x23ac12a8239057a 0x16bc1fe868b0bf6 0x145441e85130886) (w 0xd0c41745af8e92 0x16bc2dd86990b4a 0x11f22d7c7490a26 0x1c6c42d882f079e))) (q (q (w 0x1a2c2fd8255057a 0x16e422185a507fa 0x8bc39885af0b7a 0x17543b7872102d2) (w 0xf742c585170a76 0x1f8223ec0f90af2 0x11f623e85af8baa 0x1052300c52f02ad)) (q (w 0xdd40af873d107a 0xaf439284590c02 0x17ec47582550472 0x148c34580c7019e) (w 0xf740b480a507fa 0x1dec221814b0af2 0x145428985ff0b76 0x7840a486ee882b)))) (q (q (q (w 0x1a2c0ec83d30c22 0xdd41fe85310c02 0x15a42d285a7014a 0x16e43ab877b0886) (w 0x15e41ee84150b7a 0x11f4403853b0fca 0x14540ec44158b8e 0x169c1dd85bd08fb)) (q (w 0x60a2e3c5bb0ad2 0x20ea0c1c40b07ea 0x60e20a8183113e 0x105626f84e10f61) (w 0x60c30bc1d70fad 0x9c1b94183882a 0x1bbc39e83d90592 0x12406383090eae))) (q (q (w 0x1a408180fd07fe 0x190c307886f0292 0xf740b480a504aa 0x9e3bd814b0af2) (w 0x18043bd85a50931 0x1c442a4854307a6 0x15e428a82d103d2 0x1a401387e480d3)) (q (w 0xdca013c2b707ba 0x31c02482c90972 0x10cc0a080370206 0x14fc285882f0e36) (w 0x160425385310a5e 0x1cc43ed87490f2a 0xde2898515045e 0xcbc30285c1081d))))) (q (q (q (q (w 0xf642a38373043a 0x40c02480550dd6 0x183c31d881d0b02 0x151a034c2550c86) (w 0x1c6c1ec850b0456 0x1a40a381410dd6 0xe7a034c749056e 0x20bc16983d303e6)) (q (w 0x142c15285a50b4e 0x1a4298852f006e 0xff418483130886 0x2164307886f07fe) (w 0x1d240b482550c86 0x9c2ea876f0e42 0x10b42bc82b707ba 0x9c436883a804f))) (q (q (w 0xc1c20a842d0a76 0x10ba013c1830c2e 0x102c1fa80378532 0x175441c40698a2e) (w 0x145c3da80690546 0x9e20a80270f62 0x121a034c52f0e45 0x1e9c1bc83cd08ce)) (q (w 0x3f43b686390d02 0x1a8c18b83130292 0xe0c43486090d1e 0x52c0b484c90916) (w 0x1c343f687f3014a 0x15f41ee87fb0f42 0x60e29c87b5085a 0xa8a0f4c4f30f69)))) (q (q (q (w 0x60c3f241f3906e 0x7920c1c77b004e 0x17ec342833f0d8a 0x94c3458687047e) (w 0x21a4189831707fa 0xf742be81690916 0x18ca0f2c4c9014a 0x1b44489823f047a)) (q (w 0x1acc35581f70bf6 0x166c2d3849703b2 0x16f42dd85090a2a 0x80418b81e50886) (w 0x122c1c188690d1e 0x1d243ed81690992 0xf743eb87d90f2a 0x2942be85390b5a))) (q (q (w 0x9c2c085d51076 0xc84455422f8306 0x1662168c2dd04a7 0x17543b741f383e6) (w 0x1c320c1c183045e 0xf742da82a5014a 0x3f2117c5b70afa 0x183c437876d0daa)) (q (w 0x95431d8643103a 0x1fcc38680a50296 0xf740b487fb0f42 0xa643f6857d056e) (w 0x7a60f4858f0b32 0x1a14190c4c90749 0x95415286410a12 0x1f921bcc57d02d2))))))) (q (q (q (q (q (q (w 0x7a60c1802703d2 0x3ec14882d50c09 0x4640d882e7018e 0x6bc0ed818705a6) (w 0x1b140968793036a 0xcfc41485ef0d3a 0x80411f823d03ca 0x1e6440e83d50d0a)) (q (w 0x190442c82fb062e 0x15b42cd85a70c76 0x122c1bc825510d2 0x16b41ee81690992) (w 0x2942c0857d056e 0x163c41d87d90fae 0x9c29c81e90baa 0x3fc3c740fb8306))) (q (q (w 0x1c3421687b481ff 0x3fe3f280ff0307 0x1f6426482d10f05 0x3fc2ea87d71272) (w 0x9e38b802701f6 0x9e01385af100e 0x12841b881e70a91 0x123420d80fb909e)) (q (w 0x10bc3f980ff89d2 0xa64286840b07ea 0x6be274827104ee 0x17543ec80ff0f51) (w 0x168a0d7c50d035e 0x13a4246841b01fe 0x158c44386ba81ff 0x6c6274850d0ac2)))) (q (q (q (w 0x15a41ec81e1109d 0x13a428685b90dde 0xdc4292854083b7 0x6b42ad84a5095e) (w 0x8bc12c81610356 0x40c0ed82b70b66 0x1614286814b0292 0x21ec34585fb0c22)) (q (w 0x15f41ee83fd0d06 0xfd421784c30886 0xe9c14c84e90816 0xe9c14c870d0362) (w 0x127a0a4c5d50362 0x1c6a07dc4e901f6 0x142c17c81ad8282 0x19ac0fb821f05be))) (q (q (w 0x3ec2b486bb056e 0x14343ca87490fb6 0x12c3f287a91226 0x18442fd81491076) (w 0xf741fe868b0cb2 0x6bc2be84c30886 0x14cc285404b804e 0xf3c2b485410d76)) (q (w 0x1bf437a870701f6 0xa6402580a50dee 0x6c41d384c30a1a 0x227a025c02709d2) (w 0x12c0f982a3085a 0x9c27481b1074e 0x9e17a83070e2e 0xde2c780370b31))))) (q (q (q (q (w 0x12e1ee84ed0fd9 0x1ac4337886f0785 0x16143fe8063066a 0x1fb43f987fb0dbe) (w 0x1d0c2be835707ba 0x137c262804b0293 0xfd42058357006e 0x15f40b48030835f)) (q (w 0x6be2ea81ae8063 0x6bc3b983370ef5 0xfd401b84c509be 0x6be01383570816) (w 0x21f4018c4d30061 0xdd20edc5090bfe 0x15a42d2885b0c02 0x1fb40ed85b90e4a))) (q (q (w 0x76e02580a907ba 0x76c3f684d30291 0x8ec3c441db8096 0xefc02782570bea) (w 0x1ac433785fb10de 0xc3c24d83930d66 0x1d0c1ee84d302d2 0x156c12b41e58afa)) (q (w 0x1a2c3d385fb015a 0xefc02785f505da 0x7941c984f90cde 0xf742698169061e) (w 0x264055857d0e86 0x26602582b70fda 0x76c26284df0291 0x179c2ea804b0132)))) (q (q (q (w 0xda025c027035e 0x2661ab840b07ea 0x13c20784750105 0x234031866f0d1e) (w 0x26426f87d9066a 0x134c0b8830f014a 0x18e2c0827107ba 0x15a42d383bb03b1)) (q (w 0x1f9403187d68107 0x12ec1d7854080c7 0x20bc28484890a5e 0x110c22c8031015a) (w 0xc6187816909a6 0xedc48f820f0255 0x169c28a882f03b2 0x16f434c85690b4a))) (q (q (w 0x145c08380310b76 0x216c3a4840b0b16 0x134c0b880a90e36 0x94c3ec84df07ba) (w 0xb7406c87310f2e 0x1f942c087830e42 0xf7426981710152 0x16b42f1403180c6)) (q (w 0x13c3a386e70a72 0xc415b83930cde 0x5c40258743061e 0x2361ee802709a6) (w 0x137c3ba8489123d 0x19043ec86850b16 0x142c12b801b030e 0x1e0c38d823b115a)))))) (q (w 0x188c32481690e92 0x134c15b83930d6e 0x2a40558031011a 0xf742698171061e) (w 0x9c02580630afa 0x12c3b7804b0fae 0x37 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496864),(11,448185375248364548366183079988),(12,761166618121920597),(13,42041886283445288095374324760645902377),(14,10920940888539839766533),(15,1002839641639843438053548269609),(16,11602052053147242216850185319544594147973309579284),(17,7674638256168252850309),(19,626470504300618737756106563656),(20,98967322140813),(21,8412530502476195242009),(26,6937316980619277223369842771656711),(27,9187523501482879549623),(28,419247152002633912475140212972383449022470),(29,6235476935654773530678),(30,11437301115362016935943),(33,6494006103054195196039),(35,9076694401758298259591),(39,99135754523020228232028167),(40,257506036793998641153001570312),(44,26297162157928486757777430),(46,1121489224404353048),(47,428040169908527256027942185379658620893205587869711664679788805947417),(48,52292277418492987725455495),(50,72846340853387245947003015),(51,32040113279997873299562521),(52,74357830281905344559571145),(55,72845344589573134576918664),(56,40047476325349842108685269237264162951),(59,1966177),(60,53198824209243672341971077),(62,3456759802610970293228846808983953707041439748),(64,76473450452706948768088221),(65,5132071149981424160061995609325730),(72,92797499558990644646523044458230617300816029385170965),(73,28317776302989068642130713966038496449290116964356),(75,262471398990104467994314973190),(77,14942159953224739758086),(83,95043279534754988541535560899436601614401151734808580),(87,109961364037717),(92,8449433044008532385925),(96,1139536064345972893),(97,7859141737249454235781),(98,1396149973036613654),(101,38085074419464345945022489),(107,9335083949867857633392),(108,38387748596225772267937823),(110,163424406791147737239764647940),(111,168798831488399070400004514319924462108700),(113,75263528432330253749977142),(118,968373436358566035),(122,981897982156251301),(123,2941239),(125,616566986052645809671420412072),(127,5050916749743348273326366999871656),(132,6235476935654773530676),(133,9187509989583680348329),(134,1108009767241474203),(135,23112046526659306528333597461626709623936419176501),(137,23111254773973199872598192006057660787653368676373),(139,75566055071195379098968221),(141,160630060596891669320068071977207424327702),(143,8892371093253319286929),(145,262470492295739760873408970758),(146,252563344724350999821138575364),(147,1121513419029667974),(148,9076626847213997645974),(150,1819512527466668073),(151,93091568137790504703533081),(152,67101913924231918769062030),(153,8560320698775009263749),(155,10330415389101976133654),(158,3579060201952221798408),(169,1139543210634682525),(170,103366442524835),(171,119860593524862),(174,101167217795220),(177,68623971405938606922119857149657391145),(178,10920940921525658525704),(181,881448370657337264749968433157),(185,56826302738953897734586516),(186,9335097462319832473769),(187,8781695141208258961583),(191,810742502202318980),(192,131953609941046),(193,136897653964824),(194,1026919682631049348),(196,609136625549358428175966994566),(201,2353026940507951205470604561293316),(202,10847144907794660253702),(203,262474118076966323544475885574),(205,10330415389651463372805),(208,819750800968704134),(209,1035923583082487942),(210,255041945254959759420305866760),(212,15436906723),(214,85768349687833),(216,76473745681695617137934504),(217,6612798422729536300421297610293289),(219,2109625640725028670359478737354774),(220,89464237222577360865640456),(221,93091568209844249846513669),(222,886396201694677381888801579044),(225,3800421137435417001991),(227,626467786025566774630070681732),(229,14362091606),(230,2029313002488157380616),(233,12214607926),(235,15301640289),(236,102266259734690),(238,76473782548155565696327806),(240,9335137996364538290321),(241,307042983687519092713074475045),(245,15237542059880044871702),(247,4081523707190675531243969213514068859141152809),(253,7261870196598804012843447135625254),(254,886400735498763035597402202185),(255,11437512780695877312527),(257,1022438075987951764),(258,8892371075658985758865),(259,128452426897000134244352014),(261,42040567778246786592840554731604164676),(264,616568497283720817802066059390),(266,1261055726500126728),(269,1135026966690889852),(275,152458630924802334858062705820768063848457),(278,12618469210577439219737),(282,2941225),(283,1080961229026295973),(288,11474343210751126437896),(289,8560320698774204096645),(292,13208364209366676987945),(294,9224480046622218576019),(295,837769598330101906),(298,1387141674136010772),(302,1139543212245614780),(313,131957436063918),(314,4624656817023669537657511744184340),(318,10367592619970448998420),(319,1044961022799618212),(320,1481701871268839432),(323,8523251547150365327510),(325,31133566489239492302766102),(327,9076653869361651949718),(333,9076883578782177681577),(338,5132068671074418692135377921409044),(340,1396172513025081391),(342,67102098387169056237207694),(344,1139548160853319900),(352,9335137994716076343465),(353,108203214755541699263078479),(356,4888635188480499354405059534512278),(357,8449437548707872874653),(358,1139543211641315501),(364,9187523484986244661302),(365,35666447872851209921699862),(369,2576128490155799620174094440783916),(374,1842008532686258180),(375,18740379517029239962648584),(376,3468379745757912539161),(378,1376296),(384,887298196832829572),(385,896305396087570564),(386,981902380739747986),(387,2031736),(389,824246153117728864),(392,15089819494548301324294),(396,139102919237789),(397,42040648915320094805684779207956774985),(400,107598678076772488547999780),(404,954875284611965060),(405,1026932878649892996),(406,1026937276964839556),(408,1139548708260118654),(413,2150190460839210870385628521054212),(416,8892375604550803300525),(418,15680200880999730036744),(422,74357129229057803783684231),(425,963883583378350214),(426,1035941177416278150),(432,2353026940507877404993407586697224),(435,99135754491495030840434713),(436,16912449633),(438,14227873876),(439,136903626858580),(443,5132071149981424160061994871103650),(446,923326993851793540),(450,986377388634980484),(451,119860593524899),(452,1062977070912282788),(453,1032313),(455,1032477055450162667136184107085),(457,126034354072493372836585513),(462,26297272838392927807021076),(467,1121531563320582328),(469,13208332683068297371689),(473,4685720713594532995080),(477,74357830281905344559374511),(478,1085497264380436561),(482,59156893421050835694568873673198174228),(483,8892375605649040023718),(484,4706083592785844875715963922997383),(490,3481897),(498,12581143384562709635110),(505,131957436039342),(507,314472437127551907312496664638),(509,1531274456545656852),(512,1966206),(518,139102986657980),(520,1540282755446259734),(523,28412966809682178847457288),(524,279796513545776008663348224020),(525,1121526065091354820),(526,14429200468),(529,136894969708568),(539,1004424227167240348),(541,1040448076048294040),(542,8560320698775009566884),(544,15975263202941212065817),(549,52896666541324006669254792),(550,287231408701649682178748104724),(553,1085497268072390852),(554,9335043396581295685780),(561,89464679944432381115809817),(567,117658348167263),(569,8892375605649040023728),(574,9335137999111840972962),(575,8560329707621518287023),(577,12618036868861838139414),(583,15237474531176885067814),(585,69822476674255792762953875),(590,1139536614101786781),(597,1265544484197007380),(601,609122116668432939773768941716),(602,2031712),(603,124825649627337670324174870),(607,1071984270166769830),(609,76473745654667421699965096),(637,267915722026312647370910082562787217868614371035365380),(640,1135039063399170220),(641,1139542110049312935),(642,102762421323924269040902169),(643,9335097462319832735945),(645,1139514621251829917),(651,136904768807096),(654,6715317487940734992405),(655,255046176864326375480163336233),(656,1121500773102297238),(657,287229897544375165541547163668),(659,9335137996364538552496),(662,13503584177088541343790),(667,136904768413877),(670,139101979844796),(674,1121527164602982497),(677,287218109226154672164566106120),(680,136905372786872),(682,16107044961),(683,66796287786463161051414536),(687,69827042017304),(699,11363757332347545362452),(715,1121532109519233172),(718,10367462027677024051225),(719,995412079304810661),(720,136902687571992),(725,138555311210682),(737,851279847053607069),(738,76171182117838041390874820),(739,5132058769069541985837986772082850),(741,138554572267616),(747,16912425056),(750,16913399929),(751,105015844151461),(754,833265998501306502),(755,12080390196),(756,5132066196709777689115737057722552),(757,9335174030110769250488),(758,1121523316177813670),(759,1823994134176776196),(760,7748447747163028619411),(761,107598678076773038304157764),(763,2531609),(764,10330424401798990340103),(765,3547445),(766,10201587736),(768,8892407130847169839230),(769,215421516141055859897210675204),(773,2353026940507877405003853953908804),(775,3514649),(776,3547417),(778,3514653),(780,10330568524683647590420),(782,138555110064248),(784,136905372393641),(787,10330505461644010881029),(788,11275083816),(789,3547433),(790,1139514621721690274),(791,2515281263158786803703400460992540),(792,2941257),(795,31133566480230643780583444),(798,12544240880419607183380),(799,257522057164172478927826354196),(802,1121489226216292448),(803,131957435981998),(807,3547447),(808,42041825436217687947984793133521322141),(809,954843394345042004),(810,1391646373744869408),(811,9076816018191502762162),(813,13208332683068834390054),(814,10330568524683177787400),(816,74355727132377067843403924),(817,255046176679795867854066466838),(818,12544240884268099248148),(819,3252551),(820,12617964804669589348377),(822,3579051193653321211912),(824,3481929),(825,2393581855892376703943765771452424),(828,14610298737421724516418),(829,130568490055422470280331314),(830,3219821),(831,1134987379439861884),(834,3481957),(838,8523251547150365401238),(840,11437512798288398827539),(844,5132058769069541985837987443212450),(845,626470506366937855769185632413),(847,80273342496894),(850,27808430103891370167156756),(851,419247152002633912475140212974032112369668),(852,1080944183911415920),(854,1261061223655587860),(860,3481959),(861,1139548160853319868),(864,963850593599782998),(865,12544222866020157857817),(868,684627416702812184),(873,262468981064678267941168398340),(875,8560329705973257527462),(877,828761849185280148),(878,1787965337157812228),(879,1026930674659663941),(880,93393799696301145501483044),(881,2353017031244464389915278764572680),(889,86871619936289),(891,810733705034899477),(893,990909030103941189),(903,287233222348656069942127542292),(906,11437553347727475515414),(907,1474612),(908,1950115267191652399),(912,810731502253547541),(915,711649014467035166),(916,8449437547608159715461),(917,1387155418031472669),(919,1783483730447679532),(925,10201571352),(928,262470492037476332793191841836),(929,67),(930,14647012062339038109700),(931,15089819494550180372486),(933,27808430103891370167140360),(936,8892375604550803497161),(938,31133418915280303409061913),(941,1966201),(945,12618036868861838114889),(947,1121498015665127448),(949,9187433413538822389784),(950,12618036870511105556559),(955,107598678058758090038738980),(956,26297272838392927807053849),(965,1121496374115573814),(968,15384967400829514850324),(973,1116972980930379896),(974,9335137996365948010660),(975,574473397570472581674774593668),(977,1139531116677685405),(979,123314344747336099095494722),(981,2031743),(983,1139548156826198109),(985,11437512784544503373843),(989,8744711522236567945300),(991,71335183677961894706487477),(998,139102986404027),(999,1026918033095172228),(1001,1121523861906505782),(1006,10330568523584068886553),(1013,99135643833552435346219033),(1019,139102986592444),(1020,1139543212245352635),(1024,9335137994716478775460),(1029,8892393620597305114799),(1030,136905774579814),(1031,6936804533563372576901),(1033,3416421),(1034,307042983687519092713074475057),(1035,13429788193594314162225),(1036,28412966877248818111520788),(1037,11363577188362450542617),(1038,3383639),(1040,31133308234815862091358230),(1041,3383607),(1042,1966207),(1043,292179541232660548004851425302),(1045,240),(1046,1540282755446104086),(1047,119860593524832),(1048,107598678076773038438522948),(1049,1121528809708830774),(1050,108203214782563847118823494),(1053,65977140707352),(1054,860288145685758111),(1056,3416405),(1057,1112492474403037332),(1058,626473226634503924777362038946),(1059,9224412492627606724791),(1060,139104060145843),(1062,846777897163399315),(1063,71335183677961894102401192),(1064,584377824689863841435209760933),(1065,99135754491495030974652441),(1066,9335137994716478873769),(1067,108312969494662),(1068,3416373),(1069,1139543210634739869),(1070,15680200863405396246536),(1075,248),(1076,2353017036080758018233946767392788),(1077,9334881264245931221140),(1078,10201341976),(1079,3514709),(1080,25692699239112873404039188),(1081,1121531562716209321),(1082,1139540462862180517),(1083,35062058885136426941521945),(1084,139102986403949),(1085,3383655),(1087,257506036793989633953746812936),(1088,16644964472),(1089,12544308434413078077460),(1090,13134604256868827963460),(1092,1396185707164614694),(1093,16643981409),(1094,11363716812595618291732),(1095,2031713),(1096,107598235332395619655786537),(1097,6678405983748827086872),(1098,11363716822490753155117),(1099,93091568209844249846685716),(1100,1121496924677243028),(1101,287233222680611878381157646344),(1103,13422567496),(1104,702630817612669013),(1105,139104060407987),(1109,93696104915640006664953897),(1111,609136625549358436973267959942),(1112,9335097462319832539309),(1113,1121531563320213673),(1114,70126147164364328548991125),(1115,3514711),(1116,103915929854108),(1117,89464348029142593159110694),(1118,9076798001593970114583),(1119,15348159483824466067464),(1120,10367538578423382589448),(1121,9335160511064878760114),(1122,136904768413865),(1125,9187541525228378890453),(1126,2941237),(1127,954875284611965093),(1128,119687567288493311217205314),(1130,11437373172956055117849),(1131,2150187984958800258232302042628102),(1132,3514697),(1134,1071984270166507591),(1135,10330505457795518857223),(1136,1873515038850056200),(1137,15384967400829514850329),(1138,257522661221316971963724513287),(1139,11363649245956354228265),(1140,99135643779503741924089881),(1142,9076816018191838306482),(1143,8412616117598292582454),(1144,10330424396850718212115),(1145,126034243319974085320417305),(1146,991328),(1147,121),(1150,702645113209921557),(1151,76473450452714096398680092),(1152,702645111196655637),(1154,1387164214124453908),(1155,10201538584),(1156,1139511323186667673),(1157,74357498236005667501957255),(1158,1121499673590669476),(1159,15237542093418975084594),(1160,9335097462319832473764),(1162,287228386387037609505149100052),(1163,1121489224404107318),(1165,136904701313193),(1166,16912466017),(1167,74357830281905344559308966),(1170,19608222563471558884526942178773352473),(1172,995412079304810628),(1173,113),(1174,136900539842614),(1176,16912474208),(1177,2064480),(1178,12214837302),(1179,136904567087273),(1180,126456051982423),(1181,136904701305001),(1183,2064481),(1184,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751260,get4 s2751260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c250853d119d 0x13a428686bb0ad2 0x12e2ea87f28063 0x8ec236804f01b9) (w 0x9643b18309047e 0x17ec40e8671094a 0x1a0c343816102ce 0xff4152870f0d16)) (q (w 0x13e266857d07ba 0x58425888cd04ad 0x18e24f84a50912 0x207443d876d03dd) (w 0xfe434586830c9e 0x1d1c36680630612 0x1e3c11d818d0386 0x110c286853907ba))) (q (q (w 0x1d0c2be82b709d2 0x133419a804f0baa 0x1d0c49c80f90096 0x14342058037085e) (w 0x16cc15b84e90886 0x13e1fa83570062 0xfd4274840b006d 0x1f940b18682806f)) (q (w 0x634031830907f2 0x1e0c26683350476 0x13c01b89390fb2 0x3fc22183dd0afa) (w 0xadc274850d0986 0x1c5c1fa83570062 0xc1c17a80270036 0x9e26b83888037)))) (q (q (q (w 0x6c412801b0801 0x142437082568037 0x17543eb4037856e 0x1540a3887e809f) (w 0x2360a5881880c7 0x71a04cc2a705a5 0x2b600180ab8652 0x37628d88751221)) (q (w 0xad4045843f0609 0x2e2045c24b108e 0x13841e340b9848a 0x41e264889081ff) (w 0x1c52095c5890d21 0x57c06b41498b06 0x58e2c883ba81af 0x1b4a034c4e100d1))) (q (q (w 0x15ec0dd416785fe 0x6be2c281fc82e3 0x22aa097c57d025d 0xbf409241bb8b0e) (w 0x5ae2bc816a824b 0x5ca0e1c57b1129 0x574259415582aa 0x71e17e88d682e7)) (q (w 0xb6a0edc2fd0675 0x36c47241e5819a 0x79e2bf83f681b7 0x3620f4c4e90bd1) (w 0x57433040d98b02 0x7be0c781fa82bb 0x182a0f9c57910d1 0x13240c941fb8af2))))) (q (q (q (q (w 0x7f627186508327 0x2132100c3ab09f5 0x1274060420f859e 0x6be26381ae8183) (w 0x147a030c15100c1 0x161c0f7422f861e 0x64e2bd819283df 0x200a100c5870401)) (q (w 0x1544200423f8aa2 0x148a125c01b052a 0xd0c0a586990886 0xc640ab80d50fca) (w 0xf7440181530306 0x1ed427287570b16 0x199c0d94253859e 0x183418983d511a2))) (q (q (w 0x1ab41ce891508d2 0x8942bc814b011a 0x1c920d9c0d509a2 0x3540d9844d04a6) (w 0x15e43f2842d0e1a 0x1fb43c787b50ff6 0x6ce3a184a707ba 0x2452129c3c90bc9)) (q (w 0x71c092854f062a 0x61c019812b04f6 0xcbc41185ed0312 0xe7423484670c0e) (w 0x52c06a808d0c32 0x162421687e50e1a 0x129c3c787b50ff6 0x6cc24684d90b16)))) (q (q (q (w 0x16c32e40338eca 0xa7c2a8882a824b 0x1844092812b8e1a 0x1b7c2bc83ff0d16) (w 0xcc1ab83dd0fda 0x89423141b38f1e 0x61c28180311006 0x19a419785ed0976)) (q (w 0x181c306881d07aa 0x13641ab858b024a 0x1e3c0d9812b091a 0xce01983dd07ea) (w 0x1d92092c30f0c79 0xce00d824b0066 0x20ac095c4f30b31 0x163c14a87b50367))) (q (q (w 0x1a0c0d5848e8497 0x15e409286370dc6 0xf743f686df04af 0x9de266833506ae) (w 0x92c13b83a70801 0xa542c787f30eca 0x802125c0330036 0x208c43d833d062e)) (q (w 0x181c1ce8915071e 0x1ab40a584670c12 0x13242bc83dd011a 0x1fb42d087e501aa) (w 0x110c47f408d8f6a 0x9ec2a78523089a 0x52c35686071046 0x35449588030fca)))))) (q (q (q (q (q (w 0x236046818d07ba 0x80616780b71085 0x2363da808d0b41 0x69602d80d50349) (w 0x7a61d3856303d1 0x1c3414f82a59056 0xd5c13b83dd034a 0x1d943c783f5011a)) (q (w 0x23649c87430fe6 0x6961ee83e50249 0x6c019824b0119 0x163c14a81b28067) (w 0x6c2ea87a9011b 0x17543c141b38066 0x14343df86ba8497 0x3fc129847284ef))) (q (q (w 0x54c41783cf0686 0x94e2a884e50632 0x11c4411803d038d 0x20641d483130c0e) (w 0x5043bc88770c32 0xf62bc80d505ba 0xf438d82531055 0x1f6c25383f50fae)) (q (w 0xc7407a403d8baa 0x1a420d80270b4a 0x162c1d3850d04ee 0xf4415848d09ca) (w 0x10d4317403d8496 0xff40b580a70906 0x2104409838f116e 0x3140f386490c9a)))) (q (q (q (w 0x6342bc848b0992 0xf743ec87db0fae 0x16b406a85d505ba 0x150410681d8814f) (w 0xb3c3fc80f58a92 0x1c6c28683d903c2 0x51c0a087df0dd6 0x193430786190ba6)) (q (w 0x1f643a4818d018a 0x13bc06a85d505ba 0x92c3a1803d014e 0x29e2ea87a8807b) (w 0x17543ec403d807a 0x6cc01e855e838f 0x3d201ec01b0066 0x3d62b483cf1162))) (q (q (w 0xf40d9c5d50ebd 0xd5c057403d8066 0x6ac0d240af81f2 0x95a0d5c3dd0c6e) (w 0x71c19a804f061e 0x7a41ee8537098a 0x7862a883f506ae 0x11ac26981ab0ce5)) (q (w 0x1e0c3c288ef0f0e 0xfd40f4855103c2 0x20ac1ab858107ba 0x6ae05782510ece) (w 0x1664262831b009d 0xf7416780b70402 0xfd41ab829f03d2 0x6340d2804e83c3))))) (q (q (q (q (w 0xa7c0f48551038e 0x20ac1ab83f50bfa 0xf40d981ab015e 0x62019c01b0066) (w 0x245c019403d8f5a 0x19e4878066834b 0x32e3fd80cb0ef5 0xf7411d857d00cd)) (q (w 0x1ab4303877b0b12 0xf2033c7e501aa 0x60a01ec4c509ee 0x11f2033c1a500ce) (w 0x142c2dd85bd0b4e 0x38e2ea80e2834b 0x157c07c840b07ea 0x19ea0d5c0670066))) (q (q (w 0x8432784ff09fa 0x8ec2be82f111aa 0x1d0c16e858107ba 0x17543b780d50baa) (w 0x19c0d5855f0b5a 0x38c419882a8043 0x19e20583f501f2 0x19c41d85d50305)) (q (w 0x1ebc39240678066 0x9ec2a7844d0a46 0x21cc3f985610952 0x178414e87e5047e) (w 0x1ab41ce86071046 0x16241ee80d50296 0x9443fd810900ce 0xcc01e80210fca)))) (q (q (q (w 0x20ba071c7b50b42 0xc64196801500ca 0x196167820f101e 0x206429183a900bd) (w 0x1c6c0a088770ef2 0x16b43eb857900ca 0x16240d383dd07ea 0x21143ed82dd0e86)) (q (w 0x1d2401e88b30ac2 0x215406a85d5053a 0x20ac14e88b30ac6 0x38c2af85d50f52) (w 0x86019802100ce 0x6427c84fd04e9 0x1e3c3e98937098a 0x221400c405f87ba))) (q (q (w 0x17e065805e80cb 0x1fec40184cf0031 0x174263801880cf 0xcc010805f0ff6) (w 0x38e150870c8197 0x7a440184cb00b9 0xfd400c80e30fda 0xcc010805f06ae)) (q (w 0x40a02fc7fb0196 0x13a065c14700ae 0xd5c1fa80e3854a 0x131c2ea86448213) (w 0x1a1403280af0bfa 0xc3c2bc81250d0e 0x21b4381418387ba 0x8405782a10357))))))) (q (q (q (q (q (q (w 0x60c08440af8066 0xcc010805f015e 0x2be2ea87da80bf 0x19c263880d1165) (w 0x19e3f687fb0032 0x17543ec85510fbd 0x42c03384c7099e 0x19414e83f506ae)) (q (w 0x15e409286870d0a 0x19c02783dd061e 0xa741fa83570216 0x86019802100be) (w 0x8601087e11116 0xce2b0856d0521 0x181a02fc0f70961 0x8240d0406583d6))) (q (q (w 0x3de27080ff08e6 0x4260a2814b0de1 0x22046c08d0035 0x55a0c1c00301ee) (w 0xfc1b941a18baa 0xcb421d80ff01ee 0x74a01fc3cf0306 0x27c05187430c06)) (q (w 0x9b4284884881ef 0xc24196802f03f6 0x4b442e40ff87ea 0xbbc08082d70c1a) (w 0x17bc07f83730092 0x244492832f067a 0x1fb40c684c90916 0x17543b287fb0fe6)))) (q (q (q (w 0xfc49c80f703a6 0xc640d083a1079e 0xfd42d682cf02a6 0x1d0c128808f07ba) (w 0x2540a580a309e6 0x2462ea8724807f 0x14cc0ec40f7813e 0x3fe2b485411162)) (q (w 0x1aec28687f901e9 0x54c18c803f0342 0x21b427980f7059e 0x76c2388412807f) (w 0x1924326838f116e 0x63426481b7018a 0x1f5c12985790fb2 0x16243ed83dd07ea))) (q (q (w 0x1fe407f40f585ba 0xf3c07a850d0d76 0xb3c0a98319105e 0x1f94051809501aa) (w 0x1c0c3c189010ebe 0x21b201fc4f3007e 0x165c167890101ee 0x17543ab40958256)) (q (w 0xfe01f80a38e92 0x1624492855b00b1 0xfc41540f581aa 0x10bc010801b011a) (w 0x10b401fc3f50816 0x3de2e987de811b 0x1ed43f9828b0fd9 0x5842a883a70baa))))) (q (q (q (q (w 0x163c0ae80c71132 0x3fe14c808f1056 0x11d4170811b0fad 0x1cc42c081390172) (w 0x1ea43f2871b002a 0x38407380e501fe 0x6c484815d018e 0x163c0468021011e)) (q (w 0x228207fc03f0532 0x1fb4266822f0416 0x15440f487f30dbe 0x1ed414f83dd07ea) (w 0x46e2ea87651056 0x8bc06d81e7012d 0x1f643eb871b099a 0xfd42a881e903c2))) (q (q (w 0x1ea414f874307ba 0x1e0c41582dd0fb6 0x3fc08d875f0fca 0x8401f808d0036) (w 0x904062401b860e 0x23609882ac807f 0x1c8443680a50bcd 0x31621680978042)) (q (w 0x640f484cb1005 0xfd43fd805d00ce 0x25c15087b501f2 0xb6202ec0c50036) (w 0x1e0a01ec2a1007a 0x1fba06dc8c50f16 0xec02787f50226 0x36c26284f109ea)))) (q (q (q (w 0x1d0c0d38021007a 0xee00d82a11236 0x43c38e814f0e6d 0x6c04784c70032) (w 0xfd407180210152 0x3642c0801b0542 0x246c05381c70076 0x31400d80970542)) (q (w 0x25200cc71700ba 0x64010808f053a 0x1ea2010c82b0036 0x86010803b913e) (w 0x102c0108357085d 0x10b401d402187ea 0x131c00b403b8042 0x17543ed86450fae))) (q (q (w 0xfd41ab810b04a2 0xa741fa810b00ce 0xd5c010801b0032 0x55200bc3070076) (w 0x144c34d40198c5a 0x17441c580168037 0x21440134017802e 0xbdc07e4021891a)) (q (w 0x18b43e681d88077 0x1762b485ba807b 0x6e401a823d032d 0x216440e83d504b6) (w 0x181c306821f0442 0x5a4081887f0c12 0x1f5c3ed805b09a6 0x129c3eb857b0ebe)))))) (q (q (q (q (q (w 0xd63b787e50b02 0x1c6c22e82050349 0x1ee4033c7310dd6 0x25609d81470282) (w 0x1dbc02d81690a95 0x15742a6875f0fae 0x5c3d48095006a 0x216440983c4806b)) (q (w 0x5bc353409582d2 0x25e2bd890504aa 0x29e246850d01f5 0x143426188cb085d) (w 0x123426d843c818b 0xf2c1a2860c81b3 0x19a06dc0cb00ae 0x15ec44b40678e92))) (q (q (w 0x208c0a487e481c7 0xc0207dc0d50c0e 0xc8c1c3800f0026 0x6740d240ff864e) (w 0xfa408b410b82b6 0x49a087c45d0b4a 0x80c1d7832b0006 0x247c289850d0a8e)) (q (w 0x14c446e41138452 0x7f40cc8112822f 0x10a426f858b0d36 0x44e22e81a50a62) (w 0x154438d87490546 0x49e26a83668237 0x2541c9808f0df5 0x1f5c0b48496812b)))) (q (q (q (w 0x1d8a095c5090a1a 0x216440e80390a9a 0x16c08186090c0e 0x8201cc143013a) (w 0x38a010c50d09ae 0x1acc31585fb003a 0x13240b481930642 0x760c6823b0af6)) (q (w 0x27409b85f701c5 0x4b440e882c825b 0x1cf43ee80cf0c0e 0xbcc47340cf8e4a) (w 0x8ec32785fb0376 0x7c40b88ba825b 0x14b436386cb0cfa 0x9241d581bd071a))) (q (q (w 0x4b435986bd020e 0x13240b4818d0476 0x10ac447401d803a 0x75c0d883a6803f) (w 0x154402585d5003a 0x223c2d682710546 0x7600f86290a72 0x1cf438687550f69)) (q (w 0x21fa098c5d5025b 0xaf404e8039043e 0x105c06984c902d2 0xe602d814b066a) (w 0x8e445180370b75 0xce2bd82910066 0xde32d82350371 0x11740d282eb0065))))) (q (q (q (q (w 0x105c01c80c70e4a 0x1d5c264848b02d2 0xcd40a587a10ff6 0xce02d8037030e) (w 0x41c190830d1029 0x19bc3158813036a 0x11a423388530cea 0xcd402d80330902)) (q (w 0x16b43d0870d0f6a 0x13240b4857b0a72 0x223c2c784290262 0x12ac08040338baa) (w 0x1c940a5805b013a 0x31c2ea870d0f6a 0x5fc00181a30522 0xadc45c81ed0132))) (q (q (w 0x15a42b881610d76 0x1174202849f094a 0x75c261850d09d2 0x10a431484a70066) (w 0x223c00e81d30b1e 0x42c08b4033803e 0x33c09e845d034a 0x1d5c205846f0e7a)) (q (w 0x2742558102806f 0x18240804039857a 0xadc2b780c7012a 0x171c0e781630592) (w 0x1c9422e81a50216 0x134c02d80370072 0x1d5c38687b50296 0x3140eb85d502d2)))) (q (q (q (w 0x10a4019804b09be 0x7c00e81d30b1e 0x179c314888f0816 0x8ec06a8662803b) (w 0x7e3c7870d0f6a 0x17ac019c405093d 0xb5c04940378a1a 0x17ec46a86ad0386)) (q (w 0x1a5c029864f0c22 0x52c11d8411082e 0x1ab2049c33501aa 0xaf404e80970bee) (w 0x2661408364812f 0x6140a8807300f1 0x12402b81c10dde 0x6940e782290132))) (q (q (w 0x11bc04b872508ba 0x6440c780930902 0x7c2638335030e 0x1d0c27a840b0f6a) (w 0x52c3fd875703ae 0x74c215870d01aa 0x7e447801d0c42 0xaf404e827d0d59)) (q (w 0x10a400f40738476 0x77200fc5d5111e 0x1c941eb83b10662 0x8cc04e85430a92) (w 0x15c30886ef0d5a 0x143420884170d2e 0x167203cc0d50296 0x27403986ad0a9a)))))))) (q (q (q (q (q (q (q (w 0x3fc160409381aa 0x1c9422e8081021e 0x1e4232846f0126 0x14e406b840b066a) (w 0x3fa03cc70d0f6a 0x24e15882c10b4a 0x7c21485d500f1 0x10ac31081d309ea)) (q (w 0x70200fc88f003a 0x66418181850082 0x2fc05981cf0452 0x117408981a503fa) (w 0x75c2bd80730e4a 0x162c31081d309ea 0x106215870d0eae 0x101407f85a50561))) (q (q (w 0x14342a2841b0a5e 0x1c3406a804080e7 0x1cc215862103a6 0x223c00e801f0096) (w 0x17a00ec5e70baa 0x7e02c827b0ab2 0x1c3200ec01d1055 0x120404c40418856)) (q (w 0xcd402d882100b3 0x2304177405f81aa 0x157400f40798202 0x10a43da401f81ea) (w 0x25a02fc05f012f 0x50c447805f099a 0x17e00e80c10e4a 0x17422b845b02ad)))) (q (q (q (w 0x130429785310c5a 0x104204bc757097e 0x207404b832f00b2 0x40403c8607030e) (w 0x1ed43f6805b09a6 0x203426f842900e6 0x223c06a805f0fe6 0x7406087250286)) (q (w 0x16602c841680bf 0xa3c20382cd1079 0x4b402c80c702e6 0x30439281430eae) (w 0x1fcc19a84c5052a 0x16c00e853709be 0x1e3c2c784290f6a 0x1043b2888f00be))) (q (q (w 0x1754415888f0856 0x7140c3801e8083 0x12402b86ef0466 0xcd40a184c700b2) (w 0x1c9438687ed01aa 0x13d441987f30f6a 0x24e42b180370baa 0x13d4310842b1166)) (q (w 0xa74214891b0182 0x1dc4478041003a 0x1baa01bc4b5003b 0x116c417404187a2) (w 0x17e049805988ae 0xcd43b185bf1069 0x16fc25b4093898e 0x25e08084170c0e))))) (q (q (q (q (w 0xcd400fc0d5003d 0x9940df4099831a 0x23c04e811a8167 0x3162158036817f) (w 0x154401f818d0fb1 0x9c43b782a302d2 0x1574116403f8ebe 0x137c2988279097e)) (q (w 0x181c3ec8823103a 0x1e40808187031a 0xb3401e871b0282 0x35402d803f0182) (w 0x1f9416e80c50e06 0x1d2401b875f1056 0xfe2c4801d0fae 0x1042067c01d0fc9))) (q (q (w 0x1ae419a81af0b7e 0x34e32688b70c96 0x1f6405f803b04b1 0x193442c860f01a6) (w 0x15ec11d88d50c92 0x35413880370ede 0xee16e801d0e06 0xcac0c380b30811)) (q (w 0x16ec0618335003e 0x15942b382290fb2 0x21cc01e85510ac2 0x33c01d829d059a) (w 0x16243eb874909ea 0xdc01f842b0e06 0x24a00fc01d0f52 0x207443d88e70aba)))) (q (q (q (w 0xadc35986ab0bf6 0x742db85bb0256 0xfe245857b0b02 0x214c0d7821d0779) (w 0x188c33786b7036a 0x16c15b85b1012a 0x2ce2b5833502d2 0x24c047855d01c5)) (q (w 0x17ec40e887b0812 0xd8435986ab0612 0x2cc2de85090256 0x122c19a803f0ad6) (w 0x15ec2c0805b003a 0x25418488be807f 0x12fc2b78203065e 0x694085853102c6))) (q (q (w 0x23c04e82b70e36 0x1f6426f80350b8e 0x163c3a4876f007e 0x1ea4215870300b6) (w 0x1e0c3f286210ebe 0xdc3eb882b003e 0xcd404b4093803a 0x4a40a087d9018e)) (q (w 0xa5401e871b09be 0x25e06082cd0a6e 0x1c0c02d87e50126 0x18842c7875f0856) (w 0xdc415801f0f06 0x7e00e87a90e92 0x6343ec84df123d 0x1c6c0a082ef030e)))))) (q (q (q (q (q (w 0x35406082cd007a 0x1d2401b82dd0076 0x74062870300b6 0x2741118066807b) (w 0x188c01a8215036a 0xfc04a87d90c12 0x15ac3a4876f02d2 0x1c0c02d85bd056e)) (q (w 0x1d7c01e8783018a 0x144c2db85610ad2 0x1ea43eb801f0fca 0xf43c18097003a) (w 0x1d2401b875f00b6 0x31438185690fca 0x7c28985b70ac2 0xd600e87a90fae))) (q (q (w 0x13d43c188730075 0x158406280350c42 0xdc28985b70fca 0x7c00e87d70f52) (w 0x27407d80fc803f 0x20aa01ac0d50282 0xb8c13c401f803e 0x15741f1830d0fca)) (q (w 0x12fc197866911d2 0x19c426f852f02ca 0x1f64411881d07aa 0x61c0c686070c1a) (w 0xdc02d80790202 0x16241d087db0f2a 0x74062870301aa 0x1c0c01a876e807b)))) (q (q (q (w 0x202a01fc01d018a 0x165c00c85b50452 0xfc14e8873080e 0x50401e875f09ea) (w 0x1d2401b80c50e06 0x7422e871b00b2 0x5040b480388033 0x9a42d98574807b)) (q (w 0x137c20384030352 0x1dbc29b8295048a 0x1d7c381805b007a 0x1e0c310858f0856) (w 0x1c6c3eb80370032 0x7c415801d08ba 0x1efa00cc01d0f52 0x17ac12e84c30ad2))) (q (q (w 0x7e274850d0562 0x16c25281610071 0x10ac38184050282 0x1d7c274850d0ede) (w 0xe600f845d0e36 0x1e40c688cb0fb1 0x1e0c0a0805b01aa 0xe421585370e06)) (q (w 0x1d7c00f845d0e36 0x64274850d0f52 0x21ca01cc01d006e 0xd43b788550ac6) (w 0x1e0c04087030e36 0xe4310805f0856 0x743a4803709d2 0xdc214882b0032))))) (q (q (q (q (w 0x1e0c01d80ce8033 0x18842a8842b053a 0x134c3ef87d90ebe 0xdc00e84cf098e) (w 0x232c00f40398032 0x13543ec87df0a1a 0x17a01dc75f099a 0xec41587490102)) (q (w 0x20ac2b18800807b 0xd43b7817910e6 0x10ac381803d0e36 0x1f5c01d89370f06) (w 0x131401b801d0072 0x10a43d440198032 0x6601b801d0032 0x5c00c836d0f71))) (q (q (w 0x13342c480988033 0xd611581d8803b 0xf6c1ca8391093d 0x404d8626806f) (w 0x7ca000c61b0c3e 0x134c187863f0aba 0x22341fe403982d2 0xf605787fa8077)) (q (w 0x1f5201fc5d50f71 0xc3c41840598ba2 0xffc28485f280bf 0x19e42088130b7a) (w 0x162c24684d90975 0x206271837680f3 0x24e3c080170efd 0x108a04ac4d90945)))) (q (q (q (w 0x176c3e280f90032 0x156409240978f72 0x57c26040998072 0x174c3a6409b82b6) (w 0x1434013409d8eae 0x56c00688ae804f 0xccc1af400d82be 0x13ac21e40af8586)) (q (w 0x9fa059c15f02b2 0x26205fc15f02b2 0x174c3ab4099814a 0x30e43c84948183) (w 0xfca062c5d30d3d 0x33e26084bb0426 0x216439580a91105 0x6448e40d39082))) (q (q (w 0x35e3ea87e501ab 0x1f1c40380e38842 0x3ee2ed87e481eb 0x1f52083c50f093d) (w 0x1654447410b81aa 0x30a07ac7e501ea 0x238c1ff82b70ab2 0x30e2be88411026)) (q (w 0x25206fc3c101bd 0x84403c4095891a 0xa8a03cc48d101a 0x149a087c599084e) (w 0x18c4474411387ae 0x45e24584cd0962 0x19208dc33906c5 0x15742fc80d10316))))))) (q (q (q (q (q (q (w 0x45409040658aa6 0x4862878452822b 0x4ae029804d0db9 0x5d2096c21707e5) (w 0x18fa098c48d09ba 0xd2448541378ab2 0x1a410d413d8b22 0x10241cd85010872)) (q (w 0x2d4126849f02f6 0x164418f80d907d6 0x123409e82430cfe 0x24342ee880481b3) (w 0x5ec25081f50a22 0x195a0a1c4db091a 0x58c10d81d907e2 0x16443a9850100d2))) (q (q (w 0xa0c09684bc8293 0x9142c8808b04d2 0x9841538286829f 0xfbc0438089029e) (w 0x55612285910aea 0x91413482850be1 0x56c131849282b7 0xabc15983f3097a)) (q (w 0x7640aa856b0556 0x22414841558b22 0x5dc2d582170aea 0x128c0aa81d5033a) (w 0xdec1bf831d0a1e 0x9142c887530292 0x4f4121867f01b2 0x3660a184db091a)))) (q (q (q (w 0x6740bb82170521 0x1d440a741438b22 0xed4153801306a6 0x12342c886d70522) (w 0xfac2b5800b048a 0xfc4044808707de 0xa9c14182688293 0x1a4009414f848a)) (q (w 0xe6419480698a02 0xb1c13084a30942 0x12342c8808b0d1a 0xfac2b581d1000a) (w 0x22e1f8808907de 0x22c0a781490979 0x21e2468591010e 0x3bc009875106a5))) (q (q (w 0x12f414883b50c8e 0xabc2d4800b0dae 0x123412280870aea 0x1a2045c1d50b22) (w 0x22d425184a10732 0x2d4042868d04c6 0x16a4157808b02b6 0x15d408685a70556)) (q (w 0x12342c881d1010e 0x177430e4069848a 0x12840fa8511121a 0x6740ec817b1162) (w 0x21e0348011091a 0x98c25085110259 0x50c148828d03b2 0x1a40088245010a))))) (q (q (q (q (w 0x21c25e86d7076a 0x9b2042c591091a 0x22e0bd84a103ea 0x2d628385a50025) (w 0x16ac1bf836b0b89 0x2241a98575016a 0x76448f814301de 0x12f41da80850116)) (q (w 0x4403480870dae 0x91424685910016 0x90c45a87288017 0x173400a401182fa) (w 0x16ec494849e80d3 0xfcc316850d0106 0x12f4022834f0286 0x164409e819f0dae))) (q (q (w 0x21624688b1048a 0x21432980170d81 0x9c3a640858016 0x1d4c043c1590182) (w 0x14d41a986d68113 0x9b4316819d02ee 0xc0be8243116a 0x216122848d010a)) (q (w 0xb445a813d0601 0x12340bd808b0946 0x10c2045c00b048a 0x1b5c02382950526) (w 0x12342c8813d033e 0x17243cd4047848a 0x3be33f8537016b 0x21400580470d3e)))) (q (q (q (w 0x4414a8430808f 0x123402380b90486 0x17243a74011848a 0x11e3ab80890a6e) (w 0x2cc00640118022 0x3a006c0c10e9a 0x15d41f480ff020e 0xd4c0228291055e)) (q (w 0xd040ec82450972 0x44006848d02c6 0x19fa042c52f0b22 0x67c0be80f5016a) (w 0x128c09983008113 0x143429b80888167 0x13040cf80b307ea 0x34246800b010a))) (q (q (w 0x215c24f85910022 0x214260819f0166 0x44006800b091a 0x5f405940858b22) (w 0x12f425d819f0606 0x44006800b091a 0x31435440898b22 0x191a05ac0b302fa)) (q (w 0x67c36b80450286 0x2c122848d016a 0x2242c88011001a 0x143403480d8801b) (w 0x90c18f80f5093e 0x2240068085027a 0x2c246801107ea 0x12ec0778600801b)))))) (q (q (q (q (q (w 0xc0c1be83850106 0x2cc05a817d02f6 0x341f385750016 0x11c2c8848d048a) (w 0x16441a8890a8023 0xb1c2978500808b 0xc9413684a10012 0x1234180802d10ae)) (q (w 0x180428680ee805b 0x5f4062837d0d52 0x23b401684a3093e 0x26c0ce808b03b2) (w 0x9142c884c10976 0x3402280110016 0x16c4280402d891a 0x7642ba819d123e))) (q (q (w 0x9b400488ed07da 0x128c25088b5064a 0x1644045830302fa 0x114008800b048a) (w 0xb41a58347091a 0x2fc3cf400b801a 0xd1c005800702b2 0x340228011005a)) (q (w 0xfb4461400b891a 0x13643ad8880801b 0x1c02005c00b09ae 0x1f42008c6ff002e) (w 0x9a016c7c3002e 0x9e28684530b3e 0x11625384d900f1 0x17a023c5d501a9)))) (q (q (q (w 0x1584040405f8af2 0x18e111806280d3 0xc4203cc0a50185 0x206081810101a2) (w 0x134176831111e1 0x46a026c08100a6 0x2bc33c81670256 0x2062a983df07c2)) (q (w 0x14602a814700a1 0xe4345855b0881 0xe605281690132 0xff41ef83e10245) (w 0x5ac0b3405587f6 0x23a42ac80650746 0x204c33881250fd6 0x1824306844f1082))) (q (q (w 0x134c0a081030e96 0x37a032c05b061e 0x8c401a408387be 0x21606888de806b) (w 0x8ec15e865504b1 0x81a045c0a90113 0x7fc295818f03de 0x643e4409985ca)) (q (w 0x108400c87808137 0x36127800c8153 0x4c403480270561 0x162c087818100d3) (w 0x2a4049873f09b2 0x9e013801e8167 0x2a405988730302 0x24a054c4d90b16))))) (q (q (q (q (w 0x1e0a049c429084a 0x1e32049c0930152 0x9a049c093126a 0x2c03b8073014e) (w 0x176c2ea88091276 0xae409740738126 0x25e04b86fe8153 0x2c31080210061)) (q (w 0x2ce2e587e48043 0x135403d80db0dd5 0x1ee43d48037014a 0x8643af87df0e06) (w 0x211c0ec847f02ee 0x146400485a507da 0x1c5c213809d091a 0x9421284210052))) (q (q (w 0x2c20d81f102fe 0xd2c19784d9012a 0x135403140378166 0x1ee43d486eb014a) (w 0x1ec3af87df0e06 0x8dc06782730772 0xdc26084bb033a 0x5fc2108025084a)) (q (w 0x2540b0802903e2 0x1c5c246858b0836 0xa626c84270016 0x18443c882f70205) (w 0x16c05286750cde 0xafc04140378ebe 0x21043c883ff07f6 0x106423181410c46)))) (q (q (q (w 0xd8c19784c1030e 0x16c26a8037024e 0x1ea4112857d014a 0x1d7c3ef87030f72) (w 0x162c21284210f2a 0xa418484d9091a 0x2c38b8427007a 0x2ca014c09300e6)) (q (w 0x5c3e4403780e6 0xa404d8036807b 0xcc010402980e6 0x1234286801f014e) (w 0xa4499800b09b2 0x24c49d80730126 0x182422180668017 0x7e2bc81030e96))) (q (q (w 0x1c5a010c0770fbd 0x643f140298056 0xde00c89328067 0x109c3d480390e05) (w 0x1f2421087b9084a 0x18e00587d7006e 0x18e031892d0ebd 0x1e0c03185370e2d)) (q (w 0x1c32031c82b09be 0x1fb4033c7b50072 0x176c03140738eca 0x20e0e9806280f7) (w 0x175403940939276 0x154414c809300c6 0x137c04185370e2e 0x18c1b6800b1056))))))))) (q (q (q (q (q (q (q (w 0x640e5400b8842 0x18a049c0630107 0x2c04988090baa 0x109404189408017) (w 0x1ec031800b0107 0x14bc1a584be8017 0x1f9400b893e80c7 0x24e2c5887280f7)) (q (w 0x11203dc07b0fa9 0xc2436f81210c02 0x29e213807a813b 0x32059c4270e19) (w 0x14640558157000a 0x73c0ea8535109e 0xdec0564005891a 0x123432383f30312))) (q (q (w 0x13640228005004e 0xfd400582710b16 0x109c039400580f6 0x69c07d8809000a) (w 0x1b7a002c25100f6 0x55a006c3090836 0x1bbc39e87a3023e 0x1d2c3528057019a)) (q (w 0x1740cc891e80e7 0x216c0398443034a 0x1d5c15b82bd0e4a 0x1e8c0ab405d814a) (w 0x8cc089873d0742 0x1bbc06687a70e4a 0x1ab402686650d86 0x190c304886f0196)))) (q (q (q (w 0x1b7c02e881b11e6 0x52c40480690fda 0x1d0c2c580a50bb6 0x1ec1fa87fb0eae) (w 0x1d94495880309ce 0x2cc00587b5000a 0x2472002c7e500f6 0x20ac29885c30062)) (q (w 0xac02283f50eae 0x1ec20580a70e1a 0x1763f280050e2e 0x162c00288730e2d) (w 0x17602e876509ce 0x762039c4d90125 0x20ac298809d11da 0x2540f8851704be))) (q (q (w 0x16c3368309001a 0x136402280730eca 0x1ec3ab858b091a 0x1c943da80050e2e) (w 0x29c38687e500ba 0x1d942738872801b 0x29c386800d0056 0x162c00287170fca)) (q (w 0x1ec212807b0816 0x1f1c210810a800b 0x1754002c7e5000a 0xae2e78004801b) (w 0x1201ec03d0f71 0x26a022c00b05ba 0x1c0c01587e3084e 0x1ce01587e280bb))))) (q (q (q (q (w 0x4202ec00d00b9 0x192008c42d084a 0x22f41774065813e 0x12ec0c3856f00f7) (w 0x640394093897e 0x1bac0a38092812b 0xecc398811f08f6 0x10ec2978063030e)) (q (w 0x1c6c0a98319105e 0x9c02d87d700ca 0x10943ed875f0f52 0x6402280050f92) (w 0x137c439802b0fc6 0x17407c800b0b16 0xae41587b90e2e 0xac21080950f91))) (q (q (w 0x343d4402b801a 0x175404d4045884a 0x116002804500c7 0x7e430480010329) (w 0x1d0c0a0808901a6 0x18c0024001814a 0xd5c034802680c7 0x21c0318421008a)) (q (w 0x108401f40279056 0x15c2ab403f80c6 0xa6c37581a5028e 0x1d2407c843b023e) (w 0x20bc22f801a80cb 0x6e3a487a300ca 0x32406880011111 0x50406988270c92)))) (q (q (q (w 0x794398801b0e36 0x160c11d84a705ba 0x17540d3857d014a 0x1084022858b061e) (w 0x9c4151803f00c6 0x154401582510016 0x9c027805d01f2 0x66c2fb81708003)) (q (w 0x4dc438400b80a6 0x403b401b82de 0x6002800101ee 0x1ca002c0a10015) (w 0x1c5a000c00d0002 0xd4011400b853a 0x8e05b8716801b 0x1c5a013c5210e2d))) (q (q (w 0x9ac38b402b84ce 0x1161348716807f 0x1c5a027c2950e2d 0x9b438b405d8176) (w 0x196137871680c7 0x1c5a034c0bd0e2d 0xa4c38b40738162 0x2261228716810f)) (q (w 0x1c5a049c2470e2d 0x9440bf4095858a 0x2861308716813b 0x1c5a053c2cf0e2d) (w 0x243438b40ab90d6 0x2c62e18716815b 0x1c5a05ac8990e2d 0x57438b40b78db6)))))) (q (q (q (q (q (w 0x2f609487168177 0x1c5a05fc0ed0e2d 0x115438b40c182a6 0x31616587168187) (w 0x1c5a066c3190e2d 0x242438b40b98172 0x3461288720819f 0x1c5a069c2510ded)) (q (w 0x43de40d59126 0x5c4a040d98f86 0x36e13e80fc802f 0x15f442c88410075) (w 0x37e0e587c88077 0x175a02cc01900b1 0x294065409b8136 0x3be2e7801681db))) (q (q (w 0x202016c0590059 0x14140928053089e 0x21ec46c886f0206 0x1acc35586b10c22) (w 0x27c187848b098e 0x166263805e80a7 0x13a425085690b71 0x2840f4405f8a1a)) (q (w 0xe0423040818062 0x11e4417409f86f6 0x4ec38140a188f6 0x1f8207dc6f30e62) (w 0x6b438140fd8136 0x33c49840ff8212 0x4e409f871b0fca 0x1cb41458732819f)))) (q (q (q (w 0x2e439a809702c2 0x421580b5085a 0x41406787390e4e 0x39c07280c701f2) (w 0x25e07480df01c2 0x25c074813f0135 0x1cf42ea8730812f 0x2ea04bc0e5012e)) (q (w 0x17443f0809b8b1e 0x2d604b87e5010e 0xf601e85cf1281 0xf421385d10fc1) (w 0xf63f280b500ba 0x8e0a280230121 0x21c04b809b111d 0x1baa011c03d0046))) (q (q (w 0x1c0a01ec6e90296 0x23d202ec147029a 0x21e01189070296 0x5405685df0085) (w 0x1a403980b100da 0xa3405e883d05d2 0x1f842c780270136 0x2b2048c0890e92)) (q (w 0x1b403080430f9e 0x1a406a80b1018a 0x26c14680bd107a 0x28c385858f004e) (w 0x4d404480910296 0xf407d80870232 0xa22013c02300ba 0x20f405880250896))))) (q (q (q (q (w 0x2dc022803f00d6 0x354364858f004b 0x46404480a30e16 0x163c0348024807f) (w 0x52c3a487e10616 0x9c07880eb007e 0x22407d805d007a 0x3fc0438023026a)) (q (w 0x241c38540258046 0x8e0118025009e 0x52c012804f0969 0x175434f40238046) (w 0x6406f4015802a 0x4621480108033 0x32012c05d0079 0x15fc04c4007800e))) (q (q (w 0x9e27a82f4801b 0xbd201ec4f105e9 0x8cc17a403f852e 0x11611482f48087) (w 0x272005c00b05e9 0xafc2bb405d834e 0x3c004801480c3 0x174c3f240098026)) (q (w 0x4e01e8598801f 0x1f9421580ef0f71 0xadc0b0805e807b 0x18412c825b0fc6) (w 0xf407e405f8476 0x9c2cc403d8816 0x1ddc05781e280c3 0x17202cc48b00b2)))) (q (q (q (w 0xf43e4402f805e 0x17603a8008807b 0x1e201ec03d0e05 0x24c015406d861e) (w 0x1e6079834c8057 0x2202bc057044d 0x22843e340878742 0x2463d180088113)) (q (w 0x544037805d00fd 0x1741e8800880bb 0x1d0202ec04300de 0xadc15d885b010e) (w 0x1240a8805c80df 0xae4206806e8093 0x28c0d281f7056e 0x40c02486ee80bb))) (q (q (w 0x190c3d1860f0196 0xc5c00d40498e7a 0x9640f280488037 0x8ec02e8587014a) (w 0x1ed43fd87f30e1a 0x109c01f87430f1e 0x163401384250b32 0x1214447857d0002)) (q (w 0x111422180770baa 0x126447836f0892 0x12402ec5d50111 0x12649f888f0842) (w 0x127a025c0010095 0xac42b4879d005e 0x75c017c4e90a1a 0x28c22181a5039e))))))) (q (q (q (q (q (q (w 0x1754033406f9282 0x174213806f084a 0x223c03b841d07ea 0x1ee2024c0490bb6) (w 0x19e024805d8842 0xbe01780390fad 0x1bac40d85f701d9 0x1be42d8113056e)) (q (w 0x3b4263806d0c11 0xf4428686eb0fae 0x2429985470a86 0x79439887a300de) (w 0x9c022803f0f06 0x73c2c6802f00c2 0x15fc21287a9034a 0x28c00087d90fca))) (q (q (w 0x9c2138702804f 0x9e3f2844301ee 0x19a022c58703c9 0x1244998049004e) (w 0x13a42b480dc804f 0xe428a87d70b6e 0xbe21287a9005e 0x44408e40679056)) (q (w 0x4ac0e481df0c26 0x1854154810300ae 0x22c06488230c1e 0xb7406d863b0c86) (w 0x1e0c11d80451036 0x109403087a9007e 0x1e542be858d0a72 0x20ac15e80010fb2)))) (q (q (q (w 0x11443f187e500ce 0x1c6c07f8703088e 0x12402e80d30886 0x1243f08427004e) (w 0x116051850a804f 0x1f201ac0a30069 0x193c2fd87b30152 0x34433240498476)) (q (w 0xec47040578f72 0x29415e814100bb 0x1f5c01c87b880cf 0xeb40f2847680db) (w 0xf7c24384ad0baa 0xd6c1ac835d0ab2 0x40c1fd83fd0d42 0x1a8c35b886f009a))) (q (q (w 0x206c01d86430c12 0x1d0c0a5836d0afa 0x2941b6404d8b0e 0xafc1b4404d809a) (w 0x12c02682b70062 0x18401f81d28097 0x102c210804b0b1a 0x24438d404b913e)) (q (w 0xd743f180670226 0x14a419984ad0b9e 0x1542ac80430742 0x2141fd83fd0dd6) (w 0x21ec307886f01da 0x17c398863b0c86 0x15fc3ed84e903ca 0x10e2be80010fb2))))) (q (q (q (q (w 0x10c3c1803f074d 0x1f943d487b901a2 0x6ac2c684210096 0x1f1c052805c8087) (w 0x52c01882b70baa 0x24fc210804300b6 0x1042a0404b913e 0x24304853301da)) (q (w 0x11422f84590076 0xc4286802f056e 0x16c033871b09d2 0x34449887b90f52) (w 0x108402587e50f72 0x1cba017c1ab0086 0x1a943a2868b0e32 0xaec15c80050cca))) (q (q (w 0x13411d80a50dbe 0x1ed43c787c70fda 0x1d0c2ea87f30ff6 0x42058061007e) (w 0xbc210814b0b1a 0x340b68048800b 0x6c31f864f10f6 0xb7434586830d0e)) (q (w 0xc3c2bf80d10476 0x1e0c02b848b098e 0x1f643ca87db0f72 0xfc3eb87e50f52) (w 0xbc2c6800100c2 0x160d580050842 0x1fb2006c421060d 0x17543da87c70072)))) (q (q (q (w 0x20ac002802f001a 0x1b200dc027060e 0x343d48005005e 0x9c183882b0036) (w 0x14381886d000b 0xc1c2138307084a 0x37a006c019000b 0x15a43ce4005800a)) (q (w 0x34498401b8562 0x11c002400d8baa 0x1400687e4800b 0x11ec03c400591ee) (w 0x9e2108866801b 0x4e002800b0025 0x6601380191281 0x23dc40340278b9e))) (q (q (w 0x173c0718027005f 0x444a040198032 0x1f043b581e88023 0x1400889410032) (w 0x37c213886c8023 0x176c4478011002e 0x9e041888e8023 0x1f1c1aa82dd00f5)) (q (w 0x10dc3db83290006 0x158c2b7809f072e 0x52c0c6801d00b6 0x2c3ce801b094a) (w 0xc40f48081014e 0x3643dd87a50f8a 0x13a42ca80010922 0xaa001c0050032)))))) (q (q (q (q (q (w 0x4a00ec005012a 0xc00b80df0b1a 0xe6184874a8057 0x29c252844311fa) (w 0xc428680810036 0x13a407c80191012 0x17543da805b000a 0xe001814b0056)) (q (w 0x14740a5805b0071 0x29c00584a50886 0x7a428680810036 0x1dfc3be878d0062) (w 0x3e400c80270006 0x1444784e90022 0xe2f085550bb6 0x1ee2008c01701bd))) (q (q (w 0x18a013c0030032 0x14032402b800a 0xee00280a68073 0x2fa01fc0050155) (w 0x140604041800a 0x11600280c28087 0xa2023c0050199 0x140394029800a)) (q (w 0x12e002804e8093 0x202026c00500d1 0x14005404f800a 0x1600280228017) (w 0x37c011c4270969 0x1c0c0018027002e 0x8c01e40178006 0x5e00b873b0006)))) (q (q (q (w 0x240407f83090aad 0x16c01d84a50036 0x4c3d48031009e 0x1ee407c850d084a) (w 0x24c4274858d0032 0x5c3ef88f70fc2 0x3ec0e640138006 0x1f9200bc0f90e62)) (q (w 0xda009c0030026 0xc00987c90006 0x6e02680148027 0xc3f285d30025) (w 0x4e2ec80108007 0xc0258593074d 0x1784010c02110ce 0x2502007c021001e))) (q (q (w 0x173c0078019005a 0xe9c3e04021805e 0x84025858f0032 0x173c00840238006) (w 0x8e2e9800f0046 0x12c2c783a71005 0xe01080230006 0x6600c80230f8d)) (q (w 0x3c00c80130005 0x3e024801a8007 0x21ec33884c700b1 0x1634030882a8027) (w 0x663d5800b01be 0x540358115000d 0x1eaa003c151001e 0x10843d54015884e))))) (q (q (q (q (w 0x114006800e8037 0xaa006c03b0fee 0x31c047841f0ae6 0x941118051003e) (w 0xc38187d70dd6 0x3cc04680708043 0x5441e88075000e 0x284197800d0042)) (q (w 0x5c08b81610082 0x2402d830f1136 0x109402380430f52 0x6342e787e30076) (w 0x1f7c2c6804b0f06 0x43ec857f0992 0x6c3dc85790f56 0x175400a87030fae))) (q (q (w 0x3a003c0030032 0xe4010803500e2 0x284197801d001a 0x226c00b811702c2) (w 0x1ea4004805b061e 0xec21280470086 0x16340c685cf0fc6 0x1f642bf84c90fbe)) (q (w 0x1ee42bc87ab0002 0x5438187d70036 0x2600180190baa 0xec01f808f003d) (w 0x16c18785cf0fc6 0x1e0c00284250f52 0x5438180070012 0x1f5c264801b0f72)))) (q (q (q (w 0x643d580010fb2 0x4a002c0030baa 0x181c3068447089e 0x16c2e781030e96) (w 0x15e4480830f00a6 0x108421287b90f52 0x1c6c00a870301fe 0x1e543eb8019000a)) (q (w 0x17543ec857f0fb6 0x600187ab0002 0x37c00085391049 0x62e785d50066) (w 0x18403b400581ea 0x14008858d0016 0x43f285db10ce 0x1f9401480b2800b))) (w 0xc00288670816 0x80d70002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h28 h32 h64 h108 h112 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751260 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4163,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),(R Z2143 u44 44),Z3359⟩,⟨Z405,Z1369,(R u64 Z2443 64),Z3696⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3930⟩,⟨Z931,(R u101 Z1895 101),(R u57 Z3011 57),Z4055⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1193 32),(R u108 Z2252 108),Z3508⟩,⟨Z473,Z1440,(R Z2589 u122 122),Z3757⟩,⟨Z718,Z1754,Z2803,Z3957⟩,⟨Z983,Z1958,(R u57 Z3117 57),(R Z4101 u127 127)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),Z2325,Z3568⟩,⟨Z504,Z1517,Z2644,Z3811⟩,⟨(R u32 Z789 32),Z1791,(R Z2906 u128 128),Z3992⟩,⟨Z1038,Z2017,(R u64 Z3221 64),Z4120⟩⟩,⟨⟨Z173,Z1325,(R Z2377 u112 112),Z3637⟩,⟨Z541,(R u32 Z1563 32),Z2679,Z3875⟩,⟨Z883,(R Z1840 u44 44),(R u121 Z2935 121),Z4026⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u64 (R u32 Z3284 32) 64),(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4167 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3433⟩,⟨(R u65 Z447 65),Z1389,Z2488,Z3713⟩,⟨(R u108 Z606 108),Z1712,Z2753,Z3936⟩,⟨Z941,(R u37 Z1908 37),(R u57 Z3015 57),Z4059⟩⟩,⟨⟨(R u65 Z67 65),Z1215,(R u108 Z2263 108),Z3514⟩,⟨Z478,(R u85 Z1481 85),Z2604,Z3763⟩,⟨Z747,Z1760,Z2823,Z3964⟩,⟨Z990,(R u37 Z1969 37),(R u121 Z3150 121),(R Z4105 u112 112)⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2340,Z3574⟩,⟨Z515,Z1536,Z2651,Z3823⟩,⟨Z795,Z1801,(R Z2911 u128 128),(R Z4000 u112 112)⟩,⟨(R u21 Z1046 21),Z2028,(R u64 Z3265 64),(R Z4124 u112 112)⟩⟩,⟨⟨Z184,(R Z1337 u122 122),Z2387,Z3649⟩,⟨Z548,Z1591,Z2684,Z3895⟩,⟨Z898,Z1845,(R u121 Z2939 121),Z4038⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),Z3319,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1167 85),(R Z2192 u44 44),Z3439⟩,⟨Z460,Z1393,Z2541,Z3719⟩,⟨(R Z644 u5 5),Z1727,Z2792,Z3944⟩,⟨Z956,(R u101 Z1932 101),(R u121 Z3040 121),Z4082⟩⟩,⟨⟨Z87,Z1224,(R u108 Z2273 108),Z3521⟩,⟨Z491,(R u85 Z1490 85),Z2618,Z3782⟩,⟨Z775,Z1770,Z2839,(R Z3972 u112 112)⟩,⟨(R Z1013 u28 28),(R u101 Z1987 101),Z3193,Z4111⟩⟩,⟨⟨Z155,Z1288,Z2348,Z3601⟩,⟨Z520,Z1546,Z2660,Z3833⟩,⟨Z805,Z1811,(R u57 Z2920 57),Z4013⟩,⟨(R u85 Z1062 85),Z2047,(R u64 (R u32 Z3271 32) 64),Z4130⟩⟩,⟨⟨Z331,Z1341,Z2394,Z3656⟩,⟨Z555,(R u32 Z1609 32),Z2688,Z3918⟩,⟨Z906,(R u108 Z1855 108),(R u121 Z2943 121),Z4042⟩,⟨(R u85 Z1109 85),(R u121 Z2109 121),Z3327,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R u108 Z2198 108),Z3488⟩,⟨Z469,Z1430,Z2565,Z3742⟩,⟨Z671,Z1734,Z2796,Z3951⟩,⟨Z969,(R u101 Z1937 101),(R (R Z3100 u122 122) u128 128),Z4096⟩⟩,⟨⟨(R u1 Z102 1),Z1235,(R u101 Z2310 101),Z3546⟩,⟨Z499,(R u32 Z1501 32),Z2639,Z3789⟩,⟨(R u32 Z780 32),Z1775,Z2859,Z3978⟩,⟨Z1020,(R u101 Z2000 101),(R (R Z3206 u122 122) u128 128),(R Z4115 u112 112)⟩⟩,⟨⟨Z160,(R Z1311 u28 28),Z2365,Z3619⟩,⟨Z531,(R u32 Z1558 32),Z2675,Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),Z1822,(R u57 Z2926 57),Z4017⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2056,(R u64 (R u32 Z3279 32) 64),(R Z4134 u112 112)⟩⟩,⟨⟨Z400,(R Z1364 u28 28),Z2421,Z3665⟩,⟨Z565,(R u32 (R Z1627 u28 28) 32),(R u37 (R u21 Z2710 21) 37),Z3924⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R u57 Z2954 57),Z4048⟩,⟨(R u21 Z1130 21),(R Z2138 u44 44),Z3337,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4164 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),(R u108 Z2144 108),Z3412⟩,⟨(R u1 Z408 1),Z1372,(R u64 Z2449 64),Z3707⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),(R Z3931 u112 112)⟩,⟨Z932,(R u101 Z1896 101),(R u57 Z3012 57),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1199 32),(R u108 Z2253 108),Z3509⟩,⟨Z474,(R Z1441 u96 96),(R Z2591 u122 122),Z3759⟩,⟨Z719,Z1755,Z2804,Z3959⟩,⟨Z985,(R u37 Z1959 37),(R u57 Z3124 57),(R Z4102 u127 127)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2329,Z3569⟩,⟨Z505,Z1525,Z2645,Z3813⟩,⟨Z790,Z1797,(R Z2907 u128 128),Z3996⟩,⟨Z1039,Z2022,Z3227,Z4121⟩⟩,⟨⟨Z175,Z1328,(R Z2379 u112 112),Z3639⟩,⟨Z543,Z1566,Z2680,Z3881⟩,⟨Z894,(R Z1842 u44 44),(R u121 Z2936 121),Z4032⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),(R u64 Z3285 64),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),Z2170,Z3434⟩,⟨(R u65 Z450 65),Z1390,(R u57 Z2490 57),Z3715⟩,⟨(R u108 Z610 108),Z1723,Z2777,Z3937⟩,⟨Z944,(R u37 Z1910 37),(R u121 Z3027 121),Z4061⟩⟩,⟨⟨(R u65 Z69 65),Z1218,(R u108 Z2265 108),Z3515⟩,⟨Z479,(R u85 Z1482 85),Z2607,Z3775⟩,⟨Z771,Z1761,Z2824,Z3968⟩,⟨Z992,(R u37 Z1970 37),(R Z3155 u127 127),Z4106⟩⟩,⟨⟨Z149,(R u121 Z1274 121),Z2341,Z3577⟩,⟨Z516,Z1543,Z2653,Z3824⟩,⟨(R u32 Z796 32),Z1808,(R u57 Z2914 57),Z4008⟩,⟨(R u21 Z1050 21),Z2030,(R u64 Z3266 64),Z4125⟩⟩,⟨⟨Z284,(R Z1338 u122 122),Z2388,Z3651⟩,⟨Z550,Z1596,Z2685,(R Z3909 u112 112)⟩,⟨Z899,(R u108 Z1846 108),(R u121 Z2940 121),Z4039⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),Z3321,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1168 85),(R Z2193 u44 44),Z3445⟩,⟨Z462,Z1423,Z2551,Z3721⟩,⟨Z645,Z1729,Z2793,Z3945⟩,⟨Z957,(R u101 Z1933 101),(R u121 Z3041 121),Z4084⟩⟩,⟨⟨Z88,Z1227,Z2276,Z3524⟩,⟨Z492,(R u85 Z1493 85),Z2619,Z3783⟩,⟨Z776,Z1771,Z2842,Z3973⟩,⟨(R Z1014 u28 28),(R u101 Z1995 101),Z3194,Z4112⟩⟩,⟨⟨Z156,Z1296,Z2353,Z3613⟩,⟨Z521,(R Z1547 u96 96),Z2663,Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,(R u57 Z2921 57),Z4014⟩,⟨(R u85 Z1064 85),Z2049,(R u64 (R u32 Z3273 32) 64),Z4131⟩⟩,⟨⟨Z334,Z1358,Z2399,Z3658⟩,⟨Z556,(R u64 (R u32 Z1610 32) 64),Z2690,Z3919⟩,⟨Z920,Z1867,(R u121 Z2944 121),Z4043⟩,⟨(R u85 Z1110 85),Z2112,Z3328,(R Z4153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1180,(R u108 Z2200 108),Z3500⟩,⟨Z470,Z1434,Z2567,Z3746⟩,⟨Z678,Z1735,Z2797,(R Z3952 u112 112)⟩,⟨Z971,(R u101 Z1939 101),Z3105,Z4098⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1239 57),(R u101 Z2313 101),Z3563⟩,⟨Z501,(R u32 Z1511 32),Z2641,Z3791⟩,⟨(R u32 Z783 32),Z1782,Z2862,Z3979⟩,⟨Z1026,Z2009,(R (R Z3207 u122 122) u128 128),Z4116⟩⟩,⟨⟨Z161,(R Z1312 u28 28),Z2372,Z3620⟩,⟨Z532,(R u32 Z1559 32),Z2676,Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),Z1831,(R u57 Z2927 57),Z4023⟩,⟨Z1076,(R Z2058 u112 112),(R u64 (R u32 Z3280 32) 64),(R Z4135 u112 112)⟩⟩,⟨⟨Z402,(R Z1365 u28 28),Z2426,Z3666⟩,⟨Z570,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3927⟩,⟨Z927,(R u101 Z1889 101),(R u57 Z2955 57),(R Z4049 u127 127)⟩,⟨(R u21 Z1131 21),(R Z2139 u44 44),Z3339,(R Z4160 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4165,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u108 Z2154 108),Z3424⟩,⟨(R u65 Z434 65),Z1375,(R u64 Z2451 64),Z3708⟩,⟨(R u108 Z595 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3933⟩,⟨Z934,(R u101 Z1898 101),(R u57 Z3013 57),Z4057⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1200 32),(R u108 Z2257 108),Z3510⟩,⟨Z475,(R u21 Z1449 21),(R Z2593 u122 122),Z3760⟩,⟨Z720,Z1757,Z2806,(R Z3960 u127 127)⟩,⟨Z988,(R u37 Z1960 37),(R u121 Z3137 121),Z4103⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1265 121),Z2330,Z3570⟩,⟨Z508,Z1532,Z2647,Z3817⟩,⟨(R u32 Z793 32),Z1798,(R Z2909 u128 128),Z3998⟩,⟨Z1040,Z2023,Z3231,Z4122⟩⟩,⟨⟨Z177,Z1331,Z2382,Z3644⟩,⟨Z544,Z1571,Z2681,Z3885⟩,⟨Z896,(R Z1843 u44 44),(R u121 Z2937 121),(R Z4033 u127 127)⟩,⟨(R u21 Z1085 21),(R u57 Z2083 57),Z3317,(R (R Z4140 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1159 85),Z2188,Z3436⟩,⟨Z455,Z1391,(R u121 Z2516 121),Z3716⟩,⟨(R u108 Z611 108),Z1724,Z2790,(R Z3939 u127 127)⟩,⟨Z945,(R u37 Z1911 37),(R u121 Z3028 121),Z4063⟩⟩,⟨⟨(R u65 Z70 65),Z1220,(R u108 Z2269 108),Z3517⟩,⟨Z480,(R u85 Z1487 85),Z2615,Z3776⟩,⟨Z772,Z1763,Z2830,Z3969⟩,⟨Z1005,(R u37 Z1972 37),Z3158,Z4108⟩⟩,⟨⟨Z150,(R u121 Z1277 121),Z2342,Z3578⟩,⟨Z518,Z1544,Z2657,Z3825⟩,⟨(R u32 Z797 32),Z1809,(R u57 Z2917 57),Z4010⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2034,(R u64 Z3267 64),Z4128⟩⟩,⟨⟨Z287,(R Z1339 u122 122),Z2389,Z3652⟩,⟨Z551,(R (R Z1601 u96 96) u127 127),Z2686,Z3916⟩,⟨Z901,(R u108 Z1849 108),(R u121 Z2941 121),Z4040⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),Z3322,(R Z4147 u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1169 85),(R Z2194 u44 44),Z3456⟩,⟨Z463,Z1424,Z2562,Z3722⟩,⟨Z647,Z1730,Z2794,Z3947⟩,⟨Z959,(R u101 Z1934 101),Z3052,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1229 u96 96),(R u37 Z2278 37),Z3525⟩,⟨Z495,Z1496,Z2630,Z3784⟩,⟨Z777,Z1773,Z2851,Z3974⟩,⟨(R Z1015 u28 28),(R u101 Z1996 101),Z3204,(R Z4113 u127 127)⟩⟩,⟨⟨Z158,(R Z1309 u28 28),Z2354,Z3615⟩,⟨Z522,Z1553,Z2666,Z3840⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,(R u57 Z2922 57),(R Z4015 u127 127)⟩,⟨(R u85 Z1066 85),Z2050,(R u64 (R u32 Z3274 32) 64),(R Z4132 u127 127)⟩⟩,⟨⟨Z335,(R Z1362 u28 28),Z2401,Z3660⟩,⟨Z557,(R u64 (R u32 Z1615 32) 64),Z2691,Z3921⟩,⟨Z922,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),Z4046⟩,⟨(R u85 Z1111 85),Z2117,Z3331,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,(R u108 Z2203 108),Z3501⟩,⟨Z471,Z1435,Z2586,Z3749⟩,⟨Z692,Z1750,Z2799,Z3955⟩,⟨Z980,(R u101 Z1941 101),(R u57 Z3111 57),Z4099⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1242 57),(R u101 Z2317 101),Z3564⟩,⟨Z502,(R u32 Z1512 32),Z2642,Z3792⟩,⟨Z784,Z1785,Z2863,(R Z3980 u127 127)⟩,⟨Z1030,Z2011,(R (R Z3210 u122 122) u128 128),Z4117⟩⟩,⟨⟨Z162,(R Z1314 u28 28),Z2374,Z3632⟩,⟨Z533,(R u32 Z1560 32),Z2677,Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),Z1834,(R u57 Z2928 57),Z4024⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),(R u64 (R u32 Z3282 32) 64),(R Z4136 u112 112)⟩⟩,⟨⟨Z403,(R Z1366 u28 28),(R (R Z2429 u112 112) u127 127),Z3668⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3928⟩,⟨Z929,(R u101 Z1890 101),(R u57 Z2956 57),Z4053⟩,⟨(R u21 Z1133 21),(R Z2140 u44 44),Z3341,(R Z4161 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1154,(R u108 Z2156 108),Z3432⟩,⟨(R u65 Z441 65),Z1388,(R Z2457 u44 44),Z3712⟩,⟨(R u108 Z601 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3935⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57),Z4058⟩⟩,⟨⟨(R u65 Z65 65),Z1205,(R u108 Z2259 108),Z3512⟩,⟨Z477,(R u85 Z1475 85),Z2594,Z3761⟩,⟨Z721,Z1758,Z2813,Z3962⟩,⟨Z989,(R u37 Z1961 37),(R u121 Z3138 121),Z4104⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),Z2336,Z3572⟩,⟨Z512,Z1533,Z2650,Z3820⟩,⟨(R u32 Z794 32),Z1799,(R Z2910 u128 128),(R Z3999 u112 112)⟩,⟨Z1041,Z2024,Z3237,(R Z4123 u127 127)⟩⟩,⟨⟨Z181,(R Z1336 u122 122),Z2383,Z3645⟩,⟨Z546,Z1572,Z2682,Z3892⟩,⟨Z897,(R Z1844 u44 44),(R u121 Z2938 121),Z4034⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z3318,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),(R Z2191 u44 44),Z3437⟩,⟨Z459,Z1392,Z2537,Z3718⟩,⟨Z612,Z1726,Z2791,Z3940⟩,⟨Z954,(R u37 Z1913 37),(R u121 Z3029 121),(R Z4064 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),Z1221,(R (R u108 Z2271 108) u112 112),Z3519⟩,⟨Z488,(R u85 Z1488 85),Z2616,Z3780⟩,⟨Z773,Z1765,Z2838,Z3971⟩,⟨(R Z1011 u28 28),(R u101 Z1985 101),Z3192,Z4110⟩⟩,⟨⟨Z151,Z1282,Z2347,Z3579⟩,⟨Z519,Z1545,Z2659,Z3830⟩,⟨Z804,Z1810,(R u57 Z2918 57),Z4012⟩,⟨(R u85 Z1060 85),Z2043,(R u64 (R u32 Z3268 32) 64),Z4129⟩⟩,⟨⟨Z288,(R Z1340 u122 122),Z2392,Z3653⟩,⟨Z554,(R (R Z1603 u96 96) u127 127),Z2687,(R Z3917 u127 127)⟩,⟨Z903,(R u108 Z1853 108),(R u121 Z2942 121),(R Z4041 u112 112)⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),Z3325,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R Z2195 u44 44),Z3463⟩,⟨Z466,Z1429,Z2563,Z3724⟩,⟨Z648,Z1732,Z2795,Z3949⟩,⟨Z962,(R u101 Z1936 101),(R u108 Z3088 108),(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1230 u96 96),(R u101 Z2304 101),Z3540⟩,⟨Z497,Z1500,Z2636,Z3786⟩,⟨Z778,Z1774,(R Z2856 u127 127),Z3975⟩,⟨Z1017,(R u101 Z1997 101),(R (R Z3205 u122 122) u128 128),Z4114⟩⟩,⟨⟨Z159,(R Z1310 u28 28),Z2361,Z3616⟩,⟨Z528,(R u32 Z1554 32),Z2674,Z3841⟩,⟨(R u21 (R u1 Z849 1) 21),Z1818,(R u57 Z2923 57),(R Z4016 u127 127)⟩,⟨(R u85 Z1068 85),Z2053,(R u64 (R u32 Z3277 32) 64),(R Z4133 u112 112)⟩⟩,⟨⟨Z393,(R Z1363 u28 28),Z2408,Z3661⟩,⟨Z558,(R u64 (R u32 Z1622 32) 64),Z2693,Z3923⟩,⟨Z923,(R u37 Z1880 37),(R u57 Z2953 57),Z4047⟩,⟨Z1129,Z2135,Z3335,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1187 32),Z2222,Z3505⟩,⟨Z472,Z1436,(R Z2588 u122 122),Z3756⟩,⟨Z706,Z1752,Z2802,Z3956⟩,⟨Z982,Z1957,(R u57 Z3112 57),Z4100⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R u101 Z2320 101),Z3566⟩,⟨Z503,(R u32 Z1513 32),Z2643,Z3810⟩,⟨(R u32 Z787 32),Z1788,Z2888,Z3986⟩,⟨Z1037,Z2016,(R u64 Z3219 64),Z4119⟩⟩,⟨⟨Z164,Z1316,Z2375,Z3635⟩,⟨Z539,(R u32 Z1562 32),Z2678,Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1839 u44 44),(R u57 Z2929 57),(R Z4025 u112 112)⟩,⟨(R u21 Z1079 21),(R u57 Z2070 57),(R u64 (R u32 Z3283 32) 64),(R Z4137 u112 112)⟩⟩,⟨⟨Z404,Z1367,Z2439,Z3670⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3929⟩,⟨Z930,(R u101 Z1891 101),(R u57 Z3010 57),Z4054⟩,⟨(R u21 Z1141 21),(R Z2141 u44 44),Z3351,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
