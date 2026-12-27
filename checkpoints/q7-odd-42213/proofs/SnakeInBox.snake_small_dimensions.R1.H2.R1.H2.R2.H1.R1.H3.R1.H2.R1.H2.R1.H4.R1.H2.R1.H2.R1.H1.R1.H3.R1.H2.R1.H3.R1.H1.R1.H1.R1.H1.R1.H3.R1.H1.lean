import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1561413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (lf 8191210140077751713934) (lf 106115691307167) (lf 140202699579551)) (node (node (lf 43432789811215) (lf 100066027552796) (lf 43432789811215) (lf 43432789811215)) (lf 1333091880531165192) (lf 1679437) (lf 958515)) (node (lf 117108525670533) (lf 3959873587) (lf 14430134419) (lf 140204578824415)) (node (lf 17044376608787) (lf 12819325107) (lf 51133398294557) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (lf 53330676293661) (lf 11806208975238779502624) (lf 141302345490593)) (node (node (lf 114910844559497) (lf 139648580960286) (lf 114910844559497) (lf 114910844559497)) (lf 7315234853) (lf 15906611405) (lf 8389566517)) (node (lf 47832446984211) (lf 101716973740181) (lf 990910679573217476) (lf 1157564759124213952)) (node (lf 85835946946058649289785356) (lf 68723839311917) (lf 123709890977949) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 88521223381137) (lf 9445602264933595545760) (lf 1958055)) (node (node (lf 12013723795) (lf 139650862661696) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 14027448463) (lf 17114833147)) (node (lf 100615985488019) (lf 11437512780695877238806) (lf 972895731106496662) (lf 3457297)) (node (lf 121508719730837) (lf 106115557073053) (lf 9298167940976811278492) (lf 3408201))) (node (node (node (lf 73733) (lf 105562780467216) (lf 73733) (lf 73733)) (lf 99517413499013) (lf 118211393151111) (lf 17114718415)) (node (lf 46732801122309) (lf 401453) (lf 6510223377) (lf 141304224522429)) (node (lf 10330320810210796666888) (lf 12416639129) (lf 6241869907) (lf 3391773)) (node (lf 122608365609119) (lf 35738356211743) (lf 69825364418591) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 53328528793629) (lf 140200551866551) (lf 9371954918371161129118)) (node (node (lf 96217938927759) (lf 123155772080156) (lf 96217938927759) (lf 96217938927759)) (lf 385069) (lf 6241755205) (lf 1007699)) (node (lf 7822122132367603810436) (lf 12148170899) (lf 46734814781461) (lf 1153061708313116862)) (node (lf 10404369013426501156891) (lf 16845856923) (lf 53332555767837) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 53330676293649) (lf 1441187618913386528) (lf 123709890896033)) (node (node (lf 7674638256168252850316) (lf 1474612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 1695823) (lf 7986667575)) (node (lf 84022336846697872777953286) (lf 846777897163571348) (lf 990910679573102740) (lf 3227907)) (node (lf 86322065875085) (lf 68723570810909) (lf 123709890928845) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 123705863938193) (lf 1613893) (lf 1941613)) (node (node (lf 29138736029715) (lf 138552693194836) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 16040714383) (lf 17114816699)) (node (lf 118208171532423) (lf 100617327796375) (lf 14564384981) (lf 3211543)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 69825498701915) (lf 3162443))) (node (node (node (lf 204809) (lf 85772107743256) (lf 204809) (lf 204809)) (lf 1368103) (lf 5436399685) (lf 139654017433774)) (node (lf 99516071190675) (lf 401425) (lf 123159329751184) (lf 1139548160517701820)) (node (lf 1261025489527668744) (lf 12953526425) (lf 104576584825608357357961242) (lf 3227941)) (node (lf 105014032031887) (lf 69823350956063) (lf 123710025195679) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 35736342749201) (lf 140200551833759) (lf 1585320401457348688)) (node (node (lf 927837190414786694) (lf 98966650126366) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433773) (lf 100344827939109294114897932) (lf 2056419)) (node (lf 30238247673875) (lf 1482805) (lf 12544200348022960848916) (lf 141304359002305)) (node (lf 120407194837147) (lf 35738222026781) (lf 68725718556749) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677910173) (lf 106115557171377) (lf 9445746397716005191840)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 7449731143) (lf 1777849)) (node (lf 100615582834835) (lf 1499191) (lf 12617996332616565440534) (lf 3326211)) (node (lf 121508719730843) (lf 106115557187741) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 7084274890716363292816) (lf 117111747289221) (lf 139104127393965)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 663631) (lf 68727329366077)) (node (lf 7895918115861830975622) (lf 828762948696850582) (lf 14564384921) (lf 3408153)) (node (lf 1302559) (lf 9298023808194401697964) (lf 53332690001951) (lf 3293515))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 180324605132808) (lf 202317522370640)) (node (lf 117110136283283) (lf 105564995961004) (lf 6107603027) (lf 69827243532351)) (node (lf 101715094446217) (lf 4094124083) (lf 14967070931) (lf 3309863)) (node (lf 122606218043535) (lf 69823216672815) (lf 140202833862863) (lf 3440987)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 35736342732825) (lf 9371810785588751483038) (lf 1585320401457250336)) (node (node (lf 97316511015053) (lf 117658348077086) (lf 97316511015053) (lf 97316511015053)) (lf 1417261) (lf 14027432077) (lf 1859763)) (node (lf 47830836387863) (lf 11363716799950764785700) (lf 121510330785989) (lf 17249050849)) (node (lf 981886983952621714) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 123705863954585) (lf 141300197695665) (lf 2900067)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 100949364644900102929432590) (lf 8389615707)) (node (lf 118208171548823) (lf 34638307581975) (lf 122610110881991) (lf 3514795)) (node (lf 121506840682637) (lf 139100906021021) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 1677795335) (lf 83572547584016) (lf 1677795335) (lf 1677795335)) (lf 1351717) (lf 5839118407) (lf 8523735119)) (node (node (lf 46732801155093) (lf 2064508) (lf 46732801155093) (lf 46732801155093)) (lf 4362477615) (lf 6510223437) (lf 14020088513050675216444)) (node (lf 18143619768341) (lf 101717107974297) (lf 15101272217) (lf 3522841)) (node (lf 105014166282395) (lf 35738356244535) (lf 69825364451415) (lf 3375445))) (node (node (node (lf 112710479093893) (lf 1245208) (lf 112710479093893) (lf 112710479093893)) (lf 3288653861) (lf 1695949) (lf 202317387923504)) (node (lf 99516071190661) (lf 1466419) (lf 14430150867) (lf 14093884496544902398014)) (node (lf 7969822186296669536392) (lf 12819341499) (lf 53332555817045) (lf 3457321)) (node (lf 8191075032088930599054) (lf 140200686117051) (lf 122610245099679) (lf 3277149))))) (node (node (node (node (node (lf 141838207991812) (lf 3440993) (lf 141838207991812) (lf 141838207991812)) (lf 1318945) (lf 140200686117039) (lf 140202699514015)) (node (node (lf 9961593105863934074886) (lf 105563585773596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 162730271342600) (lf 5436448837) (lf 1007735)) (node (lf 117110136348821) (lf 3691405331) (lf 14698569875) (lf 1153061709118554334)) (node (lf 32437673631771) (lf 12819325083) (lf 68725718605853) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (lf 35736342700049) (lf 1441187619047702576) (lf 123709890961617)) (node (node (lf 6493974569610265067656) (lf 100067638165556) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 14832738445) (lf 7852433461)) (node (lf 30238650327047) (lf 103916265447573) (lf 990910679573217428) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 139103053766869) (lf 3244349))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 106113677893785) (lf 9445602264933595480224) (lf 1630375)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 14966972615) (lf 16980599003)) (node (lf 118208171532435) (lf 11437512784544503480342) (lf 999917878962077846) (lf 3358995)) (node (lf 121508719730829) (lf 139101174472877) (lf 9298154428528259072156) (lf 3424585))) (node (node (node (lf 1677860873) (lf 116557896908816) (lf 1677860873) (lf 1677860873)) (lf 12081004709) (lf 13893165191) (lf 17114718383)) (node (lf 83417800140907063963435012) (lf 4362477613) (lf 123709085573265) (lf 1153060609606910172)) (node (lf 1261025489527685140) (lf 106115288703129) (lf 6376087635) (lf 3490077)) (node (lf 87421577519247) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3539285)))) (node (node (node (node (lf 9798992004) (lf 3539297) (lf 9798992004) (lf 9798992004)) (lf 18144022437905) (lf 140200551866527) (lf 9371950412022486253726)) (node (node (lf 113810124972175) (lf 1277980) (lf 113810124972175) (lf 113810124972175)) (lf 483373) (lf 7315497029) (lf 1007667)) (node (lf 7822230218758660702340) (lf 12550856883) (lf 51132995510293) (lf 1148555359906676926)) (node (lf 10404369013426501148690) (lf 9224227824150620029082) (lf 68725987057741) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (lf 87046201075363972919820304) (lf 106115691421881) (lf 141302345474209)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 5436465223) (lf 2105561)) (node (lf 84023517438318590189256710) (lf 828761849185206420) (lf 1761367) (lf 3252619)) (node (lf 121506572230805) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 123708011454621) (lf 5704884293) (lf 8389501005)) (node (node (lf 46730922074131) (lf 139652204838996) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 8781650092566125265038) (lf 16846119099)) (node (lf 118209782210711) (lf 105015642742935) (lf 119311441764505) (lf 3277079)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 53332690034719) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 3691372583) (lf 4765294601) (lf 7449976913)) (node (lf 117108257235091) (lf 4362477585) (lf 123159329734800) (lf 1153060608667254972)) (node (lf 119307817394327) (lf 864792845495992472) (lf 14967087323) (lf 3309861)) (node (lf 122606218076303) (lf 34638576148511) (lf 123710025162959) (lf 3473751)))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 53328528793617) (lf 140200551768223) (lf 12986944728738600452128)) (node (node (lf 927837191354310790) (lf 100066161770526) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532077) (lf 14027432133) (lf 2056403)) (node (lf 47830433718291) (lf 33538661834773) (lf 12544308438262509879316) (lf 17249067233)) (node (lf 120407060603027) (lf 68723839311931) (lf 68725718556701) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 123705863954589) (lf 106115557171361) (lf 9445746397716005126304)) (node (node (lf 1812111379) (lf 1490998) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 5302181903) (lf 17181638840)) (node (lf 118207768879251) (lf 34638307680295) (lf 12618104422856248672278) (lf 3350935)) (node (lf 88521223348365) (lf 139101174472891) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8264866511433774596240) (lf 13691822212) (lf 16913375404)) (node (node (lf 46731190542357) (lf 1835104) (lf 46731190542357) (lf 46731190542357)) (lf 16040452239) (lf 6510223439) (lf 68726792364093)) (node (lf 7896026202252887867526) (lf 855785096552431766) (lf 15101272277) (lf 3424537)) (node (lf 52231030431771) (lf 9298023808194401632412) (lf 69825498701903) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 116558433779736) (lf 86321394720901) (lf 86321394720901)) (lf 11745419399) (lf 180325276237832) (lf 1657385143260282928)) (node (lf 86321931657349) (lf 97318457409680) (lf 5704933395) (lf 69826438225983)) (node (lf 6789122479188201341064) (lf 8254890043) (lf 14967070875) (lf 3375401)) (node (lf 122608365592727) (lf 69823216672799) (lf 123710025097375) (lf 3490139)))) (node (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 53328528777241) (lf 1581121) (lf 1585320401323032608)) (node (node (lf 97316510998665) (lf 123155906297886) (lf 97316510998665) (lf 97316510998665)) (lf 3288703013) (lf 14832738501) (lf 1728691)) (node (lf 30238247673863) (lf 11363716799950764785684) (lf 117112149942421) (lf 17249050817)) (node (lf 1286173) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 106113677910161) (lf 141300197695649) (lf 1958115)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 14027448519) (lf 8389615675)) (node (lf 100615582834823) (lf 11437260579116744491030) (lf 122610110881943) (lf 3547567)) (node (lf 121508719763613) (lf 106115557138605) (lf 139103053652125) (lf 3227975))) (node (node (node (lf 73735) (lf 85771570872336) (lf 73735) (lf 73735)) (lf 3557138469) (lf 5839052807) (lf 8523735087)) (node (node (lf 29139004465157) (lf 2080894) (lf 29139004465157) (lf 29139004465157)) (lf 401455) (lf 794705) (lf 14020088513050138345532)) (node (lf 13745439023113) (lf 12416639157) (lf 1008925627905638552) (lf 3277083)) (node (lf 122606352326811) (lf 35738356244511) (lf 52232909938719) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (lf 2617548809) (lf 1794253) (lf 974965)) (node (lf 117108257235077) (lf 3691421747) (lf 14698586323) (lf 14093884496544365527102)) (node (lf 7969822190145161576584) (lf 12685107379) (lf 68725987057755) (lf 3506473)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 140202699612319) (lf 3211615))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (lf 18144022470681) (lf 140200686117023) (lf 9371954918371161194702)) (node (node (lf 87420906365063) (lf 116558702215196) (lf 87420906365063) (lf 87420906365063)) (lf 162730942447624) (lf 6241787981) (lf 974931)) (node (lf 117110136283269) (lf 12282405043) (lf 1744981) (lf 1153061709118554302)) (node (lf 50029859676187) (lf 16845889723) (lf 53332555767885) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (lf 53328528744465) (lf 1441187619047702560) (lf 123709890961569)) (node (node (lf 7674566190327676371080) (lf 116560312827956) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 15906480269) (lf 8523800663)) (node (lf 47832447049751) (lf 101716973625493) (lf 972894631594852500) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 33538661785629) (lf 121510733455517) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (lf 123705863938201) (lf 9445602264933327044768) (lf 16040648871)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 16040845519) (lf 16980598971)) (node (lf 118209782145171) (lf 105015777091735) (lf 999917328870719638) (lf 3178773)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 1826911) (lf 3457353))) (node (node (node (lf 1677860873) (lf 123154966773776) (lf 1677860873) (lf 1677860873)) (lf 11544076420) (lf 14430036103) (lf 16040714415)) (node (lf 83418980732527781374738436) (lf 4362477585) (lf 123709085556881) (lf 1153060609606910140)) (node (lf 1261021641035644936) (lf 12953526453) (lf 6376087579) (lf 3522847)) (node (lf 105014032031895) (lf 35738356146207) (lf 123710025195735) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 35736342749209) (lf 105015642808479) (lf 1843297)) (node (node (lf 113810124955783) (lf 138548935098396) (lf 113810124955783) (lf 113810124955783)) (lf 483375) (lf 7315628109) (lf 679987)) (node (lf 1237015) (lf 12282388627) (lf 64327135043605) (lf 17249067261)) (node (lf 87421711769747) (lf 1548349) (lf 53332555702301) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (lf 88521357631641) (lf 106115691421873) (lf 9445746397716005191888)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 6376005711) (lf 2105529)) (node (lf 84023517546408279781031942) (lf 846776247694688404) (lf 52232641372183) (lf 3260675)) (node (lf 103914386186381) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 106113677861009) (lf 5704818693) (lf 8389500973)) (node (node (lf 29139004465171) (lf 123159664394326) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1712209) (lf 1144052860663316666)) (node (lf 118209782145159) (lf 855785096552530086) (lf 15101272279) (lf 3326231)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 53332690001999) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 3691307015) (lf 5436399625) (lf 7449976881)) (node (lf 99516339626131) (lf 106114751783057) (lf 1728595) (lf 2089087)) (node (lf 101715631349909) (lf 1531963) (lf 16846135515) (lf 3211559)) (node (lf 122608365592731) (lf 69823216705591) (lf 140202833862871) (lf 3490135)))) (node (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (lf 53330676293663) (lf 7084410014100092207262) (lf 1585320401457348640)) (node (node (lf 1187857) (lf 105563719991326) (lf 1187857) (lf 1187857)) (lf 1532079) (lf 14832771277) (lf 2056371)) (node (lf 17044108140551) (lf 33538661720085) (lf 12544308434414017740820) (lf 17249067201)) (node (lf 102815008776339) (lf 33539064504349) (lf 68725718491165) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 141300197728433) (lf 9445746397715736690848)) (node (node (lf 82814444134824463330082835) (lf 139650191573046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218125) (lf 7449862223) (lf 2056315)) (node (lf 87421443301511) (lf 34638307680279) (lf 12618104419007622332438) (lf 3416479)) (node (lf 103914654638229) (lf 103916399665309) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 8265006124671624773784) (lf 14228693124) (lf 15906472108)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715618958) (lf 6510223437) (lf 14020088513050675347548)) (node (lf 7896026205551422750854) (lf 855784546461073558) (lf 123709622493337) (lf 3473689)) (node (lf 86441664369572614550798358) (lf 9298010295745849426076) (lf 53332689936415) (lf 3440973))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 12282290311) (lf 180325276221448) (lf 1657385143260282928)) (node (lf 99516339658901) (lf 105564995960976) (lf 6107619411) (lf 14093884496544902529118)) (node (lf 7969714099905612644488) (lf 8254873627) (lf 9224371956933029675162) (lf 3408169)) (node (lf 122608365592719) (lf 106115691405495) (lf 140202833862815) (lf 3178845)))) (node (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (lf 35736342732817) (lf 35738356260897) (lf 141302345490653)) (node (node (lf 114908697043081) (lf 1294366) (lf 114908697043081) (lf 114908697043081)) (lf 7315267629) (lf 15906480325) (lf 137454121795762)) (node (lf 47830433718279) (lf 11363716796102272647188) (lf 121510599237781) (lf 141304224555201)) (node (lf 33537051025429) (lf 68723839311925) (lf 123709890978005) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 123705863954577) (lf 7121298999747529801888) (lf 1859751)) (node (node (lf 14161191059) (lf 1572928) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 14966989007) (lf 8523833435)) (node (lf 118207768879239) (lf 11437512784544503578662) (lf 999917878962176198) (lf 3383707)) (node (lf 103914386137229) (lf 106115557138589) (lf 9298167940976811344076) (lf 3342663))) (node (node (node (lf 1677795333) (lf 86871082516496) (lf 1677795333) (lf 1677795333)) (lf 3557072901) (lf 1468220762757849094) (lf 69826438094895)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 4362477615) (lf 6510223377) (lf 14020088509751603462204)) (node (lf 18143619751945) (lf 106115288719513) (lf 1794139) (lf 3293467)) (node (lf 122606352326807) (lf 69823350956091) (lf 69825364451359) (lf 3424597))) (node (node (node (lf 918828892453707908) (lf 86871887822876) (lf 918828892453707908) (lf 918828892453707908)) (lf 1333091880531165192) (lf 1794255) (lf 1007733)) (node (lf 117110136316053) (lf 3959857203) (lf 14295916691) (lf 14093884494345342271550)) (node (lf 7969822190145161560200) (lf 12685107355) (lf 53332555816989) (lf 3522857)) (node (lf 8191210140627843104910) (lf 106115691372703) (lf 140202699579599) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 35736342749213) (lf 105015911309471) (lf 8265145767599913156766)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 162730942431240) (lf 7315529805) (lf 974899)) (node (lf 6641530511650192507012) (lf 12550840499) (lf 51132995624981) (lf 1153061709118423230)) (node (lf 10404224882845128286226) (lf 12550824091) (lf 68725987057749) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (lf 53330676293657) (lf 1441187619047604256) (lf 141302345474257)) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 8707854109071898083468) (lf 8523800631)) (node (lf 47832446984199) (lf 846777897163571364) (lf 990909030104334484) (lf 3195139)) (node (lf 85837127663781805736230924) (lf 68723570810925) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 106113677893777) (lf 9445602263833815416992) (lf 130857051930790)) (node (node (lf 15944596496403) (lf 1736788) (lf 15944596496403) (lf 15944596496403)) (lf 11879702671) (lf 14966972559) (lf 17114816731)) (node (lf 100615985488007) (lf 105015642841255) (lf 123709622509781) (lf 3227925)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 53332690034775) (lf 3539273))) (node (node (node (lf 139273) (lf 1179664) (lf 139273) (lf 139273)) (lf 12080947332) (lf 117661570228358) (lf 140203773255855)) (node (lf 86321931657363) (lf 532529) (lf 123159329751244) (lf 1153060609606779068)) (node (lf 1261025489527685128) (lf 12416622745) (lf 8255135771) (lf 3211553)) (node (lf 122606218076311) (lf 69823350956079) (lf 140202833862875) (lf 3408215)))) (node (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (lf 53328528793625) (lf 140200551833775) (lf 53332690051105)) (node (node (lf 113811198828687) (lf 139648446742556) (lf 113811198828687) (lf 113811198828687)) (lf 163831125229612) (lf 7315496973) (lf 111830139851395718072385586)) (node (lf 17044108140563) (lf 12550824083) (lf 12544308438262509879364) (lf 141304359002337)) (node (lf 102815008792731) (lf 35738222026805) (lf 68725987057693) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (lf 88521357631633) (lf 141300197744801) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 6375989319) (lf 17248755897)) (node (lf 87421443301523) (lf 846777897163456660) (lf 12618104422856248672326) (lf 3293443)) (node (lf 121506572230797) (lf 106115557187765) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (lf 123708011454609) (lf 1459212463857246212) (lf 1639378441399271468)) (node (node (lf 46732801122323) (lf 1753174) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 6510223439) (lf 2072701)) (node (lf 6715326495144419672198) (lf 855785096552530070) (lf 123709622509721) (lf 3375385)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 69825498701911) (lf 3260747))) (node (node (node (lf 83572078723204) (lf 100065759117336) (lf 83572078723204) (lf 83572078723204)) (lf 1324087980348203014) (lf 180325276237892) (lf 7315529777)) (node (lf 117108525670547) (lf 106114751766673) (lf 5839167571) (lf 69827243663455)) (node (lf 119307817394325) (lf 4228358203) (lf 14832853147) (lf 3227943)) (node (lf 105014031999119) (lf 34638307647519) (lf 123710025162911) (lf 3539287)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 18143888220177) (lf 9371810785588751548590) (lf 12986944728738600452128)) (node (node (lf 82209907429036952849072136) (lf 116558836432926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12483674284) (lf 15906513101) (lf 1859795)) (node (lf 30238650343447) (lf 11363464594523139899412) (lf 12544308438262509764628) (lf 141304358772929)) (node (lf 981886983818403986) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 106113677910169) (lf 141300197728417) (lf 9445746396616225063072)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 7449731087) (lf 8523849851)) (node (lf 100615985504407) (lf 30239992635415) (lf 12618104422856248573974) (lf 3449251)) (node (lf 103914654638221) (lf 139100906021045) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 1677795335) (lf 3539327) (lf 1677795335) (lf 1677795335)) (lf 8265006124671624773776) (lf 1630279) (lf 1957999)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 663629) (lf 14020088513050675347516)) (node (lf 1253401) (lf 106115288719541) (lf 14564368537) (lf 3490073)) (node (lf 86441664369572614550798350) (lf 1564735) (lf 69825498701855) (lf 3359055))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 100067236438150) (lf 181425459019852) (lf 202317522141232)) (node (lf 117108525703317) (lf 105564995944592) (lf 5839151123) (lf 14093884496544902529086)) (node (lf 7969822190145161576596) (lf 94905178124558541550665754) (lf 1810525) (lf 3424553)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 140202699612375) (lf 3244381)))) (node (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (lf 53328528777233) (lf 35738356162593) (lf 123710025179297)) (node (node (lf 114910844559501) (lf 138549069316126) (lf 114910844559501) (lf 114910844559501)) (lf 4094009381) (lf 13758931085) (lf 8389566549)) (node (lf 47832447000599) (lf 11363716799950764670996) (lf 121510330671253) (lf 17248821441)) (node (lf 51129237069845) (lf 35738221912093) (lf 139103322218715) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 123708011454623) (lf 9445602264933595545776) (lf 1958087)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 16040730831) (lf 8523833403)) (node (lf 118209782161559) (lf 11437512784544503578646) (lf 999917878962176150) (lf 3244303)) (node (lf 121506572181645) (lf 139101174472885) (lf 8265136760400524181660) (lf 3375433))) (node (node (node (lf 1677795333) (lf 100065222246416) (lf 1677795333) (lf 1677795333)) (lf 1315079681447600132) (lf 14430101703) (lf 1648386740299874350)) (node (lf 46732801187861) (lf 4362477613) (lf 663569) (lf 141304224653501)) (node (lf 10330320810210796666888) (lf 12953526455) (lf 6376104027) (lf 3326235)) (node (lf 122606352326799) (lf 35738356211759) (lf 69825364418639) (lf 3473749))) (node (node (node (lf 17043571204103) (lf 98966515908636) (lf 17043571204103) (lf 17043571204103)) (lf 162730942447652) (lf 14631420108) (lf 958547)) (node (lf 99516339626117) (lf 3557187603) (lf 14698602707) (lf 141304358756543)) (node (lf 1269787) (lf 16845873339) (lf 68725718605909) (lf 3244331)) (node (lf 8191210140627843072142) (lf 140200686117047) (lf 122609976598687) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4c46fc8371005 0x9841e3832e91c3 0xc141a7426181fe 0x239635b86f891c7) (w 0x14ca473c6a707e6 0x1a2428748e989de 0x100c14b48eb8daa 0x1a2437c43f987f2)) (q (w 0x13c26548ed8d0a 0xb240cc85f303fe 0x14c2477c295058a 0x1f94298c5370d0a) (w 0x14de0b3874f0e7a 0xc6a478c5d10a61 0xbec35188f381b2 0x23de2fe853c91eb))) (q (q (w 0x1efc47cc84d0fc9 0x1e4a47ec53111f7 0x24063a788ff909a 0x240e17d8163067e) (w 0x175c473490581b2 0x2426420883e920f 0x243636a890b9002 0x9ac19e490f8c2a)) (q (w 0x1cac3bf828f07e2 0x244635380030e52 0x58a048c2d30121 0x1a4c3814913823e) (w 0x73c1be8198922b 0x23e43a74917838e 0x59c48dc5331233 0x1a2c19f491d80ca)))) (q (q (q (w 0x1ce4428879b0df2 0x247e3f487ed0e6e 0x2486343868d0a65 0x248e37186930a45) (w 0x494492c2fb067d 0x24a636086e2924f 0x24ae187830d082d 0x14fa496c4ef0a25)) (q (w 0x2134425492f8272 0x1be4499c83d1263 0x1adc35285e10db2 0x63407681c4926b) (w 0x4bc09a800a926f 0x178448f85329273 0x24ee35384ef024a 0x24f610c80d302bd))) (q (q (w 0x1b5449fc909103d 0x34418d49418ce2 0x23c608c88f09287 0x22ac456870d1251) (w 0xfdc20082969157 0x1d864208760928b 0x251e36087110dcd 0x1f624a4c0fd0a45)) (q (w 0x1eaa4a5c7e5109a 0x1c3445f494d9082 0x1c6c460494f8e2a 0x1f2a46ec94f11ba) (w 0x1b04373494f9076 0x254e1df894692a3 0x212c4aac84d0ffd 0x1a3a4acc61912af))))) (q (q (q (q (w 0x1e2a39ec73d1056 0x23fc3c3482b906e 0x2576208834e92b7 0x20044afc8410fb5) (w 0x25564aa87e492c3 0x1ec44b1c809100d 0x1e224b3c61912cb 0xdd40c54969929a)) (q (w 0x1e2418e43758ace 0x20dc3ee45678e6a 0x25b62f7853e92d7 0x14bc4b7c6890de9) (w 0x25ce36086e492e3 0x1ea24bac3e30df1 0x1c3c4a84977909a 0x25ee121887c92f3))) (q (q (w 0x1ea2094c7490251 0x8b40fb474991fe 0x15dc32486e892fb 0xc7c340831692ff) (w 0xc7e426881c862f 0x1f423b1c7390ec5 0xa3c23b87830ffa 0x260e18483289303)) (q (w 0x12ce25984b712e1 0x145a25bc3bf0dcd 0x1e12288c5110cfe 0x148a3c2c28f0e66) (w 0xf2c373497189f2 0x261e3628296930b 0x24ba4c4c3d7084d 0x8b40ba492f8c02)))) (q (q (q (w 0x26362dc85229317 0x18644c7c965084d 0x1d36399874c9323 0x1e224c9c2a5052d) (w 0x20243c749959082 0x145418e89978fc2 0x186a4ccc6a305f6 0xf2c194499b92c2)) (q (w 0x10262048296933b 0x109c4bbc9771095 0x145e4cd8516933f 0x1be24d0c8090fc1) (w 0x1a6c1a849a38d7a 0x269e3618574934b 0x14524d4c5770dcd 0x1e0c14749ab8d1a))) (q (q (w 0xc7e18f884a8f07 0x11fa425c5b31309 0x130c2b589ad8936 0x15d24d7c6350c6e) (w 0x14ca0c9c5030326 0x4cc00549b191da 0x163c0d349b3827a 0x2676182899c936b)) (q (w 0x26de12183c5088d 0x210a4dcc7490849 0x1b6418d882b9056 0x1a84068858f0752) (w 0x21b41ad886e9377 0xd841b388a2937b 0x161c46349bd937a 0x253441f49bf8db2)))))) (q (q (q (q (q (w 0x1dd24e0c425129b 0x1eb24e1c7891082 0x18124e2c777106e 0x7dc26185738ae6) (w 0x1a3418d49c783fe 0x272e41b87e89393 0xfa421349cd90a2 0x1f0a4e8c215139f)) (q (w 0x275640189d3906e 0x276630c89d788e6 0x1e5a4edc6c10e05 0x27764288797906e) (w 0x21624efc6f9067a 0x20d4394485980ce 0x278e001877f13c3 0x1dda4f2c3c9052d))) (q (q (w 0x15dc29349e7906e 0x27961db89e493d3 0x27843e649eb8652 0x18424f0c4770006) (w 0x20fc36c490d921a 0x242c36c49ed8e6a 0xc624f8c61b13df 0xc1419549f385f6)) (q (w 0x1a942e7852e93eb 0x1f6c42087c093ef 0x27ee1f1842693f3 0xcf24fec38d0651) (w 0x280635389ff85f6 0x280e1dc83cd052d 0x1864502c9570df1 0x105a503c3e90bae)))) (q (q (q (w 0x28260ff81f90706 0x30a398c7330e61 0xab414b47338612 0x238c1958329080e) (w 0x258c3084a0b860a 0x241c2eb8855141b 0x1fb640487ec920f 0x3b44c14a0f8f36)) (q (w 0xf5c35a86f89307 0x284e18582969423 0x144a500c3e31401 0x2856351858901be) (w 0x277a50bc6b70db1 0x1adc35385d707e6 0x286e26d86189433 0x287630a89650849))) (q (q (w 0x1b5250fc9610c29 0x144c3ee87371086 0x13bc354852e9443 0x28964b484249447) (w 0x136c30d4a278636 0x28ae4f786149453 0x249a516c9550c29 0x1b2414b49278d52)) (q (w 0x283e5078340945f 0x1d62518c64d0dad 0x28ce0b487598e76 0x111451ac3c11289) (w 0x59a51bc231088e 0x138430c4a39821a 0x28f6069887e9477 0x144451fc96b1085))))) (q (q (q (q (w 0x1a242894a418daa 0x1ce442187e10db2 0x1ce63c5878f0e6e 0x1ca639587290005) (w 0x1ce2395c38d11e9 0x1f7428947398d3e 0xc6c421868d0e6e 0x1cde34f87390db2)) (q (w 0x11c23c5c06302cd 0xe7439b47dd80d2 0x122c36a47e181b2 0x27f606289fc9487) (w 0x284e1388a13069d 0x1dda522c305064d 0x1cec3be477791be 0x1e7639d879c8efb))) (q (q (w 0x1a446fc4db08e5 0x29260c781ca948f 0x292e06c82fb0639 0xa3a3c8c73b0f21) (w 0xd6c4fa49e393c6 0x29364ea861a93eb 0x1a2c39cc7390635 0x36434f87e1073a)) (q (w 0x293e34f87388fc3 0x1b523bfc77f051d 0x1f6441e85130d12 0x1f3423b4a518d3e) (w 0xebe1d782968f9b 0x294e1e383b5052d 0x208a52ac94d0db9 0x295e4028823904a)))) (q (q (q (w 0x236a52cc61b0cf2 0x297646c8a5b8e1a 0x17ec52fc1910ae9 0x21043a84a618d8e) (w 0x1cec4144a638f12 0xca239dc7b30cf2 0x840374a658056 0x29a6156832894cf)) (q (w 0x29ae35180d90639 0x1a9c08b83f31209 0x1f1641287c494db 0x36451e4a6f8eaa) (w 0x29c65378168947b 0x29b2539c9f90a29 0xd6c5224a6d841e 0x29de3d6842694eb))) (q (q (w 0x237e0348a7111bd 0x220a538c35b11c5 0x1be253cc2270436 0x257c3a84a7b8d16) (w 0x143a53fc51514fb 0x1c8c0014a818b0a 0x1f6c28947238e4a 0x20943bc47258e6a)) (q (w 0x14d23edc7550ef3 0x1e445354a83941e 0x144c53e816294d7 0x2a1e08d8166950b) (w 0x1eb43a9c8370ea5 0x109c545c1631513 0x173c51689f6951b 0x2a3e3608704945b))))))) (q (q (q (q (q (q (w 0xcea548c4ef13ed 0xc7219dc3430d0e 0x13e429f434394c6 0x9dc18289ea9527) (w 0x2a56346853493d7 0x59a54bca8902cd 0x3540b44a9980d2 0x2a760c681c89537)) (q (w 0x2a7e18d868b0db1 0x1cd639a8789107e 0x1e2629889550c31 0x30a41fca6f02cd) (w 0x202a550c0ef031a 0x28ce30a80c51466 0x1a84423878f153d 0x2ac03b84e6953f))) (q (q (w 0x186a551c2410146 0x2a9e2138aa592ca 0x1dca554c06d0149 0x26323c9c793109a) (w 0xfcc49d4aab89fa 0x2ab60c881c89277 0x2852541c6a91505 0x266e27785891336)) (q (w 0x1a841d480df0e71 0x2e605c81f88e73 0x1bd2512ca250631 0x214436a86110cd6) (w 0x213441b883d0ffe 0x1a9454887e50fd2 0x1f962c386b70d42 0xe1e1c483870d39)))) (q (q (q (w 0x1fea1c4c5cf0fc9 0x2aa23f2c477129e 0xdf41e847e980e6 0xf460e382a706fb) (w 0x201c40487b10851 0xb9421447fb8c36 0xebe1dd83ae900f 0xc6a156c2ad07a5)) (q (w 0x1d2419d494f92b6 0x2a2c214495b884e 0x2a4627c85249517 0x2aa61d182190851) (w 0xada39cc5930e71 0xfa437c4aaf8c92 0x4dc1a74ab18bc2 0x28fc36c4ab386c2))) (q (q (w 0xea406f8593125a 0x1f6c0b44ab58d42 0xa1255bc069050a 0xbb41d74ab980d2) (w 0x220255dc4450882 0x164c496488181a6 0x2dc0844abd81a6 0x111c17783f8957f)) (q (w 0x15343594ac18882 0x2b1615283269587 0x2b1e15586e50d2a 0x144a047c08f03f9) (w 0x6144c04ac98b26 0xc7c33b41838306 0xc7e53e8160830b 0x1c7c565c5530d65))))) (q (q (q (q (w 0xa441498418959b 0x1c0028150959f 0x2b4e03a81ce95a3 0xbca56ac663052d) (w 0x111422082c9054e 0x27e64fc847495af 0x814069831f0a29 0x2b661bc83d2863f)) (q (w 0x29d256dc5eb0a79 0x1502532c30514ca 0x144a30fc5450c3e 0x2af24a5c8e91296) (w 0xf0414b4abd8d3e 0x17d43834add8762 0xc1c132832695bf 0x23ec2384ae18526))) (q (q (w 0x208641b882095c7 0xcaa572c81d0ced 0x2b9e07c817d0042 0x2b72574c5e111cd) (w 0x2bae222844707f6 0x18da576c5ef0c69 0x16843184aef8b62 0x19041a64af18bca)) (q (w 0xd42579c3ff0e0a 0x1aca57ac5410c86 0x7c0bb4af78e3e 0xde41564af982f6) (w 0xcba156c32b0652 0x20843e14afb81ea 0x19c26f84750cf2 0x208616184448f87)))) (q (q (q (w 0x2bf61dd83af128a 0x110422382ef1289 0x2c0604482d495ff 0xebc57e894505da) (w 0xcba57ecaff0776 0x1a541944b03877a 0x2c1e138834c960b 0x2c263248449094d)) (q (w 0xe2a585c3f5052d 0x27344744b0d831e 0x2c461ff834c961f 0x2c4e00f8021065d) (w 0xb2c1a5804d04ed 0x264e16289928697 0x4942f08b0f15d1 0xc1c4c94b0f8d52))) (q (q (w 0x2c562238329065e 0x19e258bc0fd0a49 0xc9a49fc6d5127e 0x112423a4b198d32) (w 0x2c7626f84749637 0x18da58fc4f9162d 0x1cc40014b21892e 0x2c8e2f685428e63)) (q (w 0x2c961fd88210699 0x1062593c27506a1 0xfa449a4b2986f2 0x10262078408926b) (w 0xd32595c29507a5 0x103c38282cd859a 0xb2c1a84b2d8d82 0x2ca4597c30511c6)))))) (q (q (q (q (q (w 0x29a41954b2991c6 0x2cc62f6853e94d3 0x2cce003800502a9 0x1eca59ac62b02f9) (w 0x102447147b38f6a 0x2ac44e68532966f 0x273635286b70bc2 0x2ca259cc2a505e1)) (q (w 0xc141948b2f1416 0x2cf61ff88e29677 0x2cfe1828b2d13c9 0x219a5a0c6410e11) (w 0x140844b4385d2 0x103c5834b458012 0x2d26026834c968f 0x150a5a5c40d160d))) (q (q (w 0x16ac2914b4d8c86 0xf0c1d98296969f 0x1a8c06f8ac88767 0xa4414a83d496a3) (w 0x2d4e34a870487ab 0x191a4a5c4ef1295 0x23ec2394b558cae 0x2d66011852496af)) (q (w 0x21825adc6410e09 0x1ed43b24b5d85d2 0x1ed631f87028ecb 0x191a558c6b71561) (w 0x2d863818b5f8d22 0x1ad419f83d70e0d 0xfa44cf4b638d16 0x4dc4ae499f9562)))) (q (q (q (w 0x102c3834ab1860a 0x11025b2ca2f052e 0x9925b3c3bf162a 0x242157c027055e) (w 0xd5c59e40918992 0x2ac61ac8ab0967b 0x292a58fc54b163d 0xd6c5324a4b8d46)) (q (w 0x1fa612087e894cb 0x25d25b4c36515ed 0x1a7c56449758d4e 0x2b1e1e48ac69593) (w 0x2bfa48fc6a7123d 0x177c2594aff8476 0x277e35389de8967 0x1f0a510c69f1441))) (q (q (w 0x1a944cf47c385d2 0x2bf611d8afc933f 0x23ba5b1c68316c5 0x2cbc50542c7858e) (w 0x1cbe397800291df 0xa393c7270005 0x1d0c05a40038e5a 0xa3e3c0828e816b)) (q (w 0x11da1bbc79f06ed 0x1f2c23b472d8f92 0x1e063e784768e87 0x11da3cfc7d108ed) (w 0x1f5424844778fa6 0x12e63eb84b88923 0x15a23e4c7f30ad1 0x203431c45698fe2))))) (q (q (q (q (w 0x1f3e40886388f97 0x1a3a31cc80f0c71 0x20bc34747d1905a 0x1f56419868e8fa7) (w 0x2d2347c8310d1d 0x213425c40b5909a 0xdde42083768973 0x1d023e8c8410fa1)) (q (w 0x20dc3e94741904a 0x1d5e40487568fa7 0x1cb23e4c8090f91 0x20ec393472d9072) (w 0x1d0e41d87428e4f 0x1da23a3c8350e8d 0x20d43b74769906a 0x1ee641a87b88edf))) (q (q (w 0x1f2a3ddc8350f75 0x206400147cb906a 0xa3e40c828e8007 0x1d723c0c8190f01) (w 0x1ff4397475d8ffa 0x1e7e3fe879e8e5f 0xd4a3afc7a70ebd 0x1a9425947a79426)) (q (w 0x1f5e10a8a068967 0x1082163c009058d 0x10861f089270e92 0x1fc617f82fd13c5) (w 0xcac534802104c9 0x10a439a87aa8fe7 0x37c351839b0b26 0xf84092833e8e6b)))) (q (q (q (w 0x20263ce833e8ffb 0x17c423f480d90ae 0xacc373480f8bce 0x1a4c40cc6551023) (w 0x148c2948825893a 0x20be2d5882d9246 0x1052418c409069d 0x1b044ed870705a2)) (q (w 0x13dc22d87289067 0x1b8a41ac5330a62 0x13f400548199032 0xbfc0c080b4906f) (w 0xbfe1cd84208303 0xf8417d894f124d 0x20e648f88e88843 0x110417682ef1615))) (q (q (w 0xfec222483b888e 0x210641d83b305da 0x1502426c2271451 0xe34214494f821a) (w 0xb1416780a2940f 0xc1c01583269417 0xb1414b8a1395c2 0x2d9c2238441158e)) (q (w 0xcbc15781ce958f 0x13cc27889e095c3 0x2dae26d84749617 0x14425b6c5871099) (w 0x1624069816914fa 0x2936526847496df 0x12845b8c2b10ca9 0x257c4d5831a96e7)))))))) (q (q (q (q (q (q (q (w 0xaac4c349ab932a 0x293a4c3c6eb0dce 0x1aca39bc7370d16 0x1b043834a4f8a92) (w 0x2b1e1df8ac696eb 0xac5bbc2b104c9 0x1b9c34a83270652 0x284c1944b798dd6)) (q (w 0xbb414b4a13860e 0x4443944b7b85de 0x2dfe2dd81ca96fb 0x11da4d1c5c91345) (w 0x15025c0c4d309b2 0x25fc33c4b838d26 0xc1c586497f8c36 0x59c19c8284860f))) (q (q (w 0x19dc3798618970b 0x2e1e17384288de7 0x2e2628081430185 0x2e2e076818d0612) (w 0x2e125c6c57908ed 0x2dea5c2c77d0eb2 0x1bca21cc4391426 0x1d2a379c80b1052)) (q (w 0x32c01d812d0006 0x5a40b3828501ae 0x193a096c77d0eb2 0x1cc23a5c79f102a) (w 0x59c06b80cb0236 0x32c0b1481582d2 0x15c3984b8f8222 0x20565c7881500ba)))) (q (q (q (w 0x17244d189570c29 0xc0c19f4b8f8af2 0xd3a5c9c1111723 0xd5c0a58b9587fa) (w 0x172430a4b97860a 0x2dd25cdc5791733 0xcfa5cec89d0c02 0x23fc289868d0d0a)) (q (w 0x58c3a8874f12be 0x22c0544b9f822e 0x18042028b749743 0x15f45cc4ba38e22) (w 0x2e6608b81668afb 0x148a5d2c02f08a5 0x1b9a5d3c5b90206 0x4142914ba98942))) (q (q (w 0x1afc2c289809757 0x1bf437c86110cb2 0x9b41a04bad9346 0x2ec63888b74975f) (w 0x22ca5d9c3570879 0x2eca5dac8bd172e 0x136430d4bb387fa 0x2df608d8b7c976f)) (q (w 0x21725dcc2591489 0xcfa5ddc2470462 0x17fc2a14bbd822e 0x2f0635d86d8977f) (w 0x2f0e18283570651 0x2dd2580c40d1601 0x5140054bc58822 0xe4c5e04bc7829a))))) (q (q (q (q (w 0x32c063859a9783 0x1f343c087290ff2 0xcb434a86e6818f 0x2f261c684248b37) (w 0x11ca5e5c06908e5 0xbc0054bcd899e 0x2a1e02b8a86979f 0xa1a5e8c1050015)) (q (w 0x1be25e9c1690fb6 0x174c37c4bd587ae 0x2f660a4800a97af 0x1eee22e87bb0f99) (w 0xb6616c82df0f05 0x186416fc9d508e9 0x109c4e2828493ab 0x275e4eb861a938b))) (q (q (w 0x5a25edc2690505 0x1a0c37d4bdd9512 0x1bf649886fb8dfa 0x24c419f868b12e9) (w 0x1f1423a4bdf91fe 0x40c5e14be18eaa 0x1d5c0b34be3877a 0x2f9e1f8878297cb)) (q (w 0x148c292849b08a5 0x2fae00380f117d3 0x2e4a4e0c9c1142d 0x1ca440a8bed9202) (w 0x5a25f7c7cd08ee 0x29a43d680c50ea6 0x2fc61eb8409084e 0x1d4c53287ad1791)))) (q (q (q (w 0x5340a281670016 0x2994132414d821a 0x109a5e4c35b148a 0x1f6c1414bf397ba) (w 0x1adc5154bf582d2 0x2ca45678bc897ef 0x26b42924b2994e2 0x17243cf49ad8a46)) (q (w 0x240419d4bf98ba6 0x17243e64bfb82ce 0x2fb40b34bfd8ba6 0x11725f6cb7d0e52) (w 0x1f143ee445d8f7a 0x1f7635386f68f7b 0x186425886fd0ffd 0x2fbc5fe84cf13b2))) (q (q (w 0x2e3c226844b17da 0x15dc51946fd8d4e 0x13e42a485210a4a 0x13e42a485229467) (w 0x253e22b894e97db 0x11fa5f7c93111c9 0x25725ffc5f90bfe 0x1c344b94c018296)) (q (w 0x1d543e28a469807 0x14fc22b810d02ce 0x301627c85490a7a 0xa143edc7db02cd) (w 0x238c134810d180f 0xd42604c305069a 0x534605c9c504d2 0xc141ad8c0907ae)))))) (q (q (q (q (q (w 0x30140a6c8af05ce 0x1d4c51c8350981b 0x109c4e287ad04d2 0xc141ad8c009473) (w 0x300645988db113a 0xd6c0a586f31815 0x22cc44e812d060a 0x4b660082e709b6)) (q (w 0xc141ad8bf11811 0x2fc617388b311b6 0xfa417384db1321 0x4b45f885d71323) (w 0x300645e8069181a 0x136c519844913a9 0x22da0a6c14d1467 0x536034814d1466))) (q (q (w 0x22f4096899117e1 0x30042e28069029a 0x5363868b74825b 0x23624c8cb85084d) (w 0x2e140a6880b16da 0x21325b6c2e707ae 0x258c0b484750a16 0x1eb43d8875313a6)) (q (w 0x2db446d4b8589b6 0x231c5c2842707c6 0x1a445e8c0505ce 0x1ecc4c84b6d825a) (w 0x22f417386191016 0x1a45b685c509b6 0x12ec273412d825a 0x2aec16883ae9323)))) (q (q (q (w 0x2bf611d8aff15fa 0xd425b6c5870c29 0x1a541954b8597b6 0x2fc638a88da97b7) (w 0xc141ff8b411621 0xfe433187089683 0x236a600c3bb075e 0xa5a5a0c8b31682)) (q (w 0x10fc3318695158a 0x2b1660087090e0e 0x172e2e585d50f75 0x15dc2c3895311b1) (w 0x184c22585ca8bab 0x1f14401847508e6 0x2fec3aa875304da 0x227426d811702ce))) (q (q (w 0x2b141eb84050baa 0x2d0446380691426 0x4b45f88365149e 0x236c0968bf11802) (w 0x17560348c048b97 0x5a43ddc8e10c31 0x2b1606285d712a7 0x2c0a484650a85)) (q (w 0x2d065c5894504c2 0x227426d8ac51785 0x2b1620d88b3176a 0x1f3c37e83350e79) (w 0x5a440a8a870a12 0x202c3ff875902ce 0x1a7c2c38a4d0c36 0x1a9c46c84db0d6e))))) (q (q (q (q (w 0x26fa543c069158a 0x1a7c2c3861b1216 0xe3446c84db0d6e 0x1c6c2ea88c7150e) (w 0x231a2eac12d0b96 0xca24dfc365149e 0x3142a28ac58d36 0x1d640b38169021a)) (q (w 0x275c30d84571016 0x2a1c5bc857709b6 0x161c4f84a8780d2 0x136c46c86b70d3e) (w 0x26fc543838d077e 0x4b41b285cb0baa 0x17563dd81668b97 0x1d6444e8b991165))) (q (q (w 0x236c4058601167a 0x1a426d85c50c32 0xd945f886b30a76 0x2e2e2328540950f) (w 0x1a45194b998292 0xfb437e4a338b8a 0x2f0c3d188b30756 0xf406280d30e52)) (q (w 0x1d640b381690162 0x1134405864d071a 0x18644ec890f1456 0x1adc34f858713aa) (w 0x1a446388d909b6 0x106c188871b1466 0x1f4a1d5ca870b8a 0x1f3c45982f90d4e)))) (q (q (q (w 0x14243988bc30652 0x5a4058803d018a 0x200c1c6875902ce 0x2764515844d1016) (w 0x1a7c2c389d50c32 0x142646c84db0d6e 0x1bf634a8b730dc9 0x5a40628329065e)) (q (w 0x15dc30a880b0eb2 0x26fc28483bf16f2 0x171454383ab00d2 0x4b609683650b96) (w 0x22f216fc2df0c21 0x2b442d43ab844e 0xef421a80290046 0x126c19784531322))) (q (q (w 0x2f442928bed179e 0x15245f5836508ca 0x52443e443589f2 0x2c0a284c10317a2) (w 0x15ac22985c1005e 0x14242928bed0936 0x2fac21a853d0a82 0x1c6c1b284f90a92)) (q (w 0x231c2c388d8886b 0x86c1078225086a 0xeac38d860d0406 0x1aac5a04435825a) (w 0x22744338439087a 0x80c1078225077a 0x142609683ab06ca 0x10f43ff83d717dd))))))) (q (q (q (q (q (q (w 0x2ed421c86110d4e 0x236444e886709b6 0xef421a85090b8a 0xd9438d8bf11116) (w 0x89c10d82030756 0x10d60968225041e 0x219a21cc20f1139 0xd9421c850995fa)) (q (w 0x4b411284350756 0xcb415781c4825b 0x1ea447f833e886b 0x17063538bde8873) (w 0x10a22e5c0f10015 0x1f4e1d0864d14aa 0x29da2e0c3e30b81 0x1ea421348038ea6))) (q (q (w 0x144a4c8c3e30b82 0x28ce30a89bf92c2 0x2a52acba91805 0x255c37a4a778a02) (w 0x1adc37a49578c2a 0xd6c59f8bc8950f 0x40c52983289683 0x4b609688ce96e7)) (q (w 0x2d0437282b114e9 0xd6c38686c1167e 0x2ea608b88989683 0x14f25dac4bf0cd1) (w 0x12742294bc388ae 0x2f7e2fb853c97a3 0x11fa5f7c39d0dad 0x1aca5f8c5a90b3a)))) (q (q (q (w 0x1c643594c018aa2 0x302638986b2980b 0x9425181bf00f9 0x9605280ab0552) (w 0x301203ec30506a1 0x1fcc0be42a98ab2 0x302e25d84668947 0x1aca606c5591811)) (q (w 0x1c6c3594c0f8e2a 0xd4402181789823 0x30564aa85329827 0x9d44d24c178c2a) (w 0x1adc4f6884e9833 0x163c1d488e513db 0x1c463888a8e9837 0x7da60ec06d02f9))) (q (q (w 0x26942a04c1f8112 0x174460b4c21827e 0xbac2708a589847 0x8d409a817a984b) (w 0x295c30d4c2780d6 0x13bc60b4c298cee 0x30b601782649857 0x30be0bb804102f9)) (q (w 0xbc0be8437065d 0x29a413244378046 0x2602619c32b1863 0x1be4258865b0d7e) (w 0x23e4498852f0df6 0x30de132832e986b 0x266a61cc409151d 0x174430c499b8442))))) (q (q (q (q (w 0x198c3824c3b842a 0x30fe47c8532987b 0x3106079806d02e5 0x9dc04482c30145) (w 0x311635288e49887 0x29c2166c2d10599 0x2c9a5a4c3051692 0x1a2461f4c47828e)) (q (w 0x1a9430c87d70ffe 0x198c5a98b108faf 0x2dec51b4b5384e2 0x16e44a34c3f8762) (w 0x281430a4c49878a 0x312e38d8a4e940b 0x12e2626c6590de9 0x23e432c84590966))) (q (q (w 0x30fc57f44b39262 0x1c241648adc8973 0x28dc11884050882 0x1c1c1668a2e8593) (w 0x10f2166c4090e12 0x2a4a11dc23b16f6 0x1c5438344098a92 0x25c62a38970946f)) (q (w 0x2a4e52283f51325 0x1baa57fc7bf08e5 0x93c4204c3f8b56 0x171c27a8c169083) (w 0x47c29a4c4f8af6 0x314e38f863098a3 0x3156290802d0a45 0x2dba3dec7bd0ea9)))) (q (q (q (w 0xc245e74b6f8436 0x58a5e7c32f0652 0x89c0b14c5781a2 0x2f3e5e7852698b3) (w 0x316e2e783e3123d 0x173c2c482210c29 0x317e4cb831a98bb 0xb4e38482d303fd)) (q (w 0x31862e88209182d 0x152c4974c63824a 0x1e448b454b89f2 0x245e2f8870880f3) (w 0x1baa632c0df0635 0x16e43744c67878a 0x202640487ee98d3 0x31ae2098663151d))) (q (q (w 0x3cc0e7801d02e9 0x1924411867898db 0x1b042098ade98df 0x1c644254c718e32) (w 0x31ce33087029097 0x150263ac4e30c69 0xca263bc53f0986 0x1e1c18d4c7986ce)) (q (w 0xd941944c7b8e7a 0x25b62a6896c98fb 0x30025dec2fb1779 0x16e45f64c7f86d2) (w 0x148c24d85249903 0x321622f88f69907 0x1852643c4390849 0xb942134c89842a)))))) (q (q (q (q (q (w 0x323635b89749917 0x2ef2647c7ed0d1d 0x13c29f4bbd87e6 0x13e42a48c918a7a) (w 0x325602685409927 0x323264bc2330c61 0x3dc4c64c998b9e 0x5d421d81789937)) (q (w 0x327659086ea8877 0x109264fc2fb0fa1 0x148a650c3a30432 0x317c28a4ca389fa) (w 0x117c27c8ada994b 0x148434986e2994f 0x1aca654c493092e 0x8e43054cab86ce))) (q (q (w 0x28c61d08a30995b 0x32be2d882330c5d 0x191a658c3e3067d 0x1b0c40c4cb384d2) (w 0x32de4e987ac996b 0x1bea65cc2e70ced 0x29f40b2495992b2 0x32f62e886149977)) (q (w 0x304a65fc4ff0a7d 0x26241aa4c138276 0x330e1eb84229983 0x1aca662c70d0d65) (w 0x190c2a04cc78aae 0x16ac2904cc98d36 0x333607e832a9997 0x333e011802d02f1)))) (q (q (q (w 0x334602180451841 0xc6a669c47b0c11 0x1bfc3044cd585f2 0x1dbe3b7826e99af) (w 0xc1a66cc9210681 0x119453b43078816 0x2a53bc5430a7e 0x287a66dc0e701e6)) (q (w 0x287e2c48a150412 0x1236246855f08ed 0x33761f683f11301 0x1a7c2c386b7121d) (w 0x161c35b8956921f 0x1a0433d833e92af 0x33c07087308cf7 0x13f407887328d03))) (q (q (w 0x2e605b80b88e67 0xcfa0cbc383032d 0x23fc08f86a91242 0xde414b438391f2) (w 0x337e37386e30566 0x1232102c20518ad 0xc6c36b80170e62 0xc6a246c3190db2)) (q (w 0x13fc5ef47f18fe2 0x262e09a898a97bf 0x1b6262bc19703f1 0x153c2a14ce1874e) (w 0x49c5d74ce3827e 0x33963c1872f175f 0xe9c18c82a10db9 0x2c92673c909132a))))) (q (q (q (q (w 0x173c4d84ce98d2a 0x1fb44744ceb87c6 0x1aa449381250f36 0x23fc3d4842299db) (w 0x33ae3548cea99df 0x275a678c4cd014d 0x15345b449d789b6 0x18c1728bf299e7)) (q (w 0x2ac0d980a697e7 0x33d62ab8b168367 0x5a24b7c96f0a65 0x1a6c195406380c6) (w 0x15641b38c0499ef 0x33ee1b38c0099f3 0x331a67ec54d1811 0x173c37a4cff86ce))) (q (q (w 0x161c4964d018d6e 0x341610b81689a07 0x195265ec20f1979 0x2eda683c4a5056a) (w 0xd841544bb78b0a 0x342e2d986e69a13 0x1f42686c4bd0c6d 0xda46084d0f8d7a)) (q (w 0x344e2c387369a23 0xc6264ec5af1939 0x127c2294d15871a 0x2d261ad8b489a2f) (w 0x602654c4951951 0x1aa43fe40cd819a 0xbfe10382fe8303 0x31423fec6c114a9)))) (q (q (q (w 0x11f41634a558d52 0x26ae35189aa858f 0x2102016c02d086d 0x88c5f944378e3a) (w 0x1f4e17187d29083 0x3362259c5df0965 0x1a944b74bf38d52 0x1f5e2e787d692df)) (q (w 0xbda594c35b1651 0x13a217ac2f50522 0x2faa17bc4eb08f2 0x1c343fe44e989fa) (w 0x1ff63528d0089d7 0x2d4a016c3630059 0x1a8460d440f881e 0x12ce26884b296a7))) (q (q (w 0x2c2c3408b8d0a1d 0x11c426a84cf00b6 0x11da5c6c0e108de 0x149a5f5c5790b0a) (w 0x1bac34982b1185a 0x40c1e589850b36 0x1a442c4c1b8b72 0x1296252865490b3)) (q (w 0x31463758d07039d 0xdbc66cc7cb0efd 0x311437a82a30582 0x24243e888550daa) (w 0x48447487e70fda 0x13bc34f86a70606 0xb041b7877e9a03 0x1b5462286f50546))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c3f6890910aa 0x1c8c22d81270a6a 0x1d1e35387450e8e 0x3114151836f17cd) (w 0x1fb448488550daa 0xa8c3bf4be78fce 0xfc439e883d0daa 0x341e353833506de)) (q (w 0x11dc071819d0f91 0x213c42a87d10626 0x11643e78d070df2 0x1cbc3988be70a5e) (w 0x1a9c093811f0e52 0x6740c347478e8e 0xdbc32c879f0ad2 0x21543ae8c450dea))) (q (q (w 0x23a43f689cb17ce 0x1a7c3538d010e8e 0x112c2268b0f09de 0x6763e7873c830f) (w 0x116c09083350e62 0x24c42978533188a 0x144a2b4c6a711f2 0x20f43ec86d9030e)) (q (w 0x13bc34f844d0ad2 0xa8c66c868e830f 0x1b6419a836f07e2 0x211c2998c450daa) (w 0x1f644d088f91262 0x1a7c35381870a1e 0x27e4287418789de 0xcd638789da8547)))) (q (q (q (w 0x26122b4c997062d 0x1baa37ac6c30b4e 0xd6c3594747893a 0x2de428e83288f93) (w 0x23fc47c8bf2932f 0x58c48c88e893f3 0x1b6451f8ac89233 0x28fe34f868b0d1a)) (q (w 0x11fa564c11f02c9 0x2c3e2cf85af8b5e 0x257c2c88a430a1d 0x1d140714be79212) (w 0x12b423940e38e46 0x3072256c4591446 0x3a40bb4bf381f2 0x30c46664c1d8266))) (q (q (w 0x17444684c3181fa 0x173c4504cd98bae 0x1c2a66cccd91132 0xfcc4d84d018cc6) (w 0xb52683c1250bc2 0x87c43e4d198cae 0x84c42d4d1b90ba 0x191a68dcd1b0412)) (q (w 0x34343184ad595aa 0x347638689da9a1b 0x47c090812701c5 0x14442268b0a9a3f) (w 0x1b4e369864b0a26 0x15862b085630c21 0x158e34486851899 0x1d2a626c5471995))))) (q (q (q (q (w 0x34863388677053a 0x108a047c413011d 0xf8c35382fb0872 0x348e3908cc68873) (w 0xcfc19e803b0255 0x4ae0c286fa8077 0x61608c85db0a65 0xcf62ec85df1301)) (q (w 0x11fa2edc2fd11e5 0x2f12479c4e509c6 0x8340b34d258e1e 0x1852694c1191a4f) (w 0x29ea242c619090a 0x155c43a46878d0e 0x15444394a7b8a92 0xe40eb4d2b9186))) (q (q (w 0x29ec695403983aa 0x34ae06c8a2683ab 0x286e3d889631435 0xfa410a85d7084a) (w 0x9c0cc81cc9a5b 0x3012013c0070056 0x136c33b4d2f8a9a 0x1aa408f89189a63)) (q (w 0x10a41ec82d89a67 0x116423742d9884a 0xd94197446f899e 0x7340ed81ce9a6b) (w 0x1d1e24d874683b7 0x1ce269bc0d11109 0x73a55acab50d16 0x165a69cc2b50566)))) (q (q (q (w 0x1f3a69dc72d0fea 0x4a269ec45b0d02 0x46448c41298e4e 0xa541e74919841a) (w 0x2c40714d3f8522 0x17342e387cc9a83 0x1a8c1cd8c649a87 0x351622589e098cb)) (q (w 0xe2e34886990715 0xbec354811f067d 0x352613b86469a8f 0x61a6a5c5cf1889) (w 0x5f20c3c6b70b9e 0x5926a6c17b016e 0x1d640b24d4f81b2 0x354e32689809aa3))) (q (q (w 0x27e26aac7150e09 0x1a458d4d57823e 0xd043468a549637 0x143c00c8d1e9ab3) (w 0x13c0258a089ab7 0x49410a89908097 0x47c4c84d5d8b9e 0x14c24c8c5cf044e)) (q (w 0x30c26afc5cf18b6 0x31326b0c30506b2 0x13e462a4c4d89f2 0x269429f4d638b56) (w 0x25a64b484229acb 0x109a6b3c36715f5 0x15fc36a4d69844e 0x1a41434d6b8d72)))))) (q (q (q (q (q (w 0x1460288c949adb 0x10a240dc7851035 0x161c3f04c95862a 0x26e64dc8d469adf) (w 0x316c490880d0df5 0x35c62e7811f07c6 0x35ce62a84530a41 0x136c6bac5cf0c21)) (q (w 0x35e607b81769aef 0x35ee2138a891a51 0x10a26bec38d1791 0x24844064d7f97ba) (w 0x32346c0c91f101b 0x360e35283e3023e 0x8e409c8af914ed 0x361e4bb84229b0b))) (q (q (w 0xc626c4c38d0635 0x5045504d8b85fa 0x186a550c4fd061a 0x363626a84750912) (w 0x1ca26c7c06908e9 0x108a6c8c77f04da 0x15ec5c04d9385ce 0x1cc230ac6150c32)) (q (w 0x1b5a089c113023a 0x26026cac6bb072e 0xb8c2114d9789a6 0xd46ac4d998742) (w 0x1e0a01ac11f006e 0x5f26acc3e707ba 0x8c2944d9b8046 0x49449081809b3b)))) (q (q (q (w 0x9e44ff4d9f8ba2 0x90c6bc4da18846 0x368e1148c8a9af3 0x2a0aac23702a9) (w 0x34926d2c0ff01da 0x12c45434d258bea 0x1662543c5df0a5e 0x9ba2ccc7810ff2)) (q (w 0xaee14182870576 0x11ae29a846b02c9 0x14523c0c18f03ed 0x1e92235c4ef08d6) (w 0x11da147c3ad051e 0x2b823d2c11308b2 0xd8e1b180f5077a 0x1fe607a83591339))) (q (q (w 0x2b86226845913c1 0xd8a1b9c3730e79 0xffc1a743638486 0x2844220435d86ba) (w 0x2f541a74a118dce 0xfec14b4bd58d6a 0x369e1a783f587ea 0x36a612d8399062d)) (q (w 0x2b8469e86bd0e79 0x34f606784ef0896 0x36ae17d825b1221 0x19ca6d6c08500a5) (w 0x19ce16d8285057e 0x234c46d8d251139 0xb6c3bf4d259166 0x15fc3e64daf85c2))))) (q (q (q (q (w 0x16cc4454db18b22 0xe5c6c54db391a6 0xf6c1f2877e9b17 0x112c22d8ae087b7) (w 0x330e1c68cc295c3 0x22f45d8c3ff1761 0xe9418b4db59166 0x1bc40ce4db784b6)) (q (w 0x16c238419d867e 0xe344bf46f188b6 0x36e609d800a92ff 0x2e426ddc6630669) (w 0xc0439e4b918242 0xdce18083729b7b 0x4a26dfc2a104bd 0xb6c33c41298162))) (q (q (w 0x36f216dc6710cbe 0x1f2c6d84dbd8d76 0x370e0a383529b83 0x1e0a6e2c2e70cf1) (w 0xeec1fc4dc787be 0x25ee11b897a9b93 0x7fa6e5c413052d 0x315e09a808d18ae)) (q (w 0x228e45180d910dd 0x1e0a6e6c39d0db9 0x229a6e7c38f0732 0x14d26e8c87701b2) (w 0x104c1694dd388b6 0x21a406f886c85a7 0x36443c4dd5947a 0x104c6804dd79152)))) (q (q (q (w 0x374e0938dd29a03 0x3766116823510b5 0x376443e824110b9 0x1c3c50189509bb3) (w 0x81608c820492a3 0x1d46edc18f052d 0x377650181cf0392 0x377e119824b1129)) (q (w 0x101e2068407052d 0x181a094c0e10251 0x37865ba8a8f098a 0x17ec6f1c60308fd) (w 0x2206440886e9bcb 0x2b826f3c41314a5 0x267444745818b02 0x11da6f4c0c501a6))) (q (q (w 0x2e6c24281130956 0x173c0ac80d70c32 0x37ae34c834c8227 0x12de1df8b05096d) (w 0x2a582c44d1a89 0x37b60a08d45828e 0x37be06580d70e61 0x343a6f8c65b0ded)) (q (w 0x17cc23f4d0f8f9e 0xecc2204df38bd2 0x37de3e787d09beb 0x14ba6fcc21710c1) (w 0xac414b47a58f4a 0x2c143988d0e9bf7 0x15640bb4d0f889a 0x4dc11c81769bfb))))))) (q (q (q (q (q (q (w 0x37f61228dfc9bff 0x226a52bca570ced 0x21da700c87d18ba 0x14ba43bc88901a6) (w 0x1fb44b188e90226 0x2cea089c6a509de 0x380e1828a691b4e 0x26fa2ccc4890b31)) (q (w 0x26fe2778c5d0b12 0xc1a685c7191a15 0x305a183c297145e 0x381609285d1042a) (w 0x23a2611c1251845 0x11aa703c5cf18b6 0x257c3ab8e098fda 0x2bfa705c7950f36))) (q (q (w 0xc9a57fc4b308b2 0x2bea706c33f05f2 0xb140ff4afb8796 0x61e2c381869c1f) (w 0x3846005812f1139 0x22f444e87150a11 0x826110821f0412 0x142607a8a53065d)) (q (w 0x125c31b8cad0c59 0x2064371847908f6 0x384e3d98828995b 0x385627586551805) (w 0x35da631c6a918c5 0x25544fb4e1792c2 0x35443f74e199aee 0x1a7c2c38a849aa3)))) (q (q (q (w 0x38761078c169c37 0x11fa6a9c64b1aa5 0x109a70fc5a10b62 0x101451b4e139c26) (w 0x38762e88e1c9c43 0x388e25987bf08dd 0x194175880302cd 0x389616e84269007)) (q (w 0x2952713c6670e15 0x2f840b34ae395c6 0x34741688cde97c3 0x200a714c6c1029a) (w 0x16cc64b48038446 0x38b63318a029c57 0x303a19ac6610669 0x38be46b88bb0ab6))) (q (q (w 0x11aa718c55b0d65 0x1e3c47c87571342 0x1744644446b8f0e 0x30961148c249913) (w 0x26fe35180df137d 0x2602676c3e119d9 0x3292719c5910afe 0x24cc64c4ca58d46)) (q (w 0xbac6bf4933942e 0xd52032c22300ca 0x2584308440d881a 0x8340b149618a26) (w 0x5ec6a68db89c6b 0x325e2fa8c969a9b 0x2aca6dcc191038d 0x1a643234e378822))))) (q (q (q (q (w 0x29ce5398b6a8d33 0x186239dc73b0845 0x1ffc19f831b083a 0x1fbc47c879d0f22) (w 0x107617d86a311d2 0x23a271cc57915c1 0x259c6d148099012 0x144a71dc4e10452)) (q (w 0x1f8a71ec5150b32 0xf7c4f14a6b94d6 0xbec6584e3f87b2 0x371e1ec8dc69963) (w 0x24624a8c5b312a1 0x23d248cc6a50bc2 0xf7c4ca87850732 0x2a143a88beb07b2))) (q (q (w 0xa3a720c5cd120a 0x1c943ca428f853e 0x11bc5f586108e4b 0x4c3e288010e62) (w 0x266453987df12be 0x49c35184ef0a2a 0x1aa426d841d0242 0x10762ac86348027)) (q (w 0x31ec22687310f9d 0x58a237c6a3194a 0x46471a49998e9e 0x38d650186e694e7) (w 0x37566e889511ba9 0x36ec43585c519d9 0xc446e88dd518e2 0x180c3308d1c99db)))) (q (q (q (w 0x1b9c3c8872a9ba3 0x252c29985770fde 0x1aa406c86a309de 0x351c30787248e57) (w 0x171438383d7120a 0x1a8c27786c10e56 0x36aa392c6a901b2 0x283c299472b84ba)) (q (w 0x261e1628986941f 0x36ae46982a910f1 0x234a721c3c51a15 0x2b844fb4e458552) (w 0x11bc3c386bd11f2 0x1a8c277831b194a 0x38e428a4ca58d4a 0x23e44d089f70a26))) (q (q (w 0x38e627787870f1e 0x1f643ce83730e55 0x1fb429743738fc6 0x15e435f8ae10d1e) (w 0x28542898515075a 0x1c8c3e787a106e6 0xc7414f825d0e62 0x4840938ca51c72)) (q (w 0xbec2e786a50d46 0xa3c18e437389de 0xfc43f787910636 0x2024474858907da) (w 0x1a9435183731296 0x11d21b9c5cf05f6 0x1af469e847709aa 0x1cf43e289f7095a)))))) (q (q (q (q (q (w 0x13bc3ec87df11f2 0x1a0417d86a50d46 0x2c1442789a2895b 0x13565f5850f1a1e) (w 0x11642678b570a5d 0x12b422083d709aa 0x13bc4bd817300aa 0x173c17d86a50d46)) (q (w 0x43406780df018a 0x21e40938681024a 0x37c3e7888b078a 0x3452256c1270d02) (w 0x1e743c884410e56 0xfcc3f7826d12f6 0x23a450783d707da 0x33c71884ad1012))) (q (q (w 0x18342e7837301be 0x13bc29585051b56 0xbec35286a30d9e 0xdcc1b4887886e7) (w 0x9b422d8a8286e7 0x13142648a08895b 0xdcc45e44c98cca 0xa8c5c78ae086e7)) (q (w 0x219c70c80670426 0x314441d84db0aee 0x31435284ef113a 0xf1422083fd07ae) (w 0x1a8c44582431166 0x21e406f80cf06d2 0xda415488d306e6 0x19c58e437390f2)))) (q (q (q (w 0x13bc70b851289ab 0x1bac63788528d1f 0x136c34785771422 0xf144db824305ae) (w 0xda42e786a51116 0x1cf42c4868e8e7b 0xda41b98e450d46 0x30f21b9c8bd10f2)) (q (w 0x1b041e183b307f2 0x26dc1558e148e7b 0x1cf44b983691116 0x26de06f88db0f43) (w 0x1e746da89271139 0x1c1c3f183d7080a 0x16fc2bb856b0a26 0x13bc28284eb128e))) (q (q (w 0x66c39e86c10d46 0x236c1b482a90f42 0xdce1b98879136e 0x1b0438284c516e9) (w 0xdce1b988bc8e7b 0x12dc60886250ab5 0x1e86436836516ce 0x12dc19786fd18f1)) (q (w 0x22a225bc3691152 0x14143d084b7077e 0x18945bc44b78a56 0x156c37ec3bf158e) (w 0x21b41b2852b1822 0x5bc56388a88f43 0x12dc3d083691a22 0x5be45e83730a0a))))) (q (q (q (q (w 0x5bc1b9c71b1179 0x12de112878a82df 0x1e440b2827b1495 0x23a450787ef0eb2) (w 0x364277811f05f6 0x22a43d0c8b304f7 0x156c608836506be 0x5bc0ab852b0a0a)) (q (w 0x21b62e7860d0d4a 0x28ec470822500c5 0x12e44454927844a 0x351a4dbc867113a) (w 0x364351811f1c16 0x1d3c3c2819c9423 0x1a4525816504b6 0xfb41f88e0b08d6))) (q (q (w 0x13bc08f82fb1422 0x67606c86a30d4a 0x3544474446b9166 0x1a9423587a08f0b) (w 0x11041e187a688d7 0x46444e83fd047e 0x85c55b47a1821a 0x19cc4338b4304de)) (q (w 0x1d2c21b845b08d2 0x16643a18db70eda 0x145428985350912 0x257c47c87791046) (w 0x1d542ef85d9132a 0x5943c287510e9e 0x1b3c27780690f42 0xcc406c86a30d4a)))) (q (q (q (w 0x11ac1af86b30ab6 0x1c6c0ab852b0a0a 0x1a940ce827a842f 0x156c1b28c10833b) (w 0x1bf43594437914e 0x10dc38d88a906ca 0x85c0ab852b0a0a 0x10de1af8e30842f)) (q (w 0x21b410b446b8e36 0x1c9446d421782de 0x10dc4594535823e 0x55c29585050a6a) (w 0x5bc30682170e36 0x22a41b28e30886f 0x183438d852b0a0a 0x10de0b7843702ae))) (q (q (w 0x9ec2e28b7511b5 0x1aa450883d70d52 0x9ee0b782170e36 0x1d6469282051b65) (w 0x251c2bb85130fc6 0x81606c86a309de 0x10ac38286630765 0xeca215c6c10e36)) (q (w 0x81421588b3081e 0x5bc13d871b11b6 0x38ba102c437042e 0x2de456386b30c4a) (w 0x14144548365077e 0x5bc38d81570a56 0x22f41028437042e 0x994119802682df)))))))) (q (q (q (q (q (q (q (w 0x1b1437582b118a2 0x1a465d40278b36 0xa4c6e88414840b 0x1a40b242178522) (w 0x15dc102851284f7 0x15c26980c6840b 0x305c30c8bb71736 0x1d6406b84ef02ce)) (q (w 0x23a447c87ff0fde 0x327a215c5cf0d4a 0x1cac18e44378d46 0x59229ac79109a7) (w 0x9b4507459994c6 0x434299459b824e 0x1c9632d89808ce7 0x1c42133c267056d))) (q (q (w 0x200430847118cc6 0xf0c1fc87108e57 0x169c37347118766 0xf5c559889c8f43) (w 0x102e2058dca90db 0x1fac4af87c51719 0x2fac22c89f70fce 0x329434086a30a16)) (q (w 0x1a942cd8e070242 0x1fae27785cf05f6 0x1aca508c5b312f1 0x38b461c4a8386c2) (w 0xbec45988db158f 0x2c761c683cd0636 0x2b1a5abc6631871 0x2c8440c4ac7879a)))) (q (q (q (w 0x101c3d34b218dc6 0xe6461a87a896cf 0x1a9469689d107d2 0x4dc0bd4b8d8b9e) (w 0x37945e24beb86c2 0x30f64af8e3c986b 0x9f2637c2271a65 0x1dc46ac829f04de)) (q (w 0x109c214872f07ce 0x1ec43bd811d02b6 0x264406580d70856 0xb9c36782270226) (w 0x254a089c5cf02de 0x24b2137c22700d2 0x1e444af8b1d1352 0x9f63518829103e))) (q (q (w 0x2c742bb8a0d0f1d 0x19e43248c030dc6 0x236c44586c104fa 0x136c4cd82e70d46) (w 0x31ac501427d82de 0x80c2bb889d18a2 0x1dc630c86111876 0x195c6018cc3151d)) (q (w 0x208c33c86770c92 0x1dc440588050f66 0x37c06288db1116 0x9f40b782e709b6) (w 0x109c307892c84fb 0x20a440f87b312be 0x53432b83d71972 0x171435188db1a3a))))) (q (q (q (q (w 0x19de0b784db05ce 0x143c143805b1609 0x109c211860f062a 0x207c3d9877d12be) (w 0x195c1eb8cb91052 0x33c46d8d1d029a 0x171435184ef0cee 0xb9c26d85c70b9a)) (q (w 0x89c46f405b82de 0x16e02d827c8cef 0x22ca13ec4971031 0xe3444e8c390842) (w 0x342c1488c710cc6 0x16023b8c6c112a2 0x2a1418f8537019a 0x1a453981190e9e))) (q (q (w 0x34246928879040e 0x234c351816f0662 0x31c466f40cd89de 0x2b7c4d0892d0aee) (w 0x1084632889d0f1e 0xe6c06688b305f6 0x5bc46987711116 0x3752066c6c10d46)) (q (w 0x18da18fcd0916ae 0x228a210c559048a 0x125c18f842119da 0x342c3718819079a) (w 0x1b040b788d30b66 0x33406f888b01b2 0x337a066c8db00b6 0x1b0418fc8d3161e)))) (q (q (q (w 0x34740a686610cc6 0x16c46d80cd0b8a 0x3361bc83ce80b7 0x9ba13ec27d0dc5) (w 0x160643c83cd89b6 0x22cc559879119a9 0x37143f583d71052 0x1b9c324838d0e76)) (q (w 0x22742bb84db0dc6 0x15e41738585171a 0x13bc0b786a30d1e 0x208c3248dc48ee3) (w 0x2f5450188530dd6 0x1a541b081371696 0x48432c8b049147 0x381c009859b0256))) (q (q (w 0x228c45982fb07c6 0x15e45c6889d0ee2 0x136c17385770b0a 0x1a94351816f0d1e) (w 0x160444585cf09de 0x4e0b789bf0b9e 0x1e442598da91301 0x16c00988d28ee3)) (q (w 0x2d9c35886368027 0x1b9c40c82b3092e 0x228e11985b30dc6 0x219c0ff83d71081) (w 0x17cc31984e30982 0xa5c32886ea9083 0x9c420646519406 0x1b14420847f0ca2)))))) (q (q (q (q (q (w 0x16cc45186950d86 0x176461e440d8466 0x5943c287510bbe 0x2274459840d021a) (w 0x21e40348919033a 0x13bc35286a30d9e 0x16c0b7819b0c1a 0xe34237419d8026)) (q (w 0x166c23f8121193a 0xf8c35a86c31072 0x22cc65685c505f6 0x342412286311a1a) (w 0x14ac2d9819d0ab2 0x5bc02d86a50dda 0x35fa0cec01309de 0x3192206c0690432))) (q (q (w 0x22cc17d83e312d2 0xb9c20688791a12 0x16c0ce888b0736 0x1032009c01302de) (w 0xbec094419d8736 0x274428788e91a7a 0x116c3d9895f11f2 0x386440588010ffe)) (q (w 0x1a9435184ef1aee 0x27da094c5cf01b2 0x1a0422d86f111f6 0x16142bc8e2308ee) (w 0xb9c27781290a16 0x4c094c16f11a6 0x375c009446f80b6 0xf8c6c389748ca3)))) (q (q (q (w 0x1ad42e2838d1166 0x914656863118a2 0x314376852b0b66 0x3424445816f05ce) (w 0x37c02d86510ab2 0x622009c46f0026 0xf9c3b8405b8aca 0x4ac414881d07ba)) (q (w 0x173c2c041899a62 0x173c173818887bb 0x356439d418989b6 0x4dc5b382990e96) (w 0x373c3f588b306c2 0x62432d86590f3e 0xb9c3678b8d113a 0x16142bc83dd09b6))) (q (q (w 0x5bc27786a30d1e 0x62638c8a5b11a6 0x101c14b830b1565 0x12cc32c8ae487bb) (w 0x4a40c4446f89a2 0x4e009871914b6 0x22a2094c2dd1b9d 0x259461d40138026)) (q (w 0x1dbc1ed418993a2 0x10a21edc3e107ca 0x12ce11483e592ce 0x2a2a2bcc25b0631) (w 0x89c33b826f0a5a 0x24522c0c4db05ce 0x1a1c18d46518cc2 0x1ea43d58931132a))))) (q (q (q (q (w 0x25a418d46878846 0x12b2347c2fb07c6 0x151c6b144ad824e 0x23e301808e8de3) (w 0x32c23b7c6a91721 0x10b454947718d4e 0x1fae3508ce0885b 0x176a0c2c4f50309)) (q (w 0x294c18345db8d46 0x20763508bee860f 0x374a420c6a11b99 0x8543eb48a38d52) (w 0x237e3508ce68faf 0x2f9a47dc593147d 0x1a9468349518d3e 0x26a62f78d8492d3))) (q (q (w 0x13224dfc00918ad 0x1a8c69544c98cc2 0x283634a8bd493ef 0x1bf201ac6a90069) (w 0x134457f46fd8e3a 0x283e3548a0e947f 0x3812404c6a91011 0x1aa42cd4a5b8d52)) (q (w 0x20e635288388b37 0x3392368c6d10da5 0x1a8424646d38d52 0x2f3c0028b76891b) (w 0xca434a86e90d36 0xf2c081832f0b72 0x2a4e38c8aca94e7 0x26a2216c3570859)))) (q (q (q (w 0x11f44df454f8a9e 0x26fe3538d709353 0x387256fc6a51c0d 0x1a45e94ae58232) (w 0x2d0446d4aff8432 0x11fa5bbc013163b 0x171468e8b8d8cc2 0x2e460b788b318de)) (q (w 0x35a44598a891225 0x234c43c82e7044e 0x16fc2b58b7507ae 0x5bc28284eb0dce) (w 0x2792544c70d0d82 0x47c4498bcf98d6 0xe341138a8b0232 0x2794635886a9127))) (q (q (w 0x21bc434858918c6 0x224e0b784ef1126 0x2bec60182b11c29 0x1ecc4c44bd38796) (w 0x2b260348ac897ab 0x13ac43c8b9111a5 0x1b041e5884b0dea 0x224c4694b918e1a)) (q (w 0x5bc173870d1512 0x36ec330831e9127 0x1e142e28d1d16ea 0x1c343608069023e) (w 0x22cc43c86a90c1a 0x300a18fcb911126 0x296c324889d179e 0x222c104858914b2))))))) (q (q (q (q (q (q (w 0xb9c38684ef09b6 0x2f4c45988d302de 0x236c18f8367181a 0x2de2104c01316ee) (w 0xf3218fc3cb0b66 0x5bc46983cd8b9e 0x2bfc4f28bb89127 0xc1444e888b1696)) (q (w 0x5bc48c831f05ce 0x22cc449871906b6 0x295457085149127 0x23fc47c876f0cf6) (w 0x1d443a785d912be 0xf8c08f8ac90f0a 0x5bc27780691126 0x2624559476f8d4a))) (q (q (w 0x624405889d0f66 0x136c173822118ba 0x21e43fc88d31116 0x626182816f0ede) (w 0x22ca3c2cbd51015 0x1dbc43c41898312 0x21ba449c1891a12 0x26f40c488930552)) (q (w 0x1b920c4c76f0622 0x8435582650562 0x4346ec817702e6 0xf8c2e78adf1c76) (w 0x31e434a88d302de 0x66c1e580f515f6 0x62443c83671276 0x263c62e48938ede)))) (q (q (q (w 0xf8c48cc88b0442 0x62444988d305ce 0x33e443c418982de 0x4c10481890ede) (w 0x4dc3eb889c8313 0xe6c3474209821a 0xd5634a83548edf 0x7f23ebc2691981)) (q (w 0x284c6fd48938112 0x2cb459f832712e6 0x8640b1493b86b2 0x206e40d865e9313) (w 0x37a249dc3051275 0x305a215c6cf0856 0x21a435285cf0b12 0x2674277842b10f6))) (q (q (w 0x89c434442b818a 0x21dc215898f8442 0x47c56f442b821a 0x44e08988b490ef) (w 0xd6c4ce842b1675 0x10ae0b7841b018a 0x1d64285880b1099 0x1a426d816717c2)) (q (w 0x5bc1138113023e 0x4c469842b10f2 0x136c61d41138312 0x14cc47c87ff1c02) (w 0x14ac66c88db0d4a 0x4dc08687f909de 0x3140b7841b1676 0x62400988d306c2))))) (q (q (q (q (w 0x136c16f442b8226 0x99415886e90aee 0x3422680610d2a 0xf2c57d8d4118f2) (w 0xc440ab80c50336 0x246216fc12706ce 0xf8c41c82df05ce 0x236c459816f0b9e)) (q (w 0x44c009842b11a6 0x8bc5d041138312 0x1cf4266885f082a 0x89c1738a59184a) (w 0xad45a0886f08fe 0x192414882930556 0x25cc2758e150aee 0x1b041e586f5130a))) (q (q (w 0x2202155c70d0836 0x21e2155c2ab1682 0x1aa461542b5823e 0x17145c689da85bf) (w 0x1c340b7822705be 0x13ac2bb82b510f2 0x1b041e586f5130a 0xaae0b782ab0e1a)) (q (w 0xad643c80d31115 0x44c00981890556 0xb7e1db8a128557 0xa5c4b982b1065d) (w 0x49444e42b193ca 0x33c430943b79166 0x5cc110858904ae 0x9b40068b3301c6)))) (q (q (q (w 0x1fcc19d82af04ca 0xc0c3ce87ff0656 0x20243f788f905f2 0xf5c16282cf0a66) (w 0x20cc38285c5076e 0xac41488c6b0cc6 0xb7c5e988b30d52 0x1b04277852b1276)) (q (w 0x55c188816f0836 0xaac1b380c50e1a 0x38e08980130312 0x8a42708aa51b45) (w 0x180c2098e268227 0x95e036817482df 0x9a071c0e311a5 0x16cc42583cb0dea))) (q (q (w 0x33e415a40278e32 0x38c0c480c5004e 0x37c44540138026 0x383c50440279152) (w 0x6263f9817881c7 0x23e43a9803502cd 0xd63d487ad11fe 0xaae2cf85e90c61)) (q (w 0x2272158c91b02c5 0x9bc2e285d1178a 0xf3446d870d09b6 0x30d450184ea856b) (w 0x1c3444d888918d6 0xb7e64e847e859f 0x222c11982ab1a1a 0xfa41c6839b113a)))))) (q (q (q (q (q (w 0x1d5c3d884270852 0xaac23f432b82d2 0x18dc686889d1952 0xede2d58203041a) (w 0xf363d88a0712f1 0x5a4195875711b6 0x1c642d58069076e 0xb9c46388d30aa6)) (q (w 0x37b2195c2b50026 0x1b9c349835518aa 0xf5c1f4838d1122 0x1d5c3d884270852) (w 0xb9c55b816904d2 0x32a46f943b780d2 0x83431b86311122 0x22b21f4c5ab0406))) (q (q (w 0x5a41db8757079a 0x1c642d5806907d2 0x229445382e70aa6 0x21e400982b50656) (w 0x295c30c42b59166 0xede0778aaa8657 0x22ba1e6c35f1821 0x2ec446d43e988d6)) (q (w 0x202c30c85c50b9e 0x1a426d81690eb2 0x26da215c8bd1166 0x22f4459871b06be) (w 0x10ac10782250436 0xd7c549442b856a 0x231c54988d288d7 0x17a6459801306be)))) (q (q (q (w 0x34346548cb508fd 0x22f237ac5ab0c6e 0xad615a842b0bd2 0x251a215c5b918cd) (w 0xad443c45e98e22 0x1a426d8952856b 0x202601585288ff3 0x24a241cc5cf1419)) (q (w 0x2602408c6c11022 0x16d423f484b89ea 0x4a4213485f8b46 0x73a094cd59084a) (w 0x2aa437c0730202 0x220604581ff097a 0x24662208987088d 0x191a48dc2c5052d))) (q (q (w 0x37c249dcbb50976 0xb8c6ac494792ee 0x16ac2d9888492e7 0xe441cf878292f3) (w 0x10944b984288723 0xe541d28782873f 0xe962498452872b 0x4a41cf82891b9d)) (q (w 0x191a1cfc72f0253 0x115c32b83d71bd6 0x14cc298896f11da 0x2a72298c8f91262) (w 0x3624275496f81de 0x17ec299847f0cfe 0x1c340a6873d0b8a 0xa6c214497391ae))))) (q (q (q (q (w 0x226a14dc399062e 0x376c0fe497392e6 0x261625f84bd05aa 0x261e1f0820d1371) (w 0x25ca4ceca93118d 0x351c3b8818107ae 0x1d3c4ca88ff11f2 0xbec08f86a90ea2)) (q (w 0x1b044bf49739592 0x236c173858109b6 0x202c3aa8823044e 0x1d3c47f87710eb2) (w 0x26744b9811f18b2 0x4c15a833106d6 0x13dc2694581917a 0x173c1f685330cfe))) (q (q (w 0xbec354834104da 0x3434654847e89a7 0x227411f82ab0c6e 0x231c38d85530b56) (w 0x23e42c0801312d2 0xaae15a874f1262 0x25ce2d585e911b5 0x232c2f4873d161d)) (q (w 0x351c1eb82ab12e6 0xad4009874f11fe 0xad456485810e36 0x97441a877e8557) (w 0xc6c18e836f04b6 0x5342e285330cfe 0xaf446984d311b6 0x23e46a3834107ae)))) (q (q (q (w 0x1d443a7899511fe 0xbec08f86a91592 0xaae45482ab056a 0xad61cc82e30d1d) (w 0x337a155c2ab10f1 0x21ac209866110be 0x17142e8814d1a3a 0x1c34360801310e6)) (q (w 0x104e2dc8e3485c7 0x248a2c0cddf1105 0x16e44c68529104a 0x57402b839e8cff) (w 0xe7a02bc0c901aa 0x32406a811d02b2 0x16422d8536823b 0xe7e125891882bb))) (q (q (w 0x33aa412c7b7089d 0x96c369486b823e 0xe7a491c3190da7 0x20ba1cfc3c50e3a) (w 0x25fe38c89738aa6 0x1ec44c6cc95050d 0x59c3aa87570ef2 0x3144bf88d2933b)) (q (w 0xb9c4ce49b98556 0x1d5c3d88057133b 0x15e45e82271532 0x186440587b30239) (w 0x22f40ac85cf09b6 0x1c8c412411d80ae 0x2dac6bb845b0912 0x1ffc3df8069148e)))))))))) (q (q (q (q (q (w 0x47415549bd8026 0x11243e1411d9372 0x1a4c123852710ca 0x10ac37389190c92) (w 0x22241af83c50b72 0x21964bf871b1162 0x1bcc458c7591531 0x37d421f820305ae)) (q (w 0xd7c29882710766 0x14cc47683d70e36 0x24c42e788f90d4a 0x1bce43284db1166) (w 0x1b9c34d83c31b4d 0x16e444543c38a4e 0x20e44ea84490786 0x173c38d86a506be))) (q (q (w 0x56c0ac84db1166 0x219449886f3021a 0x21944de80c501a2 0x32406a80d1018a) (w 0x231a08ec2ab023a 0x25e41cf41598026 0x22bc45b835f07d2 0x4740ac415b910a)) (q (w 0xe7e35289b0823b 0xf8c3b88c5b13ba 0x47c02b43c38b9e 0x1f0c5dd8c5080af) (w 0x1c6c47c893112d2 0x80c62843e9878a 0x11241f487ff0c32 0x1b9c32486930a4e)))) (q (q (q (w 0x222c2dc83c50856 0x173c06880c509b6 0xaac4dc80570e36 0x1e2a02bc159023a) (w 0x1e8423f411d8446 0x15e02b88a887d3 0x104a369c2fb0da5 0x104a379c6c118d6)) (q (w 0x1b042dc881116ae 0x1dc60c9847e8827 0x31a3c5c0691339 0x186424280370956) (w 0x23c40c28cbd02ce 0x33644508119041e 0x1df44c640378a56 0x14b430c40c78f66))) (q (q (w 0x31c3e3880b148e 0x136c11382e70f16 0xd7c48c40c780d2 0x237446083c50462) (w 0x25fc46b86cf018e 0x314068888f0b72 0x202a0c2c0570556 0x12ae30c84859162)) (q (w 0x83c08c852b19b2 0x235c0c284db1142 0xaac02b80c512fe 0xf141188c50830b) (w 0x16e436788dd1182 0x3144bf88d7018e 0x15c15580d1111e 0x1fb44b180368f43))))) (q (q (q (w 0x36bc33c40378eae 0x136c0ae86490e52 0xfac46e88c10856 0x1e6c4138d470302) (w 0x3364450820f006e 0x1aa408f82fb0f42 0x235c4478185116a 0x34402b86cf0a56)) (q (w 0x3144bf80c901aa 0x1c4444140378556 0x34423f80c709d6 0xb3c39e85fb0826) (w 0x3440e88411178a 0x57638680c512fe 0x17520c2c4131111 0x83c2e8806909b6))) (q (w 0x21f42eac119059f 0x61406884130f43 0x3144bf80d102ba 0x1bcc444415d8e1a) (w 0x17a40638882830b 0x61437980d110be 0x344062897f0e1a 0x1859ba2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(9,16979255381),(18,66800826099900788803485832),(19,98966516178965),(22,77681453790995008613195909),(26,97019507005258390101475335),(27,628950012374187511845973565465),(28,86441664369572614550798343),(29,51513223638715148703515830934464299026),(37,5152281744856110891827563379024007),(40,972895731106242695),(43,9334863232801367056409),(45,10404391531424638009371),(49,1261025489527668753),(50,292766962805800977),(60,4462669916623847844076646281920645),(62,828762948898177174),(71,9408771818932743168154),(72,131401304367238),(90,124824616366432827151122451),(92,8191075032088595030158),(99,3579060199204919123989),(102,7084410015749225414812),(113,5152281742740121750094793346826382),(137,436899745752399889),(142,1261043631469543441),(148,14906410433261427138592),(149,4685968442363652587568),(150,99512312578073),(166,140204712902846),(170,529896674200279170007562338438),(172,16980279383),(173,626462345231855882339797614620),(174,631425892452771747458244091925),(183,1148555357825917087),(192,11437373174605322534943),(193,23576857594774246954082331),(194,631425892452663661067187200021),(195,4686035998007800537143),(196,65288783476258499906945172),(201,9224371956933029240979),(203,981889732597473426),(206,2398315446752717774868),(217,62870636581021727692275848),(234,119302783664152),(237,67405731857672160349945996),(258,66797431561184412499623956),(260,453132301362538160924125691969),(267,77078355985284595721879725),(285,58337681405932864185557137),(299,65287897906426778783719557),(304,828761848849604741),(307,71333560143779537659986052),(311,3579091732649453232148),(317,153933305790484),(318,1153060609606779089),(327,37479061866046405432614940),(333,96725429056282854917668884),(337,35062243352584862296473608),(340,139103321915545),(341,1139509671972495380),(342,623979815286658158755778363540),(343,1351821),(344,292182262238213470250569220116),(346,38387674710153792818880532),(349,10921796579615731417094),(355,557135889458790364289495687303),(356,77380661294719091550183581),(358,77380661294714143680905388),(359,436896994691325974),(361,77380661294709194334920854),(364,14906410399176231149600),(365,13578452024990328553550),(367,633901772974222062692798529696),(369,77078355737534382970953752),(378,12886352016),(379,15034097808),(383,26296534901074886576562205),(387,9408654724793481027741),(395,1387141674136010772),(399,9445872500152422801565),(405,4058720597062371901472),(410,1148557008301703375),(413,1396149973036613654),(414,38386900045993434027507756),(417,10367592616121956859924),(421,12819161239),(426,1130507972356915350),(430,9408708772937214402710),(433,990898033041580185),(441,17249050688),(442,1270082716897075218),(443,126035017979635242799349786),(446,9298023808193998979227),(449,15237433991081979469849),(451,124258908332187),(452,38388006895679902000398389),(453,1022421581635739802),(456,1819489987679600669),(458,1819487788119474205),(463,115465033918152339079282710),(466,14027366532),(469,105559626096665),(471,106115557138606),(473,139101174472878),(475,1139529467276009619),(481,38386973832963681350492182),(486,139102718009527),(488,41875144472763756836151099224833032332),(490,1135011022027219100),(493,2398360480550639362054),(494,824254400864444569),(498,29319919473864323226796064),(500,77380587633850734446346397),(506,106115691372716),(508,140200686117036),(515,105015642783903),(516,122060220833942),(517,140200551743647),(518,2398346971950109368340),(519,9445881489759491514543),(526,9445746397715199426713),(528,9445746396615687774361),(533,9445872506201683009693),(534,869299743725363377),(538,56826192044970959208398996),(539,1032478869355378396349382189109),(540,38385793119740276307787798),(541,77681453772958617790742664),(558,1837515932202229766),(565,1139534415078629559),(567,69824827482160),(571,224306412503116),(578,194065949990934),(582,517280375533267470266346813816649917022214),(584,126941195970631135958433804),(593,65288783476258500376731796),(594,15906209933),(597,3579091732647238639638),(598,391858251249369095),(601,29319919473864323226796049),(603,1261061223655587857),(604,9445602261633114284177),(612,72240955538811803695046806),(617,465557791779977107522325605536422149931028),(618,22012264465),(628,118761551470739),(629,140204712763580),(644,6789217066326187810969),(648,1531274456545656852),(651,287231408959917638049996210196),(664,8377090783557078043455164143820822),(666,589420569668055323492969959638986383310854),(667,28412966809682178847457288),(677,1148536116774953113),(679,1013428126007681177),(688,1585320401255948368),(689,1720444882952806479),(691,15385107004170954899476),(692,1535760461839237140),(697,9371954918370892693659),(700,11363716799950764785709),(702,12987079838376621506589),(704,8301899612812734611484),(716,1391626030229389320),(717,3468379744108645072903),(727,1139534415615705294),(736,15237582613718174720022),(741,959366236432547972),(746,53332152672281),(749,11363577188362718978073),(756,140204712886465),(778,15054128499941815599136),(783,8302003222551192674454),(796,3309667),(808,1153061707239284943),(825,12618253054838561235026),(827,436887651124191252),(829,1396180210076278806),(831,9445872495206566437012),(832,1842018980395655174),(835,2576153250165031468994611160416276),(839,314471831225602389870454898708),(844,130855172726950),(872,841837009667694601015170072582),(873,6287762396230307252567782931447812),(888,1139534415213011077),(889,9445881522746786308253),(890,9445872500154570547360),(893,1720444884026638398),(894,9335065930523156611253),(904,140204712665277),(913,213856219611140),(914,38387490355315692334956588),(915,216055242866692),(916,218254266122244),(917,1873550777609060432),(918,213861052039244),(919,222652312633348),(920,224851335888900),(921,959366236768223379),(922,37782068102212808392048669),(923,4612100396326377136148),(924,562996686222671901),(925,3984857043629741932592),(926,1153061709319626942),(928,3481873),(929,216060075294796),(931,1153060606586691772),(932,2629943),(933,4575283472122610548780),(934,3350807),(937,3449113),(939,3514649),(940,3547417),(942,3318043),(943,3350811),(944,3416349),(945,3514653),(946,3547423),(948,3252517),(951,314471831225579870772470718484),(952,75566055071188231870718099),(955,2892073),(956,3481897),(958,3547433),(959,217707194990636),(960,57430876234641815261855886),(961,222105241501740),(962,1589875676184707104),(964,29319919505397767626555414),(965,2398315437956356292629),(968,3547445),(969,2548009),(971,3449143),(974,3547447),(975,222657145061452),(976,5829873742166240755737),(978,56826890376898315890443404218128850948),(979,855785096552480918),(985,3547457),(986,1153061709118423239),(988,3252549),(989,1265564827913945120),(990,154486081880089),(994,3481929),(996,140751985369269),(997,3252323),(998,217709342736460),(999,3342435),(1000,126035018231867610875183154),(1001,4612208486566060204064),(1002,130568490055422470280331314),(1003,792336940066607211142237708320),(1005,1337586683192983560),(1006,14093884496544365264951),(1008,4612100396326712680473),(1010,192970331111500),(1012,7674552683927042113669),(1013,14020088513049064284205),(1014,3514711),(1016,6247269378149671555080554283057156),(1017,828761849185075337),(1020,436900843049132052),(1021,29319845686888028388589600),(1022,14093884498193632993367),(1025,292768062317445137),(1027,1441187618913255441),(1028,8117540287062857785477),(1030,948365437604033328960510550038),(1031,140202833862860),(1032,1153061709319733421),(1034,15090697706923012390937),(1036,1153060609606779084),(1037,4649079449018291306540),(1038,14020088513050138124341),(1040,77378373754333815083688096),(1041,3481969),(1042,1747442840008957956),(1045,3121461),(1046,9445872497405791477908),(1047,9445872500154570547348),(1048,9408668240540568223894),(1049,633902378470167539338148495518),(1050,119998505701174801837768708),(1051,117112149426308),(1053,77378373745326616365760657),(1055,1481701871268839432),(1056,14020088505352482988085),(1061,26297199087456976604872748),(1062,1585320401322909721),(1068,10201726985),(1071,139103053717710),(1077,945889557857517472536567668761),(1078,824256598611845150),(1079,66498779238544706290983045),(1083,38386973832974677137874969),(1088,512564606734553706001419346056),(1097,67102393539577835217436817),(1105,1540278906819895303),(1109,8707854093673433104436),(1135,15385147558008279416877),(1136,2892057),(1137,855785096552554646),(1138,14093884498194169839678),(1139,14093884498192558907423),(1140,12618104422856248696854),(1141,940937193163764747767149928516),(1142,1720444882952806462),(1143,6789226077373397647508),(1144,12618009843414641926169),(1145,123709689569425),(1146,11363577188362450542617),(1147,9408812373322977894598),(1148,3383639),(1149,4612068857384486019092),(1150,1481735960290443286),(1151,3383607),(1152,2547993),(1153,292172589650934328110566522900),(1154,292179541232660548004851425302),(1155,38388006895682650443800607),(1156,3416445),(1157,3121505),(1158,309521886338974382107604516944),(1159,38388006945224996063715360),(1160,6287861431433450069477875192479748),(1161,10330568524683647590420),(1162,1153061708313116883),(1163,9445881514501254799550),(1165,105015844151468),(1166,292182262238213470250569220113),(1167,12655038443398636167190),(1168,1540282755446104086),(1169,3457034752923863840212157230219549246897668100),(1170,11437512784544503603222),(1171,436900842579329041),(1172,1153061709319864540),(1173,9371810785588281720979),(1174,12544308438262644121620),(1175,9408812373322977501337),(1176,3383679),(1177,2576175539736011340463570250334263),(1178,314474553190408551085539557407),(1179,56826191963905616159858828),(1180,87421443301508),(1181,9371963917873096016038),(1182,84627943612266493228793864),(1183,37783433390988083417710640),(1184,37783433390989184003178576),(1185,93091568025196665124397081),(1186,106115691282591),(1187,11843381719552336838703),(1188,8117540287063797440665),(1189,292188911588520833979833827348),(1190,3121473),(1191,972895731105456151),(1192,15385147574503101579341),(1193,29319919473846178935898120),(1194,2892119),(1195,314474553264276597673174933536),(1196,38387453493361538668937248),(1197,19647332212727234408218646),(1198,9408668240540568117398),(1199,3416405),(1200,287231409033736142291944996884),(1201,3514721),(1202,2892097),(1203,1445708813008764960),(1205,3449173),(1206,1013428127752511638),(1207,66498779238544706425299091),(1208,1013430876867567764),(1209,1153060607929000084),(1210,14093884496543291547703),(1211,3137857),(1213,869283249036443676),(1214,57429843203460139597349006),(1215,139103322153108),(1216,3320765255823988736044),(1217,846777897163399315),(1218,34730280319139297086324911542025560206),(1219,26296534923593984560586777),(1220,10330469431197724491796),(1221,65287861030954679141466247),(1223,702645111263600673),(1224,38386973832963681350451225),(1225,105015844151461),(1226,3416373),(1227,633901772679051624120669610162),(1228,1855500640340590612),(1229,29319661241973536102719517),(1231,38388006850631808615448607),(1232,3514709),(1233,14093884494344469831742),(1234,950360688727212182),(1235,9335052421375286984858),(1236,67103020661321796974485639),(1237,15384967400829514850324),(1238,8043753310768959438996),(1239,77379554463061318557016224),(1241,118207768879236),(1242,703187724824897537175839735820),(1243,9445602261624456183824),(1245,37783433305389451108917273),(1247,38387453493357689371549721),(1248,314474553190408538990710325280),(1249,2531625),(1250,2398355979149968146440),(1251,5152286701149998147341654684778638),(1252,11363716812595618291732),(1253,3449175),(1254,38388006850641155605127190),(1255,11806488200064138477599),(1256,11806488217657465503775),(1257,3449161),(1258,3579091732649654616072),(1259,436899746087698440),(1260,3579091732649788833800),(1261,1153061709319880926),(1262,3137847),(1263,38387896201690914952200230),(1264,3320765255821304053764),(1265,2140029502323630850052),(1266,139100905971886),(1267,3449129),(1268,959382182505381981),(1269,76471347307691621689229446),(1270,14130777986341454708796),(1271,13023964333070359429180),(1272,309521886338924839761984585760),(1273,11363716799950899028004),(1274,100617461989524),(1275,210469454010749894714980565017),(1276,15237433991081509568534),(1277,11806488200064608370720),(1278,828761849184362517),(1279,11437512784544503603238),(1280,11437553318590417379366),(1281,139100905914525),(1282,314473646569853338256736239648),(1284,5152281742740121736583994464714894),(1285,7047444454062500708488),(1287,28412966863738020437475350),(1288,1148557008301424797),(1289,103366643876021),(1290,12544222866021097578525),(1291,14020097521899197399100),(1292,38388006895662307465281567),(1293,176478126587936),(1294,29319919527907518889558048),(1295,29319919496391666742583325),(1296,37783433354950489835978772),(1297,12617996332616766767159),(1298,287221736446443471758726299680),(1299,287221736446443471758726266900),(1300,193520556802080),(1301,309521886338924840862301519904),(1302,38386973855493775927328800),(1303,140204578291884),(1304,14020088513050674995245),(1305,287231409033736142291944603668),(1306,869299744127836317),(1307,1148555358832697534),(1308,3732416506925883136017055155953672),(1309,1585320401456857105),(1310,810733700538114069),(1311,69824827482120),(1312,309521886338974379358221271060),(1313,114852565098911131373248581),(1314,846777897297813668),(1315,180326417088537),(1316,66497856896837421320347788),(1317,11363577185613537116185),(1318,3579082725450399875080),(1319,140751918506168),(1320,15200680126069894455316),(1321,103915996954781),(1322,12617964804669589348377),(1326,17248010364),(1327,75566055071195379098968221),(1328,9408830389920510238877),(1329,2531609),(1330,103366375415941),(1331,90719910961286),(1332,828761849185280148),(1333,12581062293378654568473),(1334,38386973823950984403214361),(1335,2695449),(1336,104465887043734),(1337,1139527816062607517),(1338,103366375415972),(1339,999917878961684612),(1340,864776896871931929),(1341,119311306506264),(1342,2793753),(1343,10367592633716290650132),(1344,102762974748764479068676164),(1345,140751985369241),(1346,287229897544375165541547163668),(1347,945889557857643590370040889423),(1349,19647258394216945212899348),(1350,19647332181193240051105812),(1351,1153061709319880894),(1352,972895731307806868),(1353,139103322153144),(1354,12618104419006816870422),(1355,1445673074249875464),(1356,153933775577110),(1357,10330415389651463372805),(1359,15790975927630359339028),(1360,959367336615452819),(1361,554659403773521579766935830664),(1362,1445708812874547232),(1363,29319845686888028522807328),(1364,11806479192864883712025),(1366,66499000599473590939918484),(1367,6936768500367971418221),(1368,1148518522441425049),(1369,855784546461016217),(1370,562997787881807901),(1372,162730942447641),(1373,77378373754333815486283921),(1374,12544348967910376710169),(1375,7822122132367738052740),(1376,77380661164111953577377937),(1377,140752589611192),(1378,950362887817699476),(1379,9445881522745175892125),(1380,1261055728110739476),(1381,140752589594808),(1382,123709353894072),(1383,1144019871287582878),(1384,963857191877664901),(1385,66497856833787026402869393),(1386,9408857399971791863974),(1387,77380070868302694383354000),(1388,9298023809294114586780),(1389,8302007728900404797638),(1390,106115557081245),(1391,38386973832974677137874966),(1392,3320805793169309999122),(1393,26297162157935633918795784),(1394,35666890761360860283920409),(1395,65288783476258500376731781),(1396,14093884498192089145375),(1397,77378373727311667630702749),(1398,77379554463065167451390111),(1399,77379554463061318959366301),(1400,77379554476576516559077533),(1401,77380661420819881116754098),(1402,65289927304998759641268374),(1403,123709555220664),(1404,7969822190145161576581),(1406,9445602261634590695569),(1408,71937838568131166416920721),(1409,7121271974300132548756),(1410,3320796782121629925382),(1411,855785096552530095),(1412,8117504253864033755205),(1413,3136320334185749331972),(1414,75564874335441879278280861),(1415,139103322218702),(1416,9408708773487305965734),(1417,846777897163235461),(1418,633883637832414120660243316884),(1419,7969952822025031950489),(1420,1022420481855627428),(1421,180333128056857),(1422,139100503318654),(1423,968391031027835033),(1424,77380587633861180880781472),(1425,9408852906269715513494),(1426,77378373727311667765043360),(1427,828762948696719495),(1428,9371810781190369296534),(1429,9298023808193663434908),(1431,828762948898250902),(1432,9408852906269715611798),(1433,963870386419851397),(1434,636369190424472543453699539080),(1435,9408668240540769550486),(1436,105564995960997),(1437,76773873924016205959708820),(1438,1148524020133961878),(1440,140204712583349),(1441,1179697),(1442,954848893111279751),(1443,1148519072331612335),(1444,104465887043719),(1445,828762948696924319),(1446,999917878961823894),(1447,9335065929974743187604),(1448,12544348966810663952413),(1449,314474553264218049226603929629),(1450,124258102853743),(1452,7969952822021810364549),(1453,1153061709118161063),(1454,105562780467249),(1455,138004682817702),(1456,9445881514501053399206),(1457,93701196901639459355156502),(1458,9445881505701738938527),(1459,828762948294140054),(1460,123709555220661),(1461,180326417072136),(1462,12987070831177568526368),(1463,3579051193653321211912),(1464,15906472101),(1465,7859141737249454276765),(1466,1153061709319749822),(1468,9445872497403912192181),(1469,106115355779217),(1470,1787959290313760772),(1471,76472122102460217629556876),(1472,224306882363473),(1473,1130522268155822230),(1474,89467299877558282453549064),(1475,175926223011872),(1476,7932901679850289528979),(1477,972895731106103431),(1479,38387748641265069089865760),(1481,11437512784544503373843),(1482,7121271975400583717014),(1483,968380035039142047),(1484,972895731106177159),(1485,12987079838376621940768),(1486,9445881522746920779806),(1487,2352987320682783589940046306942996),(1489,1148557007630377119),(1490,13691822245),(1491,9335025395928627847325),(1492,7895918079571503816727),(1493,8117540287063797440645),(1494,520009945263166711303397157643139103965228),(1495,11437512798288398925831),(1496,1148557008100139191),(1497,58337607596435821894566047),(1499,1585320400853245984),(1502,93696437024583479422345241),(1503,7969961827575153287318),(1504,14020088509750529499195),(1505,999917878962176071),(1507,118209782145156),(1508,103366375415980),(1509,180325276237849),(1510,1477234009393643528),(1512,15906414724),(1515,115457101795695840645996606),(1516,968361341193699460),(1517,1130504673687797908),(1518,1445673074249859080),(1519,1148538315999994054),(1520,2951785314162053398536),(1521,959372835784401053),(1522,1932061834005889032),(1524,972894631594459268),(1525,7969817686545936883848),(1526,120960709206164),(1528,123709890928846),(1529,65288783476248604302254213),(1530,1402114696782375190536),(1531,314474553190431072933779046432),(1532,1824027674583752780),(1533,18740379517029239962648584),(1534,1783495277937418316),(1535,122609976574111),(1536,140751918268569),(1538,139103322177720),(1539,1771058585455820980232),(1540,140202833805496),(1541,117661771554950),(1542,140202833543321),(1543,140202229637304),(1544,139102718009528),(1545,65288783485265699161669767),(1546,13023932792477858807830),(1547,292183169190877664491052728342),(1548,950360688727081095),(1549,1153060607123431581),(1550,65289927187903518518485139),(1551,57430433512784046031290513),(1552,65289927250955564112724121),(1553,292183169117068167447486660639),(1555,7969822189595405721735),(1556,4058720595962860273696),(1558,13221855397),(1559,7969822190145161560199),(1560,7859141737249454104708),(1561,828761849185075332),(1563,6936804533563573829764),(1565,12986944724889504325663),(1567,9445872506202488479932),(1568,55616491367525793297211525),(1569,450660652856521586483122995334),(1570,14093884498192559169598),(1571,828762948696793223),(1572,1148557007496159389),(1573,1139528917520490680),(1574,1139534415213011140),(1575,37783285731457754636484630),(1577,8302034753247350628512),(1578,990910679573217413),(1580,10330613566177009647636),(1581,103670074941846170930438166),(1583,12581201908815595192340),(1584,292183169117068167445876023318),(1585,29319845718422571293335581),(1586,11363577191111095369757),(1588,9335178530960543547549),(1589,1153061709319364767),(1590,544758906216522944908151144581),(1593,1153061709118423247),(1594,77379554490087314904318097),(1595,972895731106570390),(1596,846776247694598292),(1597,2474746160557239841457292339200020),(1598,869298094323679380),(1599,140751918342297),(1600,1139528917520195732),(1601,972894631594926228),(1602,1148536666665402575),(1603,292173496603584993957834391574),(1604,12986944727638753157151),(1605,1441187619047473169),(1606,14093884498192558989367),(1607,103669890568996971143118898),(1608,999917878962176135),(1609,122060220833927),(1611,77380661308244735986753693),(1612,115457101809195093984813111),(1613,9335025395928627650713),(1616,11806479192865823236121),(1617,990910679572709523),(1619,1013428677844312271),(1620,9445872495206566863053),(1621,140751985352857),(1622,5192925808548567077803172094984345),(1623,68010268680583500598075549),(1625,130857051930663),(1627,2695489),(1628,202317522141249),(1630,12986944727638752878617),(1631,999919528296767638),(1634,140204712853688),(1635,140751784050841),(1636,972895729025867926),(1637,9335065929974743187652),(1638,7859141737249454194841),(1639,7969880750134456926341),(1640,65289927187904617560219783),(1641,9371954918370355814558),(1643,77681749056007523851034782),(1645,86321931657350),(1646,38386715538020300621275180),(1647,9445872513898734149806),(1649,8302034750497363517593),(1652,77380513590157164810723488),(1653,945889557857517472536567668758),(1655,1400655222401368112),(1657,123709488111797),(1658,959382182505652377),(1659,950360688592978068),(1660,139103321890969),(1661,140751918243993),(1662,140202833797304),(1663,140751784026265),(1664,1148555358832550047),(1665,102763306875732796166021140),(1666,10330307299411780313096),(1668,139103321907353),(1670,9445746396616225054880),(1672,139102718009497),(1673,4612122914324513988628),(1675,13221601412),(1676,7010555477762455486575),(1677,711654512695975969),(1679,26296165952668867930267652),(1680,111225750692521606445121612),(1681,76776087713465529613615257),(1683,10330469432297236119560),(1684,10330568530181138620424),(1687,139103322169528),(1688,202317522280496),(1689,28412966877248818111520788),(1690,869298094323564692),(1691,7822122094977765023765),(1692,8744747577974843482260),(1693,29017651170518961356374044),(1695,864795044384989340),(1697,1783478785128718412),(1698,824246153117843588),(1699,11437373172956055117849),(1700,8781668101465398689926),(1701,14093884498192760496190),(1702,65288783485255803556921476),(1703,10330559516384411435016),(1705,4612176960270029504558),(1706,1148555359906439358),(1707,15237433991081509568537),(1708,1819524072808636460),(1709,462803294684612302385835087046085414412309),(1710,38386973832963681350451231),(1711,38386973832966430800666646),(1712,959367338091815044),(1714,67103352950426848959185046),(1715,846776246755106969),(1717,14020088509751603454037),(1718,162730942431257),(1719,4612122914324849532953),(1721,990910679573217484),(1722,12987079838376689066064),(1723,1585336894333091927),(1724,65289853441461269392728214),(1725,215421214167837361072901398536),(1726,100617462054973),(1728,948300457841229042642370093078),(1729,38388006882169101775986713),(1733,11363757363134139375652),(1734,12987985061900783452168),(1735,180325276221465),(1736,17531453733450005816164356),(1737,175926223028284),(1738,14020088509751603191861),(1739,29319771904421380357472300),(1740,1441220604597878829),(1741,65289263105105319632732293),(1742,8117540287059636330629),(1743,103374594995273491332653087),(1744,6491138631658601506050866701312037),(1745,1441205211435089937),(1746,99516339626118),(1748,1387144422915153940),(1750,59847953106111429574983815),(1751,26575585329),(1752,1783494178157273166),(1753,139103052759068),(1756,66499000473372251483439244),(1758,1022576255735541137062188507191),(1759,1315111018065862660),(1760,563004385488707662),(1761,7010591510957521100935),(1762,202317387923521),(1763,1819489987813892140),(1764,1148524020670898357),(1768,140204712779935),(1771,98966247743509),(1772,725163654659670032),(1774,626464157218668824716580651153),(1776,633902378470176560832933511326),(1777,1148540515157377183),(1778,140202699489439),(1779,9408699769036695920797),(1783,1842018978516606982),(1784,14093884496544902135855),(1785,123710025072799),(1787,126045569787493271967776818),(1788,7084198277837396090905),(1790,8301863581822666064020),(1791,68010047175525681025196180),(1793,9371774752393350267028),(1796,71286747986513444843938866176253411348),(1797,770034372027221647547028389908),(1798,6288012498204055296689849099542550),(1800,689133765109252126),(1801,1661864000788758560),(1802,140204712624300),(1805,309514329408786528776199782420),(1807,123709890871453),(1808,1148555358832697503),(1810,1441187619047596064),(1812,1153061709319749852),(1813,77380587521269540660175005),(1817,37782363340203724858834988),(1819,1148518522240098457),(1821,436900845264027665),(1823,19647369106213181461676036),(1824,1722613296613148646738419653157515628980571064851975290900),(1825,1139548159779283101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561413,get4 s1561413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a209c7a11111 0x20643d0c47908f6 0x312437383b91066 0x5740c284130b72) (w 0x25fc01b86c10e1a 0xaac06880c50a56 0x280c27583e8806f 0x1c343608c6b1ba2)) (q (w 0x225c106878a82bb 0x56c068888502ba 0x225c08c852b0662 0xaac068888502ba) (w 0xdc00980571196 0xe344c388b682b7 0x1b040098a111c86 0x37842d385e8830b))) (q (q (w 0x351c0c083d7116e 0xbec00988970a56 0x23c423686188303 0x1d5c3f6896302ce) (w 0x83c2e881810f36 0x56c4578185118a 0x1c340ae88970232 0x4c01b88cb110a)) (q (w 0xde15580d100ae 0x186440288230ce1 0x2d9454785c50cae 0x22ac4088cdf0c92) (w 0x136c45686c10d9e 0x1bcc43f821b10be 0x22b43868dd118d6 0x56c2ea889082b7)))) (q (q (q (w 0x22944bf88a700ae 0xdc15580c50026 0x1c8c3a280e480af 0x5761178ddc82b7) (w 0x27fa02bc05710f1 0xf920c0c3f104d6 0x2920c2c4db05ce 0xfd43d342ab810a)) (q (w 0xf962298cca8773 0x18dc6568ca90d26 0x16ac38c80fb02da 0xfa62ab897f1526) (w 0xd321f8c4fb0a41 0x15cc0ff43f58d36 0x104e044888103ee 0x11b647f88f91b3d))) (q (q (w 0x10522b9c5571a21 0x38522eac2910526 0x134c1c140cd819a 0x1d3c4ca88ff11f2) (w 0x27e44cc44d38ea2 0x1bce5318c588ce3 0x2b223c5c83f08e5 0x134e08f85cf09a6)) (q (w 0x24a440c849d0a51 0xd9435947a78d82 0x1a545b886e48f87 0x147463e86e5865e) (w 0xefc1b28b790b6a 0x1a4c29043bf8f86 0x16ac62a83e4904f 0x9cc231864687cb))))) (q (q (q (q (w 0x2dc08346658cca 0xe0c3a78d289067 0x20fe2ab8a829073 0x3321a1c3431591) (w 0x1cf467f883f042e 0x20e39f8082842f 0x2c8239ec35f0d65 0x16ac1f4816d0d82)) (q (w 0xfa62a9882f1526 0x18da39fc69307c9 0x1b9c13e84338866 0x32a4219874690cb) (w 0x219434983e50a42 0x1a4c66544338b56 0x219661f86e717a2 0xa1a43fc323020a))) (q (q (w 0x21fa440c2e710b2 0x32a439f48838b56 0x59239fc5ab04fa 0x17c419a488f818a) (w 0x224604684ca866b 0x186a1c8c39105b1 0xf7c712458d8b1a 0x40c43443918722)) (q (w 0x247c406839e9143 0x32221cfc3f3024a 0x3892406c46d0ffe 0xa9c17843e787ce) (w 0x19ce276867285e3 0x380a413c8270dcd 0x229607e8359026e 0x5ca2c6c4d90b19)))) (q (q (q (w 0xa243a5417380d6 0x1d0c40b82db0cbe 0xe4216dc4db1a42 0x13ec53043918f3e) (w 0x1a6633486988e97 0x229e3748b710659 0xcaa063c0c70ced 0x1c145ba86570b8a)) (q (w 0x171c16d48ab8d82 0x136c5238619095e 0x1f14411880b1b1a 0x47c0b387550eb2) (w 0x22cc11380690d9e 0x1e1445542db963a 0xb9c17182210c32 0xb6c43d886909b6))) (q (q (w 0xb6e46980571836 0x85e2dc821710bd 0x614110822910b5 0x2dd46f085c50556) (w 0x5b40b8800b019a 0xe3407580fb01ee 0x1b9c3d384a508f6 0x24a4408881904fa)) (q (w 0x155c67f841b0a56 0x33646986c1198e 0x336066841b042d 0x236a0b8c0f70cfd) (w 0x5c2066c2db019a 0x5c660d80570aae 0x222c110839b0309 0x5c410bc5cf1152)))))) (q (q (q (q (q (w 0x173c0c242db819a 0x1b92171ccff131e 0x2de44cb85b50a3a 0x12941c682e2894b) (w 0x22ca0b8c1710d66 0xb8e43c82e71322 0xb6c67f817106b6 0x2e92066c8d3019a)) (q (w 0x31e434d8b171906 0x5c607e8557065e 0x14a434d8c2d1999 0x5c41e486e11292) (w 0x172a0b8c55701fa 0x9c44f289eb14ca 0xd6c1828b49069a 0xb8c46d42db80ae))) (q (q (w 0x31a424e88a685c7 0x2e9c29486930d36 0x40c53983cb0d5e 0xb6c17143c98b72) (w 0xb9c51c42db87ae 0xd6c4c7887900d2 0xf2416d82e3060a 0x333a16dc70d00ae)) (q (w 0x1a6c609800b0412 0x4346ec81768413 0xf8c6ae83c31c76 0x22a435682091166) (w 0xf240cd85cf09b6 0x16e42948c9b076e 0x2974173855701ee 0xd9c0b842098d9e)))) (q (q (q (w 0x82410b8a5c82e3 0x234c16d81710d9e 0x5c61b980cd819a 0x33402b83bf1179) (w 0x15cc45e417182e2 0x15a066c0cd02e2 0x2a4c4bf888307d2 0x33429587190aa6)) (q (w 0x5c62f0839e819b 0x1de43d887d71571 0x82617387550eae 0x85e35f83ed0df1) (w 0x1a4c1aa86450a89 0x16f216dc7070e12 0xd7c60742e38ade 0xdce2a88cc486ab))) (q (q (w 0xe7e2a6835f15ed 0x2e521dfc24b18a5 0x3640b143c986be 0xfa61d48a2a8797) (w 0x1b5a252c21b0b1e 0x3642257c3011aa6 0x19b440e451d84d6 0x24c442486f70adf)) (q (w 0xc6c34787870f22 0x1a9c35b86a105f6 0x1e743c889228ae7 0x8346bd45cb85f6) (w 0x2df41a0464587c2 0xbec06480d50a3a 0x19fe3538bbc8cdb 0x1a3e3ab89a11c11))))) (q (q (q (q (w 0x1a7c06f8c5f16a1 0x1be616588208dcb 0x167c361847b1031 0x1e1616884168b3f) (w 0x1e9e111820d10b9 0x1e9c44a820b10c1 0xd5c37e873c8f4f 0x2b0a39ec0570e3a)) (q (w 0x11ac46147d78e3a 0x2d3a235c73d0fae 0x13e42a386f1020e 0x11ae1af846a8e7b) (w 0x233a3ebc35f1585 0x11ae23588118026 0x3424235871d0fad 0x1f5e2f58c7488d7))) (q (q (w 0x1b72410c005029d 0x1bea36dc6db0cfa 0x1d2a36ec5d30cb2 0x440b146fb8b4a) (w 0x1d2433d401182ce 0x1d2e1f189c1084a 0xcf61d083930679 0x1d4c5c980110e61)) (q (w 0x463d487ad11fe 0x2176149829505e5 0x25c22bcc3a70af1 0x18fc29e485f8206) (w 0x21a638387090d26 0x2d6a43dc71f1505 0x2bca1a3c695068e 0xa9c14b8a2f06f6)))) (q (q (q (w 0xffc20784450882 0xd1e1a383529107 0x2baa453c0b702a1 0x92c1de8441085a) (w 0x22b6152843e9157 0x5a408680c511dd 0x345c29448af82ce 0x22d61ce84229163)) (q (w 0x178a460c4e5195d 0x320c22945e38fca 0x232e2e28bc28fcb 0x109a46bce131a61) (w 0x89c1738a47196e 0x23be17388d691bb 0x23ae225864b11d5 0x18c2478c5ad0a51))) (q (q (w 0x6d44324919892a 0x20bc39f81070c6e 0x88c21441078b56 0x88c031473f85d6) (w 0x20be2d6885e80c7 0x14f2083c547020d 0x371a2a3c5ed0a9a 0x321a16cc2d90742)) (q (w 0x56a42fc2fb073a 0x192c36a415b8b0e 0x247e32b8cb290cb 0x1cba475c59111d5) (w 0x1b52491c0cb01ae 0x152429249299aa6 0xc141d78c7c9293 0x25c60348d4e92d3))))))) (q (q (q (q (q (q (w 0x293a4bcc52b0259 0x16b429049878e2a 0xb342fa8150931b 0x23c2166c305166e) (w 0x8e44d445558aaa 0x17ac64848f18be6 0x26662f28c90932f 0x36f2387c70f0b3d)) (q (w 0x134588499d89ea 0x26a61828357167a 0x1c9a4d8c0fd0651 0x1c4c64b47278192) (w 0x320c5d285249373 0x201a197c32f137b 0x139423f48078452 0x1b961d486e49383))) (q (q (w 0x33d24f5c69b065d 0xa1a3f2c5570fca 0x116429b42878fb6 0x162c30d45378b9a) (w 0xd0e17d83428fb7 0x2b72404c02f1011 0xe7451249f985da 0x2a944034a078d42)) (q (w 0x2cd4404480789ba 0x22d2506c0fb0042 0x133c3c44a1185ce 0x13e44a447898b9a) (w 0x28be0a18bd8944b 0x13e4017802b1291 0x16dc2d2847e8057 0x28e622f8ada9293)))) (q (q (q (w 0x2b252bcbf11011 0x7120efc0a703be 0x73a05fc0b7017e 0x113a1bec1c706fa) (w 0x87421444838906 0x1c74219421d8746 0x24c03780a68853 0x34fc12882a70012)) (q (w 0x1b140da83cf0e7a 0x16ac37186eb135e 0x11e43788bd1169e 0x31341f2849f0926) (w 0x10a429f85ef0a82 0x179465f409389f2 0xf962d28522879f 0x36b2219c0f70aa9))) (q (q (w 0x2144e384130586 0xd842ab81768827 0x13f407885228aab 0x1d5c03481688bcb) (w 0x34451346c581a6 0x2352375c2fb0432 0x366a38eccc51812 0x1cf662a85250c56)) (q (w 0x5f42918023106d 0x9142d68433185e 0x3044de8ccc8867 0x18ac0bb8c2f0016) (w 0x18ac29448d58a46 0x29a46668c2f185a 0x235434d84fd0016 0x283467b873c91ab))))) (q (q (q (q (w 0x844645473d91aa 0xd1431f8b228423 0x23562f687070e06 0x151c31f83450e11) (w 0x1c4c46a86931662 0xd1667e85ed0a9a 0x151e1f38bf90f05 0x2fda46ac1330a81)) (q (w 0x125423f49af8b9e 0x27b64f68c8c938f 0x1e623d85b100f1 0x1c12328c7130ca1) (w 0xc3457a4a0d95ae 0x296e0738dfc94b3 0x2a0e1c187ff1979 0x29da544c06916dd))) (q (q (w 0x115c3c54a8f945e 0x1524204853d021a 0x253c4ec4a9d89f2 0x136c54e85c50956) (w 0x152454ec4f900d2 0x41c0778832954b 0x1c64378809312e6 0x273a049cd2f0a9a)) (q (w 0x17145154107841a 0x1a7c2778a328de3 0x27bc30848338b0e 0x1eea4b9c69f0b0e) (w 0x12de11284b709c2 0x2aba3ddc3010a39 0x52c1e449cf84b2 0x28ae664835293df)))) (q (q (q (w 0x2392555c3fd0792 0x19e2557c6a51b02 0x27e441d4ab785c2 0x29f4496483b95d6) (w 0xc3c06149f99592 0x17c02c872894fb 0x13cc28e834080b3 0x245447b405f8d1a)) (q (w 0x1f761f187dc91ef 0x2b0e2a88139197d 0x14f62a484f90a79 0x2b5e2eb820f0c31) (w 0xd2634d83490a89 0x334a56dc0290015 0x5c28a4af388f2 0x2a0212fc25f089a))) (q (q (w 0x1ac1554a818896 0x174c267861095eb 0xc340a2835095ef 0x2bee07d8b58828b) (w 0x2a57fc0fb1b39 0x2c5e6498409016e 0x297a0cac1951711 0x16946dc4a5f8b4a)) (q (w 0x2dec56e8a48963b 0x2c5c5f64a4985da 0x2c8627c854918aa 0xfa2591c3e31b45) (w 0xfa635b858f0d42 0x1e4406f89c91429 0x2726400895f1016 0x1e2596ca7b0a45)))))) (q (q (q (q (q (w 0x1e6122800701e6 0x246a393c0d50e4d 0x1e0248dc379054e 0x1e061178b7b07ee) (w 0xb9c65c891f0509 0x43c08a8728923f 0x45654b8b86821f 0xaea104c20902d1)) (q (w 0x1edc22780010036 0x63a1872d0eda 0x2c9a15dc6c915a9 0x20c459d413b8276) (w 0x2e123a1c30514d2 0x1db61828259064a 0x20c6083820d152d 0x21d2104c0690411))) (q (q (w 0x2d7254bc8730026 0x2cc642c828505ce 0x2cd604584e3014d 0x37e39c80df11f5) (w 0x87239cc7130f91 0x2ac4452421d85ca 0x1f5e12787d6914b 0x181247dc0d11a09)) (q (w 0x5ca59bc47908f6 0xf3c4794173826a 0x108c14e86d69677 0x15645f5429d8742) (w 0x15a428a43a18472 0x267e103899e8ad3 0xe8c211894d142d 0x63c0fe494d87c6)))) (q (q (q (w 0x2d3e38d8c7e967f 0x6522fcc5f91585 0x1a846ca4195861e 0x85e35382169587) (w 0x26324ccc4ff1331 0x140446a498d8aa6 0x19462f886508a03 0x35aa46ac4fb14bd)) (q (w 0x1aa45d74a5f8d3e 0x5c6352817096a3 0x23da2bcc6a10af1 0x1a4415d48f78bfa) (w 0x37e1d480de8577 0x1e223f2c0fd0fc9 0x91c524478988b2 0x19c608f86709493))) (q (q (w 0x2a0a252c6a10949 0x1a8c2b44a838ba2 0x261626089848ad3 0x14c2403c229100d) (w 0x64423f45318d4a 0x2cae1488b2a96af 0x157e35c855f0db1 0x270235cc159119d)) (q (w 0x305a4e0c6371a1a 0x28725acc227023e 0xe7417d88df1b8e 0x143c00c8d1f0e5e) (w 0x2004093812112be 0x13bc5b68a33182e 0x1a8418d41218b0e 0x299c196412785f6))))) (q (q (q (q (w 0xea44a14a1d9b4a 0x4f400549438d42 0xdc41b7833e827b 0x16b42a989b886df) (w 0x2b7403a81ca86e3 0x1cf2200c401128a 0x3bc651473d81fa 0xef438f84409467)) (q (w 0x22b41934b5b86ca 0x198c34a82bb075e 0xc9e38487070c7e 0x17602e80d702c9) (w 0x1a2c199829d0a39 0x2bb2199c3030602 0xcea456c5ef1232 0xcce1f1833f0666))) (q (q (w 0x6340e2891b03f9 0x12144264b5d8172 0x120c2384b6f844e 0x32ac454448388e6) (w 0xf84034883896e3 0x2dd625d847e9073 0x2c825bbc455094d 0x18ac5904b8597e2)) (q (w 0x1e4c19d46218c42 0x2c545ad462b9572 0x6442d085748f27 0x1e743d98da0962b) (w 0x2e4634a8702971b 0x72c0fc856b0b79 0xc361868ab28b7b 0x220a074c0e90015)))) (q (q (q (w 0x33a41794b9582d6 0x111422082a7141a 0x1b400542f387fe 0x1b1c2fd8706888b) (w 0x244c7208d329743 0x1a8c27786a9023e 0x2a489c22701b2 0x1a6c6184ba580d6)) (q (w 0x8467b47e58fca 0x104a5d3c0fd15f6 0x8d40b94baf8c06 0x13c42798b04976b) (w 0x2a9a5dcc5110a26 0xd52553c2e709b6 0xd561ae8715172a 0xef41b2871f0f25))) (q (q (w 0x37bc22e435d8496 0x11dc5c087da88bb 0x185630a85cd0b8e 0x4523c9c6ad06a5) (w 0x1ab438147db8232 0x2e5622c8bcc9703 0x321a5ddc5cf1b05 0xd25dec3930602)) (q (w 0x2a5419f4035823e 0x2a5635488ff11f2 0x21925e1c4510a51 0xe4c19e86591c66) (w 0x108c6f886f711ca 0x1eb442188511b32 0x210e35286b70d3e 0x2bba432ce331251)))))))) (q (q (q (q (q (q (q (w 0x164c4a649298466 0x1ab43da494d8d3e 0x13e458b8be88f6b 0x215c3d98b2295df) (w 0xe8c2c787fa9647 0x2c8c64c47fb8442 0x117c2f58ce29647 0x95e0798256978b)) (q (w 0x162c30884870da9 0x1c5c41d82f2890f 0x1a34279803a8e2f 0x7140c7823a8077) (w 0x290e2448a42979b 0x11fa5e7c3fb160d 0x1c1a4cbc999132e 0x174425546c78d8e))) (q (q (w 0xd9c1be4999841e 0x28c5bd82a7019a 0x21bc0e3818f03c6 0x4e470888cf00e6) (w 0x7440ba817d1316 0x78e2ab822d01ee 0xa5c23f8baf0015 0x7fc0c78191031a)) (q (w 0x1d449c822f12fa 0x326446d42a780ee 0x101c20588bd1166 0xdec061437d928a) (w 0x11fc14b800b09f6 0x7dc0458089010a 0x23541bf829686f7 0x22c0f8808908fe)))) (q (q (q (w 0x35120f8c07700ea 0x9a46ab437f9542 0x2b741d88b7b05aa 0x21be47c886b117a) (w 0x121c27a82a11301 0x1adc50782170dae 0x9a417d86a10632 0xae416a88a911b2)) (q (w 0xef41e283b116f6 0x1e1c41e838d15ba 0x33aa150c86f0ffe 0xa8615088bd18b6) (w 0x13b41d8c4530a4d 0x121e35489cb0a66 0xa82293c6fb1bc5 0x13ec23f84a9098a))) (q (q (w 0x70c24388510762 0x22cc49c8879021a 0x149c46d85c506fe 0x6f41bd81f103fa) (w 0x6b4117807500e6 0x28bc46742a180ee 0x7f46f988d30542 0x1d4117837b03e2)) (q (w 0x6b40de807300ee 0x2c332847e83e3 0xec434b84fb09fa 0x173c4908c868543) (w 0xdee353822718b6 0x102c1bc82a1082d 0x70c0f88945080e 0x1cc03b8075037a))))) (q (q (q (q (w 0x27604e84ca837b 0x118416582d100a6 0x6440a4847f03fe 0x8bc4b781c90016) (w 0x2ffc04481bd00e6 0x28bc0fc41f180ee 0x8bc5ff81f1035e 0x7c6044807300ee)) (q (w 0x21e4150cbbb1165 0x24e41bf88db082f 0x11fc46981f9011e 0x16942d681af11b2) (w 0xb5c68c41af8b72 0x2aa230c991137e 0x132a163c4e3058e 0x236c33382d5013e))) (q (q (w 0xb1c4698461090f 0x13c02688791166 0x79449c837f0082 0x6bc4b7800b08fe) (w 0x1cc0de822f0112 0x78a333c19100ee 0x11404e46d780d6 0x14c25d80aa813b)) (q (w 0xb2c16882c5013a 0x64423f866703fe 0x6bc4b781c90016 0x6f40398077045e) (w 0x6be0f888cf0112 0xdfc43c84611165 0xb141618413054e 0x233c0448073045e)))) (q (q (q (w 0x2ab2230c8d311b6 0x10c16a46678b4a 0x7b40f384130136 0x2c0415041e78112) (w 0x1ac04d804310f2 0x26c23080aa8137 0x79c0e485b911b2 0x236c0f888cf0112)) (q (w 0x13146f988d30a4e 0x6f4333847f097a 0x26e0d78077045e 0x2eec43c855717d1) (w 0x13f445985b911b2 0x26c0058aa112de 0x149c6f988db11a6 0x8bc0f888cf035e))) (q (q (w 0x26e0de807300ee 0x6be205860303f9 0x2eec467819517b1 0x101c49c88b310f2) (w 0x6560c78b3f03f2 0x5d4035883717d1 0x22cc5dd88790aae 0x105a0f3c40703e6)) (q (w 0x79c0fb893906fe 0x236c0ca8bff119e 0x16b446c88d3035e 0xa5c0c781c90b72) (w 0x22c03980750136 0x8bc0de866708fe 0xa546a4409b80ee 0x13432341958716)))))) (q (q (q (q (q (w 0xe2c0fb837f032a 0x283a0cac22f031e 0xbec3f584d91096 0xfb43088c7d1152) (w 0x355c557883d0ffe 0x30446c88790d6e 0x15dc2dc810d1272 0x6344b788b303ee)) (q (w 0x9a4021800b1542 0x2dec15c80ab05aa 0x234c4678195052e 0x131425e84c311b6) (w 0x17142938df317fe 0x11fc04584a900e6 0x1dc11781bd0cce 0x1d404d88bd128a))) (q (q (w 0x1344c280aa832b 0x6340d7c00b0082 0x2cfc0fe81ff16f6 0x26c45e8945032a) (w 0x8bc333847f0116 0x6f4039807700ea 0x233c26988b28137 0x2ffc1bf88db11a6)) (q (w 0x7f40fb85271be6 0x6a40628077045e 0x40c45480f710f2 0x26c077800b010a) (w 0x2644467419580e6 0x6f66f98bff11a6 0x264446985530c5d 0x6f40fc8149119e)))) (q (q (q (w 0x1dc11782d7013e 0x3dc43c81a9037e 0x26c077800b010a 0x236c4a288bd00e6) (w 0x65420388b30816 0x13ec4c6409f80ea 0x234c271847f08a6 0x1e743f6885710d6)) (q (w 0x249446781b30f36 0x7e408681490082 0x21e40d48077045e 0x21408188a901ee) (w 0x1cc04d80ef0016 0x1a9c4a288bd07ae 0x101c459840b11b6 0x27e04f8075032a))) (q (q (w 0x234c467811f0785 0x236c04f8df317fe 0x101c20588bd1166 0x21e44548195128a) (w 0x1d404d80f70206 0x1aa45ac409b80ee 0xef41328d34813f 0x3146eb809f117a)) (q (w 0x13bc354811f1296 0x4c46c85870d3e 0xef461b419582ae 0x6a60628dd706ae) (w 0x10f204cc0990f01 0x307c56e41b386be 0x2640d9822f035a 0x1714117894b021a))))) (q (q (q (q (w 0x161c34f8075080e 0x37cc469801311b2 0x2ffc467809b118e 0x1c544db409980ee) (w 0x26435288db06be 0x2540e8819b0352 0x233c0ca88b302ae 0x1dc6f988d317fe)) (q (w 0x1cc04d88c70b8a 0x35f436c409980ea 0x43453841a98d06 0x200448481a9182e) (w 0x89c6b78b6d1152 0x22cc2038099117a 0x17140398075032a 0x23642c3869f09de))) (q (q (w 0x234c5ff88cf0026 0x26c46380771be6 0x2c02182a68133 0xd84186808906a6) (w 0x37cc03a840707ba 0x21e449c807717fe 0x2e920cac0730132 0x8bc0fb82a7031a)) (q (w 0x24e403b8bff1be6 0x6a6039809910f2 0x2c2b880e714f9 0x2140f5847f052e) (w 0x1dc03a808b0112 0x1cc04c88791272 0x23a41ce8d1e8133 0x65445986a90db2)))) (q (q (q (w 0x236c35b85c50336 0x21444e589090816 0x257c289850f0032 0x2640d4837d109e) (w 0x23642c3869f00ea 0x37cc46984ef0026 0x2ffc467809b118e 0x251445e401980ee)) (q (w 0x1d404c81a90032 0x2dec0d7847e8033 0x2cfc0ff8191031a 0x1cc03b822f03fa) (w 0x26603a89450032 0x2c365830f1619 0x21423f829715ba 0x251404c808b0112))) (q (q (w 0x266039807700ea 0x64c18781c31619 0x11fc14b800b0d96 0x1d40458089010a) (w 0x64e00c807300ee 0xb1c4698adf090d 0x13c02688b3119e 0x2c0a381490082)) (q (w 0x63414b810d08fe 0x7f459f81ff0322 0x1dc03a822f0326 0x6404d88c700e6) (w 0x233a0c9c099117a 0x24e40a4887910ee 0x12ec271805311a6 0xb2c162809d0156))))))) (q (q (q (q (q (q (w 0x22cc45e82970f0a 0x27620588db080e 0x254423b8def0d1d 0x195c37b884f10aa) (w 0x360c27185d90996 0x2364469869f0d6e 0x233c00984ef10ee 0x43449c814910f2)) (q (w 0x27414a804b1412 0x1a9c1eb88bd0952 0x102c46d84071166 0x19a4323404b8066) (w 0xa541c285750d2e 0x234c2d081910032 0x231c04c88bd10ee 0x236c20388b30136))) (q (q (w 0x11fc03a81930816 0xa74432409d80ee 0xcfc3d888470602 0x65634f8e0b0d1e) (w 0x192c287896b0921 0x2c1439484771b62 0x65406580d71bde 0xae416280ab099a)) (q (w 0x360c2ef809d052e 0x13bc46c869f0d6e 0x13443c88cf0026 0x24e40a48041009e) (w 0x15740c881f9021a 0x8bc019804b08fe 0x231c039807700e2 0x26445e80190136)))) (q (q (q (w 0x101c45986a707ae 0x1d40c9840b11b6 0x119c5af87708097 0x246c3c280ab09c6) (w 0x1bc21a81c3076a 0x30403980770696 0x234c6eb80730016 0x22cc43c88bd10ee)) (q (w 0x652027c8cf11b6 0x1a3c42a86f7057e 0x177c0278e0b0676 0x1a7c35b8d830bb2) (w 0x21e4467801311b2 0x7e408689390286 0x12c00580b9031a 0x1cc04d88c7045e))) (q (q (w 0xf5c04c88bd0032 0x236c20388b30d4e 0x12e03a81930816 0xe0406181bf0ae9) (w 0xa5c0058503070a 0x22404281e908fe 0x64c02581ef0116 0x1d403b80730032)) (q (w 0x12e6b788d88033 0x72c58a85a711a6 0xa5c45e8379070a 0x22400c822f128a) (w 0x273c525404f83ea 0x1e5447f899514a2 0xafc521898080e7 0x212437b8bd70a22))))) (q (q (q (q (w 0x1e3c3c889311342 0x290203ac6b70f0e 0x244415b801b0c92 0x46c03a8a4b04b2) (w 0xe5c039833f13fe 0x1adc35382fb0e6e 0x10141fe88db1166 0x234c6b788bd05de)) (q (w 0x169c70f81c111b2 0xf5c05780190aee 0x1a8c0738879018a 0x3bc46380ed1152) (w 0x2602039c2990aba 0x239437b84b51be2 0x1de16e898080eb 0x1dc2ef87a511d1))) (q (q (w 0x108c00d896d119e 0x21443d989ab1396 0x1a3403a8857109e 0x234c35185db0636) (w 0x1de3f085911ade 0x212437b856f0845 0x26543c889310f56 0x1dc18b40998f0e)) (q (w 0x25b446740778132 0x35bc46980770d4a 0x236435a838d117a 0x1dc40e5840111b6) (w 0xa640398a61134e 0x8bc23f855d009e 0x22c1eb818d0032 0x231c05e80c503ea)))) (q (q (q (w 0x22a4073887901de 0xacc5bb404f81da 0x13940e58379052e 0x128413340739c3e) (w 0xfdc2008add16f6 0x8bc6b788bd128a 0x2dfa03bc8a90032 0x234c03b88d91406)) (q (w 0x231c43c804f00e6 0x8bc07780e701da 0x224045818d0032 0x24c46a588ce809f) (w 0x285c495883d1712 0x1842039c3d70dda 0xb9c26d88b512ca 0x13bc25687291a86))) (q (q (w 0x154453b409985f6 0x1cdc0708099119e 0x16dc4638d6f10f2 0x234c2bb80af0902) (w 0x2e344f9409b9c3e 0x2a043f1809d8f22 0x1aa427786a10132 0x17e4467873701c2)) (q (w 0x1bec4638d6f10f2 0x1044459809b08fe 0x234c350807311b6 0x387c45488bd11b2) (w 0x294c56e8a030aee 0x13c0e281c7071a 0x8bc045808903ea 0xf5c0c680af0032)))))) (q (q (q (q (q (w 0x125425e847e809f 0x71c48d856b0152 0x20442de4073838a 0x7e400c8df317fe) (w 0x1da04dc8c7045e 0x234c05488d9058a 0x26c2d884950b76 0x640fc80730382)) (q (w 0x28a03bc8c7045e 0x1dc0e5891b00de 0x3bc07380ed10f2 0x8bc02781f900e6) (w 0x13e0c680090032 0x22a2039c4e31c3d 0x1d3c1e388ff1a8e 0x89c46d81670816))) (q (q (w 0x234c51a88bd06f6 0x28c054805500e6 0x22cc0e388cf071a 0x50c05f887916ba) (w 0x7bc0f98141016e 0xf5c027810d1272 0x13e0c68019045e 0x231a039c56b1bc5)) (q (w 0x294c37d88a91226 0x7f4045808908fe 0x11da039c22f00e6 0x10942e680350022) (w 0x23642778c4f013e 0x12042db85bb118e 0xe341bd88db00e6 0x4611386a90aee)))) (q (q (q (w 0x22a42e2889314a5 0x231c2778913013e 0xf8c46d80730b6e 0x462bb822f0022) (w 0x387c04585f303f9 0x71c467801111a6 0x2dc0a188791166 0x8bc08689390282)) (q (w 0x46027818d0032 0x1e742e583d9067d 0x23a450787ef04d6 0xd627786a905f6) (w 0x237c12d877504fd 0xbec20f8dc70672 0x1a8439b80e1006a 0x288c2348610806b))) (q (q (w 0x1f8c3f7880b0a1e 0x1cbc01a809d09de 0x48439b80e10b36 0x2bc0cd86a909de) (w 0xd617d88d30d42 0x233c30089ed11b5 0xd635085c5006a 0x21e401a830d1165)) (q (w 0x234c2db88c71ade 0x15dc2b58e1f08fe 0x22a404581fb071a 0x22450188d914a6) (w 0xd6117818d03ee 0x1e7c6ac825b0ad1 0x14bc5438c4515c2 0x13bc35288f91262))))) (q (q (q (q (w 0x2074584851480e7 0x15fc039883d0fb2 0x139427786b70fc2 0x37cc46788db0902) (w 0x35bc46985ef0bea 0x3bc07388c710f2 0x1a8401a81c7018a 0x294c50188a911b2)) (q (w 0x7ec0fb85c50112 0x2bc00c822f0022 0x461c6804f031a 0x12f40e3856b138d) (w 0x7f40fb80a9016e 0x22f456e808905da 0x63400c822f0022 0x1bc0ef4011809e))) (q (q (w 0x23b42b18cdc806b 0x6046cb861080df 0x215c42a879d12c6 0x13c41e488b300de) (w 0xe9c6b788bd0d0a 0x136c30840738e6e 0x1cc289895f1002 0xdb458686c911b6)) (q (w 0x35bc45e803516f6 0x16ec35188d311b2 0x21e470f8481092a 0x1714045847f118e) (w 0x31407780e70176 0x7dc2bb856b1152 0x72c49b81c503f6 0x6340278011017e)))) (q (q (q (w 0x2600c822f0012 0x144c051806b1bad 0x200445e895f0f02 0x25cc3088149073a) (w 0x18342c384db0c0a 0xc442e280850032 0x11e446d86b70d46 0x194a008c22f08f6)) (q (w 0x2bd4253810b1a72 0x4446985b109ca 0x2c00c822f08aa 0x1b3c18885050012) (w 0x257c335872a8023 0xd62c385131442 0x375c57a84bd09cd 0x234c46787fd006a))) (q (q (w 0x8bc0088df317fe 0x1714004800b0032 0x236c35b86a30622 0x233c2c38d76806b) (w 0x446f98bff11a6 0x236c01a885512c6 0x5d429c80528023 0x5740358aa30586)) (q (w 0x17fc04280c51bae 0x16ec11785ef0292 0xd600988cf17fe 0xf8c15a81811759) (w 0x15445f588b30d4e 0x292445e822710f2 0x1a8c00c822f0142 0x1f6449887e30f3a))))))))) (q (q (q (q (q (q (q (q (w 0x136c4af88010c32 0x73c1e288bc809f 0x1ce43c810b044e 0x186402780a300d6) (w 0x64117895f1002 0x1414004800b010a 0x136c00988cf0622 0xb0c50186e8809f)) (q (w 0x154423280531706 0x64039806b1546 0x5242ff8311010a 0x2c1178bff0b76) (w 0x14e2f788d30012 0xd8421383e31165 0x292445e8551184e 0x640358aa305ae))) (q (q (w 0x1ecc2dd85ff010a 0x136c2e286191016 0x17bc46988db17fe 0x22f414d87f080ef) (w 0x5741c683c50572 0x1e4403b810b039e 0x14c30c880b0f66 0x125c0278515089a)) (q (w 0x14142e280330032 0x136c46d85bb0d46 0x17bc469822f17fe 0x236401a8013119e) (w 0x2400583110022 0x1cc02a8952809f 0x1ce57a82ab10f2 0x6426d8035009e)))) (q (q (q (w 0x16ec18885050b8a 0x24005822f17fe 0x4c46785ef11a6 0x1ca008c01111b2) (w 0x240058019045e 0x2c144d5404f8622 0x24c40e78563071a 0x1dc40087ff0216)) (q (w 0x13c24b80530c32 0x642dd803509b6 0x236c18885c50066 0x2ffc28284f309e2) (w 0x234c004800b045e 0x4427788cf0bde 0x3142b18bb8806b 0x1ffc0ed895f1262))) (q (q (w 0x25cc308838d1002 0x161c34485c509b6 0x236c35180330032 0x13bc46785ef11a6) (w 0x2364004800b0022 0x35bc45e404f806a 0x21e4039c78100a7 0x13c24a8af50152)) (q (w 0x17bc469803511b2 0x13bc4678bff0292 0x21400c822f0022 0x1ca008c0090016) (w 0xaac05488790082 0x21400c822f15ea 0x2a8c21883d0806b 0x375c5da81cf00d6))))) (q (q (q (q (w 0x133424a8961018a 0x4c46c8587006a 0x234c467847f09de 0x17d430086030bf6) (w 0x8bc18886a30022 0x2400580850032 0x27d426440118b8a 0x22f44c987e11152)) (q (w 0x1e0426581ab031e 0x11443c81ff03f2 0x37cc2bb8af50082 0x22c27180a9014a) (w 0x8cc2d085b108fe 0x13245c88a1c806b 0x38c0ff87131236 0x7c1ae89f502a6))) (q (q (w 0x2d74005806d0042 0x138c0528df30152 0x16c423f808b0466 0x8629580190b42) (w 0x4343c087e11179 0x24b43f1875902ca 0x15dc01088a91bae 0x1542d988d90d3e)) (q (w 0x2d74005806d10f2 0x138c0528df30152 0x16c423f808b0466 0x2cfa010c0190b42) (w 0x13e5bd82ef128a 0x2c4c2a686ad15d9 0x2d7400581fd0362 0x138c0528df30152)))) (q (q (q (w 0x16c423f808b0466 0x2872035c0190b42 0x7140f2896d0d36 0x1f84454806b1236) (w 0x7c43c8021119e 0x23642bb800b00da 0x22f45ae80a50b66 0x6427180a9009e)) (q (w 0x37cc2d0847f0116 0x6401a82330b62 0x219c00fc5b311b2 0x8610c82231116) (w 0x1b6c08f848f0bc5 0x24243b0874b034e 0x1ea44988c8d0f56 0xd61f183a3084a))) (q (q (w 0x1d7c08f8bbd0315 0xd42ca84770bc6 0x24c45c98c8d0aca 0xe8c21287a911fe) (w 0x2a01ac6a707c6 0x16a45e1404f9716 0x1ce18187ba80d7 0x1de18283591999)) (q (w 0xec42bb84db0c25 0x2b440a887a1016e 0x17140ee853b0ab6 0x35543848693181e) (w 0xbcc101860d07fe 0x1d6440586410e2a 0xd3c026810d02ce 0x1a41ff8157069a)))))) (q (q (q (q (q (w 0x21638a82f30406 0x10fc16b84db0655 0xd4c0ee825315ba 0xffc0ab840f0c82) (w 0x171417982030c1a 0x28dc6aa87150cae 0x2161ff80850d2a 0x1aa43728c2312f5)) (q (w 0x13bc2c3820305f6 0x285434489f08137 0x20044af869f0752 0x27e44585870c36) (w 0x30ca050c369181d 0x161c28940a981d2 0x2be06c8d128157 0x23ea05cc6011c41))) (q (q (w 0x1faa05dc94314c6 0x159a05ec5791056 0xf2c70d87510d1a 0x173c41940bf81b2) (w 0xb0401e89e28183 0x38450283a7072e 0x26bc4ab8c17019e 0x3043528a2d0d6e)) (q (w 0x161c27786a30b9e 0x305c3448a04807b 0x277447340c18b9e 0xaf414740c38cfe) (w 0x38e1a0833f06de 0x1e8c5fe82170759 0x122400d80e316fa 0xbec50a85150a26)))) (q (q (q (w 0x34da00dc29f062a 0x2a073c8a9147a 0x380a074c5e51012 0x2212076c4fd02a2) (w 0x233a085c5870b1e 0x161c26d896109de 0x2e1c36287b08283 0x2604267826e8287)) (q (w 0x52611383e70a8e 0x2e6c0a4838f0bb5 0x1ec44058da9176e 0x1d443ab8759132a) (w 0x1a411380d902d2 0x1a8406c8d028293 0x5762e784b682a7 0x1b1a0c5c7190b3d))) (q (q (w 0x2fe4094418d8bce 0x198422f88f68253 0x646075800a831f 0x28920c9c4f917d2) (w 0x2e2c0c98ccf01f6 0x27a20c9c4f90aae 0x3dc21941958892 0x6ae43d88788353)) (q (w 0x2c9c57c8a5b0015 0x22720d6c24506c2 0x6be0868137139a 0xbe439b8dc118f5) (w 0x6bc0bb81ad018a 0xd8435b86a508de 0x914277839d0d42 0x236a0d6cab51116))))) (q (q (q (q (w 0x6b61b081ad1812 0x2a0d7c2070e69 0x296c03c817b19a2 0x11fc0d7888b048a) (w 0x153c09f889d079e 0x233a03cc361178a 0x1e61738079035a 0x2c9c02288f10d31)) (q (w 0x2be4075800b04ea 0x2d9c11c8dff0522 0x233c4cf889d0742 0xd8460688db0326) (w 0x22720bdc88b1166 0x4fc09b88cf133e 0x303446d888b02f6 0xd840d488b306c2))) (q (q (w 0x3d4251417b9166 0x81c43641a9848a 0x21243d98b870846 0x222c2c983a3142e) (w 0xc1439c88db0352 0x231c34f80791152 0x6ac45e82e702f6 0x1e6459887906c2)) (q (w 0x21e20bdc71f1155 0x1e603c81ab8ab2 0x171434383d70f25 0xdfc657892911b6) (w 0x28cc005827506e2 0x233a0d6c5ad0aa6 0x57c08681191716 0x8345c387ad0ea6)))) (q (q (q (w 0x31424981ad113a 0x315429184530016 0x28cc17386a1131a 0xe7403485ad0aa6) (w 0x6be10687da835b 0x9d40a386ad1349 0x23cc6f9862e8367 0x6cc005810100d6)) (q (w 0x16b42a98a331382 0x2c6c29441b38466 0x137c3d680c513a6 0x219a0dec73f00ca) (w 0x22740de84fb0366 0x6b427c88cf035e 0xe742a985ad00d2 0x35644a388b4835b))) (q (q (w 0x6ce3cf86b71302 0x6cc518882b1b51 0x36c43e58c7b05fa 0x6ce35b86a508de) (w 0x6bc44e89b911b6 0xb9c1ce86a100d2 0x15fc2c884ef01b2 0x2cec31741bd8fc2)) (q (w 0x2e1a0dfc5ef0296 0x6fc44e820d17ba 0x9240de88cf00d2 0x6b446380d9073a) (w 0x6f42bb87e0837b 0x3641ce806510ce 0x6ca0dec1ad118e 0x1644173839d0d42))))))) (q (q (q (q (q (q (w 0x23ca0d9c4ef0afe 0x10442fa86331742 0x9240d988db0e26 0x1940d78867113a) (w 0x1f84467857700d2 0x231c06c81bd0a9a 0x4aa032c39d035a 0x1e0c44e865b0bc2)) (q (w 0x110414c83d707fa 0xbf45928add052e 0x1e7c3e58c7b05f2 0x13bc352846f1b62) (w 0x20ec43384df0d42 0x1cdc2bf85910d6e 0x4ac1cf88ce8257 0x1c7c56588c70496))) (q (q (w 0x204368412b86be 0x208c04b867900fe 0x1d443aa895f0e82 0xff444e820b02d2) (w 0x364095838d0882 0x217446d88c709be 0x2b2c5a1886710b2 0x92c41d8aeb0e2e)) (q (w 0x55c45e835f0e3e 0x19603c88b300ca 0x282a03fc35f1599 0x1eb44f388810492) (w 0x2c1c1eb88bd1b26 0x964157838d14a6 0xc144fa83290fe6 0x9ea040c35b02f6)))) (q (q (q (w 0x364c3d68753018a 0x28c3d3409787ae 0xabc4c98a8d0406 0x25c1c68a451426) (w 0x3141ad817b05ce 0x22f46d28b4907ae 0x51c023810d0082 0x5ec0408da5164e)) (q (w 0x194454835b060a 0x19603c81571166 0x93c12c885917e9 0xebc2238a450406) (w 0x9a445e871f085a 0x229c5388b2f06a2 0x2d14062830506b6 0xf2445e408182ae))) (q (q (w 0x29941d788bc812f 0x2d2c04b80b70212 0x19403c81570102 0x206459835b060a) (w 0xb3204bc39f1179 0xeba095c35b0e26 0x380c45e81511696 0x29a400380050256)) (q (w 0x25c04083291866 0xd6c182807902ae 0x2da445e40819166 0x2f22040c0810aa6) (w 0x2c9c0a38acf15b2 0x25e182835b1692 0x219c42c82230229 0x295c076810d166a))))) (q (q (q (q (w 0x380c59c82af0056 0x2cac4fa89bd0fe6 0x2c5328105071a 0x154c2748739012e) (w 0xd6c18281570d9e 0x2aa4445402b8836 0x9a413f87790f5e 0x27d41568259069a)) (q (w 0x106c182835b0d9e 0x103444540ed85ce 0x3141738a65071a 0x194459808101da) (w 0x864445412b80f2 0xd441eb8269138a 0x4ac08480b714e2 0xb9c01580ed00d2))) (q (q (w 0x19403c81570102 0xae459835b060a 0x344040c2e70819 0x1fc44588bd0752) (w 0x22a403280791166 0x37c46340798056 0xac45480791116 0x2704433402b80ca)) (q (w 0x18e0b480630406 0x41c44e85ef1c55 0x236c03187570f62 0x1a42a6818b068a) (w 0x22f446780d905ce 0x18346d988c71116 0x15c454871908d6 0x22cc68488791a12)))) (q (q (q (w 0x221a031c02b11b2 0xc7c032c8850026 0x22cc031835b1a5e 0x18e01588d90e32) (w 0x1d5c45782191bf1 0x2ca442c876d0ef6 0x42453380b7015a 0xa943128623168a)) (q (w 0x2de41948bc9055e 0x66c2358a4514ca 0x2a5c38c87c9060a 0x1e6684835b1a5e) (w 0x2d2c5688abf1865 0x34bc03c89e5165e 0x34241ad83051682 0x20445e40798336))) (q (q (w 0x1fe43c819b01ce 0x22a403f839b1179 0x11ac684806300f2 0x18e01588d91166) (w 0x154c3e48d090125 0x18c06688cf0e32 0xae459802b11b2 0x29944c18c470015)) (q (w 0xc141ad8b4b14a6 0x1c240ee88a680c7 0x2c44441864112d2 0x1c544d483ff081e) (w 0x1e6182835b167a 0x64a03fcbc7009d 0x1fa040c8b3027e 0x24e2dc83b718aa)))))) (q (q (q (q (q (w 0x2de5e38a5900fd 0x258c30c852d0229 0x1ec426d8069018e 0x89c1ce8b87119e) (w 0x15c46740c791b2 0x22f402bc8a9018e 0x22cc1ad835f06c2 0x31e459836110f2)) (q (w 0x39e459836110f1 0x3b6463814911b5 0x169c23f85fd18e5 0x1b0456384eb0dce) (w 0xd6c45480ed0e1a 0x3b607380c71166 0x41e459835f1179 0xe6c0a140ed81da))) (q (q (w 0x22a411388c71116 0xd6c07380ed020e 0x152404940ed9166 0x674445409389f2) (w 0x1a4526410785ce 0x28942bb844909b6 0x22f408380c517da 0xd7c076809314f2)) (q (w 0x31c459835b1152 0x253c4eb409381ce 0x22f4113806916de 0x3bc53c87f881db) (w 0x315406285c500fe 0x3b42bb8bed1642 0x31c073854909f2 0x2762063c8b306be)))) (q (q (q (w 0x150429f84570b8a 0x12ac465878a81db 0x3be03480ed021a 0x15141eb845711b9) (w 0x12c463410785b6 0xd6c45480c7117a 0x22cc1af809301ce 0x24e26d80ee8097)) (q (w 0x4fc2a88a2b1565 0x14043218144818f 0x1fc60c800a81cf 0x208c48f88bc80ff) (w 0x185c40588050efa 0x3cc01884db00aa 0x1ba42bb85bf0372 0x2bcc1bc82630caa))) (q (q (w 0x10645678b290e42 0x30041a7842f0dfe 0x18f434d84ff0b8a 0x190c2a08b830a86) (w 0x2be41018ccf04e2 0x2762084c0e700fe 0x6d401884db00aa 0x19543748d3f036e)) (q (w 0x1824567856b04c6 0x1bfc20c872115e6 0x117c2e28c01085e 0x359434a830b08ae) (w 0x1f41a88c2106a6 0x2be466782030212 0x22cc04080e700fe 0x15602581d10056))))) (q (q (q (q (w 0x8542eb896713a1 0xd4c2b58cd68103 0x31dc05b864318aa 0x13e452784090a82) (w 0x15602a8878816f 0x15602a855110f1 0x22cc02a813f10f1 0x15445a68d6480ab)) (q (w 0x7840634109827e 0x1fc57c889d0212 0x1542a8813f01ce 0x2aaa02ac8b30096) (w 0x15443c407f8296 0x1fe410d89b680ab 0x231c0e880d9124e 0x190c1a485c50d56))) (q (q (w 0x27bc1fe88a906a6 0x20a063c549172e 0x75c01c810f05d2 0x152446340398502) (w 0xffc1a3834e8107 0x60c01c40e78e2a 0x9640b0888b0cb6 0x3146d289590dba)) (q (w 0x2c9c1eb826914ea 0x238c03e83bb14d2 0x1a42eb8299060a 0x1d943be8759041e) (w 0x2b5c3ff89311016 0xe607388db09b6 0x112c01c8dd70ff1 0x1a410789d5089a)))) (q (q (q (w 0x236c44e85d709b6 0x1540ab80c70106 0x22cc02580e70772 0x257c6eb80aa80fb) (w 0x2004276844d0072 0x2db407689d50916 0x1a4107869f121e 0x227446c85d709b6)) (q (w 0x1fc073815711b6 0x2dc46383b91822 0xac459807d00fe 0x22a201cc04b00aa) (w 0x89c54e407d825a 0x82203fc8bd118e 0x136c6eb80ef0d36 0x14ac45e812d044e))) (q (q (w 0x154459807f02ae 0x1a6c083407f8072 0x8242e288db14ba 0x375c4a98d6f0292) (w 0x89c26d80691152 0x14ac45988bd025a 0x231c01c805502ae 0xa1a01cc07f0a92)) (q (w 0x1fe034822705ce 0x89c2a484f901dd 0x15426d88bd118e 0x96c01f83da816f) (w 0x1fc33b8a8d180e 0x22f444e822705ce 0x2dc03e80d900d2 0x52c08680550a56)))))))) (q (q (q (q (q (q (w 0xeba01fc8b30072 0x1f61828a65179e 0x2a6203fc0af11b1 0x86c2c78a9f0eae) (w 0x2a9446440b781a2 0x1fc445821b016e 0x1fe1c683b315ba 0x83c057808301dd)) (q (w 0x231a05bc89d09b6 0x2a62063c8d91896 0x1e3c3ab889f041e 0x364445831b078a) (w 0x31e1c680c70d46 0x136c35189c915ad 0x1c4444e88c711b6 0x31c0cd83d51896))) (q (q (w 0x2f3c1fa82f9016e 0xe3403f827107f6 0x175c255407f9152 0x227446d84db041e) (w 0xf3429d8bb1016f 0x27a063c14b021a 0x21456088c7048e 0x136c1078715130e)) (q (w 0x31c46c889d016e 0xfc03e88a900fe 0xe40868bc70296 0xe602588b300aa) (w 0x201fc1191331 0x1f1440581531b1a 0x1d642e3895f0ef2 0x12ac3c487510eaa)))) (q (q (q (w 0x1560348a9917c2 0x2b7403fc2710a61 0x2924000843d0ee6 0x173c1fe85770af6) (w 0x1d644478bcc8003 0x35d436c880b071a 0x1fc3df40858d6e 0x421e8d8f15ba)) (q (w 0x136c2bb858b1492 0x1a451f85cf07fa 0x35d448580848003 0x1fc2c3800080ff) (w 0x26dc00c871511b6 0x89410d88671116 0x1a402580550406 0xfc44e83fd0d42))) (q (q (w 0xc440ab803711b2 0x22cc01c88cf09b6 0x28ec3bb8ab88003 0x8ec4338b43044a) (w 0x1adc252888b0782 0xa4c46d82690b9e 0x4341dc80e706a6 0xfc44e83fd0002)) (q (w 0x233c01b84db11b2 0x15c02588b3117a 0x6188803902ae 0xfe00980cd118d) (w 0x1f1444e88051875 0x112434d84751c6e 0x1562ab85290a46 0x5f461781310889))))) (q (q (q (q (w 0x155c120855500af 0x15dc02a407f81ee 0x1fc4338067100e 0xe743fd888b01ee) (w 0xb9c066872111b2 0x21e445e88cf107e 0xe400084db118e 0x156459802b0096)) (q (w 0x61202bc05702ed 0x2a03fc5d1042a 0x5cc62080098012 0x90403f889d026e) (w 0x1cdc40380c510ce 0x2364445839d0b0e 0x22f446780131336 0x402a84db10f2))) (q (q (w 0x156459804b0072 0xfa203fc3fd1b85 0x19cc2924085843e 0x155c6bc80f711f2) (w 0x275446387ff0892 0x1a942e7803d0c32 0x11043558af8807b 0xee413a83c10016)) (q (w 0xff409b830d06a6 0x90c01e8213113a 0x136c03380851116 0x200201ec5cf10f2) (w 0xc4c6bb86811bee 0x5042c3897308b6 0x1a8426d84ef0712 0x1adc46786a50b9e)))) (q (q (q (w 0x3ac5d28d4c813f 0x231c2ab805701f6 0xf4433824d013e 0x222a01ec8cf10f2) (w 0x13bc2e8883b143e 0x5ac463889d05e6 0x284073883f026e 0x236401e88db0e2a)) (q (w 0x15443c88cf007e 0xe402588b30002 0xf62c7888a8003 0x1adc5a483d7140a) (w 0x236c00585cf0d4a 0x2f8c46c8c3301e2 0x156066830500fa 0x136c13789fd0309))) (q (q (w 0x2de2e788da80af 0xc1402a88bd00ae 0x1f4691405590f2 0x15e182813b0152) (w 0x11c5d980a31a35 0xabc1528b270082 0x3c45e48a750016 0x2f3c5f18c33075e)) (q (w 0x28e101830500fa 0x40c07880970015 0x21c204bc3051866 0x5440318a79131e) (w 0x1c00281050e86 0x15c02a80a3012e 0x229444c4055819a 0x22e4096821510ea)))))) (q (q (w 0x1b8407440578146 0x1dc4d8883f1a46 0x4b443a8a7b0276 0x238456b4077860a) (w 0x1fc086889902c2 0x1a40058275164e 0x30cc43a80c501e2 0x15c03b807d1ac2)) (w 0xc1402a88d109b6 0xab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510002229),(1,220453289377796),(4,716158662146572420),(8,67403481215275881076531253),(9,16979255381),(12,87421711687821),(13,19184907329258415952343599910340512202582280229715739914051609),(15,8302030216108658794581),(16,68010231530322545057472537),(18,66800826099900788803485832),(19,98966516178965),(21,1843254),(22,77681453790995008613195909),(26,1416267477242473177036154120601520987701452820),(27,9334863232798682423321),(28,14429200438),(29,51513223638715149552192165713417584664),(30,85770296369245),(31,2072663),(37,12415934518),(39,7969961829221199396996),(40,972895731106242695),(41,7084112727589907767321),(42,628941247699037430318208819297),(44,218254735982601),(45,10404391531424638009371),(46,1261054626585821189),(47,6287839156674025268734647750279172),(49,100617461948573),(50,1139528367697264668),(53,8302007727800557142149),(55,945824576877196549957920153644),(57,247726020004995076),(58,63473212974271283105980910491429978156),(60,9408803354027283095704),(62,869295895434666117),(64,4685909887870908629023),(65,14564384852),(66,38388006895683748143276049),(71,9408771818932743168154),(72,131401304367238),(73,7969961829217641693209),(76,1393928619754416002104635082552178410711564292),(77,3914903716443447007445328652066869),(78,1072091741612755342788577910837),(79,7895778489426351136821),(80,140202229637273),(84,6789217068524472680580),(85,102763306875732796031778836),(87,4612122914324513988633),(90,124824616366432827151122451),(91,139644487065687),(92,1148555358362935455),(93,37780887443024900887027720),(94,4612235508163019161645),(95,2535588431865160322075044725596182),(96,314472436869247950683319304214),(97,38388006882151508784439321),(102,16980287575),(111,68725181423645),(113,51510100147629537217369174450356060182),(119,65289927304950923972050969),(133,954848891298914397),(137,436899745752399889),(138,2398346963153747886088),(142,1261043631469543441),(144,170160791926406762044994645075552033308700),(147,11363757332347545362452),(148,792320012116512374461794000928),(150,99512312578073),(157,828762948696744071),(158,968358042658816132),(160,64682143557871977632538644),(166,140204712902846),(170,529896674200279170007562338438),(172,16980279383),(173,2535541388932638598572930024652804),(174,4685909891716514758673),(183,1148555357825917087),(184,69824827285535),(185,55616491376532992417734791),(192,11437553347727475515439),(195,4686035998007800537143),(196,65288783476258499906945172),(198,1153061707440677054),(199,1153061706836664527),(200,959350843269759108),(202,959382179283705925),(203,981889732597473426),(212,68010047175524582788669593),(213,15101272088),(234,119302783664152),(237,67405731857672160349945996),(241,66498779107938667561361544),(258,66797431561184412499623956),(264,1441187619047464977),(267,1720444882952609847),(270,1441220604597608465),(299,65287897924442826694860933),(303,841887482578917931013567250469),(304,828761848849604741),(318,1153060609606779089),(323,1771049578256566239240),(327,37479061866046405432614940),(337,35062243352584862296473608),(340,139103321915545),(343,1351821),(344,292182262238213470250569220116),(349,1148555906977726630),(356,77380661294719091550183581),(359,436896994691325974),(361,77380661294709194334920854),(364,122113314260270412535881760),(367,633901772974222062692798529696),(369,9298167940976408625307),(376,105565801291950),(378,12886352016),(379,15034097808),(383,26296534901074886576562205),(387,9408654724793481027741),(403,633902377326338801279316697254),(405,4058720597062371901472),(407,65289853518024663893450900),(409,517282373127519312784527690604022929211396),(410,140204712927439),(413,1396149973036613654),(414,314474552415622775944287592494),(417,35062058750020190508097556),(426,9408708773487305965721),(430,1013416031178432660),(433,990898033041580185),(441,1148557007630303385),(442,1270082716897075218),(443,126035017979635242799349786),(449,15237433991081979469849),(451,124258908332187),(456,792308828851619089900059754525),(458,1819487788119474205),(466,14027366532),(469,105559626096665),(471,106115557138606),(475,1139529467276009619),(479,8302034753247350628509),(487,1013430327178879126),(498,8080646798916378140820),(504,990912329042010308),(508,140200686117036),(516,122060220833942),(517,140200551743647),(518,2398346971950109368340),(526,9445746397715199426713),(528,9445746396615687774361),(532,9335065929974743048377),(533,9445872506201683009693),(539,1032478869355378396349382189109),(540,38385793119740276307787798),(541,77681453772958617790742664),(558,25995041419526863155535878),(566,15237447501881062907935),(571,224306412503116),(577,12102523324816919953412),(578,194065949990934),(582,517280375533267470266346813816649917022214),(597,3579091732647238639638),(599,63140865403076392176900687118874337326),(601,29319919473864323226796049),(604,9445602261633114284177),(618,22012264465),(628,118761551470739),(629,140204712763580),(644,6789217066326187810969),(648,1531274456545656852),(651,287231408959917638049996210196),(654,2140070034721686568964),(666,589420569668055323492969959638986383310854),(667,29319661214925547374821384),(670,122060220833990),(677,1148536116774953113),(687,14020088509750731038780),(688,1585320401255948368),(697,314474551308705532734266056724),(700,1387177408264028205),(702,12987079838376621506589),(704,8301899612812734611484),(710,1585320400316006429),(716,1391626030229389320),(719,140754468741339),(727,1139534415615705294),(736,15237582613718174720022),(741,71946818246792298077708161958849691652),(746,864796144030818462),(749,11363577188362718978073),(753,29017724957496355706208286),(754,990910679572979859),(756,140204712886465),(764,120410952949913),(778,15054128499941815541792),(783,8302003222551192674454),(784,1157548813722493089),(789,2287643989510319185942),(796,3309667),(802,26296534901072136656592904),(808,140202833764559),(818,124258706907271),(822,8052884171139521842748726695895061),(824,28412966742131483441569812),(829,1396180210076278806),(831,11437553313092724842521),(839,1062188221298571392423221706772),(860,16980295892),(873,6287762396230307252567782931447812),(875,66498779107938667561361543),(877,1711436585126035516),(878,1720444883154100286),(882,4612068869479248314397),(885,287221736446443472858439196697),(888,552159040954670584641112997920),(889,11400524722452163641364),(890,9445872500154570547360),(892,9445602261634188107936),(893,1148538315798208669),(894,9335065930523156611253),(903,140204712927451),(904,140204712665277),(910,1148536664584323168),(913,213856219611140),(914,38387490355315692334956588),(915,1769943792292634630),(916,218254266122244),(918,213861052039244),(919,222652312633348),(920,224851335888900),(921,959366236768223379),(923,4612100396326377136148),(925,3984857043629741932592),(926,77681785917967723622998169),(929,7084378487253365866644),(931,1153060606586691772),(932,2629943),(933,314474552304843223513463783446),(934,3350807),(937,3449113),(939,3514649),(940,3547417),(942,3318043),(944,3416349),(945,3514653),(948,3252517),(951,314471831225579870772470718484),(956,3481897),(958,3547433),(959,217707194990636),(961,222105241501740),(968,3547445),(971,3449143),(974,3547447),(975,222657145061452),(979,864777999537676313),(985,3547457),(986,1148555358832746681),(988,3252549),(990,154486081880089),(993,140751985451189),(994,3481929),(996,140751985369269),(998,217709342736460),(999,3342435),(1000,126035018231867610875183154),(1001,4612208486566060204064),(1002,130568490055422470280331314),(1003,77379554463065167384551569),(1006,14093884496544365289527),(1010,959367887847628932),(1012,7674552683927042113669),(1014,3514711),(1020,436900843049132052),(1021,4612122911576070422557),(1025,292768062317445137),(1027,436899745752383505),(1028,990910679572848773),(1030,3579082729298489434143),(1031,140202833862860),(1032,16980295765),(1034,15090697706923012390937),(1036,1153060609606779084),(1037,4649079449018291306540),(1040,6715326495144419672197),(1041,3481969),(1042,1747442840008957956),(1043,77380587498748243787415740),(1046,9445872497405791477908),(1047,1013428127954018461),(1048,38385793065683884760547336),(1050,119998505701174801837768708),(1052,3468379734762796081177),(1056,14020088505352482988085),(1057,1039908021006570073720137170992),(1062,1585320401322909721),(1071,309520675531379683284700364822),(1076,9445881505704557863102),(1087,5192923324204900924559548483018901),(1096,71939277558301698171330695),(1104,7859128210505706209304),(1105,1540278906819895303),(1110,77379554463065167250063519),(1112,8117540287059636363396),(1120,68010268680581848243609745),(1125,972895731105652807),(1131,4058720581118245339168),(1135,15385147558008279416877),(1139,14093884498192558907423),(1140,12618104422856248696854),(1141,14021056788619827257421),(1142,1720444882952806462),(1143,495449289687285792),(1145,123709689569425),(1146,11363577188362450542617),(1148,3383639),(1150,1481735960290443286),(1151,3383607),(1152,2547993),(1153,292172589650934328110566522900),(1154,292179541232660548004851425302),(1155,38388006895682650443800607),(1156,3416445),(1158,309521886338974382107604516944),(1162,1153061708313116883),(1163,9445881514501254799550),(1164,77379554490087315038904480),(1165,12819341489),(1166,292182262238213470250569220113),(1169,1824004580007124998),(1172,77379554463061318959358109),(1175,9408812373322977501337),(1176,3383679),(1177,2576175539736011340463570250334263),(1178,314474553190408551085539557407),(1180,87421443301508),(1181,9371963917873096016038),(1182,84627943612266493228793864),(1183,37783433390988083417710640),(1184,37783433390989184003178576),(1185,11363757328498918924313),(1188,121510330744989),(1190,38388006841624609830600733),(1193,29319919473846178935898120),(1194,2892119),(1196,38387453493361538668937248),(1197,19647332212727234408218646),(1198,9408668240540568117398),(1199,3416405),(1200,287231409033736142291944996884),(1201,3514721),(1206,1013428127752511638),(1208,1261054628464893974),(1209,37783433305411993446514748),(1210,14093884496543291547703),(1211,3137857),(1212,118209647484953),(1215,139103322153108),(1216,3320765255823988736044),(1220,10330469431197724491796),(1222,1013427028241186973),(1225,105015844151461),(1226,3416373),(1227,8302007728900404772999),(1228,3579060207449779937302),(1230,8376944686985552994818397932314679),(1232,3514709),(1233,14093884494344469831742),(1237,15384967400829514850324),(1238,8043753310768959438996),(1241,118207768879236),(1242,703187724824897537175839735820),(1243,9445602261624456183824),(1244,9408852908468805558429),(1245,37783433305389451108917273),(1246,972894631594598548),(1247,38387453493357689371549721),(1249,2531625),(1250,2398355979149968146440),(1256,11806488217657465503775),(1257,3449161),(1259,436899746087698440),(1261,1153061709319880926),(1263,38387896201690914952200230),(1264,3320765255821304053764),(1267,3449129),(1268,959382182505381981),(1269,65289853418943272866701460),(1272,309521886338924839761984585760),(1275,210469454010749894714980565017),(1276,35062243361593709140582420),(1277,11806488200064608370720),(1279,11437512784544503603238),(1280,11437553318590417379366),(1283,37781330218939061262123040),(1286,633902378359356469407051415696),(1288,1441220604597878837),(1289,103366643876021),(1292,38388006895662307465281567),(1293,176478126587936),(1299,287221736446443471758726266900),(1300,193520556802080),(1304,14020088513050674995245),(1305,990910679572783251),(1308,1013428677844287695),(1315,180326417088537),(1317,11363577185613537116185),(1319,140751918506168),(1321,103915996954781),(1322,12617964804669589348377),(1326,17248010364),(1327,1711436585126027349),(1329,2531609),(1330,103366375415941),(1332,828761849185280148),(1333,12581062293378654568473),(1334,38386973823950984403214361),(1335,2695449),(1337,1139527816062607517),(1339,999917878961684612),(1340,864776896871931929),(1343,10367592633716290650132),(1345,29319845718411576177057817),(1346,287229897544375165541547163668),(1348,436895897662758937),(1349,19647258394216945212899348),(1351,999917878961758340),(1352,972895731307806868),(1353,139103322153144),(1354,15237402456538739040278),(1356,153933775577110),(1357,10330415389651463372805),(1363,436899745752399904),(1364,11806479192864883712025),(1367,38388006882169101574660118),(1368,1148518522441425049),(1371,202317387923501),(1372,162730942447641),(1373,77378373754333815486283921),(1374,12544348967910376710169),(1376,77380661164111953577377937),(1377,1711436585125765173),(1378,950362887817699476),(1380,1261055728110739476),(1385,66497856833787026402869393),(1386,9408857399971791863974),(1389,108311694385286),(1390,106115557081245),(1391,38386973832974677137874966),(1392,3320805793169309999122),(1393,26297162157935633918795784),(1394,35666890761360860283920409),(1395,65288783476258500376731781),(1396,14093884498192089145375),(1398,77379554463065167451390111),(1399,999917878962200708),(1400,77379554476576516559077533),(1402,62870046294220767264604295),(1403,1585336894333091919),(1404,7969822190145161576581),(1405,7969952822022145908869),(1406,9445602261634590695569),(1407,8117540287059971874949),(1409,7121271974300132548756),(1410,3320796782121629925382),(1413,3136320334185749331972),(1415,139103322218702),(1417,846777897163235461),(1419,999917329071644804),(1420,1022420481855627428),(1422,66196547657539709675143308),(1423,968391031027835033),(1424,122060556394709),(1425,38388006895679900658098193),(1429,1135012671898640540),(1430,8117526774611486359576),(1432,1333171053019660326),(1433,963870386419851397),(1434,68009715098090362155139208),(1435,1144037465621446861),(1436,105564995960997),(1440,140204712583349),(1443,1148519072331612335),(1447,139102650900633),(1448,1396163716932059143),(1449,314474553264218049226603929629),(1450,124258102853743),(1451,927853684095951003),(1453,8301904132363133386909),(1456,9445881514501053399206),(1457,93701196901639459355156502),(1458,9445881505701738938527),(1460,123709555220661),(1461,180326417072136),(1463,436899745752096790),(1464,140751985123380),(1465,7859141737249454276765),(1466,119860794851527),(1470,1787959290313760772),(1472,1148555359906676921),(1474,1013431976379195598),(1477,972895731106103431),(1479,38387748641265069089865760),(1480,1153061708313116851),(1481,11437512784544503373843),(1482,1477234009930588168),(1484,972895731106177159),(1486,9445881522746920779806),(1487,2352987320682783589940046306942996),(1489,1148557007630377119),(1491,65289853400927223210385541),(1492,7895918079571503816727),(1493,8117540287063797440645),(1500,102762974726246480662921222),(1503,7969961827575153287318),(1504,14020088509750529499195),(1505,8117540287063461625989),(1509,180325276237849),(1512,15906414724),(1517,1130504673687797908),(1519,1148538315999994054),(1520,2951785314162053398536),(1522,1932061834005889032),(1524,972894631594459268),(1526,120960709206164),(1529,65288783476248604302254213),(1532,1824027674583752780),(1533,18740379517029239962648584),(1534,1783495277937418316),(1535,122609976574111),(1538,139103322177720),(1540,140202833805496),(1541,117661771554950),(1543,140202229637304),(1544,139102718009528),(1546,13023932792477858807830),(1549,1153060607123431581),(1550,65289927187903518518485139),(1555,7969822189595405721735),(1556,4058720595962860273696),(1558,13221855397),(1559,7969822190145161560199),(1561,828761849185075332),(1565,12986944724889504325663),(1569,450660652856521586483122995334),(1578,990910679573217413),(1581,103670074941846170930438166),(1584,292183169117068167445876023318),(1585,29319845718422571293335581),(1586,11363577191111095369757),(1590,544758906216522944908151144581),(1595,972895731106570390),(1598,869298094323679380),(1600,1139528917520195732),(1602,1148536666665402575),(1604,12986944727638753157151),(1606,14093884498192558989367),(1607,103669890568996971143118898),(1609,122060220833927),(1612,115457101809195093984813111),(1616,11806479192865823236121),(1619,1013428677844312271),(1621,140751985352857),(1628,202317522141249),(1634,140204712853688),(1635,140751784050841),(1645,86321931657350),(1655,1400655222401368112),(1657,123709488111797),(1659,950360688592978068),(1660,139103321890969),(1661,140751918243993),(1664,1148555358832550047),(1665,102763306875732796166021140),(1670,9445746396616225054880),(1672,139102718009497),(1683,10330469432297236119560),(1688,202317522280496),(1693,29017651170518961356374044),(1697,1783478785128718412),(1699,11437373172956055117849),(1705,4612176960270029504558),(1706,1148555359906439358),(1709,462803294684612302385835087046085414412309),(1711,38386973832966430800666646),(1715,846776246755106969),(1718,162730942431257),(1721,990910679573217484),(1723,1585336894333091927),(1724,65289853441461269392728214),(1729,38388006882169101775986713),(1733,11363757363134139375652),(1734,12987985061900783452168),(1735,180325276221465),(1737,175926223028284),(1751,26575585329),(1752,1783494178157273166),(1758,1022576255735541137062188507191),(1759,1315111018065862660),(1762,202317387923521),(1763,1819489987813892140),(1764,1148524020670898357),(1778,140202699489439),(1779,9408699769036695920797),(1783,1842018978516606982),(1784,14093884496544902135855),(1790,8301863581822666064020),(1797,770034372027221647547028389908),(1798,6288012498204055296689849099542550),(1800,689133765109252126),(1807,123709890871453),(1812,1153061709319749852),(1823,19647369106213181461676036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561413 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f444e893511b5 0x161c1c68743026e 0x236453280f90d3e 0x4ec463803f0152) (w 0x15e02a88cf060a 0x156c3e481590e41 0x15e02a88cf00ae 0x236434f80b70281)) (q (w 0x30cc06288c70026 0x154467805700fa 0x27c202ac8a9060a 0x227426d8c610d06) (w 0x34c54540579562 0x222c110805710f2 0xca43a18a53021a 0xb9c2c3869f09de))) (q (q (w 0x15e1828b47117a 0x222c43c810d1311 0x22740318ab112ba 0x257c3ac88011912) (w 0x1a7c1828d030fc6 0xe3402b40638b0e 0x22f403180c50652 0xd5403c4057860a)) (q (w 0x15c46c4063860a 0x1de26d87fa80af 0x22f403cc88b05ce 0x2d1c4638b7300fb) (w 0x2d040318057060a 0x1544678b4111b2 0x12c01c80011152 0xac469802b1166)))) (q (q (q (w 0xae34f88c68003 0x2c0a01cc94918a9 0x28e44d6404b86ca 0x152429040558b3a) (w 0x40c025405789f2 0x18e1d1840c8097 0x2622027c9b3009d 0x1a408a407f823e)) (q (w 0x2f0a04bc2190746 0x732051c47f1292 0x16dc03d81cf03b2 0x11b43ff8c3a80f7) (w 0x2de17584b28153 0x32041db81010015 0x39e3008a8e818f 0x340a074c3e30ae5))) (q (q (w 0xe744af8adf1ab6 0x13bc64c8933109e 0x1d2076c5870d3e 0x1b642ee864b072e) (w 0xfcc47386d5017a 0x212417d86a70d6e 0xfe46aa407590ae 0xda435940bd8cc6)) (q (w 0x234c38f81ab10f2 0x2a4c43f836a81e3 0xcc438c85ab12fe 0x206a083c5530002) (w 0xcea084c3e307be 0x22f2087c33f00e6 0x45600088db07c6 0x4662ac89190839))))) (q (q (q (q (w 0x2272095c661122d 0x46423f41318bea 0xf84098889d0472 0x1c4c0c6812b117a) (w 0x45446983d70002 0x62208ac0f110f2 0x46634d8a7701f2 0x4de4638c651115)) (q (w 0x25fc21387ab132a 0x80c122816d05ce 0xe3416f413b85f6 0x1b0c4ba8857013a) (w 0x18dc2e2827d0d6a 0x1a8c3538d0d0c62 0x222c013876e827f 0xb9c09f85b30d46))) (q (q (w 0x236c09d86f5118e 0x1c645b882a919f2 0x233a09dc0010ab2 0x4c4173806505fe) (w 0x18dc210816d12fe 0x16bc714827d0bda 0x438c8b710552 0x156438786c1066a)) (q (w 0x12ec5b040658276 0x4f453b41318cc2 0x4f63a482108277 0x2c4c19f838d19dd) (w 0x2b9c0be82f905ce 0x4bc09a800b01f2 0x4f443340f9821a 0x2c036833f113a)))) (q (q (q (w 0xbe4184810d01f2 0x6a46fe8c2f02fa 0x2534445824501ea 0x231c17386a70ab2) (w 0x23640008cab0e7a 0x234c2ac811500ca 0x9b424640f990f2 0x32343ee8a010cb2)) (q (w 0x215c05888ff132a 0x10e43d487ab1092 0x4be1738a11013a 0xbec1ce86a10ae6) (w 0x435380f91152 0x234c03288d90d6e 0x4ba07cc879022a 0x1a8417d86b70d4e))) (q (q (w 0x22a4097c39d0ae6 0x236400080f906ce 0x21e408a88d300ca 0xcfc058851c81f3) (w 0xbec34186bb13fe 0x67c28380e4826b 0x1f3c1bb87451b7a 0x2c4398851d0e46)) (q (w 0x4d44ff833f04da 0xe7418d831904ba 0xbec4ca85790d42 0x91409b40e591fe) (w 0x233c2f68b210c62 0x1b642bb80e50d52 0xc6418d825d026a 0x23fc4ca89090af2)))))) (q (q (q (q (q (w 0x1a8450887a90f56 0x32ac45482fb073a 0x236407c88db0e26 0x156408a800100ca) (w 0x3c445e887911a6 0x3965878e2880cb 0x2fb462a80eb009d 0x74253404f89f2)) (q (w 0x1b7c17b847f0046 0x31b412b845f02ea 0x7609d854301e6 0x3c609d813314ed) (w 0x241a07cca191129 0x45646384db0b0e 0x2c7a099c139177d 0x293c2a887e5005a))) (q (q (w 0x24c4037402d86d2 0x1204278864d0ffe 0x2ffc4b0890d0c22 0x5dc07880c50b8a) (w 0x227411b813915f2 0x141434f8587022a 0x5da08ac4db0d6e 0x4e45cc8af90322)) (q (w 0x222a09dc4f9046e 0x4342eb8b531af2 0xfcc03a879d067e 0xbec350813b113a) (w 0x13c01685771152 0x15440328115118e 0xb600086a706d2 0x1d62bb83630215)))) (q (q (q (w 0xb4085cc0f11b5 0x2d3c46c83690aa2 0x22f468888d8805b 0x4542ab88c6822b) (w 0x13b460a8d76822b 0x4ee57f8afb0aee 0xb408a881111b1 0xb44674115917a)) (q (w 0x2b046e48aba827b 0x1ad410f86f0827f 0x100c05e888b064e 0xebc1dd83bd0df2) (w 0x1c5409f8867071a 0x4fe631888a817b 0x10144c9889d0a12 0x284c22084470806))) (q (q (w 0xda40328001017a 0x4fc44e40bd8e2a 0x236c05e82370486 0x194000818709de) (w 0xac09e8075118e 0x19445e81150aae 0x18444aa88e880eb 0x2f635485d1024a)) (q (w 0x17141c686b512e5 0xb2425c8441141a 0x1c5405e889d080a 0x37c04d88db1116) (w 0x22a4463809f0b0e 0x19400084db00ea 0x4f42ab802d06d2 0x42a03ac8bd022a))))) (q (q (q (q (w 0x19400088cf030e 0x28204dc369005a 0x10ea04fc8bd00ea 0x145d3817d02aa) (w 0xcc43f280fd09d2 0x2861b48cc70002 0x5dc708810d0275 0x2f62e7817d185e)) (q (w 0x2c0428c2710cd 0x3ec07b80eb1116 0x5c444e8237017a 0x233c05085cf1152) (w 0x26c1b4802d118e 0x435388bd00ea 0x454032809f11b6 0x40c4f58c7c805b))) (q (q (w 0x22845964075877a 0x21d427c85770b1e 0x117c2ff853c810b 0x110c17780908137) (w 0x101411881ff16ca 0xb443c409195ba 0x27e27d83e4805b 0x222a050c6ab0e09)) (q (w 0x5e43fd8b33045a 0x2e9c17384db02fa 0xcc42ab80fd0fca 0xd9c01680650002) (w 0x2f643c86a11152 0x231a06fc23515e9 0xb8a05ec69f017a 0x73c0e280310936)))) (q (q (q (w 0x2b404482f11672 0x24079806d0fd2 0x222a018c0df046a 0x1834173803100ee) (w 0xb403286cf0836 0x22c051403190f2 0x3dc004809f0fd2 0xb9c26d87fb1116)) (q (w 0xc42ab802d00ca 0x1e2018c87901be 0xb403280310032 0x22a439988c68063) (w 0x36c06e89390016 0x2d443ad8003001a 0x5fc059868b06ea 0x24240d381a50db2))) (q (q (w 0x1ea43d588ff0ec2 0x7441d1858f043a 0x201c016400d8452 0x28cc56d407780ca) (w 0x231c66d85570a52 0x22a203cc5770b0e 0x1dc1c6839d1ace 0x4006888b00f2)) (q (w 0xabc038802d00ca 0x22a46b3888a801b 0x1c61c6839d0746 0x231c2ab80f71161) (w 0x19403b85770b0e 0xabc038800d000a 0x163c403400d805a 0x219c038800d1116))))))) (q (q (q (q (q (q (w 0x21e40168065055e 0xb62006c031017a 0x162c2e687b30f3e 0x30a419588290af6) (w 0x2e02038cd3111ae 0x2bfc0be86930b8a 0xe342ab8c55016e 0x15dc2c381cf118e)) (q (w 0x42203bc0f309c2 0x275c089839308b2 0x1dc03cc8070fa6 0x222c11680710cae) (w 0x21e427080670ff6 0x236c11482e5001a 0x2f401888671646 0x360328001005a))) (q (q (w 0x1374038806700f1 0x1c2033c2e50452 0x2c022804316aa 0x148c51981750d2e) (w 0x161c463855701ee 0x43fd888b0aee 0x8b4033802d00ca 0x24e426e87fb1116)) (q (w 0x219c1728229001a 0xb403280010062 0xbda006c0bd10f2 0xc6032860d012a) (w 0x1b5c0f1806d0011 0x109c5e081088087 0x202c40087b31212 0x11fc25480710c36)))) (q (q (q (w 0x10c2bb85b70fa6 0x8d426680f7163a 0x19d2022c01905ce 0x2f041ef81091aa6) (w 0x1ecc4848823084e 0x171c4058801100a 0x4843e9861b0b9a 0x222c02288c70b0e)) (q (w 0x1fec17384cd0d52 0x219c00084cd00ca 0x11601682e70062 0x9fc3b480611b7d) (w 0x9ac6a189ff050a 0x371440d81090c96 0x279c4118bc11a62 0x1eb43d788ff1212))) (q (q (w 0xb9c35487a90f56 0x1f92030c6111aee 0x19e2ab836717e6 0x1c2c6a986b5127d) (w 0x28441eb83df07b2 0x184446d85c700c2 0xb417380011aee 0x424698406180ca)) (q (w 0x201404e882307b2 0x1aa403280611016 0xb41ce82e70002 0x237c40f8ab680c3) (w 0x22a417d80610c9a 0x12a425f84bd00ce 0x2c742bb85b708fe 0x426680f70086))))) (q (q (q (q (w 0x8844458019046a 0x219c032802d008a 0x212436d40438062 0xa2c144864d0b96) (w 0x2745a88e3e80c3 0x19e17d86a90f3a 0x192c6a983df0131 0x2f0442085cd0b8e)) (q (w 0x19c40588490c22 0x1cdc06780e100c2 0x282030c587073a 0x302c15d40678cc6) (w 0x310c205830700ce 0x24036826117e6 0x22a41b380f502e6 0x231c07688db00c2))) (q (q (w 0x88444580190086 0x1940008331008a 0x219c11a84cd005a 0x21e405e800d0062) (w 0x227426d80a8801b 0x194000800d0063 0x2a006c8cf005a 0x307407a8bf3185e)) (q (w 0x4ba021c55106ce 0x39c022c8db07c6 0x342a8802d0002 0x80c12b888a80c3) (w 0x1544032802d0442 0x4e40308867001a 0xb40328229001a 0x1c82033c8a910f2)))) (q (q (q (w 0xd9c67d8af901ce 0x19c43c85510272 0xb420d80650c1a 0x2274101800d0d9e) (w 0x24bc300811880cf 0x18341b38cfb0e42 0x1b3c016841b00ca 0x1b600681390aa2)) (q (w 0xf5c5138027118d 0x2be431f822d0e16 0xb41ce800105f6 0x1a4c2a588a90d42) (w 0x15443008543125e 0x1a4c3da800d0272 0x15443008543125e 0x184022800d0272))) (q (q (w 0xb4000806d1152 0x9e43c8067113a 0x5c3e981350db1 0x23fc17d8a27140e) (w 0x10943d589090f52 0x56a022c6a1073a 0x2c409180450b1e 0xf845138a07002e)) (q (w 0x85435082fb073a 0x11602788c6802f 0x1a0c36c85770b0e 0x21e42a8801710be) (w 0x1a8421287ab1212 0xf8400688a9073a 0xb401382150002 0x214439401780ca)))))) (q (q (q (q (q (w 0x161c0ea80450b0e 0x194006852b0aee 0x41f08aa6801b 0x34032802d042a) (w 0x4da006c027002e 0x265437185bb0b6a 0x364c39d87ab0c92 0xb9c36084eb071a)) (q (w 0x2f7c2fb87b4802f 0xf5c1f08b9c804f 0x9c0c7847f002e 0x1b045b882fb09b6) (w 0x19446c8a5d06e6 0x1bb40068001005a 0xfc46740178aa2 0x3400b88d9008b))) (q (q (w 0x155c35c401790f2 0x20444e40618aa2 0xfc467845f0266 0x236403082e709b6) (w 0xb400b88db001a 0x72033c87900ca 0x222c5b88007045a 0x15dc2c4843701e2)) (q (w 0x186c01d85c50dde 0x258c3a686390c32 0x1ec423b879f11fe 0x2e3c32c87a90f56) (w 0x1a9c30688ef084e 0x19c23f848107c6 0x136c040889d0272 0x5c46d806105ce)))) (q (q (q (w 0x21e4032802d0002 0x3446c803f119e 0x22a40088a8e803b 0x222c433804304ae) (w 0x7410182210452 0x236c040889d0272 0xb9c01f88cf002e 0x21e403084db005a)) (q (w 0x46032800d11b2 0x4446385b5009d 0x11fc030803f119e 0x19c43c800d11b2) (w 0x175c50d89d08023 0x236c2fc889d042a 0xb9c0088065002e 0x2364022802d10f2))) (q (q (w 0x9cc56a400d801a 0x63c013847e8023 0x37c4257401789d6 0x24c4484867b067e) (w 0x108c3d487ab11fe 0x2ea200ec3e30d6e 0xb9c4ad402d823e 0xe8c6c9403b87c6)) (q (w 0x1f7442b87b31116 0xfe45e86b707c6 0x302021c6570b5a 0x2b8a027c6a907c6) (w 0x22f2030c8cd00d2 0x236c096811f1abe 0xd9426180610f6a 0x14a467b84670892))))) (q (q (q (q (w 0x202434984ed09f2 0x115c0058bab020a 0x1962f2800d0002 0x1c1432382cb04ed) (w 0x316c45e40678cc2 0x1aa408f85cf0a66 0x236c036c8d3025a 0xd94356847f00ce)) (q (w 0x13ec2948cf708a2 0x202434984ed0d2e 0x41988bab020a 0x17940058065001a) (w 0x47c2e782b080cb 0x19e53c812d0d4e 0x2364444811f012d 0x1b2038c8bb119a))) (q (q (w 0x1acc1b2800d09da 0x22fa036c00111b6 0xb401d868d01f2 0x234c100806714f2) (w 0x1440268049166e 0xe14334864704d2 0x1d1c3668295070e 0x114c34e847908f6)) (q (w 0x31419083230206 0x236c0368be90a42 0x194002800d0002 0x22fa033c6b306ca) (w 0x1a45f0407780fa 0x20653c807989b6 0x206040811f0259 0x14f402887010c8d)))) (q (q (q (w 0x206040807080a3 0x114c34e84eb00a2 0xc8419181030892 0x340008be90a42) (w 0x1acc1b28065000a 0xed4008405180ce 0x1c1a008ca53078e 0xa4c0cc807b03b6)) (q (w 0x440e6832d185a 0x40c2948453093e 0x2362008c0050bca 0x334096408580fa) (w 0x234c0088085810a 0x144349869b09f6 0x34359836500ce 0x86c445401180ca))) (q (q (w 0x47c2e784db0956 0x303c46d812d00a3 0x1ab40068001010a 0x2fa434d8c3280cf) (w 0x19e03388d28113 0x1ab4044808b8206 0x4603280050022 0x256295812d11a5)) (q (w 0x4434b808b17d1 0x32045c065000a 0xd940408095812a 0x127404586b30dc6) (w 0x1484081844908a6 0x44348869717d2 0x194002800d0002 0x2063bc8b308023)))))))) (q (q (q (q (q (q (q (w 0x47c0e782031531 0xf1c20586068117 0x1b40458705122a 0x1d6431f86ad010a) (w 0x4b41b28a550fde 0x146c24f80611866 0x1400680010892 0x1a6c349846508ae)) (q (w 0x118c27d847f09da 0x1c2030c0650022 0xd941918085104e 0x3400080670d66) (w 0x40c032801108ca 0x2b22030c0610a52 0x212036c8cd0f7a 0x403680670f86))) (q (q (w 0x442328457001a 0x314290844900ca 0x4603085230206 0x1ab431689290c15) (w 0x27c22984790926 0x44081882f0a52 0x24744304061800a 0x1a9c08f8d8300cb)) (q (w 0x1714305823d119e 0x19e23d84790406 0x22f4646897713f5 0x10402380a705ae) (w 0x11945cc861f04a2 0x17140ab806709f2 0x19c446740678406 0x130c262864704d2)))) (q (q (q (w 0x14a434b847f018a 0x114c290805707e2 0x18dc2e2820300ce 0x41c46c80010c5a) (w 0x22a4008800d02ae 0x222a033c00511b6 0x1b642b87b31942 0x1841b286ad00cd)) (q (w 0x127c4cb40679152 0x22f202bc4f900ae 0x1ab4316407186ca 0x1ecc1738aa8810b) (w 0x32346c18857110e 0x15c03880850b8a 0x41c46c800100ce 0x44006815706ca))) (q (q (w 0x15e454806111b6 0x212033c3e300d9 0xf8c03388ed0b8a 0x22f446d800d0002) (w 0xd9408388d900ae 0x184008800d02ae 0x544f040579152 0x2e4c0d181a10b06)) (q (w 0x1ea43d588ff0ec2 0x1a9c1d18035084a 0x47c401401587c6 0x54443885b00db) (w 0x1204272825103a2 0x80c1f1860d02ae 0xec08f88ce802b 0x11fc332893b04d2))))) (q (q (q (q (w 0x1ab43188203002a 0xfc42948697018a 0x12d401984490a42 0x171457786b70fba) (w 0x236446d8067191a 0x40068157020e 0x9a45984015800a 0x11fc332893b09c6)) (q (w 0x114c29083f10d2e 0xce0068157000a 0x68c2c1807f0bc5 0x139412881d1006a) (w 0x279c3a980330902 0x1eac3d686310ec2 0x8641d184250d5a 0x1adc3ee84b507c6))) (q (q (w 0x236c0338c8d0b8a 0x340ab810711b2 0x363a019c0010c1a 0xcc4438ac914de) (w 0x32342e28aef099a 0x41c46c88db00ce 0x14000800d02ae 0x14a406288bd002a)) (q (w 0x140308057074a 0x56454801106ca 0x80c2c085e100c9 0x66c01688cf0076) (w 0x18c459582030466 0x191c356826904ee 0x23cc25d84bd097e 0x22a41b2800d0662)))) (q (q (q (w 0xce00088db0d4e 0x404285c51b05 0x236c46788d9001a 0xcb423f8033117a) (w 0x1a5c27d84f900d6 0x414404869b09da 0x179400a800b1756 0x340ab8365020e)) (q (w 0x35ca00ac8a90022 0xce00884790ca2 0x233a01ac5ed119d 0xd6008803515de) (w 0x17142fa88391139 0x94415b8b648077 0x139424c849705ea 0x40c19283230cc6))) (q (q (w 0xfc4294891508fe 0x18b431883a50a42 0x1c4c1b2800d02ae 0xd202bc0110066) (w 0x44000800d0076 0xd61b288bd00ae 0x41427d806b08fd 0x5401980351756)) (q (w 0x33da00ac8a90022 0xce5d581051012 0x132c3cc84e30101 0x191c13480490676) (w 0x360c37b85c50cae 0x1a9c0ab83e300ce 0xd608f84630d6e 0x177c35382e70039)))))) (q (q (q (q (q (w 0x22f408f8d830bb2 0x120419e403b919e 0xd437b847f0cb6 0x22f41f180671b06) (w 0x221a024c6b70d4e 0x12402bc8b90746 0x13ec27c803b0093 0x177c39240618d2e)) (q (w 0x360c1c986f70bb2 0x15c45e83e300ce 0x12458c8c2d0532 0xec35b86a7071a) (w 0x170447388948077 0x1e9c0af874f1262 0x10402380a500d2 0x2e2c31085c5021a))) (q (q (w 0x18401d8aef1732 0x1c7c04480c50206 0x302446c88db0d66 0xe94000800d180a) (w 0x114c23d8481093e 0x22408180610a42 0x236c38f80330016 0x301460486b311b2)) (q (w 0x42f28011002a 0xcba008c8a9001a 0x21f200ac5190a3e 0xe8c574863b1122) (w 0x22f42318067006a 0x2c5c005805708fe 0x23640068001020a 0xcc56285248067)))) (q (q (q (w 0x16a42ce86ad002a 0x236c274861d0c4e 0xe342d585ad0e26 0xd627c80548067) (w 0x2343d3874b1179 0x47c02184cb010e 0x11fc6498463119e 0x189c2d4859d0aee)) (q (w 0x236438988db0c3a 0xcc000800d0b56 0xb9c2ec801c8077 0x47c35388bd1b06) (w 0x233c254800d0002 0x2c082847f006a 0x167427480330076 0x236438988db0b52))) (q (q (w 0xfc46d401d8b56 0x236400086570cc2 0x21c04682508067 0x219a01ac6350996) (w 0xf8c01dc8cf00da 0x10e271803f917a 0x11e45e80671919 0x236c02180350b8a)) (q (w 0x236400681570002 0x1052024c4630066 0x1304332804d03f2 0x65c34886290262) (w 0x4ac3818035070a 0xcc42318049101e 0xcc00681570002 0x2cd401d88bc806b))))) (q (q (q (q (w 0xcb41e9891b0baa 0xe1434a80230052 0x1c0c29289bd07ae 0x419886510256) (w 0x2c0828033001a 0x2ba443e400b89d2 0x19c3a580570746 0xfc11e88bd005a)) (q (w 0x236c02186350406 0x236400680010016 0x17c402388da8017 0x401a800b0b8a) (w 0x16a42ce8577001a 0x13a42d588d90b5a 0x167423f8ca7003a 0x1d2005cb690b52))) (q (q (w 0x4b4466401d86ca 0x4028800c8047 0x7460788db11a6 0x2c469401d86ca) (w 0x2c006801d025a 0x47c5b78076803b 0x3400088d3025a 0x57c2e0874e8053)) (q (w 0x1e9c09680691176 0x1045f48025018a 0x17fc12a814f000a 0x236c2e284bd098e) (w 0x31dc642853d021a 0x8c23f84f908be 0xa406685a30b6a 0x2c2bb815709d2)))) (q (q (q (w 0x4198800d003a 0x2272012c8a90022 0x1912014c8bd101a 0x22ec44d806905ce) (w 0x8c0b78029005b 0x546428bdb14a6 0x340008519005e 0x15dc23f86ad0112)) (q (w 0x16942db801d0e42 0x5600585b90206 0x5bc0168ae51139 0x1a6c27686a916e6) (w 0x2a4429280230d26 0x343568721002a 0x16942db847f0002 0x2c00e85b90206))) (q (q (w 0x213444a40158aee 0xf5c1c18a830ffe 0x1c0c382816f0b8a 0x89c03c40298cc2) (w 0xb3c44a402f823e 0x6ec047811f005e 0x26f4224832d0362 0xa434986950a4a)) (q (w 0x540c780230aee 0x16942db810308fe 0x34000800b003a 0x1a544de832c8053) (w 0xce3818915005f 0x2272017c693005d 0xbc38283d71506 0xa452980330c06))))))) (q (q (q (q (q (q (w 0x63c01186610aee 0x16dc081847f002a 0x4006800b0b4a 0x1c246f380328053) (w 0x8c014802d0c06 0x34000818f0cc2 0x40c2d285b708fe 0x5600a800b003a)) (q (w 0x22f408f8227009d 0x34000802311a6 0x2fa42ff88208053 0x13e422f8c770a7a) (w 0x11fc00a88db0052 0x40c2d285b709d2 0x15dc005801d004a 0x55c00083310022))) (q (q (w 0x22a2005c8a9001a 0x2dbc45e4011812a 0x47c00988d90b0e 0x4401188d3118e) (w 0x2c454800d0002 0x35b46df8a5e8023 0x135c3be884708ee 0x143c15187e31342)) (q (w 0x248c394876b1b62 0x1a406b80cb1bde 0x5453f8ac8802b 0x1a4571845908b6) (w 0xccc46d401589de 0x15dc3d888471372 0x1aa44fc868f1c16 0x76000800d023e)))) (q (q (q (w 0x1c4c2fa8b631461 0xccc55c88db0a3a 0x1aa43d8879b0ef6 0xb9c000800d023e) (w 0x26e42ec88da804b 0x23a452a802115c2 0x1aa43ab87ed02ce 0x13bc0068001023e)) (q (w 0x211c5e080248043 0x74065850b0042 0x222c44e8015089a 0x22f417380970c8a) (w 0x34034811f0022 0x4c00088d90056 0x7600588c70016 0x392010c797021d))) (q (q (w 0x1172012c5ed0e26 0x11cc0b48cb90962 0x9b44e987531046 0x109c4e287ad0f5e) (w 0x231c014c2e700d2 0x18b431884cd0406 0x222c0698062805b 0xb9c463847f0b62)) (q (w 0xbc2b68026805f 0x401288d9005a 0x1c4c0c78c09001a 0x17b443483d70bda) (w 0x7c2e140258e26 0x8f431a862f0e32 0x20c4433889d09c6 0x17ac2a1810d1006))))) (q (q (q (q (w 0xf8c23c847d08be 0xa2016c00d0002 0x5a2017c22309be 0x274c3a9847108ba) (w 0x271426887ad04da 0xf8c034802913f6 0x2d5c0e3403385ce 0x2a3c460801901fe)) (q (w 0x222c44e801f0bde 0xd61018219041a 0xcdc3e786bd0fa9 0x59c40a8b050a1a) (w 0x1d4c5858b9302d2 0x1ecc136844d11fe 0x135c26887a90f5a 0xa44fd89c50066))) (q (q (w 0xb40178867006a 0x34467806905ce 0x446d83e30d4e 0x22f44678025118e) (w 0x44454800b003a 0x1acc38f80948023 0x61c463401d86ca 0x7446c802311a6)) (q (w 0x303c35988db0e3e 0x400883651822 0x2e00588a9001a 0x27e2008c1171a4d) (w 0x234a00ec0d30b26 0x9600580238a9a 0x2c00681570ab5 0x28c40104029804a)))) (q (q (q (w 0x1aa435b83e31086 0x86173801311b2 0x382c3e88def0f9d 0x18ac087826d00e6) (w 0xb6277811f0d52 0x1394143822310cd 0x11fc3b4863304be 0x634095877f1c3e)) (q (w 0xb41eb83df07b2 0x1a4277811f1462 0x257c55e888b1212 0xb6173801311b2) (w 0x31470f8ad30075 0x19841eb840b14a6 0x1c0c3838d011c16 0x17d401686b516c6))) (q (q (w 0x8cc01088db0e26 0x54322844d113a 0x47c35488a905ce 0x222c48480690002) (w 0x2364006895f157a 0x2ada010c8cf0026 0x35b46e384691b7e 0xe341738d93002a)) (q (w 0x7c00c81cf0ed6 0x248c101888b113a 0x29544518867018a 0x59c02e893d0022) (w 0x1f9c40f811d02ca 0x843d587510eea 0x2364277802b00d2 0x22f4467811f0026)))))) (q (q (q (q (q (w 0x9400680010052 0x17f44ed4011918e 0x154c46940138cc2 0x3832008c00b0022) (w 0x3141eb89931c16 0xd745ad84471426 0x74445824b077a 0x231c46786a9023e)) (q (w 0xac679800d0002 0x1bf446c83650e3e 0x234c005855306ca 0x32008c8a90022) (w 0x564548011025a 0x86c1128abb10b5 0x121451440198406 0x5400ec001023e))) (q (q (w 0xf400fc011001a 0x236435583650032 0x54295855b019a 0x1834005800d02ae) (w 0x236a00cc8a90022 0x2bf4202885b02ba 0xd9426d899910fa 0x543558001023e)) (q (w 0x22a4008800b001a 0x86c00e40198032 0x33446c80190b1e 0x55c00a852b0ab6) (w 0x44306800b001a 0x1e6c1018be48033 0xf5c4c9833f088e 0x7c61689e8803b)))) (q (q (q (w 0x110421f8203054a 0xbe434d8069003a 0x40c0258c7d1426 0x156c3558019077a) (w 0x5429586a9023e 0x340ab800106ca 0x44306800b1152 0x173c38388da8033)) (q (w 0x1a4c27685330b8a 0x3408f86a90022 0x6545b5401d8002 0x1f14405801d1452) (w 0x1d3c3aa875911f2 0x156c000811f02ce 0x55c008860d0016 0x34034852b001a))) (q (q (w 0x55c295855b0206 0x44306800b001a 0x7600586ab1152 0x173422c88fd1729) (w 0x641d5801c803f 0x306a00ec011001a 0x52010ca730d5e 0x25e42ad401d803a)) (q (w 0x183400588a902ae 0x11fa012c00d0022 0xc420586fb00f6 0x22f44df88db0cc2) (w 0x440128103025a 0x195c0008019001a 0x22a400e82d114a6 0x173c55788d88053))))) (q (q (q (q (w 0x17145b0402b823e 0x9a454a838308ae 0x47c54c8bfb0e9e 0x37945c8402d80d2) (w 0x102c1e3807b14d2 0x40c113820f112a 0x4b401588db005a 0x1ac401280290042)) (q (w 0x4400588a90d56 0x64006801d07ae 0x33403b401d8002 0x171c1c8888c8043) (w 0x3634066807d0042 0x55c2ad84db0956 0x1a429b860d0016 0x1d5c3d887550f8a))) (q (q (w 0x29e454c87591016 0x4006811f003a 0x3409680110032 0x52005c0111152) (w 0xe42005c00b0a56 0x163430c857d0ba6 0x11fa008c7a90ffe 0xe6c375401589d6)) (q (w 0x7604180448033 0x1dfc267865d12b1 0x4a2010cbfd0f9a 0x2a6c4a987570f62) (w 0x89c0108b7d00b2 0x8626d811107c6 0x842c2844b0a2d 0x2e3c1c7839909b6)))) (q (q (q (w 0x89c1f18a27120a 0x1a8c06c86a705f6 0x183c10b4021917a 0x5a418e8511051e) (w 0x257c4d589310302 0x1efc3ce87590f22 0x363c54487c70f82 0x1a8c06c86a705f6)) (q (w 0x26da012c4db00d2 0x1c6c10d82250d62 0x2c00e8a6d0042 0x38a014c001001a) (w 0xc7447a8181072a 0x2fe44ca88ff16fa 0x1fe43a8874f17fa 0x1134225802902d2))) (q (q (w 0x1a9c17d8069004a 0x8420d86a301b2 0x3400586cf003a 0x1142a688d30002) (w 0x8e0118044803b 0x227447a81170de5 0x1b9c45e8601071a 0x36436085e91c52)) (q (w 0x1e3c4b1884c8053 0xe3438888f5117a 0x6445e402b8aee 0xf5c5cf889d1746) (w 0x17dc445814d0436 0xac275847f0b4e 0x1a8c01180290aee 0x34000800b01b2))))))))) (q (q (q (q (q (q (w 0x7446d870d0026 0x1142a488c7008a 0xcc41b586b2803b 0xc4400681570002) (w 0x2f42011c01d0016 0x20b421588270202 0x16e400e871b078a 0x8c38c88d28053)) (q (w 0x304421488d28057 0x3ba016c01d0056 0x13e426d888b0436 0xc4401b88cf0052) (w 0x7400681570016 0x17142044029805a 0x19f4498810d12ea 0x34400c80111206))) (q (q (w 0xf8c11386a70016 0x4626d800d0002 0x3145c5810d1205 0x444458c81018e) (w 0x233c27c801d0d4e 0x55c0058311006e 0xf8c006802d044e 0x1c3446d8001117a)) (q (w 0x4646380290046 0x8c386802111b5 0x4400580010836 0x24044b84019801a) (w 0x14745be83410043 0x292a014c2fb0efe 0xb8412d8d6d1386 0x268c36e87cc805b)))) (q (q (q (w 0xa0c4b8833916fa 0x1e3c49887790eae 0x1a9c52587870f1a 0x2ff410b402f80d2) (w 0x6044b8802916fa 0x1e3c47f89310eae 0x19e2018c6a70f0e 0x214c4ef882304f2)) (q (w 0x193c10b86bf07da 0x1e8c4098bfd075a 0x25c40b48b7d0436 0x1a426d80d905f6) (w 0x1134225802f005a 0x232c0374033804a 0x6c52384ed09e2 0x257c47f89310f8a))) (q (q (w 0xcc3a8874f0eaa 0xbc01686a70d46 0x6e012844d0896 0xc43ab811112e1) (w 0xb400d88f50f1e 0x2c012844d0896 0x4400e86cf0002 0x236c00c8045001a)) (q (w 0x9c38880148033 0x1c3436080130046 0x740228019198a 0x233c38880168027) (w 0x1c7438686c10046 0x2c18880370d9e 0x4c00e800d02ae 0x20640868204802b))))) (q (q (q (q (w 0x17ac34984ed0a86 0x36423f8a3908be 0x22b200bc59f0d46 0x8433f4019847e) (w 0x5c00c889d022e 0x2c38d804511a6 0x4400e800d0002 0xac00a88db0026)) (q (w 0xdd44dd40118026 0x46c00780030eb6 0x26d40d181170222 0x1d5c3b1816902c6) (w 0x250c1d4858f0f1e 0x2c068800105f6 0x4446c800d0436 0x22b43eb847e8007))) (q (q (w 0x218c2a683cf0e3e 0x22dc46288c3112e 0x234c4b6889c801f 0x3c37284ed119e) (w 0x43408b82030432 0x34405d816502d2 0x23644a1878f0eae 0x2c17d80110006)) (q (w 0x34034800d0002 0x13e451c8b84801f 0x236c33f889c8027 0x4c2f780158bda) (w 0x233c005800d0002 0xbec4a1878711fe 0x3c005800d0002 0x5e00888d911a6)))) (q (q (q (w 0x5c2a985491199 0x53a001c003001e 0x1401c8c770136 0x55c0008331000e) (w 0x1627c8549001a 0x32003c01111b1 0x3e003800b00a6 0x2274445800501cd)) (q (w 0xf8c1f088db0a92 0x1444540178002 0x5c51380c517d2 0xe74463854909f2) (w 0xbec00788bd044e 0x1c350800d0002 0x22007c00b0006 0x1444e88671732))) (q (q (w 0x24c445820f044a 0x262a484f9001a 0x1a14279825b0051 0x2a1405f83eb07de) (w 0x1a8408b820f173e 0x17a00bc58701b2 0x15e405583970d0a 0x26544af88ff11ea)) (q (w 0xbec4b887510e9e 0x260200cc0d90d42 0x23ac0c08af70ac2 0x242447f880b0a26) (w 0x1d443a7875912be 0x136c2c386a70d42 0x2c143e28b6a8037 0x18445dc85c90fbe)))))) (q (q (q (q (q (w 0x14d200ec4db15ee 0x46c00e880b0f3a 0x1a400d89710222 0x161c06c86a105f6) (w 0x231c0578397074e 0x6e006800b0002 0x113412e8a6b0a21 0x6c46d401d81b2)) (q (w 0x24200dc009000e 0x1c24169854508ca 0x101430082310d26 0x6444e810d0172) (w 0x2c17d801d002e 0x161c38a800d0002 0x2400388c71116 0x1e001800f0036))) (q (q (w 0x22b45768b750a85 0x43408b889d0bde 0x343427682048013 0x541df400f9472) (w 0x3c23f85b1115a 0x244b8874f11fe 0x3400580d90002 0x92c2a6871f15e2)) (q (w 0x236435088d31116 0x18da004c00b0022 0x16b44c68005074a 0x92c463854d09f2) (w 0x30c46d40058e3e 0x17142f785ed10fa 0x153400288850026 0x34000800911a6)))) (q (q (q (w 0x1600888d90016 0xf8c1ce80d90ae5 0x3400088bd118e 0x14005801111b2) (w 0xe744fb88c68013 0x18c41eb8203117a 0x17b40c78e1f10d2 0xbec00488db0e26)) (q (w 0x153400680010016 0x4446c80051116 0x22541ce80e88013 0x17b406288db0186) (w 0x4c5f685c50bde 0x153444580090b5a 0x236400680010016 0x1c46980050022))) (q (q (w 0x49a001c8cf0006 0x16a002c16314c6 0x20d427b80b503a6 0x1d741a1825d0da6) (w 0x23e43bf87830cda 0x23fc1a0826b1a8e 0x1e17d811f0d52 0x18e430a899d0b2d)) (q (w 0x1ca439787310fee 0x97436c864b0192 0x1aec2ed8ac3000a 0x2d4400383971b16) (w 0x23fc40589430af2 0x1d3c3ac89951212 0xbec03481670ea2 0x34001811f0d52))))) (q (q (q (q (w 0x1600586a10002 0x13d45b584591a75 0x1edc6de844f0906 0x32439787230c72) (w 0x49c12e86d90c96 0x362c35d85db1586 0x15e45a88007072e 0x265448488ff0f8a)) (q (w 0xbec3a8874f0eaa 0x2603486a10d52 0x135433c848b089d 0xba426f87c51046) (w 0x1b643258596801f 0x8ac00788451586 0x3e35d83970d42 0x1f342c5864b1281))) (q (q (w 0x3c26d801f0cbe 0x18e43db8dbd09ea 0x1c8c3b388170fee 0xfac39387290e5e) (w 0x351c5a883ed07b2 0x1a8435482fb11fe 0x32408f897100d2 0xa340048ac901aa)) (q (w 0x1cb4412400f8d76 0x4e00f857b16d6 0x1cbc2998639191d 0x165c22d84f50abe) (w 0x1b643db87f50906 0x2f2c3378284802b 0x54391845b04da 0x2b0c36c864b0026)))) (q (q (w 0x3c41e87730f7e 0x1aa417d83970d76 0x47c4b880690d42 0x2456480d50192) (w 0x1ca422d8482801f 0x1efc1428daf0f72 0x1a4003851d0ee6 0x15e44e18d6c800f)) (q (w 0x250a009c2e104b6 0x1a00ac0d10b32 0x2b2406a89710192 0x4c3508009001e) (w 0xbec08f8069002a 0x2c001800d0002 0x888d9000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h50 h64 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u114 := (R u124 (R u116 (R u115 Z2675 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u20 := (R (R (R Z4026 u50 50) u84 84) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u36 := (R (R (R Z4106 u50 50) u100 100) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u56 := (R (R (R Z4144 u50 50) u114 114) u120 120)
  have good : Claims4 f s1561413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,Z776,Z1587,Z2427⟩,⟨⟨Z309,Z3945,Z309,Z309⟩,(R (R u20 Z1012 20) u52 52),Z1905,(R u57 Z2918 57)⟩,⟨Z503,(R u57 Z1248 57),(R u121 Z2106 121),Z3251⟩,⟨Z619,(R u85 Z1484 85),Z2336,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,Z793,(R Z1627 u28 28),Z2471⟩,⟨⟨Z398,Z3980,Z398,Z398⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u57 Z2953 57)⟩,⟨Z528,Z1317,(R Z2164 u122 122),(R Z3314 u120 120)⟩,⟨Z692,Z1515,Z2359,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z814,Z1655,(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u121 Z3132 121)⟩,⟨Z550,(R Z1365 u28 28),(R Z2220 u123 123),Z3395⟩,⟨Z716,Z1540,Z2379,Z3653⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3903,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z926,Z1809,(R u115 Z2849 115)⟩,⟨Z479,(R u56 (R u20 Z1195 20) 56),(R u56 Z2031 56),Z3200⟩,⟨(R Z587 u44 44),(R u124 Z1430 124),(R u37 Z2281 37),Z3452⟩,⟨Z760,Z1559,Z2401,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z781,Z1592,Z2432⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨Z507,(R u121 Z1271 121),Z2126,(R Z3262 u123 123)⟩,⟨(R Z642 u5 5),(R u85 Z1493 85),Z2342,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,Z797,(R (R Z1632 u28 28) u64 64),Z2476⟩,⟨⟨Z403,(R (R Z4042 u50 50) u114 114),Z403,Z403⟩,(R u85 Z1105 85),Z1958,(R u57 Z3015 57)⟩,⟨Z533,(R Z1337 u122 122),(R Z2169 u122 122),Z3321⟩,⟨Z702,Z1519,Z2366,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,Z818,Z1712,Z2753⟩,⟨⟨Z462,Z4122,Z462,Z462⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u121 Z3144 121)⟩,⟨Z556,Z1381,(R u124 Z2252 124),Z3424⟩,⟨Z720,Z1544,Z2385,Z3661⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3918,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z936,(R u36 Z1819 36),(R (R Z2856 u117 117) u120 120)⟩,⟨Z488,(R u56 (R u20 Z1201 20) 56),(R (R Z2062 u100 100) u120 120),(R Z3209 u122 122)⟩,⟨(R (R Z591 u28 28) u44 44),(R u124 Z1439 124),Z2299,Z3491⟩,⟨Z764,Z1563,Z2412,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z785,Z1598,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3964,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1060 85),Z1931,(R u121 Z2939 121)⟩,⟨Z515,Z1288,(R Z2139 u44 44),Z3294⟩,⟨Z648,Z1503,Z2346,Z3570⟩⟩,⟨⟨⟨Z87,Z3840,Z87,Z87⟩,Z806,Z1643,Z2484⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u124 (R u116 Z3098 116) 124)⟩,⟨Z541,Z1341,(R Z2192 u44 44),Z3327⟩,⟨Z707,Z1529,Z2370,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,Z824,Z1756,Z2799⟩,⟨⟨Z471,Z4132,Z471,Z471⟩,(R u85 Z1170 85),(R u56 (R u36 Z2017 36) 56),Z3176⟩,⟨Z560,(R Z1391 u123 123),(R u124 Z2259 124),Z3433⟩,⟨Z724,Z1548,Z2389,Z3668⟩⟩,⟨⟨⟨Z247,Z3925,Z247,Z247⟩,(R u115 Z980 115),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨Z495,(R (R Z1230 u84 84) u120 120),(R u57 Z2070 57),Z3227⟩,⟨Z605,(R u21 Z1452 21),(R u101 Z2313 101),Z3505⟩,⟨Z768,Z1571,Z2416,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z789,Z1603,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z382,Z3971,Z382,Z382⟩,Z1076,(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨Z519,(R Z1310 u28 28),Z2148,(R u124 Z3302 124)⟩,⟨(R Z670 u69 69),Z1511,Z2353,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,Z810,Z1650,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53)⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,Z1983,(R u57 Z3111 57)⟩,⟨Z545,Z1358,Z2201,Z3337⟩,⟨Z712,Z1536,Z2374,Z3635⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3895,(R u36 Z150 36),(R u36 Z150 36)⟩,Z883,(R u36 Z1770 36),(R u56 Z2814 56)⟩,⟨⟨Z475,(R (R Z4146 u50 50) u114 114),Z475,Z475⟩,(R u20 Z1187 20),(R u56 Z2025 56),(R Z3181 u64 64)⟩,⟨Z566,Z1423,(R u124 Z2268 124),Z3439⟩,⟨Z753,Z1554,Z2394,Z3707⟩⟩,⟨⟨⟨Z291,(R (R Z3932 u50 50) u114 114),Z291,Z291⟩,(R u20 Z990 20),(R u101 Z1889 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨Z499,Z1235,(R u121 Z2093 121),(R Z3234 u64 64)⟩,⟨Z615,(R u85 Z1475 85),Z2330,Z3512⟩,⟨Z772,Z1583,Z2421,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3760,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z777,Z1588,Z2428⟩,⟨⟨(R Z323 u5 5),Z3946,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1906 37),(R u57 Z2919 57)⟩,⟨Z504,(R u57 Z1251 57),(R u121 Z2109 121),(R Z3258 u123 123)⟩,⟨Z621,(R u85 Z1487 85),Z2339,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,Z794,(R (R Z1628 u28 28) u64 64),Z2472⟩,⟨⟨Z400,Z4034,Z400,Z400⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R u57 Z2956 57)⟩,⟨Z529,Z1326,(R Z2166 u122 122),Z3317⟩,⟨Z694,Z1516,Z2361,Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,Z815,Z1656,(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨Z551,(R Z1366 u28 28),(R Z2221 u123 123),Z3401⟩,⟨Z717,Z1541,Z2380,Z3654⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3907,(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R (R Z931 u81 81) u84 84) u114 114),(R u115 Z1810 115),(R u115 Z2850 115)⟩,⟨Z480,(R u56 Z1197 56),Z2046,(R Z3205 u122 122)⟩,⟨(R (R Z588 u28 28) u44 44),Z1432,(R u37 Z2287 37),Z3456⟩,⟨Z761,Z1560,Z2404,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3764,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z782,Z1595,Z2434⟩,⟨⟨Z335,(R (R Z3953 u50 50) u114 114),Z335,Z335⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨Z509,(R u121 Z1274 121),Z2135,(R Z3263 u123 123)⟩,⟨(R Z644 u5 5),Z1496,Z2343,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,Z801,Z1633,Z2477⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u124 (R u116 Z3095 116) 124)⟩,⟨Z534,(R Z1338 u122 122),Z2170,Z3322⟩,⟨Z704,Z1521,Z2367,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,Z819,(R u36 Z1723 36),(R u56 Z2767 56)⟩,⟨⟨Z463,Z4123,Z463,Z463⟩,(R u85 Z1166 85),Z2009,(R u121 Z3150 121)⟩,⟨Z557,Z1384,Z2253,Z3427⟩,⟨Z721,Z1545,Z2386,Z3663⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,(R u20 Z941 20),(R u36 Z1822 36),(R u56 Z2862 56)⟩,⟨Z489,(R u56 Z1202 56),(R (R Z2063 u100 100) u120 120),(R Z3210 u122 122)⟩,⟨Z598,(R Z1441 u84 84),(R u101 Z2304 101),Z3495⟩,⟨Z765,Z1565,Z2413,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,Z786,Z1599,(R Z2457 u44 44)⟩,⟨⟨(R Z352 u69 69),Z3965,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨Z516,Z1294,(R Z2140 u44 44),(R u124 Z3296 124)⟩,⟨Z651,Z1504,Z2348,Z3572⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,Z807,Z1644,Z2485⟩,⟨⟨(R u1 Z411 1),(R (R Z4057 u50 50) u114 114),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z542,Z1352,(R Z2193 u44 44),Z3328⟩,⟨Z708,Z1530,Z2371,Z3619⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,Z825,(R (R (R Z1761 u97 97) u100 100) u114 114),(R (R (R Z2801 u114 114) u117 117) u120 120)⟩,⟨⟨Z472,(R (R Z4133 u50 50) u114 114),Z472,Z472⟩,(R u85 Z1171 85),(R u56 Z2019 56),Z3178⟩,⟨Z562,(R Z1392 u123 123),(R u124 Z2261 124),Z3434⟩,⟨Z740,Z1550,Z2390,Z3670⟩⟩,⟨⟨⟨Z284,Z3929,Z284,Z284⟩,(R u115 Z981 115),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 (R Z2882 u52 52) 56)⟩,⟨Z496,(R (R Z1231 u84 84) u120 120),(R u57 Z2074 57),Z3231⟩,⟨Z612,(R u21 Z1456 21),(R u101 Z2317 101),Z3508⟩,⟨Z769,Z1572,Z2417,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z790,Z1606,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z391,Z3972,Z391,Z391⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨Z520,(R Z1311 u28 28),Z2152,(R u124 Z3303 124)⟩,⟨Z671,Z1512,Z2354,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,Z811,Z1651,(R u116 (R u115 Z2621 115) 116)⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨Z546,(R Z1362 u28 28),Z2203,Z3339⟩,⟨Z713,Z1537,Z2375,Z3645⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3896,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u20 Z894 20),(R u36 Z1774 36),(R u56 Z2815 56)⟩,⟨⟨Z476,(R (R Z4147 u50 50) u114 114),Z476,Z476⟩,(R u56 (R u20 Z1189 20) 56),(R u56 (R u36 Z2028 36) 56),(R Z3182 u64 64)⟩,⟨Z567,(R u124 Z1424 124),(R Z2271 u100 100),Z3446⟩,⟨Z754,Z1556,Z2395,Z3708⟩⟩,⟨⟨⟨Z293,Z3939,Z293,Z293⟩,(R u20 Z992 20),(R u101 Z1891 101),(R u57 Z2914 57)⟩,⟨Z500,(R u57 Z1239 57),(R u121 Z2096 121),(R Z3235 u64 64)⟩,⟨Z616,(R u85 Z1478 85),Z2332,Z3514⟩,⟨Z773,Z1584,Z2424,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,Z778,Z1589,Z2429⟩,⟨⟨Z331,Z3950,Z331,Z331⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨Z505,(R u121 Z1265 121),Z2117,(R Z3259 u123 123)⟩,⟨Z622,(R u85 Z1488 85),Z2340,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,Z795,(R (R Z1629 u28 28) u64 64),Z2474⟩,⟨⟨Z401,Z4039,Z401,Z401⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u57 Z3011 57)⟩,⟨Z531,Z1328,(R Z2167 u122 122),Z3318⟩,⟨Z695,Z1517,Z2362,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,Z816,Z1657,(R u115 Z2639 115)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨Z554,Z1373,(R Z2222 u123 123),Z3412⟩,⟨Z718,Z1542,Z2382,Z3656⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3909,(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R (R Z932 u81 81) u84 84) u114 114),(R u115 Z1811 115),(R u115 Z2851 115)⟩,⟨Z481,(R u20 Z1199 20),Z2052,(R Z3206 u122 122)⟩,⟨(R (R Z589 u28 28) u44 44),(R u124 Z1433 124),(R u37 Z2291 37),Z3467⟩,⟨Z762,Z1561,Z2409,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,Z783,Z1596,Z2435⟩,⟨⟨Z344,Z3959,Z344,Z344⟩,(R u21 Z1050 21),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨Z512,(R u121 Z1277 121),Z2137,(R u124 Z3291 124)⟩,⟨Z645,Z1500,Z2344,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,Z804,Z1634,Z2482⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u124 (R u116 Z3096 116) 124)⟩,⟨Z538,(R Z1339 u122 122),Z2188,Z3323⟩,⟨Z705,Z1524,Z2368,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,Z820,(R u36 Z1727 36),(R u56 Z2768 56)⟩,⟨⟨Z465,Z4124,Z465,Z465⟩,(R u85 Z1168 85),Z2011,(R Z3155 u117 117)⟩,⟨Z558,(R Z1389 u123 123),(R u124 Z2255 124),Z3430⟩,⟨Z722,Z1546,Z2387,Z3665⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R u20 Z944 20),(R u36 Z1825 36),(R u56 Z2863 56)⟩,⟨Z491,Z1216,Z2064,Z3211⟩,⟨Z603,Z1447,(R u101 Z2310 101),Z3500⟩,⟨Z766,Z1566,Z2414,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,Z787,Z1600,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z353,Z3966,Z353,Z353⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨Z517,Z1305,(R Z2141 u44 44),(R u124 Z3297 124)⟩,⟨Z656,Z1506,Z2349,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,Z1647,Z2486⟩,⟨⟨Z429,Z4064,Z429,Z429⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z3105⟩,⟨Z543,Z1353,(R Z2194 u44 44),Z3331⟩,⟨Z709,Z1532,Z2372,Z3620⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z826,(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,Z1180,(R u36 Z2022 36),(R Z3179 u64 64)⟩,⟨Z564,(R Z1393 u123 123),Z2262,Z3436⟩,⟨Z747,Z1551,Z2391,Z3674⟩⟩,⟨⟨⟨Z287,Z3930,Z287,Z287⟩,(R u115 Z982 115),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u56 Z2883 56) u64 64)⟩,⟨Z497,(R (R Z1233 u84 84) u120 120),(R u57 Z2076 57),(R Z3232 u64 64)⟩,⟨Z613,(R u21 Z1467 21),Z2325,Z3509⟩,⟨Z770,Z1580,Z2418,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,Z791,Z1609,Z2464⟩,⟨⟨Z392,(R (R Z3973 u50 50) u114 114),Z392,Z392⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z521,(R Z1312 u28 28),Z2156,Z3306⟩,⟨Z677,Z1513,Z2356,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,Z812,Z1653,(R u116 (R u115 Z2624 115) 116)⟩,⟨⟨(R u65 Z441 65),(R (R Z4071 u50 50) u114 114),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨Z547,(R Z1363 u28 28),(R Z2217 u123 123),Z3341⟩,⟨Z714,Z1538,Z2376,Z3651⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3897,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u20 Z897 20),(R (R Z1791 u33 33) u51 51),Z2826⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,(R u56 Z1191 56),(R u36 Z2029 36),(R Z3184 u64 64)⟩,⟨Z576,Z1426,Z2276,Z3447⟩,⟨Z757,Z1557,Z2398,Z3710⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u20 Z1010 20) u28 28),(R u101 Z1895 101),(R u57 Z2915 57)⟩,⟨Z501,(R u57 Z1242 57),(R u121 Z2100 121),(R Z3236 u64 64)⟩,⟨Z617,(R u85 Z1481 85),Z2333,Z3515⟩,⟨Z774,Z1585,Z2425,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z780,Z1591,Z2430⟩,⟨⟨Z333,Z3951,Z333,Z333⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨Z506,(R u121 Z1268 121),Z2124,(R Z3260 u123 123)⟩,⟨(R Z639 u5 5),(R u85 Z1490 85),Z2341,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,Z796,(R (R Z1631 u28 28) u64 64),Z2475⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,(R u85 Z1104 85),Z1957,(R u57 Z3012 57)⟩,⟨Z532,(R Z1336 u122 122),(R Z2168 u122 122),Z3319⟩,⟨Z697,Z1518,Z2365,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,Z817,Z1658,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z460,(R (R Z4116 u50 50) u114 114),Z460,Z460⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R u121 Z3143 121)⟩,⟨Z555,Z1378,Z2250,Z3415⟩,⟨Z719,Z1543,Z2383,Z3660⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z3910 u50 50) u114 114),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R (R (R Z933 u81 81) u84 84) u114 114),(R (R Z1813 u97 97) u100 100),Z2852⟩,⟨Z486,(R u56 (R u20 Z1200 20) 56),(R (R Z2058 u100 100) u120 120),(R Z3207 u122 122)⟩,⟨(R (R Z590 u28 28) u44 44),(R u124 Z1436 124),(R u37 Z2296 37),Z3470⟩,⟨Z763,Z1562,Z2411,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,Z784,Z1597,Z2439⟩,⟨⟨Z346,Z3960,Z346,Z346⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1915 37),(R u57 Z2929 57)⟩,⟨Z513,(R u121 Z1280 121),(R Z2138 u44 44),Z3293⟩,⟨Z647,Z1501,Z2345,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,Z805,Z1642,Z2483⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u124 Z3097 124)⟩,⟨Z539,(R Z1340 u122 122),(R Z2191 u44 44),Z3325⟩,⟨Z706,Z1527,Z2369,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,Z823,(R (R Z1737 u33 33) u50 50),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z469,(R (R Z4125 u50 50) u114 114),Z469,Z469⟩,(R u85 Z1169 85),(R u36 Z2016 36),Z3158⟩,⟨Z559,(R Z1390 u123 123),Z2256,Z3432⟩,⟨Z723,Z1547,Z2388,Z3666⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3924,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R (R Z962 u17 17) u51 51),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2875 56)⟩,⟨Z492,Z1222,(R u57 Z2067 57),Z3225⟩,⟨Z604,(R u21 Z1449 21),(R u101 Z2311 101),Z3501⟩,⟨Z767,Z1570,Z2415,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z788,Z1601,(R Z2459 u64 64)⟩,⟨⟨Z378,Z3970,Z378,Z378⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨Z518,(R Z1309 u28 28),(R Z2143 u44 44),Z3300⟩,⟨(R Z669 u69 69),Z1507,Z2351,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,Z809,Z1648,Z2487⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1128,(R u37 Z1974 37),(R u57 Z3106 57)⟩,⟨Z544,Z1355,(R Z2195 u44 44),Z3333⟩,⟨Z711,Z1533,Z2373,Z3632⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3886,(R u20 Z149 20),(R u20 Z149 20)⟩,Z827,Z1765,Z2806⟩,⟨⟨Z474,Z4140,Z474,Z474⟩,Z1182,(R u56 (R u36 Z2023 36) 56),(R Z3180 u64 64)⟩,⟨Z565,Z1421,(R u124 Z2265 124),Z3437⟩,⟨Z748,Z1553,Z2392,Z3680⟩⟩,⟨⟨⟨Z288,Z3931,Z288,Z288⟩,(R (R Z983 u81 81) u84 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨Z498,(R (R Z1234 u84 84) u120 120),(R u57 Z2080 57),(R Z3233 u64 64)⟩,⟨Z614,Z1470,Z2329,Z3510⟩,⟨Z771,Z1582,Z2420,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,Z792,Z1614,Z2468⟩,⟨⟨Z395,Z3979,Z395,Z395⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u57 Z2952 57)⟩,⟨Z522,(R Z1314 u28 28),Z2161,(R u124 Z3309 124)⟩,⟨Z678,Z1514,Z2358,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,Z813,Z1654,(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨Z548,(R Z1364 u28 28),(R Z2219 u123 123),Z3385⟩,⟨Z715,Z1539,Z2377,Z3652⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3902,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z908 u17 17) u50 50),(R u115 Z1808 115),(R (R Z2832 u51 51) u53 53)⟩,⟨Z478,(R u20 Z1193 20),(R u56 (R u36 Z2030 36) 56),Z3199⟩,⟨(R Z586 u28 28),(R u124 Z1427 124),(R u37 Z2278 37),Z3449⟩,⟨Z759,Z1558,Z2399,Z3712⟩⟩,⟨⟨⟨Z305,Z3944,Z305,Z305⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2917 57)⟩,⟨Z502,(R u57 Z1245 57),(R u121 Z2102 121),Z3247⟩,⟨Z618,(R u85 Z1482 85),Z2335,Z3521⟩,⟨Z775,Z1586,Z2426,Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
