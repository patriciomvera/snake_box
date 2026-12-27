import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2715844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771828248) (lf 57349) (lf 57349)) (lf 1368103) (lf 13490512069) (lf 1080995317913796814)) (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 132505178595529) (lf 140754468946108)) (node (node (lf 117108525670533) (lf 15772155968) (lf 117108525670533) (lf 117108525670533)) (lf 105565197238424) (lf 53332555816989) (lf 3178801)) (node (node (lf 846763051944411276) (lf 126459138850916) (lf 846763051944411276) (lf 846763051944411276)) (lf 1441187619047702560) (lf 9076870068535266394310) (lf 3457383))) (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 1925339) (lf 132507192107217)) (node (node (lf 113809185431687) (lf 15302197348) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 14698586323) (lf 3195139)) (node (node (lf 47832446984199) (lf 15436636262) (lf 47832446984199) (lf 47832446984199)) (lf 35738221977645) (lf 69825498701911) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 1925240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1859779) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 1695823) (lf 2056371)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 188022327394326) (lf 3490067)) (node (node (lf 1261025489527685140) (lf 13422649416) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139101174472885) (lf 1843297) (lf 3490121)) (node (lf 53328528744465) (lf 1630279) (lf 909419) (lf 3506559))) (node (node (node (lf 1122313) (lf 1597603) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 16040845519) (lf 16577781943)) (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036613654) (lf 15101239449) (lf 3490077)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 130307497435301) (lf 3539287)) (node (lf 1368227) (lf 127007486173319) (lf 139104127590573) (lf 86871619387416)))) (node (node (node (node (lf 1106053) (lf 10201579544) (lf 1106053) (lf 1106053)) (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 1974385)) (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 132505178595473) (lf 210015244632158)) (node (node (lf 1237015) (lf 12885934144) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 68725987057741) (lf 3375413)) (node (node (lf 86441664369572614550798358) (lf 15301804132) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17248559295) (lf 9076870068535266164902) (lf 3228009))) (node (node (node (lf 2483134469) (lf 10469965852) (lf 2483134469) (lf 2483134469)) (lf 11879653541) (lf 6241787981) (lf 9445818464107210014928)) (node (node (lf 96217938911367) (lf 16107503728) (lf 96217938911367) (lf 96217938911367)) (lf 97318390276241) (lf 14698569875) (lf 3293443)) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311901) (lf 69825498701855) (lf 3506497)) (node (node (lf 53328528793629) (lf 1925246) (lf 53328528793629) (lf 53328528793629)) (lf 46734143692805) (lf 128108608659657) (lf 3449251))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 6375989319) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14967038103) (lf 3277079)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 1585320401457348688) (lf 3244363)) (node (lf 88521357631633) (lf 47833655336967) (lf 2056427) (lf 86871082516496))) (node (node (node (lf 40133852274697) (lf 14228414548) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 53331750412361) (lf 16980599003)) (node (node (lf 46732801155093) (lf 12214796342) (lf 46732801155093) (lf 46732801155093)) (lf 12953510069) (lf 123159665246360) (lf 3211559)) (node (node (lf 85835946946058649289785356) (lf 15772336214) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823216672799) (lf 1062975421309026468) (lf 3342685)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 1957999) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 1695949) (lf 62129856716849)) (node (node (lf 112710479093893) (lf 12215189558) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605713) (lf 132505178579089) (lf 141304224686305)) (node (node (lf 17044108140551) (lf 14228676692) (lf 17044108140551) (lf 17044108140551)) (lf 12550824091) (lf 105180088500219139439820828) (lf 3522869)) (node (node (lf 87421577519247) (lf 15772467302) (lf 87421577519247) (lf 87421577519247)) (lf 17248559265) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 11074084997) (lf 11275583518) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 100344827939109294114897932) (lf 9445818464106941382832)) (node (node (lf 82209907356971112272592904) (lf 100067638165556) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030833297) (lf 1531274456545656852) (lf 3514795)) (node (node (lf 118209782210711) (lf 16913031292) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187765) (lf 105785658223678075989245982) (lf 3227973)) (node (node (lf 53330676293663) (lf 16912449656) (lf 53330676293663) (lf 53330676293663)) (lf 125908377215173) (lf 128108608430249) (lf 3187075))) (node (node (node (lf 11208302727) (lf 12080021539) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 100949364644900102929432590) (lf 991285)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 12148056213) (lf 122609976533143) (lf 3473689)) (node (node (lf 120407194837147) (lf 125358553464916) (lf 120407194837147) (lf 120407194837147)) (lf 7084401006900703232156) (lf 17248821471) (lf 3490125)) (node (lf 106113677910161) (lf 98531217821735768159698950) (lf 68727060930637) (lf 105562780467216))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 62127843418185) (lf 2072701)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 12282306713) (lf 6241869851) (lf 3162411)) (node (node (lf 103914386186389) (lf 14362329174) (lf 103914386186389) (lf 103914386186389)) (lf 106115691372703) (lf 61029942616103) (lf 3408225)) (node (lf 99517145063557) (lf 44535120453641) (lf 69826438291535) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 1695939) (lf 13577312605488510795824)) (node (node (lf 1171471) (lf 13423149128) (lf 1171471) (lf 1171471)) (lf 11216124826914795126800) (lf 132506252353681) (lf 141304157438144)) (node (node (lf 47830433718279) (lf 15033983072) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026805) (lf 53332690034775) (lf 3473719)) (node (node (lf 7010483411371519295630) (lf 15436071014) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 581699) (lf 66527500755017) (lf 3441009))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 15906480325) (lf 2023635)) (node (node (lf 7674638256168252850316) (lf 109963242962996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 1761367) (lf 3211529)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021045) (lf 122610245099679) (lf 3342663)) (node (lf 35736342732817) (lf 125907840311429) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 11208417415) (lf 12885426211) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 14027448463) (lf 827477)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (lf 1396149973036613654) (lf 14430150809) (lf 3326235)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211759) (lf 15504023779) (lf 3359063)) (node (lf 123708011454621) (lf 118210990497927) (lf 132507057823917) (lf 126453501706256))) (node (node (node (lf 110510650499205) (lf 15436374118) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 53331750363153) (lf 139105067180221)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 12953395353) (lf 16846119067) (lf 3309867)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 864796144299327662) (lf 1612349146718330918) (lf 3514795)) (node (lf 125906229436549) (lf 12101424440460528091144) (lf 132507192058063) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 14027399365) (lf 1080995317913796782)) (node (node (lf 7379454317793297612932) (lf 983075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226767) (lf 114912858284177) (lf 139105000063164)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 53332555767885) (lf 3211569)) (node (node (lf 846764701413179532) (lf 15301697636) (lf 846764701413179532) (lf 846764701413179532)) (lf 1441187619047604256) (lf 9076870068535266394278) (lf 3506535))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (lf 11342766245) (lf 1053962173398220994) (lf 141303419347153)) (node (node (lf 96217938927759) (lf 15436415078) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 14295916691) (lf 3227907)) (node (node (lf 84023517546408279781031942) (lf 876611) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738221977629) (lf 53332690001951) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 16912449643) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1613893) (lf 13282196226605860044900) (lf 3252619))) (node (node (node (lf 1105927) (lf 125354929586206) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 5436465223) (lf 1859795)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 1540282755446259734) (lf 3178773)) (node (node (lf 1261021641035644936) (lf 15772221512) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557073053) (lf 53332690051153) (lf 3539273)) (node (lf 53330676293657) (lf 47834058006599) (lf 1941739) (lf 3539327))) (node (node (node (lf 40133852209159) (lf 13422362659) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 14966972559) (lf 16577650871)) (node (node (lf 46731190542357) (lf 12214689846) (lf 46731190542357) (lf 46731190542357)) (lf 12819292327) (lf 14295834777) (lf 3522845)) (node (node (lf 51129505521685) (lf 125358687682646) (lf 51129505521685) (lf 51129505521685)) (lf 69823216705591) (lf 1062977070778040516) (lf 3178845)) (node (lf 1466531) (lf 127008023044231) (lf 139104127393965) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 86871887822876) (lf 1204357) (lf 1204357)) (lf 10847144912192639614982) (lf 647245) (lf 62129856946257)) (node (node (lf 112709673787525) (lf 1032227) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 114912724066449) (lf 210015244632126)) (node (node (lf 17044108140563) (lf 13422362691) (lf 17044108140563) (lf 17044108140563)) (lf 12685107355) (lf 53332555702301) (lf 3391797)) (node (node (lf 88521357615247) (lf 138553766936676) (lf 88521357615247) (lf 88521357615247)) (lf 12953559217) (lf 9076870067985174806694) (lf 3342697))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 11342749833) (lf 6241755205) (lf 9445818464107210014896)) (node (node (lf 113811198828687) (lf 1376376) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833321) (lf 8043744303020015894674) (lf 3326211)) (node (node (lf 118209782145171) (lf 983107) (lf 118209782145171) (lf 118209782145171)) (lf 33538661785629) (lf 69825364451415) (lf 3522881)) (node (node (lf 35736342749209) (lf 16107110512) (lf 35736342749209) (lf 35736342749209)) (lf 55530236715013) (lf 128108608659625) (lf 3473785))) (node (node (node (lf 2617434119) (lf 10604232734) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 7449731143) (lf 1024121)) (node (node (lf 10403094675) (lf 12080578612) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 16577650887) (lf 3375385)) (node (node (lf 10404369013426501148690) (lf 13422805064) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 1585320401457348640) (lf 3260747)) (node (lf 106113677910173) (lf 56629748359175) (lf 1941613) (lf 11275468816))) (node (node (node (lf 9740205138888510980100) (lf 14362001443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154436111) (lf 62127843434569) (lf 16980598971)) (node (node (lf 29139004465157) (lf 138550679928886) (lf 29139004465157) (lf 29139004465157)) (lf 12282405033) (lf 123159531028632) (lf 3227943)) (node (node (lf 85837127537679366701088780) (lf 131955757547606) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 69823216607263) (lf 1062977070777794724) (lf 3211615)) (node (lf 99517413531813) (lf 1646665) (lf 69826572574823) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 1679555) (lf 62129454063665)) (node (node (lf 112711552966797) (lf 12886278208) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 132506252353737) (lf 141304224686273)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 16845856923) (lf 105181121531399715726917660) (lf 3359031)) (node (node (lf 122606218076311) (lf 131956831289446) (lf 122606218076311) (lf 122606218076311)) (lf 9445602264933595480224) (lf 57731273498697) (lf 3309935))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 14027432133) (lf 9445818463007429755056)) (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 117112149942421) (lf 3547567)) (node (node (lf 118209782145159) (lf 1032259) (lf 118209782145159) (lf 118209782145159)) (lf 106115557187741) (lf 123710025195679) (lf 3293509)) (node (node (lf 18143888220177) (lf 1032312) (lf 18143888220177) (lf 18143888220177)) (lf 125907571875973) (lf 132506789388489) (lf 3219847))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 14027448519) (lf 1024101)) (node (node (lf 14161240211) (lf 12214362166) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 9076798001593970114710) (lf 3490073)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 141302345490641) (lf 3359055)) (node (lf 123705863954577) (lf 127007486189767) (lf 110016824868412175078228012) (lf 116557896908816))) (node (node (node (lf 92919001325703) (lf 15301640227) (lf 92919001325703) (lf 92919001325703)) (lf 91277957943850287122137102) (lf 62128917192781) (lf 8389369917)) (node (node (lf 99516339626131) (lf 109964048269376) (lf 99516339626131) (lf 99516339626131)) (lf 12953493673) (lf 16846151899) (lf 3195179)) (node (node (lf 103914386186381) (lf 125359358771296) (lf 103914386186381) (lf 103914386186381)) (lf 106115691307167) (lf 57731273252903) (lf 3440993)) (node (lf 125906229469349) (lf 57729259986953) (lf 69826438291503) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1794255) (lf 13577312605488242360368)) (node (node (lf 9961593097067841052678) (lf 14228455508) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 106114751783081) (lf 8855446076609906966728) (lf 141303352131776)) (node (node (lf 47832447000599) (lf 15301640259) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026781) (lf 69825498701915) (lf 3506487)) (node (node (lf 8191075032088930599054) (lf 16107044971) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1614019) (lf 66528037642341) (lf 3457393))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 13758931085) (lf 2023603)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405043) (lf 52232641372183) (lf 3293453)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021021) (lf 122609976598687) (lf 3375433)) (node (lf 53328528777233) (lf 125908377182341) (lf 1049465172316979368) (lf 3383707))) (node (node (node (lf 13355901063) (lf 12886237248) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 14966972615) (lf 827445)) (node (node (lf 29138736029715) (lf 117659958689846) (lf 29138736029715) (lf 29138736029715)) (lf 170428463505446) (lf 15101255881) (lf 3375389)) (node (node (lf 981886983952629915) (lf 14228062292) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356211743) (lf 1876069) (lf 3424599)) (node (lf 8265006124671490523280) (lf 127007083520135) (lf 139104396091597) (lf 9664659472))) (node (node (node (lf 92919001325701) (lf 1335403) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 62127843385361) (lf 141304224653501)) (node (node (lf 117108525703317) (lf 125357211287616) (lf 117108525703317) (lf 117108525703317)) (lf 105565331554456) (lf 1126021967331868826) (lf 3326251)) (node (node (lf 720662262378037388) (lf 15033368672) (lf 720662262378037388) (lf 720662262378037388)) (lf 864796144299262110) (lf 1612345848116068390) (lf 3539297)) (node (lf 6641602578041397330052) (lf 12101532526851584983048) (lf 132507192058031) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 10201530392) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 15638077641) (lf 1080995317913600174)) (node (node (lf 1155085) (lf 1335416) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 132506252353743) (lf 140754468831420)) (node (node (lf 117110136283269) (lf 12885884992) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 68725987057749) (lf 3244337)) (node (node (lf 1302559) (lf 15772450916) (lf 1302559) (lf 1302559)) (lf 1441187618913386528) (lf 8781695141208057757862) (lf 3539303))) (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 11879653543) (lf 1679437) (lf 132507057660081)) (node (node (lf 113810124972175) (lf 1376363) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 14698602707) (lf 3252619)) (node (node (lf 87421443301523) (lf 1925187) (lf 87421443301523) (lf 87421443301523)) (lf 35738221912093) (lf 69825498701903) (lf 3408193)) (node (node (lf 1318945) (lf 16913358972) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 13282196222757368004680) (lf 3375481))) (node (node (node (lf 1543577607) (lf 126454441230366) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 6376005711) (lf 1859763)) (node (node (lf 1812127763) (lf 12080472116) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 1540282755446259734) (lf 3227925)) (node (node (lf 1261025489527685128) (lf 131954818023496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139101174472877) (lf 53332689952801) (lf 3162443)) (node (lf 53330676293649) (lf 56630151028807) (lf 1958123) (lf 83572547584016))) (node (node (node (lf 13745036271621) (lf 13423108168) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 8781650092566125265038) (lf 135805122822326)) (node (node (lf 29138736029701) (lf 15772074038) (lf 29138736029701) (lf 29138736029701)) (lf 12282290327) (lf 15101141145) (lf 3490079)) (node (node (lf 33537050976269) (lf 126458199326806) (lf 33537050976269) (lf 33537050976269)) (lf 69823216705567) (lf 1062977070778040484) (lf 3277149)) (node (lf 1859747) (lf 7896134315035445444742) (lf 8855504637150434525356) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 745551) (lf 62129856913489)) (node (node (lf 95118293082253) (lf 1335422) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 132506252353741) (lf 210015244501054)) (node (node (lf 30238247673875) (lf 13423370312) (lf 30238247673875) (lf 30238247673875)) (lf 12819325083) (lf 68725987057693) (lf 3424565)) (node (node (lf 122606352326811) (lf 15301853284) (lf 122606352326811) (lf 122606352326811)) (lf 12953559201) (lf 1908841) (lf 3309933))) (node (node (node (lf 4630814725) (lf 10470015004) (lf 4630814725) (lf 4630814725)) (lf 15637749925) (lf 7315497029) (lf 8892402629997261095088)) (node (node (lf 1187857) (lf 16912810108) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 1744981) (lf 3350935)) (node (node (lf 100615985488007) (lf 1597560) (lf 100615985488007) (lf 100615985488007)) (lf 95509714830349899919622172) (lf 69825364418639) (lf 3547567)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 97926681115943859833552900) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 4764917767) (lf 1376291) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 5302181903) (lf 991333)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (lf 103915996995749) (lf 14430036119) (lf 3408153)) (node (node (lf 87421711769747) (lf 117661971955796) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 1585320401457250336) (lf 3293515)) (node (lf 123705863954589) (lf 56630687948871) (lf 62129722662989) (lf 98965710602256))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 62128917192783) (lf 16846119099)) (node (node (lf 83418980732527781374738436) (lf 12214845494) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282405017) (lf 1794139) (lf 3309863)) (node (node (lf 85837127663781805736280084) (lf 14362280022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691405471) (lf 1892455) (lf 3318163)) (node (lf 95119098552453) (lf 40136939708425) (lf 69826572574799) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 105563585773596) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 1794253) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 1376323) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 123709085524113) (lf 141304224555201)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150620029082) (lf 105181121517887267174711324) (lf 3408183)) (node (node (lf 122606218076303) (lf 15436021862) (lf 122606218076303) (lf 122606218076303)) (lf 1597507) (lf 66528037642343) (lf 3342703))) (node (node (node (lf 10000375941) (lf 100066161770526) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 15906513101) (lf 2056439)) (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 14295802005) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 1597566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139101174472891) (lf 123710025162911) (lf 3162439)) (node (node (lf 35736342732825) (lf 16912466044) (lf 35736342732825) (lf 35736342732825)) (lf 125908377247941) (lf 132506789388457) (lf 3375485))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 14966989007) (lf 1024085)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 15101255893) (lf 3522841)) (node (node (lf 102815008776339) (lf 14227955796) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244535) (lf 17248821457) (lf 3178833)) (node (lf 123708011454623) (lf 113812943986823) (lf 139104396091621) (lf 117657408552976))) (node (node (node (lf 110512261111943) (lf 15302156388) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 53331750395921) (lf 68726792364093)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 12953493657) (lf 14967070875) (lf 3244331)) (node (node (lf 103914654638229) (lf 126458870415456) (lf 103914654638229) (lf 103914654638229)) (lf 105015911309471) (lf 61029808136231) (lf 3473761)) (node (lf 125905424130181) (lf 57729796874249) (lf 69826438094895) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 1925327) (lf 13577312604388730732592)) (node (node (lf 9961593105864873598982) (lf 14362673238) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 97318524493969) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 47832446984211) (lf 15302418532) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311931) (lf 53332690034719) (lf 3522871)) (node (node (lf 8191210140627843104918) (lf 16108052592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630403) (lf 62129454227529) (lf 3482023))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 15906480269) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 188022797295686) (lf 3211535)) (node (node (lf 18143619768329) (lf 125357748158536) (lf 18143619768329) (lf 18143619768329)) (lf 106115557138605) (lf 1008928926708973774) (lf 3424585)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 1080992019110232232) (lf 3441023))) (node (node (node (lf 13356032135) (lf 548899) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 16040714439) (lf 696373)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 170428463505430) (lf 15101255833) (lf 3391773)) (node (node (lf 981886983818403986) (lf 138552693194836) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956087) (lf 130307497681061) (lf 3473751)) (node (lf 319523) (lf 127008023109831) (lf 139104396091565) (lf 9664708624))) (node (node (node (lf 110512261111941) (lf 1925283) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 62128917192721) (lf 140754468946156)) (node (node (lf 117110136316053) (lf 126456722931776) (lf 117110136316053) (lf 117110136316053)) (lf 100067639099544) (lf 53332555817045) (lf 3440943)) (node (node (lf 846764701413228692) (lf 138553498501216) (lf 846764701413228692) (lf 846764701413228692)) (lf 1581121) (lf 13208364209916567142438) (lf 3359079)) (node (lf 8412490009117514285188) (lf 12101532530700077023240) (lf 132507191861423) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846928735012479320070) (lf 15638012041) (lf 1076488969238724782)) (node (node (lf 9887797121270329483268) (lf 16912449571) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452239) (lf 123709085573265) (lf 69826438225983)) (node (node (lf 6641530511650192507012) (lf 138551351017536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228341787) (lf 53332555767837) (lf 3326257)) (node (node (lf 86441664234464075638292494) (lf 131956697071716) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12953575613) (lf 9076843046387410583718) (lf 3178857))) (node (node (node (lf 1409392645) (lf 131951865233436) (lf 1409392645) (lf 1409392645)) (lf 97318121824393) (lf 5436448837) (lf 141303419314385)) (node (node (lf 113811198713999) (lf 1925288) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 14430134419) (lf 3260675)) (node (node (lf 100615985488019) (lf 16107044931) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311917) (lf 53332689936415) (lf 3440961)) (node (node (lf 18144022470681) (lf 1032299) (lf 18144022470681) (lf 18144022470681)) (lf 42336097181701) (lf 132506789404901) (lf 3424633))) (node (node (node (lf 2617319431) (lf 10604183582) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 7449747535) (lf 1728691)) (node (node (lf 1234000593027235859) (lf 15772057652) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 6863008549520194945170) (lf 14967038151) (lf 3277077)) (node (node (lf 1261025489527668744) (lf 13422755912) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139101174472861) (lf 53332555735073) (lf 3195211)) (node (lf 88521357631641) (lf 56630687899719) (lf 1925347) (lf 85771570872336))) (node (node (node (lf 40133852209157) (lf 14227767331) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 1712209) (lf 25233924200)) (node (node (lf 46730922074117) (lf 131953610063926) (lf 46730922074117) (lf 46730922074117)) (lf 9076653868811560468630) (lf 117661972889752) (lf 3522847)) (node (node (lf 51131384569877) (lf 14362173526) (lf 51131384569877) (lf 51131384569877)) (lf 69823216672815) (lf 1044961022799544484) (lf 3293533)) (node (lf 1351717) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 11275534360)))) (node (node (node (node (lf 1597573) (lf 11275567132) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 12175328519692063703106) (lf 62129856913457)) (node (node (lf 112710479126669) (lf 12080971828) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 123709085556881) (lf 1720444884026638398)) (node (node (lf 47830433718291) (lf 14227767363) (lf 47830433718291) (lf 47830433718291)) (lf 16845889723) (lf 51132995575837) (lf 3506485)) (node (node (lf 122606352326807) (lf 15435915366) (lf 122606352326807) (lf 122606352326807)) (lf 17248559281) (lf 62129454243941) (lf 3211631))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (lf 15637749897) (lf 7315628109) (lf 9445818464107209818288)) (node (node (lf 44533509398537) (lf 1376382) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607917) (lf 51132995510293) (lf 3449251)) (node (node (lf 118208171532423) (lf 16912449603) (lf 118208171532423) (lf 118208171532423)) (lf 95509714816837451367415836) (lf 69825364418591) (lf 3178821)) (node (node (lf 53328528793617) (lf 16107159664) (lf 53328528793617) (lf 53328528793617)) (lf 125907840344261) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 9597689991) (lf 1376419) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 7449862223) (lf 991317)) (node (node (lf 14161207443) (lf 12080627764) (lf 14161207443) (lf 14161207443)) (lf 12685058213) (lf 16577650839) (lf 3424537)) (node (node (lf 102815008792731) (lf 123159530176596) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 1585320401323032608) (lf 3342667)) (node (lf 88521357598865) (lf 98531217785703672605851654) (lf 62129722662957) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 15033172003) (lf 92918464454791) (lf 92918464454791)) (lf 4228243471) (lf 53331750395977) (lf 1135045110511911098)) (node (node (lf 83418980840616371454885892) (lf 12885450816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953510057) (lf 6376104027) (lf 3326247)) (node (node (lf 85837127663781805736230924) (lf 138552827412566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691372719) (lf 61029942616135) (lf 3375457)) (node (lf 125905692598437) (lf 57729796874311) (lf 69826572574767) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 1925325) (lf 13577312605488510992432)) (node (node (lf 918828892453707908) (lf 1597608) (lf 918828892453707908) (lf 918828892453707908)) (lf 11215908654132681342992) (lf 132505178546321) (lf 141304157569248)) (node (node (lf 30238247673863) (lf 15033172035) (lf 30238247673863) (lf 30238247673863)) (lf 1548349) (lf 1826911) (lf 3424567)) (node (node (lf 122608365592731) (lf 138553901154406) (lf 122608365592731) (lf 122608365592731)) (lf 565315) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 11074117765) (lf 105563719991326) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 14027432077) (lf 2023651)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 117112082825364) (lf 3178761)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 123710025097375) (lf 3293511)) (node (lf 53328528777241) (lf 117111747289221) (lf 128108474212521) (lf 3416479))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 16040730831) (lf 1024053)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 14430150857) (lf 3293467)) (node (node (lf 120407194820755) (lf 15772319828) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956091) (lf 1153045214564843680) (lf 3391829)) (node (lf 106113677893777) (lf 127008023060679) (lf 132507057823949) (lf 125353990062096))) (node (node (node (lf 92918464454789) (lf 15435874339) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 12148088985) (lf 14698569883) (lf 3260715)) (node (node (lf 103914386137229) (lf 15772418144) (lf 103914386137229) (lf 103914386137229)) (lf 105015642808479) (lf 1612349146718330950) (lf 3490145)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 110620845065368920025317422) (lf 117657945423896)))) (node (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (lf 127005875298439) (lf 1794243) (lf 141303419363565)) (node (node (lf 87420906365063) (lf 15033761888) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849705) (lf 14430150867) (lf 3187075)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 33539064504349) (lf 53332690001999) (lf 3277117)) (node (node (lf 8191210140627843104910) (lf 983147) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1728707) (lf 66527500738633) (lf 3506545))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 1062963875027648652) (lf 2056403)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 188022797295638) (lf 3522833)) (node (node (lf 10330320810210796666888) (lf 126457259802696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138589) (lf 1008928926708908190) (lf 3457353)) (node (lf 35736342700049) (lf 8412634141899923931268) (lf 893035) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 1335363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 13893165199) (lf 16577781975)) (node (node (lf 15944596496389) (lf 125356540198966) (lf 15944596496389) (lf 15944596496389)) (lf 170427993604118) (lf 15101239497) (lf 3440925)) (node (node (lf 981886983952621714) (lf 14228111444) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956079) (lf 130307766132933) (lf 3490135)) (node (lf 1351843) (lf 118211393151111) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 101553901283135817486237712) (lf 1153060609606910140)) (node (node (lf 99516339626117) (lf 12885778496) (lf 99516339626117) (lf 99516339626117)) (lf 105565331456152) (lf 68725987057755) (lf 3457327)) (node (node (lf 846764701413228684) (lf 15033417824) (lf 846764701413228684) (lf 846764701413228684)) (lf 1441187619047702576) (lf 131407143297191) (lf 3424615)) (node (lf 8412526040113556504708) (lf 12101532530700077006856) (lf 131407143362735) (lf 10201423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12f2202c4050935 0x165447349b7878e 0xc5c34149b991c2 0x1b3c3d487729377) (w 0x26fe1b4868c937b 0x14dc0d0805b08c9 0x8f413b827b02be 0x1ad43ac84c29383)) (q (w 0x2524e1c1450d96 0x1eec3ac49c58876 0x27263dd8712938f 0x273616e89cb8d96) (w 0x14a44df49cf8282 0x18ec3228582937f 0x274e08d814093a3 0x1b2a4eac5eb0d15))) (q (q (w 0x276625f89d7938e 0x277603489db828a 0x1d6c35787bd0d19 0x14dc29984228d5f) (w 0x278608f82dc93bf 0x12fa4f1c7bb0f71 0x47c29789e58d5e 0x23342ea88c093cf)) (q (w 0x17544a849e99192 0x224a4f5c95912ba 0x9124f6c2f705ea 0x256a4f7c36d06e6) (w 0x27c6402894709c6 0x241236ec7b70db9 0x27ce4bd884703aa 0x1d1a4fac7b70e49)))) (q (q (q (w 0xbe445549f78f66 0x138444f49f9920a 0x1eec3b749fb9136 0x15344ffc7b913fb) (w 0x280e17b88aa9403 0x281649d84e3129d 0x281427284e1126d 0x1c363d4870c940b)) (q (w 0x281e34585710ccd 0x1532504c76f0a99 0x282e39486b10eee 0x28363c0879d0eb9) (w 0x23d2507c7b70ead 0x1d62508c8f309c6 0x1d6425e49fd93fa 0x161a50ac6b51427))) (q (q (w 0x1de43bb4a1787ae 0x1f0250cc7290eef 0x28043464a1b8d62 0x1f9c17987ec943b) (w 0x280c4654a1f93da 0x7cc4c282449443 0x1a320f5c1df03d6 0x1eec3914a2386ba)) (q (w 0x289e2c88972944b 0xb6c514c9c90e45 0xa9c1224a2b8706 0x9bc13582da854f) (w 0x9be0e3819a84d7 0x1a12516c7bb0f2d 0x1ac43704a2f8baa 0x22cc17c888e8dc3))))) (q (q (q (q (w 0x3f44af49ed93da 0x1db43a640fd919e 0x28c611a840f0df2 0x6a226c44d0979) (w 0xd043404a3387b2 0x28de18b8680946b 0x1bee11a86ad0df5 0x91251cc34d0d01)) (q (w 0x71c4184a3b8cd6 0x223c17888b0947b 0x29061768890947f 0x1c2a51fca3f05ee) (w 0x24b400d470b8f6e 0x176c34247b7910a 0x200c2cd87fa925b 0x29160a6801a9487))) (q (q (w 0x12da512ca250f71 0x7cc1d882d50c8e 0x28ce1ce8a32948f 0x1c9c3d3c7a90f4d) (w 0x1df63dd877c9493 0x8d2525c66909f5 0x28b43dc46f98df2 0x12a40a984fa8f73)) (q (w 0x17741558632945b 0x293e51289d4949b 0x1d6635a8759097d 0x294e2a68a518ede) (w 0x20be417883b0035 0x24e241dc52114a5 0xe02529c3dd07a6 0x28a416c4a559452)))) (q (q (q (w 0x28a61ae8a2a85b3 0xb6a515c35d05b5 0x14f252ac35d14aa 0x66422d8a5789ea) (w 0xec42b34a598342 0x2976336864894b7 0x17dc20789f70f1d 0x1ac43af84bc94bf)) (q (w 0x1ea43ad4a618e36 0x12f4531c7bd0eb7 0x299e1b0838294cb 0x1ea439e4a698362) (w 0xff4536c77314d7 0x1c5e3d4871694df 0x1a3416d8a718f7a 0x284e2908a1294e7))) (q (q (w 0x29d619c834b0489 0x13ea53bc5210979 0x177c2b14a7982a2 0x29f62ef856494f7) (w 0x29fe19d834f0489 0x2872540c9ff0d19 0xde250ec3610a52 0xc360d0819b061a)) (q (w 0x352355c6ad0d55 0xb0432446ad857e 0x2a163bc875e9507 0xd4c3464a878e36) (w 0x2a2e1ae8a729513 0xe02546c6690c91 0x2a462a58a8f9432 0x153a549c1c30a95)))))) (q (q (q (q (q (w 0x27f42a54a9588ee 0x1ac438d82de952f 0x1de43a046b18ebe 0x1b5635986d48e83) (w 0x1a54cc47d0a99 0x672351c6a50d46 0x129452e46a5829e 0x1c76359871c94bb)) (q (w 0x5fa54dc2110489 0x1acc3884a9d829e 0x1c46536854e8d67 0x8d254fc47707ed) (w 0x1d2420746f58dea 0xcc619882448e93 0x2a861a483370489 0x1dd43cdc79d0f35))) (q (q (w 0x1cfe3ce873e8eeb 0x2a960a38aa38da2 0x2a9e35a87131455 0xe0a554c0890305) (w 0x1a43e54aab8e4e 0x2abe4de854e955b 0x17842b24ab1828e 0x2ad608982e09567)) (q (w 0x2ade0e181b71029 0x1a55cca0f0d99 0x2ad234ec69f0d3a 0x1ac4260469f86d2) (w 0x274c4eb84c0956b 0x1a2255ec11b1577 0x152a3afc75f1436 0x6dc2a54a1b8a0e)))) (q (q (q (w 0x2b0608484c2957f 0x1b3a561c1510845 0x2b1639386cf8f52 0x2b261c18ac78282) (w 0x2a5e2908a9714ed 0x19f23abc9f50ead 0x20d24fac5c30b92 0x96c1a84acb822a)) (q (w 0x2b3e0338146959b 0x26ba568c7230709 0x1ad45094ad38a42 0x1532509c54d0ede) (w 0xeec2b34ad58c22 0xe14562814495af 0x1ad438982de95b3 0x1c4e0a6817c8d6b))) (q (q (w 0x291256dc08d0171 0x12d40c1817d0112 0x130c4fe854c948b 0x2b76551814493fb) (w 0x68256fc2b10171 0x35c25b4ae186e2 0x2b9629088ae95c7 0xb0c3244ae7913a)) (q (w 0x53406a4ae98946 0x128c1618aeb81ea 0x286650c854e95db 0x2ec05984370935) (w 0x2bbe1b489e6886f 0x1922578c15102f9 0x1daa188c3130622 0xc4e298840f13ee))))) (q (q (q (q (w 0xe0a198c33d0661 0x117c56142d985b2 0xe744ef81a1033a 0x159c21c8564867b) (w 0x1dae56383848a63 0x277e29783610d19 0x2ea4fbc47b07f9 0x17ac3444ac38146)) (q (w 0x8dc11c837a958f 0x2bd609587b695e7 0xcc61a089a50661 0xcce19983430489) (w 0x4fe1fe8aa3027d 0x28c2551c45d0c09 0x160a57bc5f10be6 0x1ea43cc4af98ab2))) (q (q (w 0x1e063ce878095f7 0x1e9239ecafb0e79 0x2bf625f8afb938e 0x12fa57fc14f0629) (w 0x53c0be4b0194c6 0x2c16327895c9607 0x175433f4b078c96 0x2c2e02985869613)) (q (w 0x162a586c47b07fd 0x10f404b4b0f8cbe 0x1aae35580069623 0x15642d3865f0b0d) (w 0x2c5605181a09627 0x1a3a58bc09f0175 0x1cf41fe4a25944a 0x1cf623d85eb0c36)))) (q (q (q (w 0x277a395c72d0e55 0x1192580c52f1602 0x1540594b19814a 0x1ea43bf405580a2) (w 0x175c1d785628eff 0xd1419a82448f53 0x2c762ac85809637 0x15a2373c72d0dcd)) (q (w 0x2c8633e8b1f8c7a 0x95601b825503f9 0x9524e2c0391389 0x78c163425583be) (w 0x19be2e4866e858f 0x1802303c5c50c0d 0xe741f446018b8a 0x180e2e2860287d3))) (q (q (w 0xf921f3c39d07cd 0xe7c25543e5873a 0xef61cd83bc8957 0x8821dfc39b077d) (w 0x1714302422183c2 0x17962e185e48c0b 0x7f22f3c5c30bcd 0x77c0fd41fd83be)) (q (w 0x7fe0ef81fe83f7 0x174a551c5c51545 0x77410545d38b7e 0x81e0ee82068417) (w 0xeb2104c1dd0411 0xe641e843ad872e 0xf3e1cc83ce87a3 0xcf22fbc5c10bed))))))) (q (q (q (q (q (q (w 0x14b4226433d839a 0x2bde2e08af6889b 0x291213cc2791381 0x165c39e49c18736) (w 0x1aa635480068e7b 0x1a350c6a1000d 0x1b0406340078d4e 0x1a9e3788234818f)) (q (w 0x8d2360c6f30469 0x1bfc13942358dee 0x9ce37e82728de3 0x103a379c745081d) (w 0x1d2c20746f78e8e 0x1bfe3a6840e8dfb 0x10c2207c74f081d 0x1d4c22844318ea2))) (q (q (w 0x1e7437844518f76 0x1b4e3bc86d28de3 0x31a372c7790dc9 0x1de421840c78ef2) (w 0x1b8e39686e28863 0x1cd235fc72d0d7d 0x1ec4353472d8f62 0x1bce3d886f28d4f)) (q (w 0x1b02350c7b30d41 0x1ecc37b46c18f66 0x1b163d186c48def 0x1cc2375c7a30dd5) (w 0x1e8c3c447318f46 0x1e3c880068e6b 0x1bf211ac7910469 0x1db435d46fd8f22)))) (q (q (q (w 0x1b5e3b686d68d77 0x1cda399c76d0e65 0x1db43b347378eda 0x1aa63b686a88e8b) (w 0x1b6237fc76d0dfd 0x1c8437746d98e42 0x1c1e39087068ddf 0x6a20cc4190035)) (q (w 0xe6c00d439f873e 0xe561ca801a8737 0x6a1cec39d0035 0x104c00d43a18742) (w 0x107e20f801a8827 0x6a390c8970035 0x243400d4747923a 0x1d36488801a8e97))) (q (q (w 0x6a3a7c8f10035 0x24d400d47519262 0x1d9e494801a8ea7 0x6a3b6c9150035) (w 0x248400d477991aa 0x1e463f8801a8f13 0x6a3cec9190035 0x64211401b916e)) (q (w 0x1e8e43084228033 0x108a007c00f0845 0x21f43d14015802a 0xe5642f83948847) (w 0x1c821d0c1e50741 0x21d43a34721909e 0x1d2e432874a8e8f 0x1d3a3a6c8690e99))))) (q (q (q (q (w 0x22243a8474f90b6 0x1d4e44687528ea3 0x1db23b3c8810ecd 0x215c3bc476d90da) (w 0x1e2643c87888ef3 0x1e723c8c7e50f21 0x214c00d479d90e2 0x1e8e0d88a1c8037)) (q (w 0x270213cc01104f1 0x643db47b18392 0x1ece4d0800f002a 0x161a3ddc35b13c1) (w 0x218610a87f18cc2 0x1f0c43cc71d05b9 0x19ac155835090fb 0x1754342867d0c66))) (q (q (w 0x96c34048978b6a 0x29241c048b78bca 0x193c326895091ab 0x22e41e388c291e3) (w 0x26342cd89ae921b 0x237c2cd88e69223 0x166c2d0893c922b 0x25442cf89369233)) (q (w 0x22de45b867c923b 0x192c490c64d1315 0x24c632888c09253 0x167c46049358c9a) (w 0x8542c149c19172 0x29161d184b6943b 0x18f42c585e90d15 0x2c960e18a949647)))) (q (q (q (w 0x12c2593c47707fd 0x141c07181471572 0x1c4638883fe9573 0x28ea594c51709a5) (w 0x28ee342868104a2 0xab615682a10489 0x1a32595c10d0d45 0x11cc2074b2d8a36)) (q (w 0x37c0a34b2f88da 0x147628e854a9663 0x19a429c84a514f1 0x2cd609480d49667) (w 0x53415f8b37894e 0xab43ed4b3981e6 0x1b2259dc8851342 0x174a091c123000e))) (q (q (w 0x152a2e9c6ff0f1a 0x146c59686c993fe 0x43416e44fd89fa 0x2cf628d854a8f1b) (w 0x1c7a59fc66b0d01 0x682197c32f046a 0x1c3634b41813e 0x1b1e2808b3c800f)) (q (w 0x1a3a59ec43b012d 0xe525a1c3690a52 0x1eca5a2c0f7020a 0x1aa25a3c53b0a72) (w 0x1efc3444b4981b2 0x2d2e2f585768f7f 0x3c00a80190e9d 0x2d3e04480bc969b)))))) (q (q (q (q (q (w 0x26a400780150ea5 0x22403c80bc96a3 0x2c5e0388b1696a7 0x2d025aac5cb0c29) (w 0x2340594b41825e 0x153a5acc09f16af 0xd943464b5b88e6 0x2d76227861486cb)) (q (w 0xb72595c1171655 0x278c3654b5f8226 0x278c3464b618d1a 0x10ec01c83be96c7) (w 0x2d960818183096e 0x2d9e5a98b170f6d 0x2da6094812f0f6d 0x1a2a57ac13315e9))) (q (q (w 0x1a3a5b5c26504ce 0x51a5b6c26504ce 0xaec17f4b6f81ae 0x1a9c3804b7185aa) (w 0x11fc379875496e7 0x17141408a7488ff 0x1c1c207475583c2 0x99413182e08e0f)) (q (w 0x1e00380ee96eb 0x2dde13382630af1 0x2de6224844f0aed 0x1c125bdc6d50f5d) (w 0x29d416a4b7d8d46 0x2e06234874896ff 0x23ac468869311cd 0x37406c85149707)))) (q (q (q (w 0x1d2437e86a30eca 0x249c34988ee970b 0x17744f74b87925e 0xb5432086809713) (w 0x2e362e086889717 0x199a5c7c3570d19 0x127c25b4b9196f6 0x153422386889727)) (q (w 0xd5c1c04b958a4a 0x2e660608006972f 0xffa5cdc03f0735 0x543a34b9d88f2) (w 0x2e4a5cfc00f0032 0x1d043d64ba18746 0xd0444483309747 0x2e9610f82e68663))) (q (q (w 0x2e9e24f8103096d 0x199a5cdc1df1735 0xb9a524c3851492 0x24045a64ba98262) (w 0x2eae292868c969b 0x2eb605284890171 0x12242fc83dd08c9 0x17da5d7c53b014a)) (q (w 0x2e243194bb18f2a 0xc745cb4b898726 0x17ec10d8582972f 0x3c00a876c9767) (w 0xffa5dac9690032 0x2d9a536c54d14da 0xca44144b678392 0x2ee63958380976f))))) (q (q (q (q (w 0x2e4a537ca6f0a9d 0x1dec1d186d516de 0x2eee2a68a6d16df 0xe025decb8f1461) (w 0x51a5dfc6cf0e4e 0x278c3474ac5958a 0x289651283829783 0xb725e1c66b0d05)) (q (w 0x1cfc1ff4bc59392 0xeac1fd4bc78da2 0x2f2633486808757 0x1eca5e5c3a5081d) (w 0x19a43d94bcd884a 0x125c0e88b88979f 0x1a225c4c6930572 0x272c34f4bd18bd2))) (q (q (w 0xa041224bd3828a 0x18f433585870b02 0x2f5634286810bba 0x26fa5e9c11317a5) (w 0x24b43d94bd794e2 0x2f6e335867e97b3 0x1622364c6c90d19 0xe8c1fd4bdd8bf6)) (q (w 0x2f8600a8b9a97bf 0x1bfa5f1c00f077d 0xb825f2c5250a36 0x1d224e5c1451396) (w 0x2d425f3c5250a36 0x1dba5a8c9a90032 0x1f0c3474bc19782 0x2fae229849a97d3)))) (q (q (q (w 0xabe15782a30489 0x2fb608483c109a5 0x2fbe0a389bd0a99 0xe725f8cbc50e45) (w 0x2a342114bf381ee 0x2a361d0839d03c6 0x2aaa5fac35d1789 0x1c8c1c14aab8d9e)) (q (w 0xe0a5fbc35d17ea 0x27fc3444a4f949e 0x23c0c149ff8a96 0x2fee05180b897f3) (w 0x27c0594bfd854a 0x95432382d497ff 0x3006089884084ab 0x15325cec0691739))) (q (q (w 0x300e23483f70892 0xb52602c0630289 0x2ddc1c14c078206 0x44c1ad82dc96ef) (w 0x302e21c83be9813 0xa625bccb790a99 0x1841184b7396e6 0xd6410182da981b)) (q (w 0x2cac10282de981f 0x304637c86f50d52 0x304e22384430aed 0x2243a74b7996f2) (w 0x305605d80bd013e 0x305e03780770e9d 0x306605d802f0171 0x1532148c2910709)))))))) (q (q (q (q (q (q (q (w 0x13441f245278a4e 0x1eb2268c05b08b6 0x11e42a64c1b8eee 0x4841044c1d8382) (w 0x2ec0178096983f 0x2f44316402f8172 0x308e22d83e89843 0x22b2612c64d1141)) (q (w 0x193c44d4c278c96 0x30ae32588aa9853 0x19f2616c9e313a9 0x193c4554c2f8d22) (w 0x30ce29784be9863 0x22aa61ac5d50cf9 0x114c1f24c378ca2 0x1cf61e3873c9873))) (q (q (w 0x22a2585c0511615 0x29442a54b4b9696 0x30ee4db88a294a3 0x66261ecc1b0a99) (w 0x271c4db4c3f8146 0x310e2f5868e9883 0x1dd630d87750a9d 0x311644c85991145)) (q (w 0x1a0a623c5951151 0x30c444d4c498bc2 0x3136328888e9897 0x313e2ec81f70ac9) (w 0x22a2628c65f15f1 0x148c2a64c538b42 0x15642b24c558362 0x49c096872098af)))) (q (q (q (w 0x41407b872098b3 0x31761e384c298b7 0x317e448811b097d 0x12fc08781190d55) (w 0x11342284c61881e 0xf0e4e385ed0786 0x11364f18ac71145 0x1852228ca0d0af5)) (q (w 0xd8c34547b98f72 0x22bc2948830941b 0x1a439e4c6386e2 0x2c360348b0c8e7b) (w 0x1302632c9c70981 0x1cec1fe4c67878e 0x64c0bd4c6998ca 0x77416d418f831e))) (q (q (w 0x31ae08d84c08327 0x24ca636c5590c91 0x6dc55c4c6f86ba 0x205c0a888389573) (w 0x31ce070814098e3 0x23ba63ac1c30281 0x38c55e4c7798de 0x38c28384b0957b)) (q (w 0x14841ae86ae98f3 0x31aa63ec93318f7 0x21e43b04c7f8732 0x320e08d8c6b1903) (w 0x24aa642c2870341 0x193c4874c878ca2 0x322e325892e9913 0x2a7a646c6511169))))) (q (q (q (q (w 0xe5e1cb83990b42 0x22d4647c2f31129 0x31ac3f74c91990e 0x242c26b84e31226) (w 0x1eb44e38741072e 0x242a649c3990f4a 0x19342d0891b0762 0x325625b8c930cce)) (q (w 0x325464bcb451919 0xe0264cc4f71912 0x326e341831718de 0x175464ec64d1235) (w 0x6c40de8c70993f 0x247c2fd8c5098e3 0x8045038a751236 0x244c45a864d0b1a))) (q (q (w 0x29dc328866705b6 0x271c4f187a706ba 0x1c8c39389331392 0x217c1cc86831936) (w 0x31c464f8a07924a 0x24bc27c8c99124e 0x1a4464f867c98a3 0x2bec3334c7189f2)) (q (w 0x244c2d08afb98d6 0x138426a890b0fde 0x249c327890f09be 0x245c497839918e2) (w 0x137c4854c5198a2 0x199c32785a1121e 0x1a4424c855698e3 0x24ac62888d29933)))) (q (q (q (w 0x2252628cc9111de 0x192c6284c9185ee 0x7e448d4c519256 0x194445a864d05aa) (w 0x328e1e985809943 0xc2e185834d02b9 0x32463288c911169 0xe6453b85210d5d)) (q (w 0x329e0f9891a994b 0x1a02654c3470d09 0x2e8c3334cab868e 0x32be2b084b6995b) (w 0x31aa658c1f31129 0x3232659c7a5138e 0x7cc64e4c8f991e 0xd3465ac2d505fe))) (q (q (w 0x31c265bc0d10196 0xe6463589c70f4a 0x32e626a8c8898e3 0x320c4894cbb9226) (w 0xe64499835d1972 0x23bc64887ef11a6 0xc5c65a4c83991e 0x296a65ac8ef0702)) (q (w 0xec42b54cb98ab2 0x166448f4cbd9216 0x15941d885591216 0x325449385d50ad6) (w 0x199c2c6889503e6 0x31bc65a87270f4e 0x1934327891b121e 0x205c0da8c83122e)))))) (q (q (q (q (q (w 0x234c64887ef196e 0x32c6458c8f11de 0x32e64680d101a6 0x325c25b83bb1939) (w 0x328418588b481a3 0x3443238c970ca2 0x7c417f40d1872a 0x344644430b85aa)) (q (w 0x32e0658c8b18a2 0x31fa068cb450615 0x24aa185c11b1902 0x275c0a040cb8196) (w 0x70c1ad86c893af 0x13164eb84c48d93 0x46c1cc81b71575 0x2aee2fd862c93af))) (q (q (w 0x152a5f8cbf10701 0x6b42a54c518362 0x278653089e09923 0x1c6a530c36916bd) (w 0x30241ad81890dca 0x118430246e58226 0x325e09784d296bf 0x159a650c5d50ac9)) (q (w 0x1a40a24cb5877a 0x32fe1d88562996f 0x288a652c35d1949 0x14845634cc18a42) (w 0xe5c2d08cac9987 0x32943258b86995b 0x29dc3ae873f072e 0xe5e1cc890b1266)))) (q (q (q (w 0x31d2662cc8f11dd 0x1b543218ae395c6 0x7cc2db876114b6 0x1fbc17f811b18d6) (w 0x22d41be88d30732 0x193448d83b10ca2 0x138c495864f121e 0xe5c662864f121e)) (q (w 0x243a1cbc8d31256 0xb72662c64f09ae 0x331e469871d18de 0x16641188217123d) (w 0x331444a890b03e6 0x5141c180610516 0x1c6c4e486d30e46 0x246c2c681c305ba))) (q (q (w 0x199c45a8c6f0c9a 0x32c66387af0ca2 0x1fbc46983971226 0x135c4854cc79256) (w 0x193c5c3890f195a 0x70454c4cc98c96 0x331c664892a9997 0x24aa663c3971226)) (q (w 0xf7c2694ccd8c9e 0xed431a8015199f 0x22d42ea8ba7140e 0x54432686511236) (w 0x127c0848925102e 0x19ac27c815c99a3 0x334c2ea8a0699a7 0x243c34d8cd102c2))))) (q (q (q (q (w 0x44c41c81c3199a 0x33241be85410d32 0xe5c48987ef198e 0x32c00888d31256) (w 0x2e9a668c92b193a 0x194448d88b5076a 0x445038cd30c9a 0x1a6434d8c890bb6)) (q (w 0x334427a853b002a 0x20e4664837d0386 0x24943f78cc70226 0x1504469892b0196) (w 0x243a27ac3971226 0x244c503c64f09b2 0xe5e1cb84f51256 0x24aa27ac63f0d01))) (q (q (w 0x32944994a07940e 0x22d417a88ef194b 0x281c4898651198f 0x244a664c8d31256) (w 0x322c4954cd189ae 0x19441a688b499ab 0x546568927125a 0x134c1ec83df1216)) (q (w 0x334c31f8635124a 0x44335815f025e 0x249a1ecc92b09f2 0x153418b8613125a) (w 0x1ddc1c083830cce 0x1ef43e0872b0f4e 0x14ec51180150f86 0x24cc1ae83d90a2e)))) (q (q (q (w 0x249433584f902be 0x323c47781c30022 0x242a0afc7ef1256 0x327c4938cad198a) (w 0x332466a815f0cfa 0x32c49588d3072e 0x57c652891282bf 0x234c4958c8f11de)) (q (w 0xe5e638892682bf 0x1fbc0af84e1122d 0x234c499835d0616 0x1a5451a8c8c87b3) (w 0x245c49583d911de 0x32c0088cd302be 0x243a065c92b1912 0x57c48b8ccd09c2))) (q (q (w 0x1a5463b830a87b3 0xc2e637830a924b 0xd1c637ca2f1939 0x249418588ef072e) (w 0x24ac06583d90fde 0x32ec0af891711a6 0x32e0af89171256 0xe020afc1ab0dc9)) (q (w 0x85c589430b836a 0x1664493891f07c6 0x32c66a43978b42 0xf660d583808197) (w 0xad431946e586b6 0x24962da8894923f 0x179a5edc5d517b5 0x32c42b34c7184ba))))))) (q (q (q (q (q (q (w 0x32262ac856698ef 0xdfa647c6951469 0x27246044ca586ba 0x32ee1ae82dc9963) (w 0xda44f04cc58236 0x332612d85e693c3 0x1862641cc831255 0x1c745f44cd38f36)) (q (w 0x33561ae868a97d3 0x1a3a66bc10905b9 0x23c05e4cd99402 0x31bc4954cdb8922) (w 0x31bc1a08c8c98df 0x1824495892f170e 0x23be495864b11de 0x24aa5c3c3bb0ad5))) (q (q (w 0x2e1c48d4c6f8c96 0x327c333864d0b1a 0xd741c087270f4e 0xc5c637892f1266) (w 0x70c1be813701a2 0x234c477889503e2 0x320c48b8ccd121e 0x163433340d19256)) (q (w 0x163456b891a9267 0x333448786670c9a 0x21745b94b879256 0x327c64d485d9246) (w 0x320c48b88ef0386 0x322c320892b11a6 0x19145c387af0e56 0x24ac44a81f101a2)))) (q (q (q (w 0x225465382d481a3 0x1c8c37283170c9a 0x20e4658892b11a6 0x3441ca82bf166a) (w 0x23bc46980cb168a 0x32e666890f093e 0x7cc2b2863d1935 0x246c2ea8925112a)) (q (w 0x1cac325864d125e 0x70c49588d30f5e 0x346641891711de 0x16340f983971979) (w 0x24bc48d85d5112a 0x344333864b0c9a 0x32c666890f1256 0x244c63e8c7e8197))) (q (q (w 0x245c47788d30196 0x32e4958c8d1906 0x324c333858d18ed 0x194445a8c950c86) (w 0x242c327890f0762 0x234c0658927195a 0x3464958c83122e 0x40c40b89d719a1)) (q (w 0x243c45a80d101ae 0x32b4485864f0ca2 0x245c46980cb124e 0x24ac64e892b1906) (w 0x3462fe862a8197 0x331a1cac1bd0701 0x32c3f788d3190e 0x1fba1cbcc83122e))))) (q (q (q (q (w 0xe5c48980cb140e 0xe5e17888948197 0x205e28b84670aad 0xb9a41cc691145d) (w 0xe5c06548d38cc6 0x5560aa8314872f 0x5400780190e99 0x9ec30248ef92ae)) (q (w 0xa9e14d82a69217 0x29fc2fd829f0c55 0x13bc207490f8d0a 0x19845414917885e) (w 0x249601f81fa9247 0x2052493c56304a6 0x9b410349d7869a 0x2182103c5770af6))) (q (q (w 0x120c58c4a078ab2 0xff409e854c9507 0x91453f8bc2827b 0x2cd62d086669633) (w 0x3c00a80190f21 0x3dc35647919002 0x16844c94b458946 0x46c16e49938b32)) (q (w 0x9125c3c9c916e7 0x69c6394bc38612 0x7b41548230834f 0x16ac5034c6f80ee) (w 0x31de22183ce940f 0x277a63ec521097d 0x50263fc72313c6 0x11dc5374bbf977e)))) (q (q (q (w 0x320e325888294df 0x2be2643c1151601 0xbac4264af98436 0x323617b884c9917) (w 0x21dc0f985d518ad 0x16342cf859910e6 0x774515888a90e7 0x1684439887e90ef)) (q (w 0x193c26f886690e7 0x21ce439884c90ff 0x1e94333887f10c6 0x322c42a88771392) (w 0x2164179884c90ef 0x21664418877109b 0x213243bc1f71565 0x2136645885506ba))) (q (q (w 0x193c43184d710cd 0x27243d2866710e6 0x322c42a884d0326 0x64e445888310d6) (w 0x1c6c5428c7d1115 0x1f8c0c9811b05be 0x215442c886f03ba 0x1a2a0c9cc8d1916)) (q (w 0x1f8e1ae81dd94e2 0x2ca2426c4390779 0x148434448558782 0x218e23c854e90b3) (w 0x134a433c21117b9 0x6cc0a3486b8212 0x64c641888690df 0x160c22e83e48327)))))) (q (q (q (q (q (w 0x21fe1d884b690e7 0x161a443c87310c1 0x9742f2488b87b6 0x140c5ad4a71887a) (w 0x2d6e31f84b69653 0x46c5eecc7b18f9 0x322e14e8ac29907 0x1452646c3610701)) (q (w 0x14845494c938852 0x2be63308af89527 0x153264ac2c115fd 0x19444414c9b88ce) (w 0x176c24686329107 0x327e1a3892c993b 0x64e0c9888310a1 0x31c21cbc3970fdd))) (q (q (w 0x1a4c64f47ef887a 0x15ee2c8857a90a3 0x219a441c5bf122d 0x106c13c48678b5e) (w 0x174e2df85d284f3 0x305248bc6351645 0x14b41e14b238392 0x243e2d7890e8787)) (q (w 0x16162c286370b11 0x1f6a1e1c46b0785 0x1eda235c8ab0102 0x2d222c4c8ab00ea) (w 0x32ba5a4c19301be 0x1a043428b8b0c7e 0x31c6081834d182b 0x17f45f0c01917c1)))) (q (q (q (w 0x8b411484030c62 0x10e40fe85e5077e 0x95c25b8245007e 0x18fc335866903be) (w 0x28e45c586850b92 0x60a0fec103069a 0x8b6342822994e2 0xff2201c4390d09)) (q (w 0x43c2604a7188ce 0x124c2734c9f878e 0x27640a04ca78aae 0xa6442e8b7c93b3) (w 0xc1416d485d8326 0x2df61338578860b 0x1e92656c3c70aed 0x46c0a14cb1942a))) (q (q (w 0x2e7e4c28b9e997b 0x331e2ee834b0d09 0x2fca666c64d1319 0x100425b4bf3820a) (w 0xb7a66ecbf319a3 0x148c4b84cdf823a 0x14844254ce18a52 0x2622670cce11082)) (q (w 0x167c4a24ce38ca6 0x2682672c919130e 0x19344b94ce78c9a 0x30ce08f8c3299d3) (w 0x25f2675cce912f5 0x194c4d84ced8c96 0x33c6325896e99df 0x1f263e481bb1015))))) (q (q (q (q (w 0x1f240d481af0f8d 0x6be24685568353 0x185430d824d0ba5 0x1f265008ac68ba7) (w 0x2f0a148c1bf0521 0x5ec0be828304b2 0x1a2212cc19d04de 0x14b4518426f8a56)) (q (w 0x3a141c1930a56 0x12da405c48f090e 0x6ac0a24a018c86 0x1534214854a9787) (w 0x2bde0c98af699e7 0x1a8234ec1930d39 0x64c35546a18326 0x1a8e0c986a28d57))) (q (q (w 0x1be2354c1930d51 0x64c37d46f98326 0x1bd60c986f48df7 0x1b02353c1930d4d) (w 0x64c11a46c18326 0x48e0c98122846b 0x28c25dec1931779 0x64c1974a318326)) (q (w 0x2e160c98b84865f 0x2e62003c193000d 0x64c5954b998326 0x30460c98c109657) (w 0x28c20c9c19318c1 0xd841ec4c6188d2 0x201426c896c87b3 0xd84294868c99eb)))) (q (q (q (w 0x1aa4376820899ef 0x237c2c888e099f3 0x33f637e876499f7 0x32e44b24c939926) (w 0x62265cc93912c6 0x160a0c4c0c10186 0x33fe2ac82150b56 0x2622680c6571361)) (q (w 0x2ee43e14d038cb6 0x6c41b08cf71a0b 0x95c127862c99ef 0x1ac34e86b69a0f) (w 0x342623b861a8d6f 0x6400780150f39 0x1aac207479d92ee 0x34361be8a1e9a17))) (q (q (w 0x1fea687c64f0fe9 0x77416d4d118c9a 0x344e10185f306ce 0x6060c0818d0305) (w 0x60a0c6c6410cf9 0x2a6a68ac25d04b6 0x345e2c28a9b83c2 0x144637987630a21)) (q (w 0x6ac3b1c11513b1 0x8dc11e83509a33 0x34761f185869a37 0x1d2268fc65f042e) (w 0x17da690c51f0a32 0x8542c54d2384ce 0x349e32889a09a4b 0x33fa694c64f1341))))))))) (q (q (q (q (q (q (q (q (w 0x14c1f24d2b8cc2 0x28763308a1c9a5b 0x231a697c3e3192d 0x170c65f4d318ca2) (w 0xd0433f4cbf8b8e 0x192c32889a5118e 0x69a33fc5c30b92 0xf1c1fb4d338da6)) (q (w 0x127c33186489a6b 0x34de15d85c70b92 0x2b0269cc11b0d69 0x19842c582e70782) (w 0x34ee01e83bc9583 0x255c65f864d173d 0x108420e84170c9e 0x15944928562882f))) (q (q (w 0x108608e84be883b 0x2fda492c3c10979 0x130a5cfc1c30236 0x1c8a5fbc52118f6) (w 0x159263dc38316c6 0x90c11f898503d6 0x28720f5c5c70b86 0xb6a121c5c70b8a)) (q (w 0x32fe3d78a1d8e3a 0x194432681eb118d 0x17143308d249a7b 0xd744d445c58b8e) (w 0xc6419086fa8b8f 0xc741938a309a7f 0xd4c08482e69a83 0x35160e183829a87)))) (q (q (q (w 0x193c4638d3712ad 0x35264728d478ca2 0x8826a5c0890169 0xf9a028c051044e) (w 0x4f4261405d80ba 0x89e23b83c70b2e 0x46c1ae887d0d1d 0x271c6334d4d8a42)) (q (w 0x35463be8cac9a9f 0x14845fb857514e5 0x2fde08d835d1a9a 0xb2a504c4771411) (w 0x1d6c4db4d5383ce 0x355629088590f7a 0x173e2e785cd1461 0x288a6abcac50709))) (q (q (w 0x35661ae811b10fa 0x29961e38a65158d 0x2caa6adc05707cd 0x17c43444d5d80ce) (w 0xac5cc4d5f8a4a 0xb0c0938aea9ac3 0x10ac2a74aeb8946 0x34c26b1c46f07fe)) (q (w 0x26142da81eb83d6 0x1a8438149859342 0x359614c806700c6 0x229c4ce8ce71309) (w 0x26761ab868a930b 0x1a0a673c6fb165d 0x6dc4808825068e 0x20962e185c90386))))) (q (q (q (q (w 0x359e08781190d55 0x12f44c883c10b89 0x229c6b4c985158e 0x199c3d289e3138e) (w 0x35ae1ae88e51342 0x16342ca82431321 0xd744728d6b0487 0x26a445389851342)) (q (w 0x240434a867e9ad7 0x26842e38d488cff 0x261412189a09a93 0x24cc69e4243914e) (w 0x278c4e38d689267 0x24cc3d28b8711ca 0x26a44d08801114e 0x26944d0867f1ad6))) (q (q (w 0x2d8e5b187a49a7b 0x35244d088a71266 0x34f44b4867f1352 0x192c4d289771342) (w 0x16c420b467f9342 0x130c23b813c882f 0x171420b83c11286 0x1d043d289c7114e)) (q (w 0x90c33387ad0eee 0x26144d0867f1002 0x105c5638990882f 0x90c33387a513c6) (w 0x1852121c9a1130a 0x25a220bc61b049a 0x26a44d082431a8e 0x268457e86668487)))) (q (q (q (w 0x7aa2e2c8010236 0x7ae453858d0b36 0x2b1a2cdc9a1130a 0x26463d2893393c6) (w 0x135c4a14afd8cce 0x255c412854d08ee 0x1eb44b487771a52 0x23942cd86670b8a)) (q (w 0x268433f89850486 0xe02121c9a51002 0x2d8c333459b9376 0x268432582428b8b) (w 0x19fe2868abe8487 0x229c69382eb118d 0x26a46628900918f 0x231c47289f50d2a))) (q (q (w 0x268433387af0e3a 0x231e4bb89a51002 0x255a4a1c28f0df1 0x231c4b48d2909aa) (w 0x14844d448c792ee 0x46c02382de92ef 0x231c4bb82429353 0x17242e3859a8487)) (q (w 0x166e40088250b86 0x166c48083310d05 0x90c4b48d3711ca 0x1cac2e1823f0b92) (w 0x255c4d086670f5e 0x34c446389a51a52 0x26144d081eb1342 0x155c24a84e683d7)))))) (q (q (q (q (q (w 0x90e36086e8847f 0x7aa198c4290c39 0x8220f5c9a10c96 0xd5c37c42438486) (w 0xbdc0f5459b86be 0x17ac65641eb914e 0x171e1ab82828b87 0x34c22e4c6951951)) (q (w 0x60a0f5c9a103d6 0x111c51848018072 0x9a41388578904b 0x229e46a86668af3) (w 0x186a463c1ff0461 0x166a227c44f088a 0x1a4451c48d5864a 0x12f4225868891cb))) (q (q (w 0x1bf43b285128897 0x117c04f83e88a27 0x12f21f4c4090176 0xd044eb46fd98ee) (w 0x240630a899a8ecb 0xb824abc14f0331 0x7e439049698aea 0xcb411a871e92ef)) (q (w 0xc840f482ca846b 0x17542d9863283d3 0x1c7e68687e8865b 0x17a4c2c21f0b0d) (w 0xd1c46849a1813e 0x16cc2b549a59026 0x2dfc48349d78baa 0x27d60f588b310b6)))) (q (q (q (w 0x28bc18b8d531641 0x10bc1984abf8baa 0xcc622784ef0a26 0x5a2063c11d018d) (w 0x18f42b14087810e 0x2dfe2d3856296c7 0xe0263bc11d05b9 0x2dfa0b1c16702c6)) (q (w 0x27a44648b7f8ab2 0x912662c8c11186 0x7ac4f7424583d6 0x29fe0f58a7e93df) (w 0xcca550c1eb1541 0x7ac19e433383d6 0x2c6e0f58b1a867b 0x3a53ac1eb14e9))) (q (q (w 0x7ac51d400f83d6 0xab60f582ac9477 0x6200ac1eb0029 0x7ac5c4401983d6) (w 0x2f560f58bd49713 0xaba5f1c1eb17c5 0x7ac15342af83d6 0x243e0f5890e854f)) (q (w 0x202a58cc1eb1631 0x7ac12c480b83d6 0x2f860f58be084b3 0x2a6a686c1eb1a2d) (w 0x3c00d41eb83d6 0x345e1ac86f89537 0x1de2693cd150bc9 0x1e22694c00f0032))))) (q (q (q (q (w 0x34c60078019002a 0x2a6a69bc3c10981 0x159254dc019002a 0x16d469ec1ef0bb2) (w 0x7bc2ec856a9a8f 0x643904d498b6a 0x10b430a4d53801e 0x1060448040885b)) (q (w 0x1be26b4c5ab1911 0x15aa6b5c3190642 0x203a6b6c5b50baa 0xc744534a3d947a) (w 0x35c60f98d689adf 0x9126b9c0a30165 0x69a6bac29f0556 0x53c1224d77822a))) (q (q (w 0x60c0be808d1af3 0xdd41224d7b94fe 0x1c7c3f64d7d86ee 0x2244176888e8e3f) (w 0x83c054805e9aff 0x360e68a86829b03 0x9626c2c2530d09 0x119c1ff4259829a)) (q (w 0x354e00a8d529b0f 0x912694c0151a51 0x822581ca7f1606 0x9a666f8c7704d2) (w 0x36263c485b110c1 0x18aa092c12504b1 0x232446089e90b6a 0x37407386aa84b3)))) (q (q (q (w 0xe846c4874a81bb 0x49600b81249b13 0x33fa644c1f31911 0x33fe3308a071546) (w 0x362e29985371535 0x155a6c6c6210b09 0x9126c7c691090a 0x185a352cd7d0d4a)) (q (w 0x29fc6c146178bde 0x191417383771afa 0xddc6424d838c7a 0x321643085831546) (w 0x30d42da85d516c5 0x201c40187fb1b23 0x365621483f69b27 0x1eda6cbc2af0725))) (q (q (w 0x161a6ccc12d024e 0x2a8c2c1487390e6 0x20a407188049b37 0x36760f78ab281c7) (w 0x367e32782eb1195 0x1eca6d0c5fb0b05 0x1d726d1c487091e 0x714431475d8f36)) (q (w 0x11462288c6a90c7 0x2f66334853717b1 0x329a6d2c5370f65 0xd34472869117b2) (w 0x363a472c1cd1362 0x38c5df4bd98a6e 0x329e4028317069a 0x1f6a6d3c1c10fb5))))))) (q (q (q (q (q (q (w 0x1bc5ac4da98176 0x36ae3488c3496b3 0x36b62ea85b50ac9 0x6826d7c5e10489) (w 0x47c580427784ee 0x6d41ae8bbe9603 0xd34482882901c6 0x36c640283170682)) (q (w 0x1e826d9c84d0ac9 0x17a42c14db58e56 0x35562f58d549b6f 0x1a2c03385ef19f1) (w 0x159401e884c9b73 0xaa45ac484d8ace 0x11b41e689fc96b3 0x3cc40943cd8a3e))) (q (q (w 0x240ff49fd8ef2 0x36d66da838283ff 0x36ee40883471165 0xb543208d270d05) (w 0x1edc0f880911a4f 0x60c0be8043029a 0x2460e680d701ba 0x193c06ec6591311)) (q (w 0x36f60a887b283e3 0x1a414a8aab0289 0x12e41f584e69557 0xd744d94dbf895a) (w 0x60c14e89c49b83 0x16240e6820f0462 0x9141d988470f6e 0x26cc559856713ce)))) (q (q (q (w 0xb5432282bd057e 0x221406b80e3069a 0x2d9a6e1c5b703e6 0x12543d98635145a) (w 0x1f6c54185590b02 0xa542f483c1132a 0x185463589d50516 0x1e6c54287c30662)) (q (w 0xb7438c871b0e3a 0x144c212842f0852 0x26cc4f3852d108e 0x5841a688391356) (w 0x193c4bd89b10236 0xcc627785170b6e 0x26ac38cc28f0705 0xc9441c87290df6))) (q (q (w 0x112420786d30636 0x143c0a08bbf194e 0xcc441481b5157a 0x370c402811b09de) (w 0x26c44bd8dbf128e 0x320425f43318c9e 0x32244ca450f8236 0x1f0c25889d50746)) (q (w 0xb7438a871d141e 0xd3441c89ab1366 0x6d44e747158236 0x143c19887151052) (w 0x26c4402811b1b86 0x36fc4a385b712f6 0xcc63278dc10c9e 0x19541988bdd1365))))) (q (q (q (q (w 0x23a4402811b03e2 0x367c06582f3120a 0x5120f8c64f1442 0x6fc5554331978e) (w 0x193c0f888ca8a1f 0x279e6a786ca83e3 0x3682510c5591b59 0x18f4335824503d6)) (q (w 0x2aae6408c66945b 0x185a0f8c65d03e1 0x18c0a14617851e 0x2f1e2f48584957b) (w 0x3206233828b0c39 0x16dc0fa83b30ad5 0x329e1e48d0a9913 0x31a2628c52318a1))) (q (q (w 0x1fbc0c14c69878e 0x70423e854e8fdf 0x353e24287b29a17 0x6fc03482951aad) (w 0x367e1bb82e69aaf 0x502562cac50701 0x5440bd4dc58356 0x2f1e1e08bc69b8f)) (q (w 0x37260e282950705 0x91230ec79b0c39 0x37226e5c2a9053a 0x373623e81c51416) (w 0x23a26e7c6a90b35 0x288c2f489951a56 0x8b26e8c26f158e 0xf942c54dd394fe)))) (q (q (q (w 0x345e1aa8d169bab 0x2f646d5848d179d 0x36ac31e8dac9baf 0x18cc3358d749bb3) (w 0x16d42ea8dd71b56 0xc5c0c14dd7910a 0x377614d8a3a9bb7 0x9126efc52f1a31)) (q (w 0xb9c32282c11b42 0x2f826f0c6611afa 0x36443348485091a 0x37666d58dd9112e) (w 0x177c1d78b630cf9 0x378e29089b296c7 0xfa26f2c47907f9 0x29fc5ea43e98102))) (q (q (w 0x4546e24bd590ce 0x77c6d688809b8b 0x1ac635884be9bcf 0x160410083c11569) (w 0x27bc1c94ab58b06 0x37ae18b82ca9bd3 0x322a57fcaff0489 0x94c0fd40818102)) (q (w 0x37be05482449bdb 0x37c64c4859d1355 0x37ce1d981f90acd 0x18ca306c60d0d11) (w 0xabc1d78be10902 0x18f42b285630cd2 0x12062ea8b0917b6 0x35a2510c1f31441)))))) (q (q (q (q (q (w 0x232a584c3b303ea 0x35544bd4df58cba 0x366e6cd85869bef 0x37e646582f31155) (w 0x86c57f4dfb8cba 0x2d9a57fc66105ce 0x53404787b30906 0x37f60be818302a2)) (q (w 0xcb2240c5b30901 0x27bc6cb432d8926 0x3c00a874a9bff 0x37741c94e018032) (w 0x380e17488909bbb 0xaba6fdc64f1bf5 0xebc53d4e0597b6 0x381e2ed863294f7))) (q (q (w 0x9140f585ff0b05 0x18d4334866b169a 0xa7c3164e0990b6 0x37ec32789049c17) (w 0x38362fc8b509bf7 0x91257fcd7d15fd 0x2ecc3428e0f8bba 0x3846340863d0cd6)) (q (w 0xf92561c2a51585 0x2f642c28de1025a 0x384e53f81cd0436 0x18aa651c5f91945) (w 0x385e6d08e1584ea 0x385264acc950489 0x6d440f4e158502 0x107412785649c33)))) (q (q (q (w 0x386e3348682849f 0x288a70ec201178d 0x2ecc1224e1f93c6 0x384a710c63d0cd6) (w 0x384e53f834f0bf6 0x315a711cd7d0341 0x9845184c578b4e 0x36be3358dae9c4b)) (q (w 0x1a0c2f08d7d1929 0x389e2ef867c992b 0x1a12714c435116d 0x36be53f86811b5e) (w 0x367a714ce290cf9 0x87c1f24d9f8436 0x38ae30285830b02 0x36162f08d851565))) (q (q (w 0x186a716c80b1831 0xa3c6b54e2f8d0e 0x122c047843e9c63 0x2aa2719c5df075e) (w 0x19846cf40f981f2 0x34c27b84aa9553 0x34e1608923062a 0x2ac05482871ba9)) (q (w 0x12ae01c8b3c862b 0x3272028c27500a1 0x7946f344f78d22 0xcb6348832c967b) (w 0x328a5d9c6611765 0x19c466245ad8b5a 0x173e2df85ce993b 0x2df213fc27f0629))))) (q (q (q (q (w 0x1413443158406 0x9a631e8e08800b 0x360a5bec1c91bf9 0x16bc5ea4ca38c6e) (w 0x7f663881fc97ab 0x2d62638c5931959 0x3c40924b598392 0x49653f8c9481e3)) (q (w 0x274a64ac1e51945 0x19ac7074ca3939a 0x29fc656c6810d0a 0x19ac6ce8244998b) (w 0x29da092c1250c7a 0x10226c1c7bd0eb6 0x7cc6d64d9f87aa 0x6fc03481469bab))) (q (q (w 0x8543308c849bcf 0x18d432082e6990b 0x36962998da49bfb 0x6840ce80ab1b79) (w 0x37f434185df1b4a 0x734092820d06ee 0x221418b83231052 0x36f631e86828157)) (q (w 0x23a445582eb1be9 0x239633888e49c13 0x6ac0da88471052 0x2c543524e0f900a) (w 0x35644d946a59afa 0x2c567048dfb100a 0x12b425c8e0f1945 0x2f744bd835d1bea)))) (q (q (q (w 0x37ec40289b30236 0xd746514d599c12 0x1d7430c4ca38236 0x16141e785e918d6) (w 0x1edc14582250086 0xaf416a80f316ce 0x21dc200872d048a 0x15645848d710f0e)) (q (w 0xfac44289950b4a 0x8964c481f30b6e 0xf3e08d88790f41 0xa2c5be80f316cd) (w 0x8942f583cf0c32 0x322c2898429085e 0x1f6c2358715092a 0x6940da81bf1052))) (q (q (w 0x22ac0f885b71946 0x26246ac89ab1b62 0x2c54296852b0cb2 0x377c5ee884712f6) (w 0x267c33888050236 0x38241ae8df51256 0x37d450189b31bf6 0x18a42fd8a74844b)) (q (w 0x7e41de848d0806 0x169c2ac8c570ac6 0x36fa1e7c5d50d22 0x8944a38df51406) (w 0x100e0da8140844b 0x1f7a24ac6b50d95 0x3722289c1bd0386 0x18a60e2847d1432)))))))) (q (q (q (q (q (q (q (w 0x289238ac4870aad 0x9dc186472d8bde 0x7346d2855684ef 0x1d7624387b2861b) (w 0x303a3c3c9a90289 0x1e861ae85f317d2 0x26ca040c4970101 0x201447488799906)) (q (w 0x22ac6fd8a0305d6 0x1bea50ccdf512f6 0x161a58ac293051e 0x1ecc69383d30446) (w 0x265421286350c7a 0x8a42c7840f0d06 0x24ac6e189890122 0x14ac29681f10b1a))) (q (q (w 0xd74402811b13ca 0x12e425688e51356 0x35c0e6817d02a2 0x267c6fd8aef108e) (w 0xd344d982eb11d2 0x37d450180e31432 0x280c27382251156 0x2466fa84ad0972)) (q (w 0x7c644c859f1141 0x1a3a112cc531131 0x148453b8cbf1c3a 0xf4e3d289e3138e) (w 0x242472c9250b0d 0xd741e940918c9e 0x280e31a8da087a7 0x315a50cc35d1121)))) (q (q (q (w 0x13ea493c559124e 0x16444614b7d82b2 0x303e3288be99182 0x1a3a513ca2712e9) (w 0x19142f482e706a6 0xf0408485870b0a 0x271c4f18a77097e 0x243a629c5210cc2)) (q (w 0x1a443048b3d0baa 0x32fe1368cf8921f 0x1ff2693cb7b0281 0x9126acc7fb0b22) (w 0x24fa59fca75167e 0x26026d8c59f0b22 0x36c66d8893d0b32 0x230a6dfc63d0d01))) (q (q (w 0x370e32888c90b2a 0x25164a28595127d 0x14841f983f51425 0x29dc1f7854c9427) (w 0x1b2c36a89c70ef6 0x37262908a13028e 0xc842cd872d0df1 0x1cdc37e472d8632)) (q (w 0x1cb6718872c8dfb 0x1bf637e8119097d 0x4b46fac1270035 0x382629088ce9bf7) (w 0x18c2707c9bd0281 0xa8451d4e1d8bf6 0x137c4bd4e358726 0x2e465c881469c6f))))) (q (q (q (q (w 0x22e271ccc4d1155 0x24d464e88bb0762 0x1d8a71dc64d0ca2 0xfc453b47638a46) (w 0x38fe10d82449c7b 0xe0a305c60b0d11 0x166c718c3811c62 0x22408081829c83)) (q (w 0x14dc05281a09c87 0x15642d48a5a9c8b 0x68422a80ba9c8f 0xed42b44e49814a) (w 0x31f44d94e4b8bbe 0x12f43af89b29c9b 0x281c69583c10bd2 0x29423afcde31312))) (q (q (w 0x196c3af4e4f8a42 0x23a4465897b1c72 0x37842498a4c8ebf 0x12145e74493842a) (w 0xaac526867d09ee 0x19847088de104b6 0x2a8a5e7c885042a 0x19042c188611552)) (q (w 0x85433086811b7e 0x392c6d28c849ca3 0x196c0f389890ab2 0x211c084895b0596) (w 0x373a729c091022a 0xe141c080670526 0x1c2c3698725028e 0x123c45b4dcf8e1e)))) (q (q (q (w 0x32142ab863d0ab2 0x373c7294e5583a6 0x464087892b133e 0x355c3ed81d31366) (w 0x373e08a88471356 0x29fc047829d17f5 0x373c5fdc1b51052 0x74c72a8da5091e)) (q (w 0x394418b8d570fb6 0x137c4a38bcf1356 0x232c482895b110a 0x24408a88470212) (w 0x394e2d58d02979f 0x340a5e7c8cb179e 0x384426f8e131bb2 0x256c44286610972))) (q (q (w 0x276272bc0911196 0x145c6d2848f17f6 0x355c3ed81d31caa 0x26ac4428e51062e) (w 0x854330888697f7 0x276430b85c6910f 0x1c2c3cd81e9177e 0x267c0a086cd0da2)) (q (w 0x6d441441e99256 0x12dc0f481010b8f 0x172c21283b70b3a 0x19f445b8989062e) (w 0x18f432185591b7e 0x2fec0968d99110e 0x395c4d584df128e 0x241446584b91366)))))) (q (q (q (q (q (w 0x7a65e7809112b6 0xc5c1ecc3d91365 0x2f3e44286611c22 0x1b2c4f189df1365) (w 0x11c430a4bfb9b8a 0xa0c3cd85cf1cab 0xa4c295852d0d0e 0x2764368835f06ae)) (q (w 0x267c0a08bbf0ed6 0x1dc05942839256 0x211c72981e88ed7 0x7a6465890517f6) (w 0x2fee04884df12b5 0x240808c95110d 0x18743684e57842a 0x1f6c6f3829508f6))) (q (q (w 0x26ec57f85cb16b2 0x20a4442863d0c8a 0x8dc463461d8646 0x2c2c1f08aa31216) (w 0x1edc30e858310c2 0x734576859d1cae 0xc8c05588291312 0x26ac46582150cc2)) (q (w 0x322c71540ab928e 0xb9c72285530c8a 0x2d640378d7d0d4a 0x19845768e570f6e) (w 0x74c3488885042a 0x20a40da8dce8c3b 0x2ac6ab87db0c3a 0x26ac4ad84b90212)))) (q (q (q (w 0x232c3488bfb128e 0x8a44dd48c78122 0x221c080863d0ab2 0x20a40968d99039a) (w 0x2ae46583230156 0x145c17386451909 0x6d45df89d906a6 0x198425c861d1052)) (q (w 0x1f6c0e9895b042a 0x251c34889ab1aae 0xf942c2490b8122 0x15542088c8b0c0a) (w 0x18f42ac86830bca 0x36644438c6f00ee 0x1f6c0e9890b025a 0x251c46380ab1aae))) (q (q (w 0x256c10a84b917f6 0x2ae04886911356 0x187468d8cff1a05 0x251c6ab87db0972) (w 0x1a444d5895b09be 0x241405583171196 0x29fc2e3461d8122 0x15542ce8c8b0506)) (q (w 0x221c03b85591312 0x1874084812d1b32 0x251c6ab87db03a6 0x12e4055831709be) (w 0x26cc482895b110a 0x2ae04886911356 0x60c341803916b5 0xa0e0e681010452))))) (q (q (q (q (w 0x2ae4658e530155 0x26cc0558ddf108d 0x1d7c474890503d2 0xbbc47440ab9c72) (w 0x22ea055ce390156 0x314c3b741e98ca2 0x100c6a183808b8f 0x1944459461d836a)) (q (w 0x51c1458c0c8ebf 0x193446048c7870a 0x29347108c351217 0x14842e3854d08ce) (w 0x214c45f88cf0386 0x1d7c10a86610ca2 0x4241e084c493b3 0x14846df8e5110c2))) (q (q (w 0x70c3b18833119e 0x184c6298ad08ec7 0x171c290854d0cce 0x2b46149859a8c27) (w 0x271c1c283810dfa 0x184c3d787a50e56 0x14842e3854d08ee 0x233c309c1c30ada)) (q (w 0x22fc4648763062e 0x276410a8651118a 0x372471d47638ebe 0x1e924ecc0910cce) (w 0x233c0e189d918a6 0x15b43048651117e 0x7d456b49d9842a 0x6c4608aed8ab2)))) (q (q (q (w 0x49e09681270c9a 0x2ac3b189d90d35 0x1d8e055875f1c72 0x27661d0839d10c1) (w 0x29346f384990f99 0x8542498de11172 0x2042249c69110a6 0x42426f84031c26)) (q (w 0x19843488e110926 0x5c425b449390a6 0xa1c19e81990872 0x191c4e8818d10c2) (w 0x29fc6be8aa90c8a 0x5c610a81cd069e 0x231c16082530489 0x204468d81b50c3a))) (q (q (w 0x1984728831702e2 0x32120c6c853042a 0x74c645818d0aa6 0x379c3d787cd0e56) (w 0x137c45c8d2d166a 0x124c09388c919fe 0x34ac503845d0ab2 0x63626f88b8824f)) (q (w 0x37844648253966a 0x271c3d684c10212 0xf0409386cb0da6 0x24d42ac8a071b3a) (w 0x22ec42982150972 0x281a093c0910ca2 0x1b2c46089c71a6e 0x20cc08a8dc50c9a))))))) (q (q (q (q (q (q (w 0x3872093c651024e 0x1a4466282b70932 0x2ac093875e850f 0x9ca093c7631c72) (w 0xe0a139c28f0bde 0xd4c18d83251286 0x6d439582e70c3a 0xcf636a84030212)) (q (w 0x124e18d83250df1 0x154e1c08ad10709 0x17341d284710861 0x103c2e68e548863) (w 0xcac37c45cd84de 0x16ac49a431f863e 0xbbc0558e39024e 0x8cc6b541279c72))) (q (q (w 0x1aa4119ce410aa6 0x1d8e32888b08657 0x2682055c0ab024e 0x19443f4412780de) (w 0x2ac40280ab1287 0x31dc6dc8cbc8157 0x1b544f183c905c2 0x1ebc3d28cb30e3a)) (q (w 0x46c16b80cb166a 0x204414387cc85c3 0x16bc42984031bce 0x2e1c3658c75117e) (w 0x22cc1ae82e11192 0xa1e08d856d0ca2 0xa1c526c651119d 0x31d426f88be850f)))) (q (q (q (w 0x22e41ae8b870d96 0x46c32888bb1166 0x2ac0488287149a 0x2c0048134850f) (w 0x123c6c580970342 0x2c6c0518c8b0166 0x214c71a8347068a 0x12fa09ac6950566)) (q (w 0xd4c09a88bf1c12 0x69441987cd170e 0x504619806100d2 0x1e9436a89c7197a) (w 0x46c16b84b90f5e 0x4d60558651050e 0x17ec5f08b1b1791 0x1a4c15a82590bf2))) (q (q (w 0x23242ac8dad076a 0x193459a8935193a 0x966429856d0ce2 0x22ec12c8135119d) (w 0x4d614380910ca2 0x21fc143c0f50035 0x2ad42c2863907b6 0x1a240db85e91022)) (q (w 0x80436a87c10282 0x12fc3588761150a 0x2c2426f88bf1c12 0x22ec08d89350ab2) (w 0x194445c85b10122 0x194446781350156 0x3d43894135989a 0x2c0c07a87b68e27))))) (q (q (q (q (w 0x2bb42c28211042e 0x17a41e085591b3a 0x196c34584c11312 0x20a44238885034a) (w 0x1c7454287c31ca6 0x3714201835d0e36 0x46c0a081351976 0x256c09a89050156)) (q (w 0x2412568c091026a 0x2b4436589c91976 0x2b4609a80ab0236 0xbea57fc11b0eb1) (w 0x9241c24bc985ae 0x26ca124c3210596 0x251a568c13515a2 0x148457f4be189be))) (q (q (w 0x178c3ae80bc97f7 0x1a044f7866904ba 0x221434a8e350d0a 0x26242d582308ebb) (w 0xb2c0f5865b03ce 0x303618b8345066a 0x14bc38e87c30d19 0x1d741a9884716e6)) (q (w 0x1d7644286951c6a 0x33e40cf8149018d 0xb7c28b89ef0146 0x35dc4e48aff108e) (w 0x20a413087090e1e 0xd1c1a28b1b181a 0x22143ed82b30eba 0x18416b80cb0ada)))) (q (q (q (w 0x46c0a081a50286 0x50c031806700d2 0x55c0cf40c78236 0x145c2ac8a7d0032) (w 0x1edc25f89890bfe 0x1bc03b865b0512 0x3034051822f0456 0x22141598e351636)) (q (w 0x115c24e475d8d2a 0x156453e85570b0a 0x262428b83c11bae 0x196c0d989dd0982) (w 0x3034414822f0456 0x1f6c6ee83470716 0x80442389f30eba 0x2dcc16f8c3306a6))) (q (q (w 0x1b2c38589c9138e 0x46c1f580c70d9a 0x1a54442854106fa 0x31e048895b17c2) (w 0x11541448d79033d 0x1cd4382422b88ae 0x98412582970b4a 0x181430c86150596)) (q (w 0x1c243cb81e70bd2 0x2fec11885850ab6 0x16c41ed85cb0bca 0x5424d8e1b07d6) (w 0x119c34989ab0456 0x2cc05d8ddd011e 0x85c5ac809f13de 0x390c38982b30f6e)))))) (q (q (q (q (q (w 0x20a43ed8847068e 0x6940db81c1035a 0x15b40a1814100c2 0x256c442837d0236) (w 0x8ae063897b0122 0x25ec1158bfb0d95 0x4d456889b3018e 0x2ae09a88cb0156)) (q (w 0x2ae05581351155 0x2012063ccc11011 0x2ac09ac7e90ca2 0x127440583be8157) (w 0x204a115c43308a6 0x78410a8211198a 0x8c4696858485bf 0x155c6c786250c42))) (q (q (w 0x35d427b438b8b5e 0x17e41f28be30026 0x19a42c18587096e 0x18d431e863f0cd6) (w 0x115c2c544c18b5e 0x10cc11581eb17c6 0x8ae1168557069e 0x363c1c581ff07c9)) (q (w 0x7fe2d785571b1a 0x18fc334822b096d 0x8b4714833b0c7a 0x19840e6822b8aae) (w 0x137c46b8819107a 0x169600a83e48717 0x17964098d1b19fd 0x16ac5768d9902e1)))) (q (q (q (w 0x18864748847110a 0x281c443805b1909 0x1852312c5ab0ab2 0x194431047058b42) (w 0x160c22e85a48c43 0x12dc0f583b50b0e 0x18d431f866b0cd2 0x18922d2c5ab0ab2)) (q (w 0x235c40c883d039a 0x21821c5c38b09be 0x16c431e863f19a2 0x4b42008c388e6b) (w 0x17ec6f08a010c62 0x33141a78bb3053e 0x19842d78e1117aa 0x19444bd475d842a))) (q (q (w 0x19045e88ac09017 0xb0456049dd8c7a 0x10e41a886051402 0x22dc12d8d1b0822) (w 0x2b064ee86810cfa 0x271c4f18a8913b9 0x2a26328898893bb 0x179426f85a50d01)) (q (w 0x17962d585591b0a 0x1a02568c925140d 0x36141f585a50c42 0x2a242f285ab0ab2) (w 0x2ac06b80e10cb6 0x137c2d246218972 0x281c268817097a3 0x16ac46b8865107a))))) (q (q (q (q (w 0x3842f286210716 0x15646c28bd10d02 0x2a2426f84b90b56 0x5c605580d70cb6) (w 0x5411884a1195d 0x221c22e827b1616 0x19845038d2b19fe 0x23421c5c5ab0ab2)) (q (w 0x137c0b8838b190e 0x19f4713833b03d6 0x36142f28bd10d02 0x196c54485590b56) (w 0x2ac07080d70972 0xcee328882882e3 0x34a21c5c4df0981 0x7fc29984230eba))) (q (q (w 0x1a041a781cd17b2 0xe2e1c5867d0bb6 0x12e41c5865b1085 0x194464389048717) (w 0xcec48784df0716 0x38406b817105be 0x16c447241718156 0x22dc21c84e91402)) (q (w 0x202a16fc67d0972 0x74c64c417182e2 0x5400c839a8677 0xe2e1dd83b50846) (w 0x2f8c00c839f096d 0x13062118015001e 0x256a0b8c1711c71 0x2440b884d18ca2)))) (q (q (q (w 0x314c2d582de82e3 0x1504330821513ba 0x374a16fc9c70a42 0x211c6e881c91916) (w 0x11ac5428c870f82 0x11b44a386ff0dfa 0x8cc3ed846708ee 0x1dbc54c8cf30a9a)) (q (w 0x26ac16f81c30e46 0x24ac4428829120a 0x15b432888e9133e 0x85462942df8a42) (w 0x1d745e788468bcb 0x19444428829120a 0x16bc17d85e50e46 0x38406b84b905be))) (q (q (w 0x8b20b8c1710156 0x70c45342df8392 0x5c60b88c368c43 0x13422f2c5af0bc9) (w 0x21820b8c09102e2 0xff41d183c11402 0xe8c500486187fe 0x10c1e4888707f6)) (q (w 0x2184238840f0d56 0x4e419548618972 0xcae06d80e50232 0xffc1fe83a5194d) (w 0x1a0c1df8b5a874b 0xa0c11481830126 0x24e0e68a7f1606 0x42464a827f0341)))))))))) (q (q (q (q (q (w 0xe6425e427f828a 0x36640a88e2c8507 0x28c14e86a5033e 0xddc11b81cd110a) (w 0x1b5419581448733 0x1a41d287430e56 0xe643ed81bf08f6 0x18944c480930b3a)) (q (w 0x14bc2968847039a 0x39425c85170a56 0x26ac495899f01b6 0x20a444284df128e) (w 0x1892195c0d701c2 0x12e40e68d030aa2 0xe66070882909be 0xe9603183c91385))) (q (q (w 0xe943548c7f0465 0xe6442381150356 0x26ac26f89470656 0x23a44cf892b120a) (w 0x2ac06d80e50ca2 0xcae61b81710d36 0xcae195809109a1 0x5c419586911015)) (q (w 0x29fc30f86828657 0x190c6d085830733 0xe642c248e58c7e 0x13a439a840110ce) (w 0x221441488e5096e 0x12e433082150ca2 0x13a21ccc5af0a82 0x194447447358a82)))) (q (q (q (w 0x1a6c07080d70732 0x30dc04884d10a82 0x5c605581710656 0x1a0411685e117a1) (w 0xeb2116c5c903b2 0xbbc455432b8e5e 0x1944268c8e90733 0x10c4460417182e2)) (q (w 0x1d24312816702ca 0x2d2435181d30aa6 0x231403480630f9a 0x37c06c81b5116a) (w 0xfea0b2c8b91192 0x12ec6b388c11796 0x59443081450b56 0x35c25c85170a56))) (q (q (w 0x3640da88b5118a 0x1d0445c88c901be 0x2b042f18d7c82cb 0x277456888b70cfa) (w 0x271c4f183c302ca 0x1e943d6872b0daa 0x22e459a85a10f5e 0x214c06b821509be)) (q (w 0x22ec4598c871066 0x223c46488110122 0x5c446588b10156 0x223c6ec89348863) (w 0x10c60b888cb0862 0x73433086250455 0x63c3238aa88457 0x19f421c843d096e))))) (q (q (q (w 0x362c56889dd0126 0x1e944e3822b0a2e 0x85426f88b9166a 0x24445d88530972) (w 0x2ac06b888f1192 0x22cc64388331162 0x63e21881711196 0x63c115c75d0601)) (q (w 0x2ac06b84b90862 0x22c404888531176 0x5c44598c871066 0x2cd423b8c3c831f) (w 0x184c0b38a928863 0x223c10a85b10b8e 0x231446484311172 0x24d225dc1c30a42))) (q (w 0x1dbc2a68467112e 0x223c0e185210bca 0x22c405588110976 0x22cc0c788bf1196) (w 0x4bb82e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,11438305440071300866067),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(23,515044718053547161499015979150),(32,59243416400319521383055493),(40,126455716831369),(42,6494006103054195196039),(46,1035941177416278183),(64,72845197011121893276901521),(67,386605299501656585157741767432309592686596),(72,16979255381),(73,344405636788809799534060870540329389105300),(85,9335092931777203462164),(99,115458024020292490861404184),(101,1491011),(104,77380144848956864486310063),(105,5071174397523272421231499501068471),(110,15301804117),(113,702645112807268373),(120,8191075032089131950227),(124,6936696433977102311557),(126,689132665060360244),(145,212945636025492529259076435972),(146,5132024103119856498693960484774045),(147,59848063818106017361830023),(154,12080840728),(158,58492684702407144246499531251719020567),(159,2109568691251538281200733216997384),(170,75564874335441879278280851),(175,3468280650071825137689),(177,11806335077677747380245),(178,6511569127927615404885321386764296755665085688268538452937303368673715612442786209813),(184,5132021612429292727807363592396825),(192,8228094621026117386380),(196,86441664369572614550757395),(198,1013427026226905140),(199,348491185248201434047271323949635679469593),(201,56826646987983072070380302455355416580),(211,10330415389101976133654),(212,711654512695975969),(215,9445818456959444689056),(238,170982581846078),(244,116560313131092),(245,1040433780048076967),(248,1026930677478531177),(253,810742502202318980),(254,1153060607123431581),(255,1569464772939274851860905469524563342382452579405342752928),(259,108209708009455643145977862),(260,1324114368627269638),(261,1324114369164140550),(272,1035923583082487942),(274,1080973873006977129),(275,58492969210743569005132254251194064921),(276,72544293960492768682025108),(277,191585055290430655088332025771867673537056784818307220),(278,2854839791048769419145219665936634704892764308),(281,1000352270494138392211066626080),(282,307041168638452088749129302044),(287,633893310382786279245698236561),(289,32040297616812779986280454),(290,102266259734690),(292,96725429056282854917668884),(295,71335183677961894102442152),(297,113647329037973996518121524),(298,68916557090809215412502669),(300,62478847823513450470090309796366983220),(308,5132071145749814730407088525484096),(309,170427993677839),(311,1720444884026613847),(313,1039908020563749124113713905678),(315,549703412597462412191520178318),(316,557135889458790364289495687303),(319,943702223868275366355931574692655506319585406758263289838863357517832),(321,188022797295683),(323,64381941429492603098791988),(328,11806208974138261053457),(339,869296994543542434),(342,869296994543485073),(343,1085473625552068770),(355,837769598330101906),(364,19647332212727234408218646),(367,5192923328738667769889108981350545),(368,21103948884452861031427615557324840980),(386,1396149423549374502),(389,11806208975238779346969),(390,77379554427030319830114424),(392,1108009767241474203),(393,2555846082063747991168796903096350),(394,13208337187765825708079),(399,14905446626656480772125),(405,14315123807345938309124),(406,9335137994716411928752),(407,307041168527758110209454997532),(408,257515709381282286892631638024),(409,869298643609600157),(413,9335137992517187002513),(414,4828661272664297138799899743424592383853142036),(434,1720444882952609823),(453,1031444175731146949),(458,11806353092076257116189),(459,548888),(460,12953510008),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(466,28412966823192977729568775),(469,99135754586070623149162501),(470,11953940565911115702276),(478,954875284611965060),(479,1026932878649892996),(481,15237582624165011775561),(486,34155954870289456265691158),(487,5132046386646723875508227581321378),(488,12027736550504854511622),(489,933476915841682148304714473527),(492,11806456674867552182297),(498,963883583378350214),(499,1035941177416278150),(500,315820256148460409418912161107197832716433),(513,10330469431197724491796),(514,8855486617253091852492),(519,15053020595190753755202),(521,923326993851793540),(523,13577312605488242360365),(524,932334193106534532),(526,71335183677961894102401192),(527,986377388634980484),(528,1540282755446136851),(529,119860593524899),(534,111225344864159681416372293),(536,4464621025928227135520),(539,4868332964281059952614886513688712),(549,14094852773211955454031),(550,15238046525165885333598),(551,13577312602189103489072),(552,31435871731111196889497625),(565,110510113488912),(575,2271892346101135253292025345753104),(576,633901773564567404400195633314),(585,14905446628856040898589),(586,154485075001366),(597,108313439338637),(605,348491185248119726377015586292066754674713),(608,68916815457829984342179988),(610,28412966809682178847457300),(616,12952993846),(634,140754468626620),(635,9335137996365679403184),(638,4685909893919564873760),(647,34154847921516098097430545),(648,2150173130585465956269840052797468),(649,702645111263600673),(654,12986944727639021322271),(659,12986944721041146249247),(664,1044961022799618212),(681,1000352270494138392211066683424),(700,1612345848116011055),(701,13208413748962578186278),(706,1071984270166769830),(708,905303798645293176),(717,14905541226988472623148),(722,42041926823505998099043773796110901396),(726,9076883578784056991945),(737,108203546837467972772749385),(738,572023680109625406),(742,37272551695187691657453164375678201947836954255426),(743,279807395833728110513388732462),(745,500916249433740747871160036878566971506754),(755,1135039063399170220),(763,13503521126143398363182),(768,131957436235982),(769,131957436235950),(770,131957436039342),(771,131407076245678),(773,14093884491596496093265),(774,14093884491596227657809),(777,21194349726482799244131405018734317929044195639321),(779,111225861386506744799698991),(782,435607957628579607644684088881842938388500),(784,36573843402994766265679897),(786,39881525677209560994782205536271335583),(788,4169401060404111065105),(823,138555311210682),(831,12987070831177568067609),(846,1751936540138848260),(847,11437553313091718209561),(848,1769950938648330244),(849,1787965337157812228),(850,4503148070054836992469201363058833),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,7748447747163028619411),(855,188574767759422),(856,423386197419933718),(857,3547445),(858,227052842434582),(859,21763099804354644795244548),(861,3318029),(863,3547409),(864,1769972931565568044),(866,3252501),(867,12987079838376621506589),(868,314466089898014497342797111321),(871,3449113),(873,3514649),(874,3547417),(875,3318043),(876,3350811),(878,3416349),(880,3514653),(881,3547421),(882,11806208974138932191257),(883,3547423),(885,3252519),(887,3350823),(888,128452426897000134244352014),(889,14352044320389790793794),(890,1783483730447679532),(891,14499618272979467206722),(892,1819512527466643500),(893,1842030525603495980),(894,1002834798742294250698641571865),(895,14942340130748496445506),(898,111225640025578960065265737),(899,11252991316006586122306),(901,3416373),(902,3449141),(904,257520848017045989605989679112),(905,7859159740101816459411),(906,9445746397715132317841),(907,3449143),(908,11806425149670294937632),(910,3547447),(911,83567179104280),(912,92368775725188),(917,3547457),(918,8194407950801318875095517702299680),(920,3252549),(921,3318085),(922,117661167190113),(923,3318087),(926,314470925933311835585707712529),(927,3481929),(928,3514697),(930,3318109),(931,1026900988382969956),(932,14610298737421724516418),(933,900800198816596040),(934,954843394345042004),(935,864771401797632064),(936,1134987379439861884),(937,80273342496894),(938,1139542110049312935),(939,2793793),(940,227055460081686),(941,3449175),(943,105565196853312),(945,100067638714422),(946,1139514621720789020),(947,1080944183911415920),(949,53198971783196262018416773),(950,963850593599782998),(954,279807698175895011507852148768),(955,3514721),(956,819735405523927094),(958,3383655),(959,3449191),(960,3481959),(963,767607452374289978878517755911),(964,1035908187637710950),(966,1396149973036507155),(968,981897982155882520),(973,3481969),(974,1008926177124515936),(976,4685936917165254303791),(977,572010484359241759),(979,3449209),(980,8892375604550803497161),(984,527422003268893459870018314374),(985,119860593524856),(987,80273342496888),(988,14130714927699797540944),(989,1396163717603188767),(991,233104988815454),(996,38387564200849228897583136),(1009,1400689310483095607),(1015,76171182140333495109787796),(1016,8560329705973257527462),(1024,7268863929742976516229),(1029,15033172021),(1035,1153045210403168337),(1042,2251609936497483573855380341899308),(1047,711649014467035166),(1052,1139543212245655740),(1053,4685909891720205828118),(1062,70126147164364328548991125),(1064,1139543210634780829),(1066,9076766473643772076103),(1068,1720444884026662999),(1070,2271773491464582780496249394085892),(1073,12986944727637813633041),(1077,9076798001593970114583),(1079,10330307299411780313096),(1081,609136625549358436973267959942),(1083,9335097462319832539309),(1084,4427655474687265660953),(1086,210560637919254),(1087,1031441426750709908),(1089,15053034108739421585474),(1091,574474002033391393988452622470),(1093,74357498236005667703144583),(1107,4464580475937247166496),(1123,435607957344591207245609466478702083907604),(1129,7932955736241568268438),(1130,122106193731489567728967709),(1143,981901280825409620),(1144,15302557817),(1152,111230030337156604477898832),(1157,125356406153268),(1158,8486403092793753395252),(1160,1080989263351193705),(1162,8855464076159304409142),(1163,115461677079162465094197310),(1164,1026930674324349033),(1166,8412670170691841892436),(1167,77380144848956864553558185),(1168,138553766936697),(1169,9224412492627606724791),(1170,188029843783767),(1171,596758434119240263244606505128),(1172,16913301625),(1174,1153060609002676412),(1176,125356406153316),(1177,1860056472676524126),(1178,15302295673),(1185,98966248038424),(1186,8855473093254163800136),(1195,57430876234641815261855886),(1204,93695846661227923003334678),(1211,8449424029661579591814),(1218,74357498236005667501957255),(1224,1697926886091186270),(1225,1080990362527146057),(1230,1720444884026400827),(1232,59847953106111429574983815),(1234,9334903781686459678748),(1236,11437373169105750794247),(1243,1540287703718486089),(1244,8855473083358559150134),(1245,139105000063037),(1246,2892057),(1247,1720444883153903647),(1248,8412616116501197168692),(1249,28412966809682178847457288),(1250,108313439240333),(1251,3383639),(1252,3383607),(1253,18740379517029239962648584),(1254,154485544902678),(1255,2287643980713353723924),(1256,1071984270166614182),(1257,10330568524683647590420),(1258,1720444884228038718),(1259,9335137994714801275044),(1260,574474000446768720772995268740),(1261,3468379716618840883208),(1263,1720444882482896927),(1264,4685896380920652816415),(1265,3383679),(1266,572008835561537558),(1267,1265568125979009046),(1268,8744567407048492089396),(1269,8744711522236567945300),(1270,10268180532),(1271,869299742987010207),(1272,65976335400984),(1273,725145517147291678),(1274,475422778704764485921533329460),(1275,99136086640974748803276808),(1276,10268639296),(1277,92369245175892),(1278,55012803184930330922893340),(1279,4685968444013859799072),(1280,124808865546388),(1281,75868987556423631027691686),(1282,84119082664008),(1283,1040457421293019305),(1284,15200626076827186176032),(1285,1445708813008764960),(1286,1720444884026351671),(1287,3416405),(1288,864775246732394560),(1289,38387269025916952812716041),(1290,227055460081734),(1291,74357498236005668642955430),(1292,819747499681521727),(1293,12986944728738130296861),(1294,238048428613670),(1295,12147228696),(1296,9335137995816191828137),(1297,1720444882952658999),(1298,38387453479834795660148768),(1299,8486529217774857560160),(1300,4685765758937796493344),(1301,1396185707835744294),(1302,5132071149981424160061994871103650),(1303,1153060609002873020),(1304,262470492037476332793191841836),(1305,7933005284632488460420),(1306,1153060609606557877),(1307,140754468945981),(1308,1153060609606459549),(1309,9445872479810987868322),(1310,756693258352181276),(1311,10268098612),(1312,99517077856310),(1313,8855464059666629992472),(1314,117112082432069),(1315,69218862391239811863486612),(1316,4464580475937112850464),(1317,1139532766213980314),(1318,12080627833),(1319,38387564200831634563792928),(1320,3579091739247999451158),(1321,1040445326731427912),(1322,4685765761687045324832),(1323,1008928926440472731),(1324,554661822473859659052858130574),(1325,8560320698775009566884),(1326,9076816018191838306482),(1327,2271904730338006202848682145497134),(1328,1396185707164459033),(1329,3137879),(1330,4685981958111276752969),(1331,11806488200064138477599),(1332,11806488217657465503775),(1333,3449161),(1334,257520848090832965900827885576),(1335,279805884528888644087987830792),(1336,12102005421855090458632),(1337,572008833883758630),(1338,1139514621721690274),(1339,1540300898059345990),(1340,9224371956382669463709),(1341,9335097462319832735945),(1342,9335097462319832735908),(1343,1139514621251829917),(1344,194072325898302),(1345,71939277553794800009076881),(1346,3514711),(1347,2810167),(1349,572008834085085222),(1350,5132058759699407531524040141357188),(1351,1589806406750928928),(1352,29319919527907518889558048),(1354,12987016787981905764384),(1355,4685909894469454970912),(1356,12987016787982039646225),(1357,981897982156111924),(1358,6936818032816711508108),(1359,99136086640987943144570948),(1360,851279847053607069),(1361,131957435981998),(1362,1481701871268823048),(1363,1860056469454905382),(1364,8523220018653901873302),(1365,3800421132488084480022),(1366,756683907134595081),(1367,1265564827779727392),(1368,29319845686869884097691656),(1369,9335097462319832473764),(1370,609138438975003871652071530518),(1371,864776896871931929),(1372,3579051193653321211912),(1373,72846488539946319787458735),(1374,10330505457795518857223),(1375,762648444787387580319506276372),(1377,72845455265533977341075592),(1378,19647332235236435579535368),(1379,1720444884228038750),(1380,19647332181193240051105812),(1381,6715326459403781218327),(1382,8744621485983115149468),(1383,10330505461644010881029),(1384,103371681004237779574177879),(1385,1080925489730412631),(1386,106389641590200916993515552),(1387,8560320698775009263749),(1388,19647258394216945212899336),(1389,62870636653085369849487502),(1390,1481701871268839432),(1391,72845455256526777146785932),(1392,67102504256071074493677710),(1393,693310805048222702762715193366),(1394,92365487071319),(1395,117659019255903),(1396,9224480046622218576019),(1397,959367336615452819),(1398,8560329707623531487365),(1399,69824827285535),(1400,8080520668986331078804),(1401,105565935476894),(1402,968374535333118072),(1403,314470321470415540720478142508),(1404,8781695141208258961583),(1405,4464580488032411901977),(1406,4686017992406525075550),(1407,1860038328989442073),(1408,572004985794387999),(1409,626450254497965287935378170004),(1410,138552693194873),(1411,16913170553),(1412,1040457421494231173),(1413,9076843046387410083975),(1414,99136086640974748669124625),(1415,8781690634858913120422),(1416,1067447680156934276),(1417,8892371100950437871782),(1418,15089945617330784911409),(1419,62871559003799854343397511),(1420,9335115446478148223133),(1421,1139516821281816738),(1422,9076870068535266418886),(1423,1130533264211607716),(1424,9445872506202756776100),(1425,4219216619733235869011128433573952),(1426,106389641527147772022104089),(1427,99136086640987943144554504),(1428,12987016787981436035104),(1429,14647012062339038109700),(1430,1720444883154198590),(1431,123314603042287727034376258),(1432,10330320812410021150725),(1433,1139531116677685405),(1434,206716307120201),(1435,7932901679850289528979),(1436,968373436358566035),(1437,869296994543140880),(1438,1139536611148849264),(1439,9445872475962495828130),(1440,67103315944335515105501319),(1441,14093884489946423025695),(1442,959366236768223379),(1443,1004420928095117432),(1444,14942159953224739758086),(1445,108207716049339255087751238),(1446,981897982156210240),(1447,62870636594536924620849285),(1448,119860593524862),(1449,62871559003799854209179781),(1450,13577871053491706593360),(1451,53199119357155448965939336),(1452,6383334645262242160775),(1453,138003005079700),(1454,111225344855152483168288847),(1455,131957436178606),(1456,154489907298366),(1457,9445872504003733594313),(1458,564565040962561218607280554141),(1459,515043811359123902082040602744),(1460,968361341193584760),(1461,210015244132399),(1462,1720444882952527919),(1463,106695636640247375703777288),(1464,58035376132517817715196052),(1465,1396163717401862169),(1466,1396146124343336982),(1467,886461786031288120993244373024),(1468,108211847831768195266109472),(1469,3088665),(1470,9224371956382669693087),(1471,1085497268072390852),(1472,980480551227314684194674253890),(1473,9482446177196128600118),(1474,168797668150216573936684183442075429158916),(1475,1860034479021023257),(1476,5132046386947922168615372374401169),(1477,9445872479811256221844),(1478,210015244607582),(1479,1720444882952659003),(1480,4464580457792821952520),(1481,118211795779732),(1482,14094897809208430420000),(1483,11806488233050628382752),(1484,207993875794555024665588318212),(1485,108312969494662),(1486,99135754568056224505602065),(1487,38386973832963681350451225),(1488,118211795386437),(1489,3088713),(1490,74357461157846294518218887),(1491,968391031027835037),(1492,74356870862035935812698271),(1493,1720444883154100286),(1494,72845418376549429549342860),(1495,8892371093253319286929),(1496,15053047628335000698926),(1497,8892375605650314944687),(1498,981902380337037398),(1499,702630269400129597),(1500,1950094376940568608),(1501,35727322797486039980923081407970091016),(1502,519972560299795235629690440237428496515116),(1503,19647332235236435579551764),(1504,1589840494832894014),(1505,10330469432297236119560),(1506,227053312335894),(1507,1044962118283944007),(1508,105565197107255),(1510,119860592836685),(1513,38385424085766964454301704),(1515,1400689309610598431),(1516,9335137992516180377759),(1517,9445872508951535780027),(1518,4685909891719199383574),(1519,12101951378659562012680),(1520,123709353295944),(1522,122408425186410819356295234),(1523,119688342092277903713206338),(1524,8486529193585601749044),(1525,8855446076609772716231),(1526,9076798001593969074199),(1527,29319919473846178935898120),(1528,2398355985748178763798),(1529,7859209291242790887558),(1530,1860056469454905366),(1531,38387195238940657437827097),(1532,7564011834922329342097),(1533,15237582615368918556697),(1534,72845455265533977341075596),(1535,53198639737299335484866695),(1536,7895918079571503816727),(1537,871608923411475773052359835680),(1538,10330505461644010897415),(1539,7859159751647963676829),(1540,1396151622303997977),(1541,1067478469435760772),(1543,1035953270701367401),(1544,421967749342159459622661945971799740268548),(1545,1612345848116158543),(1546,77380587539278989488464020),(1547,7084310912915574169664),(1548,7674638256168252850309),(1549,3088737),(1550,12986944728737324933137),(1551,88859811269309688327757847),(1552,945859036502570463696186761310),(1553,1035950524204638342),(1554,15302197369),(1555,16912810105),(1556,14228455545),(1557,1376381),(1558,1860056472676524094),(1559,1139548160853377249),(1560,1376341),(1561,1540300897387995167),(1562,1153060609606951141),(1565,12618608866696914198601),(1567,57430433512784046031290513),(1568,1860043277261791305),(1569,14093884491596093440062),(1570,1035937876733272169),(1571,1080956277666685031),(1572,1139548160047677613),(1573,1736872),(1574,12080971897),(1575,8892375604550803300525),(1576,12986944727638753157151),(1578,12986944724889504325663),(1579,1085497268072390820),(1580,824251101457080452),(1581,959366237707739270),(1582,12618036868861838041110),(1583,12618392693914800414745),(1584,17614238560735380151456110419145769004),(1585,7121303500597303713887),(1586,227054990180374),(1587,1540287703248609302),(1588,31435871731116695655464968),(1589,1540278906014588953),(1590,9224480049372071608498),(1591,8560068465856640852101),(1592,13208364209366677250121),(1593,10330415389651731947542),(1594,10330613566177009647636),(1596,12544222866020157857817),(1597,4685896368825487982624),(1598,1540300898059345942),(1600,13577744987886713667688),(1601,4685909891719199383577),(1603,572004985794191385),(1604,1062975419631083653),(1605,62870599741582824055120008),(1606,11806488200064943783967),(1607,1139548159779283125),(1608,12986944728738600050713),(1609,20605184100368234344513846969725632540),(1611,74357129229057803179778183),(1613,1585381974309847072),(1614,76471790025011701868167220),(1615,12618036865012607426579),(1616,9335137996365948010660),(1617,38386604798997516255436820),(1618,11806488200064943972400),(1620,1153060608667033757),(1621,1153060609606557853),(1622,9445872508948784201890),(1624,207264250781766),(1625,1697904892972556313),(1626,574473397570472581674774593668),(1627,10330505461644010897425),(1628,574468863618817452035002777672),(1629,1396185707835744278),(1630,10330568524683177787400),(1631,33551454927356013437829124),(1633,14093884491596093464663),(1634,9445872508947844579485),(1635,1153060609002479789),(1636,1135039063399170237),(1637,12987016787982039588881),(1638,15301853305),(1639,74357129229057803783684231),(1641,15680241429891399680048),(1642,1720444884026400823),(1643,170434436251703),(1644,38387453493361538668937248),(1645,72845344589573134576918664),(1646,64383048432322900221247622),(1647,1396163716931960851),(1648,117658348167263),(1649,15301845112),(1650,1080989268317249641),(1651,2292174757820739162940200808988716),(1652,125359358943328),(1653,15302656096),(1654,138553498476640),(1655,16912416869),(1656,138552827387990),(1657,1585320401457225760),(1658,117106042126360),(1659,572010483352567839),(1660,30830043577577798159613956),(1661,8486529194685113376822),(1662,12876304794493026664514),(1664,16912416821),(1665,15301804085),(1666,1724914395572043808),(1667,8892402627796626940069),(1668,111225344864159682557190192),(1669,12987016787981905371153),(1670,71939646596761015184359593),(1671,116558434082840),(1672,125354527105048),(1673,69825901027375),(1674,1067448230181314708),(1675,14905446628856175190060),(1676,3468379734761185419284),(1677,864795044384989340),(1678,74357498236005668642668679),(1679,8560329705974398263431),(1680,119687567288493311217205314),(1681,13503521126143398363185),(1682,74357719596934552016576681),(1683,1697874653382623252),(1686,963883583378350217),(1687,74357461301979076927676551),(1688,1035947774888738918),(1689,15827545123067422515222),(1690,99135754595085519656919108),(1692,1860034478551121945),(1693,954875284611965077),(1694,8892375604550803234985),(1695,15089914069593136472110),(1696,2535563670948496279326200072478766),(1698,11806353092076257017881),(1699,1085493419445690537),(1700,1085493417432424617),(1701,62870046285209169761992837),(1702,38387453493357689371549721),(1703,8892344073304957091960),(1704,15237506058024617959497),(1705,119860593524904),(1706,4685981958111478079561),(1707,34154847921514998585786385),(1708,8486529178192438960152),(1709,1035941177416278159),(1710,119988581118654520838250505),(1711,1720444883556900943),(1712,207994783005536658841307095046),(1713,871608923411475771952847912968),(1714,18610672720312785016853349397329739785),(1715,15089828501747556081668),(1716,1040457421158686884),(1717,14905446628856040955950),(1718,9335137994714465509540),(1719,37783396443433098956726304),(1720,1040457421158785193),(1721,53199193144132843315757192),(1722,1085469776657326242),(1723,10330568523584068886553),(1724,6420241645857945133211),(1725,626450254129021398712042291345),(1726,860288145685758111),(1727,92369244831796),(1728,59848285192545700758487175),(1729,1724948482781536326),(1731,12102005421855090442248),(1732,490279570148915054280358805576),(1735,9335137992517187395744),(1736,9445872508951535845545),(1737,633884543714959929812338901016),(1738,99135754550044025355288644),(1739,633898145016045481903791554720),(1740,824246153117728888),(1741,74357793388417197140197542),(1742,9335097462319832473769),(1743,70125372315538792245166215),(1744,74357830281905344559308966),(1745,1013429776952729720),(1746,1013432525396369528),(1747,648584323548848153),(1748,62870636594528677679530000),(1749,1139548160853319905),(1750,9335137994716478775460),(1751,9445872502350774812829),(1752,1035953272043544681),(1753,574473397570472579475550011524),(1754,1661864000788758560),(1755,9076843046387410321519),(1757,9334903780586948034588),(1758,139104060465340),(1759,140754468757692),(1760,65975060258871),(1761,1080990366486700137),(1762,10330568530181138620436),(1763,8080394567646874599564),(1764,314468507860311677441769938964),(1765,837766848812695697),(1766,4169401061503622692881),(1770,9335137994716478873769),(1773,720662261975318589),(1774,633901771793504325790174822560),(1776,4888635188480499354405059534512278),(1777,65977208004695),(1778,99135754568056224639754248),(1779,10330505479785952739345),(1780,633883637721679606424112726175),(1781,1387212592636002324),(1782,851279296895164548),(1783,6862963503626974257287),(1784,1080989262948409417),(1785,8560320698774204096645),(1786,55314997791391183054864436),(1787,67704531911908040614010953),(1788,12952993844),(1789,6752319066331931508788),(1790,1130507972356915350),(1791,5192893603971370791764669741924511),(1792,981897982156275784),(1793,106115020161078),(1794,633901773564567400001813487778),(1795,77380587593332631719747760),(1796,810701265616691252),(1797,72846562344937562890952873),(1798,8892407130847169839230),(1799,1589788262325731348),(1802,9445818463007429484711),(1803,5192905997880718380563311133212847),(1804,8264843959344669401113),(1806,77380144830941916288123055),(1807,1860056471401144375),(1808,5132071149981424160061995609325730),(1809,549700692145365843807275499662),(1810,433311053604868139712348897324),(1815,911162256478245234053829091376),(1816,1000352269977598010409617891360),(1817,9335083938325132976273),(1818,633901771793504325789705044113),(1819,117111478222944),(1821,76471199463488965147525192),(1822,103367843486942514710650889),(1823,8523233532201361793186),(1825,7859159740101682143365),(1827,1040457422299799716),(1828,512564606734553706001419346056),(1829,9335083949870810767524),(1830,1540297049768648726),(1831,4685909894469454659606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715844,get4 s2715844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d4340863f10fd 0x8542d88613062e 0x22c446280ab01ae 0x10c445c80911176) (w 0x232c29081c31192 0x232c4598c4d02e2 0x8ac0b8818f117e 0x2ac06b84b90976)) (q (w 0x22c404888531176 0x5c44598c871066 0x154c2f78492831f 0x4646b38b490b9a) (w 0x59456888c1097e 0x271c4f183c30f36 0x1eb43d5872b0daa 0x2cd42d087af0f4a))) (q (q (w 0x22d446284df1172 0x22ec4648c871066 0x223c06f81b50122 0x30640378df482cb) (w 0xa740518c8b0d4a 0x214c0df85550f9a 0x322a115c237039a 0x18403487cd0aaa)) (q (w 0x8ac13f88b9039a 0x1984312809306ee 0x214c26f8215039a 0x1ebc36a855101ae) (w 0x12e426f88b9166a 0x22ec4648c871066 0xc040b288110122 0x22cc45880ab0d36)))) (q (q (q (w 0x24e0c781711196 0x13a20b2c1190749 0x24425c8e3b07d6 0x24c34886090ada) (w 0x24e0b888cb031e 0x22c40c7c2ef111d 0x24e0b880930457 0x5c633484a114f1)) (q (w 0xc3213fc11b18f9 0x2f2404943a59a9e 0xd1c34a822c8977 0x46c3578e4c845b) (w 0x390c6d345518a42 0x10c02387b7028a 0x72c38986b119f2 0x15441b38369108e))) (q (q (w 0x32c08d8bfb0d96 0x8b44bd852105ae 0x256c1a3856d0972 0x194441488ab0122) (w 0x38404984bb01ae 0x11e05580db01ca 0x13a460581d91001 0x19a425b87b30b5a)) (q (w 0x36fc34086350c7e 0xd1c4288ca9145e 0x1a4c328895b1052 0x24425c80e1008e) (w 0x11e25d80ab01ae 0x7546ee8353170d 0x1e944e38c331066 0x214c26f88b904b2))))) (q (q (q (q (w 0x8b604888bb0d2a 0x23022a8cb870f49 0x172c2e7867d0b4a 0x1a1c2ab84670e0a) (w 0x22ec25c85170a56 0x15441b188b90122 0x137c1a28b1b04c2 0x2bfc0ea852d045a)) (q (w 0x271c3cd8c331066 0x1a5412987a50f56 0x22ec16b80cb01ae 0x8b6464809110a6) (w 0x18e4251888b0035 0x156443f8b090402 0x22e449a858d0d62 0x1e92129cb350cce))) (q (q (w 0x22fc704825317f6 0x46c06b88c9045a 0x7fa116c0911176 0x19a40f58c2f1b56) (w 0x377454d8345066a 0x20cc26f81d517b2 0x2e1c619851706a6 0x214c25c89c715fe)) (q (w 0x13dc04888bb0d26 0x38ea0ffc5af056a 0x94e45d856d04b2 0x1e945fd81ff117d) (w 0x244116860904a6 0x12ec02388cb111e 0x32da023c0ab0126 0xdcc71a4093837e)))) (q (q (q (w 0x7fe52283fa8157 0x26ca116c651128d 0x1ada129c0470ca2 0x96606588911352) (w 0x2c9225dc11b1595 0x233a2a8cb351836 0x12fa023c04704a6 0x1b0c07645b18a56)) (q (w 0x3b601083970d3a 0x2e022e3c1c91af5 0x1726679854d0d8e 0x29da09ac0470269) (w 0x28ac3478201178e 0x14844e489c713c6 0xa543e545cd86ba 0x19f41608acc8b9f))) (q (q (w 0xb066fe82e70d02 0x27922f2c09f0169 0x1eda312c369023e 0x138409a46478ca2) (w 0x1ac440588be8d63 0x23a417888aa8d63 0x1bee37d8bb08d87 0x1a1433585dd1bfd)) (q (w 0x7a44ad45dd8d02 0x3462358c0910d62 0x169c493475d81c2 0x72c2ee480b8baa) (w 0x2dcc699871a8bbb 0x295c0d04861823e 0x219e0518e490332 0x22ba445c64d11bd)))))) (q (q (q (q (q (w 0x23ea44bc8cf05e6 0x27243dd48b78c9a 0x1f6c03489468f77 0x243e061815e91cb) (w 0x192425b80cd058d 0xb1e1b48860819b 0xe2a430cadd07f9 0x277661a8d910cd2)) (q (w 0x279625b80d7157d 0x12146c784610c5d 0x295e58d8cac948b 0x912544c651117d) (w 0x19ac6ce8d7501a2 0x2a4e2da85d50c7a 0x34615a80d11635 0x278255fc1b3196d))) (q (q (w 0x2a4c4ee49e18a5e 0x8741f0858a9583 0x264c4a2421d8bfe 0x17fe211839e87c3) (w 0x21824a2ccc7167d 0x177240bc9c3102e 0xa9401745dd868e 0x6dc3fe4861846e)) (q (w 0x142c2a74acb9046 0x2032568c46f159b 0xa42406c7e5036e 0x2e5423f8a31064a) (w 0x1ddc2a68cf30d8e 0x2e3c3d787ad0e56 0x313223fc52113c6 0x2c265178add8682)))) (q (q (q (w 0x224a5b9c2f51899 0x1072584cc251612 0x28bc31e83450682 0x12da5c0c5d5186a) (w 0x18ba169cb2105a6 0x1eb414587771936 0x3112590c6671492 0x17f4590858d1c2e)) (q (w 0x203c1d8838b037a 0x223c0fe894505a6 0x18f431a85d5109e 0xc5c61a86690c7e) (w 0x19444578521145e 0xec42c08c449643 0x163454b85630782 0x1dcc2f487a70cce))) (q (q (w 0x27fe290854b13fe 0x2a5e6128b211611 0x227a590c2a50489 0x6dc4e94a97952e) (w 0x1f7c0dd87c49763 0x184413786fe978f 0x3132308c3850aa6 0x2f260de880f03fa)) (q (w 0x36ea56ecadd1125 0x138c4794bcb8eca 0x2a640108258979f 0x1ddc0a28bb10842) (w 0x1eb438e86d5138e 0xb5c29087af0f4a 0x183441d42598236 0x199c25f8a850f82))))) (q (q (q (q (w 0x22a4218811b04b2 0x108670182598a42 0x7f440782f50fce 0x22bc54b8651111e) (w 0x2ae0558dae8c1b 0x1f2a41dc65113d9 0x704418880f0156 0x213c3f381ad036e)) (q (w 0x87400a40ab834a 0x309441d80aa93db 0x2ae449860d15ba 0x2262306ca971151) (w 0x2b762188a9989c6 0xa4c6734bd18a42 0xe145c7854d0d8e 0x1eb439589e30eee))) (q (q (w 0x184a5c7c7af0f4a 0x163462388a30436 0x9644488b8f0cce 0x7f453a880f04c2) (w 0x14845e887e7189a 0x225442788a5115e 0x183418b80ab152e 0x124a309c0ab1792)) (q (w 0x7f4563880f0dfa 0x223c3f386110c2e 0x194456e846d0c16 0x22542188cf30a9a) (w 0x271c3d7872b114a 0x1eac3cd87a513c6 0x148433387ad0eee 0x8746a94b8f9792)))) (q (q (q (w 0x2cfc31a866918b6 0x15644278681182a 0x29ec328888f043b 0x15642b18e4704ae) (w 0x311c11288a30762 0x18344578b8f0b1a 0x2a5c61280ab0c26 0xa4c68b40ab913e)) (q (w 0x351212bc3850702 0x18360de8a4911aa 0x184e71e8b310325 0x11fc1af8b6d1a89) (w 0x33cc2a68b950c26 0x18244578ae70d8e 0x1cac45288950972 0x278c4e387af0daa))) (q (q (w 0x6f43d687770f4a 0x51c00f816891ab 0x2a5e37186d501be 0x2ea239c4731599) (w 0x23c03680150912 0x60c38981510e42 0x1b607d817d01f2 0x7245a98b170e41)) (q (w 0x2ac1be869a81f3 0x9540c14b178a82 0x33f428a425596ca 0x8a611486829663) (w 0x269a5a9c4e31171 0xa9455d4b8d971a 0x2e542218d829577 0x112a5c7c5210a9a))))))) (q (q (q (q (q (q (w 0x2e3c3b789c713c6 0xba409a444b8a42 0x224449988a3171f 0x1e9456e87e704b2) (w 0x12e457388af0cce 0x2ac44986931152 0x108409a42598a82 0x311c45184e30fce)) (q (w 0x10c444c88af04b2 0x1a4c45484b915ce 0x9662a080ab1126 0x46c4518b8f1121) (w 0x2b743f384bf158e 0x22bc3d289c713c6 0x1a4c45484b915ce 0x3e2210c5410156))) (q (q (w 0x2ad46a9809508ae 0x37cc43b81831062 0x18e425184a114f6 0x287c1c8811b0c4a) (w 0x228c25b8a01071e 0x163462381031c06 0x10843288667111e 0x22bc12c880f068e)) (q (w 0x2b9c21888990762 0x224c34988a90972 0x25661285410156 0x169c2ac824f1841) (w 0x9c42fb40f98baa 0x138c112424f8d12 0xe3e5b9889284b3 0x2ac210c6931151)))) (q (q (q (w 0xba462f44578a82 0x2b9c11388a3026a 0x1e944e384b90fce 0x115c3d687770e82) (w 0x89e449838f0cce 0x2ac1c7c4211125 0x120c5a844218a82 0x89c54c44578916)) (q (w 0x2ad6271894a8c4b 0x1f9a56ecc810bc9 0x4247244b73836e 0xdcc15084bf002a) (w 0x2e3e25b85c70942 0x2e3c08181350899 0x38cc721872100e2 0xd1c41887cb0e26))) (q (q (w 0x1f9c40781ad0382 0xec44e381a5109e 0x2dcc44c8421115e 0x1e943128c25044e) (w 0x180a210c0950cce 0x102454182a10b52 0x29403883d50176 0x38cc7218b510ea6)) (q (w 0x5c43ee871308ae 0x202441681c1068e 0x108428b852119c2 0x1a4c5b988990762) (w 0x30942a080ab0972 0x18941138095034a 0x27b41cf42279126 0x12dc58186390942))))) (q (q (q (q (w 0x203c41887130206 0x29ec1a088771be6 0x156409a81b7035a 0x96445183b10fce) (w 0x2ac3498c47044a 0x213c2c681a50a82 0x309404a82271126 0x1464280854a812b)) (q (w 0x288c52080f8844f 0x2aea07cc8af1146 0x266407d85c70b4e 0x20b4446884b0fba) (w 0x26dc07c44218baa 0xdf434d89c7184a 0x1e944f185410156 0x1ddc2a68467012a))) (q (q (w 0x2b9c44c86670f5a 0x182434d444d8972 0x1136271844c88af 0x199c45488d50fcd) (w 0x2ac22b8095089a 0x115e04a837d0a82 0x1504301c4b909d1 0x156402882e68c4b)) (q (w 0x18b420486370c8a 0x18941d885b30ac6 0xd4c2f481090782 0x2cb413784bf097a) (w 0x112c13f8c931122 0x1f9c45485d5115e 0x30940488671114a 0x119c4e3828313c6)))) (q (q (q (w 0x1e946798457089a 0x1eb43bb854d0a96 0x2c5c04a40518cce 0x14657280510c12) (w 0x1b41a6880b1875 0x1e944e38c25054a 0x69427188990cce 0x213c07d85c70146)) (q (w 0x6c441881bd101e 0x25402881c50f96 0xdf42a080ab0d36 0x12245a8444d812a) (w 0x108621087dd0922 0x1440e1844d0fcd 0x189c2b1444d812a 0x1841d180bb1402))) (q (q (w 0x28c15283fd07ee 0x3ec21085c7078e 0x20b444687dd02e2 0x12e42ea8ce1156a) (w 0x2ac34d85210a2e 0x1d041be8c250a82 0x6c40d286670f5a 0x151404a81c5037a)) (q (w 0x70c3f38051089a 0x28fa028c09500a2 0x108641886511602 0x175462b82cf124d) (w 0x21846838244889b 0xe2c05284890bf2 0x1134341866b0cd2 0x158c1da8c57039e)))))) (q (q (q (q (q (w 0x28fa226c5d50ab2 0x115e3b786510b9a 0x153423c844d0f95 0xfac622842108ae) (w 0x3094028884f0b1a 0x25440781bd115e 0x19446bf44219532 0x298c07c444d9602)) (q (w 0x153423383ef097a 0x10741a6806c81f3 0x171c11b80a3054a 0x115c07c81c50f96) (w 0x22642268a3d1062 0x5844278095115e 0x138c62285590ada 0x16342ea842101f6))) (q (q (w 0x14412c8c2500a2 0x14042858b8480db 0x46c448866113fe 0x37c2ac89db0232) (w 0xfac6e48a13188a 0x70c22588a5112a 0x190c168887e81f3 0x22641d889d70ac6)) (q (w 0x22bc328888f01f2 0x25433887e7101e 0x175403680510b1a 0xd3c0fd40f9984a) (w 0x280434181010206 0xec44eb85630c7a 0x15042ea80f90c06 0x1b4028858d184a)))) (q (q (q (w 0xdf42a080ab0d36 0x14625c8ae7012a 0x2cba036c6511191 0x2562a6854b0a02) (w 0x1a3a055c2f51269 0xbdc46740f986d6 0x966028865103f7 0x28fa055c0ab116d)) (q (w 0x2db424942a58ca2 0x107617b88c886d7 0x138c210c2f71171 0x124c1ac8718889b) (w 0x115e37f835984ae 0x24f2226c44d00a1 0x288c46744bd8c9a 0x1e944f1865105ee))) (q (q (w 0xa94055866700a2 0x180e349891e8a8b 0x233a312c2f900a1 0xbdc48685ab07a6) (w 0x14441d86511962 0xa941f585450cce 0x234417588b2854b 0x151632888b887a7)) (q (w 0xa9615286510899 0x113647382eb1191 0x2402313c2eb11ad 0x210a2dfc5bf0b82) (w 0x124c12b46398c9a 0xfdc01283ac84af 0x306c333471987fa 0x202e23984568fbb))))) (q (q (q (q (w 0x966152852104b1 0x31ca152c11b18cd 0x10bc598483b8236 0xfc426148438c2a) (w 0x21865688d210a9a 0x130c22185011709 0x110e2a6854b19e6 0x110c69084751599)) (q (w 0x1a8435c886100d6 0x1ae01080d90d46 0x1eb43bb88430a9d 0x1c7a221c7ab0f36) (w 0x293223ac2590ca2 0x12fc290890905e6 0x46c33387a5138e 0x2e2223ac05108ea))) (q (q (w 0x17745e380811636 0x1f940d286930b72 0x1e944f180c68d43 0x31e12c84750cce) (w 0x327c4a58a471999 0x109470646b9938e 0x16bc37485850dee 0xf0435c8999000a)) (q (w 0x337c34d8c6b0402 0x233c003834d03fa 0x147c28c81710ca2 0x1ac25f882d0a2e) (w 0x269c42589a90042 0x31d413f814501ae 0x1ddc06381c30236 0x1c7436a89c70f76)))) (q (q (q (w 0x199c3d787a50f5a 0xb5c065847506fa 0x1442a080910ce2 0x14417587e8800b) (w 0x194412c80050fd6 0x16dc1d8840880d7 0x22c417788b2818f 0x102600280510ca2)) (q (w 0x31a23ac6511185 0x2db4306451f924a 0x1cac113847f0dfe 0x271c14189e30f5e) (w 0x1eb43bb8cf30f4a 0x49223fc44b0cce 0x19c446089e91c16 0x17a432688c910a6))) (q (q (w 0x11fc4088c9304de 0x153423388c90b72 0x278c22588b10a96 0x321c41986710122) (w 0x1ddc6798c411172 0x1e944e382830f5a 0x194446789910cce 0x278c0028051171a)) (q (w 0x1ac20486670f4a 0x49612c813508ea 0x49609285211499 0x142141c2f311a1) (w 0x142204c12505e6 0x16e609280050506 0x4942dc82eb00a1 0xd34523888a8b73)))))))) (q (q (q (q (q (q (q (w 0x11fc46b88130206 0x2e3400288ed1882 0x16e433387a513c6 0x2b1c0358051024a) (w 0x1e944f182eb11da 0x49400280510cce 0x183617588ec8b73 0x183235cc5b714b5)) (q (w 0x1402885b90a42 0x184c23f45b9824a 0x1ebc36a844b044e 0x33cc2a687a5138e) (w 0x89e33387ad0eee 0x17dc1f586fd0f25 0x2cb4137873504e2 0x12e433882271926))) (q (q (w 0x16e447182590122 0x1e944f189c70896 0x1ddc679854b0a9a 0x102446886670f5a) (w 0x89e035800511da 0x182c40986170925 0x184434d86fd03fa 0x33cc113860908ee)) (q (w 0x278c3bb879b0a9a 0x1eb43d5872b138e 0x112c33387af0f4a 0x1504476840911a2) (w 0x238c2dc812500d6 0x14844764227800a 0x2602113c005044e 0xbac11344098c9a)))) (q (q (q (w 0x32a113c051024a 0x144092822705d6 0x1e9449988e0824b 0xbcc5c18667026a) (w 0x14845ac89ef1bba 0x390c38988ed0ef2 0x204c4d288350f9e 0x144338885711a2)) (q (w 0x70c0d2800504b2 0x4940e081ad036e 0x26dc479400580d6 0x2c62040c1a50102) (w 0x305c5918b590c46 0x331408080f50e9e 0x1e944e380811af6 0x1f444818667056e))) (q (q (w 0xbbc42d8815106e 0x6dc0e181a500a2 0x1ac09281c1035a 0x2bf44844081800a) (w 0x70c028808105de 0x206002806b024a 0x89e29082ef1211 0x89c04082ef11f9)) (q (w 0x70c12c8051026a 0xbac002806b024a 0x364a002c051000a 0x18946ac87f30762) (w 0x16542b686710d26 0x14400285990b22 0x1b62ca806c80d7 0x1b40358a110fd9))))) (q (q (q (q (w 0x1ae00285990122 0x1894036c1350ff9 0x16845e7406b80d6 0x1ae035875e8103) (w 0x22e424080d113b9 0x19c44298be913d2 0x16642c885950b1a 0x11c02886510d26)) (q (w 0x146e18005026e 0x11d40358137008e 0x1d7c0358137008e 0x239c2d088d680d7) (w 0x10d4219856281a3 0x138c2d088b8824b 0x96632888c9044f 0x1664219c65116a5))) (q (q (w 0x29da225c943000a 0x1ef42a6875b07de 0x38ec2e68a230ede 0x22c446788c30a42) (w 0x163404886090ca2 0x964225806b000a 0x1b6002844b00da 0x19444588bf7119d)) (q (w 0x11c23a806d00d6 0x275a035c06d026e 0xbdc0f987f30762 0x96617b87fa80db) (w 0x16642c8805100da 0xbcc47d406d800a 0x112e17988f287df 0xfbc0f98d6d0762)))) (q (q (q (w 0x16642c8847f80a2 0x2f744c64481800a 0x252a2dcc11b0b22 0x7cc6b683b117ee) (w 0x142cc80510b72 0x16e6035806d0902 0x235c0f983b11ad9 0x15b42cc85b919f6)) (q (w 0x16e6035800500a2 0x23f22e6ca1f00d5 0xfd423f45f785e6 0x1dbc0a2854d0c9a) (w 0x142908bfb0d96 0x225c484447f8236 0xa0c164847f0c17 0xa0e03580510b9a))) (q (q (w 0x96223fc2f70ff9 0x288402882598c9a 0x16e4035805108fe 0x46c5ee89988b9b) (w 0x1934510898c8c23 0x184602886111906 0x23843268a2111bd 0x16e414185cd0c22)) (q (w 0x240a141c06b00a2 0x17362ca85b985e6 0x17da040c0811205 0x19341f745cd8b9a) (w 0x112a309c0510c23 0x7cc72385b90b42 0x144309844b8b9a 0x16e6141806b000a)))))) (q (q (q (q (q (w 0xbdc5218c831221 0x200a309c00500a2 0x130a311c7fd0b2a 0x18964e386b50ae6) (w 0x189435ac6cb15c5 0xec42ca8ad30236 0x1ae417b86230c86 0x1402883e103e6)) (q (w 0x46c57f86b48c4b 0x1ad429089988d6b 0x190c17b86230c4a 0x141f083b10d72) (w 0x1896028861303e6 0x1fca35ac2f71005 0x1bf635a85a105ee 0x320c4d785a11295))) (q (q (w 0x7cc3128e470dfa 0x184e00280510c26 0x35c42d083b111ad 0x184c4dc88e7122a) (w 0x14403582830b72 0x303c002406b800a 0x142cc85448507 0x32a424b81a88a8b)) (q (w 0x1fb435086930c06 0x163423a854509c6 0x14414185d5000a 0x15163498ca88353) (w 0x2b2a2dcc8f31032 0x1f1a2a2c8fd0a8a 0x1a4c3018ca9092e 0xadc24b83e88c07)))) (q (q (q (w 0xec430188370fa2 0x7042a285990b72 0x6a409b81b7035a 0x14425c82830baa) (w 0x6a60d280050b1a 0x1440d484810bed 0xbe43af41a980d6 0x6a40288a1f026a)) (q (w 0x11c51086108507 0x1440d48283026e 0x166421989428353 0x1403581c308ea) (w 0x1b423f42838352 0x6a40e180510506 0x360c511406d80d6 0x8f42fd8d0d0782))) (q (q (w 0x233c40885211632 0x2cf42ac8d9d0ca2 0x163402889350baa 0x1d8c0de8609000a) (w 0xa0e036806b0352 0x9621f4c59f1041 0x70c03682831442 0x1b603580510352)) (q (w 0x1402885cd1b85 0x184409a41a980da 0x2ae0d480510156 0xa0e40c85a1104d) (w 0x112c09a82f90101 0x1402881a90156 0x138c311408180da 0x89c20e40ab87c2))))) (q (q (q (q (w 0x70c27186fd0ca2 0x14036806b0102 0x391c37e41a980a2 0x6a409a8a4303e6) (w 0x1b404081c30156 0x1ae002805100d6 0x1b647e859911e5 0x14417582ef0ebd)) (q (w 0xa7c70e408180d6 0xbac09a41a9928a 0xbc409a422785e2 0x144175893485e3) (w 0x16644a542f980d6 0x166445c44339332 0x16643f9447f9186 0x194423f44818ffa))) (q (q (w 0x88c1734497800a 0x37ec2a2c6450c6e 0x1fa464388331afa 0x37aa2dcca4d0ca2) (w 0x18f4500868301ae 0x275c2dc85628b9b 0xec42718c891a92 0x1ac002858d092e)) (q (w 0xbe459e85d50102 0x14417580510c12 0x14403582f100d6 0x206028806b05d6) (w 0x1402882eb1b85 0x4d2002c08100d6 0x20672384e303e6 0x14403582270009)))) (q (q (q (w 0x2c22028c89f000b 0x2a6a035c0510d22 0x155c1c5848d13ca 0x288c1458517148a) (w 0x1cac35989e3194a 0x229c3d787a5034a 0x1a1418b835d0cce 0x30bc31f86690d22)) (q (w 0x311445788910baa 0x1ac0288c2509be 0xa2c0d28a44844f 0x1a441ae8ca5114e) (w 0x224433387af0e56 0x89c45782d30716 0x19a426f8c4500d6 0x1a1461783170c7e))) (q (q (w 0x30942ea80510d22 0x3134174889280d7 0x9d4317422780d6 0x25146be8dfd0bfa) (w 0x331c427883118b2 0x277c1dd838b090a 0x22bc31f866905a6 0x30942ea88391b56)) (q (w 0x313433387a513c6 0x1a440358c45044e 0x1ae02884df00a2 0x155a113c5c3115d) (w 0x89c454427583a6 0x226433387a50efa 0x124a035c06b044a 0x1ac45142279692))))))) (q (q (q (q (q (q (w 0x1426f889e80d7 0x3f4404406b80d6 0xb4e0028ce881fb 0x2302178c2f310a5) (w 0xbe6328864d07de 0x138416943ef80d6 0x47c5fa44979a22 0x32cc4b4868a823f)) (q (w 0x1ebc38e811b06ba 0xeaa2dcc7a513c6 0xbac49843ab80ce 0x33342dc864d11be) (w 0xfbc24b806b0cce 0x289c26f8db087df 0x95a1f7c00507de 0x125e0da84031692))) (q (q (w 0x182459e8ac11b55 0x138c3fc45f78d22 0x2ac2cc85f71276 0x1fe417b88be8157) (w 0x180e002806b0ca2 0x1e943be85c30839 0x17ac6a8441d8cce 0x7ec20e84208c23)) (q (w 0x14055865109c6 0x1ac1f786030bee 0x1e94308880883f7 0x137c3f988030cce) (w 0x2ac30185f703f6 0x2ae1f7806b000a 0x23e432882f3117d 0xbac46e41fb800a)))) (q (q (q (w 0x22fc4bf85b9083b 0x140fd86670ca2 0x35b40f98a888843 0x16644bc893b0762) (w 0x108600284210b2a 0xbcc301c2ef1161 0x19441e38afb07a6 0x184e26f88f287a7)) (q (w 0xf4c30982f30319 0xfbc05584210ca2 0x137c1f0418d80d6 0x10842fb818d07a7) (w 0x63603583ef0156 0x233a152c9c70549 0x199c3d282a50c1a 0x183626f894a854b))) (q (q (w 0x188e26f86271171 0xa9621082a50c19 0x16e422686110c45 0x199c3d28651054a) (w 0x1ac1f784210bee 0x17dc1e980ab031a 0x1ac1f780ab0842 0x230a0c6c4090157)) (q (w 0x1ac3fe865105ee 0xbac47042a58156 0xbcc23a43ef8236 0x125a204c06b0156) (w 0x2ac4cc44218f0e 0xbac65d88e0889b 0x113432888c307de 0x23f433387af0e3a))))) (q (q (q (q (w 0x2ac03582a50812 0x6342fb83d2854b 0x1ac0558975054a 0xc6c453406b800a) (w 0x307c16e40ab86ae 0xd745c3418d9456 0x20c462c8aa8854b 0x2d2456786a887a7)) (q (w 0xaec10f833c87df 0x43c44883ef0cc2 0x10c0da840313a6 0x316c44c88a9101e) (w 0x40c06b86d5114a 0x1a0a204c7e7067b 0x8f44a2444d8872 0xbe461242418482))) (q (q (w 0x11d6179885a85f3 0x34b42dcc2cf0461 0x35d42fd84850b0a 0x1f940d4c9450352) (w 0x7ac2d7868105ee 0x18363488cc70482 0x368427087e5167d 0x16bc30686350c7a)) (q (w 0x1a44663824103d6 0x7ac2d781a88c1b 0x6a63488cc70482 0x4c0f2888710ad) (w 0x36fc31a85828c4b 0x25140d485fb0d02 0x6361ae818c8353 0x96649a82591849)))) (q (q (q (w 0x269c41681b50841 0x108616b80cb0236 0x199c3d282a51999 0xfba17cc25905f2) (w 0xbac4454627821e 0xbe6612893505f2 0x124a350c64d1041 0x1be2313c4030c4e)) (q (w 0x32c46b88e307de 0x43c192828f05d6 0x2ac45383830232 0x1b5439581b50806) (w 0x1ac2055c6670f5e 0x18343adc06b000a 0x3394169806b0972 0x2192306c2f903e2))) (q (q (w 0x7ac0d488750b3e 0x4dc0238cc70482 0x339434881f10c1a 0x1634169806b0972) (w 0x11e16984df05f2 0x6a6341856105a9 0x1072120c0051511 0x199c3d2897f054a)) (q (w 0x25e42d082f70ff2 0x1440fd82411442 0x1ac02380051276 0x177c2f0821c800b) (w 0x224c34a83410d0a 0x1ac02380050eb6 0x8761dd856883f7 0x169c2ea8e151405)))))) (q (q (q (q (q (w 0xbfa120c5591b56 0x7ec1be84e105ae 0xf2440b42d3800a 0x2d240e9811900c6) (w 0x154c418861d0b9e 0x198415d821b070a 0x224445481b5190e 0x22543f3880f115e)) (q (w 0x1ebc36a872b114a 0x138412082250cce 0xc5c169806b008e 0x7ec3ad8a75069a) (w 0x7e410e4241800a 0x321c15d83d2843b 0xbe63f388af1122 0x29d4120867b043a))) (q (q (w 0x7ec3ad84e10ab2 0xb4c0358047000a 0x2ba45d2839e843b 0x19ac1ba892318b2) (w 0x198415d82451062 0x22bc44882f9190e 0x1ac02385590fce 0x2dc40fb81f90483)) (q (w 0x1d6c27082d3043a 0x11c00281fb06fa 0x2efc1ae88ae843b 0x1f9c407811b036a) (w 0x40c06b84e1062e 0x140fd875b043a 0x199c20487ae85a7 0x32c1698839044a)))) (q (q (q (w 0x1ac02384e105ae 0x140fd875b043a 0x4141a5824085a7 0x13843f342418eb6) (w 0x225419e42f9800a 0xbe411286670f5e 0x87416982411072 0x140fd875b09c2)) (q (w 0x2264427806b008e 0x8760308d8683f7 0x74c05185b90172 0x12ac55f87d1053a) (w 0xd343b28a7503d6 0x8c2120c3a30672 0x91458589d104f6 0xaf43a782d383d6))) (q (q (w 0x20da17cc63b057e 0x271c3a08c330482 0x1ebc3d287ad0daa 0x6a4468811b166a) (w 0x15642d58d9d05d6 0x90623a82f31ae2 0x1840d28add0461 0x2afc65e89d30fa2)) (q (w 0x1eac41b86d50f36 0xb8459a83690f5e 0x85c33088d10236 0x1d3c40a84ab0c92) (w 0x35c07b81030966 0x1fb448482f90482 0x11d4481844b04d2 0x367457685f70ada))))) (q (q (q (q (w 0x172c72582f31ae2 0x16ac2ac81f30aca 0x140fd875b05ee 0xba120c06b008e) (w 0xa2c05185b9043a 0x6940dc837f0f8a 0x229c3f0872b0e82 0xd7458087af0f5a)) (q (w 0x1bf440487df0cce 0x1082017c34d062e 0x1ebc395871d0daa 0xa0a10ec9af166a) (w 0x1e941c08667036a 0x8741ae82a50e46 0xc5c6b883a3005e 0x367419c81eb069a))) (q (q (w 0xbe13085590b56 0x154c5a481191809 0x1ebc39586d5118e 0x239c47681b5166a) (w 0xbc3f5881311c6 0xce41a68a7503d6 0x15642d58d9d062e 0xe6a017c0cb03e6)) (q (w 0x18ec15f82bd05a6 0x169401781a8843b 0xbdc72584b905d6 0x87400285f70482) (w 0x36743ad81f31ae2 0x15640fd85ab15da 0x8c2017c06b008e 0x6e414587c500de)))) (q (q (q (w 0x1ebc39588a706fe 0x1ba40c641b98cce 0x6e4192831b0d82 0x1eac38e879b0c2e) (w 0x1f7c333835d0f5e 0x1ffc37e86b501fa 0x3f60f982c90122 0x20b459a8b7b0805)) (q (w 0x100c413418d935e 0xd7415282e10d96 0x15b407e811b031a 0x3f610b80d70b56) (w 0x1cac36a8627118d 0x2cd405587af06be 0x239c47681b50b42 0x3f43f5881311c6))) (q (q (w 0x10c10b82eb0196 0x35c07b81030736 0x35c457685f7005e 0x15640f985650b96) (w 0x7ec3ad82f70b56 0x9040358047000a 0x1e94152888c805f 0x1f9431285a10cce)) (q (w 0x12e4120802f167a 0x7ec3ad82f70b56 0x2062017c06b008e 0xc5c1a687230616) (w 0x188c0d4835d054a 0x2bb410e84b90b4a 0xb2430982f70fe6 0x7cc432894b05e6))))))))) (q (q (q (q (q (q (q (q (w 0x35c42d58d9d000a 0x11c2ac81fb0eb6 0x235a055c02f00d6 0x20640da82eb1946) (w 0x252c05580d70206 0xbdc01787f30c26 0x140fd875b05e6 0x140408050800b)) (q (w 0x1426f804700d6 0xbe3498904800b 0x11e14c86a70e01 0x22aa028ca19115d) (w 0xd8c346406b800a 0x266c23b85be8103 0x231417588a48157 0x3f6471899f0ca2))) (q (q (w 0x266a0c6c5f91639 0x1684452898f1442 0xac412241a98b32 0x7ee0e2854c8373) (w 0x23da10ecdab11e1 0x7a2120c8f5000a 0x28e40f44269946a 0x5145f683fc8507)) (q (w 0x1ebc3d686d50e82 0xa0e334828285a7 0x24742d08c3512b1 0x194445e42e1926e) (w 0xa0c00284d505f3 0x258a141c6691472 0x16842cf896b1b56 0x6cc11f87d2867b)))) (q (q (q (w 0x7a211fc7f5034a 0x1c8a17cc2f9000a 0xd741c0834b854a 0x226c17588d912be) (w 0x143348681062e 0x143fa881b047e 0xbe464782410506 0x19344b1423f8cd2)) (q (w 0x25c41ae88da86c7 0xc5c453889d05d6 0x24e419e81b50d02 0x20743fb866909be) (w 0x323c120823f129a 0x8fe141866905f2 0x17217cc36112bd 0xaec53a88d31552))) (q (q (w 0x134c32888bb0d02 0xd7446c86630262 0xd4c17c883f12be 0x28dc17088a710d2) (w 0x9a613488f485f3 0x6d413442f985f2 0x13543fa881b05f2 0xa0c11f84db094a)) (q (w 0x27ea11fc6690836 0x18444a986b105ee 0x13744a68541140a 0x9a6270895f0f4a) (w 0x199c134821d12b1 0x8fc27284e105c2 0xa141bc421d8cd2 0x9a61a28684847f))))) (q (q (q (q (w 0xa0e45d80911179 0x1d32170c0051135 0x226a17cc0050122 0x141cc433d85de) (w 0x135444e433d867a 0x25b219ec33d1136 0xbbc19e43458c9a 0xdd632787b6867b)) (q (w 0xcf61cc864f0679 0x15642c581e11c7d 0x2ed404888ee86f3 0xf26321858a8733) (w 0xf4e229801507cd 0x6a204c65d12b5 0x193c0f4441d8ca2 0x14942f6868e83d3))) (q (q (w 0x51c01284b08843 0x283c3bd86d501ce 0x165c69a40e78ee2 0x51401081408897) (w 0x12c61ae8bf088eb 0x552259c69b0d09 0x28b20aac66b066a 0x98c16d45618b5e)) (q (w 0x236c04888d88ad3 0x16e632782408b4b 0x33da10ec5330439 0x279c20145338646) (w 0x144a745bf81c2 0x7942c345cf8122 0x2f4c419460d83c2 0x184e45888cf0fd2)))) (q (q (q (w 0xa0e45e80050505 0x2c3a30bc5eb0f11 0x214a30ec1e503c2 0x315a17ac65105ea) (w 0x19343a346238baa 0x189e32788688c4b 0x7940f0801310e5 0x1a162d587208cf7)) (q (w 0x222235ac42b1b29 0x21b417c86fd8c96 0x1d7e0d888a68eb7 0x1c823b1c24b1779) (w 0x77c2b2476585ee 0xf141fb477183ca 0x1d9442947879826 0x4c00680170ca2))) (q (q (w 0x108e25284228ecb 0x1d963f287651109 0xf2e10283cb0af9 0x7940ef85b314b5) (w 0x1d1e32987468f27 0x1efa3e2c45307cd 0x77c29847818f02 0x36d4684453183ca)) (q (w 0x1f1e343888c8f7f 0x217c3f0cbe50b35 0xa4c217888d10f6 0x11dc3e38d090c2a) (w 0x1e6c2a881c30862 0x16843b286670f56 0x4c00b800d0f6e 0x19d45ae8a308f8f)))))) (q (q (q (q (q (w 0x21ec42f8d6f0a12 0x1e6c27781c3114e 0x351414782930f56 0x1d9433387af0e56) (w 0x5046ae81468ceb 0xb5417580d713fa 0x1d246b5849310a6 0x4c00681e30dfe)) (q (w 0x1d9443d885f03be 0x149444647e5862e 0x187430b888c902f 0x1ad422183c10bd2) (w 0x205c3f2850b0a06 0x19d444482f90eda 0x1d046a2828f109e 0x1eb4277872b0daa))) (q (q (w 0x199c21885510f5e 0x3400b85a1114e 0x11dc43d885f0026 0x2a32221c7650386) (w 0x5c2c583dd0846 0x7940f08013001a 0x1f1c221888483c3 0x108c17a885a8847)) (q (w 0x214c19f8c0685eb 0xbd4218880d0ca2 0x216c0ef81e30e9a 0x4c00b800d0846) (w 0x1c0c14b41e38c9e 0x78c44242978d82 0xbd637e888483c7 0x78455186850c19)))) (q (q (q (w 0x392c11d86090cbe 0x1db417a81e503be 0x340f1888d0a42 0xbc20f0c013002e) (w 0x172c3b885bd0ca2 0x199c3d5879b0e0a 0x216c23b83eb0c12 0x1e242f585970846)) (q (w 0x4c006801703c2 0x343128885111a 0x7864428013002e 0x4c006801706e9) (w 0x7860f081e390d2 0x1db40f084d710c9 0x4c00b800d05f2 0x4c00b800d0f6e))) (q (q (w 0x5c00687b70c4e 0x349c33341e18026 0x1edc0f086fc83cb 0x786009800d002e) (w 0xe1211dc2f30e41 0x78a178c295037e 0x1d6c0f0887109aa 0x4c00b800d0f6e)) (q (w 0x78e09886a483c3 0x135417ac3750e99 0x275432f8788867f 0x108e38e8cba86eb) (w 0x1d3217ac4d905e9 0xbd43c844438c9e 0xcfc3ce81c305eb 0x7842098419083e))))) (q (q (q (q (w 0x135c218874a867f 0xe7c1ce84d30a2e 0x135c700450383c2 0x104c20c841f166a) (w 0x192c3a845bd83c2 0x187638b82dc8c2f 0x16f63db85bd0885 0x14d43478ad50f39)) (q (w 0xdd426946278a2e 0x424089882f0c4e 0x278c3bb838305ba 0x1e943d6872b0e3a) (w 0x107c1ae85bd0f5e 0xe7c2098419073a 0xdd63a9833f03c2 0x1a3c3c485e91a49))) (q (q (w 0x7841ce83a11886 0x199c2ca8d888b7b 0x16f43de87a7166a 0x16f60f0839d0e42) (w 0x14a43ce84d50885 0x145c2698131105e 0x104c20c839d083e 0x1edc3a981e1073e)) (q (w 0x189e1ba87790cc6 0x14d43ce85030885 0xd84417813109a6 0xe7420f86270b7a) (w 0x7841cf84130832 0x198c3db8753067e 0x104c17a83750ef2 0xbd60f0841f0832)))) (q (q (q (w 0x106417a823b1699 0x10740f08413083e 0x104c20f84190f66 0x21f4346423b83c2) (w 0xcfe08786b685eb 0x2ed43db82f90c2d 0x107c20c84130476 0x13e400c42f983c2)) (q (w 0xdd62ac83dd0c92 0xe7e0a28d61028d 0x104e5a284a30621 0x24420ec6551361) (w 0x110e31e844c883f 0x2dda226c64f1299 0x1c42f245038af2 0x4341f782568af3))) (q (q (w 0x11bc284854e8b7b 0x6361ee818c8a13 0x116605e84590165 0x175c2b1461783ae) (w 0x81424a81448c4f 0x4bc3a9420580c6 0xc3c46944958252 0xb0c5748215048a)) (q (w 0x19d632f812b1766 0x1a8a342c64b1369 0x1bf60318067017e 0x51206ac64101a9) (w 0xdea320c0630096 0x71c078470385de 0x109e21383ac81e3 0x15aa38bc5390715))))))) (q (q (q (q (q (q (w 0x25e04b84ab087a 0x381a21ecbad0c0d 0x2abc6f344ab8922 0x424198474b88f2) (w 0x1d4e00481068e9b 0x299a3adc79f16a9 0x54454d47658356 0x1dc632588cc8edb)) (q (w 0x2c6c70242838506 0x53c0bc42a38546 0x63632f818c82f3 0x1de61c585d716fd) (w 0xda430983f519b1 0x233c2f48529035a 0x160441988b10402 0x1334094812b1626))) (q (q (w 0x156432f87e90b1a 0x512309c5a11192 0x1e461b4811316c2 0x19d417382390e05) (w 0x22c410a8bb30586 0x197c42981850f22 0x55c06a84fa8e07 0x127c25a838b0a72)) (q (w 0x13ee64e877081ab 0x634381883301aa 0x232468f8aed0036 0x1c0e26c87e90ab2) (w 0x158433e86931165 0x192c46689e91446 0xfd42a6876f13c6 0x197c2cc859f0e06)))) (q (q (q (w 0x34f433a88b10c26 0x163468f8aed0036 0x22e42d088c9111e 0x135c4e0847f0ab2) (w 0x14a40d684d910a6 0x167c27d80d51066 0x6c309818d0b32 0x223c2c68d1f15da)) (q (w 0x156445c85a11192 0x1fa426b89c108fe 0x22fa309c8cf09b2 0x2d7a309c61309aa) (w 0x131c2c385810422 0x1c0e2d585590cbe 0x233c3c8c5290861 0x2a6a3cec1ad1192))) (q (q (w 0x1c64162842514ba 0x1a742c1872f03d6 0x1c1403380630bd2 0x1eac3a0879b07fa) (w 0x184c25688b50f5a 0x2fc46484770ab6 0x172c6b481ef0782 0x134c1ee80d50ac6)) (q (w 0x20cc094849f0cbe 0x135445f87030f3a 0x135c45c84d90fd2 0x156468f8aed0036) (w 0x184c333888f0b56 0x35609480d483d7 0x13ec06a89bf1065 0x15b42ad84d5117e))))) (q (q (q (q (w 0x278c467818d0c12 0x19d445886670f4a 0x34f468f8aed0036 0x214c2ac81eb0b4e) (w 0x2db451840d58c26 0x35606a888e83d7 0x13ee098866309a5 0x19c33ac0630d45)) (q (w 0x153a381c2d30d3b 0x7d435c47058fba 0x2c401381468f3b 0x354485402780ca) (w 0x1a0c30f86808163 0x14a41b0868e8f8f 0x14e429d8a9a8fcb 0x205e094801a901b))) (q (q (w 0x1532151c6930545 0x295a417c529035a 0x169c0c648358d26 0x93e127868c831b) (w 0xf421adc35b0ebd 0x1d7e1fb83ff0092 0x15220f1c1c903c5 0x2d3a2a4c52508d2)) (q (w 0x16ac68f484380ee 0xda445848578ab2 0x270442b888e90b7 0x7aa23fc3eb08fe) (w 0x92c4f18365165a 0x31ec33386210f4a 0x7ae29481ad06c2 0x14a42e283690455)))) (q (q (q (w 0x231423481eb1166 0x6b4679847f116a 0x2332115c82f0a52 0x11fe429850d106a) (w 0xec425180f5096d 0xa1e080828690af 0x205a42fc0b11195 0x14a46484817825e)) (q (w 0x21961da893490c3 0x1d4a436ca791535 0x2cac3a447538022 0x21ce33188b090e3) (w 0x2d646c08d790335 0x21d60e4812f013e 0x68243dc35d0c41 0x22cc19980a306e6))) (q (q (w 0x2e4c3d8831710f6 0x22fc26c87e910a6 0x22c4465861309aa 0xa1c0e4849f09f6) (w 0xacc0c880b290fb 0x31d404488b302f6 0x1fa443e8109102e 0x199c3d786d509b2)) (q (w 0x232c30984d5117e 0x214c43a82870392 0x1ddc417883302f7 0xffc0308b9d0f9a) (w 0x1d0444783f70782 0x135445f86670f5a 0x13643f488cb0c26 0x21c20c8c4d71172)))))) (q (q (q (q (q (w 0x1b1c0f28ad11806 0x22c40c88811036e 0xfdc03383c109f6 0x127c46288b507fe) (w 0x20cc3a084d71172 0x199c3d68777105e 0x232c26c87e90c26 0x28ea0c8c4d5117e)) (q (w 0x154c64580bd062e 0x2314464869b17d6 0x8c2438c8b310a6 0x1f1443ac5af042a) (w 0x21c643882b7017a 0x372c05b887517d5 0x2a6c52581590316 0x21c410388c307ba))) (q (q (w 0x41c01a803b05de 0x22c427d8b930ea6 0x1f3459588cd017e 0xfb428686eb0d46) (w 0x2f94030806900ce 0x1534447804517ce 0x79456881470e0a 0x231445a8161036e)) (q (w 0x135c45c849f10a6 0x1df43d786d50e56 0x1ddc41788330f4a 0x1fa430986670f5a) (w 0x135445f88cb09b2 0x64201ac1910746 0x1db40cd41599742 0x5ec097809f07be)))) (q (q (q (w 0x1f340e48159050e 0x135c45c806100d2 0x1eb43bb882f1066 0x13643f486130cce) (w 0x204426a88bf1196 0x1dac00d4159806a 0x5344f78b59011a 0x2a6c052819b0342)) (q (w 0x134c159863514f2 0x4241e088b30f9a 0xff40d281c30382 0x214c0ac81470286) (w 0x1b5426b88b9093e 0x20bc41987410f5e 0x184c33387ad0eee 0x22fc46584d90fd2))) (q (q (w 0x223c01a881109aa 0x27bc0468bac806b 0x11940a7823f055e 0x133c265819b0342) (w 0x56605281c90cc6 0x50c04480610169 0x62e0e48109102e 0x30640c8cbfd0371)) (q (w 0x53c1ef801b0112 0x62c0cd84d3029a 0x127c42980a502b2 0x1ebc36a84d90fd2) (w 0x72446586130cce 0x7240c5819a8373 0x9140468dc68317 0x62c04f80a3050e))))) (q (q (q (q (w 0x2a6c0a88a790cda 0x127c42981c90372 0x1ebc36a84d90fd2 0x119c46586130cce) (w 0x11e43e684771192 0x22e426a88bf006a 0xdc43a418b89ae 0x27c052801b07ce)) (q (w 0xde15b80bd0176 0x8542d78c6f1bc1 0x29400d83e70373 0xe0a157c853013e) (w 0xc94249859b16da 0x2140b581690a86 0x74445982af016e 0x31445884fb006e))) (q (q (w 0xadc3518b2b017e 0x424022806100ce 0x51c3a486ff111e 0x20440db86c703ca) (w 0x127c46288b50316 0x1b5439584d90fd2 0x1e944f187af0dc6 0x184c33387ad0eee)) (q (w 0x11a423784671196 0x11e43e684771192 0x22e426a88bf006a 0x44c301403789ae) (w 0x7ac0f288b3111e 0x11a401b8833035a 0x231445a803508de 0x135c45c84d90fd2)))) (q (q (q (w 0x232c26a88bf0c26 0x22c41b482dc806b 0x7ac44788b305de 0x6b44178cf308d2) (w 0x1c7446288b50a52 0x199c3d687770f5e 0x19d43a440378212 0x6dc06c86c7028a)) (q (w 0x11bc23488431022 0x7446288b508ce 0x15343818be6810b 0x1ddc0db80d915a2) (w 0x185c54d416b8f5a 0x5ac40880891b8e 0x22d415981d1010a 0x1b5406b849f118a))) (q (q (w 0x199c3d687770f5e 0x205c03b84cf0212 0x184c01a80371066 0x135c45c84d5117e) (w 0x21626c87e91196 0x1eba0b5c24b0705 0x32da0c5c6670846 0x21444742af8382)) (q (w 0x62c45982af0f9a 0xdc41984fb1162 0x1fa424f8109099a 0x1b5426b88b909b2) (w 0x135445f86670f5e 0x1db2042c8cb0c26 0xfb60d0819d014a 0x27bc04683430305)))))))) (q (q (q (q (q (w 0x22cc419881107da 0x6940e181ad036e 0x376c310434390a6 0xdc40f188b3011a) (w 0xfb41a9878d1162 0x1c408871d10a6 0x51403184ad116a 0xabc3e6834308ea)) (q (w 0x35c04284d71172 0x22fc33387af0daa 0x1fa4465861309aa 0x352a1b8c03509b2) (w 0x61c00d84670132 0x20cc294822b105e 0x1eb43bb86e706e2 0x30c05f881100c2))) (q (q (w 0x18c25688b5000e 0x1f341a18475028a 0x21426b88b9055e 0x199c3d786d501ae) (w 0x232c30984d5117e 0x30e01a84d90fd2 0x22cc29483610311 0x30c0e481d71066)) (q (w 0x12b445a8811000e 0x51403184750dce 0x21415787cd0686 0x199c3d786d501ae) (w 0x184c26a88bf006a 0x1fa426b88b91196 0x2f9c2e440c389b2 0x36456886a3030f)))) (q (q (q (w 0x11d40a280630186 0x22d415787cd0686 0x22e426c87e9118a 0x1ebc36a80d709ae) (w 0xd433387ad0eee 0x232c30984d5117e 0x55c59b40c3810a 0x6e444741578586)) (q (w 0xf7454d81570036 0x109c464857b1186 0xff41fd84fb08ee 0x10c320804d1162) (w 0x20cc39886a31656 0x231445a852917ce 0x35c24f84ad10a6 0x1e943be87af0daa))) (q (q (w 0x4ec6b180c1010a 0x13643f480c30272 0x199c3d687410eee 0x184c26a88bf006a) (w 0x55e26b88b91196 0x1a8c0268bdf1725 0x22e446288b50b92 0x135445f861309ae)) (q (w 0x1346f241899196 0x2f9c0ab86a30f9a 0x231445a80df0312 0x4ec6b180c101ae) (w 0x13643f480c30272 0x199c3d687410eee 0x184c26a88bf006a 0x55e26b88b91196))))) (q (q (q (q (w 0x2e741fe804d073d 0x2cb43a4418988f2 0x7241f6846906a6 0x3bc41983fd0d8a) (w 0x22d40008111009a 0x2044060813b118a 0x20cc0ac886c8183 0x18d433188b10226)) (q (w 0x119c1e088c909a6 0xe7c1ff83fb164e 0x20440c487cd0182 0x4ec09c8d6302ae) (w 0x1d043bb80850186 0x1e943d686d513c6 0x22d401a86670f5e 0x1fa424f84ad10a6))) (q (q (w 0x184c26b88b909b2 0xd646584d5117e 0x232c06b88651725 0xd1c3b84085806a) (w 0x6940e181831166 0x199c3d786d5028a 0x2e443f440c1811e 0x30e465861309b2)) (q (w 0x231445a8be70d3a 0x135c45c84d90fd2 0xd421284d5117e 0x232c30987dc81df) (w 0x1ddc34e81868273 0x199c0f287ad0216 0x22e446288b51066 0x1094465861309ae)))) (q (q (q (w 0x22fc0db80c3006a 0x21426c87e909aa 0x1a7409c85c882af 0x22e446288b501de) (w 0x22fc0db80c309ae 0x21426c87e909aa 0x22d409c818681df 0x109426b88b9118a)) (q (w 0x135445f81b7006a 0x230a0acc4d90fd2 0xf044658613040e 0xd4c04d82728313) (w 0x154c16086bd0926 0x23342928be50dee 0x232434d864b0862 0x854105801b0372))) (q (q (w 0x22cc0c4856d07c6 0x1b1c33184fb05de 0x1cac3be87771162 0x1eb43d38109021a) (w 0x199c0f287af0f4a 0x3bc05f81590dd6 0x30c0318157030a 0x22d40b081b7111e)) (w 0x1fa424f8853118a 0x184c26b88b909b2 0x109446584d5117e 0x6e04280ad006a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,549710365064636831429663555613),(19,693328631907169929454030012421),(23,1157564208629350464),(26,67103316047942497199972404),(27,29910692863484102364459263879270359065),(32,59243416400319521383055493),(35,33853833920188962826453008),(40,100066832949311),(42,6494006103054195196039),(46,1035941177416278183),(53,139102516478039),(54,8486403099393105141824),(64,1720444882952609847),(66,67103316047929299503054869),(67,386605299501656585157741767432309592686596),(72,16979255381),(73,10330505479785952755729),(74,8276094662233603991441753449431069),(75,70126146921143557438939268),(85,13577884560991651110985),(88,8523364153083766448180),(96,2286071412242673520640604441787033016370118664),(97,64987621927938240786104328),(99,69218862422772157221511304),(101,1491011),(102,5071211535724414080147698201575604),(104,8855337975369738035254),(105,5071174397523272421231499501068471),(106,69823915659921623767523380),(110,15301804117),(113,702645112807268373),(115,13023815693936053395461),(118,25388475337673277540737030),(120,999886538988003475),(124,14093884489946221633567),(126,876598),(143,15237582609869884022815),(145,212945636025492529259076435972),(146,1044961022799651021),(147,59848063818106017361830023),(154,1139537711398584407),(156,1589888880257433652),(158,58492684702407144246499531251719020567),(159,2109568691251538281200733216997384),(170,76471679389624492671361171),(175,3468280650071825137689),(177,11806335077677747380245),(178,3468379739159299039239),(181,11806208975238846586912),(184,9335052420825128099997),(188,56826413324834500674486412),(189,20280732838028598692851290133475666613993323528212),(192,8228094621026117386380),(195,65803925514002631188444720421774032925),(197,4686017987456105111574),(198,1085494519158989007),(199,106115154477108),(200,4888575753757976779519106636456076),(201,56826646987983072070380302455355416580),(211,10330415389101976133654),(212,76473007514629114463854665),(215,9445818456959444689056),(238,170982581846078),(240,1335409),(241,549710363957796167558068674705),(242,4464580457792821968916),(244,14228553849),(245,172883549119465925126549554732828748668953),(248,1026930677478531177),(253,12986944728737795022865),(254,1153060607123431581),(255,812153048819403040219745271816),(258,31132533327427036212543495),(260,1324114368627269638),(270,77380587521267887567216724),(272,1035923583082487942),(274,1080973873006977129),(275,2150098845719558013830939430526982),(276,626473226597592412882832957588),(277,479153299278236087026282787783016198692889),(278,13422362677),(281,1000352270494138392211066626080),(282,307041168638452088749129302044),(285,968354193227153521),(287,1076465876877131958),(288,9335016377178527531072),(289,32040297616812779986280454),(290,102266259734690),(292,96725429056282854917668884),(295,115465919361877773749305422),(297,76473081297118850762317849),(298,4624916812542544200404156116344980),(299,8194885795656482901271741005561885),(300,15301812248),(308,1153060608667033773),(309,170427993677839),(311,1720444884026613847),(314,9445746397715199418513),(315,549703412597462412191520178318),(316,557135889458790364289495687303),(319,12618144956902162227225),(321,117659824758836),(323,7859123709654858776628),(328,11806208974138261053457),(331,32038895664264827462058000),(337,9335137994714264248482),(338,15237582609869884022809),(339,869296994543542434),(342,869296994543485073),(343,10330613570575056158737),(352,42540427923871566583874687742927667350),(355,38386604753960420403027993),(361,513186687580872898765867060572174262935560),(364,19647332212727234408218646),(367,5192923328738667769889108981350545),(368,1139503072822354004),(376,11806425149670160539665),(378,572008833883758614),(380,80273342496881),(386,1396149423549374502),(389,11806208975238779346969),(390,77379554427030319830114424),(392,1108009767241474203),(393,2555846082063747991168796903096350),(394,13208337187765825708079),(399,14905446626656480772125),(405,14315123807345938309124),(406,9335137994716411928752),(407,307041168527758110209454997532),(408,257515709381282286892631638024),(409,869298643609600157),(413,9335137992517187002513),(414,139103321989303),(415,1764747918831550886079651322576900),(418,14362124374),(421,11843381700307326525465),(428,1000352269977598010409147957277),(429,36573843402994766131421215),(433,125358687854678),(434,1720444882952609823),(437,8195039304452594787686918367092765),(442,40878446674046132131719805835955888275),(444,609138438938101360918879723692),(453,1031444175731146949),(455,1157564203730337856),(458,11806353092076257116189),(459,548888),(460,9335034403677772824780),(461,887298196832829572),(462,896305396087570564),(464,124804368744580),(466,633898146196763212205050273912),(469,99135754586070623149301765),(470,11953940565911115702276),(478,954875284611965060),(479,1026932878649892996),(481,15237582624165011775561),(484,9076870067984168173734),(485,108202919607636518232317959),(486,34155954870289456265691158),(487,5132046386646723875508227581321378),(488,12027736550504854511622),(489,8486484173537817460935),(492,11806456674867552182297),(496,1080990367828877417),(498,963883583378350214),(499,1035941177416278150),(500,8412417925680925843484),(503,8215069157966257656968425051930630),(513,10330469431197724491796),(514,8855486617253091852492),(516,14228062261),(519,15053020595190753755202),(521,74357276793990548076806291),(523,13577312605488242360365),(524,932334193106534532),(526,16912416853),(527,8053776469),(528,14093884491595690663998),(529,1950128462002315286),(531,11953940565911451246596),(534,111225344864159681416372293),(536,4464621025928227135520),(537,1035937873914699881),(539,4868332964281059952614886513688712),(542,4888652519338559649412119413268620),(545,1139535514053419196),(549,99136086636478846428848196),(550,117661972242518),(551,13577312602189103489072),(552,31435871731111196889497625),(555,435580207154399965940830382033066233430045),(556,7637744768020833730696),(565,110510113488912),(569,12987016787980898795549),(570,1261025489527685125),(575,596745436247961244562213994525),(576,8486403077402872586264),(585,14905446628856040898589),(586,968361341193584766),(587,3568500366793346693032449944603238202729480198),(597,77380587593332631518183569),(600,4685765761687045275670),(601,9335133494965008072892),(605,819741999438700567),(606,125357748330568),(608,68916815457829984342179988),(610,28412966809682178847457300),(616,12952993846),(634,140754468626620),(635,9335137996365679403184),(637,8191322758108935544991),(638,4685909893919564873760),(641,108210667240147475707060256),(644,12987070831176427577376),(647,34154847921516098097430545),(648,2150173130585465956269840052797468),(649,702645111263600673),(654,12986944727639021322271),(655,6937151125369838634485973426880599),(659,12986944721041146249247),(664,127558718431395),(665,4685909879623765975069),(674,8375677594009993519254),(676,12987079838376689000521),(680,36574175444402937182822425),(681,1000352270494138392211066683424),(688,626473529050466815860102471842),(692,1396149973036703791),(700,62871558931741709610090631),(701,13208413748962578186278),(706,1071984270166769830),(708,905303798645293176),(717,14905541226988472623148),(722,1139528367697477686),(726,9076883578784056991945),(728,1540300897656692758),(732,1139528366354800704),(734,239478005799084820490659234402112782990398207102738438),(735,255041944922882352690147565590),(737,108203546837467972772749385),(738,572023680109625406),(739,76470978287233507569860753),(740,65803925514002631188525785215066701853),(742,762647537465770511650624282660),(743,1139533859148005463),(745,500916249433740747871160036878566971506754),(750,77380587593311188155621533),(754,62870046294216368882516103),(755,1135039063399170220),(763,9335137994716412027049),(767,65894242622850078675615876),(768,131957436235982),(770,131957436039342),(771,131407076245678),(773,8456241204),(774,1108013067185733795),(776,124826276857169123924959305),(777,7933059317379904643124),(782,231451358846998),(784,36573843402994766265679897),(785,1139543212379906212),(786,1026900988382969977),(787,8892375604550803497156),(788,4169401060404111065105),(796,125354929758238),(800,10330505465492771381255),(803,80273342496821),(823,138555311210682),(829,9076843046386605293731),(831,12987070831177568067609),(834,16912466041),(846,14647043593583743614985),(847,11437553313091718209561),(848,125354795540508),(849,1787965337157812228),(850,4503148070054836992469201363058833),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,7748447747163028619411),(855,188574767759422),(856,1139537711398125655),(857,3547445),(858,12101532537847171063878),(859,21763099804354644795244548),(860,8449626716386238996644),(861,3318029),(863,3547409),(864,1769972931565568044),(865,10268639286),(867,12987079838376621506589),(868,314466089898014497342797111321),(871,3449113),(873,3514649),(874,3547417),(875,3318043),(876,3350811),(878,3416349),(880,3514653),(881,3547421),(882,11806208974138932191257),(887,3350823),(888,128452426897000134244352014),(889,14352044320389790793794),(890,1783483730447679532),(891,14499618272979467206722),(892,1819512527466643500),(893,277332120402588641210264829996),(894,14647376863807211249673),(895,14942340130748496445506),(898,4464580493531446640672),(899,11252991316006586122306),(901,3416373),(902,3449141),(904,257520848017045989605989679112),(905,7859159740101816459411),(906,9445746397715132317841),(907,69219231389185426411004063),(908,6653432566578965862614287772098630),(910,3547447),(911,83567179104280),(912,92368775725188),(917,3547457),(918,8194407950801318875095517702299680),(920,3252549),(921,3318085),(922,117661167190113),(923,3318087),(926,314470925933311835585707712529),(927,3481929),(928,3514697),(930,3318109),(931,1026900988382969981),(932,14610298737421724516418),(933,240188175608732296132685889553),(934,373889326887302675329947213832),(935,864771401797632064),(936,1134987379439861884),(937,810733705035423879),(938,1139542110049312935),(939,2793793),(940,227055460081686),(941,15791480342336852787280),(942,28412966787175725985407001),(943,6653437518339196800118881595760708),(945,4259615213975922570278424086425014244458504238),(946,11806488200064138469401),(947,1080944183911415920),(952,138550545686580),(954,279807698175895011507852148768),(955,3514721),(956,72846304058987637320040653),(958,3383655),(959,3449191),(960,197370860912734),(963,108210962388052655999623236),(964,1035908187637710950),(966,1396149973036507155),(968,38387859393790403114434591),(969,1085493418573504675),(973,3481969),(974,8449626716386238996613),(976,4685936917165254303791),(977,572010484359241759),(980,8892375604550803497161),(984,527422003268893459870018314374),(985,119860593524856),(987,80273342496888),(988,14130714927699797540944),(989,1860034479222349855),(991,2292184663456931848695686485114912),(994,1035942826683719814),(995,1139548160853401788),(996,38387564200849228897583136),(1006,23690420328),(1008,2576128492272046993798201755557932),(1009,1400689310483095607),(1010,14093884489946423107615),(1015,76171182140333495109787796),(1016,8560329705973257527462),(1024,7268863929742976516229),(1029,3925366735148544090211014647609288722236047389),(1030,8228216242956611608628),(1042,2251609936497483573855380341899308),(1047,12987079838375883300889),(1050,1139543209829318818),(1052,1139543212245655740),(1053,84628017354219986402648089),(1062,70126147164364328548991125),(1064,1139543210634780829),(1066,9076766473643772076103),(1067,1031441426146369683),(1068,1720444884026662999),(1069,6715425560586420125727),(1070,2271773491464582780496249394085892),(1071,1040449725718233140),(1072,12987079838376688607257),(1073,12986944727637813633041),(1075,37222724788103240020365959704943403144),(1077,9076798001593970114583),(1079,10330307299411780313096),(1081,1112507317540536372),(1083,9335097462319832539309),(1084,4427655474687265660953),(1085,314473343821889584590508974105),(1086,2475675395267162926370426114254003269415198772),(1087,1031441426750709908),(1089,15053034108739421585474),(1093,125356540370998),(1107,4464580475937247166496),(1129,7932955736241568268438),(1138,900799098364567561),(1143,981901280825409620),(1144,15302557817),(1159,28412155085388391460806675),(1163,115461677079162465094197310),(1164,1026930674324349033),(1168,138553766936697),(1172,16913301625),(1174,1153060609002676412),(1178,15302295673),(1195,57430876234641815261855886),(1211,8449424029661579591814),(1218,74357498236005667501957255),(1224,1697926886091186270),(1225,1080990362527146057),(1230,1720444884026400827),(1232,59847953106111429574983815),(1243,1540287703718486089),(1245,139105000063037),(1246,2892057),(1249,28412966809682178847457288),(1250,108313439240333),(1251,3383639),(1252,3383607),(1253,18740379517029239962648584),(1254,154485544902678),(1255,2287643980713353723924),(1256,1071984270166614182),(1258,1720444884228038718),(1259,9335137994714801275044),(1260,574474000446768720772995268740),(1262,77380587593330982787858601),(1263,1720444882482896927),(1264,572004986129932319),(1265,3383679),(1269,8744711522236567945300),(1271,869299742987010207),(1272,65976335400984),(1273,725145517147291678),(1274,475422778704764485921533329460),(1275,99136086640974748803276808),(1276,10268639296),(1280,124808865546388),(1283,1040457421293019305),(1284,15200626076827186176032),(1285,1445708813008764960),(1286,1720444884026351671),(1290,227055460081734),(1291,74357498236005668642955430),(1293,12986944728738130296861),(1294,238048428613670),(1297,1720444882952658999),(1298,38387453479834795660148768),(1299,8486529217774857560160),(1300,4685765758937796493344),(1301,1396185707835744294),(1303,1153060609002873020),(1304,262470492037476332793191841836),(1305,7933005284632488460420),(1308,1153060609606459549),(1309,9445872479810987868322),(1316,4464580475937112850464),(1317,1139532766213980314),(1319,38387564200831634563792928),(1320,3579091739247999451158),(1321,1040445326731427912),(1322,4685765761687045324832),(1323,9445872508949119746210),(1324,554661822473859659052858130574),(1325,8560320698775009566884),(1326,9076816018191838306482),(1327,2271904730338006202848682145497134),(1328,1396185707164459033),(1330,4685981958111276752969),(1332,11806488217657465503775),(1333,3449161),(1334,257520848090832965900827885576),(1335,279805884528888644087987830792),(1336,12102005421855090458632),(1337,572008833883758630),(1338,1139514621721690274),(1341,9335097462319832735945),(1342,9335097462319832735908),(1343,1139514621251829917),(1344,194072325898302),(1346,3514711),(1347,2810167),(1349,572008834085085222),(1350,5132058759699407531524040141357188),(1351,1589806406750928928),(1352,29319919527907518889558048),(1353,633901773933556344464017268898),(1354,12987016787981905764384),(1355,130868433726703586047631365),(1358,6936818032816711508108),(1359,99136086640987943144570948),(1360,851279847053607069),(1361,131957435981998),(1362,1481701871268823048),(1363,1860056469454905382),(1365,3800421132488084480022),(1366,756683907134595081),(1368,29319845686869884097691656),(1369,9335097462319832473764),(1371,864776896871931929),(1372,3579051193653321211912),(1374,10330505457795518857223),(1377,72845455265533977341075592),(1378,19647332235236435579535368),(1379,1720444884228038750),(1380,19647332181193240051105812),(1384,12986944719391476154397),(1386,106389641590200916993515552),(1387,8560320698775009263749),(1388,19647258394216945212899336),(1389,62870636653085369849487502),(1391,72845455256526777146785932),(1392,67102504256071074493677710),(1395,117659019255903),(1397,959367336615452819),(1399,69824827285535),(1400,8080520668986331078804),(1401,105565935476894),(1402,968374535333118072),(1403,314470321470415540720478142508),(1404,8781695141208258961583),(1405,4464580488032411901977),(1409,626450254497965287935378170004),(1410,138552693194873),(1411,16913170553),(1413,9076843046387410083975),(1414,99136086640974748669124625),(1416,1067447680156934276),(1418,15089945617330784911409),(1420,9335115446478148223133),(1421,1139516821281816738),(1423,1130533264211607716),(1424,8892168410377017901201),(1426,106389641527147772022104089),(1427,99136086640987943144554504),(1428,12987016787981436035104),(1429,14647012062339038109700),(1430,1720444883154198590),(1431,123314603042287727034376258),(1432,2515281262251981731506388558430236),(1433,1139531116677685405),(1434,206716307120201),(1436,968373436358566035),(1437,869296994543140880),(1438,1139536611148849264),(1439,9445872475962495828130),(1440,67103315944335515105501319),(1441,14093884489946423025695),(1442,959366236768223379),(1443,1004420928095117432),(1444,14942159953224739758086),(1445,108207716049339255087751238),(1451,53199119357155448965939336),(1453,138003005079700),(1457,9445872504003733594313),(1458,564565040962561218607280554141),(1459,515043811359123902082040602744),(1460,968361341193584760),(1461,210015244132399),(1462,1720444882952527919),(1463,106695636640247375703777288),(1464,58035376132517817715196052),(1466,1396146124343336982),(1468,108211847831768195266109472),(1470,9224371956382669693087),(1472,77380587593332633128935592),(1474,168797668150216573936684183442075429158916),(1477,9445872479811256221844),(1480,4464580457792821952520),(1481,118211795779732),(1483,11806488233050628382752),(1484,207993875794555024665588318212),(1485,108312969494662),(1486,99135754568056224505602065),(1487,38386973832963681350451225),(1488,118211795386437),(1489,3088713),(1491,968391031027835037),(1492,74356870862035935812698271),(1493,1720444883154100286),(1495,8892371093253319286929),(1496,84628386433217747979804692),(1497,8892375605650314944687),(1499,702630269400129597),(1500,1950094376940568608),(1501,35727322797486039980923081407970091016),(1504,1589840494832894014),(1505,10330469432297236119560),(1506,227053312335894),(1509,1139514613868953628),(1510,119860592836685),(1515,1400689309610598431),(1516,9335137992516180377759),(1517,9445872508951535780027),(1518,4685909891719199383574),(1519,12101951378659562012680),(1520,123709353295944),(1522,122408425186410819356295234),(1523,119688342092277903713206338),(1527,29319919473846178935898120),(1528,2398355985748178763798),(1529,7859209291242790887558),(1530,1860056469454905366),(1531,38387195238940657437827097),(1532,7564011834922329342097),(1533,15237582615368918556697),(1534,72845455265533977341075596),(1535,53198639737299335484866695),(1536,7895918079571503816727),(1537,871608923411475773052359835680),(1538,10330505461644010897415),(1540,1396151622303997977),(1544,421967749342159459622661945971799740268548),(1548,7674638256168252850309),(1550,12986944728737324933137),(1553,1035950524204638342),(1554,15302197369),(1555,16912810105),(1556,14228455545),(1557,1376381),(1558,1860056472676524094),(1560,1376341),(1562,1153060609606951141),(1567,57430433512784046031290513),(1568,1860043277261791305),(1570,1035937876733272169),(1572,1139548160047677613),(1573,1736872),(1575,8892375604550803300525),(1576,12986944727638753157151),(1578,12986944724889504325663),(1579,1085497268072390820),(1582,12618036868861838041110),(1584,17614238560735380151456110419145769004),(1585,7121303500597303713887),(1586,227054990180374),(1587,1540287703248609302),(1588,31435871731116695655464968),(1589,1540278906014588953),(1590,9224480049372071608498),(1592,13208364209366677250121),(1594,10330613566177009647636),(1596,12544222866020157857817),(1597,4685896368825487982624),(1601,4685909891719199383577),(1603,572004985794191385),(1606,11806488200064943783967),(1609,20605184100368234344513846969725632540),(1611,74357129229057803179778183),(1613,1585381974309847072),(1616,9335137996365948010660),(1620,1153060608667033757),(1621,1153060609606557853),(1625,1697904892972556313),(1626,574473397570472581674774593668),(1628,574468863618817452035002777672),(1629,1396185707835744278),(1630,10330568524683177787400),(1631,33551454927356013437829124),(1633,14093884491596093464663),(1634,9445872508947844579485),(1636,1135039063399170237),(1637,12987016787982039588881),(1638,15301853305),(1639,74357129229057803783684231),(1641,15680241429891399680048),(1642,1720444884026400823),(1643,170434436251703),(1644,38387453493361538668937248),(1645,72845344589573134576918664),(1646,64383048432322900221247622),(1649,15301845112),(1653,15302656096),(1654,138553498476640),(1655,16912416869),(1656,138552827387990),(1657,1585320401457225760),(1658,117106042126360),(1659,572010483352567839),(1660,30830043577577798159613956),(1664,16912416821),(1665,15301804085),(1666,1724914395572043808),(1669,12987016787981905371153),(1671,116558434082840),(1672,125354527105048),(1673,69825901027375),(1674,1067448230181314708),(1675,14905446628856175190060),(1677,864795044384989340),(1678,74357498236005668642668679),(1679,8560329705974398263431),(1681,13503521126143398363185),(1687,74357461301979076927676551),(1688,1035947774888738918),(1692,1860034478551121945),(1693,954875284611965077),(1695,15089914069593136472110),(1696,2535563670948496279326200072478766),(1698,11806353092076257017881),(1699,1085493419445690537),(1702,38387453493357689371549721),(1705,119860593524904),(1706,4685981958111478079561),(1707,34154847921514998585786385),(1709,1035941177416278159),(1710,119988581118654520838250505),(1711,1720444883556900943),(1714,18610672720312785016853349397329739785),(1715,15089828501747556081668),(1717,14905446628856040955950),(1720,1040457421158785193),(1721,53199193144132843315757192),(1722,1085469776657326242),(1723,10330568523584068886553),(1726,860288145685758111),(1728,59848285192545700758487175),(1736,9445872508951535845545),(1739,633898145016045481903791554720),(1740,824246153117728888),(1741,74357793388417197140197542),(1742,9335097462319832473769),(1743,70125372315538792245166215),(1744,74357830281905344559308966),(1745,1013429776952729720),(1746,1013432525396369528),(1748,62870636594528677679530000),(1750,9335137994716478775460),(1751,9445872502350774812829),(1752,1035953272043544681),(1753,574473397570472579475550011524),(1755,9076843046387410321519),(1758,139104060465340),(1760,65975060258871),(1762,10330568530181138620436),(1763,8080394567646874599564),(1765,837766848812695697),(1766,4169401061503622692881),(1770,9335137994716478873769),(1776,4888635188480499354405059534512278),(1777,65977208004695),(1778,99135754568056224639754248),(1779,10330505479785952739345),(1780,633883637721679606424112726175),(1782,851279296895164548),(1783,6862963503626974257287),(1784,1080989262948409417),(1785,8560320698774204096645),(1787,67704531911908040614010953),(1788,12952993844),(1790,1130507972356915350),(1799,1589788262325731348),(1804,8264843959344669401113),(1807,1860056471401144375),(1808,5132071149981424160061995609325730),(1809,549700692145365843807275499662),(1810,433311053604868139712348897324),(1815,911162256478245234053829091376),(1816,1000352269977598010409617891360),(1817,9335083938325132976273),(1818,633901771793504325789705044113),(1819,117111478222944),(1825,7859159740101682143365),(1827,1040457422299799716),(1828,512564606734553706001419346056),(1830,1540297049768648726),(1831,4685909894469454659606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa441987dd0455 0x184c26b88b909b2 0x26e46584d5117e 0x66c0a78dcb111d) (w 0x14c04d81c90166 0x133442f83e700ae 0x23c20884d710a6 0x15e01a801b1022)) (q (w 0x26e46189d51191 0x26c24881910171 0x66c0d0814f06a6 0x23c429812f013e) (w 0x5ec447409b8392 0x21f408480c100c2 0x1e944f1809b050e 0x184c26c87e90cce))) (q (q (w 0x21446584d5117e 0x15c01a801b1022 0x134c08988728037 0x20cc0d6803703ca) (w 0x22e426c87e9093e 0x135445f861309ae 0xd602b80851196 0x232c01a80b10035)) (q (w 0x1d045d08b9c8037 0x30c06b86670f5a 0x6c3e681c100d2 0x135c45c84d90fd2) (w 0x232c26a88bf0c26 0x192c23f8c928037 0x22d41a9836f165a 0x63c4594035918a)))) (q (q (q (w 0x11a445a88c503d6 0x216c41781ad19e6 0x145c09c87e90b8a 0x22fc46586130036) (w 0x136426b88b909aa 0x6045fe8332806f 0x7444298287011e 0xbf411784aa80af)) (q (w 0x11fc4668ac30d26 0x2160e882b90a1a 0x15e02b809f0171 0x7440428811011e) (w 0x9b43b140858572 0x2a9c6a28b2d0d1e 0x214459835d10f6 0x1fa446288b51162))) (q (q (w 0x278c3d7872b0a2e 0x109446586670f4a 0x1bfc1b540859192 0x31ec32586211926) (w 0x199c3d289e3165a 0x15142b1409b8a8e 0x24d42da838b0ad6 0x223c32588cd0bb6)) (q (w 0x214464853b0a72 0x30743e6846708ee 0x1094234809b06a6 0x4e401b8833101a) (w 0x145c26b88b90992 0x135445f86130036 0x12b426c87e91196 0x26e45988b5118a))))) (q (q (q (q (w 0x18bc33e82811bf9 0x1dc434985db14ae 0x21404d82b9006a 0x30743e684ad10a6) (w 0x199c3d289e30fd2 0x136428b84c90272 0x203421288cb0c26 0x119c00d80371066)) (q (w 0x22fc23b88c908d2 0xd626b88b909aa 0x233445988511021 0x152c32581c3036e) (w 0x1fa423b88c9006a 0x22fc26b88b909b2 0x4e428b88cb09aa 0x6c01b8833101a))) (q (q (w 0x124415c8056806b 0xccc0be4057811e 0x27c0518195050e 0xccc54e408590a6) (w 0x1a0a04dc2a1055a 0x15417e86971bfa 0x65c143839300de 0x214059817f0302)) (q (w 0x230a02ac8530136 0x194c56388c101aa 0x10d402a8bcb119a 0x2324042809b0172) (w 0x22cc408808f00ae 0x15340d281c3036e 0xdc419880d006a 0x1f3433387a513c6)))) (q (q (q (w 0x145c2648139183a 0x22e445f86130036 0x214c26b84d51196 0x2e4a00dc4d90fd2) (w 0x11a429340358776 0x1561428604806f 0x367202bc35d0705 0xef2042c5590b56)) (q (w 0x2572058c0390876 0x23c44ad40c18c96 0x35624585788187 0x724156836d12ad) (w 0x4e61008db681df 0x55e3fb80e11039 0x22e1db808b087d 0x56608581110d45))) (q (q (w 0x5ee33083db1309 0x160a0c0c2eb1159 0x198406982e300aa 0x63e17286ac8313) (w 0x86c57c828505cd 0x1ea40c441918cc2 0x1174184801907ca 0x156433087f105ce)) (q (w 0x128c31f80110576 0x62625480cf094e 0x6562f385ad0031 0x159c2b28439077a) (w 0x19840698339059e 0x18fc11c800b0ab2 0x2e25484a70946 0x2c17181890b05)))))) (q (q (q (q (q (w 0xf92005c5590cc2 0x2a8c09580190f52 0x1fc42c182e708ba 0x1924187866d0022) (w 0x19842ac82bb0016 0x10e40ca40d3847a 0xb4442685670aca 0x19b4069818f01ee)) (q (w 0x2c32483110cd6 0xaec2ac86610472 0x21dc61581808017 0x156410a821b048a) (w 0x152069c00b002e 0x91416885650bb2 0xaec064819105ce 0x1fc422e800b002e))) (q (q (w 0x19842ac80d30b06 0x159412d82d48193 0x19a400c418183ee 0x19544ad418994f6) (w 0x26c20cac64b031f 0x33740ca8197960a 0x33c1f286490312 0x60412281910256)) (q (w 0x1fc42c1845d0192 0x4400b800b01a6 0x2e15d85590cc2 0x77c0f086231101) (w 0x5ec1cd40c99112 0x6042b3803d109a 0x2c15d855903ee 0x5ec17684e6819f)))) (q (q (q (w 0x276439040d38ab2 0x34e00580d30303 0x34c1768df309cd 0x192c44240d38ab2) (w 0x19ea064c0d30192 0x34e0f088810f26 0x12841c586270029 0x16c173830f0c92)) (q (w 0x91415d857f07ca 0x34c2ac8bb3189e 0x6262fc86610192 0x66e2b38ad70735) (w 0x66c0fc8a070e41 0x2c0c48587043e 0x198406480d30ab2 0xe740fc819a8313))) (q (q (w 0x15642c18581043e 0x198406480d30016 0x7ae17c87668373 0x2a8a0fbc19b03f2) (w 0x87c3f8805b0322 0x2c15d855903ee 0x6e433080c901a6 0x5ec6f981808323)) (q (w 0x34c0dc81910312 0x2c2ac86610192 0x66c0f989768193 0x1c82069c5590016) (w 0x2c069800d05d6 0x19841f1898481a7 0xce42fc85e682f7 0xee416a8565001e))))) (q (q (q (q (w 0x15641cd803d1736 0xf44bb8566807b 0x86c067824514ba 0x161c50385810c1a) (w 0x34c00582bb0cc2 0xf62ac80c902f6 0x86c6d086790bcd 0x297425282450c92)) (q (w 0x21341dc82d5001e 0xe740fc85670aca 0x2c15d8661019e 0xf5c2ac817b01a6) (w 0x2e064803d07ba 0x340ef85311969 0x34c01e83d70016 0x2e2ac80c902f6))) (q (q (w 0x30c201ec1e11101 0x16ac44d800b0b56 0x1461340c98016 0x2c2d588ab019f) (w 0x2c2d5889d0192 0x5ee1da84b681a7 0xe740958b4506ea 0xf8c24f8bf3006a)) (q (w 0xaec33080c901a6 0x32600585a7007a 0x12ca069c49f02f5 0x56c1a785e105d2) (w 0x118429d83790cde 0x13e426a80d30032 0x4ac5a2841309a6 0x1924064800b0b4e)))) (q (q (q (w 0x19842ac82bb093e 0x56e11d876681a7 0x162c469846100a9 0x1984099821f09a6) (w 0x416082803480ab 0x4140ad80f701a5 0xaec2ac849f00aa 0x156064800b0b4e)) (q (w 0x16ac064c0cf1139 0x16ac45580550016 0x2c2d58c290016 0x3cc07f81ea80ab) (w 0x16ac02a88aa819f 0x2443fb400b8016 0x121c05b40558fea 0xe2c2b140d3814a))) (q (q (w 0x256c20f896c81e7 0x256c048896c820b 0xb9c15d830082b7 0x23c419683ce82f7) (w 0x6060da80570516 0x7345ec892d11dd 0x60410e881b069a 0x21a4643834b107e)) (q (w 0x4d43488091000a 0xbcc44d4181826e 0x4d400281898122 0x6044af4191826e) (w 0x14048819111ea 0x646070886e8303 0x14f20cdc5e304d1 0x15920dcc411082a))))))) (q (q (q (q (q (q (w 0x31820efc5d50b66 0x33cc2a5854d09fe 0x6e00d81e883f3 0x81e34682710d11) (w 0x2cf2105c14f033d 0x1e4c01e41e183c2 0x8be327841e8457 0x2ea20aac36d02a9)) (q (w 0x784549423b8cc6 0x96e34985dc83c3 0x170a134c6350ac1 0x170437d426d8b2e) (w 0x9ce31a8e2084e3 0x1842140c1c90d49 0x1a4c5c042858b2e 0x26e0eb809a850f))) (q (q (w 0x324a150c59718d1 0xd9c2b442ad8852 0xb0e0e0874a8577 0x81212ac10304a9) (w 0x6f44054205822e 0x25242cc8996859f 0x265c2c8898a85c7 0x235c2cc88e085cb)) (q (w 0x26b42ca899685cf 0xc06325880685db 0xa42184c64b11d5 0x16644114291864e) (w 0x16844d6430f9032 0x3c0f543119292 0x35c40f98db28687 0x2444a8434b8ab2)))) (q (q (q (w 0x16a450b436b92c6 0x3521b6c65f0ab2 0x341466a40d5811e 0x254a1b7c1b506ba) (w 0x254a1b8c091000a 0x193c4ca437589aa 0xe7634e86f486f3 0x26521bac37906e9)) (q (w 0x254c1ba8965000a 0x1114344437586f2 0x29fc3414379888e 0xb8617088ac873f) (w 0xee61fe842707f5 0x15a1e7c35d1555 0x26c21ebc1bf052a 0x148462043db8c9e))) (q (q (w 0xa6421082ce87cb 0x2d243808b9100ca 0xaec24986a70d52 0x278c3bb8057165a) (w 0x45c086872b0e3a 0x1e943d6831b064a 0x199c43d818b0f5e 0x33e2032c35d0386)) (q (w 0xfb608b82d70196 0x1d441f183c909a5 0x145c2f483ed003a 0xc14040899d0402) (w 0x1e34415832f1672 0x197c4d1824b06ba 0x44c4248109132e 0x62c3288065119a))))) (q (q (q (q (w 0xb5c06589a312de 0x15c38e82bb10f6 0x9fc0e187af0e56 0x199c3d289c713c6) (w 0xb5c06580648793 0x6400a8a8c80cb 0x18fc334891714a6 0x1c1435a86810c6a)) (q (w 0x348c3048b2f0d36 0x1cdc3ca842507a2 0x1ba437686ef0dee 0x80467c8209003a) (w 0xcbc182899d1756 0xc5c1be85410792 0x271c13f87ad0e82 0x92c3d289e3165a))) (q (q (w 0x32c0c581170ca2 0x1cac02b82bb05ae 0x1ebc1ae871d0f1a 0x1940e1887b0cce) (w 0x1f621e8c64b0ada 0x34c414a83df024e 0x1bdc3ca84251a46 0x7437486ef0f12)) (q (w 0x2eac1008cf90412 0xcbc5998305133a 0x228c59c864b0792 0x259442288c31046) (w 0x278c59689c704fe 0x44c084824b0f4a 0x32c0c581170ca2 0x1cac02b82bb05ae)))) (q (q (q (w 0x1ebc1ae871d0f1a 0x1940e1887b0cce 0x137c34d412787a2 0x1484103418b83fa) (w 0xc7618e8bf0840f 0x2e5a1e4c2b11641 0x23456f43d18e56 0x104e234854c87db)) (q (w 0x15f2141c2831195 0x365a20fc26304ce 0x45426144278d26 0x97612e8b108877) (w 0xa0c465801b119d 0xa0e08b8abc8037 0x185430d824d052d 0xa5e69c87a4849b))) (q (q (w 0x209221fc45f1ab5 0xd94679854d0496 0x32343f28b6d165a 0x1eb439589e30eee) (w 0x6c463d87af0f4a 0x2d6c655436586c2 0x1196179801a888b 0x313a23fc3410035)) (q (w 0x1e42245c5590b4e 0x193c4a844a7835a 0x26c6b944a9800a 0x70c5f8409b8666) (w 0x121c13c80ba8957 0x5cc61f833284f3 0x2a3c59241738392 0xdcc19944c98386)))))) (q (q (q (q (q (w 0x40407a81ea8667 0x133e5958be68997 0x1bc2273cbd714c1 0x9ac2f98203062a) (w 0x2444ac426b86ce 0x193c4ac44f9800a 0x14c6328801a8a4f 0x1e603c80890135)) (q (w 0x4ae099812b03d5 0x1fda29ec2e90a61 0x257a117c7f5045e 0x193c40d45478c9e) (w 0x15a617985308ac3 0x24da2bcc64f12a5 0xa8c319457d8c9e 0xa8e34985a70baa))) (q (q (w 0x253a2bfc2f31159 0xdc44b2458b8c9e 0x169e2e7896086e3 0x30d2254c4a912c5) (w 0x4fa042c08504d2 0x1674537413f8366 0x390c38982f88367 0xbe65f2823284d3)) (q (w 0x167640d80911039 0x16a61ee853b09a5 0x16b62948a0b14d1 0x16120c9c3c30325) (w 0xb521e1c5f907ba 0x100a2e1c2bf01ee 0xd5418e45dd8236 0x143419484c8863b)))) (q (q (q (w 0x1eec3b78c5486ab 0xb3434145e388ee 0xb3633484a118da 0x2b520d8c1b10b59) (w 0x46c60045ad9502 0x17fe00785fe8bf3 0x1b2a1a1c0150685 0x70c727460397ea)) (q (w 0x641a146058236 0x27635e809c8687 0x1d24306c5ed19b1 0x44c5e1461197ce) (w 0x23d404888f68c27 0x189e43589ca8c2f 0x17fa324c1170411 0x140452845ff802a))) (q (q (w 0x45c1f745198a32 0x2f042a546618926 0x19d62fa8cd88cdf 0xda433dca81105d) (w 0x1c7453046898a52 0x1bcc195468d8f86 0xbde17b801a8657 0x1a8e094812f0e9d)) (q (w 0x3792352c3c91831 0x2df2353c7cb155a 0x2d0a252c4a50a72 0x383c2a7468d8d1a) (w 0x227432582e08d5b 0x4041db8b928d7b 0x1b9e32782e08d8b 0x1bae44e86e98c96))))) (q (q (q (q (w 0x1c8229ec53d1121 0x135c44d41298252 0x22ac32788ab0dd6 0xb8426b889c8de3) (w 0x22ac37dc4ad1856 0x2e145958c048e03 0x35740f2470381be 0x143429e87031722)) (q (w 0x6dc239870517ce 0x182411288a5112a 0x1ddc3d786d508ee 0x1c0444c8b350f5a) (w 0x22bc28d85251156 0x31140c681f08a7b 0x1c8411c86a48e07 0x213c57581c903c6))) (q (q (w 0xe0c20f84928d4b 0x1bf40ae441f872a 0x2a5c2bd823d0772 0x124c10082210292) (w 0xd4c1af817b0346 0x1bfc3a4872f083e 0x70c56886c70de6 0x4dc45288951126)) (q (w 0x1ebc39584410836 0x1ddc3a087a50efa 0x203c45186670f5a 0x5240e88ae08293) (w 0x114c22f86a70d4a 0x13ec1e083dd07be 0x1eb43a086630262 0x127c256853b0cce)))) (q (q (q (w 0x2ec60c80828293 0x18c42ea85ba8107 0x19fc45686930c5e 0x20c0e888310a52) (w 0x4dc1ef845d08a6 0x57615c86f1087e 0x2dc1c8825d0cf9 0x119c6fe88ad0176)) (q (w 0x14a441788910cfe 0x2de004880f09ce 0x2ec29c849107a5 0x2dc41881d10342) (w 0x1741f3805300b6 0x10fc35382b902ba 0xf0440786f11132 0x199c3d687770e82))) (q (q (w 0x193c33f82e0816f 0x1eb43bb889d15ce 0x1a7453841a38cce 0x22440e8878d0176) (w 0x14a45f38c631062 0xd4c1f380530b8a 0x68c56880b702ba 0x229444a880f036e)) (q (w 0x10fc3bb87af0e3a 0x1bc444c86a70572 0x22bc33387ad0e82 0x1f1205bc8ab0782) (w 0x23456d80b300a6 0x1f14041415d887e 0x5440cc41a3887e 0xf4c417883113de)))))))) (q (q (q (q (q (q (q (w 0x16c05d84670922 0x75c0ae81a300a6 0x10fc35382b9016e 0x4dc42786f11132) (w 0x1eb43bb87410782 0x2d2c45588af0cce 0x1e943be83c11146 0x2de45588af0cce)) (q (w 0x68e407834704d1 0x20c40e88a95036e 0xbf2110c8af10c2 0x109c14483410436) (w 0xdcc2fd821b8146 0x22a415c8835047a 0xb8444e83e30442 0x20c40e88c2b115a))) (q (q (w 0x1ddc09b884f10c2 0x2dc37888990d4e 0x22bc33387ad0e82 0x30c444d88ab0782) (w 0x7441b9821a8443 0x86e2fd823d0572 0x1d245988159034d 0x176c1d58d5309da)) (q (w 0xa8c317801b1142 0xdc448846705d2 0x20c427381ad105e 0xae441a85fb0436) (w 0x229444a88a9071e 0x1b541be8137109e 0x1ad435387770f5e 0x22bc33387ad0e82)))) (q (q (q (w 0x153201bc8ad1156 0x7440d181b70a7a 0xdc25384771062 0xb8444e83dd07c6) (w 0x22643538777115a 0x1eb43a080b70de2 0x22ac1e088af0cce 0xde1108c311136)) (q (w 0xe1c04d813102e5 0xf8c5d3826905fa 0x2b9c0c941a383ae 0x18403381a3113a) (w 0x20c41fb83fd0746 0x229444a84a708ee 0x1e944e38137109e 0x1ad4618889b0d4e))) (q (q (w 0x199c3d687410782 0x2dc3788899115e 0x143440784ff1156 0x4f20c9c221006e) (w 0x81c2618a5f06f2 0x225444e8ae710b2 0x1e944f189c7114a 0x199c3d687770e82)) (q (w 0x1bdc3c7824e827b 0x1c820d1c4690a86 0x5ca0d3ce430e26 0x26c19980890252) (w 0x26e0eb884f034e 0x18404d882f1061 0x4f41f181a307fa 0x143427f880f0326))))) (q (q (q (q (w 0x226c11086b5006e 0x1bc444c86a71862 0x1d043bb80b70ada 0x199c3d287ad13c6) (w 0x229444a88af1156 0x14a41b240378782 0x229444a88af0137 0x2de01b88930cce)) (q (w 0x20c0518a7f184d 0xfac427854d08ce 0x20e14588310392 0xfdc1d18ba70a61) (w 0xc5c52480830a86 0x2dc41881c9034e 0x1a9c3bb81c3026e 0x199c3d687410782))) (q (q (w 0xf8c45580371126 0x4a65f985308107 0x1bdc3c7824f115d 0xfdc60184770a86) (w 0x22540948b930746 0x15b40e1884f114a 0x1ad43bb87a513c6 0x199c3d687410782)) (q (w 0xf8c45580371126 0x30a4041880f0a02 0x4dc2a084e91156 0x371c260408387d6) (w 0x2245c98035076e 0x1bf41fd413d8392 0x2e4c5f383a31736 0x225418b8b71115e)))) (q (q (q (w 0x152c3a083c1114a 0x193c44d83e308de 0x1eb43bb80830a9e 0x224c0e188ab0cce) (w 0x142041c137006e 0x188432688a10016 0x194400d81290106 0x193c44d884f07c6)) (q (w 0x1af401b88931156 0x107a041c8ab0c9e 0x2b4437f83130d0e 0xbfc11b82808253) (w 0x203c08184cd0b8e 0x226c170889d0252 0x193c2bb8b790036 0x213c45288950ca2))) (q (q (w 0x1df43d7872b0782 0x199c3d687770f4a 0x145c45688311126 0x70c09b88af0a36) (w 0x1d0435380831146 0xdc44986670f5a 0x172094c0b70782 0x424331817b0292)) (q (w 0x794457835300a2 0x226c37f8b85083e 0x229444a8a1b0a02 0x228c1f583c1026e) (w 0x1df43d7872b0106 0x227405b88310f4a 0x10c44548cf30dce 0x4a42a684690a96)))))) (q (q (q (q (q (w 0x199c3d687770386 0x18c03380371126 0xd4c22d820a80a3 0xf240478d451aa6) (w 0x2ccc05d80b50516 0x184028880f0392 0xfac041843f109e 0x1d0435387af0e56)) (q (w 0x22b405b88310782 0x10c445486e7113a 0x70c094854d08ce 0x224c33387ad0eee) (w 0x2e4c44d4051806e 0x51c1d180d7095e 0x4a42a5805107f6 0x70c1e086e7113a))) (q (q (w 0x1ddc3a087af0daa 0xdc44986670f5a 0x278c66a40378c96 0x40c00d40518f4a) (w 0x20e29d8d5280bb 0x186a05ac2bf0035 0xe0a05bc5ef16d6 0x1e6c3d7872b1c5e)) (q (w 0x144aa41038f56 0xbcc37341299346 0x1ac20a4c67103d2 0x166457d417385e6) (w 0x15d414b417b878e 0x278c0a4861719aa 0x12e43338afb0f4a 0x14c20a4c09112a6)))) (q (q (q (w 0xcb46ba8bdb0672 0x12e45fb85a70d22 0x64c2b486168327 0x226c2c889590952) (w 0x12e44a981490b2a 0x226a0a4c09110d2 0x5ce0488bfb02e6 0x4dc0a481890269)) (q (w 0x16740678b028313 0x6940da82170422 0x80430782d905c2 0x17a40c0858512b2) (w 0x31ac66a85a70782 0x2a143e1887704fe 0x23c438d871d0ab2 0x62430b835d05ba))) (q (q (w 0x21a425c86710b1a 0x244577883f0236 0x33e09b8149026a 0x60633382a50f49) (w 0x1e940c081730b71 0x12e40a480cf0cce 0x6d40708248819f 0x5ce55b81e48293)) (q (w 0x6a0c0c3490035 0xb24083418985aa 0x3fe07f801a820f 0x6a07bc0f70035) (w 0xbac00d419385a2 0x69e16483508347 0x6a0f2c2bd0035 0x7cc00d41e9866e))))) (q (q (q (q (w 0x81e16482fa83e7 0x6a105c34d0035 0x2a8400d421b9472 0x93e53a801a8443) (w 0x6a12ecb390035 0x2d9400d427f974e 0xa8e5c5801a852f 0x6a15cc7550035)) (q (w 0x2fcc00d41fd83fa 0xafe1648d1a857b 0x6a168cd710035 0x375400d42d590ee) (w 0x94e164825285b3 0xb02066c2c90199 0x2cfc00d42c18592 0xba616486b085c3))) (q (q (w 0x6a12ac2550035 0xb2409a41a98352 0xbae1648dec826b 0x6a0fbc1f70035) (w 0xb243a942f38696 0x2e005801a8593 0x6a0c5c18b0035 0x170c00d42fb8afe)) (q (w 0xc4e245801a85fb 0x64200dc2cd0035 0x2a9459342cd80d2 0x80c1478a28865b) (w 0x19c1d3832c8407 0x28346088a3101ca 0x165c4e489e30f1a 0x11dc66c851b0a4a)))) (q (q (q (w 0x34fc441432d8bd6 0x1e5c1c08b250c2a 0x149419687230ede 0x80c3df8cd90526) (w 0xd742f585970386 0x244420420388ee 0x7a40c4432d907e 0x3714482433383ca)) (q (w 0x119c23e8da8866f 0xce407787da8673 0x3be0e5888508fa 0x278c6cc89df108d) (w 0xd2668888048683 0x28ba0d7c1cd035d 0x199a1a5c47f0d26 0x13544b7434d8b32))) (q (q (w 0x2441ed435192fa 0x1f6c59d8b5686cb 0x18fc14b42398472 0x82c02e818b0452) (w 0x8a63018c748317 0x15aa0fccbe503f1 0x1efa1bcc5b703e6 0x236a1d3c295038a)) (q (w 0x2fba1d5c4bb0bf2 0x175461343b78a42 0xde632883788793 0x17fa0bac17510fd) (w 0x33b21edc4a30942 0xf7e26f84d70b4e 0x1d620c80751b3d 0xff62ea84d719e1))))))) (q (q (q (q (q (q (w 0x2fdc17dc2fb120d 0x201c32882d1132e 0x17541e483fd0c96 0xde41ef84e30762) (w 0x25c21bcc7010762 0x1a121e4c37909ae 0xf261e4800506f2 0x135c46d80050611)) (q (w 0x68c06443098792 0x32632884d70612 0x22aa184c87912d9 0xf7e47483c98346) (w 0xfac4f889050612 0x3244bd84d7095a 0xc260648df909be 0xc221fecdf91209))) (q (q (w 0xd4c2a244198cae 0x23a417583410702 0x1a0c4dd803b0e4a 0x2804384870b17ee) (w 0x17344ca89b30c7a 0x26c42ea82530ac6 0xec448281c30832 0xfac4f885b309c6)) (q (w 0x25b426f897b095a 0x79c18484d70192 0xa1c3498d9085d7 0xc2406485b31a02) (w 0x26c2175c2eb0762 0xbac06489d70832 0x70c71b40c98762 0xbae2718805120a)))) (q (q (q (w 0x8d2184c0c71155 0xb2c30c824b1a26 0xc0c3ac87090f2e 0x172c2ae85eb019a) (w 0x94c34189950cca 0x79c1c986970ce2 0xacc059823102ee 0xc2423384051156)) (q (w 0x16402d84f311d2 0x67c2908109025a 0x26cc0cc80d700ba 0x8e40a8887f13de) (w 0x354038834307b6 0x26ac1d8822b013e 0xdf40d2899f0192 0x7043ed854105d6))) (q (q (w 0x6dc41481ad108e 0x25b427188051c6e 0x1e4134405989ae 0xf54184405b83d6) (w 0x16c03880590906 0x69406489ab0456 0x211c0e087db05d6 0x38dc0db8829035a)) (q (w 0x20a442b84e3100a 0x138c4028e37036e 0x2804080858880b3 0x162202dc3b110ae) (w 0x101c52d803110ae 0xedc4d9403180b6 0x18402c846b08fa 0x26ac018882901c2))))) (q (q (q (q (w 0xc627188050192 0x23a418b811b15b1 0x68c14a858905fa 0x22ac235807d03e6) (w 0x138c40280c91356 0xc4482806100b2 0x16c232870080b7 0x135c4b640318062)) (q (w 0xc671b803100b7 0x1ca43bd82cf07f9 0xf3428c86d30daa 0x24ac474811b1762) (w 0x26541e48805133e 0x1740c988291c8e 0x25b4271805901ae 0x1c606489ab09ae))) (q (q (w 0x280445581f30d71 0x1c671b83b100e2 0x5d434040799a02 0xf5452c8dfd07b6) (w 0x36bc6c080a906ee 0x324115869b16c6 0x1e471b85410062 0x211c17782130b6e)) (q (w 0x42408d811511d2 0x1f625c84e3100a 0xf043bd8c9b018d 0x1f423a84c50daa) (w 0x1c4072803100b2 0x1edc71b84e3100a 0x1f6455801d10ae 0x1dec2a684670a3d)))) (q (q (q (w 0x16436586d5138e 0x2412063ce370062 0x35619180cd85de 0x52c18383950199) (w 0x5bc04a84f10db2 0x1b843bb872502d2 0x354165870f0e16 0x51c4748023003e)) (q (w 0x24ac0638d771076 0x22ac0728003133e 0x38dc402807d1052 0x3244d5805900e2) (w 0xa4165400389c6 0x7e36e870b02d2 0x16c71b8de30005 0x1b2c4e38e4c8007))) (q (q (w 0x25b471b80590282 0x424271880509ae 0x1f041378b308047 0x29443b78a8519e6) (w 0x14842f58759097e 0x1e7403a4029879a 0x22ac1d8822b0b6e 0x1f6c2338e330686)) (q (w 0x38dc02c8ccb0a9a 0x201403c80c91356 0x26ca02dc76f09c6 0x42401180e10052) (w 0x1644cf892b095a 0x3244d58e370ce2 0x1e40388253132a 0x135c4b684e3100a)))))) (q (q (q (q (q (w 0x8dc14087da8047 0x2fdc6d78ccb11d2 0x8ac4d9869b0a42 0x3244d58e370a82) (w 0x135c4b68253132a 0x8c271880500e2 0x1d603c89050ede 0xab450084ed00b5)) (q (w 0x314462a83cd01ae 0x211c08a8523066e 0x12b40b0885700ea 0x1644cf892b0762) (w 0x3244d58e370ce2 0x25b403c8253132a 0x24143b786cb09ae 0x16e271880500e2))) (q (q (w 0x51c1788119067d 0x20a407083230282 0x24ac1f5890500b6 0x2014001807100b2) (w 0x26ac26b896d09c6 0x16e36587230192 0x148404a8d670281 0x267c49580e11366)) (q (w 0x2014001807100b2 0x38dc26b896d09c6 0x1dbc36580c91356 0x28407788468007) (w 0x390c01481eb022a 0x38cc0eb84ed0686 0x15343ed846d055a 0x26cc290854b1996)))) (q (q (q (w 0xc4148857068e 0x24ac256876f00b6 0x19c40188059133e 0x265406489ab1c6e) (w 0x201403c807104a6 0x8c26b896d09c6 0x38dc66189b28007 0x94c4ca80c91356)) (q (w 0x138c402807900e2 0x8e4f184d712da 0x13b41a140038006 0x12b40b08e331662) (w 0x21fa014c6710192 0x2401483db020e 0x138c611845b0022 0x119c23681b90612))) (q (q (w 0x33cc665854d0fb6 0x145c011876f0a96 0x135c4b682530006 0x1c471b854100f2) (w 0x20144cf80590062 0x32427189ab1256 0x1c0c3bc8d528007 0x1baa008cc4503e2)) (q (w 0x124355402389aa 0xc660882428053 0x892024c47903f5 0x14e404140118022) (w 0x199c5d18b9c80b3 0x1ba4008889c80b7 0x40401a8c248023 0x2c6203ac6e9113a))))) (q (q (q (q (w 0x2e45fe85db0562 0x153404788a908ce 0x13ec28b80590862 0x1c84008809f006e) (w 0x20c45758b330392 0x22943d6809b0eee 0x226424f8895109e 0x1f9c0e18075115e)) (q (w 0x227432588ad09b2 0x1d6011889f0dd2 0x199c451800b03e1 0x1d403cc34d0ca2) (w 0x136417f40759132 0xb4a03ec6e9113a 0x307459985170022 0x1eb404d87771062))) (q (q (w 0x22bc24f8895114a 0x1f9c55686630386 0x227432588ad09b2 0x1d43e584790dd2) (w 0x227c44c837d00fa 0xdf403e80790046 0xe3c0fe40759132 0x192c4568b350ca2)) (q (w 0x1ec402c8b4080f3 0x95441887cb076a 0xe2411284a7161a 0x1a4c1c783a30722) (w 0x227c42781fd04fe 0x227426c87e70046 0x22b444983470dd2 0x1e43d687410c96)))) (q (q (q (w 0x194444c88af00ea 0x22a41c78a2e80eb 0x192c456847f06fa 0x226429e843080f3) (w 0x227c03a880f036e 0x194403c407d8046 0x224203ccc2500fa 0x19401b851709f6)) (q (w 0x129c2d084311062 0x172203ec1b7114a 0x51427d869d0a2e 0x224436a87771062) (w 0xdc3d787ad0136 0x2254452866700ca 0x6c3114083836e 0x311400885d50cbe))) (q (q (w 0x194432588ad03e2 0x224c457807d1152 0x226403a880f00f2 0x227c374889d093e) (w 0x1340ff40118046 0x364041813b0246 0x1eb43a080d701be 0x127c03a880f00ca)) (q (w 0x199c04d86e9113a 0x22bc03c88930022 0x8c44f8899114a 0x91c122401b912a) (w 0x107c341859b0cd6 0x87c10c88a3049e 0x22c37f87211342 0x176c05f846907e2))))))))) (q (q (q (q (q (q (q (q (w 0x164091854d0922 0x19c55680630a2e 0x13ec098817300c2 0x1b1c00d814715a2) (w 0x1b543be87771062 0x1eb404d88910e56 0x19401b87af0f4a 0x1f445480110cce)) (q (w 0x1e44498651115e 0x225442788a5036e 0x22b4374889d093e 0x8c44f88990c96) (w 0x1f9a008c075101e 0x1ba444e801109b2 0x3362008c8ab0df6 0x8e0e1801b88ee))) (q (q (w 0x9d2008c0111895 0x3fc0c140378932 0x278c05b40598112 0x1d63d5879b0f4a) (w 0xd9203cc16b114d 0xd741ca407d8cae 0x257c00289b28107 0x22e26d89710122)) (q (w 0x25b425680910899 0x1440240958122 0x13943fb8055016f 0x3744ad40c789b6) (w 0x22c067844c819b 0x136c0ad84db018e 0x31e23280108117 0x42045c4df0115)))) (q (q (q (w 0x1441440d58536 0x26ca077c0e102ae 0x273c32889f306d2 0x7640ea83ab01de) (w 0x13841be8541034a 0x26ca083c4d505ae 0x239409f413b858e 0x119c6d185970fb6)) (q (w 0x36945ec85571356 0x26541e3813b108e 0x25b4414811b04a6 0x106c208808b128e) (w 0x41c26a869509c2 0x4fe29b87148277 0xa8209dc6510275 0x26ac2338da311ca))) (q (q (w 0x2654423825b061a 0x26cc08d825315de 0x19444a3888512da 0x106c208808b0276) (w 0x4ee26a869509c2 0x19444a38c5d12d9 0xd4c16e871b150a 0x16041d58e3506ea)) (q (w 0x14dc230845b007a 0x155c2ea855f0a2e 0x271401c8487077e 0x345431a863d0306) (w 0x11146548cab068e 0x41c09d80d701de 0x104404582d709aa 0x1fda01cc69509c2))))) (q (q (q (q (w 0xe4402800509aa 0xe6328840909c2 0x1022083c08b0459 0x546328813b89aa) (w 0x165c4ca89f90269 0x41c1be89ab12da 0xa1a0abc65102a2 0x163434a815b13ba)) (q (w 0x2654270813482d3 0x56c4b689890b26 0x19440a8815702d2 0x340a083c039020e) (w 0x4434a815b13ba 0x546328813b0072 0xa9c42389f31bd1 0x25b44d9806b15de))) (q (q (w 0xdf42a086810cd6 0x66c3288151007a 0x368c472406b8d2a 0x145c36585570286) (w 0x26541e38a6518ca 0x4d44a389ab01de 0x22c34a811b071a 0xd1c20a865102a2)) (q (w 0x19444b689b300d6 0x155a035c651100a 0x211c28b80a3093a 0x26cc14482c714ca) (w 0x26ac1c683870c02 0x251c1e384510402 0x20a400882a7132a 0x4d4083808b100a)))) (q (q (q (w 0xcd4655865112da 0xd0c33486811636 0xf434a803900d6 0x194420484d502a2) (w 0x1ae270895a8073 0xe432884dd012a 0x19340ad4039818e 0x2dc3fb408b86d6)) (q (w 0x89a04ac08b09c2 0xc2c02b8b6b00c6 0x1c8c3e185dd028a 0x1c6c4e4871d0da6) (w 0xd7408d82d70196 0xd7405bc2dd036a 0x267c48289b31052 0x3be0fe80050236))) (q (q (w 0x3bc083c34512c5 0x25604580950072 0x74c0c580b71051 0x2bbc28788470fb6) (w 0x26cc4d5811b06ba 0x14402899f120a 0x1a4404582f7020e 0x23c2045c039012a)) (q (w 0x340c0454095800a 0x22e008808b0ca2 0x15205bc5db0c5d 0x3be17482a505ee) (w 0x1e94002854112be 0xe404882410cce 0x256461685468287 0x1cac1bf83171072)))))) (q (q (q (q (q (w 0x22c008814306e2 0x90433387af0f4a 0x50e00280390122 0x140a1835d0a8d) (w 0x50e01c80910482 0xdc427c86910109 0x1443485990b42 0x34c1cc41518122)) (q (w 0x29f40588033043a 0x7cc16882f3065a 0x1f4c4af82e9023e 0x16ac0428959052a) (w 0x1443485410ab2 0xa2c01c80910482 0x15432882f6810b 0x2141b883c71966))) (q (q (w 0x50c3d2800507d6 0x22c00881510cce 0xa14077837080ab 0x154348895912be) (w 0x199c3d280050a82 0x904045801102a2 0xf3a02ac0390122 0x387c39140858236)) (q (w 0x163468f80108123 0x44c1b489ce81a7 0x1bc3db40ef835a 0x2cc08fc01100ee) (w 0x40409e40b38516 0x1fd40028300827b 0x7bc00841438c9e 0x15646a3801082a3)))) (q (q (q (w 0x5a6325880482af 0x420b5c5b50021 0x854008416f8346 0xfdc010802882e7) (w 0x193c46c402187fe 0x1fe03f80108053 0x61a0bac04d0245 0x50456880671656)) (q (w 0x5de3698777028e 0x60e61a81e113b9 0xb720c5c7b90d15 0x60c008419383ba) (w 0x25b20c1c69106c6 0x17dc0084199889a 0x16bc00841998332 0x1ce03980108337))) (q (q (w 0x420cfc2170021 0xfa440c41a383e6 0x75610880108373 0x23744a783791275) (w 0xc4c441d792fe 0x776177801083b3 0x26aa0f0c2bd0311 0x258a00dc9b30036)) (q (w 0x16842cf896b0332 0x165c2d089948333 0x7c61ee834283df 0x7ce2898e190ff1) (w 0x6ae42381ab1009 0x20120fdc2130021 0x15820ffc829036a 0x1892108c81d000a))))) (q (q (q (q (w 0x142d2421385b2 0x193c474421591b6 0x86658f8682842f 0x4210ec4290a21) (w 0x5ac0f5421f8462 0xe6c3128884844b 0x22246d68010844f 0xe6c11387b70c96)) (q (w 0x89e1d081eb1736 0x1edc1d082130021 0x84e323875103d6 0x552094c3650251) (w 0x19b42524155858a 0x8b620887788457 0x33a09fc1d3027d 0xf40fb40cf800a))) (q (q (w 0x7de1ae84aa807b 0x9e2118c1c904d1 0x3ac00f40a7814e 0x3ae1548010803f) (w 0x4211ac2ab0021 0xacc00841ed83da 0x94e15a80108473 0x4212ac5ab0021)) (q (w 0xadc00842698b6e 0x9d614f801084df 0x4213cc29d0021 0x1dc008407b80f6) (w 0x1be037801080ef 0x42106c20d0021 0x7d4008420f841e 0x88e111801083eb)))) (q (q (q (w 0x1472008c2f70021 0x68c2b3428589fe 0x89c1d08647050f 0x84e1098747044a) (w 0xa1a112c16b0acd 0x2dac023422782d6 0x12e402a85a68513 0x8d40a8821e80ab)) (q (w 0x2d1c20084d28537 0x15ac2b283af0c6e 0xa762b583b316d2 0x1b2214fc16b0c59) (w 0x17c42bb42a18a52 0xaa60178a2e854f 0x251c4b683c70875 0xace362895a8557))) (q (q (w 0xad62eb83b50ad5 0x251c3ed88e513ed 0xaf608d84d0856f 0x23a428b81090501) (w 0x221463589b718ce 0x13c05c42c5878e 0x9542b2404f817a 0x1449b40b98ab2)) (q (w 0x15640fa8ad6858f 0x44c0c942cf84aa 0x9bc66d419386d2 0x53c6f787b685a3) (w 0x53e0ce81a1029a 0x1a2a0cec06f17fd 0x24ea0d0c35f0be6 0x16542cc89790192))))))) (q (q (q (q (q (q (w 0xb8a16cc975144e 0x3682172c2e50192 0x84a174c19b03aa 0x3e00780150032) (w 0x23d401c833d11b1 0x5ac0d1856a802b 0x234075825e8033 0x5442b242eb82a2)) (q (w 0x1ec32342ef8bc2 0x2ac4a0407380e6 0x2ae58a840e80f7 0x1faa178cd3f081d) (w 0xbde0e182f382de 0x2ec04780a10685 0x121c1a1404f809e 0x3a027c04f091e))) (q (q (w 0x4c10940a1814a 0xbaa006c017001a 0x6dc23940138bc2 0x97c21a849a802f) (w 0x97e04680bd08b2 0x72404680eb0179 0x1bc09789a0817b 0x3322175c3e3033e)) (q (w 0x28cc64b42ff8872 0xc0600684eb03d6 0x333a181c1e514b9 0x1a46b24309825e) (w 0x1bc03b81ea8617 0xcd618a8492865b 0x3c109808f0339 0x5ac10f408f827a)))) (q (q (q (w 0x724047413d8346 0xcfe1758230866f 0x84c1d180f51725 0x134c1e083e3153e) (w 0x125a07ac49f0256 0x67c68e412b8b7a 0x7240ae84fa8683 0xe2c5c9415d83c6)) (q (w 0x336c05080ba868b 0x122400740a18392 0x2861378cdb0142 0xd7e2e08cd501f9) (w 0x32821b1c7370ebd 0xb8c2ea83699b7a 0x388a1b5c58d1b62 0x122405283ed0a76))) (q (q (w 0x29600681c90262 0x3e657b80f91461 0xdd629285ed0045 0x9221bbc5250c19) (w 0x282124c72b0d66 0xde603080a18392 0x28943e182631439 0xd7429285f50d1e)) (q (w 0x51c1bc87da86ff 0x17c466c43799bce 0x2de21c3c52508d2 0xbba1c4c77b0f0a) (w 0x17543418b190c7a 0xe360068a7f1312 0xe3e006869b1b5d 0x18f42fe8125001d))))) (q (q (q (q (w 0x2172092c6330c56 0xc8418c839181ca 0xe041c1804906f2 0x1cac36a8777108e) (w 0x1f0c3e0815f021a 0x2cb427887a105ea 0xd7430484ed0a36 0xe664a381c3040a)) (q (w 0x29b4190890f0615 0x14a467b80ef0362 0x18d44dd439b8386 0x42439584d30702) (w 0x23945ce83310e86 0xa7c24483d30fb6 0x2ccc5a387b30bfa 0x98413a839b108e))) (q (q (w 0x26240b585d5071a 0xab4212842b0cb6 0x26541c383991662 0x24ac4cf81610ce2) (w 0x251c30481c3093e 0x26cc1ae84d9100a 0x2a3a156c65d12b6 0xdfc3b4854d1a7e)) (q (w 0x2cc428a852508d2 0x98c1c8437f86ba 0xde402483210632 0x1ddc42383810706) (w 0x43408b872b0daa 0x29cc3e187c102be 0x146c59684f105ea 0x251c30481c309da)))) (q (q (q (w 0x1d34269415f86ba 0x1ecc5d783dd11ca 0x197c4a38b33168e 0x6c4133839a8723) (w 0x11bc1c888470d1a 0x57c1bf84250856 0x267c0b08671055a 0x18240e1849f1256)) (q (w 0x136440289471366 0xa9a156c65d12b6 0x91c6f042a7878a 0xe04423859b0262) (w 0xe66006899f19ee 0xc8469f859b0ce9 0x66c1ccc1730732 0x1cac3be82a7132a))) (q (q (w 0x1d142a6877b0ede 0x145429284690ed2 0xa9e495899f1662 0x1241908319008d) (w 0x1cac3bb83810706 0x146c59687c30f82 0x9bc05283368737 0x11e45dd40a595d6)) (q (w 0xcde4a387db11ca 0x1ef4395877f0a05 0x267c596839b0f86 0xdec6fe43a18c12) (w 0x18b457a866b0bf6 0x176c24882b31376 0x66c0b983c30f66 0xd8467b83a1132a)))))) (q (q (q (q (q (w 0xcdc13780a5108e 0x26cc0e184ed0a36 0x1364402894706fa 0x17cc023437b92b6) (w 0x33641908319015a 0x14a467b81b1066e 0x340a023c1c3133e 0xc243db8101006a)) (q (w 0x2ccc5758b470f66 0x2b64ad8663093e 0x2b44238361008d 0x26cc30484d9100a) (w 0x99c138404792b6 0x33641908319015b 0x14a41b08cf70362 0x26541c881b1908e))) (q (q (w 0x1094215846f008e 0x23a41bd82a70816 0x5843388947055a 0x136440281c3093e) (w 0x19744ad89b30c12 0x9c60018d02808f 0x15343b789e31abd 0x2652153c4690a4a)) (q (w 0x1dec39582a70732 0x11a43b487450a9a 0x2cc428a88e90a4a 0xab6495899f06fe) (w 0xfe21bdc5290cf5 0xe042b9872714d6 0x2da21c8c35d14aa 0x134c6508563007e)))) (q (q (q (w 0xe444dd86350c7a 0x18b424483d311ca 0xe342ea82750bfa 0x127c4ca85931312) (w 0x251c4d984d9100a 0x1ecc5a3858d04e2 0x804313403f9666 0xf741e1865f11ca)) (q (w 0x2d1c3d9803f175e 0xd741bd88471666 0x70c13889b3093e 0xfe2c684d9100a) (w 0x134c2fe84530c59 0x2ccc0988b470f66 0x175413a87a3108e 0x127c2c98989071a))) (q (q (w 0xe46331858d1366 0xf0c3d98b330361 0x23a41c8899502e6 0x1094215846f007e) (w 0x251c4d986090816 0x70c13880470b1a 0x19744ad84d9100a 0x3cc2088390807f)) (q (w 0x8ec3ed864508f2 0xd4c1b08847014a 0x1754130820d0736 0x267c2c98989071a) (w 0x9c44a389b30c12 0x163426c88050386 0x2bcc6fe41b189da 0x61467b89bb04e6))))) (q (q (q (q (w 0x83600689b306fa 0x8dc069863d073d 0x211c5758de10426 0x176c1598af5041a) (w 0x26540b983c30f66 0x13b40af88e90362 0x11c2c6803f055a 0x19c44d98271128e)) (q (w 0x136440281c302c2 0xfe006865d12b6 0x11e26c837d040d 0xa2c3ed815d108d) (w 0x1efc1d385170a52 0x17ac4a381c30046 0x8ca011c00d132a 0x14541c487450e56))) (q (q (w 0x29ac35a415d9662 0x185427d87990782 0x574212842f168e 0x23a40118361108e) (w 0x5844ca82030bd6 0x256c24f892b133e 0x8e4a384770386 0xb3c3ed831705bd)) (q (w 0x4245b4850f17e2 0xd0c26583dd09a6 0x211c5a38b331a5e 0xd741bf837b084a) (w 0x24ac4cf81610ce2 0x26cc34d81c3093e 0x1364402854106fa 0x251c23b865d12b6)))) (q (q (q (w 0x57632f803f1356 0x33dc53583631ad5 0x6c42387730bde 0x12e428b8b4719e6) (w 0x10944d58477133e 0x1cdc535875e82bf 0x33dc417872d0ee6 0x6c623b81c30a52)) (q (w 0x2ccc0f8c1f109f5 0x10ac0af81b1108e 0x12e41ba8b31084a 0x127c495899f02c2) (w 0x8c2b689470386 0x256c26c88051356 0xbac19b415f8ce2 0xacc59882130a4a))) (q (q (w 0x267c0b08671084a 0x256c26c88051256 0x6c45a381f08363 0xd844238b3315d6) (w 0x8c0ae88e902be 0x20140e1849f0ce2 0x26ac32e895b09b2 0x14fa011c9b3007e)) (q (w 0x1bc07a805f08c6 0x40409983e305d6 0x5cc1d18b930996 0x288c39b88e90ebe) (w 0x278c535865f0466 0x1dbc3b989950e56 0x153419b87c90ef6 0x8c20684ed0a36)))))))) (q (q (q (q (q (q (w 0x150425c894708ee 0x136440281c3133e 0xfc4d5865d12b6 0x131c52540239366) (w 0x132c3db834502a6 0x7542c383dd07c6 0xb3c2ac838f0cbe 0x8c2c68df103de)) (q (w 0xfc4d584d7128e 0x15041be895b093e 0x5dc39440238cba 0x1f1a01fc1bd0106) (w 0xa7c31e8607057e 0xdf4681816b01e6 0x3d41168d0281eb 0xcdc2ed849104de))) (q (q (w 0x145c5a385390a76 0x33d42998847037a 0x3d641489b30972 0x9bc11a81db1c45) (w 0x175414f4101801a 0x1f1422e8d030267 0x211c47484fb07ce 0x1a0a0a9c8290a66)) (q (w 0xa6c334822b034e 0x340c0b585d5068a 0xb2418481fb00a6 0x150421f810102a6) (w 0x23a427d81310cc6 0xdf44a380e1007e 0x127c4cf892b0646 0x20a44d98533108e)))) (q (q (q (w 0x37840ab8d028203 0x4040cd815382e6 0xfc47480f50262 0x12e467a84d901c2) (w 0x211c191892b133e 0x251c41489b30a66 0x21a07ac4d7001a 0x5041f786bb018a)) (q (w 0x1b5437182490466 0x1dec03180670e56 0x355c0de854d17de 0x21e23b832301c2) (w 0xf04535865b0e31 0xbe427d87310e4e 0x23a4043851717ce 0x3844a3803f08ee))) (q (q (w 0x267c25c8cf509ae 0x127c0de83231256 0x26cc299884712b6 0x256c41480f51356) (w 0x35f4111823a810f 0xad407981510c8a 0x14ec2ed865b1312 0x342c68b470a72)) (q (w 0x3cc0a9810081e7 0x251c01f88e90262 0x33d426b84d901c2 0xc8c495899f0972) (w 0x26cc29988470b1a 0xb02079c00d1052 0x23a45b48d7d02e6 0x1a6c299803f108e))))) (q (q (q (q (w 0xb3c2ac82ef1366 0x251c0f78df10cbe 0x12e467a84d701c2 0x24ac4cf854106fa) (w 0x26ac2c688290646 0x7644a340f5801a 0x4064ca81ef0b1e 0x256c04380f301e9)) (q (w 0x8c41485070a16 0xc8c04880828047 0x8e0118d00810f 0x4a048c53b0e2d) (w 0xec12f4013869e 0x6740a6832d0426 0x8dc0e485c702fe 0x3404680eb069e))) (q (q (w 0x25ec26a895a8077 0x33d2011c65d0046 0xb42079c1370972 0x3cc20440f580fe) (w 0x30d42ea812481e7 0x4c613c8d72824b 0xe4a0a6c5eb0315 0x211a0a8c1cb06e6)) (q (w 0x23a40a881538d12 0x3544d5847703ba 0xc6d782a9128e 0x340c0068905068e) (w 0xd410940d58046 0x2f3459840358996 0x145c28d85250612 0x127c256892b133e)))) (q (q (q (w 0x2394175899482a3 0x251c23b8bef0f92 0x27bc724808e82af 0x4c11c832d02bb) (w 0x57e0068b330396 0x4045c980911a5d 0x5445f7833701ae 0x23944a38477093e)) (q (w 0x5463ed81c10006 0x177c4f78b47029d 0x54431a86831892 0xd4004812f02be) (w 0x19c40e58b330e26 0xc4d5834702c2 0x7744748153001a 0xc4a38477120a))) (q (q (w 0x8c06a802f1356 0xec0ae400992f6 0x1c4c5998239065a 0xd600681cb068e) (w 0x132c10988011725 0x260048d0281ab 0x30d40b586690249 0x34017883504a6)) (q (w 0xb601683ac805f 0x1a1c16d864905b9 0x2f942e986ed0bd6 0x17bc2e941258a4a) (w 0x932092c525024a 0x18443a483670bda 0x1a436a81411656 0x2fbc040877b00ce)))))) (q (q (q (w 0x49623b81250a9a 0x1cfc165802d07f1 0x51c13086d1063e 0x2fc0aa869d048a) (w 0x134c39882130782 0x145c5f28be71a5e 0x3840db849f095a 0x912016c00d0cbe)) (q (w 0x84c0a7c0a302aa 0x8e41758e49086e 0x2fbc03088e503a2 0x2da417789ef005a) (w 0x163408082cf0ab2 0x1e7c3e0870f024a 0x267c48281770e36 0x3840db86711256))) (q (w 0x251c4d584770ab6 0x23a4006897b0006 0x20a4280850b03ba 0x2414017897b0012) (w 0x38046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,344403809019161198057830393798013672136729),(2,139102516093015),(3,207993875794555023565875363844),(4,42041379158827780440215521950244970521),(5,127008962437172),(6,163),(7,14631420108),(8,1253428),(9,1139536611417235601),(10,1139534415010627648),(11,12987016787980898770969),(12,1085497267937902644),(13,594247490690291567888723066912),(15,126032730542822310992363525),(16,8296317647994327530687072294838290),(17,968339896823980085),(19,693328631907169929454030012421),(20,116560447348790),(23,9335137994714263781440),(24,3456759796463128546016421143241575382460186628),(26,344405636707655402318668566805785919799441),(27,9445818456959444312209),(28,139103321989175),(29,626470203692621456915219849361),(30,594281345004146896826260308020),(31,172881056634355380324332343279085395582996),(32,59243416400319521383055493),(35,968391030087360565),(36,12986944728737325260817),(39,4868335443787030466444542472159367),(40,1697926885889548343),(42,9334597489634342150199),(43,11806488200064608370720),(44,6936696433976565342260),(45,36573843402999164714557457),(46,117108525670452),(50,2576165633193640785307732891901977),(53,123705326764116),(54,8486403099393105141824),(55,9731907719),(56,1031441426146066484),(57,84122438541365),(58,13909417050859064918063),(59,9731907717),(60,96718530149646271223537696),(61,13577884612119143186529),(62,5839167541),(63,10268844169),(64,1720444882952609847),(65,96718751479049958212427805),(66,38387195193896964582727705),(67,38386973864488878742085661),(69,9335079445721493610551),(71,296761951278108397080923279778036466204817),(72,8449613206687674048671),(73,10330505479785952755729),(74,139103522725975),(75,70126146921143557438939268),(77,113945944449108413187104799),(78,14462598659850004193286),(80,8892312515668482334856),(82,4888600521324803016053403447173265),(83,557135586046667267725002342535),(85,2292174755704676234238833057022001),(86,33854018585804027250221100),(88,116561655931021),(89,48362419886954710867836977),(90,12013690932),(91,77380587593335930254631088),(92,129757876101284),(94,7674624744820420255880),(96,138552693170260),(97,15302557780),(99,1581108),(100,132506520821961),(101,1491011),(102,15302557816),(103,76471974253766605508370457),(104,8855337975369738035254),(105,1040455773166035049),(106,594276206478946558371402236038),(110,15301804117),(113,702645112807268373),(115,13023815693936053395461),(117,11879686289),(118,25388475337673277540737030),(119,4685909874124731392020),(120,999886538988003475),(121,118207768625205),(122,8892253969423082397841),(123,117107988783156),(124,4259615213976105121872004117032728697103548447),(126,876598),(127,86321663090740),(128,1035945020337561705),(129,7646782891502649991184493312344096),(130,14363033720),(131,15302574166),(143,80274080735352),(145,212945636025492529259076435972),(147,2576165633193640807843323886100505),(148,68177841971287),(149,29233155004771096251301176074476658079882593640454),(152,6457081089159628685448),(153,9335137999664482746544),(154,1139537709519003701),(156,9076843046387409870887),(157,123709487513653),(158,8892362064610836152372),(159,1153045213557809297),(161,83571004596248),(164,96725429056282854917644313),(166,38387564223371075929112638),(167,626455996895608456873396805775),(169,47757255888257861594570777),(170,1139516821147476115),(171,2397602361156723594480598285942132679484055572),(172,14647012049144898576388),(173,139102583947384),(177,11806335077677747380245),(178,3468379739159299039239),(180,10201571352),(181,16175145189),(183,1499188),(184,9335052420825128099997),(186,212947147625596995554257289220),(187,583945645280939089262663028902021004730388),(188,56826413324834500674486412),(189,4464575984432985858073),(192,103915459944500),(193,76473450434696401501757526),(195,65803925514002631188444720421774032925),(196,846774597487591476),(198,1085494519158989007),(199,14228103288),(200,10330415388002196004872),(201,572017629506822169),(202,1736829),(203,16913170556),(204,76472860089295312356294729),(207,15503515783),(208,1720444883556638767),(209,15369281588),(212,76473007244405440105750580),(213,711652312061845537),(215,77380144799411770892738717),(217,279804977834523933116106801160),(220,8412616103307057635356),(234,15503581351),(235,596756318203687296702586978376),(239,9335137994716479037604),(240,527422607731875327527758118964),(241,549710363957796167558068674705),(242,12550823988),(244,103916399468596),(245,131951194325124),(246,11611185285),(247,126451421356105),(249,1008892088639037473),(250,15369281669),(251,38386973733881740769042454),(252,36998185298977635240150162691437845901240288247840),(254,1153060607123234868),(255,702645112807104545),(258,3800358072195683131399),(260,1324114368627269638),(261,139100905775156),(263,11745419399),(264,1139528363938881564),(265,9798992004),(266,1139528365683712054),(267,12214509622),(268,9335115476716328812708),(269,1153060609606262836),(270,2150173130585465956271489454456860),(271,1044931881714614408),(272,851275997957562420),(274,1085493419445878948),(275,1085493419445878836),(276,38386973733878989976682516),(279,117661972496408),(280,64382236586409380491083889),(281,1000352270494138392211066626080),(284,12953460881),(287,1076465876877131958),(288,9335016377178527531072),(289,32040297616812779986280454),(290,102266259734690),(292,15975173130948329078804),(294,61146779990770191806619569453269368848),(295,1139514621251829812),(298,15638257893),(299,8194885795656482901271741005561885),(300,15301812248),(301,9335137974920974426269),(302,968361341596360756),(303,326708294684930341953505692676495208751240),(308,15638241481),(309,1052357243690982083009507156015),(310,13208440776058034905161),(311,16174686353),(312,117111478222901),(314,16174686383),(315,549703412597462412191520178318),(316,11879702673),(319,968391031027638324),(320,549700692145365843257385468049),(321,10330505474288394600455),(322,12987070831177366765599),(323,1044961022799544372),(324,945824577541351380459794563088),(328,11806479192864682352657),(331,564565040962561218605871243316),(334,4787223139858958855254753529815160),(336,38386973855481679487164441),(337,9445872479810115239988),(338,15237582609869884022809),(339,4685936918815461416992),(341,846815671781787608762110173209),(343,10330613570575056158737),(347,812149117375392979105582989337),(348,1139542110049198132),(349,1396185707164606511),(350,869260704618848279),(353,29319845655362828647956497),(354,56827985787969369835217742328976973849),(355,9334953287748799856712),(358,10330505473189151449105),(359,127008962683013),(361,513186687580872898765867060572174262935560),(362,9335097462319832473652),(364,8486511197329034125408),(368,9445872472114070831156),(369,9298194951023394496617),(370,76171219002310186616430697),(371,8486403093895547002934),(372,1108018014988288175),(373,1040449722094067847),(374,9298240003512342618217),(375,1139538264443338925),(376,2150158270771006118245676865724462),(377,83566508015640),(378,572008833883758614),(379,5608247083309310836769),(381,138546787123252),(382,959370085729984564),(383,1135039063399112893),(384,334877730433886457107149781347821943931012),(385,9076816018191838306356),(386,1396149423549374502),(389,2271810634803806764752606127603721),(390,77379554427030319830114424),(391,8486403079601895841820),(392,9298239987019668201577),(393,1085494519158644788),(394,13208337187765825708079),(398,4611978784842451255318),(405,2150183033198864486649485104529412),(406,131951194415241),(407,307041168527758110209454997532),(408,257515709381282286892631638024),(409,842263300809064500),(410,67133275152251083079786674996017242141),(411,35727323035184733361435357503658655769),(412,435803256100726314392596783185),(413,9335137992517187002513),(414,139103321989303),(415,571993285771809712873462177905),(416,9076843046387410722951),(418,8449590688689537269908),(420,15302066200),(421,1139543212245393460),(422,206716307038281),(424,1135024212408008790),(426,309519165554746330809706455065),(428,1000352269977598010409147957277),(429,36573843402994766131421215),(431,210015244607553),(434,8322211925),(436,76473450484245894081773732),(437,596756619549725530060965748841),(438,1040457422434017446),(439,38387453349227657217417241),(440,1139537163924217958),(443,38387564173818284277743648),(444,381156298366783105652973658109584517308436),(445,4685909887870707163161),(451,38387195238936259928244256),(453,1031444175731146949),(458,11806353092076257116189),(459,548888),(462,2150116177182228783602249391816713),(466,633898146196763212205050273912),(476,6653432566578965862610439078215684),(478,954875284611965060),(479,1026932878649892996),(485,108202919607636518232317959),(488,15975452393708987047968),(491,96718751551107551914565649),(492,11806456674867552182297),(495,8053506100),(496,1080990367828877417),(498,15237582618668124790857),(503,8215069157966257656968425051930630),(510,8053588020),(513,10330469431197724491796),(516,14228062261),(519,15053020595190753755202),(521,12986944728737727979552),(523,13577312605488242360365),(526,16912416853),(528,14093884491595690663998),(529,1950128462002315286),(534,111225344864159681416372293),(536,4464621025928227135520),(537,1035937873914699881),(539,4868332964281059952614886513688712),(542,4888652519338559649412119413268620),(545,1139535514053419196),(549,99136086636478846428848196),(550,117661972242518),(551,13577312602189103489072),(555,435580207154399965940830382033066233430045),(565,110510113488912),(570,1261025489527685125),(575,139101174472756),(576,8486403077402872586264),(585,14905446628856040898589),(586,968361341193584766),(596,1139536064412590180),(600,4685765761687045275670),(601,9335133494965008072892),(606,125357748330568),(610,28412966809682178847457300),(612,279803768724151304958333386777),(613,1080981019094589574),(615,21103644608692608973194863281422131204),(616,12952993846),(627,572010482681241625),(634,140754468626620),(635,9335137996365679403184),(638,4685909893919564873760),(644,12987070831176427577376),(647,34154847921516098097430545),(659,131955623403632),(665,4685909879623765975069),(675,14228111481),(676,12987079838376689000521),(680,36574175444402937182822425),(681,1000352270494138392211066683424),(700,126458065264742),(702,116561655308360),(706,1071984270166769830),(709,123159530381408),(717,14905541226988472623148),(724,74357461270451130555687062),(726,314470926228504788307146055712),(728,1540300897656692758),(735,255041944922882352690147565590),(739,76470978287233507569860753),(743,1139533859148005463),(753,34155733464316877956636703),(754,62870046294216368882516103),(755,1135039063399170220),(770,38386973855493774786355225),(771,131407076245678),(773,8456241204),(777,10330469445491778330632),(782,231451358846998),(784,36573843402994766265679897),(785,1139543212379906212),(788,4169401060404111065105),(796,125354929758238),(800,10330505465492771381255),(816,25577460692159741781977912399438903222636397125650),(823,38387453493361539474243616),(836,4685909887870237401113),(838,4685968444011242053657),(846,14647043593583743614985),(847,11437553313091718209561),(848,125354795540508),(849,7932964730244871258176),(852,1823994134176776196),(854,29319845686869884097708052),(855,188574767759422),(857,3547445),(859,21763099804354644795244548),(863,3547409),(864,1769972931565568044),(865,10268639286),(867,12987079838376621506589),(871,3449113),(873,3514649),(874,3547417),(875,3318043),(876,3350811),(878,3416349),(881,3547421),(882,11806208974138932191257),(887,3350823),(889,14352044320389790793794),(890,1783483730447679532),(892,1819512527466643500),(895,14942340130748496445506),(899,11252991316006586122306),(901,3416373),(902,3449141),(904,257520848017045989605989679112),(905,7859159740101816459411),(908,6653432566578965862614287772098630),(910,3547447),(911,83567179104280),(917,3547457),(921,3318085),(922,117661167190113),(926,314470925933311835585707712529),(928,3514697),(932,14610298737421724516418),(939,2793793),(941,15791480342336852787280),(942,28412966787175725985407001),(943,6653437518339196800118881595760708),(946,11806488200064138469401),(954,279807698175895011507852148768),(955,3514721),(958,3383655),(959,3449191),(960,197370860912734),(963,108210962388052655999623236),(966,1396149973036507155),(973,3481969),(984,527422003268893459870018314374),(985,119860593524856),(987,80273342496888),(996,38387564200849228897583136),(1008,2576128492272046993798201755557932),(1009,1400689310483095607),(1015,76171182140333495109787796),(1062,70126147164364328548991125),(1066,9076766473643772076103),(1072,12987079838376688607257),(1073,12986944727637813633041),(1075,37222724788103240020365959704943403144),(1084,4427655474687265660953),(1085,314473343821889584590508974105),(1093,125356540370998),(1107,4464580475937247166496),(1138,900799098364567561),(1144,15302557817),(1159,28412155085388391460806675),(1164,1026930674324349033),(1168,138553766936697),(1172,16913301625),(1224,1697926886091186270),(1225,1080990362527146057),(1230,1720444884026400827),(1232,59847953106111429574983815),(1246,2892057),(1249,28412966809682178847457288),(1252,3383607),(1254,154485544902678),(1256,1071984270166614182),(1258,1720444884228038718),(1264,572004986129932319),(1265,3383679),(1269,8744711522236567945300),(1271,869299742987010207),(1274,475422778704764485921533329460),(1276,10268639296),(1284,15200626076827186176032),(1285,1445708813008764960),(1286,1720444884026351671),(1290,227055460081734),(1301,1396185707835744294),(1309,9445872479810987868322),(1319,38387564200831634563792928),(1328,1396185707164459033),(1330,4685981958111276752969),(1333,3449161),(1335,279805884528888644087987830792),(1343,1139514621251829917),(1344,194072325898302),(1346,3514711),(1347,2810167),(1349,572008834085085222),(1351,1589806406750928928),(1352,29319919527907518889558048),(1354,12987016787981905764384),(1355,130868433726703586047631365),(1363,1860056469454905382),(1368,29319845686869884097691656),(1369,9335097462319832473764),(1371,864776896871931929),(1372,3579051193653321211912),(1377,72845455265533977341075592),(1378,19647332235236435579535368),(1380,19647332181193240051105812),(1384,12986944719391476154397),(1397,959367336615452819),(1399,69824827285535),(1400,8080520668986331078804),(1409,626450254497965287935378170004),(1411,16913170553),(1413,9076843046387410083975),(1414,99136086640974748669124625),(1426,106389641527147772022104089),(1428,12987016787981436035104),(1429,14647012062339038109700),(1430,1720444883154198590),(1432,2515281262251981731506388558430236),(1433,1139531116677685405),(1434,206716307120201),(1459,515043811359123902082040602744),(1461,210015244132399),(1463,106695636640247375703777288),(1466,1396146124343336982),(1474,168797668150216573936684183442075429158916),(1483,11806488233050628382752),(1484,207993875794555024665588318212),(1485,108312969494662),(1486,99135754568056224505602065),(1487,38386973832963681350451225),(1488,118211795386437),(1493,1720444883154100286),(1499,702630269400129597),(1500,1950094376940568608),(1506,227053312335894),(1509,1139514613868953628),(1518,4685909891719199383574),(1519,12101951378659562012680),(1520,123709353295944),(1522,122408425186410819356295234),(1523,119688342092277903713206338),(1528,2398355985748178763798),(1530,1860056469454905366),(1531,38387195238940657437827097),(1532,7564011834922329342097),(1533,15237582615368918556697),(1540,1396151622303997977),(1550,12986944728737324933137),(1562,1153060609606951141),(1568,1860043277261791305),(1579,1085497268072390820),(1589,1540278906014588953),(1590,9224480049372071608498),(1592,13208364209366677250121),(1596,12544222866020157857817),(1601,4685909891719199383577),(1616,9335137996365948010660),(1628,574468863618817452035002777672),(1629,1396185707835744278),(1630,10330568524683177787400),(1631,33551454927356013437829124),(1634,9445872508947844579485),(1638,15301853305),(1641,15680241429891399680048),(1642,1720444884026400823),(1643,170434436251703),(1649,15301845112),(1653,15302656096),(1655,16912416869),(1657,1585320401457225760),(1659,572010483352567839),(1660,30830043577577798159613956),(1664,16912416821),(1665,15301804085),(1669,12987016787981905371153),(1671,116558434082840),(1675,14905446628856175190060),(1687,74357461301979076927676551),(1693,954875284611965077),(1696,2535563670948496279326200072478766),(1702,38387453493357689371549721),(1706,4685981958111478079561),(1711,1720444883556900943),(1717,14905446628856040955950),(1740,824246153117728888),(1741,74357793388417197140197542),(1746,1013432525396369528),(1752,1035953272043544681),(1760,65975060258871),(1766,4169401061503622692881),(1777,65977208004695),(1784,1080989262948409417),(1787,67704531911908040614010953),(1810,433311053604868139712348897324),(1816,1000352269977598010409617891360),(1827,1040457422299799716),(1828,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715844 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc42380ef09a1 0x3844bd8023120a 0x201468180091052 0x53a001c4091366) (w 0x8e45b38339017a 0x11f44a387db08d6 0x340e5846708ee 0xb632c895a8013)) (q (w 0x84a001c0031a01 0x127c32f8d2f059e 0x1a745958144817b 0x53e32f8d2e824b) (w 0x54601c833d11d1 0xc01189051a02 0xc01189f88007 0x239426b84088007))) (q (q (w 0x342c3bd86d50322 0x3bc42381d10fb6 0x20a44d580e10006 0x28c21b4023900a) (w 0x27bc0aa8e49048a 0x156416782ef0426 0x340c006823904aa 0x1f6c030810905d6)) (q (w 0x1b5416681470282 0x3bc54a88470ef6 0xc4ad84d7128e 0x8c4d580e1036e) (w 0x25ec40288291366 0x8e2688d010cba 0x1b5450682cd0499 0x1e7c3e08783062a)))) (q (q (q (w 0x2a540bb87750ef6 0x17ac26b894708ee 0x6dc495899f0006 0x256c08089b301c2) (w 0x19744ca89ab06fa 0x25ec402882909a2 0x2dbc38840238046 0x1f6c47281c11a16)) (q (w 0x251c06a812f006a 0x72c00484d70e26 0x4042f5868d108e 0xd1c4d58003132a) (w 0x37c2004c97b1366 0x55c19b80d7068a 0x34bc17585170a76 0x72c599871301aa))) (q (q (w 0x1dec38e8a61108e 0xd1c4d58003152a 0x251c32f89b3093e 0x211c19f87da806b) (w 0xd206ac1ad0382 0x26ac00480d509ae 0x1024268897b068e 0x2668088050046)) (q (w 0x8e1be802f1a05 0xbe1d480671571 0x2600480231a01 0x1f6c47284791561) (w 0x345c7184023928e 0xa0c08680670d52 0x70c3568249028e 0x1dec36a872b08ee))))) (q (q (q (q (w 0xb5c0234035964a 0x251c01a80e912b6 0x24ac4bd89051356 0x102201ac003133e) (w 0x201401a804784e2 0x3141ce40358012 0x1ab40a38265060e 0xe540a4816d070a)) (q (w 0x3560e1832301c2 0x23c13c8a7f1475 0x2ccc01d81e30a76 0x211c680800d0392) (w 0x1a6c35480bf0216 0x70c495899f0466 0x251c592877b0e56 0xc482897b1356))) (q (q (w 0x51c02280671366 0x20a40e180230d5a 0x1b5435986e301aa 0x11dc592877b0e56) (w 0x25ec48289471356 0xee001899f1256 0x262408082cf0f6d 0x211c0d98a6f15d6)) (q (w 0x18c0a28111009a 0x8cc4d940438086 0x39406d80430d52 0x20a447481c30076) (w 0x1b5435986e301aa 0x11dc592877b0e56 0x25ec48289471356 0x1024001899f1256)))) (q (q (q (w 0x20140048035008e 0x267c01f89b2806b 0x38448283231256 0x1f8201dc8051052) (w 0x5241ca854b15a2 0x1b5438587290ef6 0xc8c0e186cd0da6 0xe141ab82888087)) (q (w 0x1c343928149072a 0x1b6c36f86dd13c6 0x19c09180c502da 0x10c2018147008a) (w 0xb0c19181c30a66 0xc25c89b301c2 0x2414304892b133e 0x201400488290076))) (q (q (w 0xee4a3803512f6 0x1524131846f05e1 0x2cb41c080570a9e 0x278c394877b1456) (w 0x1b2c36986d51392 0x153a021c35d0386 0x1ca45f3877708de 0x2fc41c08a911656)) (q (w 0x171a022c35d0386 0x1f6c28d846f1c4a 0x218c2a5854f0a92 0x11e006892b133e) (w 0x28ac5b581170061 0x1c744f180571976 0x11c3bd876f0e56 0x36c02283210632)))))) (q (q (q (q (q (w 0x2ccc1bc80d701ca 0x211c02186571362 0x24ac4cf80030542 0x25ec48289b30386) (w 0x2ccc0524031928e 0x99c085830a8087 0x1b541c18141028e 0xc84337877b0e56)) (q (w 0x33dc1b0852910c2 0x10c68040478386 0xc0118047108e 0x251c30481c31256) (w 0xabc0ba83f88047 0x1dec3b986d514d6 0x1f6c472886308f2 0x24ac25c81850086))) (q (q (w 0x512021c8e9128e 0x99c18586f502b2 0x1dec39586d50eca 0x218419083190cde) (w 0x70c67b83610a52 0x34045d08042808f 0x39406d8047108e 0x267c001802301ae)) (q (w 0x18244bd89051256 0x26cc01888e9128e 0x2401a803b09d6 0x3246814003900a) (w 0xc011c4090013 0x341224003806a 0xd60068a7e8063 0x1ec201dc00d0441)))) (q (q (q (w 0x341274043801a 0x1360068cc4808f 0xa02047c00d1605 0x3417040a5801a) (w 0x35600685c6818b 0x782072c00d04b5 0x4ec001400d801a 0x5e4018400381e6)) (q (w 0x97a074c131006a 0x3a401a80eb03da 0x90a01ac0890262 0xc8c04140e98096) (w 0x3be09a8d0081d7 0x4d40a88df71329 0x56a079c00312da 0x9c44a3410b84e2))) (q (q (w 0xc4d8815b0223 0x26ac4d8890501e6 0xb140ff40f39366 0x91c3958a850466) (w 0x9b42cd87850f06 0xc4b6899f13aa 0x7d40204123900a 0x4b46cc84cb0776)) (q (w 0x292096caeb065a 0x1f6a009c12d0026 0x2674055873d0246 0x14bc42380f30bd6) (w 0x251c532852d0dfe 0x4d44ca89ab100a 0x26cc001896d1362 0x7fa052c92b133e))))) (q (q (q (q (w 0x29ac11982b70026 0x2943e187bd0e56 0x2144748517078e 0x211c079815b0202) (w 0x299429686ff0a5e 0x26544d58805128e 0xc4b689b1026a 0x2624495899f1366)) (q (w 0x1e5c216844a8027 0x11c43c1877d0e82 0xf1c2f580130aee 0x26544a3815b0202) (w 0x26ac4d989b1026a 0x4e32d800312da 0x26c400980030215 0x14ac53281108027))) (q (q (w 0x4d40ad89950026 0x25b44d989ab1362 0x25b2009c6570006 0x25b2052c00301de) (w 0x6dc6f18003098a 0x3944bd882901c2 0x2014001896d02a2 0xf1c68089050026)) (q (w 0x251c001896d132a 0x1044242830c81cb 0xaf405280e481e7 0xc4b68905100a) (w 0x19744ad80130012 0x211c4f089b2814b 0xc4b683c7014a 0x251c4ca890509a2)))) (q (q (q (w 0x296001896d01de 0x8e05280230025 0x29603080a111c9 0x282072c00309d1) (w 0x52c00f40ef823e 0x14ac1ab86d70d52 0x1ca40a489b30b36 0x43c36686d30e16)) (q (w 0x16fc1668ac50232 0x267c495832301c2 0x25b409a8995128e 0x1f6c0df88e5030a) (w 0x39400185170676 0x7e01188050026 0x20a40b881af0749 0x1a44001815b003e))) (q (q (w 0x7e28b801301ca 0x7c423852f1365 0x7e001896d1362 0x3692080ca150d95) (w 0xcec5618607016e 0x74c24c813f04de 0xb340a387db00c2 0x20a40ff80e10202)) (q (w 0x39434888050046 0x4d44ca83c70026 0x251c001896d1362 0x5c43d940b7803e) (w 0x1e044d940e19b4a 0x5ac2f4898918e2 0x176c27b848d0c5e 0x134079827501c2))))))) (q (q (q (q (q (q (w 0x1a440ad8947016e 0x4d44ca801301ca 0x7c001896d1362 0x9846b583d8816f) (w 0x36c026872b0d52 0x1314414876100ce 0x1d7415581651386 0x2dc42381ab022a)) (q (w 0x2014011899f1256 0xf1c00980e50d22 0x25b44d88135132a 0x195c00f89470006) (w 0xc004815a803f 0x26680801f0026 0x219c06a401393f2 0x6f450580ea803f))) (q (q (w 0x268407881ea8047 0x2ec21b845308aa 0x1fc01a827903aa 0x3ec06a80a3039e) (w 0x4243ed80231052 0x2f746e68995108e 0x251c6aa84770bc6 0x26cc1ae85210012)) (q (w 0xc4b689b102b6 0x9c42a080131356 0x8e00189b102b6 0x12201ac521010d) (w 0xfe2026c1c5151e 0x1c2439d82cb01da 0x1cea033c3c71882 0x1e2c2d183f7142a)))) (q (q (q (w 0xf0454582090dde 0x79c03389950b0a 0xefc2ad816b043e 0x119c25084b70746) (w 0x28411f827d0112 0x8f413081311586 0x35407a807f003e 0x4dc02687db04de)) (q (w 0xd941ae82d70a42 0x47408480230c12 0x56c07d8bdd0242 0xd441481c71362) (w 0x15045778847128e 0x4c1be800312da 0x90a00fc0091366 0x31041c18a2b051a))) (q (q (w 0x1dec3b7872b0e3a 0x2843ed81c50092 0xc643898af100e6 0x148400f83170642) (w 0x2f74090802306ba 0x71c4d8815b01f6 0x267c4a380351052 0xc4b68aef108e)) (q (w 0x9c400489b30026 0x195c00189b102b6 0x1aa009c0090d86 0x24001896d00fa) (w 0x2412001c01312f6 0x3282004c9b102a2 0x18aa009cc350c7a 0xac42ec808d087a))))) (q (q (q (q (w 0x6dc0bb401f846e 0xe32880028047 0x8e16b80cb0045 0xd660e851705a5) (w 0x863af80210e71 0x2072026c371132d 0x2572033c82b000a 0x53c1094015802a)) (q (w 0x70423c803480d7 0x1a40e08146806b 0x5140ba83fa80e7 0x1fe26a819880fb) (w 0x1eb43bb80690069 0xa1428480f8806b 0x21e6af81ad0a52 0x23aa044c5cf12f9))) (q (q (w 0x904483408d842a 0x2f9420986fe8143 0x6f4051cad10d8e 0x25cc19e898a816f) (w 0x5600a894e81b7 0x52070c12912cd 0xb1c49c40158c9e 0x3ae17282ec81cb)) (q (w 0x3352076c1bb0145 0x2fe400740f18ae2 0x315c4cc40f395e2 0xc00840f5931a) (w 0xc105868281f3 0x40626b896e81f7 0xc2c506857517bd 0x2dac1978a2b044e)))) (q (q (q (w 0x15c03c878d0c8a 0x1c744f187410312 0x1e943d683170e56 0xd3403288a70f5e) (w 0x70c4d1892f0b32 0x4044a480f9100e 0x68c4da835d0c12 0xc18140798006)) (q (w 0x89c1c5810b8062 0x1564189818d05d2 0x20aa087c0030cbe 0x265c032807900ba) (w 0x3e4403810f05c6 0x4044da896f1346 0x5bc47540798006 0x1e600180790223))) (q (q (w 0x4561ae89d5024d 0x199c3d289e30222 0x40403c8311135a 0x3e440389a3136a) (w 0xf943d240798006 0x12e40268949069a 0x199c4c889ac8203 0x13408080eb0192)) (q (w 0x1484641808d0016 0x1e425c80f9100e 0x23203cc9b50006 0x1e3433040eb82de) (w 0x1b5402b82bb05ba 0x229c3d7872b0e3a 0x4061ae81b50cce 0x19a03cc07906a1)))))) (q (q (q (q (q (w 0x6d4018818903d2 0x5140ea863b01ae 0xfcc2c28581197a 0x2a142f48c6b0782) (w 0xb74333871b0fc6 0x156418982a50f4a 0x5ac4a4817b009a 0x27340d184b90192)) (q (w 0x201c03c811b06ba 0x199a033c00301f2 0x1654088c5eb00a2 0x25243d28b348233) (w 0x4640268e47054a 0x1e425c8067135a 0xc0d180f9100e 0x1e425c80eb136a))) (q (q (w 0xc063404d8006 0xc02682fa80cf 0x20c19a8382809b 0x1c7c1ae81f3016e) (w 0x1f7c395877d0eee 0x3ec3d787a50f5a 0x12043fe863d0cce 0x5ac0878ca10ff2)) (q (w 0xe5c0d184d50baa 0x135c3f988090ffe 0x1e600180050fee 0x1f7c0f98ad108ad) (w 0x1a6c2108b2d03fa 0x200c3ff83970ff2 0xc40487ed06ba 0x1cac00287f709aa)))) (q (q (q (w 0x1ddc3d289e30f5e 0x4664018b350f5a 0x105c37c80ed0499 0x278c2f58075141a) (w 0x1e6c3d687770f4a 0x46203ac4770f56 0x135c3f98079018e 0x3e402680050fee)) (q (w 0xc07c82f30006 0x278c07882da80f3 0xc5c04187231392 0x20e1ae806506d6) (w 0x20c076c0c711e5 0x24fc31e80fb1032 0x5ac0878ca103ae 0x68c25684d50baa))) (q (q (w 0x1344a582d700f2 0x20e00184d71282 0x2d417e867918d9 0x159c04880bd016b) (w 0x197c2ac80bd8172 0x2064032858d07c2 0x1a6c27381fd107a 0x252c24f81a31276)) (q (w 0xc1be84d71282 0x13404180ed09aa 0x20e00184d700f2 0xb6c37686410411) (w 0x272436787770146 0xc3c16c85990352 0x229c39187270e52 0x32c1ae81f30702))))) (q (q (q (q (w 0xee2051c00305ae 0x1d241e0872f0d3a 0x37c06c84d30de6 0x1a8c3c386c715a2) (w 0x1d043bb80230122 0x1e943d688370efa 0x23e40db866709ce 0x2f2c47f806d11fa)) (q (w 0x127c256855b0146 0x135416b80cb09ae 0xeec1d18637021e 0x11c130831701f6) (w 0x328431e868308fe 0x68c2ea801902d6 0x17a4099406d8006 0xf041fb857708ce))) (q (q (w 0x12543be874109a6 0x212c3d287ad0122 0x3d4219835b069a 0x11fc036890912fe) (w 0x1a0c18b804704ea 0x18dc31e83a30776 0x5ac0878ca10032 0x68c2ad84d50baa)) (q (w 0x1b600184d7093e 0x1a6c0fe8115104d 0x278c1af837d0a82 0x28e00186670f4a) (w 0xc34d81fd103d 0xd7c08080a309aa 0x32c33387a513c6 0x2d2076c37d05ae)))) (q (q (q (w 0xd0401e40b58006 0x197c2ac80b9016a 0x127c0d1858d1326 0x1ccc12b40b58006) (w 0x113c224828f0e32 0x7f4416801708ae 0x11dc218869b09de 0x12b42a081c30aa2)) (q (w 0x1ebc39582d70196 0x1e6c3d687770e82 0x269c1be86670f56 0x25fa078c003135e) (w 0x156c07680f109aa 0x13407c806d016a 0x82078c0790106 0x37c06c85250656))) (q (q (w 0x8c03a86c70862 0x7f440a8ab7002e 0x12b4481869b08ee 0x1d0416b80cb000a) (w 0x150433387ad0eee 0x156c03d80c70006 0x199c3d5879b09ae 0x23e200bc003016a)) (q (w 0x5c26a8003018e 0x20c02680f900da 0x3c430580f100f2 0xc0b740178006) (w 0x83c037813c8043 0x1f2036c00304ea 0x1b6434e814b152e 0x2b44363840f0e92)))))))) (q (q (q (q (q (q (q (w 0x7cc04d862106ae 0x1ddc3a087af0daa 0x84c05f88d10f5a 0x1df43a0878700da) (w 0xd43d287ad0f9e 0x204c46e82e7069a 0x32c46b88e111da 0xc5c23f80470042)) (q (w 0xe8c1dd80fb0d06 0x328400c86370c7a 0x13542ea816b021e 0x135c24f81a3000a) (w 0x124c2a940358006 0x40c409828f016e 0xbdc34d854d03fa 0x239c065854108ee))) (q (q (w 0x1eb43bb87af0e56 0x2372023c00306fa 0x2cd4476804709aa 0x31c468406f91ce) (w 0x8446b80d100de 0x135c00b80fd006a 0xc03c804d01f2 0x25c403280a2802f)) (q (w 0x144b5859501c2 0x1be0638240806b 0x32e426f8961006a 0x156c07280c904d2) (w 0x5c03c81a3095a 0xd6001804d000a 0x5c07c818309d1 0xd41f5804d000a)))) (q (q (q (w 0x1ee1f5873480eb 0x155413c80a90175 0x7343898231065a 0x17410581fd01aa) (w 0x4041eb82110faa 0x1ebc39585a11226 0xc002896b166a 0x210403d896112e2)) (q (w 0x2cd43d7871d1812 0x1d4037800512d6 0x13407c84ad006a 0xc00b80e100f2) (w 0x5e001801701d6 0x127c1dd809100d5 0x13600b89b0806b 0x5c035c0f91009))) (q (q (w 0x2b44092874880df 0x278c3678777165a 0x1c9c39480d901be 0xc5c1ca803f0e46) (w 0xe1c07d86831052 0x43c65089950c7a 0x70c1ae85d502d6 0x68c4cf89051356)) (q (w 0x135c4a380210196 0x8447489b30006 0x1e631a868080eb 0x37c28581171709) (w 0xc5c01f84c90962 0x6c28d807900f7 0x267c32f89950bd6 0xd740e183770c12))))) (q (q (q (q (w 0xc0fe882908ee 0x1f600182a280f3 0x12d40bb875b0431 0x1ec23b807d01ae) (w 0x7bc2f5801b0a36 0x70c1bb899f132a 0x7f4414847706ba 0x1d430485410d36)) (q (w 0x135c4a388e9120a 0x68c01080cb00de 0x6e0018017009a 0x6c2ac82550179) (w 0x1a6c1bd884700f2 0x32c0d1849f06ba 0x18242a0802111d2 0x1bc03a8477120a))) (q (q (w 0x5c26b8947009a 0x31c00b89b30006 0x13544bd401b8006 0x16a200dc0170036) (w 0x2fdc1ef404d8cbe 0x2fec504406f8006 0x2c31188e91356 0x14840e1806f132a)) (q (w 0xc0d18071128e 0x1a440b5801280df 0xf7a009c0030346 0x1c44a38995010a) (w 0xcb405340758006 0x10c0be80f3011e 0xc0e9820b0e26 0x1edc2aa85e48087)))) (q (q (q (w 0x68c17e82a3065a 0x1e600181d30026 0x25c03c83170961 0xb3c0d180130086) (w 0xb54143800b11d2 0x1e6001855904aa 0x25c3db809f0165 0x35c02e80f71592)) (q (w 0xb5416781a300f2 0x1f6c0e9855904aa 0x2c474835d0a1e 0x1c44a380131356) (w 0x17402140798006 0x211c3ed807903fe 0x46c1ae8aef0a1e 0x954474828705aa))) (q (q (w 0x26ac03a85590016 0x251c037897b0026 0x25b407c880500e2 0xc00b89b10036) (w 0x19c00b89051366 0x2c07c81688017 0x2e417f8566802f 0x68c005867104aa)) (q (w 0x192c005401b8006 0xeec03b80408087 0x7c018806d0426 0x17412e83330392) (w 0x7e001816b0346 0x156405c801b0fdd 0x1740d1800b0ce2 0x19cc5dc40418006)))))) (q (q (q (q (q (w 0xac5ce87110e86 0x239423c80731732 0x44c423801f0fb6 0x2c16b80cb095a) (w 0x70c102882906ba 0x1c40878995128e 0x1b600180170086 0x1ddc3e18087108d)) (q (w 0x1c6c38e8327003e 0xc7465d8bf111ca 0xb5c065806d028a 0x26540388947133e) (w 0x5c0e1800b021e 0xc021882906ba 0xe042848d4080db 0x1dec135806f965a))) (q (q (w 0x27243be89e30e52 0x1b2c36886d30daa 0x267c16b80cb00da 0x26540e182a706ba) (w 0x5c0058947021e 0x1b6001804300e2 0x9c14686c10139 0x1afc02b8b970522)) (q (w 0x15bc66a40758e56 0x1d43a187c307f2 0x11e40398b990056 0x211c00f87db11ca) (w 0x32c2568113022e 0x70c153899f05ae 0x2c4a3810f132a 0x10c4148071002e)))) (q (q (q (w 0x54a015c00300da 0x251c47283f5003e 0x43c0218071002e 0xac0a2401f8006) (w 0x1b400f80170386 0x1ba00fc0431052 0x278c394877b0342 0xa9c36586d30daa)) (q (w 0xfc06f80448057 0xac00f850d0652 0xdf40e1835d0d32 0x267c16b80cb0ce2) (w 0x26540388017128e 0x10c4bd800b021e 0xc02183fd0006 0x2394137813c803f))) (q (q (w 0x26ca015c00300c2 0x7e02189ab003e 0x146c3e183d10155 0x293c3e489d50ba2) (w 0x267c0f78995029a 0xa1a022c47706ee 0x1142ac8255006a 0x211c1aa882904ba)) (q (w 0xb5c065868906ba 0x251c00f84770016 0x10c4bd81c300e2 0x10c4d98003002e) (w 0x1354001804307fa 0x21e400fc04312da 0xff4021897b002e 0x29201ac0030086))))) (q (q (q (q (w 0xe040a2831715e2 0x2f140e687230d96 0x46c577835d108e 0x1164d9800300ba) (w 0x46c0228bb717e1 0xbf457880ee808b 0xb12036c00300ba 0x1b40c082dd150e)) (q (w 0x1140d281ab03fe 0x1b2c04987db026e 0xc08d8947178a 0x5c038801f0016) (w 0x10c01a81a31b82 0x8741fc406f8006 0x2f143da873b0cee 0x75401585850782))) (q (q (w 0x1b430f83170076 0x7fc0da87db006e 0x211c02281a5037e 0x2bbc28b852d0a56) (w 0x172c4d983a305ea 0x26542ac80b9044a 0x12b40b58dc100de 0x4dc16b80cb0016)) (q (w 0x46c4a3899f0346 0x5c0218071003e 0xae00180350a82 0x5c01ac0851365) (w 0x26540388947003e 0x334a01bc0030086 0x1b4423d82950bd2 0x14c0a287db0b0a)))) (q (q (q (w 0x67c10f8061065a 0x179c17e8251007a 0x6c14385cb0872 0xdc2ac82550172) (w 0x251c0d1800b0ce2 0x7c00b80710236 0xc021802b1356 0x10401a89948017)) (q (w 0xac00581a503fe 0x1c400f8947026e 0xff400180170086 0x10c1ef80030086) (w 0x84474400b8006 0x446878804802f 0x652008c0030016 0x15c41b7401b8016))) (q (q (w 0x206c39189c905b6 0xc5c105887b0702 0x192c4ae835d0386 0x18f4341800312be) (w 0x27ac3118ca112a6 0x2c2ad864b12ba 0xc0b581a30c12 0x4400580290c9e)) (q (w 0x193c641895e803f 0x14ec180402b8052 0x18d42ef80ff001e 0x86c25984f50546) (w 0x2c12e8b330416 0x75406240358006 0x254c2ac836d1566 0x16342d08595126e))))))) (q (q (q (q (q (q (w 0x4dc01a881b00ca 0x25542a0837d0d36 0x20fc325895d12b2 0x68c005895f09ce) (w 0x193c005894d0006 0x2c015801f0052 0x19c47a401f8022 0x7e327801f0016)) (q (w 0x26c42ea820b06d1 0x68c005895b0a0a 0x63a014c00302d6 0xa7469d402b8016) (w 0x110c1508189108e 0x26cc00c86450c86 0x25b42ea820b1942 0x241401583651362))) (q (q (w 0x68c0b5802900ce 0xc4d5800b12b6 0x6600f88e90022 0x17540ef86430539) (w 0x256c0d186551362 0x16cc302896d0016 0xa8442380031356 0xa6005895b0a0e)) (q (w 0x2dac37a8b2b1975 0x1f04192831b00ae 0x5dc01f87290e36 0x267c0148947005e) (w 0x26cc0db800b12b6 0x1074001834a8053 0x38c01489051356 0x20a409b800b12b6)))) (q (q (q (w 0x32c00888e90032 0x44c1144019803e 0xd4151884701ae 0x4dc28289b10416) (w 0x320c4b685410d36 0xc005895b120a 0xc0d180348053 0xa41508847083a)) (q (w 0x182434d81a3026e 0x256c641896d0a82 0xa600189050016 0x2ca463c875708ad) (w 0x45c35b80e7004a 0x70c2018147021a 0x2ca422b40258a0e 0x1b4c36a87290ef6))) (q (q (w 0xdda012c1c3004a 0x141c314802508da 0x13f4014882901c6 0x4dc48281c306ba) (w 0xfac4cf800b12b6 0x4406580671366 0x13ac00c801f11d2 0x2c2a08011026e)) (q (w 0x7e00181888033 0x792012c00300b9 0xc10540298006 0xbe001825c8057) (w 0xcba01ac003052d 0xc00340378006 0xee0018b98800f 0x7f201ec0030571))))) (q (q (q (q (w 0xc4fa403f8006 0x10e001827e8083 0xa1a022c00300b1 0xc0d140538006) (w 0xe001800c80b3 0x25ec00580190b15 0x2c583400d8032 0x4e00680131362)) (q (w 0x1761ae81130c39 0x20da009c01b0025 0x149a00dc8490072 0x4c4d5800b0026) (w 0x18626d800c8027 0x52036c1110025 0xf84036800b0032 0x192c03080130c12))) (q (q (w 0x265200ac00b0af2 0x24141ae801313aa 0x5400689b10072 0x13c04f827680db) (w 0x11466b832d0426 0xe40158b33005e 0xd62022c1d30a6a 0x11441481ff07de)) (q (w 0xf2c3ed805d108e 0x1b543bf83d70f1a 0x1f0c3de872b0e3a 0xe4482835d00da) (w 0x267c30480cb1362 0x26542f58011026e 0x18400a894703de 0x256c32a800d0026)))) (q (q (q (w 0x7a00ac00b002a 0x15f2022c0310052 0x4e434f404f8016 0x804553405d8326) (w 0x14432f85e90b06 0xa402040518f4a 0x74c17781310062 0x14400d89070fa2)) (q (w 0x1c743a08b0d00ba 0x168459a87af0f5a 0x213432f8011009e 0xcc05883a300ce) (w 0x1642b28439077a 0x4c00684db0016 0x542ac825500a6 0x75408587b28023))) (q (q (w 0x197c2c0858307ba 0xf40ea80448037 0x366c13d821e8053 0x26c4177801b0052) (w 0xcc426865f0022 0x1642b28439077a 0x182400684db0016 0x156412a80530026)) (q (w 0x360058195002a 0x4600580f9045d 0x24dc00880cf0181 0x34327800b129a) (w 0x4e005895a8023 0x3432a815b032d 0x4600880130016 0x4e005800d0899)))))) (q (q (q (q (q (w 0x2c0098055160d 0x2c08280110032 0x2c2a3400d801a 0x3600689b3001a) (w 0x34005821711b1 0x3e41a4400b8042 0x2c494400d8016 0x2c3258ce28023)) (q (w 0x2c273888a8027 0x1a00ac00b0c72 0x59c487894700c6 0x184c23a814109ae) (w 0x1c8c36586e50542 0x211c089852917ea 0x32c0e1801511d2 0x23442738836800f))) (q (q (w 0x236c2738840802b 0x2364273883e8033 0x3400a8019000e 0x962003c00b19d6) (w 0x16c3eb40158016 0x66326800b127a 0x16140a78b9b0005 0x642c68db113a2)) (q (w 0x283410085170bd2 0x92c01b83050102 0x15c1c08b6b06be 0x1e94395871d13c6) (w 0xd7424f81c30f5e 0xe00583a309ae 0x110c1f18b0b00bd 0x9c00782130132)))) (q (q (q (w 0x80467c804d003a 0x1e3416d8109022e 0x1c7436a86bf0846 0x197c333858d06ba) (w 0x2e6c00f4019851a 0x17a42c0814f0c8a 0x12466a83c10a2e 0x1d0c3bd87c307f2)) (q (w 0x197c23c83a3093e 0x1cac00c80568037 0xd3423c80690036 0x24f43eb858d1b62) (w 0x724001864d0cce 0xac5998043006a 0x70c0b08025005e 0x2c33884d7093e))) (q (q (w 0xd7c03286a08007 0x2c33387a513c6 0xb6c07482dc8033 0x2b200fc35d0576) (w 0x1c743f187c31756 0xe04125831b003e 0x260c1ae81c300ae 0x32fa00fc00b0c9a)) (q (w 0xb7466a80df0096 0x278c011878d05b6 0x7c39187291392 0x15b43268983127a) (w 0xc00c8db10372 0x2c1ae84d70022 0xe00580cb1116 0x4628481f90df1))))) (q (q (q (q (w 0xea00cc00b19c5 0x10940a383bf003a 0x1d0c59881170daa 0x146c29287110662) (w 0x1f6c19b8479173a 0xd405283a30392 0x127c0b08b330086 0x2c4d88947133e)) (q (w 0x5140008b2a803f 0x124c18586f507de 0x1c7436a878d16d6 0xe0418d80570496) (w 0x2dac249400186ba 0x43bd8027816e 0xd740e1838100ae 0x152c2678b748053))) (q (q (w 0x2b4406f81630926 0xc63bb8023016e 0xa43e187c10e3a 0x26ac4cf801f1052) (w 0x15c00c84d7128e 0xd740e18381062e 0x84c22180d28053 0x33e4026801d001e)) (q (w 0x1e341828109022e 0xdc00d871d0846 0x2940e487db051a 0xbc5998043006a) (w 0x267c24f8161004a 0x163418b824b1362 0x251c4c48593132a 0x3e005835d09ae)))) (q (q (q (w 0x1c7400080310f81 0xd740e1838100ae 0x1dec3e180268003 0xa400788290002) (w 0x267c0e180570702 0xd7426b89471356 0xac00f40018032 0x4940c3400f9362)) (q (w 0x1ddc0118ad101be 0x12442a83f88037 0x1f6c084865f08f2 0x164c0e48145132a) (w 0x3c01a80a50746 0x20a40158b330086 0x1b3c3bb878d0036 0x1c9c39489c914d6))) (q (q (w 0x644d880010e46 0x26ac1ae84d7128e 0xc474899f1312 0x340e180cb093e) (w 0x2c061800b000e 0x2412000c00b020e 0x4001c8fb0c9a 0x840058ceb0016)) (q (w 0x2c26b84bc8003 0x23ac5cb8010800f 0xa3c1af8115008e 0x1cac4f187770526) (w 0x1ebc3d287ad0206 0x2cd423b85a10862 0x5409b81c3000e 0x1e00080cb0c12))))))))) (q (q (q (q (q (w 0xd6409589bd016d 0x1e3400d400f8386 0x1c9c39489c90d9e 0x45c30e40118e46) (w 0xa3c05b800f0ee6 0xd74008805706b2 0xfc677400f8386 0x135c4a3800f1052)) (q (w 0x23a44cf898900d6 0x32c304869b000e 0x2c061800b0002 0x2c675800b020e) (w 0x400580028003 0xe32780018042 0x15341c180af0289 0x2fd454087230d96))) (q (q (w 0x372003c1c306ba 0x19c00580010006 0x3e40a188048003 0x320c05040038002) (w 0x1c1a007c3650972 0xa6467985b1088e 0x99c54086af0a9a 0x70c0fb80070496)) (q (w 0x24145cf8d4d06ba 0xb5c0658521133e 0x192c00740078236 0x1e0008003000e) (w 0x2c04a800b1241 0x40038017001f 0x1c671864b000f 0x1448340078016)))) (q (q (q (w 0x2344744005920a 0x1e03380068023 0x70c5cf85ad1a99 0xd7400380010a42) (w 0x30c00080050006 0xe005800106ca 0x2c4c484a91315 0xc0108010800b)) (q (w 0x19c00980010972 0x4044897a8007 0xc4b986530006 0x136447840018016) (w 0x402001c00b1312 0x136c410893d00fe 0x1a444c1891b007e 0x401c88fb12c6))) (q (q (w 0xc3fd88f10016 0x2c4b189871312 0x2c01088de8007 0xe005898b0006) (w 0x192c00184b90009 0x1934001c00b1312 0x1e26a802c800b 0x25b400080050006)) (q (w 0x194c0014011800a 0x4e0458be08007 0x2c01088e902b6 0x5400189b0802b) (w 0x1400080110972 0x1626d80008007 0x246449e80ed11e1 0x182446f898b000a))))) (q (q (q (w 0x34326800b0006 0x262400380008007 0x192c001c00b0006 0x41c01080030032) (w 0xe446f40038016 0x15044c588fb01b6 0x193400440058016 0xe0018001000a)) (q (w 0xe00180190c96 0x2624002c64b001e 0x4c47440078016 0x400280030972) (w 0x194c00340018016 0x600280011362 0x2c00080050199 0x33344d940018042))) (w 0xb0002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  intro h20 h44 h58 h64 h92 h108 h110 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2715844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3935,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R u108 Z1846 108),(R Z2853 u127 127)⟩,⟨⟨Z186,Z4010,Z186,Z186⟩,(R u85 Z1168 85),Z2043,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R (R u92 Z1446 92) u124 124),Z2333,Z3545⟩,⟨⟨(R Z722 u110 110),Z4141,(R Z722 u110 110),(R Z722 u110 110)⟩,(R (R Z1629 u28 28) u64 64),Z2641,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,Z985,(R u101 Z1901 101),Z2888⟩,⟨⟨Z333,(R Z4026 u20 20),Z333,Z333⟩,Z1216,(R u121 Z2096 121),Z3319⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,Z1511,Z2388,Z3613⟩,⟨⟨Z775,(R Z4157 u124 124),Z775,Z775⟩,(R u101 (R u65 Z1704 65) 101),Z2664,Z3832⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,(R u85 Z1069 85),Z1958,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3408⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4108,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1539,Z2435,Z3658⟩,⟨Z795,Z1765,(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z1129,(R u101 Z1998 101),(R u121 Z3040 121)⟩,⟨⟨Z471,Z4058,Z471,Z471⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2262 108),Z3456⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1563,Z2586,Z3724⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2797,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3939 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u20 20),Z1867,Z2859⟩,⟨⟨Z284,Z4014,Z284,Z284⟩,Z1180,Z2047,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z512,(R Z4078 u127 127),Z512,Z512⟩,(R u85 Z1475 85),Z2343,Z3563⟩,⟨⟨Z747,(R Z4145 u124 124),Z747,Z747⟩,(R u92 Z1639 92),Z2645,Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3958 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1026 92),(R u37 Z1907 37),Z2906⟩,⟨⟨Z343,(R Z4030 u20 20),Z343,Z343⟩,Z1220,(R u121 Z2109 121),Z3325⟩,⟨⟨Z551,Z4096,Z551,Z551⟩,Z1516,Z2392,Z3618⟩,⟨⟨Z781,(R Z4161 u127 127),Z781,Z781⟩,Z1727,Z2676,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u108 Z2203 108),Z3427⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,Z1543,(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z805,Z1774,(R u101 (R u85 Z2746 85) 101),Z3897⟩⟩,⟨⟨⟨Z159,Z3996,Z159,Z159⟩,(R u21 Z1140 21),Z2016,(R u121 Z3137 121)⟩,⟨⟨Z475,(R Z4062 u124 124),Z475,Z475⟩,(R u92 Z1421 92),(R (R u108 Z2274 108) u124 124),Z3500⟩,⟨⟨Z692,Z4128,Z692,Z692⟩,Z1572,(R Z2592 u122 122),Z3749⟩,⟨Z901,Z1817,Z2806,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1889 101),Z2869⟩,⟨⟨Z291,(R Z4018 u20 20),Z291,Z291⟩,Z1196,Z2053,Z3304⟩,⟨⟨Z517,Z4082,Z517,Z517⟩,(R u85 Z1490 85),Z2351,Z3570⟩,⟨⟨Z761,Z4149,Z761,Z761⟩,(R u92 Z1651 92),Z2649,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3963 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,Z1931,Z2910⟩,⟨⟨Z375,Z4034,Z375,Z375⟩,Z1224,(R (R Z2139 u41 41) u44 44),Z3337⟩,⟨⟨Z557,Z4100,Z557,Z557⟩,Z1527,Z2408,Z3635⟩,⟨⟨Z787,(R Z4165 u124 124),Z787,Z787⟩,Z1752,Z2683,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3983,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z1983,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z449 65),Z4050,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1328 92),Z2214,Z3436⟩,⟨⟨Z648,Z4116,Z648,Z648⟩,Z1547,(R u108 Z2467 108),Z3677⟩,⟨Z811,Z1791,Z2767,Z3903⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u21 Z1144 21),Z2023,Z3158⟩,⟨⟨Z486,Z4066,Z486,Z486⟩,(R u92 Z1428 92),(R u37 Z2285 37),Z3517⟩,⟨⟨Z703,(R Z4132 u127 127),Z703,Z703⟩,Z1585,Z2601,Z3759⟩,⟨Z923,Z1825,Z2823,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,(R u101 Z1894 101),(R Z2883 u64 64)⟩,⟨⟨Z300,(R Z4022 u20 20),Z300,Z300⟩,(R Z1205 u20 20),Z2057,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,Z1501,Z2383,Z3577⟩,⟨⟨Z771,(R Z4153 u127 127),Z771,Z771⟩,(R u37 (R u1 Z1672 1) 37),Z2655,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,Z1228,Z2170,Z3352⟩,⟨⟨Z566,Z4104,Z566,Z566⟩,Z1533,Z2421,Z3651⟩,⟨Z791,Z1757,Z2692,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3987,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,(R (R Z1362 u25 25) u28 28),(R u108 Z2253 108),Z3449⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,Z1558,(R u121 Z2516 121),Z3716⟩,⟨Z819,Z1800,Z2792,Z3911⟩⟩,⟨⟨⟨Z180,Z4004,Z180,Z180⟩,(R u85 Z1158 85),Z2029,Z3193⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u92 Z1437 92),(R u101 Z2322 101),Z3524⟩,⟨⟨Z718,Z4137,Z718,Z718⟩,(R Z1601 u127 127),(R (R Z2616 u49 49) u59 59),Z3763⟩,⟨Z929,(R Z1840 u44 44),Z2838,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u108 Z1855 108),(R Z2854 u127 127)⟩,⟨⟨Z191,(R Z4011 u124 124),Z191,Z191⟩,(R u85 Z1169 85),Z2044,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,Z1447,Z2340,Z3546⟩,⟨⟨(R Z723 u110 110),Z4142,(R Z723 u110 110),(R Z723 u110 110)⟩,(R (R Z1631 u28 28) u64 64),Z2642,Z3791⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1017 92),(R u101 (R Z1904 u69 69) 101),Z2899⟩,⟨⟨Z334,(R Z4027 u20 20),Z334,Z334⟩,Z1217,(R u121 Z2100 121),Z3321⟩,⟨⟨Z538,Z4091,Z538,Z538⟩,Z1512,Z2389,Z3614⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1712,(R Z2669 u20 20),Z3854⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z411 1),Z4043,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1277 121),(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4109,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1540,Z2437,Z3660⟩,⟨Z796,Z1770,(R u101 (R u85 Z2736 85) 101),Z3886⟩⟩,⟨⟨⟨Z150,Z3993,Z150,Z150⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u121 Z3041 121)⟩,⟨⟨Z472,Z4059,Z472,Z472⟩,(R u92 Z1372 92),(R u108 Z2264 108),Z3458⟩,⟨⟨Z684,Z4125,Z684,Z684⟩,Z1566,(R Z2588 u122 122),Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2799,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3940,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z960 u20 20),(R u37 Z1873 37),Z2862⟩,⟨⟨Z286,(R Z4015 u127 127),Z286,Z286⟩,Z1182,Z2050,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,(R u85 Z1481 85),Z2344,Z3564⟩,⟨⟨Z752,Z4146,Z752,Z752⟩,(R u92 Z1643 92),Z2646,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1029 92),(R u37 Z1910 37),Z2907⟩,⟨⟨Z346,(R (R Z4031 u20 20) u124 124),Z346,Z346⟩,Z1221,Z2112,Z3327⟩,⟨⟨Z554,(R Z4097 u124 124),Z554,Z554⟩,Z1517,Z2394,Z3619⟩,⟨⟨Z783,(R Z4162 u124 124),Z783,Z783⟩,Z1728,Z2677,Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3980 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z437 65),(R Z4047 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1309 u25 25) u28 28),(R u108 Z2204 108),Z3432⟩,⟨⟨(R Z644 u5 5),(R Z4113 u127 127),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1544,(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨Z806,Z1775,Z2753,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3997,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1141 21),Z2017,(R u121 Z3138 121)⟩,⟨⟨Z476,Z4063,Z476,Z476⟩,(R u92 Z1422 92),(R (R u108 Z2275 108) u124 124),Z3501⟩,⟨⟨Z693,Z4129,Z693,Z693⟩,Z1573,(R Z2593 u122 122),Z3752⟩,⟨Z920,Z1818,Z2811,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 Z1890 101),Z2878⟩,⟨⟨Z293,(R Z4019 u20 20),Z293,Z293⟩,Z1197,Z2054,Z3305⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,(R u85 Z1493 85),Z2353,Z3572⟩,⟨⟨Z763,Z4150,Z763,Z763⟩,Z1656,Z2650,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3964,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z2911⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,Z1225,Z2152,Z3339⟩,⟨⟨Z558,(R Z4101 u127 127),Z558,Z558⟩,Z1529,Z2412,Z3639⟩,⟨⟨Z788,(R (R Z4166 u124 124) u127 127),Z788,Z788⟩,Z1754,Z2685,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1331,Z2222,Z3437⟩,⟨⟨Z651,Z4117,Z651,Z651⟩,Z1553,Z2469,Z3680⟩,⟨Z812,Z1797,Z2778,Z3907⟩⟩,⟨⟨⟨Z175,Z4001,Z175,Z175⟩,Z1154,Z2025,(R u58 Z3177 58)⟩,⟨⟨Z491,Z4067,Z491,Z491⟩,(R u92 Z1431 92),(R u101 Z2316 101),Z3519⟩,⟨⟨Z705,Z4133,Z705,Z705⟩,Z1587,Z2604,Z3760⟩,⟨Z924,Z1828,Z2824,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1895 101),(R Z2884 u64 64)⟩,⟨⟨(R Z322 u5 5),(R Z4023 u20 20),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1213,Z2058,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,Z1503,Z2385,Z3578⟩,⟨⟨Z772,Z4154,Z772,Z772⟩,(R u101 (R u65 Z1692 65) 101),Z2658,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3968,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,(R u121 Z1265 121),Z2188,Z3378⟩,⟨⟨Z567,Z4105,Z567,Z567⟩,Z1536,Z2426,Z3652⟩,⟨Z792,Z1758,(R Z2697 u124 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3988,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u108 Z2254 108),Z3451⟩,⟨⟨(R Z668 u69 69),(R Z4121 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1559,Z2541,Z3719⟩,⟨Z829,Z1801,Z2793,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z181,Z4007,Z181,Z181⟩,(R u85 Z1159 85),Z2030,Z3199⟩,⟨⟨Z498,Z4071,Z498,Z498⟩,(R (R u92 Z1443 92) u124 124),(R Z2325 u110 110),Z3525⟩,⟨⟨(R Z719 u110 110),(R Z4138 u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,(R Z1603 u127 127),(R (R Z2618 u49 49) u59 59),Z3764⟩,⟨Z930,(R Z1842 u44 44),Z2839,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3937 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u108 Z1861 108),(R Z2856 u127 127)⟩,⟨⟨Z247,(R Z4012 u124 124),Z247,Z247⟩,(R u85 Z1170 85),Z2045,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z505,(R Z4076 u124 124),Z505,Z505⟩,(R u21 Z1449 21),Z2341,Z3547⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,(R (R Z1632 u28 28) u64 64),Z2643,Z3792⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1020 92),Z1905,Z2901⟩,⟨⟨Z335,(R Z4028 u20 20),Z335,Z335⟩,Z1218,(R u121 Z2102 121),Z3322⟩,⟨⟨Z539,Z4092,Z539,Z539⟩,Z1514,Z2390,Z3615⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1724,(R Z2671 u20 20),Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1280 121),(R (R Z2196 u41 41) u59 59),Z3415⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4110,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1541,Z2444,Z3661⟩,⟨Z797,Z1771,(R u101 (R u85 Z2742 85) 101),Z3895⟩⟩,⟨⟨⟨Z152,Z3994,Z152,Z152⟩,(R u21 Z1131 21),Z2009,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z473,Z4060,Z473,Z473⟩,(R u92 Z1375 92),(R u108 Z2267 108),Z3465⟩,⟨⟨Z688,Z4126,Z688,Z688⟩,Z1569,(R Z2589 u122 122),Z3746⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,Z2802,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,(R u37 Z1879 37),Z2865⟩,⟨⟨Z287,(R Z4016 u127 127),Z287,Z287⟩,Z1190,Z2051,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z515,Z4080,Z515,Z515⟩,(R u85 Z1487 85),Z2345,Z3566⟩,⟨⟨Z754,(R Z4147 u127 127),Z754,Z754⟩,(R u92 Z1644 92),Z2647,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3960 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1030 92),(R u37 Z1911 37),Z2908⟩,⟨⟨Z353,(R Z4032 u20 20),Z353,Z353⟩,Z1222,Z2117,Z3328⟩,⟨⟨Z555,(R Z4098 u124 124),Z555,Z555⟩,Z1524,Z2399,Z3620⟩,⟨⟨Z784,Z4163,Z784,Z784⟩,Z1737,Z2679,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3981 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1319,(R u108 Z2205 108),Z3433⟩,⟨⟨Z645,Z4114,Z645,Z645⟩,Z1545,(R (R Z2460 u44 44) u64 64),Z3668⟩,⟨Z807,Z1782,Z2765,Z3901⟩⟩,⟨⟨⟨Z172,Z3998,Z172,Z172⟩,(R u21 Z1142 21),Z2019,(R u121 Z3150 121)⟩,⟨⟨Z481,(R Z4064 u127 127),Z481,Z481⟩,(R u92 Z1423 92),Z2276,Z3505⟩,⟨⟨Z694,(R Z4130 u124 124),Z694,Z694⟩,Z1582,Z2594,Z3756⟩,⟨Z921,Z1822,Z2814,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R u101 Z1891 101),(R Z2880 u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z4020 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2055,Z3306⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,Z1496,Z2354,Z3574⟩,⟨⟨Z765,(R Z4151 u124 124),Z765,Z765⟩,Z1659,Z2652,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3965,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨Z401,Z4036,Z401,Z401⟩,Z1226,(R u108 Z2158 108),Z3341⟩,⟨⟨Z562,(R Z4102 u127 127),Z562,Z562⟩,Z1530,Z2415,Z3642⟩,⟨⟨Z789,(R Z4167 u127 127),Z789,Z789⟩,Z1755,Z2686,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,(R Z1339 u122 122),(R u108 Z2250 108),Z3439⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,Z1554,(R u108 Z2478 108),Z3689⟩,⟨Z813,Z1798,Z2790,Z3908⟩⟩,⟨⟨⟨Z177,Z4002,Z177,Z177⟩,(R u85 Z1156 85),Z2026,Z3178⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,(R u92 Z1432 92),(R u101 Z2317 101),Z3521⟩,⟨⟨Z709,Z4134,Z709,Z709⟩,Z1591,Z2613,Z3761⟩,⟨Z925,Z1837,Z2826,Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,Z981,(R u101 Z1896 101),(R Z2885 u64 64)⟩,⟨⟨(R Z326 u5 5),(R Z4024 u20 20),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1214,Z2060,Z3317⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,Z1504,Z2386,Z3579⟩,⟨⟨Z773,Z4155,Z773,Z773⟩,(R u101 (R u65 Z1698 65) 101),Z2659,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3969,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R u121 Z1268 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3384⟩,⟨⟨Z570,Z4106,Z570,Z570⟩,Z1537,(R Z2429 u127 127),Z3654⟩,⟨Z793,Z1760,(R Z2698 u124 124),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3989,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u108 Z2256 108),Z3452⟩,⟨⟨(R Z669 u69 69),Z4122,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1560,Z2574,Z3721⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2794,(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z183,Z4008,Z183,Z183⟩,(R u85 Z1166 85),Z2031,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,(R (R u92 Z1444 92) u124 124),Z2330,Z3539⟩,⟨⟨(R Z720 u110 110),Z4139,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1606,(R Z2619 u59 59),Z3784⟩,⟨Z932,(R Z1843 u44 44),Z2842,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z957 u20 20),(R u108 Z1864 108),(R Z2858 u127 127)⟩,⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1171 85),Z2046,Z3231⟩,⟨⟨Z506,Z4077,Z506,Z506⟩,(R u21 Z1461 21),Z2342,Z3551⟩,⟨⟨Z746,Z4144,Z746,Z746⟩,(R u92 Z1633 92),Z2644,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3957,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1021,(R u37 Z1906 37),Z2902⟩,⟨⟨Z336,(R Z4029 u20 20),Z336,Z336⟩,Z1219,(R u121 Z2106 121),Z3323⟩,⟨⟨Z550,Z4095,Z550,Z550⟩,Z1515,Z2391,Z3616⟩,⟨⟨Z778,(R Z4160 u127 127),Z778,Z778⟩,Z1725,Z2674,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3978 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4045,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1282,(R u108 Z2201 108),Z3417⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4111 u124 124),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1542,Z2450,Z3663⟩,⟨Z804,Z1773,(R u101 (R u85 Z2745 85) 101),Z3896⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,(R u21 Z1133 21),Z2011,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z474,Z4061,Z474,Z474⟩,Z1393,(R (R u108 Z2273 108) u124 124),Z3467⟩,⟨⟨Z690,Z4127,Z690,Z690⟩,Z1571,(R Z2591 u122 122),Z3747⟩,⟨Z883,Z1814,Z2803,(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3943 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u37 (R Z1888 u5 5) 37),Z2866⟩,⟨⟨Z288,(R Z4017 u20 20),Z288,Z288⟩,Z1191,Z2052,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z516,Z4081,Z516,Z516⟩,(R u85 Z1488 85),Z2347,Z3569⟩,⟨⟨Z757,Z4148,Z757,Z757⟩,(R u92 Z1650 92),Z2648,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3962,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1035 92),(R u37 Z1913 37),Z2909⟩,⟨⟨Z372,(R (R Z4033 u20 20) u127 127),Z372,Z372⟩,Z1223,Z2135,Z3333⟩,⟨⟨Z556,Z4099,Z556,Z556⟩,Z1525,Z2401,Z3632⟩,⟨⟨Z786,(R Z4164 u127 127),Z786,Z786⟩,Z1750,Z2680,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z447 65),(R Z4049 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1325 92),(R u108 Z2206 108),Z3434⟩,⟨⟨Z647,Z4115,Z647,Z647⟩,Z1546,(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨Z808,Z1788,Z2766,Z3902⟩⟩,⟨⟨⟨Z173,Z3999,Z173,Z173⟩,(R u21 Z1143 21),Z2022,(R Z3155 u127 127)⟩,⟨⟨Z484,Z4065,Z484,Z484⟩,(R u92 Z1425 92),(R u37 Z2278 37),Z3506⟩,⟨⟨Z697,Z4131,Z697,Z697⟩,Z1584,Z2600,Z3758⟩,⟨Z922,Z1824,Z2815,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u101 Z1892 101),(R Z2881 u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z4021 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1203 u20 20),Z2056,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,Z1500,Z2382,Z3575⟩,⟨⟨Z766,Z4152,Z766,Z766⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R u121 Z2936 121)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,Z1227,(R (R Z2168 u110 110) u122 122),Z3351⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,Z1532,Z2417,Z3649⟩,⟨Z790,Z1756,Z2689,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,Z1341,(R u108 Z2251 108),Z3447⟩,⟨⟨Z657,Z4119,Z657,Z657⟩,Z1557,(R Z2485 u110 110),Z3708⟩,⟨Z817,Z1799,Z2791,Z3910⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,(R u85 Z1157 85),Z2028,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,(R u92 Z1434 92),(R u101 Z2320 101),Z3522⟩,⟨⟨Z714,Z4136,Z714,Z714⟩,Z1596,(R (R Z2615 u49 49) u59 59),Z3762⟩,⟨Z927,(R Z1839 u44 44),Z2829,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3952,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,(R u101 Z1898 101),Z2887⟩,⟨⟨Z331,(R Z4025 u20 20),Z331,Z331⟩,Z1215,(R u121 Z2093 121),Z3318⟩,⟨⟨Z531,Z4089,Z531,Z531⟩,Z1506,Z2387,Z3602⟩,⟨⟨Z774,(R Z4156 u124 124),Z774,Z774⟩,(R u101 (R u65 Z1703 65) 101),Z2661,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R Z1957 u110 110),(R u121 Z2940 121)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u121 Z1271 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3399⟩,⟨⟨(R Z587 u44 44),Z4107,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1538,(R Z2432 u127 127),Z3656⟩,⟨Z794,Z1761,(R u37 (R u21 Z2710 21) 37),Z3884⟩⟩,⟨⟨⟨Z139,Z3991,Z139,Z139⟩,Z1128,(R u101 Z1997 101),(R u121 Z3039 121)⟩,⟨⟨Z470,Z4057,Z470,Z470⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u108 Z2260 108),Z3454⟩,⟨⟨(R Z670 u69 69),(R Z4123 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1562,Z2579,Z3722⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2796,Z3918⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,(R u85 Z1167 85),Z2034,(R Z3206 u122 122)⟩,⟨⟨Z502,Z4073,Z502,Z502⟩,(R (R u92 Z1445 92) u124 124),Z2332,Z3540⟩,⟨⟨(R Z721 u110 110),(R Z4140 u127 127),(R Z721 u110 110),(R Z721 u110 110)⟩,(R (R Z1628 u28 28) u64 64),Z2639,Z3787⟩,⟨Z934,(R Z1844 u44 44),Z2851,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
