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
private def s2512867 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819325107) (lf 139104127590605) (lf 16912810108)) (node (lf 15944596496389) (lf 8412634141899923931268) (lf 3350935) (lf 131954818023496)) (node (lf 53328528744465) (lf 53331750412361) (lf 3293533) (lf 53328528744465)) (node (lf 4228259887) (lf 105181121517887267174711324) (lf 138548666662936) (lf 4228259887))) (node (node (lf 11074117765) (lf 139100906021045) (lf 131407143362735) (lf 12080627764)) (node (lf 1237015) (lf 7896134315035445444742) (lf 3227943) (lf 15772336214)) (node (lf 55528894275589) (lf 8855378520966094717072) (lf 3285391) (lf 55528894275589)) (node (lf 62126769446957) (lf 122610245099679) (lf 98966650126366) (lf 62126769446957))) (node (node (lf 1122313) (lf 69823216705591) (lf 2056371) (lf 13087801408)) (node (lf 18143619751945) (lf 1794253) (lf 3424567) (lf 16913358972)) (node (lf 127005875364007) (lf 1540282755446259734) (lf 3539327) (lf 127005875364007)) (node (lf 1482805) (lf 125909249589412) (lf 548899) (lf 1482805))) (node (node (lf 114910844559503) (lf 1614019) (lf 16980590828) (lf 14362894422)) (node (lf 846763051944411276) (lf 1062963875027648652) (lf 3457353) (lf 846763051944411276)) (node (lf 1053944579064430754) (lf 1843401) (lf 10939990040) (lf 1053944579064430754)) (node (lf 1499317) (lf 62129454243913) (lf 1032227) (lf 1499317)))) (node (node (node (lf 1597573) (lf 16845856923) (lf 9298240007368015970476) (lf 12080144436)) (node (lf 46730922074117) (lf 56630151028807) (lf 3514795) (lf 123159530176596)) (node (lf 106113677910173) (lf 62128917192777) (lf 3408225) (lf 106113677910173)) (node (lf 12819243183) (lf 53332690001999) (lf 98966515908636) (lf 12819243183))) (node (node (lf 13221798021) (lf 139100905971885) (lf 62129856913457) (lf 109963377180726)) (node (lf 47830836387863) (lf 57729259970569) (lf 3195179) (lf 125359358771296)) (node (lf 125906229502117) (lf 14698569875) (lf 3506545) (lf 125906229502117)) (node (lf 132503030849705) (lf 1843297) (lf 116558836432926) (lf 132503030849705))) (node (node (lf 92918464454791) (lf 105015642808479) (lf 137454121795762) (lf 123158187999296)) (node (lf 1261025489527668744) (lf 1794243) (lf 3277117) (lf 16912466044)) (node (lf 8486285992611741450374) (lf 14430036119) (lf 100065222246416) (lf 8486285992611741450374)) (node (lf 12685058213) (lf 61029808136231) (lf 14227767331) (lf 12685058213))) (node (node (lf 7674638256168252850312) (lf 1613893) (lf 16980476092) (lf 15436636262)) (node (lf 8191210140627843104918) (lf 6375989319) (lf 3260747) (lf 8191210140627843104918)) (node (lf 7315365933) (lf 6376104027) (lf 105563317338136) (lf 7315365933)) (node (lf 1499289) (lf 1941739) (lf 12886278208) (lf 1499289)))) (node (node (node (lf 1335443) (lf 35738222026781) (lf 69826572574799) (lf 117659824472116)) (node (lf 99516339626131) (lf 56630687883271) (lf 3375385) (lf 15772319828)) (node (lf 123705863938193) (lf 123709085573265) (lf 3514795) (lf 123705863938193)) (node (lf 16040452263) (lf 69825498701855) (lf 116558702215196) (lf 16040452263))) (node (node (lf 2617434119) (lf 1564735) (lf 13577312605488242360368) (lf 125356540198966)) (node (lf 47832447049751) (lf 12101532526851584983048) (lf 3326251) (lf 131956428636256)) (node (lf 8412490009117514285188) (lf 51132995510293) (lf 3187075) (lf 8412490009117514285188)) (node (lf 132503030833321) (lf 15101321425) (lf 1376291) (lf 132503030833321))) (node (node (lf 95118293082253) (lf 1581121) (lf 827477) (lf 15772155968)) (node (lf 120407060603027) (lf 6241755205) (lf 3473729) (lf 120407060603027)) (node (lf 11879653541) (lf 1843415) (lf 117657408552976) (lf 11879653541)) (node (lf 170428463505446) (lf 13208364209916567142438) (lf 15033172003) (lf 170428463505446))) (node (node (lf 10403094675) (lf 55531042054213) (lf 1720444884026638398) (lf 16913031292)) (node (lf 1318945) (lf 16040730831) (lf 3391829) (lf 1318945)) (node (lf 12684992677) (lf 53332555817045) (lf 116558433779736) (lf 12684992677)) (node (lf 1581225) (lf 62129722466349) (lf 14228455508) (lf 1581225)))) (node (node (node (lf 4630683653) (lf 35738221912093) (lf 110620845065368920025317422) (lf 12080472116)) (node (lf 117110136348821) (lf 127008023060679) (lf 3490073) (lf 123159664394326)) (node (lf 1368227) (lf 132505178579089) (lf 3506535) (lf 1368227)) (node (lf 1450033) (lf 69825364418591) (lf 126454307012636) (lf 1450033))) (node (node (lf 13355835527) (lf 35738356211743) (lf 132507124760752) (lf 131953610063926)) (node (lf 118208171532423) (lf 14027399365) (lf 3391797) (lf 131956831289446)) (node (lf 10847144907794593103878) (lf 1761367) (lf 3383707) (lf 10847144907794593103878)) (node (lf 12550840499) (lf 1876069) (lf 12214255651) (lf 12550840499))) (node (node (lf 96217938927759) (lf 1441187618913386528) (lf 16980598971) (lf 13423370312)) (node (lf 88521223348365) (lf 14027432077) (lf 3227975) (lf 88521223348365)) (node (lf 1433773) (lf 1843413) (lf 9664708624) (lf 1433773)) (node (lf 12282388647) (lf 130857387704486) (lf 1335403) (lf 12282388647))) (node (node (lf 1220629) (lf 125908377247941) (lf 3227907) (lf 117661166649416)) (node (lf 35736342732825) (lf 16040845519) (lf 3473751) (lf 35736342732825)) (node (lf 15906218125) (lf 53332555767837) (lf 126454038577176) (lf 15906218125)) (node (lf 4228358203) (lf 132507057823917) (lf 15436415078) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12819325083) (lf 139104127590573) (lf 1376382)) (node (lf 29139004497941) (lf 8412670170696942895236) (lf 3416479) (lf 138551887888456)) (node (lf 53330676293657) (lf 62128917192783) (lf 3342685) (lf 53330676293657)) (node (lf 7449485359) (lf 1826911) (lf 10201579544) (lf 7449485359))) (node (node (lf 13221601413) (lf 139100906021021) (lf 1080995317913600174) (lf 105565330604086)) (node (lf 30238247673875) (lf 8486466154191170060422) (lf 3309863) (lf 131955757547606)) (node (lf 125905692598437) (lf 14698586323) (lf 3375473) (lf 125905692598437)) (node (lf 62126769446929) (lf 122609976598687) (lf 100066161770526) (lf 62126769446929))) (node (node (lf 40133852209159) (lf 69823216672799) (lf 1859795) (lf 109964048269376)) (node (lf 1261025489527685140) (lf 1695939) (lf 3473719) (lf 1032299)) (node (lf 127005338427527) (lf 1540282755446259734) (lf 86871082516496) (lf 127005338427527)) (node (lf 1387141674136010772) (lf 1062975421309026468) (lf 1335363) (lf 1387141674136010772))) (node (node (lf 6493974569610265067656) (lf 1630403) (lf 139105000063164) (lf 15033172035)) (node (lf 846764701413179532) (lf 5436465223) (lf 3490121) (lf 846764701413179532)) (node (lf 3288703013) (lf 15101141145) (lf 11275534360) (lf 3288703013)) (node (lf 1581239) (lf 62129454227529) (lf 1335422) (lf 1581239)))) (node (node (node (lf 1204359) (lf 9224227824150620029082) (lf 1957999) (lf 13087703092)) (node (lf 46732801155093) (lf 56630687899719) (lf 3547567) (lf 125358553464916)) (node (lf 123705863954589) (lf 53331750363153) (lf 3440993) (lf 123705863954589)) (node (lf 16040468655) (lf 69825498701911) (lf 100066027552796) (lf 16040468655))) (node (node (lf 1105927) (lf 139100905971869) (lf 62129856716849) (lf 116560447045686)) (node (lf 30238247673863) (lf 57729796874249) (lf 3244331) (lf 126458870415456)) (node (lf 125906229436549) (lf 8043744303020015894674) (lf 3539313) (lf 125906229436549)) (node (lf 106114751783057) (lf 1585320401457348640) (lf 117658348077086) (lf 106114751783057))) (node (node (lf 110510650499207) (lf 864796144299327662) (lf 1024101) (lf 125357211287616)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 3350935) (lf 87421711769747)) (node (lf 11342766245) (lf 999917328870719638) (lf 105562780467216) (lf 11342766245)) (node (lf 12148056213) (lf 1612349146718330950) (lf 14228414548) (lf 12148056213))) (node (node (lf 7674638256168252833928) (lf 46734412161093) (lf 210015244632158) (lf 876611)) (node (lf 8191210140627843104910) (lf 7449862223) (lf 3293515) (lf 8191210140627843104910)) (node (lf 11879686309) (lf 14967070875) (lf 10201096216) (lf 11879686309)) (node (lf 1581237) (lf 1958123) (lf 1376323) (lf 1581237)))) (node (node (node (lf 1597587) (lf 35738221977645) (lf 69826572574767) (lf 123157382692916)) (node (lf 117108525670547) (lf 98530627489893313900199942) (lf 3408153) (lf 131955623329876)) (node (lf 123708011454621) (lf 132505178595473) (lf 3539297) (lf 123708011454621)) (node (lf 16040583343) (lf 69825364451415) (lf 117658213859356) (lf 16040583343))) (node (node (lf 4765048839) (lf 35738356244535) (lf 13577312604388730732592) (lf 126456051843126)) (node (lf 47832446984199) (lf 12101532530700077023240) (lf 3178801) (lf 138553498501216)) (node (lf 1368103) (lf 1531274456545656852) (lf 3219847) (lf 1368103)) (node (lf 132503030833297) (lf 15101206689) (lf 1376419) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 1441187619047702576) (lf 827445) (lf 131954281152576)) (node (lf 981886983952621714) (lf 7315628109) (lf 3506497) (lf 981886983952621714)) (node (lf 792726454291169416) (lf 1761481) (lf 123154966773776) (lf 792726454291169416)) (node (lf 170428463505430) (lf 127008828350631) (lf 15033720928) (lf 170428463505430))) (node (node (lf 12013756563) (lf 46734143692805) (lf 3162371) (lf 1032259)) (node (lf 35736342749209) (lf 14966972615) (lf 3539285) (lf 35736342749209)) (node (lf 11611185293) (lf 53332555816989) (lf 117657945423896) (lf 11611185293)) (node (lf 1581209) (lf 110016824868412175078228012) (lf 14362673238) (lf 1581209)))) (node (node (node (lf 10000343173) (lf 68723839311901) (lf 132507192058063) (lf 15772057652)) (node (lf 7822230220957885309074) (lf 127008023109831) (lf 3522841) (lf 125358687682646)) (node (lf 1466531) (lf 123709085524113) (lf 3539303) (lf 1466531)) (node (lf 35737416622097) (lf 123710025195679) (lf 131951865233436) (lf 35737416622097))) (node (node (lf 11208417415) (lf 69823350956087) (lf 132506990543024) (lf 138550679928886)) (node (lf 6715326495144419672198) (lf 12175328519692063703106) (lf 3506485) (lf 138553901154406)) (node (lf 127005338443943) (lf 188022797295686) (lf 3441023) (lf 127005338443943)) (node (lf 12550856883) (lf 130307497435301) (lf 12215148598) (lf 12550856883))) (node (node (lf 113810124972175) (lf 869299194305052832) (lf 16846119099) (lf 14227767363)) (node (lf 720662262378037388) (lf 15906480325) (lf 3342663) (lf 720662262378037388)) (node (lf 1433763) (lf 1745097) (lf 85772107743256) (lf 1433763)) (node (lf 12282388631) (lf 127008761233574) (lf 1925283) (lf 12282388631))) (node (node (lf 15944596496403) (lf 125907840311429) (lf 3252619) (lf 123158724870216)) (node (lf 53328528777241) (lf 16040714383) (lf 3490135) (lf 53328528777241)) (node (lf 8707709976289488437388) (lf 68725987057741) (lf 10201423896) (lf 8707709976289488437388)) (node (lf 4228341787) (lf 139104396091597) (lf 1376363) (lf 4228341787))))) (node (node (node (node (lf 1204357) (lf 16845889723) (lf 139104127393965) (lf 100067638165556)) (node (lf 46731190542357) (lf 1630279) (lf 3449251) (lf 13422805064)) (node (lf 53330676293649) (lf 53331750395977) (lf 3318163) (lf 53330676293649)) (node (lf 4228243495) (lf 53332690034775) (lf 86871887822876) (lf 4228243495))) (node (node (lf 11074183301) (lf 139101174472861) (lf 1076488969238724782) (lf 12214362166)) (node (lf 47830433718291) (lf 1646665) (lf 3326247) (lf 138552827412566)) (node (lf 125906229469349) (lf 14698602707) (lf 3457393) (lf 125906229469349)) (node (lf 11216124826914795126800) (lf 1008928926708973774) (lf 105563719991326) (lf 11216124826914795126800))) (node (node (lf 40133852209157) (lf 106115691307167) (lf 1859763) (lf 116561118134336)) (node (lf 1261021641035644936) (lf 1794255) (lf 3506487) (lf 138554572243056)) (node (lf 127005875298439) (lf 14430134471) (lf 11275468816) (lf 127005875298439)) (node (lf 12685058227) (lf 1892455) (lf 1597603) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 1728707) (lf 16980590780) (lf 15033983072)) (node (lf 7010483411371519295630) (lf 6376005711) (lf 3539273) (lf 7010483411371519295630)) (node (lf 4094042157) (lf 1646745) (lf 98966247473176) (lf 4094042157)) (node (lf 12282306713) (lf 893035) (lf 12080971828) (lf 12282306713)))) (node (node (node (lf 1335431) (lf 1548349) (lf 69826572574823) (lf 109963242962996)) (node (lf 46732801187861) (lf 47833655336967) (lf 3383707) (lf 126458065109076)) (node (lf 106113677910161) (lf 62128917192721) (lf 3473761) (lf 106113677910161)) (node (lf 12819226791) (lf 53332690001951) (lf 105563585773596) (lf 12819226791))) (node (node (lf 2617319431) (lf 139100905906333) (lf 13577312605488510992464) (lf 117659958689846)) (node (lf 47830433718279) (lf 12101532530700077023300) (lf 3260715) (lf 15033262176)) (node (lf 6641602578041397330052) (lf 1744981) (lf 3252619) (lf 6641602578041397330052)) (node (lf 132504104607919) (lf 1585320401457250336) (lf 123155906297886) (lf 132504104607919))) (node (node (lf 110512261177481) (lf 864796144299327646) (lf 1024085) (lf 126456722931776)) (node (lf 102815008792731) (lf 1679437) (lf 3375425) (lf 102815008792731)) (node (lf 11879653543) (lf 15101255893) (lf 109960827043856) (lf 11879653543)) (node (lf 846776247694688404) (lf 1612349146718330918) (lf 14362001443) (lf 846776247694688404))) (node (node (lf 1543675923) (lf 55530505183301) (lf 210015244632126) (lf 16107044931)) (node (lf 8191210140627843072142) (lf 14027448519) (lf 3342667) (lf 8191210140627843072142)) (node (lf 12685025453) (lf 14698569883) (lf 13087473688) (lf 12685025453)) (node (lf 1482921) (lf 2056427) (lf 1597608) (lf 1482921)))) (node (node (node (lf 873787397950718084) (lf 35738221977629) (lf 69826438291535) (lf 125356405981236)) (node (lf 99516339626117) (lf 98531217821735768159698950) (lf 3424537) (lf 138552693194836)) (node (lf 319523) (lf 132506252353741) (lf 3424615) (lf 319523)) (node (lf 16040452239) (lf 52232909938719) (lf 123155772080156) (lf 16040452239))) (node (node (lf 11208302727) (lf 69823350956091) (lf 132507124990160) (lf 12214689846)) (node (lf 118208171532435) (lf 12101532530700077006856) (lf 3244337) (lf 15033417824)) (node (lf 56628540203047) (lf 14295916741) (lf 3416479) (lf 56628540203047)) (node (lf 132503030800529) (lf 123709957996704) (lf 12080021539) (lf 132503030800529))) (node (node (lf 918828891648401540) (lf 1441187619047702560) (lf 696373) (lf 138551351017536)) (node (lf 1286173) (lf 14027432133) (lf 3522881) (lf 1286173)) (node (lf 385069) (lf 1761433) (lf 126453501706256) (lf 385069)) (node (lf 170427993604118) (lf 131407143297191) (lf 15302156388) (lf 170427993604118))) (node (node (lf 14161240211) (lf 117111747322053) (lf 3187075) (lf 1597566)) (node (lf 53328528793625) (lf 16040714439) (lf 3359063) (lf 53328528793625)) (node (lf 15906218149) (lf 53332555767885) (lf 123155503644696) (lf 15906218149)) (node (lf 1384601) (lf 139104396091621) (lf 15033761888) (lf 1384601)))) (node (node (node (lf 11074084997) (lf 95509714816837451367415836) (lf 132507192058031) (lf 131953475846196)) (node (lf 7822230218758660702340) (lf 127007486173319) (lf 3522845) (lf 126458199326806)) (node (lf 1859747) (lf 132506252353681) (lf 3309933) (lf 1859747)) (node (lf 62126769446959) (lf 123710025162911) (lf 10470015004) (lf 62126769446959))) (node (node (lf 13355901063) (lf 69823350956079) (lf 2056419) (lf 12214845494)) (node (lf 1253401) (lf 1695949) (lf 3522869) (lf 15436071014)) (node (lf 127005875314855) (lf 188022797295638) (lf 3473791) (lf 127005875314855)) (node (lf 12550824083) (lf 129757741859012) (lf 12885426211) (lf 12550824083))) (node (node (lf 927837190414786694) (lf 565315) (lf 1135045110511911098) (lf 14228676692)) (node (lf 846764701413228692) (lf 13758931085) (lf 3375433) (lf 846764701413228692)) (node (lf 1532079) (lf 14295834777) (lf 86871619387416) (lf 1532079)) (node (lf 12282290327) (lf 130857387475110) (lf 16107462768) (lf 12282290327))) (node (node (lf 29138736029715) (lf 125908377182341) (lf 3293443) (lf 126457259802696)) (node (lf 53330676293661) (lf 8781650092566125265038) (lf 3539287) (lf 53330676293661)) (node (lf 1433647) (lf 53332555702301) (lf 15771828248) (lf 1433647)) (node (lf 12819341499) (lf 139104396091565) (lf 1925288) (lf 12819341499))))) (node (node (node (node (lf 1335429) (lf 12550824091) (lf 8855504637150434525356) (lf 105565196386356)) (node (lf 29138736029701) (lf 47834058006599) (lf 3482023) (lf 117661971955796)) (node (lf 88521357631633) (lf 62128917192781) (lf 3375457) (lf 88521357631633)) (node (lf 11879702695) (lf 69825498701915) (lf 11275567132) (lf 11879702695))) (node (node (lf 13221666949) (lf 103915996946589) (lf 1974385) (lf 13087719478)) (node (lf 30238650343447) (lf 44535120453641) (lf 3162411) (lf 14362329174)) (node (lf 125905424130181) (lf 14430134419) (lf 3482023) (lf 125905424130181)) (node (lf 97318524493969) (lf 1008928926708908190) (lf 109961766567966) (lf 97318524493969))) (node (node (lf 40133852274697) (lf 105015911309471) (lf 1728691) (lf 117660629778496)) (node (lf 1261025489527685128) (lf 1925327) (lf 3522871) (lf 16107159664)) (node (lf 6715398561535624495238) (lf 14967038151) (lf 98965710602256) (lf 6715398561535624495238)) (node (lf 12148170917) (lf 57731273252903) (lf 13423108168) (lf 12148170917))) (node (node (lf 7674638256168252850316) (lf 1859779) (lf 139105000063164) (lf 15302418532)) (node (lf 8191075032088930599054) (lf 7449747535) (lf 3244363) (lf 8191075032088930599054)) (node (lf 7315267629) (lf 1008923978503880856) (lf 100065759117336) (lf 7315267629)) (node (lf 1499305) (lf 909419) (lf 12215189558) (lf 1499305)))) (node (node (node (lf 1597575) (lf 35738222026805) (lf 62129856897103) (lf 116560312827956)) (node (lf 83418980732527781374738436) (lf 56629748359175) (lf 3178773) (lf 14227955796)) (node (lf 123705863954577) (lf 132506252353743) (lf 3490145) (lf 123705863954577)) (node (lf 11745419407) (lf 69825498701903) (lf 109961632350236) (lf 11745419407))) (node (node (lf 4764803079) (lf 7084401006900703232156) (lf 13577312605488510795824) (lf 123157516910646)) (node (lf 47832447000599) (lf 12101424440460528091144) (lf 3309867) (lf 15772418144)) (node (lf 8412526040113757855906) (lf 6241820741) (lf 3449251) (lf 8412526040113757855906)) (node (lf 132503030849681) (lf 1585320401323032608) (lf 10604232734) (lf 132503030849681))) (node (node (lf 86321394720901) (lf 864796144030826654) (lf 1024053) (lf 12885778496)) (node (lf 120407194837147) (lf 6241787981) (lf 3440961) (lf 120407194837147)) (node (lf 11342766217) (lf 1761493) (lf 116557896908816) (lf 11342766217)) (node (lf 1499191) (lf 1612345848116068390) (lf 14362632278) (lf 1499191))) (node (node (lf 1812127763) (lf 42336097181701) (lf 210015244501054) (lf 16107724912)) (node (lf 8191210140077751713934) (lf 14966989007) (lf 3375445) (lf 8191210140077751713934)) (node (lf 15906250925) (lf 1126021967331868826) (lf 109961363914776) (lf 15906250925)) (node (lf 1482905) (lf 1941613) (lf 13423149128) (lf 1482905)))) (node (node (node (lf 1409359877) (lf 68723839311925) (lf 69826438094895) (lf 126455917625396)) (node (lf 117108525670533) (lf 127007486189767) (lf 3473689) (lf 14228111444)) (node (lf 1351843) (lf 123709085556881) (lf 3457383) (lf 1351843)) (node (lf 8781505959783715618958) (lf 69825364418639) (lf 125354795368476) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 35738356211759) (lf 132507124990128) (lf 15772074038)) (node (lf 100615985488007) (lf 14027399367) (lf 3375413) (lf 15301853284)) (node (lf 56628540137479) (lf 117112082825364) (lf 3359103) (lf 56628540137479)) (node (lf 8855301943827497320616) (lf 15504023779) (lf 12080930868) (lf 8855301943827497320616))) (node (node (lf 87420906365063) (lf 1441187619047604256) (lf 16980599003) (lf 12885934144)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 3547567) (lf 85837127663781805736280084)) (node (lf 10994736881380318609442) (lf 15101239497) (lf 131951059927056) (lf 10994736881380318609442)) (node (lf 1396149973036613654) (lf 130857387704518) (lf 15436374118) (lf 1396149973036613654))) (node (node (lf 7748434236364146507923) (lf 125908377215173) (lf 3195139) (lf 116561655005256)) (node (lf 53330676293663) (lf 13893165199) (lf 3424599) (lf 53330676293663)) (node (lf 15906349229) (lf 68725987057749) (lf 125354526933016) (lf 15906349229)) (node (lf 864791196094234776) (lf 132507057823949) (lf 15302197348) (lf 864791196094234776)))) (node (node (node (lf 13221568645) (lf 103916399665309) (lf 132507191861423) (lf 138550545711156)) (node (lf 7822230220957885309060) (lf 127008023044231) (lf 3211559) (lf 14362173526)) (node (lf 1351717) (lf 8855446076609906966728) (lf 3211631) (lf 1351717)) (node (lf 35737416605713) (lf 123710025097375) (lf 11275583518) (lf 35737416605713))) (node (node (lf 13356032135) (lf 69823350956063) (lf 2056403) (lf 12885450816)) (node (lf 18143619768341) (lf 1679555) (lf 3359031) (lf 16107044971)) (node (lf 127004935774343) (lf 188022327394326) (lf 3506559) (lf 127004935774343)) (node (lf 6863008549520194945170) (lf 129757741858980) (lf 12886237248) (lf 6863008549520194945170))) (node (node (lf 927837191354310790) (lf 581699) (lf 2072701) (lf 14362001475)) (node (lf 846764701413228684) (lf 15906480269) (lf 3424585) (lf 846764701413228684)) (node (lf 1925295) (lf 1745049) (lf 10200834072) (lf 1925295)) (node (lf 855784546461073558) (lf 57731273498697) (lf 16912769148) (lf 855784546461073558))) (node (node (lf 46730922074131) (lf 7822338331541218279556) (lf 3326211) (lf 15772221512)) (node (lf 35736342700049) (lf 1712209) (lf 3277149) (lf 35736342700049)) (node (lf 3288719399) (lf 105181121531399715726917660) (lf 131951596797976) (lf 3288719399)) (node (lf 16845873339) (lf 132507057627309) (lf 16107503728) (lf 16845873339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a365c28b0675 0x11ba366c4950a5e 0x13d41a046cf8486 0x1b460638491091a) (w 0x13d2369c38d0681 0x1b5e26e86d58a72 0x124436cc539097d 0x1b7606181d30db7)) (q (w 0xe4436746df8116 0x1b8616e80e08d9f 0x11b2371c0af0185 0x1b5424846e5881a) (w 0x11ba374c33d0dcf 0x1bae27b84850a76 0x14da376c0b103a5 0x1bac19e46ef8a72))) (q (q (w 0x1bce05883990de3 0x17a2369c0a90da5 0xfd430a46f583ea 0x1a2a37bc61d0c3e) (w 0x1be6349869507ea 0x1bee306835b0c1d 0x1bf6321835b0c89 0xd961af83650ced)) (q (w 0xd942b7835b0ae1 0x1bd60f986f486cb 0x14dc37fc5390a0d 0xeb2381c3ad0e03) (w 0x1c1626984890a1e 0x13e628b852709f1 0xef2383c53509e1 0x1bfc27a470987ea)))) (q (q (q (w 0x120c28483ae8dff 0x13d419d470b89e2 0x1bfc19d470d891a 0x143e288850e8e1f) (w 0x7c42b4471189a6 0x1792389c6f50ac6 0x11ba38ac1ef03ea 0x14e426647178476)) (q (w 0x1c6e36c84cc8e33 0x148a38ec25703a2 0xfd423445398a72 0x1c3e38783ac8e3f) (w 0xaec257850509d5 0x834232472182ae 0x55c24084b08e47 0x1c9611584648963))) (q (q (w 0x12e2393c45902c1 0xfec23444b98a6a 0x1ca638c85368a6b 0xdba395c1f50c05) (w 0x12bc0ab472d88ae 0x14de29c8536895f 0x34619480d106dd 0x14e624684f50679)) (q (w 0x1cc61d6872f8a0e 0x7ac0a3815d037d 0x75a399c11903e2 0x1c6c12a47358476) (w 0x1cde09e85f28e37 0x74238ec23b0e39 0x133412a47398476 0x8ec38d81d08e77))))) (q (q (q (q (w 0x1cfe22785808e7b 0x394179836b0749 0x9dc1e040e581da 0xdae22d844884ef) (w 0x159c1d2c1e70ac5 0x1d06229857688b7 0xcea07bc0f70ab9 0x1d0e262848909f6)) (q (w 0x1d1611d838b03a2 0x14ec27bc52f09ed 0x158a3a4c33b0e8f 0x14bc26f474b83da) (w 0x116a3a6c50b09bf 0x116e2c181330e8a 0x14ec260c52f0981 0x1d4623781d10e9f))) (q (q (w 0x102222dc45b0e25 0x1d4e1de83c102ea 0x886110822902c1 0xa141a7845b0ae5) (w 0x116e1c5833a8453 0xefa3aac0cf06dd 0x8b40b047578802 0x9c17047598446)) (q (w 0xb2c0b08015080a 0x37c06780cd00e2 0x342170c75901c6 0x13c165801508ae) (w 0x5ea170c2e100a6 0x1c40b08015004a 0x119c07180df08b2 0xc7c16b82d900c2)))) (q (q (q (w 0x17402f875905c2 0x11ba012c119031e 0x80c125405d8e02 0x11fa02fc0ed01ce) (w 0x6ec22440618902 0x5ee28884fa80e3 0xb660e381d903ed 0x1592170c23b0ea1)) (q (w 0x115c22444678e96 0xb2c202816088ff 0x11a4232845708b2 0x11542b844818eb2) (w 0x1d6e18483ac8e97 0x8a42b8845508cd 0x119e38882548453 0x7c42f947118756))) (q (q (w 0x1d7e18483ae8ebb 0x10dc17683ff0595 0x10d21ffc2630872 0xeaa21ac43902de) (w 0x113c30747618dfe 0x122427d833e8ec7 0x1a23b2c1d7098a 0x7b42f84767820e)) (q (w 0x122426281d48ed3 0x1db61a0876b89f6 0xd6c15b84390d25 0x61c0a681468edf) (w 0x40c10b873c8ee3 0x7c430886470ee7 0x464316814703da 0x17ca3bac7370266)))))) (q (q (q (q (q (w 0xfc35387750276 0x1db6057876c8eeb 0x180c142838b0bce 0x1de61c5876c8eef) (w 0x1dee09981e30eed 0xa142f487450bcd 0xd6c2f7477d8266 0x1c3e184870e8eff)) (q (w 0x17923c0c4390bfd 0x1dec3be81e1089e 0x1444271477b8eea 0x1dee3bd860289c7) (w 0x1e0e3a2844f0c09 0x1e0c3c2c76d0c45 0x1d9c2ce47838716 0x30c02380830ab2))) (q (q (w 0x16bc2468491018e 0xe3417b82ed097e 0x1db4150868503aa 0x18841ad8103015e) (w 0x1e0c34b86570c7a 0x7b40f8814d029e 0x98c3ba877b027a 0x1dd601f8133050a)) (q (w 0x18ac30787730c89 0x4cc09e81ed03e2 0x126e245849a8ee7 0xd3c34b87730be1) (w 0x31a3b9c2290eea 0xc341d647758142 0x1e0e04285888ef7 0x11e623d84790001)))) (q (q (q (w 0x11ee0c6818704b5 0x17ca074c0cd01d1 0x11343b947878e8a 0x1e26192836a8ee7) (w 0x1e2e30682710c29 0x131a3c6c2690782 0x4ec0b044c78916 0x122e24584bc8f1f)) (q (w 0x17fa25ec1f10bc9 0x12ac0ab47918612 0x139e27382ba8957 0x87e113821f02c1) (w 0xab2113c5270a49 0x9c41f183af0e9a 0xab2292c5f70612 0x1c23c9c27107c6))) (q (q (w 0x5340b0814708b2 0x46421c8435030e 0x10d60f6860080e3 0x7b43cac4550c41) (w 0x5c409647978c06 0xef401484690392 0xb660a582d88f33 0x17da3cdc4010f31)) (q (w 0xb2c3cd879d88a2 0xb64224845707da 0x52c08c826304a2 0x4bc0ac81468f37) (w 0x52c08c81eb03c6 0x4643cc812f8bd2 0x52c09747998296 0x4b40028732825f))))) (q (q (q (q (w 0x11240ec81c705b2 0x4bc20082cb08ae 0x1e6c3cc83e902ea 0x52c01f811904c6) (w 0x4be14d83d3068a 0x17ba16cc4550bc9 0x115430e45258a4a 0x1e6622a86068e67)) (q (w 0x1e6e05382430dbd 0x1164224820706dd 0xff41fd81610596 0xd140a6843707d2) (w 0x4641318733068e 0xf541e9829b0276 0x1e7e22886f68e67 0x17a399c1ed0e65))) (q (q (w 0x19442c685a5004a 0x3c408180fb01ea 0x149c27040258752 0x165a3d1c4970f43) (w 0xabc1bc82690782 0x142c1848793075e 0x121c2708495090a 0x22c3c14485892e)) (q (w 0x1ce03981be890f 0x322270c4550c09 0x68c38e45978f46 0x123425f87388f07) (w 0x1e9608183ad0a0e 0x15323d3c0f50f35 0x1cf23d4c309061a 0x1834240858f042a)))) (q (q (q (w 0x46433f86430c52 0x1c2c199467f8266 0x11543c6858906f2 0x1cf2385c309090e) (w 0x18dc3288463041a 0x1c2c24083e907da 0xd1c1a480250cfe 0x7c4399842703da)) (q (w 0x464131813d0276 0xa641e9803f0266 0x4bc11487970536 0x3b40838544804b) (w 0x1b7c38e80a10346 0x1e0c2a2467f8476 0x38a385c0ed020e 0x2542a28107009e))) (q (q (w 0x2d438e80150346 0x19fc2f2822b0e16 0x40c3d283910b3e 0x2562f4830904c6) (w 0x9a424184f10665 0x14941d783c10a12 0x40c2c38379010a 0x133c12b44838612)) (q (w 0x98c0a0848089e3 0xa64241829b0232 0x149614285fd07a6 0x6343d283830129) (w 0x14940a385e7031e 0x4cc08c82850906 0xc2414c83d3007e 0x4bc11487970bd2))))))) (q (q (q (q (q (q (w 0x12140644095804a 0x121602385448907 0x3b408681090906 0x179c3cd859e8213) (w 0x1612084c08b0212 0x3d423d80ed044a 0x179408480f101f6 0x78c0a3818f031a)) (q (w 0x2541a3834903d6 0xf4c01f8119050a 0x9409782290f2e 0x42636683ae812b) (w 0x75a086c403077d 0x2542f7412f814e 0x11a204ac0250532 0x17fc20283ff02da))) (q (q (w 0x115c22c82cb02c2 0x98c0ec844907da 0xa6c1e983d50232 0xdba0ecc3450282) (w 0x51c0ae81eb00e6 0xdbe22b803f0232 0xffe08180fb0b19 0xdbc0fb81c508c9)) (q (w 0xfec16584570892 0x98c1a385ff086e 0x61c0af829b07aa 0x76401f8119028e) (w 0xd141e98025012a 0x11d42398000804b 0x57e21a861e812b 0x4f4300418788aa)))) (q (q (q (w 0x4be121812e838b 0x61a0ecc1f10c01 0xcfa012c44d004a 0x1016057836f8ed6) (w 0x4cc14284358c76 0x943528229038a 0x1b8c373833e838b 0x11340e24473815e)) (q (w 0x11d605781d4838b 0x133c241c52f0929 0x162c3a2859c892b 0x39402087748a4b) (w 0xc342a4810700d2 0x124428383ad05fe 0x18e42d184f5091a 0xa141c5874508b6))) (q (q (w 0xc3630181030752 0x13142f3823903ad 0x1b4c05484fb0912 0x1d8422d430d861a) (w 0x1e1c35344898716 0x13ee099828503da 0x13ec2c2c4550c21 0x13ee1148025015e)) (q (w 0x13ec316845b0c79 0x13ee27a8025050a 0x180a33fc1190ee1 0x4f414285f308b6) (w 0x13ee27a802509f6 0x116c39b87350c59 0x1a9a385c133050a 0x13d427d870b067e))))) (q (q (q (q (w 0x13ee0128285097e 0x162a385c1e10f29 0x1c2c31e473386f2 0x63409d830c8e17) (w 0xde42928481031e 0x18b431b84390912 0x46414282630cfe 0x40c1ea803f0266)) (q (w 0xfa41f68460831b 0xeac1c58584831f 0x63c240858706f2 0x63409e814103c2) (w 0xadc08c82630e16 0x940e28367052e 0x8a408183a9065a 0x63627d848d0a0e))) (q (q (w 0x11543c381ed0c21 0x1014353418f8e8a 0x940c6818f038b 0x63614281330452) (w 0x18f20c7c1330389 0x63e0c7865703c6 0x71631181e10f31 0x7140f581e309c1)) (q (w 0x17cc0998778838b 0x7b42f442b783e2 0x191c1c58784861b 0x63c0e281cf056e) (w 0x4cc1428025031a 0xd6c15040258452 0x63e1318687031b 0x17c20e2c29b0be5)))) (q (q (q (w 0xfc0e2818f069e 0x1df430141c5804a 0x71609d8141038a 0x1e0215bc177045d) (w 0x98c3b782a105da 0xf5401f8339004a 0x13ee14b85ee8913 0x13ec150835b0be1)) (q (w 0x98c28383ad0612 0x11406444fb807e 0xe2c38684fa8a4b 0x40c19c8025050a) (w 0x122427dc6030452 0x13ec2f444898bd2 0x1234266825889f7 0x116c23284f5041a))) (q (q (w 0x180c2ff8071087e 0x98c15082c705da 0x66401f8339050a 0x1c6427a40718206) (w 0x164410a845b04b2 0x1bec34886970902 0x1c4152829706b6 0xf4c14282630206)) (q (w 0x51c0f080250452 0xf5401f8119038a 0x17a427d84890332 0x1dbc17682a080e3) (w 0x66613184270872 0x18e43b6838b0d8d 0xb1e19c8199050a 0x18a21e9c4050c79)))))) (q (q (q (q (q (w 0x1e143a281030e1e 0xf4e14283d30716 0x1bf431587450d2d 0xb1c1e982a506b6) (w 0xa14038813d029a 0x8a41ea803f0266 0xd6c3434071804a 0x8542c842998532)) (q (w 0x120434b82c78e7a 0xd9c30781030536 0x98c34886450c56 0x8a409981190752) (w 0x940388299038a 0x16aa1e9c1ed027a 0xe442a885930ece 0x1cf43d281a3042a))) (q (q (w 0xbb418486a70e3a 0x184433c810305ee 0xd3c323818f0c5a 0x8a401f813307a6) (w 0x4f401280710532 0x53e0a7814d03da 0xb1a0c7c1990d45 0x183c34b84810206)) (q (w 0xd3c34886450c56 0x5340a7818f0536 0x464131813d03da 0x8a41ea803f0266) (w 0x53603881c5004a 0x17c40a7c34f0be5 0x1c60128071029a 0x17c41a787770be5)))) (q (q (q (w 0x4cc03881f103c6 0x18c2038c0250452 0xd3c150414d88a6 0x112c2fb418f84c6) (w 0x7b43b986008333 0x9f41e041c580e2 0xb1e225868a8533 0x9434a81c50ec5)) (q (w 0x12fc0ea402580e2 0x32c06e41c5891a 0xf4e22786c885ef 0x10161a086ff0759) (w 0x180a240c7a3018d 0x1802244c5f30716 0x4cc21a448d83ce 0xa6c3b9848d0d4a))) (q (q (w 0x1c60388229050a 0x636131834f0319 0x63a114c1e70bc9 0xd6c01f802500e2) (w 0xc242024025804a 0x63e22a869480e3 0x9221ac1e90049 0x1e1c2f344bf86aa)) (q (w 0x13d40fa802489eb 0x12fc21a82850266 0x12fe12186f2886b 0x1bd227ac4550c89) (w 0x1a5a21ac025086a 0x10d439544fb88aa 0x81c2244025804a 0x113430742098412))))) (q (q (q (q (w 0x161622a8688886b 0xf0431bc2db077d 0x1bfe0f685f48deb 0x1c2e21c82d7086d) (w 0xa5e14d829706cd 0x1c3614583990681 0x11aa387c05900d1 0x14bc29d4719881a)) (q (w 0x1cde1db83da8e6b 0xac239ec2f50845 0x1cd428a42b18dae 0x145e29385168e6b) (w 0x82a293c059032d 0xfd4231420b819a 0x1a4c206868c8e8b 0x1a8c14586808ec3))) (q (q (w 0xde01b83da8ec7 0x11c2030c0610001 0x135c26a47298e52 0x5ae0b581b689ab) (w 0xf5a28ac52f0a29 0x1b5c159452f876e 0x840b981308ecf 0x46c0df476f822e)) (q (w 0x11761f6845c837f 0xa82212c3eb0849 0x99419542a184c6 0x9fe130827e8657) (w 0xa0a140c2610501 0x4640a3428384c2 0x52608c8148828f 0x108a151c2630545)))) (q (q (q (w 0xfa4203442387d6 0x10261f48408880f 0x4b2098c1170261 0x81c039412d822e) (w 0x81e1f5873c80e7 0x4e21f5c3e507e5 0x97c1494139822a 0xa5612f82948527)) (q (w 0x1c321f9c3e70831 0x11f400044198152 0x623b800088fb 0x55a23bc4a702ad) (w 0x12b40ab44a78952 0x12a627482ba82af 0xaea256c4eb0575 0x144424c42bb89da))) (q (q (w 0x127626b849c8933 0x223bc53108ed 0x14cc25340018a66 0x128629684a0894f) (w 0x55a26bc52d09b1 0x148425441578a42 0x136628285008953 0x12b223ec50508f9)) (q (w 0x132c25244ad8a0a 0xb0e1618014894b 0x52132c2650029 0x98c00a426184c2) (w 0x99e133801484c7 0x5215fc2bf0029 0x17b400a42c98592 0x13a633380148997)))))))) (q (q (q (q (q (q (q (w 0x52275c6590029 0x190400a44ed8cba 0x141633880148a03 0x52288c6750029) (w 0x198400a45218cde 0x14c631380148a5b 0x52299c6690029 0x199400a456d8ada)) (q (w 0x5630580148bdb 0xb2a009c0130595 0x2416545c58b8a 0x3e00782ca8013) (w 0x1ca165c5db0b89 0x47413340738236 0x99e2d984ca8237 0x13aa265c5d509d1))) (q (q (w 0x172c27644e98b8e 0x13b62df850089d7 0x1442280c5df0a09 0x177429045058bc6) (w 0x14862e7852c8a23 0x14ca296c5bb0a61 0x15842b645318bae 0x15b62e985ec8a67)) (q (w 0x1bb200ac5b70029 0x131c0e942398472 0x8ba2ebc5410b8b 0x118421d84590362) (w 0x11922edc3f508d2 0x185a2efc40702ee 0x185a2f6c60d0516 0x1182305c61d081a)))) (q (q (q (w 0x102c23645df8bbe 0x1906081875e8c4f 0xad232cc0850665 0x5bc393465d8612) (w 0x11e20b7c46908ca 0xe1c23746618146 0xc0c18382ba8ccb 0xe8419287548ccf)) (q (w 0x14741f543a188ae 0xe3c15d43eb895a 0x199438083aa8a3b 0x74a334c371070e) (w 0xe1c1d5466f8146 0x119233ac3710ce3 0x55c264470d88b2 0xdcc3384157843a))) (q (q (w 0x132603d847c843b 0x24007801309d9 0x1c9e1f7842c8ce3 0x198239ec307075d) (w 0x1bbc24846618156 0x1dce377846e8ee3 0x1dd60c0818308d9 0x60e0c0818308e1)) (q (w 0x12ca1f9c3f308d5 0x924293477788ee 0xba417583ca8a4f 0x12d623c84b485d7) (w 0xe023bcc30109cd 0x11e427f807f00f6 0x11923bec4e70952 0x11aa0e6c1cd0882))))) (q (q (q (q (w 0xb9c23543e787ce 0x9823c0c38f075a 0x19c23c1c1170052 0xc4c03346518ca2) (w 0xa6c17e467180b6 0xe8c02d83130836 0x10740a083d88f0b 0x2400785208f0f)) (q (w 0xad2350c6a10026 0x9523a6c3ad0e9a 0x1254064478d89aa 0x1e663948256892b) (w 0xad23cdc6d903a5 0x11aa3d1c4970f42 0x6440b047a58816 0x10f422c83db07ae))) (q (q (w 0x1eae234846507fa 0x4be097874f0d9d 0xf72231c45908c5 0x3c3c146cf883a) (w 0x1eb600482808e9f 0x1ebe1c783870959 0x1b6e06386db03ad 0x1ec61c7838709cd)) (q (w 0x14d23d9c54108d9 0x1b341d647b58456 0x1e6c26647b78192 0x1eee11d879a8f73) (w 0xf6c1eb8191028d 0x120e24184f08f7b 0x19a278c70108d5 0xa52033c1af00b2)))) (q (q (q (w 0xaba14ac2ad0086 0xa5415a4701850a 0xbae17583ac852b 0x692149c0330525) (w 0x4dc0ea47778eee 0x12bc255847d0cc2 0xb9c17183ca8f7f 0xc2c1d642e785d6)) (q (w 0xb642f842eb8202 0x1f0e22985f68f83 0x936126815d049d 0x93e2fb84530bc9) (w 0xcf23e2c6ef0dc9 0xfd423047c78732 0x1f2e22686008f93 0x18023e6c44d0be1))) (q (q (w 0xd401b47cf8332 0xde1848730806b 0x522397c72f0755 0x52601f819107aa) (w 0x17c21eac6d50d95 0x1e742f8473188aa 0x103c14483ca8fa3 0x103e20684708513)) (q (w 0xfe61fc8129077d 0xf623e9c3f50bfd 0x116a012c3d7004a 0xedc1df47d5850a) (w 0x1f661db83bc8faf 0x19623edc3530bdd 0xedc012465984e2 0xf3e27c83ce8fbb)))))) (q (q (q (q (q (w 0x1f3227cc5370859 0x9042364537869e 0x1f7e36a833e8483 0x11b23f0c28b067d) (w 0x9c419947e38e6a 0xcfe057833e84e3 0x196a224c3b70891 0x1f9e1a787e588aa)) (q (w 0x17aa3f4c1f10bd5 0x1f9c30487eb83da 0x1fb604180c28fcf 0x1f923f7c1030185) (w 0x198c3f5860906b2 0x1f9604284728cc7 0x1fae04283790665 0x1fc61c5823b0dd5))) (q (q (w 0xed22e2c5c509f9 0x84c12c47f3863a 0xe2c37547f58342 0x11a212fc25f08b6) (w 0xeec19b47f7844a 0xd0c37380c28777 0x1fee3dc82548ff3 0xd0a376c7430dd9)) (q (w 0xfd41df4343815e 0x1ff60e483be8e87 0x97a3ffc047018d 0x19cc3f4863f0476) (w 0x198c31287e70cbe 0x18961c5871684bf 0x118a31fc0f904a9 0x8ec0e9446387ea)))) (q (q (q (w 0x1bb23f3c0af0cc7 0x8ec23642438486 0x1fa638184708ddb 0x1ae18c805300d5) (w 0x10da400c22b0e3d 0x1dda401c43b05e2 0x10da2e0c66b0b82 0x3f412a466b883e)) (q (w 0x20161c683aa8eef 0x1cee10a80fd0e75 0x4b20f2c1e50bd5 0x79412f417382e6) (w 0x2400984ea83cb 0x108a348c691001e 0x6a421b48078316 0x20262348759083a))) (q (q (w 0x202e16983690575 0x5c4406c0290259 0x118421e83bf077a 0xa22407c3f50e3e) (w 0x40c07b428987c2 0x3c009853281ef 0x74a2bec57d0012 0xe2c19e4811815e)) (q (w 0x20560f685b09027 0x19240bc17b067d 0x146206cc06901b2 0x4a40864519902e) (w 0x5ec40985e09033 0xb6c13f481b898a 0x11d608a8474903b 0x9fa40fc38b08d5))))) (q (q (q (q (w 0x4ec367482187ee 0x208e050834a8d9f 0xf64412c2f50541 0x201607a8804904f) (w 0x16c2414c1f10b61 0x11542da45b183ce 0x5e4203482b902a 0xdd439e417985be)) (q (w 0x20ac1ac85c885bf 0x11d4057881a8e7b 0x11d42d885b888eb 0x16c63f8881288eb) (w 0x11d42e8481b815e 0x45417044758e7a 0x4540f485b8822b 0x17841c584750abe))) (q (q (w 0x20a42de873d0ba2 0xb860d3870e822b 0x173223ac2cf0701 0x172208ac115069e) (w 0x20542da811508aa 0x157e014827e822b 0xc561fd83150875 0x15aa2dac2250a69)) (q (w 0xf9440541e583ca 0xf961f283ea8ad7 0x26e04d8005013d 0xaea04fc2dd01bd) (w 0x132206fc37106ea 0xeea1f5c1150102 0x119423481cd087e 0x1d3a1ddc0990456)))) (q (q (q (w 0xae421c841f0026 0x4c4203828102a2 0xcdc0b0802905b6 0x116422b811702ea) (w 0x73423483ed087e 0xa604c822b0e4a 0x266234817901c5 0x5e61fe81b30875)) (q (w 0x38c002810b01a5 0x34e3b7813101c2 0x11a2070c4570e49 0x1b9c19f413185b6) (w 0xae637480c28367 0x4540d285c10969 0x12d60fc81d085b7 0xcfa264c28b0795))) (q (q (w 0x1f7c28345b98dae 0xe3435345bd875e 0xe2c2d7438d8722 0x1f1a1c6c38d0b56) (w 0x59c1f245ab8162 0x1c620b3c42d0862 0x1ee412943e58e06 0x43c07345c18476)) (q (w 0x2a41ca833c81cf 0x17262218336872b 0x17361d682cf0755 0x204ac1150129) (w 0x4540304001822a 0x11e608a847880c3 0x12ba23ec11508f9 0x45425844af822a))))))) (q (q (q (q (q (q (w 0x12ae08a84aa8963 0x129a23bc11508ed 0x45439044a7822a 0x55e08a81568ba3) (w 0x19822f0c1150ef9 0x4543df4661822a 0xd3c1af8572822b 0x1a1c1aa85708daf)) (q (w 0x1ba62e682ba8dcf 0x1c0e23e84a30271 0x11d4387c4a909fd 0x1b5e36b86e688eb) (w 0x10c2373c78d0a81 0x2bc15c44318612 0x24007856c8e43 0xaea357c6af0026))) (q (q (w 0x20c2c8473d80c2 0x1e3a3b7c08b0e9f 0x574117477d8232 0xa7c1ed422f82b2) (w 0xe14273478d827e 0x9ac39e478f8712 0x1efe2af83be8f73 0x1f1e1df880d0779)) (q (w 0x1f7e1c587f10681 0x1e4a3b9c7730999 0x131c0e84793850a 0x83c10984b083a3) (w 0x202e08182568fe3 0x10c4406c7c50a45 0xfb423086c0902b 0x1c6c40843e987d2)))) (q (q (q (w 0x7b4227861a87db 0x11c21f4c5fd07d2 0xe2c057823b0bae 0x17f636a87e08baf) (w 0xe2c3ef83c90ea1 0xf26057823b0bae 0x1b2a08fc11f0385 0xe2c40f853b09ee)) (q (w 0xa2c3a487188c37 0x1b2e02286608d83 0x30a1a1c38b0685 0x8d423640a38146) (w 0x29405680608e37 0x1d461ba83ae8e93 0xb6057802d03a9 0xab2253c4a7093d))) (q (q (w 0x4e2172c2e505d2 0x8d425742e9894e 0x4cc0eb44a7847a 0x12a427f837e903f) (w 0x246048807686ff 0x12a613982870e79 0x12a20a2c14507b5 0x5ca254c26b051a)) (q (w 0x10f41de40218042 0x13fe201812c82e7 0x185430b86f70fb1 0x5861f481609053) (w 0x87a3acc3e90eb1 0xfa43a9421f87d2 0x8861f482208ea7 0x5ba004c3e90011))))) (q (q (q (q (w 0xfa4007416f87d2 0x4e1f48012801f 0x1eb23d5c3e90f55 0xfa440447ad87d2) (w 0xfa61f4877c9013 0x12ba3bec0090029 0x1074293482b846e 0x1df20d7c141035e)) (q (w 0x99a293c013001e 0x159a3bec0090026 0x12ba416c6050116 0x161a417c20f0426) (w 0x22c30948318436 0x22c30e48338aea 0x2342b248358afe 0x15da046c4870ab6))) (q (q (w 0x58241bc6150116 0x58241cc1a90362 0x37402880cd819a 0x1692028c75901c6) (w 0x58241dc10b0226 0x1dea123c249048e 0x5c42344249820a 0x1dee007877c82e3)) (q (w 0x1ee20c2c1850271 0x224030427384e6 0xc3c1da477d80fe 0x91c0748160861f) (w 0x1f241fa817281d3 0x1ee641383da82e7 0xf62091c1230219 0xf3c19f4827883a)))) (q (q (q (w 0xc3e1cf830e879f 0x11ca41ec40302c1 0x1354295483f8516 0x210620583d88a57) (w 0x1134341484388da 0x186e206861a908b 0x1d1e3f087470dc9 0xf041df80271039)) (q (w 0x207629e86e4804f 0x211e14881370ec9 0x21262b6802b08f9 0x1f82425c0350f71) (w 0x183430b85ed0562 0x9cc263866e8563 0x2bc3f0884709fa 0x4ec21183d6908f))) (q (q (w 0x95a426c7b90542 0x114430a484f8a56 0x185c30584c890a3 0x1f6420587268993) (w 0x16c4303460b8fba 0x152393c605015e 0x16e417240558622 0x120c06342e5850e)) (q (w 0x95a241c0470346 0x3c42645b9833a 0xc442ef843d08ae 0x3fc1da8547063a) (w 0x31a429c61f01e2 0x7b442847a38f46 0x215e11d862090ab 0x210242cc27f0ea5)))))) (q (q (q (q (q (w 0x2134294842d027e 0xc441db84e30c3a 0x151c15882b50fe6 0xa9419c80ff0182) (w 0x102c29742b1876a 0x10b414285ed09c7 0x130c3d08227055a 0x151c3f9861d03a6)) (q (w 0x42c15887a3008e 0x181c05786f30b42 0x159404682a503e2 0xb3c31082b18e2a) (w 0xda4172837f05a6 0x215422686130706 0x2140f3825f0c0a 0xcc438a81ed0aca))) (q (q (w 0xcc6378862085cb 0x1c542b280af05ca 0xb960f681e70c0a 0x10b4264828509c5) (w 0x1e8428b8227055a 0x1fcc30e88110986 0xdfc2a382ff05a6 0x3c407c80ff076a)) (q (w 0x184c38a8565089a 0x1b741cb83690706 0xcbc38a8565015e 0x2bc17283310c42) (w 0x15940f8860710aa 0x79c12f86050e2a 0xd8430642ad83da 0x7b430982ad05cb)))) (q (q (q (w 0x181c0f3860510ae 0x9fa156c1ed03e2 0xef41df82d5024e 0xaca197c461087a) (w 0x10c3b343318f42 0xac42548273067e 0xed417f832f07de 0x97c046807f0216)) (q (w 0xe4c1cb82a510aa 0x1bc41c186f30b42 0x79c3028565015e 0x113430f8715065a) (w 0x204203fc1ed0c26 0xac619984f3098e 0x1cdc2628285102d 0xedc1e0814b03a6))) (q (q (w 0x97c13488470c2e 0x1bc41c9839710aa 0x79c3028565015e 0x1fc15881ed0e2a) (w 0x79c30287150aca 0x120a03fc2ad03da 0x1fc31042ad81fe 0x7b430982e503da)) (q (w 0x181c0f3860510ae 0x188203fc1ed03e2 0x2bc303807f0b62 0x7b4302856503e2) (w 0x124203fc1e70e2a 0xfa441342b18bfa 0xdfe21e845902c2 0xf72241c5c50fc1))))) (q (q (q (q (w 0xa3439e44a98816 0x125624a82548993 0x12a2079c0f30185 0x89c21944a9850a) (w 0x138e0d082588867 0x19aa28bc2331055 0x14a611187591072 0x14a423188391005)) (q (w 0x209c0b0446387ea 0x91c0ef84450376 0x1b3c3ac87aa848f 0x3ce05480f28a53) (w 0x17722e2c75908c9 0x922f6c1170e86 0x1dac19e45fd8f4a 0x4cc142836e8de7))) (q (q (w 0xed21b7c3d907ae 0x17a179c2f305da 0x1cf621082f905f6 0x64c0ca80e50e6d) (w 0x1cf639e84230322 0xb623b3c8250f79 0x4cc39b476b83d6 0x97413947e1850a)) (q (w 0x9ce23d882684bb 0x181a23dc1f10ed5 0x11ec22a876b861a 0xef427f83c08fe7) (w 0xee01d83da89ff 0x13a2401c4550ac9 0x205e0098009001e 0x582412c3fb0875)))) (q (q (q (w 0x9420e841b0596 0xff421e845708b2 0xff40b0482b87f6 0x11643c3846907fb) (w 0x16523c3c465087a 0xc096484181f2 0x1c5e3778716908f 0xef41df81310abd)) (q (w 0x4c61fa8745087a 0x20f22fec43d0bf9 0x1cf43ee474588b2 0x1c8608187208e7b) (w 0x177a41ec0030ecd 0x1d1423445df85ae 0x11823a2c75908ca 0x9fc27f45df8bbe))) (q (q (w 0x432426c00309ff 0x94a0b8c40302e2 0x67441742538a56 0x1d41b6832a90ab) (w 0xdb608e85ec80eb 0xa22f6c45f1051 0x7bc2b140298776 0x16c41b085f48777)) (q (w 0x1fcc0f085e7015e 0x180c16c85ef0776 0x4c40e487d69053 0x7842f3485787ea) (w 0xe2c39083ba90b7 0x1c863f9885b0bea 0xcb422888570bed 0xc443bd4857854a))))))))) (q (q (q (q (q (q (q (q (w 0x38423483b50802 0x1b6440f485d8456 0x1b8c14284910e6e 0x21742c380f90fca) (w 0x17dc1c18545021e 0x2bc22886f1055a 0x12fc2cf87210476 0x216c3f988570bfe)) (q (w 0x1d1c3e946e38776 0x8ac22884690bee 0x2bc23980f90b0e 0xa2c3f9885b0476) (w 0x20a41dd86e30bf2 0x1382239c2d90c06 0x1b8e23984e183ce 0xff2278c4f10759))) (q (q (w 0x1d64232846908b2 0x1c860f3860487fb 0x16c422a82e50c25 0x1592172c7f3015e) (w 0x1f4e22a874783ea 0x11cc3ca86e305ca 0x159a172c47303da 0x322371c1f503ce)) (q (w 0x10ea3f2c0ff008e 0x3b2197c32f0352 0xf40c982e10762 0x1ee439b83d9006a) (w 0x43c1db813b00b2 0x207e0578482806b 0xdbc263840b0f65 0x207c30b83b703a6)))) (q (q (q (w 0x1154228823b0c2a 0x1f4c3f984e1015e 0x7b423982e50f2a 0x11040ef42e588e6) (w 0x138607c80c288e7 0x161a0e2c1c50921 0x40c2ad47b3810a 0x16c430147d381fa)) (q (w 0x1fcc2f3881f815e 0xb642fa81e10ac6 0x20a40f782d89053 0x11640ba80d29053) (w 0x8ac0708469039a 0x1ecc2b140d38e4a 0x1e406981ef02eb 0x34e16c882905ca))) (q (q (w 0xed2392c10b0769 0x42c1cf80e300aa 0x160c2be84bf0aba 0xe0c087885c80ab) (w 0x12fc37885450b3e 0x17bc2ff823b055a 0x100402a80af0c06 0x11a4094812b06c2)) (q (w 0x200411580e1039a 0x1e442d81750fe6 0x34c16c882905ca 0x1e6202ac2d903de) (w 0x22c39340d38826 0x1540f388030f2a 0xb9441987f304a2 0x1ffa094c3610217))))) (q (q (q (q (w 0x13f442985470936 0x10e419f83b1063a 0x6a4367841d050a 0x185c1fe880907f6) (w 0x20dc1f183df106a 0x16dc046845f0672 0x79c41680af0fe6 0x42c02a861900fe)) (q (w 0xb9404581290c1a 0x20d437b832e82eb 0x1d141dc832d08be 0x151a0e6c08d0b6e) (w 0x12fc15685a1006a 0x8ec0e683e10c2e 0x18340ba87450c42 0x79c41680af0252))) (q (q (w 0x22c30c85b700fe 0x42c3f980550672 0x7d440182e5011a 0x15602a81ed00aa) (w 0x11c203fc23b0bcd 0x111420581df0462 0xa1405083db07ba 0x1b54377845b067a)) (q (w 0x1c340b0410b8716 0x10f423241298442 0x6be0d783fc82eb 0x12ba0e6c0550be1) (w 0x83c10984a701a6 0xd8434440d390aa 0x1a2c1ac86a88443 0xb661ac85f48457)))) (q (q (q (w 0x122427842e58be2 0xc2408183390c06 0x17bc407840b0bfe 0x17c4172835b004a) (w 0x158c12783b700aa 0x16940d7854a85cb 0x194c2df862307fe 0x9ca0d7c10101ea)) (q (w 0x1b34061427382ea 0x179c0f185e8865f 0x107421c42e585ca 0x96c0d5816e873f) (w 0x95442a82568357 0x25c071425b894e 0x79c1724097809e 0x6260c4816081c7))) (q (q (w 0x11f412d80d309c5 0x1edc289804509aa 0x34e0818309075a 0x176c03081210c61) (w 0x87417f83010576 0x181412f85cd075a 0xb6a090c58b0c6a 0x60c0b18235008a)) (q (w 0x96412a87e50192 0x141c26a849b0dde 0x18e408181210a26 0x181431a862301a6) (w 0x20ac232412184be 0xbfc0da843b0307 0x8d617583ad0a92 0x141c37785fd08c9)))))) (q (q (q (q (q (w 0xd6c3148103046a 0x20241fa814c846b 0x18e42dd81c30242 0x181431a862301a6) (w 0xa9c19d412184be 0x126428780c9075a 0x48425b84bb0daa 0x34c31c8235041a)) (q (w 0x294056863d0716 0x40c31a860504be 0x18ac1ad86290c46 0x204c31e40d380aa) (w 0x34c06184910daa 0x18a2069c6230206 0x34c317412186b6 0x125a069c2e501c6))) (q (q (w 0xd6431540e38662 0x15406981e7029b 0x34e17281f105ca 0xa6211ac1a1094d) (w 0xe7a16dc3b7024e 0xcc61fe81b5063a 0x8461088219095d 0x86612a823504b1)) (q (w 0x20ba11ac6d51025 0x55612d821902aa 0x34c371421988fa 0x24c17b40d385ca) (w 0x96e18886908127 0x114c34580350e89 0x3cc27085a90b22 0xd6432285cb0a9e)))) (q (q (q (w 0x2bc19c80c5008e 0x3ce15280d300aa 0x198c172c3590c89 0x15407984910db2) (w 0xdba079c0d3015e 0x11b4115840b076e 0x8ec263854108a6 0x2bc02a86630fde)) (q (w 0xbde05785388457 0x1ee401e803901c9 0x4cc1db87370462 0xcf4379864b0dd6) (w 0xe2c07a85a508a6 0x3c419c822b0c92 0xe615280af0186 0x1b5433188130c91))) (q (q (w 0x3cc01c84910db2 0x1a5a01cc0d3015e 0x1ad201ec05506b2 0xaba072c0af0fde) (w 0x4e41d7828d05a2 0x12ac2e884a1060a 0x962079c3850712 0x58e10981c302c6)) (q (w 0x4e401680f30679 0x73c12f84ab0942 0x58c361802d815e 0x2bc0ea83c50206) (w 0x1ad440882370466 0x1b543d084d30a26 0x126424d84b90db2 0x3942498491092e))))) (q (q (q (q (w 0x195c0698039007a 0x8ac06940398072 0x3cc01e80e481e7 0xcc19f40e581a6) (w 0x1b0c25584a10272 0x8cc057866303aa 0x40c0b18811046e 0x134c331803d0d6a)) (q (w 0x126425c86d90daa 0xf1407284930922 0xbda019c0d3015e 0xcc37e403d8716) (w 0x11ba019c0550072 0x3aa01cc4c70a82 0xbc41778197019a 0x39601e8490819b))) (q (q (w 0x1882019c1f10065 0x184c3f78491007a 0x183c0f883590c0e 0x15406980af0066) (w 0x34c0e781f68067 0xd642f840f38066 0x20420e1c03300aa 0x8940d582310072)) (q (w 0x3c407d85450b0e 0x2bc06280c3008e 0x180c072838b0b66 0x3cc06980330bea) (w 0x1dfc2f840398386 0xcc02a803901cb 0x1541ac85708067 0x15dc3ea87368073)))) (q (q (q (w 0x4cc29d84f708a6 0x18942a084c70e72 0x159401c85750ad2 0x158a01cc0d30066) (w 0x160c019803903e2 0xff42c540338066 0xe608c813d0276 0x1632069c43d1085)) (q (w 0x1eb419b40f39076 0x9820e1c43f08ae 0x9e4165800f0026 0x5041fe422b84fa) (w 0x4f609e810a84fb 0x172213ec11904f9 0x2fc10c42d184d2 0x2b603e8087015a))) (q (q (w 0xad4159826d0991 0x10c14686d08433 0xbbe116824684db 0xbde22b83230ea9) (w 0x165219dc0af1025 0x18ba09ec58b027a 0x204c1b7c35903ce 0x134314439f8daa)) (q (w 0xc24083805105c2 0x9241d6854905fe 0x2b41c584d30a1e 0x188c31786390b46) (w 0x79c12f85bb0c6a 0x4f41cf80a9017e 0xd640f8808300f2 0xeb41848120809b))))))) (q (q (q (q (q (q (w 0x79c31186390206 0x134283836f0716 0x632026c1f10066 0x172417682810006) (w 0x209c1fd83f50872 0x14a420e813d8352 0x16ec2c583fd1012 0x1340f3835b0072)) (q (w 0xe6019808300f2 0x15401c81e70c55 0x1c12026c2d90073 0x17fc2f780ad0612) (w 0x2fc1c585eb0bd2 0x8d41c586ef07ce 0x1e443bf40ad86b6 0x17a42838103075a))) (q (q (w 0xe401980ad0716 0x17142c340ad809a 0x42c2fe81190282 0x2fe1c580830dde) (w 0x147c0be853f07e5 0xd0400083fd02f6 0xc042f585b30b0e 0x21c04182a704da)) (q (w 0x17bc213838b00fa 0xe2c1e283ad018e 0x63608181ae8217 0x167c13e8179048d) (w 0xbac2d985870a8a 0x1e1c13e82ee82f3 0x5e42e3858f0b4e 0x42c17f80a10152)))) (q (q (q (w 0x1244283818d075a 0x109c1ad81f7017e 0x20c026838b015a 0x179a026c0390066) (w 0x78c31c40ad83c6 0xe4056804c817f 0xe601c80550be2 0xacc35482850e6d)) (q (w 0x11b2026c6ad0432 0x10ac23640ad8852 0xe5c1c980ad009a 0x25c0498848809b) (w 0x41c356820d105e 0xfb4060804c8127 0x5f409d80930b82 0xab42a9810700a2))) (q (q (w 0x97c03e808700f2 0x20c2ca85d3039e 0x16ac2d684c30f42 0x5ec2638541067a) (w 0x192411d8663098a 0x19ea026c0af03e2 0x17d4026809386b6 0xd6435880330072)) (q (w 0x1ee416882ae809b 0x754381802b051a 0x4ec19d84fd098e 0x152c2d2805102fa) (w 0xffc08180f50b7e 0xc241d680f10182 0x97c05780790672 0xa9426e81f1039e))))) (q (q (q (q (w 0xf1401e850705d6 0x16c4329402b8716 0x2bc03e80870056 0x1540f886fd03e2) (w 0x17a2015c0af0b62 0x25e01580af0b62 0x8ac21085b30e89 0xeb407880990fba)) (q (w 0x115c19b803d0a0e 0x161c1128465087e 0xe2c04180790612 0xac2ff80970056) (w 0x154026802b01ca 0x4f2015c0390066 0xd6c40485290276 0x70a026c3fd083a))) (q (q (w 0x11943d5843905da 0x203c2da8225035a 0xff420e804d03ee 0xd6c1ac85950ba6) (w 0x16fc026858c812f 0x60c3fb409983e2 0x7dc2c380ad844a 0xac04b85b10132)) (q (w 0x73c019808300f2 0x177a015c039015e 0xed409d803501a6 0xcf42d4838300a2) (w 0x5ec2a081110b56 0xab426284c70a9e 0x7c4172823b0cc6 0x1a4c2e580af0672)))) (q (q (q (w 0x8842f880550cee 0x164401c80790d12 0xac02a80330106 0x19140f885f0806b) (w 0x2bc01a85b1012f 0xd602a802b0072 0x126404cc0ff0ffd 0x198c19884c50a9e)) (q (w 0x172c0e7864503ee 0x89408982728183 0x88433b83fd0182 0x3062c885cb0d12) (w 0x191415281f101c9 0x3041d485b106ce 0x15419c802b006a 0xe405780330106))) (q (q (w 0xd61c580368057 0x89402882450355 0x40430385a10a8e 0xd4078810301ea) (w 0x184c2db85890df6 0x1e402a860f06b2 0xde1148605015e 0x3ec01a835b0c19)) (q (w 0x8a430280af006e 0x15430783590c26 0x16dc02685e4806b 0xcc01a861d00f2) (w 0xd602a802b0c1e 0xde01582290c09 0x173410e83010bc1 0x9b428383ad0756)))))) (q (q (q (q (q (w 0x3ec01b80af007a 0x1bec01a85890102 0xe2c304861908be 0x15430783590c26) (w 0x4a015c02b0066 0xb8c2f0403581a2 0x31c1d685cd005e 0x3d43698395100a)) (q (w 0x19cc1c685af0152 0x180a017c3390d86 0xc7a01bc02b03ce 0xfb40298231019a) (w 0xb8409d882f00c6 0x1640ac817d034e 0x11f42ac810700a2 0x178c0208043008e))) (q (q (w 0x1ad408186730d86 0x1fd40164039854a 0x20440ea8233046e 0x1b543d084d30a26) (w 0x125c24c849b0db2 0xf1401c80c70922 0x40c36380af0d86 0xd6c342402d8d6a)) (q (w 0xd640f88657005a 0x1e403e80870c06 0x18f401980830b3a 0x7da016c02b006e) (w 0xba01cc0ad009a 0xbe24c817b0a1e 0x13632b81f10c05 0x16bc01784c50472)))) (q (q (q (w 0xdc31e8039005a 0x117c35a85e30b3a 0xd6404380830056 0x15434b803300f2) (w 0xac310802d8056 0x254247808e8057 0xc0c256402f83ca 0x5542e683ad043a)) (q (w 0x41c028403781fa 0xeb410e877880a3 0xac1d240818b9a 0x4cc254845a811f) (w 0x1b54377873908e2 0x25611d838b0db2 0x1cf415a83e30aed 0xbc0788019002e))) (q (q (w 0x13742838037075a 0x1b42ae8095099a 0x16c405080b30162 0x79419c81f10ad2) (w 0xc242c1838b0af6 0x1542b883590aea 0x23c2b185670afe 0xd9401585650066)) (q (w 0x1cea00cc02b00aa 0x156c389823b012a 0x6404785670072 0xd642ba85610aca) (w 0xcc03c80550ae2 0x151200cc02b0b06 0x6ec15b402b8346 0x11cc0ef846508c2))))) (q (q (q (q (w 0xce1af8018805f 0x15401981f50be1 0x20c15c40338032 0x32201bc0af01f6) (w 0x1204159403981c6 0x5cc22b822a80db 0x256231808f8f92 0x106c11584570f91)) (q (w 0x2a61fa87dd0fb2 0x582056c1eb0619 0x116409188390cd6 0x90a058c3f5087a) (w 0xa8c17e40b38732 0x33628c83ca8183 0x1c7c407843d0ff9 0x992068c3f50f92))) (q (q (w 0xf842fc40e38596 0x15e2072c5ff0bde 0xeba07fc59901f6 0x446182810b86fa) (w 0x145a089c0af0c51 0x4ee12c82550342 0xe02085c3070215 0x1bbc3c0413d8e1e)) (q (w 0xeac1b9866682f3 0x8dc2dc4183875a 0x636256813b0422 0x6ae256882f0275) (w 0x1820d6c0af0fd9 0x15e20d7c08700fa 0xb541de41bb8032 0x77e18f81c385ae)))) (q (q (q (w 0x79605785b10d79 0x14920fbc3eb0421 0x127c251800107d6 0x62e0c581528003) (w 0x193432186c10ca5 0x11dc25942198716 0xeec12741a5834a 0x216c05787de843b)) (q (w 0x2b414585f50c06 0x1242056c24f043a 0x2b42fc421d87aa 0x179a056c3590bde) (w 0x640f083bb1036 0x180c2fa80ad06be 0x1fe03f86028443 0x88400c81eb0bd1))) (q (q (w 0x7cc2f440ad815a 0x2b61ac8221015a 0x1c520f9c41b0a5d 0x4141d64221889e) (w 0xf5c01f8146820b 0x14ac217422587b2 0x8ce0fa85f28453 0x184211cc1930495)) (q (w 0x1a1a121c60f00aa 0x11c33b424588aa 0x1542f942478a9e 0x15434842498be2) (w 0xd34348424b8d42 0x1044238424f862e 0x5c061426d871e 0xa441e74017818e)))))))) (q (q (q (q (q (q (q (w 0x7d41334273826e 0x18b402a862a84fb 0xa363b98254850b 0x1c2151c3d50a0d) (w 0x114c34540718516 0x20c15884e0854f 0x46408e83da855b 0x1c008827c8563)) (q (w 0x114c00a427d801a 0xade22984ca8567 0x1f5a13ec27d0ac1 0x343dc42b987ea) (w 0xf0a165c11d0232 0xb4608e811707ea 0xa3e09b828f07a1 0x132a16bc4550b95))) (q (q (w 0x45c37a42d98896 0x1cd413642e3823a 0x8ec40e42898512 0x6ac0f685b685cb) (w 0x1d7c1d682d306d2 0x150429f84d50a1e 0xb94113842d0dca 0x16cc11d85d90b86)) (q (w 0x9f40818309081a 0x213c21841ab87c2 0x67414481aa85cb 0x40c11d840d05ca) (w 0x14b20d5c3e104fa 0x44006800703ce 0xbae36580c88513 0x14b4176c1e704cd)))) (q (q (q (w 0x3400380110356 0xbbe22884ca8357 0x1c29881ab0bc5 0xf620d5c00d0022) (w 0xac208cc11d0232 0x109c0d58119040e 0x7b4133411982b6 0x34003801102b7)) (q (w 0x7c42d941ab8b6e 0xf2a08cc1190b7e 0xb5a149c3cd0526 0x47408b85d504ee) (w 0x6ac22981190b8e 0x4641ac85d28233 0x1c006801505ae 0x1c008815b0022))) (q (q (w 0xbcc1504119801a 0x6ae1aa857c823b 0xb241a886af0206 0x9de08c82bf0586) (w 0x13aa158c2ef09d5 0x13040e942d788aa 0xbce0f6801485df 0x2841a784eb0dbe)) (q (w 0x99413183830696 0x141411d82770232 0x99613382ed0a5a 0x103c20583d70a61) (w 0x464131811b08e2 0xd443ad86ae85fb 0xc0c1a988168607 0x99417e853f0a1e))))) (q (q (q (q (w 0xb24176852d0476 0x9dc08c82bf0586 0xb0c15f81ab0a0a 0x108a0d5c1190592) (w 0x9961ed83d70322 0x9de27384d70525 0xb0c0d581f10ca1 0x99c08c82bf0592)) (q (w 0xa4e22585008357 0x205a176c44f0a01 0xafc16182c906b6 0x99c17982d70232) (w 0x132c0ad82b285e7 0x98415f845f0ea6 0xace213811b0232 0x141217ec1f50031))) (q (q (w 0xcfc27e84c70fce 0x7c40f384ed0a5a 0x14c414581f50a66 0x56c159850105fa) (w 0xb0c0d586a105e6 0x99c08c82c9057e 0x6ae0f6862082b7 0x180a133c29b03e5)) (q (w 0xfdc1de41ab8356 0xafe22986b68567 0xd3c342883f0d4d 0x641e942c386b6) (w 0x1af41a786a70593 0xb0e2c181c10586 0x10ca179c1e70c79 0x6843c784d107e2)))) (q (q (q (w 0x1c618480710276 0x4ee1c483010809 0x102c21b83f507a5 0x71406343038d8e) (w 0x31a09bc043026e 0x1b220e2c0af0366 0x16f42f1837b012a 0x71415584050f1e)) (q (w 0x114c35b8303019a 0x4dc23c828b0d86 0x2563638673015e 0x2bc09a82370ec9) (w 0xf840388516819b 0x334417809507da 0xa2c09b847d08f2 0x1c605786730d86))) (q (q (w 0x195c03882c90d79 0x1a140f881510d4e 0xd641ad834f0d6a 0x1f404180870b3a) (w 0x160c0e082f30586 0x40c0f8865680e3 0x1f41ac86b480fb 0x1cac301858300e2)) (q (w 0x108a038c6970356 0xc4063407d82b2 0xec3de40318086 0x2561db83c08077) (w 0x1f8a066c72b0b05 0xb9c13b41378476 0xd4c121415185be 0x1bec306861f065a)))))) (q (q (q (q (q (w 0x15941e486068357 0x181430b81f503e2 0x187c2f281e705fa 0xd3c30841c58c42) (w 0x8ec3904237838a 0xbac17742778c42 0x11b42a0853b0936 0x181409b828f0efa)) (q (w 0x1ec41c780df07c2 0xc2420687e906ea 0x9dc0f386190c12 0x8dc30786210356) (w 0x1f1428341378e8e 0x4dc147c309075e 0x4de13b81ab0c42 0x149a155c1030e8d))) (q (q (w 0xb0e21c870b0626 0x149c029831900cd 0x17a164c107083e 0xb2421283a300b6) (w 0x17e0da81070586 0xb7e30f85b707f9 0x954106813110a1 0xa941d7851309aa)) (q (w 0x6ac185861f0c1e 0x126c3be87e485d7 0xe3c27280ab01be 0x11c3a682b50f46) (w 0x5cc3c542b58616 0xb5429342ef84d2 0x1bdc23181730876 0xbbc15a83df0c2a)))) (q (q (q (w 0x151c16f81a905d6 0x18242db83a100be 0x8dc30783c50c32 0x188412881ab054a) (w 0x15940f3860504ee 0xaac09b861d03ea 0x17e0e286110c3e 0x31c06180430bc1)) (q (w 0x17342488301002e 0x1743dd83ad0756 0x151a00bc391014e 0xbfc18584390592) (w 0x71430883a10356 0xb2416141738c3e 0x125c3d082ae8593 0xad436d80c7078e))) (q (q (w 0x5cc1648547008e 0x16dc1fe82ef0352 0x168402f80a10742 0x18140fa8565002e) (w 0x187c09b861d03ce 0x1844155860f0cd2 0xa9411b8277038a 0x182430c86210356)) (q (w 0x4dc175861c82e7 0x5cc11b82770556 0xb24338842482e7 0x6d4083804f0586) (w 0x2e400a81730a8e 0xf141d0805f016a 0x7d42b280170b42 0x4dc30e81e70c0a))))) (q (q (q (q (w 0xaac30786690c3e 0x8dc13b81c50c22 0x182430c86210356 0xc4c2ed8850802b) (w 0xc64412405f8c1e 0x2d402f8526816b 0x8bc212405f836a 0x17c1628469086e)) (q (w 0x1f9202fc3c5036a 0x17c2a3830b0212 0x162404683790f3e 0x18740fa8565002a) (w 0x187c12882ab026e 0x560d582370c1e 0x5600a81f10c0d 0x133437780d308c1))) (q (q (w 0x8b4111825507d2 0x185202fc469041a 0xc243ee83dd0f26 0x1bbc26f86270c1e) (w 0x9541f484cd099e 0x17c10681770446 0xd3c0f386050476 0x181c0e286110556)) (q (w 0x6ac00a861703e2 0x13e205cc61f0c42 0x119430a80d307c6 0x102c21085270802) (w 0x5d401240d387de 0x1cdc15e84068213 0x187c06982070846 0x34e30e81ab0c42)))) (q (q (q (w 0x424069870d07d1 0x5c2d083a10612 0x182430c860f0cd2 0x79c302823b00be) (w 0xaac1a781f50aca 0x7c430381c50c22 0x18840d580150c2e 0x2e630e80b90c3e)) (q (w 0x17c05c840310a1 0x181411d82ab0c1e 0xd3c0f8860703ce 0x5430b861f0c42) (w 0x97202fc1c50c22 0x13843f5826d0156 0x126c38386ef0cde 0x144c2848507098e))) (q (q (w 0x162404683790ebe 0x181411d866900be 0x7d40f3860f0aca 0x18840d58619069e) (w 0x18440f886070556 0x182a02fc61d038a 0xe443f4408d8552 0x1e1405a85268173)) (q (w 0xbbc380852881a7 0xa942db80470616 0x6d4069410989ca 0x2ac38184b481a7) (w 0x67c0cd81570112 0x95433787e5018e 0x1354263849b1016 0x34c2a380470212))))))) (q (q (q (q (q (q (w 0x186430480d50742 0x17b2044c6170c3e 0xde43f5865904d2 0x1dd43d7821081a7) (w 0x202c12a81110756 0x1c1c26a86ef0a12 0xde406984f309de 0x5c2d080890b12)) (q (w 0x1814307823b0cd2 0x17c21381e7069e 0x181c15581f50aca 0x1864304801503e2) (w 0x18440d586210c3e 0x184a00ac5e5038a 0x90a00bc01506a2 0x184c30f801706b2))) (q (q (w 0x5e2268015802a 0x82202fc4350029 0xfc08e407580ea 0xd841db852f07b2) (w 0xf6401f867e8113 0x10c23c403f87ae 0x1c542b240d3808a 0xe4407a83ac8213)) (q (w 0x4de33a8150823b 0x2020a8c3b70f19 0x64c21141738f62 0x5de11d825682eb) (w 0x9fa091c3b70245 0x16020c9c02305ba 0x6220cdc60103ea 0xdaa0b6c1fd02da)))) (q (q (q (w 0xae42ee41898652 0x14420cfc1170232 0xa7c0a2415b82b6 0x6ae08c85dc828b) (w 0x39a0e2c32508fd 0x15ca073c0cf0736 0xef2108c57100aa 0x113c35242238456)) (q (w 0x8b600c85f28457 0x8be103815d08b9 0x75208cc11906d9 0x6aa0c2c1d3030a) (w 0x46405841ab85a2 0x466188824e8163 0x11d209dc2870275 0xe6c3924237859e))) (q (q (w 0x93e004815a8487 0x1a2a12ec0cf0196 0x1df213bc69b00aa 0xa1e06480c70156) (w 0x1fba154c3050ea1 0x11402186610bc2 0x40c27382bb050e 0xaae1ba837106ee)) (q (w 0x10c030877d0145 0x74a030c287008a 0xa740f940a383f2 0x74e1db82b3001e) (w 0x3e411d86e70dd9 0x7e602a884483e7 0xa1e02a83510d39 0x1a3214ec0d30955))))) (q (q (q (q (w 0x17e2143c28706b2 0x120a157c63303ce 0xd3c0c742b58476 0x187c1ac818e8573) (w 0x52161c60103da 0x144c0bc401583d6 0x21620bcc4910936 0x9943de82bd0006)) (q (w 0xa843de42c5876e 0x1aec30d86828593 0x5c1ac860e859f 0x17e1a7805e802f) (w 0x79c302881b0c41 0x5c309805f0c22 0x4242f284bd0c0e 0x17e1db83f8802f))) (q (q (w 0x1902084c455002d 0x5a168c10308ce 0x11340c342d5889e 0x61c34a42dd80aa) (w 0xbae0f5801685bf 0xb7a177c44f05bd 0x7c439842f38492 0x7c42f782eb06b6)) (q (w 0x19dc0fc867885fb 0xb7a0fcc35906a2 0x121c3a742df889a 0x7b42f342ff802e) (w 0xc1e0f682d48607 0x1154315430d8c76 0x18b418180188633 0x1f22194c35f069e)))) (q (q (q (w 0x18aa091c12306fe 0xc0e18183290212 0xca61ad83530509 0xfe1d9803f0871) (w 0x9fc1df812b0f8d 0xa8415e87530812 0xf641eb81590286 0x9620a1c3b7044a)) (q (w 0xc0c18642258452 0xb52150c5e70453 0x624009430383c2 0xc36181848c8313) (w 0xedc01282fb0845 0xc7e178831e8663 0x9418f833100c9 0x92218fc3a9076e))) (q (q (w 0xcc60f3830d06a6 0x3da112c7230449 0x89407887d301d2 0xae18f802b0f52) (w 0x100c010801d02d6 0x102c3ec809507de 0x13fc0cf8251004a 0xedc18681e703c2)) (q (w 0xfbc0db802a803b 0x7c01183bf021a 0x10fc193801d0f06 0xaf417c834b09fe) (w 0xf6c132814103ba 0x67c12880250816 0x5140f081e7061a 0x3b407b401d876e)))))) (q (q (q (q (q (w 0xe84017402181e2 0x167c11f80b88047 0xc242f7402b8c06 0xd1c01080230056) (w 0x240e281db04a2 0x6543e3840109fe 0x524103817502b2 0x94205801d0536)) (q (w 0x7840f3830d076e 0xc3419881e70492 0x740f385fe803b 0x7615081e90542) (w 0xc3400c81e70be5 0x740f4834f03c2 0x79c068401d8542 0x76150830d003a))) (q (q (w 0x78c00e81e70bd1 0xd442fa401d8542 0x8e13d80088043 0x1aca012c01d0041) (w 0x74181802b8586 0x7a4116401d8542 0xa840f08025003a 0xaa00ec2a103ce)) (q (w 0x79c1144025889e 0x164402a8592805f 0x3a60f087c08173 0x5c017801d0f85) (w 0xb1a00ec2a103c2 0xaf4426402f889a 0xedc10384230f7a 0x3de0f6810881db)))) (q (q (q (w 0x7b400c82d50d91 0xd3c353860303ea 0xcf20a0c7970d2e 0x2bc2704145870a) (w 0x10c00081848293 0x5a000c0c700f6 0x6436b404383da 0x64227819a8033)) (q (w 0x660f6801703ea 0x56622c81bd0891 0xfa40b0818b07b1 0x6607b801882d7) (w 0x108407641858ac6 0x612076c01d039e 0x18dc04a418b8442 0x1f1c407807c836f))) (q (q (w 0x4260f7810880fb 0x62c00c835f05e5 0x660c28355030a 0x38a0c2c21b03e5) (w 0x20c430040e38012 0xffc06585a48317 0x502065c10301ea 0x175c0a0403d807a)) (q (w 0x164c0c2864681eb 0x62e0c585e8830b 0x6f6009800f049d 0xedc0a1883d10b1) (w 0x4ac011809483b7 0x36c02783208257 0x9a06dc00304ba 0x1f8419f40278396))))) (q (q (w 0x14ec26384f703ae 0x2bc11d86ed0a82 0x3720e5c01d0032 0x12fc0e580d501e6) (w 0x17a206ec5f3003a 0x1d406e81850396 0x74205841d02c2 0x5040f6805f0596)) (w 0x6405e8367004e 0x13c017076e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421996660030802705517647504845879403266069),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,12953026612),(11,1474612),(12,1892376),(14,1892406),(16,14429782112),(17,1031444175261311109),(18,16912220213),(19,328071917083962412807278364593274181623860),(20,139102516584605),(21,16912449632),(22,76473081297118850762317849),(23,15302557821),(24,10330505465492771381255),(25,139103724535895),(26,9224371949235441213587),(27,29319919505384022590332953),(28,257515709381291294091886362632),(29,8523413684433464918167),(30,15238050989730165088281),(31,72846562322416267360125089),(33,1384500),(38,1032256),(40,76470978287233507569860753),(42,16979255381),(46,194072325898302),(47,1085494519158710445),(48,1012719580079089380500709834777),(51,72845455265533977341075596),(53,72845344589573134576918664),(54,257515709381291294091886379016),(56,11073994836),(57,100067639189659),(62,626469901904019044556361597096),(63,100066832949311),(64,65803925514002631188525785215066701853),(68,8781690636508851781792),(70,61149173609760353216709393128880644105),(71,1139543212245557454),(72,63475284052849770200481939),(73,123159597285448),(74,127008962543780),(75,14227767360),(76,10330505479785952755729),(77,954862087519273109),(79,7564052382712339865754),(81,1396149423549374486),(84,9335137995816192090209),(86,9335079439123485098071),(88,9335183037310023884969),(89,572004986129932319),(90,1139543210634641553),(92,1139528367697264668),(95,131954348261430),(96,4827783005190447967763901656973446),(101,7084247863067324719129),(102,1032216),(104,139104396026024),(105,14647043593583743614985),(108,62870636581021727692275848),(109,39881079407247598168028128976189948037),(111,123314344747336099095494722),(112,139102919237789),(113,8043730788922128744582),(114,1080990367829262441),(115,68010157743385838343037070),(116,14228578472),(118,42041703736808003575542824551149109416),(122,69819524803338047913910297),(123,1384533),(127,8486204919017993150497),(130,12986944728737795022865),(132,1253461),(133,12987016787980898795549),(134,1139536614974136484),(136,12986944719391476154397),(137,7379517332449589927959),(138,421967749342159459622661945971799740268548),(140,8302016736099591921748),(141,124804368744580),(142,12987079838375883300889),(143,1387199398966370324),(144,117110202761270),(145,9335137995816191729826),(148,1139510223205400738),(149,8523427206229074026629),(150,810742502202318980),(151,4685909874125201203225),(152,9335137994715539505340),(155,267919558568477607174841064820129045995182326215622688),(156,1324114368627269638),(157,3579060206902842753046),(158,2515281262251981731506388558430236),(160,1892478),(161,41875550234859009012868098066849644712),(162,1540284404982276118),(163,819750800968704134),(164,84628017399257081986621460),(166,123707272626230),(167,14295564374),(168,1040457422433755271),(170,1000352270494138392211066626080),(171,307041168527758110209454997532),(172,9335092958719131476115),(173,131951194325124),(175,16912449588),(176,102266259734690),(177,96725429056282854917668884),(179,500916249433740747871160036878566971506754),(181,571996609321617421027366944904),(182,105016045478050),(183,1139514071697440930),(184,139103590695085),(185,65803925514002631188444720421774032925),(186,131957436039359),(187,11806488200064608370720),(188,1265581320789680160),(189,3514711),(193,8276094662233603991441753449431069),(195,16912449621),(196,8338856175002692501651),(197,1135012670489198653),(198,435580207154399965940830382033066233430045),(199,138552693194805),(201,116561655931021),(204,15302197373),(205,16912449560),(207,139103724937379),(210,33853833920188962826453008),(213,139103590449315),(214,84628017354219986402648089),(215,15089733919008555704326),(217,1265559328744988697),(219,1040457423172247716),(221,9334863232799689334808),(222,131956026753228),(223,837769598330101906),(225,125909249695949),(226,1139534965237276850),(230,139102449369175),(232,238048428613670),(233,8892371100950639181959),(236,16913014908),(237,41875550217527243446551633095086751912),(239,72543998803600184572494024),(242,69516998200529211267407897),(249,38387453349227657217417241),(251,2150098845719558013830939430526982),(252,15101132872),(260,124258908332187),(261,75564874335441879278280861),(264,1139528367697231896),(268,594280739471172763566899650624),(270,1265568126448885833),(271,851279847053607069),(273,8707894651365021622478),(275,3481969),(277,138552827101237),(279,9298289548613520146631),(281,14362550358),(282,1860056471602651158),(283,2515281262251981731508037960089628),(284,1076465876877131958),(288,1720444884026351671),(289,1013430326641549469),(290,117661971955765),(291,7822320286348798533641),(292,139102583947432),(293,9335034403677772824780),(294,105565935550622),(297,1661864000788856880),(301,68010121088617062100770900),(302,72543150154257864512987270),(303,1491011),(304,887298196832829572),(305,896305396087570564),(306,1080990919330218182),(307,1085494519158989007),(310,14093884491595690663998),(312,12544240884268099248148),(313,3837386685925652897799),(315,1139536064413335652),(318,1335320),(319,954875284611965060),(320,1026932878649892996),(321,1026937276696404100),(322,1139528367697477686),(323,139103657795686),(324,11342733366),(326,4685896368825488080928),(327,314470925933356882029019906080),(329,1134987379439861861),(330,54504960150234700186573878032471719961),(331,8523404684932469547160),(332,1031448573777313925),(334,2150116177182228783602249391816713),(337,1589827299619561545),(339,125358553333813),(340,12986944723789791436832),(341,381133865190019243308366335306573420093465),(342,255041944922882352690147565590),(343,15435874358),(344,1026937273072009348),(345,1085493419445952708),(346,38387195193896964582727702),(347,1026900988382969909),(348,138552894521397),(349,15053020595190753755202),(351,15301853237),(353,16913277052),(354,5111761501162993575770338171994280),(356,571996610354788228586070671494),(357,127007955943587),(359,623991300413729154540505931863),(360,279803768724151304958333386777),(362,1474685),(363,954843394345041973),(364,1026900988382969981),(365,1040457422299537541),(366,712789),(367,16913170517),(368,62870599741582824055120008),(369,15369609379),(370,2292184663456931848695686485114912),(371,108211847831768195266109472),(372,32040297616812779986280454),(373,1581108),(374,1134987379439861813),(375,16913170485),(379,9335052420825128099997),(382,1581128),(383,954862087518232597),(387,1384573),(391,1085491219147260063),(394,1139543211977056432),(396,116560446799925),(404,139101711286326),(405,981902380739747986),(407,1589788262325731348),(413,12618144956902162227225),(417,103367843486942513972305945),(434,5637734424),(464,1139531116677685405),(484,38387195238940657437827097),(487,31435871731111196889497625),(489,16912465973),(498,38387564200849228897583136),(500,1040433780048076967),(510,1139543208554152093),(511,864776896871931929),(524,103367843513964111937658905),(529,131957436039342),(536,111225344864159682557190192),(548,1126026915805282482),(563,1589806406750928928),(573,1581141),(577,3800421132488084480022),(578,756683907134595081),(581,3547445),(586,19647332235236435579535368),(588,3514649),(589,3547417),(590,3547421),(594,3350823),(600,1842030525603495980),(602,1396149423549374502),(611,3547447),(613,1026900988382969956),(618,3547457),(620,3318109),(623,3449161),(627,14610298737421724516418),(628,900800198816596040),(634,116561117970485),(637,14228111413),(639,5132016674573996467982646822371460),(640,1134987379439861884),(642,80273342496894),(647,3514721),(650,3449191),(654,1010197459362789713817104908354),(656,963850593599782998),(662,819735405523927094),(664,1035908187637710950),(666,139104395829436),(667,14429782141),(687,954875284611965093),(693,15053034108739421585474),(694,1008886589873487968),(706,123159530176565),(715,1481701871268823048),(728,4685909891719199383574),(744,262470492037476332793191841836),(781,4685981958111478079561),(799,11806208975238779346969),(800,106389641527147772022104089),(814,99136086640987943144554504),(816,14647012062339038109700),(818,1720444883154198590),(820,4685909893919564873760),(823,1396149973036507155),(831,100067437764742),(840,981901280825409620),(848,981902380337037398),(864,4685981958111276752969),(872,28412966809682178847457288),(874,3383639),(875,5772050456),(876,3383607),(877,18740379517029239962648584),(878,2287643980713353723924),(880,7564052382712138514580),(884,8276094660117651752209828521984032),(885,188574767759422),(886,1720444884026400823),(887,3383679),(892,8744711522236567945300),(894,105558754000960),(895,15033868384),(899,3416405),(900,1139543212245663940),(904,29319919527907518889558048),(905,524312),(906,1253428),(907,1860056471401144375),(908,1720444884228038750),(909,1720444884026400827),(910,4685765758937796493344),(911,139104396026044),(916,1445725306757038142),(918,1139532766213980314),(919,3579091739247999451158),(920,14228455477),(921,6715317457704702353462),(923,127008962560166),(924,1396185707835744294),(927,138548666081304),(928,125354526547992),(929,1139543212245663908),(932,15089828501747556081668),(933,116558433525784),(939,1139536614974398628),(940,1139514621251829917),(942,14362878038),(943,12987016787981905764384),(944,8855473099851636269140),(945,8855401035659521876039),(947,591805162583386717836973244550),(948,14228562004),(949,12885426228),(950,3468379737511575207961),(951,954848886466486293),(952,3137817),(955,11806353092076257116189),(957,119860593524904),(959,14295564360),(961,108312969494662),(962,8892371093253319286929),(964,1017933926738911410),(967,119687567288493311217205314),(972,38387453479834795660148768),(973,227053312335894),(974,15302197333),(978,210022760964190),(979,38386973823950984403214361),(984,119688342092277903713206338),(986,1139543210634682525),(988,8523413693230765883526),(990,8523413684433464918150),(991,71335072983978957992427717),(994,1860056472676524094),(996,139105000104165),(997,16912810069),(998,14228455549),(999,16913301672),(1000,15302557864),(1001,702645111263600673),(1004,129757876101316),(1005,14429782088),(1006,130857387728993),(1010,10330505479785952739345),(1011,11437553330685716389913),(1012,38387453493361538668937248),(1015,10330613566177009647636),(1016,15089914069593136472110),(1020,28412966809682178847457300),(1021,2398355985748178763798),(1027,131957436039345),(1030,1661898089072222270),(1034,2576145827361938065877154839117872),(1036,1139536614974202029),(1037,4685909891719199383577),(1039,6198542905763382616089),(1040,72846525419913222427287684),(1041,999917328870719511),(1056,8264843959344669401113),(1059,810742502202318983),(1061,8523413693230765883529),(1069,12148080694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512867,get4 s2512867 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512867 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x740e7803f0111 0x208404a403f876e 0x9c00181c9077e 0x344015803f0ece) (w 0x5c00e81cf03da 0x6405e8367076e 0xfe1db81b6804f 0x71c224822f0589)) (q (w 0x76c160832b007e 0xedc0f687670016 0x11a201fc01d039e 0x1d63ab84010392) (w 0x119421084570495 0x9fc04a81c90252 0xc01f881900ea 0xedc00e81cf0ece))) (q (q (w 0x191a01fc1ed0596 0x50a03ac64500aa 0x73c0f6803f0492 0x9e0138017003a) (w 0x9c1b080430be9 0x9c1a886fe804f 0x11443444027802e 0xfe01383510d52)) (q (w 0x4cc22188230db5 0x61a044c3dd07ae 0x114434d8055005e 0x5c3b4803f004e) (w 0x9c1ac86fe804f 0x9e00b81eb002e 0x9c2f4881b0281 0xbe00e801905d6)))) (q (q (q (w 0xba01fc1030bd1 0x1dc4235402f8086 0x1e408384850192 0x1b841c183a701e2) (w 0x102c104834b013e 0x99c00781d3043e 0x17c0b081b90f12 0xec3ee841d002e)) (q (w 0x6405e8367053e 0x73c15280270752 0x167a01dc3b7003a 0xec21f820b025e) (w 0x7414f87370266 0x53c1b381b9043e 0xea400c80bd005e 0x5c02f8161054a))) (q (q (w 0xee01387dd083a 0xd2413182090121 0x4ac01d87bd068a 0x73c0b081b90f12) (w 0x5c02f83b7003a 0xbc0a7836704ce 0xa941d48019017a 0xee01387dd083a)) (q (w 0x45c171827f0129 0xbc0a7803b000e 0xbc0a787d1054a 0x10a412081568077) (w 0x5dc14a819d0342 0x142c13584d509be 0xb4426d82bb0a26 0x97c15580610ebe))))) (q (q (q (q (w 0xc240818669039e 0x4e202fc23b04da 0x129405184b50156 0x6740d082bb0ba2) (w 0x144c0bb82550552 0x17c24c849b09a6 0x97c36c86ef04da 0x40c11d8669039e)) (q (w 0xaa428e83ac80bf 0x17c248850700c2 0x17c42ff86690612 0x40c0e7825f0bf6) (w 0x7400c83c50476 0xa42f4805f804e 0xbac06a801708be 0x24629b860080c3))) (q (q (w 0xbc01d80610be6 0x502017c0430282 0x17a42f8844d00be 0xea405e83670672) (w 0x10c06a82a5004e 0x1f3a01dc2eb0032 0x5c3ee803b0052 0x17a202fc043004e)) (q (w 0xec1a785f301ea 0xbac00c8043004e 0xee02f840b003a 0xfe00c803f004d) (w 0xaca02fc2eb0ed5 0xc941b340618dc2 0x3c07140a38646 0x121406440ab8312)))) (q (q (q (w 0x18404f8079020e 0x112405180ab0566 0x9c1d480bd076e 0x73c1268019054a) (w 0x10c01d803f003a 0x7f400b81b905d6 0x6640178203040a 0x8e437685410936)) (q (w 0x740e7840b0836 0xbac01780430076 0x66202fc14100be 0x9c021805f0fba) (w 0x1214044405f82be 0xa5c20d87850746 0xa407083670ef6 0x5c05e805f0f6a))) (q (q (w 0x8c415280270752 0x740e7824d0032 0xbc021803b007e 0xf4013402985d6) (w 0x34a017c01d0032 0x12440a480c700f6 0x73c12f84e7005e 0x64057802707fe)) (q (w 0x17ec17585e9003a 0x1cba017c0290b0e 0x52201dc38506e6 0x144c263849b0002) (w 0x4ec01d802f0222 0xf1405785e90b0e 0xffc00e81cf04be 0x9c00c82eb0052)))))) (q (q (q (q (q (w 0x7cc0a040018be6 0x1f74068840b0316 0x161c2f48019003a 0x9c01482eb0f3a) (w 0xbe000834f0be2 0xccc2fb82690119 0x1c1c11380c904e2 0x144c284850d0936)) (q (w 0xbc2ff83090ebe 0x9c1bc82eb07fe 0x640148587010a 0x10c000834f0be2) (w 0x1dfc02185f08003 0x17ca013c0010086 0x7b400080298fb6 0xb7c013801700aa))) (q (q (w 0x1f32000c027065a 0xd3c33c40278efe 0xd4c343402f86b6 0x1154017c02f0cee) (w 0x6405e81c1005a 0x114c34d403b8002 0x2f40e0802d007b 0x201fc0010032)) (q (w 0xb4122405f88a6 0x6405e80010382 0xedc3df87d880c3 0x52c423814680f7) (w 0x73c17a84210e6e 0x21600081c1003a 0xedc00182db0591 0xc8c22b84488113)))) (q (q (q (w 0x88c20086a0811b 0x108c0ae81bf011a 0x4b40a587b90016 0x73c0b880850112) (w 0x40e0802d003a 0xa941db8019017a 0x1a6405487dd0076 0xb4030803f06b2)) (q (w 0x6405e80010382 0x98409f85f2810b 0x108439b816102b2 0x1a643ee85cf05ea) (w 0x40e0802d06b2 0x43414c8019017a 0x21404a8335076e 0x17ca044c061007e))) (q (q (w 0x2f400081c1005a 0x574211408d8032 0xfa4425816a813f 0x434044808d013e) (w 0x1a643ee80a9010a 0xfc1db806106b2 0x40e0802d0b9e 0xec1528019017a)) (q (w 0x100c1f48736805b 0x1cb403d84ff068e 0xd3c01d82a50582 0x1cc22383b7005a) (w 0x40e081bf000a 0x1182002c01d039e 0x110400281bd0802 0x11543768644800b))))) (q (q (q (q (w 0x191201fc4910dde 0x362030c5a50f4e 0x32405385430082 0x18408187ef0fca) (w 0x1dc07780790136 0xba2030c1c1017a 0x59410780310d1e 0x5dc12a873908aa)) (q (w 0x1bb42a084d5098e 0x18406584f50476 0xd241a3815b007e 0x5440be8195068a) (w 0x201c0ba826503e2 0x1f401181410846 0x7140de84010fb2 0x6400e83c5000a))) (q (q (w 0x102c1a780010382 0xa941db81df0fba 0x1601683510076 0x8e0cf812301a1) (w 0xd3c01180050b09 0x16000802d06a2 0x421187dd0b09 0x140ae834f06a2)) (q (w 0x153a002c02d0046 0x115438e86930346 0x19fc03284f50206 0x2540c9801f0b0a) (w 0x73c193815b024e 0x1cdc0998141003a 0x5440f882fb05e2 0xd4414b83d701da)))) (q (q (q (w 0xa941db8019017a 0x7041a780230076 0x7e01680050002 0x22c17f8107048d) (w 0x3c424c80c3018e 0x2ec0ea80eb098a 0x11241a582010142 0x116400f820902b2)) (q (w 0xbe417d816102a2 0x100c099819101da 0xa5c03d873707ae 0x67c0118005057a) (w 0x70405e81cf076e 0xa9400c801d0002 0xb41a783510076 0x1402f868a800b))) (q (q (w 0x422a802d069e 0x7e02e811c800b 0x8e000800505dd 0xb62d281f10b3d) (w 0x762000c44f0001 0x16c40a04031800a 0xc605780310caa 0xd3c00280010d49)) (q (w 0xc400e40238046 0x401580190046 0xd840fc4001800a 0x660f582d4800b) (w 0x17da00ac4530029 0x64300801501a2 0x5c1ac8730802b 0x11ec2f8401983d6))))))) (q (q (q (q (q (q (w 0x8e36085ee803b 0x9c30d85370be5 0x642fa80010bf2 0x72013c0150bfe) (w 0x17d430d85f3069e 0x17fc00085f90032 0xd6c0e64015802a 0x180400a85ef0052)) (q (w 0xeba00ac603004e 0x207c2f44019865e 0x17ca00ec85b002a 0xd542b1402785ba) (w 0xc600a85e90206 0x5c38a801d0ac5 0x2442f98601089e 0x3ac0b68062803b))) (q (q (w 0x3e404181628077 0x14c0338758807f 0xc3c12186910a6a 0x14e08785cb063a) (w 0xe741d081190769 0xc5c12d405d821e 0x186000868c80bf 0x1a1c34983830d82)) (q (w 0x17c1da80638cee 0x17434b8053021e 0x1761b0801701c2 0x27402882e10be1) (w 0x172c18d83630096 0x2c02e81c1021e 0x18c34b40038006 0x14c08783b5073a)))) (q (q (q (w 0x120c346400b8006 0x2dc11880330c56 0x39c07586870142 0xec402f80cf0742) (w 0x15c00186770016 0xe02e81c1021e 0x1d6400d80590075 0x56c232804f01b6)) (q (w 0x17c12e8457006a 0xc5c188831b0762 0xc029810f0b96 0xc08783b48007) (w 0x2e1b086768007 0x1a1c019868d0d82 0xc1c1839d0d2e 0x14c349805d0382))) (q (q (w 0x5e09280168007 0x197200dc1c10375 0x67438e40338b2e 0xd641224035826a) (w 0x9bc019403b8d32 0x4542e88087008a 0x1b64377866f0482 0x1fa41c3838f07c2)) (q (w 0x15aa019c40d0612 0x954320842d0fe2 0xcc26685070a46 0xb943f481a1071e) (w 0x10341f08103006a 0x1a72019c3090476 0x194a01ac06100aa 0x8ec34b404b85fa))))) (q (q (q (q (w 0x14e02a8186809f 0xba02bc2150ff5 0x8ec147405d854a 0x18e185810480bf) (w 0x17fa032c3090fd1 0x17bc056861b01a2 0x17cc00085f906b6 0x17d41a78603003a)) (q (w 0x8c2f9406786b2 0x1f32011c35106c2 0x19c074407380ce 0x196081806480ef) (w 0x19c2f881090ac5 0x40c032813680f7 0x14c20685eb0bf6 0x8c2fa80670be2))) (q (q (w 0x143c03b807f00f6 0x1c6429d853f0a2a 0x8e03980150bd2 0x109c1e2835301c9) (w 0x17c403980530be6 0x1f2a011c02300ce 0x17fc03385f101a2 0x17e2011c6030046)) (q (w 0x17a011c0230002 0x17ec25880df0062 0x17a403385f10bd6 0x94c218405f802a) (w 0xf8402f81a102d2 0x17e00a85e9081a 0x1fc02f880d0859 0xf842f380150bd2)))) (q (q (q (w 0x17e18485f9081a 0x17a018c0310551 0x8c010838f00ee 0xc40b3405f8002) (w 0x14f429f82270a1e 0x742f4845f0e36 0xc241c3838f002a 0x17c42f583510bea)) (q (w 0x17e420683e100ce 0x8f40ce8814803b 0x10341f080150bd2 0x7402f80210bf2) (w 0x5601180010772 0x542ff80d10121 0x9c30183390052 0x1dda00ac0670be2))) (q (q (w 0x543ce401d8476 0x7c400ac0670be2 0x8e02180148043 0x16440a481f70c7d) (w 0x124404c854f0006 0x73c12f879b099a 0x13c02a868f015e 0xa2c1e78273026a)) (q (w 0xd6403a400380aa 0xa605787f8804f 0xc2d480b30d2d 0x84412280550516) (w 0x401a83df03ea 0x84013835904ee 0xad2001c0150086 0x1c5c2664027815e)))))) (q (q (q (q (q (w 0x13e30d857e8063 0x1a9a02fc7330c55 0x1a1a02ac69700aa 0x79c00a406581ee) (w 0x114330817280cf 0x143c06480c30222 0xf401140738932 0x1f24058808e807b)) (q (w 0x5201ec015007a 0x191a01ec03d00ca 0x79c31640658eba 0x115402e867880eb) (w 0x1a7432f869f0066 0x1a9c01e86a30002 0x1d411985730046 0x8c01d8065002a))) (q (q (w 0x5e00b8014807b 0x17633b83790b1d 0x15d2032c1f50029 0xa2203ac7d31082) (w 0x13a414980ad0006 0x9841a8852104ea 0x5203bc2790996 0xd5c140407b82a6)) (q (w 0xc1c00a407780ee 0x46c0ad87430a02 0x1203bc0770f06 0x1dc171827f054a) (w 0xd84141407d84c2 0xac203bc07700fa 0x98203ec521069e 0xf242f1407f84fa)))) (q (q (q (w 0x7c40f385bf0a5a 0x1fc03e80770ada 0x9840008531002a 0x1dc3a182ec80ef) (w 0x8c0ad811b0f06 0xd3c16b804280ef 0xc0024043802a 0x14b428283c90ada)) (q (w 0x148400081e70a62 0x9f42df80150086 0x7c428080770356 0x1c240ad4005802a) (w 0x140415b80770236 0x4400240438046 0x1f60d88014800b 0x5203fc1b50029))) (q (q (w 0x69c00a40858352 0x5602480148113 0x10a00bc0170781 0x1dc08d8017089e) (w 0x58200bc04305b2 0x12021c07d010a 0x5a002c007001a 0x26004800f0026)) (q (w 0xef43a183150abd 0x1f240ff843d0086 0xfd422f80050e3e 0x3e02d8008800b) (w 0x44003800d002d 0x360328574800f 0x41c035800f00d1 0x3c1898008801f))))) (q (q (q (q (w 0x159a007c07f00d6 0x41c007401180ca 0x15040bf81d0801f 0xe3c20b84710f32) (w 0x10543f440138476 0xb9a00bc38f0602 0x22021c5130a36 0x10dc21e841f0386)) (q (w 0x1fc423340498876 0xc040098503075a 0x8ec09e8381071e 0x84c10781a48027) (w 0x143c12a825700c6 0x19942a0853f09aa 0xe4400f405b870e 0x136426a8154803f))) (q (q (w 0x10e09e83810086 0x107c21b84530df1 0x7c2d483a10012 0x16c0098237059a) (w 0x1a3c081823b002e 0x97c31580610d2e 0xbc36b817d010a 0x109c1fe8067069e)) (q (w 0x115406a845f0672 0xe1c1f24013800e 0x18aa00bc3090086 0x1f1411d801f80ce) (w 0x5c169842d0a46 0x5e184865b0d1e 0x40c021c0650ae1 0x117c00b867680b7)))) (q (q (q (w 0x1d84349806101aa 0x16c00980010d2e 0x5e1a7835308aa 0x18434983e1005d) (w 0x4c00b834f0672 0x1cc269401388aa 0x1dbc34b80fd003a 0x16443478571042a)) (q (w 0x19412f805f08aa 0x4c1a9805d00ce 0x854018801c8027 0x4e1a78012802f) (w 0x4e009844f0571 0x1a22017c2870d55 0x1154009834f06a2 0xc601084f48027))) (q (q (w 0x122009c34f0026 0xc2024c7c907ea 0x11541534031869e 0x12622b804880b7) (w 0x6040fd806f0539 0x35c12c80190192 0x8540418777007e 0xc141d740198206)) (q (w 0x198426987b10a1e 0x40c3fd82550e22 0x1c3ac403f8476 0x17e003816e80bb) (w 0x142030c00707f9 0x843244007800e 0x122c24e801880a3 0x19dc019801e8033)))))))) (q (q (q (q (q (q (w 0x1a3432d868f0d26 0x11541a780010ae2 0x13ec1a8834f0b0a 0x19da00fc34f0062) (w 0x19400f403388aa 0x7610a801c803f 0x7a031c0670631 0x84326401f86a6)) (q (w 0x11424a40698002 0x1a3c34b823b007e 0x11540e7825f0206 0x1a3c01f869680d7) (w 0x97c035808b010e 0x85c0c7403f839e 0x18c01f820d0262 0x16141a78033069e))) (q (q (w 0x1d2a019c351069e 0x16a019c033069e 0x7c0098033069e 0x4e03283530062) (w 0x1d243c782a30305 0x29401c804501a6 0x40c04182ad06fa 0x20200fc28b0612)) (q (w 0x87406480d30546 0x29404181030716 0x5143744031855a 0xa4436a8513035e) (w 0x1b44248849b02f2 0xe2c00b4033818e 0xfe11d828c8073 0x16642ce861b0b1d)))) (q (q (q (w 0x44c2b740458b36 0x153202dc61b046a 0x15542ac85530c36 0x18ca031c5510aae) (w 0x5c31a86290062 0x159a00bc38b04be 0x5e10c80170072 0x195c31e80af0559)) (q (w 0x5c2c186bd0d0a 0x9c3174017808a 0x1ad432486ab00d7 0xf400b800d0cf6) (w 0x6200bc0010026 0x6628984d50936 0x422782cf0d89 0x1be1e980130456))) (q (q (w 0x144c24d81ad055d 0x186c184801b075a 0x4c01e838b0002 0x194c01480be80e7) (w 0x15fc3b180830062 0x1cc35c866d0d7e 0x4c01e838b0002 0x3ec02780fe8053)) (q (w 0x4c01e80450052 0x12440d640298002 0x15bc07d805b0c52 0xa433e868100ce) (w 0x4009803d008a 0x5e01080168053 0x195c00f80190c81 0xc241f0801703c6))))) (q (q (q (q (w 0x19cc36186c70d0a 0x11401485830d7a 0x5e009803d0002 0x18ba00cc1b30359) (w 0xa2c00c801f80ce 0x4355867b001a 0x14200cc013007a 0x342ca801901f2)) (q (w 0x940378017802e 0x86432b4017802e 0x5e03280168033 0xa6009803d0455) (w 0x144c085818d0099 0x6b424c849b09a6 0x11631e86c304be 0x1a5c022835d0b05))) (q (q (w 0xe141c4838b0d8e 0xca431d404580a6 0xd7400d4037806e 0x6e0008013006a) (w 0x103411d87290039 0x66c00d8713019a 0x11401b8011008a 0xfa008c0170052)) (q (w 0x12c3638639042a 0x5c15280450022 0x3f438940118052 0x188a008c01101f6) (w 0x19c00840178042 0x842c64011889e 0x162c1e4859c8037 0x19c00d80010b32)))) (q (q (q (w 0x6c032855a8037 0x4600880130b26 0x2bc36e823b0d69 0x1a640418051003e) (w 0x14403a8013001a 0x4600880650b2a 0x14c00dc359012d 0x7622780110052)) (q (w 0xea00fc2330ae5 0x1af201bc3a90026 0x18cc05780570476 0xa1201dc00101f2) (w 0x4c15680af06b2 0x15c11d8684807f 0xec01f8629015e 0xdc07c83a90056))) (q (q (w 0x19c2278011003a 0xde0328578803b 0xd6401dc0650421 0x4c1d4802b007f) (w 0x7600e8011089e 0x7600e83610021 0xea401583590171 0x113c00e80110026)) (q (w 0x7601e86a48023 0x401080190c91 0x25c1ad8013003a 0x66009801d00a6) (w 0x403381e50c65 0xde00086ab006e 0xf2430d80670c51 0x19ec033806a807b)))))) (q (q (q (q (q (w 0x17a01ec037007a 0x18c03d808900ba 0x4cc0388041008e 0x405783cf00da) (w 0xa2c081803d00a6 0x7400c803707c2 0x18f418480110026 0x64009801d007a)) (q (w 0x4c00e803d0d0a 0xf435a80670032 0x46009801d0032 0xdc341861b0d91) (w 0xac009801d0032 0x332008c35b0022 0xdc02983650c36 0x4c008800d003a))) (q (q (w 0xf2402a40118032 0x14c34a8001006a 0xa1201ac013003a 0x14c34a803500ce) (w 0x1a2400c8013003a 0x4c00e80530022 0x14c01d8694806b 0x4401a8013003a)) (q (w 0x1ae41e486c68023 0x19c31c40358002 0x7400c86b1006a 0x15fa00cc0110026) (w 0x46008801900ca 0x9c02a401986b2 0x25c33b80670c56 0x41d4802f06c2)))) (q (q (q (w 0x14c00c80110586 0xb0c01f8013003a 0x4622780130022 0x2bc14581b30189) (w 0x76010854a8033 0x4cc245811f00f5 0xe2c1a1876d09fa 0x11c00e807f00a2)) (q (w 0xa2c00880190082 0x6600b802900d2 0xe2c02381010065 0xa4324864f0a96) (w 0x2bc033825f0042 0x1e940cb401d8052 0x164099853f0462 0x1c3b6817b0dd6))) (q (q (w 0x19542c6838b0686 0xa414580210c92 0x74016801100fe 0x1e4014828b0166) (w 0x19c00c80170106 0x1c7c325400780d2 0x834010865508a6 0x1e0268011000e)) (q (w 0x6c00382fd0df9 0x302003c455089e 0x16400a841f0626 0xbdc030800f0012) (w 0xe0c015807f016a 0x113c2ca85ad0aa6 0xab420c80990682 0x4400982a50516))))) (q (q (q (w 0x43558499015e 0x1f9c262817b0676 0x1a2404980070052 0x1f9c262817b0676) (w 0x1d0a004c029000e 0x1c415f87c9087a 0x113c00480110d92 0x3e02487c88013)) (q (w 0x18404284530c62 0x97c00880310b16 0x1c31a80010c66 0x18f409080290c5e) (w 0x113c004862b0c76 0xc1ac80048003 0x9415280110026 0x2a001c0010752))) (q (q (w 0x534001800106b2 0xa2000c0670002 0x6000800385ba 0x3c3a040058e26) (w 0x1942ad8061010a 0xe439f80010022 0x1942c180670ace 0x4c000801f000a)) (w 0x41ac800c800b 0xc0008043000a 0x46 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h64 h92 h108 h110 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u123 := (R u124 (R u108 (R u92 Z3088 92) 108) 124)
  have u128 := (R u124 (R u108 (R u92 Z3097 92) 108) 124)
  have u116 := (R u124 (R u108 (R u92 Z3098 92) 108) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2512867 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1484 85),Z2796,(R Z4032 u20 20)⟩,⟨Z470,Z1761,Z3328,Z4110⟩,⟨Z795,Z2016,Z3747,Z795⟩,⟨(R u21 Z1131 21),Z2354,Z3938,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1533,Z2851,(R Z4049 u127 127)⟩,⟨Z512,Z1813,Z3501,Z4128⟩,⟨Z903,Z2060,Z3823,Z903⟩,⟨Z1197,Z2421,Z3964,Z1197⟩⟩,⟨⟨Z141,Z1566,(R u121 Z2941 121),Z4066⟩,⟨Z576,(R u101 Z1891 101),Z3575,Z4159⟩,⟨Z980,(R (R Z2195 u44 44) u59 59),Z3886,Z980⟩,⟨Z1288,(R (R Z2591 u116 116) u122 122),Z3989,Z1288⟩⟩,⟨⟨Z389,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4084⟩,⟨(R Z722 u110 110),(R Z1957 u110 110),Z3656,(R Z722 u110 110)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u124 (R u108 Z2266 108) 124),Z3921,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z2653,(R Z4015 u127 127),(R u124 (R u92 Z1424 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1493 85),Z2803,Z4036⟩,⟨Z474,Z1771,Z3337,Z4115⟩,⟨Z806,Z2028,Z3759,Z806⟩,⟨(R u85 Z1157 85),Z2387,Z3944,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1544,Z2866,Z4053⟩,⟨Z519,Z1834,Z3519,Z4133⟩,⟨Z927,(R u121 Z2109 121),Z3831,Z927⟩,⟨Z1215,Z2435,Z3970,Z1215⟩⟩,⟨⟨Z173,Z1596,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4070⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1898 101),Z3602,(R Z4167 u127 127)⟩,⟨Z985,(R u108 Z2205 108),Z3902,Z985⟩,⟨(R u92 Z1325 92),Z2613,Z3995,(R u92 Z1325 92)⟩⟩,⟨⟨Z404,Z1712,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4090⟩,⟨Z773,(R u37 Z1969 37),Z3666,Z773⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3925,(R u21 Z1085 21)⟩,⟨(R u124 (R u92 Z1430 92) 124),(R u101 (R u85 Z2736 85) 101),(R Z4019 u20 20),(R u124 (R u92 Z1430 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1503,Z2814,Z4040⟩,⟨Z491,Z1785,Z3432,Z4119⟩,⟨Z818,Z2046,Z3763,Z818⟩,⟨(R u85 Z1168 85),Z2392,Z3950,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1553,(R Z2884 u64 64),Z4057⟩,⟨Z531,(R Z1842 u44 44),Z3525,Z4137⟩,⟨Z932,Z2135,Z3866,Z932⟩,⟨Z1221,(R u108 Z2466 108),(R Z3981 u20 20),Z1221⟩⟩,⟨⟨Z287,Z1606,(R u58 (R u57 Z2954 57) 58),Z4074⟩,⟨Z651,(R u37 Z1910 37),Z3617,Z651⟩,⟨(R u92 Z1026 92),(R u124 (R u108 Z2255 108) 124),Z3908,(R u92 Z1026 92)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2619 u59 59),Z3999,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z1726,(R (R Z3236 u59 59) u64 64),Z4100⟩,⟨Z777,(R u101 Z1987 101),Z3708,Z777⟩,⟨(R u85 Z1107 85),Z2330,Z3929,(R u85 Z1107 85)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z2769,(R Z4023 u20 20),(R u124 (R u92 Z1438 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1514,Z2829,Z4044⟩,⟨Z504,Z1799,Z3437,Z4124⟩,⟨(R u85 (R u65 Z868 65) 85),Z2053,Z3791,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1182,Z2401,Z3954,Z1182⟩⟩,⟨⟨(R u65 Z127 65),Z1559,(R (R Z2910 u116 116) u128 128),Z4061⟩,⟨Z556,(R u108 Z1855 108),Z3564,Z4150⟩,⟨(R Z959 u20 20),Z2170,Z3881,(R Z959 u20 20)⟩,⟨(R u121 Z1268 121),Z2541,Z3985,(R u121 Z1268 121)⟩⟩,⟨⟨Z334,(R (R Z1632 u28 28) u64 64),(R u121 Z3138 121),Z4080⟩,⟨Z708,(R u101 Z1935 101),Z3645,Z708⟩,⟨(R u85 Z1060 85),(R u124 (R u108 Z2261 108) 124),(R Z3917 u127 127),(R u85 Z1060 85)⟩,⟨(R u92 Z1369 92),(R (R Z2642 u116 116) u123 123),Z4007,(R u92 Z1369 92)⟩⟩,⟨⟨Z459,Z1755,Z3321,Z4104⟩,⟨Z789,(R u101 Z1998 101),Z3721,Z789⟩,⟨(R u85 Z1112 85),Z2342,Z3933,(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),Z2792,(R Z4027 u20 20),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1487 85),Z2797,(R (R Z4033 u20 20) u127 127)⟩,⟨Z471,Z1762,Z3331,Z4112⟩,⟨Z796,Z2019,Z3749,Z796⟩,⟨(R u21 Z1133 21),Z2382,(R Z3939 u127 127),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1536,(R Z2856 u127 127),Z4050⟩,⟨Z515,Z1815,Z3505,Z4129⟩,⟨Z922,(R u121 Z2096 121),Z3826,Z922⟩,⟨Z1202,Z2426,Z3965,Z1202⟩⟩,⟨⟨Z150,Z1572,(R u121 Z2942 121),Z4067⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1894 101),Z3577,(R Z4160 u127 127)⟩,⟨Z981,(R (R Z2196 u41 41) u59 59),Z3897,Z981⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2592 u122 122),Z3991,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1698 65) 101),(R (R Z3206 u122 122) u128 128),Z4085⟩,⟨(R Z723 u110 110),(R u37 Z1959 37),Z3658,(R Z723 u110 110)⟩,⟨(R u21 Z1077 21),(R u108 Z2267 108),(R Z3922 u20 20),(R u21 Z1077 21)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z2659,(R Z4016 u127 127),(R u124 (R u92 Z1427 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1496,Z2806,Z4037⟩,⟨Z475,Z1773,Z3339,Z4116⟩,⟨Z807,Z2029,Z3760,Z807⟩,⟨(R u85 Z1159 85),Z2388,Z3945,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,Z1545,Z2869,Z4054⟩,⟨Z520,Z1837,Z3521,Z4134⟩,⟨Z929,Z2112,Z3832,Z929⟩,⟨Z1216,(R (R Z2458 u44 44) u64 64),Z3971,Z1216⟩⟩,⟨⟨Z174,(R Z1601 u127 127),(R u58 (R u57 Z2951 57) 58),Z4071⟩,⟨Z645,(R u101 (R Z1904 u69 69) 101),Z3613,Z645⟩,⟨(R u92 Z1017 92),(R Z2222 u123 123),Z3903,(R u92 Z1017 92)⟩,⟨(R u92 Z1328 92),(R (R Z2615 u49 49) u59 59),Z3996,(R u92 Z1328 92)⟩⟩,⟨⟨Z405,Z1723,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4091⟩,⟨Z774,(R u37 Z1972 37),Z3668,Z774⟩,⟨(R u85 Z1103 85),(R u101 Z2317 101),Z3926,(R u85 Z1103 85)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u101 (R u85 Z2742 85) 101),(R Z4020 u20 20),(R u124 (R u92 Z1433 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1511,Z2815,Z4041⟩,⟨Z492,Z1787,Z3433,Z4120⟩,⟨Z819,Z2047,Z3764,Z819⟩,⟨(R u85 Z1170 85),Z2394,Z3951,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1554,(R Z2885 u64 64),Z4058⟩,⟨Z532,(R Z1843 u44 44),Z3545,Z4139⟩,⟨Z936,(R (R Z2139 u41 41) u44 44),Z3868,Z936⟩,⟨Z1224,(R u108 Z2479 108),(R Z3982 u20 20),Z1224⟩⟩,⟨⟨Z288,(R (R Z1628 u28 28) u64 64),(R u58 (R u57 Z2955 57) 58),Z4075⟩,⟨(R Z670 u69 69),(R u37 Z1913 37),Z3618,(R Z670 u69 69)⟩,⟨(R Z1038 u116 116),(R u124 (R u108 Z2257 108) 124),Z3909,(R Z1038 u116 116)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2636,Z4000,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),Z1727,Z3317,(R Z4101 u127 127)⟩,⟨Z783,(R u101 Z1995 101),Z3715,Z783⟩,⟨(R u85 Z1108 85),Z2333,Z3930,(R u85 Z1108 85)⟩,⟨(R u124 (R u92 Z1439 92) 124),Z2778,(R Z4024 u20 20),(R u124 (R u92 Z1439 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1516,Z2838,Z4045⟩,⟨Z508,Z1808,Z3439,Z4125⟩,⟨(R u85 (R u65 Z873 65) 85),Z2055,Z3792,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1190,Z2412,Z3957,Z1190⟩⟩,⟨⟨(R u65 Z128 65),Z1560,(R (R Z2911 u116 116) u128 128),Z4063⟩,⟨Z559,(R u37 (R Z1888 u5 5) 37),Z3569,Z4152⟩,⟨Z969,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3883,Z969⟩,⟨(R u121 Z1274 121),Z2586,Z3986,(R u121 Z1274 121)⟩⟩,⟨⟨Z335,(R Z1656 u128 128),(R u121 Z3150 121),Z4081⟩,⟨(R Z719 u110 110),(R u101 Z1937 101),Z3651,(R Z719 u110 110)⟩,⟨(R u85 Z1065 85),(R u124 (R u108 Z2263 108) 124),Z3918,(R u85 Z1065 85)⟩,⟨(R u92 Z1370 92),(R (R Z2644 u116 116) u123 123),Z4008,(R u92 Z1370 92)⟩⟩,⟨⟨Z460,Z1757,Z3322,Z4105⟩,⟨Z790,(R u101 Z2000 101),Z3722,Z790⟩,⟨Z1128,Z2343,Z3934,Z1128⟩,⟨(R u21 Z1461 21),Z2793,(R Z4028 u20 20),(R u21 Z1461 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1488 85),Z2799,Z4034⟩,⟨Z472,Z1765,Z3333,(R Z4113 u127 127)⟩,⟨Z797,Z2022,Z3756,Z797⟩,⟨(R u21 Z1140 21),Z2383,Z3940,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1542,(R Z2858 u127 127),Z4051⟩,⟨Z516,Z1818,Z3506,Z4131⟩,⟨Z924,(R u121 Z2102 121),Z3829,Z924⟩,⟨(R Z1205 u20 20),(R Z2429 u127 127),Z3966,(R Z1205 u20 20)⟩⟩,⟨⟨Z156,Z1587,(R u121 Z2943 121),Z4068⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),Z3578,Z4163⟩,⟨Z982,(R u108 Z2198 108),(R Z3900 u20 20),Z982⟩,⟨(R u92 Z1315 92),Z2594,Z3992,(R u92 Z1315 92)⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4086⟩,⟨Z771,(R u37 Z1960 37),Z3660,Z771⟩,⟨(R u21 Z1078 21),(R u124 (R u108 Z2269 108) 124),Z3923,(R u21 Z1078 21)⟩,⟨(R u92 Z1428 92),(R u37 (R u21 Z2710 21) 37),(R Z4017 u20 20),(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1500,Z2811,Z4038⟩,⟨Z478,Z1774,Z3341,Z4117⟩,⟨Z811,Z2031,Z3761,Z811⟩,⟨(R u85 Z1166 85),Z2389,Z3946,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1546,(R Z2880 u64 64),Z4055⟩,⟨Z521,(R Z1839 u44 44),Z3522,Z4135⟩,⟨Z930,Z2117,Z3854,Z930⟩,⟨Z1217,(R (R Z2460 u44 44) u64 64),Z3972,Z1217⟩⟩,⟨⟨Z186,(R Z1602 u127 127),(R u58 (R u57 Z2952 57) 58),Z4072⟩,⟨Z647,Z1905,Z3614,Z647⟩,⟨(R u92 Z1020 92),(R u108 Z2250 108),Z3906,(R u92 Z1020 92)⟩,⟨(R Z1339 u122 122),(R (R Z2616 u49 49) u59 59),Z3997,(R Z1339 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z1724,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4095⟩,⟨Z775,(R u101 Z1985 101),Z3670,Z775⟩,⟨(R u85 Z1104 85),(R u101 Z2320 101),Z3927,(R u85 Z1104 85)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R u101 (R u85 Z2746 85) 101),(R Z4021 u20 20),(R u124 (R u92 Z1435 92) 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1512,Z2823,Z4042⟩,⟨Z502,Z1791,Z3434,Z4122⟩,⟨(R u21 (R u1 Z842 1) 21),Z2051,Z3787,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1171 85),Z2395,Z3952,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1557,(R (R Z2906 u116 116) u128 128),Z4059⟩,⟨Z551,(R Z1844 u44 44),Z3547,(R Z4140 u127 127)⟩,⟨Z954,(R u108 Z2145 108),Z3875,Z954⟩,⟨Z1227,(R (R Z2485 u110 110) u128 128),Z3983,Z1227⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1629 u28 28) u64 64),(R u58 (R u57 Z2956 57) 58),Z4077⟩,⟨Z671,(R u101 Z1932 101),Z3619,Z671⟩,⟨(R u21 Z1044 21),(R u124 (R u108 Z2259 108) 124),Z3911,(R u21 Z1044 21)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2639,Z4002,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),Z1749,Z3318,(R Z4102 u127 127)⟩,⟨Z784,(R u101 Z1996 101),Z3716,Z784⟩,⟨(R u85 Z1109 85),Z2340,Z3931,(R u85 Z1109 85)⟩,⟨(R u124 (R u92 Z1440 92) 124),Z2790,(R Z4025 u20 20),(R u124 (R u92 Z1440 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1525,Z2839,Z4046⟩,⟨Z509,Z1810,Z3458,Z4126⟩,⟨(R u85 (R u65 Z875 65) 85),Z2057,Z3816,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1191,Z2415,(R Z3960 u127 127),Z1191⟩⟩,⟨⟨(R u65 Z129 65),Z1562,(R u121 Z2939 121),(R Z4064 u127 127)⟩,⟨Z565,(R u101 Z1889 101),Z3570,(R Z4153 u127 127)⟩,⟨Z971,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3884,Z971⟩,⟨(R u121 Z1280 121),(R (R Z2588 u116 116) u122 122),Z3987,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z3155 u127 127),Z4082⟩,⟨(R Z720 u110 110),(R u101 Z1938 101),Z3652,(R Z720 u110 110)⟩,⟨(R u85 Z1066 85),(R u108 Z2264 108),Z3919,(R u85 Z1066 85)⟩,⟨(R u92 Z1375 92),(R (R Z2645 u116 116) u123 123),Z4010,(R u92 Z1375 92)⟩⟩,⟨⟨Z462,Z1758,Z3325,Z4107⟩,⟨Z793,Z2009,Z3724,Z793⟩,⟨Z1129,Z2344,Z3935,Z1129⟩,⟨(R u85 Z1475 85),Z2794,(R Z4029 u20 20),(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1490 85),Z2802,Z4035⟩,⟨Z473,Z1770,Z3335,Z4114⟩,⟨Z805,Z2025,Z3758,Z805⟩,⟨(R u85 Z1156 85),Z2385,(R Z3943 u20 20),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1543,Z2859,Z4052⟩,⟨Z518,Z1825,Z3517,(R Z4132 u127 127)⟩,⟨Z925,(R u121 Z2106 121),Z3830,Z925⟩,⟨Z1214,(R Z2432 u127 127),Z3969,Z1214⟩⟩,⟨⟨Z159,Z1591,(R u121 Z2944 121),Z4069⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1896 101),Z3579,(R Z4164 u127 127)⟩,⟨Z983,(R u108 Z2201 108),Z3901,Z983⟩,⟨(R u92 Z1316 92),Z2604,Z3994,(R u92 Z1316 92)⟩⟩,⟨⟨Z403,(R u101 (R u65 Z1704 65) 101),(R (R Z3209 u110 110) u122 122),Z4088⟩,⟨Z772,(R u37 Z1961 37),Z3665,Z772⟩,⟨(R u21 Z1080 21),(R u108 Z2271 108),Z3924,(R u21 Z1080 21)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R u37 (R u21 Z2716 21) 37),(R Z4018 u20 20),(R u124 (R u92 Z1429 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1501,Z2812,Z4039⟩,⟨Z481,Z1775,Z3412,Z4118⟩,⟨Z812,Z2045,Z3762,Z812⟩,⟨(R u85 Z1167 85),Z2390,Z3949,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1547,(R Z2883 u64 64),Z4056⟩,⟨Z522,(R Z1840 u44 44),Z3524,Z4136⟩,⟨Z931,(R u58 Z2134 58),Z3861,Z931⟩,⟨Z1218,(R (R Z2461 u44 44) u64 64),(R Z3980 u127 127),Z1218⟩⟩,⟨⟨Z284,(R Z1604 u127 127),(R u58 (R u57 Z2953 57) 58),Z4073⟩,⟨Z648,(R u37 Z1907 37),Z3616,Z648⟩,⟨(R u92 Z1023 92),(R u124 (R u108 Z2252 108) 124),Z3907,(R u92 Z1023 92)⟩,⟨Z1341,(R (R Z2618 u49 49) u59 59),Z3998,Z1341⟩⟩,⟨⟨(R u1 Z417 1),Z1725,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4096⟩,⟨Z776,(R u101 Z1986 101),Z3707,Z776⟩,⟨(R u85 Z1106 85),(R Z2325 u110 110),Z3928,(R u85 Z1106 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),Z2753,(R Z4022 u20 20),(R u124 (R u92 Z1436 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1513,Z2826,Z4043⟩,⟨Z503,Z1797,Z3436,(R Z4123 u127 127)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3789,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1180,Z2399,Z3953,Z1180⟩⟩,⟨⟨(R u65 Z118 65),Z1558,(R (R Z2907 u116 116) u128 128),Z4060⟩,⟨Z555,(R u108 Z1849 108),Z3563,(R Z4147 u127 127)⟩,⟨Z956,(R (R Z2168 u110 110) u122 122),Z3880,Z956⟩,⟨Z1230,(R u121 Z2516 121),Z3984,Z1230⟩⟩,⟨⟨Z331,(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),(R Z4078 u127 127)⟩,⟨Z694,(R u101 Z1934 101),Z3620,Z694⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2260 108),Z3914,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2641 u116 116) u123 123),Z4004,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z455,Z1752,Z3319,Z4103⟩,⟨Z787,(R u101 Z1997 101),Z3719,Z787⟩,⟨(R u85 Z1111 85),Z2341,Z3932,(R u85 Z1111 85)⟩,⟨(R u92 Z1441 92),Z2791,(R Z4026 u20 20),(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1532,Z2842,Z4048⟩,⟨Z511,Z1811,Z3500,Z4127⟩,⟨Z883,Z2058,Z3820,Z883⟩,⟨Z1196,Z2417,(R Z3963 u20 20),Z1196⟩⟩,⟨⟨(R u65 Z130 65),Z1563,(R u121 Z2940 121),Z4065⟩,⟨Z566,(R u101 Z1890 101),Z3572,Z4154⟩,⟨Z972,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3885,Z972⟩,⟨Z1282,(R (R Z2589 u116 116) u122 122),Z3988,Z1282⟩⟩,⟨⟨(R Z352 u69 69),(R u37 (R u1 Z1672 1) 37),Z3158,Z4083⟩,⟨(R Z721 u110 110),(R u101 Z1941 101),Z3654,(R Z721 u110 110)⟩,⟨(R u85 Z1068 85),(R u124 (R u108 Z2265 108) 124),Z3920,(R u85 Z1068 85)⟩,⟨(R Z1393 u123 123),Z2650,Z4014,(R Z1393 u123 123)⟩⟩,⟨⟨Z463,Z1760,Z3327,Z4109⟩,⟨Z794,Z2011,Z3746,Z794⟩,⟨(R u21 Z1130 21),Z2353,Z3936,(R u21 Z1130 21)⟩,⟨(R u85 Z1482 85),Z2795,(R Z4030 u20 20),(R u85 Z1482 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
