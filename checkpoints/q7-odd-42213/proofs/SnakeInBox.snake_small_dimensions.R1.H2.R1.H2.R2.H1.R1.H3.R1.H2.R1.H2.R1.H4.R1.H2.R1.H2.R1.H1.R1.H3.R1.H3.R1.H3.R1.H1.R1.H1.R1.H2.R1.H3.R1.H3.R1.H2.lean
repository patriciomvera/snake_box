import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1376323) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 14027448463) (lf 16712016089)) (node (node (lf 86321394720901) (lf 15302418532) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136010772) (lf 123709622509721) (lf 3227925)) (node (lf 47830836387863) (lf 103916399665309) (lf 1062977070778040484) (lf 3490135)) (node (lf 53328528793625) (lf 8412634141899923931268) (lf 110016382146554406048989228) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 123709085573321) (lf 140754468946108)) (node (node (lf 6493974569610265067656) (lf 13422649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388631) (lf 9150593986187843141784) (lf 3227941)) (node (lf 6715326495144419672198) (lf 35738356244535) (lf 1071984270166999238) (lf 3539303)) (node (lf 106113677910161) (lf 127008023044231) (lf 16175194343) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 116560447045686) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 8855378520966094717072) (lf 17248952545)) (node (node (lf 29138736029715) (lf 126458199326806) (lf 29138736029715) (lf 29138736029715)) (lf 12148088985) (lf 68725987057693) (lf 3391797)) (node (lf 87421711769747) (lf 12819292335) (lf 132506789404901) (lf 3219847)) (node (lf 125905692598437) (lf 119311039013001) (lf 13577312605488242360368) (lf 100066161770526))) (node (node (node (lf 84122371432583) (lf 125357211287616) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766673) (lf 117112082825364) (lf 3227907)) (node (node (lf 86321931657349) (lf 136354743648356) (lf 86321931657349) (lf 86321931657349)) (lf 16845873339) (lf 1761439) (lf 3227973)) (node (lf 846763051944411276) (lf 1630403) (lf 136905372803273) (lf 117657408552976)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 1728691) (lf 12214255651)))) (node (node (node (node (lf 1204357) (lf 14362673238) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 1958095) (lf 16980598971)) (node (node (lf 112711552966797) (lf 1925187) (lf 112711552966797) (lf 112711552966797)) (lf 12685058213) (lf 136904298930389) (lf 3424537)) (node (lf 47832446984211) (lf 106115557073053) (lf 1892455) (lf 3293533)) (node (lf 53328528777241) (lf 47833655336967) (lf 139104396091597) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 123709085573265) (lf 2105583)) (node (node (lf 7674638256168252850312) (lf 138551887888456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405033) (lf 1794203) (lf 3309863)) (node (lf 10330320810210796666888) (lf 35738356146207) (lf 1071983720075411622) (lf 3441009)) (node (lf 106113677893777) (lf 1646665) (lf 16175194287) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 14698602707) (lf 141304224751841)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 16711688361) (lf 15101288607) (lf 3359031)) (node (lf 51131384569883) (lf 1581121) (lf 136905372803303) (lf 3383707)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 141303419347153) (lf 109961766567966))) (node (node (node (lf 110512261111943) (lf 131954281152576) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607913) (lf 22951944214) (lf 3326211)) (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 35738222026805) (lf 193520556802080) (lf 3424585)) (node (lf 10551816850933027127318) (lf 55531042054213) (lf 9150666052579048063176) (lf 131951059927056)) (node (lf 127005338427527) (lf 100344827939109294114897932) (lf 991317) (lf 13422362659)))) (node (node (node (node (lf 1597587) (lf 1376363) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 62127843434569) (lf 2072701)) (node (node (lf 87420906365063) (lf 16644595832) (lf 87420906365063) (lf 87420906365063)) (lf 1499191) (lf 136903762026649) (lf 3293467)) (node (lf 118207768879251) (lf 139100905971885) (lf 1612349146718330918) (lf 3408225)) (node (lf 53328528744465) (lf 118211393167559) (lf 130307497500845) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 114912724066449) (lf 140754267521214)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 12953510041) (lf 68725987057755) (lf 3244331)) (node (lf 1261025489527668744) (lf 12953575607) (lf 57731273498697) (lf 3252619)) (node (lf 123708011454609) (lf 57729796874249) (lf 131407143362735) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 11216124826914795126800) (lf 1744981) (lf 141304224555201)) (node (node (lf 46732801155093) (lf 15772418144) (lf 46732801155093) (lf 46732801155093)) (lf 1116998272919437464) (lf 1843407) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 1441187619047604256) (lf 136904835915945) (lf 11275468816)) (node (lf 30239724199943) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 125354929586206))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 12282405043) (lf 14564384967) (lf 3514795)) (node (node (lf 117110136283269) (lf 16643981419) (lf 117110136283269) (lf 117110136283269)) (lf 35738221977629) (lf 1153045214162190496) (lf 3260747)) (node (lf 10805829783) (lf 125907840344261) (lf 1941739) (lf 86871619387416)) (node (lf 97318121824421) (lf 15906480325) (lf 1024053) (lf 15301640227)))) (node (node (node (node (lf 1409359877) (lf 16912810108) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 62128917192777) (lf 141304224768189)) (node (node (lf 96217938911367) (lf 117661166649416) (lf 96217938911367) (lf 96217938911367)) (lf 170428463505430) (lf 136903761928345) (lf 3522845)) (node (lf 100615985488019) (lf 9298023808194401697964) (lf 131407277777095) (lf 3514795)) (node (lf 88521357631633) (lf 118210990497927) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 132506252353737) (lf 17249050817)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (lf 16711606425) (lf 68725987057749) (lf 3178801)) (node (lf 10268876937) (lf 105015911309471) (lf 66528037642341) (lf 3473785)) (node (lf 1351717) (lf 12101532530700077006856) (lf 62129454063665) (lf 138548935098396))) (node (node (node (lf 40133852209159) (lf 109964048269376) (lf 40133852209159) (lf 40133852209159)) (lf 132504104607919) (lf 117112149942421) (lf 141303419248833)) (node (node (lf 117108257235091) (lf 126459138850916) (lf 117108257235091) (lf 117108257235091)) (lf 4228341787) (lf 14698602655) (lf 3473729)) (node (lf 6936696433977169445004) (lf 1597507) (lf 132506789388457) (lf 9664225296)) (node (lf 10847144907794593103878) (lf 1695939) (lf 2056403) (lf 136350046027806))) (node (node (node (lf 110512261177481) (lf 14362894422) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 136903762043093) (lf 3227913)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311901) (lf 130307497681093) (lf 3391829)) (node (lf 35736342749213) (lf 125908377247941) (lf 1941613) (lf 100065759117336)) (node (lf 11879653541) (lf 5436465223) (lf 2039929) (lf 16912449571))))) (node (node (node (node (node (lf 155655) (lf 1597608) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 1695943) (lf 140754200363224)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 12148170917) (lf 136903762043081) (lf 3277077)) (node (lf 30238247673863) (lf 139100906021045) (lf 1044961022799544484) (lf 3539287)) (node (lf 53328528793617) (lf 1630279) (lf 139104396091621) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 109963242962996) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 132505178595529) (lf 139105000063164)) (node (node (lf 7674566190327676371080) (lf 15772221512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819292327) (lf 1794139) (lf 3309861)) (node (lf 7895918115861830975622) (lf 35738356244511) (lf 1071984270166999206) (lf 3309933)) (node (lf 123705863954577) (lf 7896134315035445444742) (lf 132507192058063) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 14430150867) (lf 17248952513)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 16711590057) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 102815008792731) (lf 12819292319) (lf 136904835916005) (lf 3375485)) (node (lf 125906229469349) (lf 128107668906121) (lf 13577312604388730732592) (lf 105563719991326))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 118761551593620) (lf 3252619)) (node (node (lf 99516339658901) (lf 138553766936676) (lf 99516339658901) (lf 99516339658901)) (lf 16845889723) (lf 1695903) (lf 3293509)) (node (lf 846764701413179532) (lf 1728707) (lf 136905372803241) (lf 123154966773776)) (node (lf 127004935774343) (lf 1679437) (lf 137454121795762) (lf 12885426211)))) (node (node (node (node (lf 1597573) (lf 15033761888) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1695887) (lf 2056411)) (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685058197) (lf 123709622493337) (lf 3473689)) (node (lf 47832447049751) (lf 139101174472877) (lf 57731273252903) (lf 3342685)) (node (lf 53328528777233) (lf 56630687948871) (lf 139104396091565) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 132505178595473) (lf 17248936127)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405017) (lf 14698569883) (lf 3326247)) (node (lf 1261025489527685140) (lf 34638307647519) (lf 1908841) (lf 3457393)) (node (lf 123705863938193) (lf 40136939708425) (lf 132507191861423) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 12214689846) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 14430134419) (lf 141304224751809)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 16711688345) (lf 15101255887) (lf 3473719)) (node (lf 51129505521685) (lf 35738356260913) (lf 132506789404873) (lf 83572547584016)) (node (lf 810742502202318980) (lf 8560262138234951729288) (lf 132507057660081) (lf 116558836432926))) (node (node (node (lf 84122371432581) (lf 136352327729216) (lf 84122371432581) (lf 84122371432581)) (lf 132503030800529) (lf 188022327394326) (lf 3350935)) (node (node (lf 99516339626117) (lf 136354877866086) (lf 99516339626117) (lf 99516339626117)) (lf 35738222026781) (lf 193520556703776) (lf 3457353)) (node (lf 10551816850933027094542) (lf 46734143692805) (lf 8855486620552901755048) (lf 136349106503696)) (node (lf 127005875298439) (lf 14027432133) (lf 991285) (lf 14227767331)))) (node (node (node (node (lf 106662426886276) (lf 1925288) (lf 106662426886276) (lf 106662426886276)) (lf 3288703013) (lf 62128917192783) (lf 68726792364093)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 34638307581975) (lf 136904298930377) (lf 3326235)) (node (lf 87421443301511) (lf 139100905971869) (lf 1612345848116068390) (lf 3440993)) (node (lf 53330676293657) (lf 127007486189767) (lf 139104127393965) (lf 136349643374616))) (node (node (node (lf 1006706695) (lf 131953475846196) (lf 1006706695) (lf 1006706695)) (lf 3154436111) (lf 132506252353741) (lf 17249050873)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 16711688375) (lf 53332555816989) (lf 3309867)) (node (lf 10268893333) (lf 106115691307167) (lf 66528037642343) (lf 3375481)) (node (lf 7084274890716363292816) (lf 12101532530700077023300) (lf 8855513644349823500462) (lf 10469859356))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 1531274456545656852) (lf 141303956250849)) (node (node (lf 29139004465157) (lf 131956428636256) (lf 29139004465157) (lf 29139004465157)) (lf 1116998272919339160) (lf 15101190303) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 128108608430249) (lf 98965710602256)) (node (lf 56628540203047) (lf 1695949) (lf 9445818464106941382832) (lf 126454441230366))) (node (node (node (lf 110512261111941) (lf 14227767363) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 972895731106496662) (lf 3547567)) (node (node (lf 6641530511650192507012) (lf 16644923512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311925) (lf 15504023779) (lf 3293515)) (node (lf 10671579287) (lf 125908377215173) (lf 1958123) (lf 10200834072)) (node (lf 11342766245) (lf 13758931085) (lf 827477) (lf 15435874339)))) (node (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 53331750363153) (lf 139105067180221)) (node (node (lf 26939175854089) (lf 123158724870216) (lf 26939175854089) (lf 26939175854089)) (lf 170427993604118) (lf 8265118743802991411352) (lf 3490079)) (node (lf 118209782145171) (lf 9298023808194401697948) (lf 128108608413863) (lf 3539297)) (node (lf 106113677910173) (lf 127007083520135) (lf 1957999) (lf 11275567132))) (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 123709085524113) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953493673) (lf 53332555767837) (lf 3211569)) (node (lf 7969714099905612644488) (lf 12819325111) (lf 62129454227529) (lf 3506553)) (node (lf 10773348923200854310916) (lf 119310502125765) (lf 13577312605488510992464) (lf 10603487262))) (node (node (node (lf 40133852209157) (lf 116561118134336) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849681) (lf 118761551708356) (lf 3162371)) (node (node (lf 99516339626131) (lf 15301697636) (lf 99516339626131) (lf 99516339626131)) (lf 12819341499) (lf 1794207) (lf 3506497)) (node (lf 720662262378037388) (lf 565315) (lf 136904835899593) (lf 13087408144)) (node (lf 96218610196615) (lf 1794255) (lf 2056371) (lf 138549069316126))) (node (node (node (lf 110512261243017) (lf 15033172035) (lf 110512261243017) (lf 110512261243017)) (lf 12550824083) (lf 119311441764505) (lf 3293453)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 68723570745373) (lf 130307766132933) (lf 3359063)) (node (lf 53328528793629) (lf 125907840311429) (lf 68727060930661) (lf 105563317338136)) (node (lf 15637749925) (lf 14027448519) (lf 25233924200) (lf 12080971828))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13423149128) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 16040714439) (lf 2072827)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 12148170901) (lf 136903762043033) (lf 3375385)) (node (lf 47830433718279) (lf 139100906021021) (lf 1062975421309026468) (lf 3178845)) (node (lf 53330676293663) (lf 47834058006599) (lf 132507057823949) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 116560312827956) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 114912858284177) (lf 140754468831420)) (node (node (lf 7674638247921714299016) (lf 131954818023496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819292311) (lf 6241869851) (lf 3211559)) (node (lf 1253401) (lf 35738356211759) (lf 1044962122311188646) (lf 3285391)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 132507192058031) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 14698586323) (lf 17248821441)) (node (node (lf 29139004465171) (lf 131955757547606) (lf 29139004465171) (lf 29139004465171)) (lf 16711590041) (lf 15101288663) (lf 3506485)) (node (lf 120407194837147) (lf 12819226783) (lf 128108608659657) (lf 3391869)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 132507192107217) (lf 10603749406))) (node (node (node (lf 110510650499207) (lf 12885778496) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833297) (lf 1761367) (lf 3260675)) (node (node (lf 117108525703317) (lf 15435915366) (lf 117108525703317) (lf 117108525703317)) (lf 9224227824150620029082) (lf 1008926177661403294) (lf 3342663)) (node (lf 1302559) (lf 1859779) (lf 132506789159081) (lf 125353990062096)) (node (lf 100617059360903) (lf 5436448837) (lf 1024121) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 15302197348) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 1712209) (lf 2056379)) (node (node (lf 918828892453707908) (lf 16107724912) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148056213) (lf 136903762026697) (lf 3490073)) (node (lf 47832446984199) (lf 139101174472861) (lf 61029808136231) (lf 3318163)) (node (lf 53330676293661) (lf 56630687883271) (lf 139104127590605) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 123709085556937) (lf 2056431)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 16711606453) (lf 16846119067) (lf 3162411)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 62129454243941) (lf 3482023)) (node (lf 123708011454621) (lf 44535120453641) (lf 16040911055) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 15772074038) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 14698569875) (lf 141304224686305)) (node (node (lf 29138736029701) (lf 126458870415456) (lf 29138736029701) (lf 29138736029701)) (lf 16711491737) (lf 1843415) (lf 3506487)) (node (lf 51129237020685) (lf 1441187619047702576) (lf 132506789404841) (lf 85771570872336)) (node (lf 1026915284316102788) (lf 8560262142083443769480) (lf 9445818464107210014928) (lf 117658348077086))) (node (node (node (lf 92918464454789) (lf 138551351017536) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607889) (lf 188022327394326) (lf 3416479)) (node (node (lf 117108525670533) (lf 138553901154406) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311931) (lf 1585320401323032608) (lf 3490121)) (node (lf 88521357615255) (lf 97926681115943859833552900) (lf 893035) (lf 138548129792016)) (node (lf 819750800968704134) (lf 15906513101) (lf 1024101) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 16107503728) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 1396149973036613654) (lf 123709622395033) (lf 3391773)) (node (lf 118208171548823) (lf 139100905906333) (lf 13208364209916567142438) (lf 3473761)) (node (lf 53330676293649) (lf 113812943986823) (lf 8855504637150434525356) (lf 138548666662936))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 123709085556881) (lf 17249050865)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 12282306713) (lf 68725718605853) (lf 3326251)) (node (lf 88520954912905) (lf 12953575599) (lf 62129454243913) (lf 3424633)) (node (lf 303139) (lf 12101532526851584983048) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 119311307530437) (lf 141303956250817)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (lf 1116998272785121432) (lf 1843359) (lf 3408193)) (node (lf 85837127663781805736230924) (lf 12953559201) (lf 136905372803301) (lf 100065222246416)) (node (lf 56628540137479) (lf 1679555) (lf 9445818463007429755056) (lf 15771877406))) (node (node (node (lf 92919001391241) (lf 14228676692) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 123709622509781) (lf 3383707)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 35738221912093) (lf 1053968771944571074) (lf 3342667)) (node (lf 1318945) (lf 117111478853765) (lf 1925347) (lf 11275534360)) (node (lf 92919941079177) (lf 15906480269) (lf 827445) (lf 16107044899)))) (node (node (node (node (lf 4630585349) (lf 105565196386356) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 62127843385361) (lf 140754468946156)) (node (node (lf 44533509398537) (lf 125357748158536) (lf 44533509398537) (lf 44533509398537)) (lf 1396149973036613654) (lf 9150593986187843240088) (lf 3522847)) (node (lf 100615985488007) (lf 9298023808193998979228) (lf 127008828350631) (lf 3359079)) (node (lf 88521357598865) (lf 127008023109831) (lf 62129856897103) (lf 98966515908636))) (node (node (node (lf 4764852231) (lf 13087719478) (lf 4764852231) (lf 4764852231)) (lf 16040468655) (lf 132505178546321) (lf 17249018081)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 12953493657) (lf 68725987057741) (lf 3244337)) (node (lf 1269787) (lf 12819325087) (lf 66527500738633) (lf 3539321)) (node (lf 10773348927598900822020) (lf 119311039013061) (lf 13577312605488510992432) (lf 11275583518))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 97318390276241) (lf 118761551708308) (lf 3187075)) (node (node (lf 117108525670547) (lf 15772450916) (lf 117108525670547) (lf 117108525670547)) (lf 12685107379) (lf 1761487) (lf 3522881)) (node (lf 846764701413228692) (lf 581699) (lf 136904835899561) (lf 109960827043856)) (node (lf 127005338443943) (lf 1925327) (lf 1859795) (lf 1376291))) (node (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 837769598330101906) (lf 123709622509769) (lf 3211535)) (node (node (lf 17044108140551) (lf 138555109113976) (lf 17044108140551) (lf 17044108140551)) (lf 106115557187741) (lf 130307497435301) (lf 3424599)) (node (lf 18144022437905) (lf 125908377182341) (lf 68727060930637) (lf 10201096216)) (node (lf 15637815465) (lf 1712335) (lf 17249018089) (lf 12215189558))))) (node (node (node (node (node (lf 1106053) (lf 14228455508) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 13893165199) (lf 16980599003)) (node (node (lf 112710479093893) (lf 876611) (lf 112710479093893) (lf 112710479093893)) (lf 99517816152213) (lf 123709622493385) (lf 3408153)) (node (lf 47832447000599) (lf 139101174472885) (lf 1062977070777794724) (lf 3277149)) (node (lf 35736342732825) (lf 56630687899719) (lf 132507057823917) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 132506252353743) (lf 17249034479)) (node (node (lf 7674638256168252850316) (lf 136352864600136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 855784546461073558) (lf 2056411) (lf 3227943)) (node (lf 13745439023113) (lf 35738356211743) (lf 1071984270166769830) (lf 3375473)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 16175194319) (lf 109961632350236))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 14295916691) (lf 141304224751857)) (node (node (lf 15944596496389) (lf 136353804124246) (lf 15944596496389) (lf 15944596496389)) (lf 12953395353) (lf 1843419) (lf 3522869)) (node (lf 1286173) (lf 7084410014100092207262) (lf 128108608659625) (lf 3416479)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 132507057856689) (lf 13087522846))) (node (node (node (lf 110511187370119) (lf 15772155968) (lf 110511187370119) (lf 110511187370119)) (lf 106114751733905) (lf 22951944262) (lf 3293443)) (node (node (lf 117108257235077) (lf 15772467302) (lf 117108257235077) (lf 117108257235077)) (lf 1548349) (lf 1843297) (lf 3375433)) (node (lf 10551681742394114621454) (lf 1613893) (lf 136904835670185) (lf 126453501706256)) (node (lf 127005875364007) (lf 6241787981) (lf 991333) (lf 1597475)))) (node (node (node (node (lf 1597575) (lf 15436415078) (lf 1597575) (lf 1597575)) (lf 128655344124076) (lf 53331750412361) (lf 16846119099)) (node (node (lf 9961593105863934074886) (lf 16643981379) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 846776247694688404) (lf 119311307448473) (lf 3522841)) (node (lf 87421443301523) (lf 103915996946589) (lf 1612349146718330950) (lf 3375457)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 139104127590573) (lf 15771828248))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719375) (lf 132505178579145) (lf 16846282943)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 12953510057) (lf 53332555817045) (lf 3195179)) (node (lf 1261025489527685128) (lf 12953575611) (lf 66527500755045) (lf 3539313)) (node (lf 123708011454617) (lf 57729259970569) (lf 16040911023) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 8043744303020015894674) (lf 141304224686273)) (node (node (lf 46730922074117) (lf 15033262176) (lf 46730922074117) (lf 46730922074117)) (lf 864791196094234776) (lf 15101255839) (lf 3522871)) (node (lf 51131384569877) (lf 1441187619047702560) (lf 136904835915977) (lf 86871082516496)) (node (lf 1368103) (lf 8560262142083443753096) (lf 9445818464107210014896) (lf 123155906297886))) (node (node (node (lf 110510650499205) (lf 13422362691) (lf 110510650499205) (lf 110510650499205)) (lf 8855301943827497320616) (lf 14564384979) (lf 3449251)) (node (node (lf 117110136348821) (lf 16108052592) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977645) (lf 15101272273) (lf 3244363)) (node (lf 105014166282395) (lf 117111747322053) (lf 909419) (lf 85772107743256)) (node (lf 1035927981531652230) (lf 14027432077) (lf 1024085) (lf 15033172003)))) (node (node (node (node (lf 872488965) (lf 16644374648) (lf 872488965) (lf 872488965)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 141304224768237)) (node (node (lf 113810124972175) (lf 116561655005256) (lf 113810124972175) (lf 113810124972175)) (lf 170428463505446) (lf 136904298930329) (lf 3490077)) (node (lf 118207768879239) (lf 7084401006900703232156) (lf 128108608643271) (lf 3490145)) (node (lf 88521357631641) (lf 127008023060679) (lf 9298240007368015970476) (lf 86871887822876))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 132505178579089) (lf 17249050849)) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (lf 16711606441) (lf 53332555767885) (lf 3391789)) (node (lf 10805780629) (lf 12953575583) (lf 66527500755017) (lf 3449251)) (node (lf 319523) (lf 12101532530700077023240) (lf 62129856716849) (lf 136349911810076))) (node (node (node (lf 13745036271623) (lf 13087801408) (lf 13745036271623) (lf 13745036271623)) (lf 106114751783057) (lf 119311307530389) (lf 141303956119745)) (node (node (lf 83418980840616371454885892) (lf 138553498501216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228358203) (lf 1794263) (lf 3440961)) (node (lf 103914654638229) (lf 9445602264933595480224) (lf 132506789388489) (lf 105562780467216)) (node (lf 10846928735012479320070) (lf 1794253) (lf 2056419) (lf 131951999451166))) (node (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 119311441764553) (lf 3178761)) (node (node (lf 17044108140563) (lf 16913358972) (lf 17044108140563) (lf 17044108140563)) (lf 68723839311917) (lf 1876069) (lf 3457357)) (node (lf 18144022470681) (lf 125907571875973) (lf 2056427) (lf 98966247473176)) (node (lf 11879653543) (lf 1062963875027648652) (lf 696373) (lf 16643981347)))) (node (node (node (node (lf 2483134469) (lf 12080144436) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 62128917192721) (lf 1153060609606910140)) (node (node (lf 82209907429036952849072136) (lf 126457259802696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819292339) (lf 9150562459341049888920) (lf 3178789)) (node (lf 118209782145159) (lf 1564735) (lf 131407143297191) (lf 3457383)) (node (lf 123705863954585) (lf 127007486173319) (lf 62129856897071) (lf 100066027552796))) (node (node (node (lf 2617434119) (lf 109963377180726) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 8855446076609906966728) (lf 17249018049)) (node (node (lf 15944596496403) (lf 125358687682646) (lf 15944596496403) (lf 15944596496403)) (lf 16711688373) (lf 53332555702301) (lf 3375413)) (node (lf 10404369013426501148690) (lf 105015642808479) (lf 66528037642313) (lf 3187075)) (node (lf 99517413531813) (lf 119310502109321) (lf 13577312605488510795824) (lf 98966650126366))) (node (node (node (lf 9740205138888510980100) (lf 123158187999296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030833321) (lf 972894631594852500) (lf 3195139)) (node (node (lf 117110136283283) (lf 131956697071716) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 14430101663) (lf 3547567)) (node (lf 846764701413228684) (lf 1614019) (lf 128108474212521) (lf 116557896908816)) (node (lf 100616656707719) (lf 1794243) (lf 1859763) (lf 12080021539))) (node (node (node (lf 9887652997286160605188) (lf 15301640259) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1482805) (lf 136904298930391) (lf 3457297)) (node (lf 30238650343447) (lf 139101174472891) (lf 1062977070778040516) (lf 3473751)) (node (lf 35736342749209) (lf 7822338331541218279556) (lf 68727060930605) (lf 13087473688)) (node (lf 15637749897) (lf 16040730831) (lf 17249018073) (lf 12886278208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23fe0bc8327069d 0x119a480c38708cd 0x14cc42749038716 0xb9c31149059092) (w 0x1a2439b8712920f 0xcbc19a820e9213 0xcd632284f0865f 0x19d4322c6fb08d9)) (q (w 0x4bc486c6851217 0x24463a486fa921f 0x1a14489c7490d91 0x4ac48bc299122b) (w 0x1d1248dc0d11233 0x1a7c0dd47458e8e 0x1a7e002865b0cba 0x165248ec1070255))) (q (q (w 0xfc414781c3037e 0xe0248fc5e108b2 0x116c22e85830056 0x248622286070c3a) (w 0x11a4491c9110d09 0x249e02e812f124b 0x117401580dd0025 0x176422e492988b6)) (q (w 0x42c14c492b8c3a 0x24be302861c925b 0x24c608781130025 0x117a499c10b08d5) (w 0x11b249ac0f106ea 0xb343ff49378202 0x18cc497493990d6 0x24f641a88371277)))) (q (q (q (w 0x24fe325864910bd 0x24fc46b865710d9 0xb0415e87fe927f 0xcb4199820e9283) (w 0x208c2468824865b 0x123442d4333906a 0x225a4a1c86b10b2 0x22e24a2c4910932)) (q (w 0x25164a288a7091e 0x1e4c3c0848d0f05 0x125c44d4945928a 0x125445349478932) (w 0x1e1a4a3c94711aa 0x251c3c987810926 0x1a563a38694928f 0x252630286390c41))) (q (q (w 0x24e24a5c0e908b9 0x18cc436494d8596 0x160c497494f8c7e 0x21b4434886112a3) (w 0x25564a8880c92a7 0x24e44a682c7102d 0x253630286209273 0x1c3a4abc3071291)) (q (w 0xb1440b49598e92 0x18cc301495b8582 0x1b0e39b86c292bb 0x1efa4afc70f09d5) (w 0x13aa4b0c82709c2 0x1b6c4b1c6710e2e 0x23f431c886a92cb 0x1cb437f4967929e))))) (q (q (q (q (w 0x1d1c37c49698e3e 0x25ae2c184fe8df3 0x25b642c848f10b5 0x20e24b7c55f09fd) (w 0x1ff24b8c7ff056a 0xac64b882b1058e 0x119a4b8c9590df5 0x119a4b9c6750df6)) (q (w 0xe5c292497592e2 0x25e638c871692ef 0xe5c239497b8db6 0x1dec164879292fb) (w 0x1dea4bfc9390eea 0x26064a087750576 0x20d24c1c36f08b5 0x26164ad87fb059a))) (q (q (w 0x83a4c3c6050c3d 0x6fe0df81c311ba 0x1b4a4c4c6371299 0x3a43d4498b9226) (w 0xdbc231498d8f3a 0x264621c84f0931f 0x1fea4c9c5790c45 0x18924cac80701d2)) (q (w 0x25d427549978b06 0x1a5e33886969333 0x250440e82c70ff5 0x20cc07488b69283) (w 0x1acc38686f29337 0x4a4cec20307a2 0xe64009499f81be 0x268e18386209343)))) (q (q (q (w 0x1ad24d2c2e70c41 0x117235ac2030cd6 0xc4c31049a78886 0x26ae304820e9353) (w 0x263407180e51049 0x1fec15a881a931b 0xb0415587fc935b 0xfac1e642ab935a)) (q (w 0x1d1c36049ad8796 0x22464488012935f 0x26c61b780dd08c5 0x26ce3c885390f11) (w 0x83a4dac6051351 0x1784230433b8676 0x26de0e18373051e 0x21724d0c3611341))) (q (q (w 0x1cd24dcc8bd035e 0x26ee36b87358e6e 0x80a38ec7490e39 0x1bec23446b38d66) (w 0x26fe38789bd8cea 0x4443e3c7c70025 0x1f3208ac115022e 0x45608a88791262)) (q (w 0x267a498c98b069d 0x89c107499f81e2 0x20140ee81f703e6 0x17b445486090c32) (w 0xde41f883f3113a 0x2cc2f184a707c2 0x117422d802b0026 0xe8c44b84430c06)))))) (q (q (q (q (q (w 0x146c02883611146 0xa423141f78a3a 0x11144c783e0894f 0x118a30cc99f08ba) (w 0xf84009836f01da 0x27064948445088e 0x20224e1c0770275 0x262c14a49c583c2)) (q (w 0x262e2f88794852b 0x140a4e3c1e1100d 0x183c2f149c986e6 0x272e15b87748c1f) (w 0x1e524e6c5f10eed 0x18624e6c9cd0c66 0x272c3bc4619891a 0x12344e68602939f))) (q (q (w 0x1441b083930c32 0x262a4e6c78f0a36 0x1ddc28d86030c66 0x18fe31f82ce93a3) (w 0x24a24e9c1850ee1 0x1441b083a30886 0x19c438084669253 0x1cdc37e49d58d9a)) (q (w 0x275e16187748dfb 0x1cdc37449d193a2 0xedc4edc71313b3 0x277e085877093bb) (w 0x13fc281821f0b2d 0xc0c188820e93c3 0x25664ac86c893c7 0x11e44f2c4030745)))) (q (q (q (w 0x1441b089cd13a2 0x27462c684fe939b 0x178a4f3c58d0a01 0x83a4f4c27b0c12) (w 0x19a24f5c305062a 0x9d405d46698cd6 0x27b630585e28cd7 0x242cb820704fa)) (q (w 0xf844f0844906fe 0x9dc2f149ef8586 0x27ce38c870093e3 0x275c3bb49f58d9a) (w 0x27de30385e293af 0x18241f08593041d 0x27ac31286210c0e 0x27ee2fb878293f3))) (q (q (w 0x275a4fec41909d5 0x27364e687830bee 0x13a44ebc97b069d 0x25d64ba84e893ff) (w 0x13b2500c2c91011 0x86c2e64a038832 0x11c43014a058ba6 0x282623c8602940f)) (q (w 0x2792505c5f11049 0x281c4558603091a 0x2792506c05106c2 0x11940288a0f86c2) (w 0x1c042354a11941a 0x284e14e86cd0ce2 0xa6a50ac2c3100d 0x1c0638086710d9a))))) (q (q (q (q (w 0x210450bc10708da 0x12344e381cf1433 0x28341c186031422 0x28142cc49c78a36) (w 0x17bc4e345998b9a 0x183410749c7939a 0x28362468804940b 0x243a4ccc4191331)) (q (w 0x6643d14a118202 0x1c643764a1b8eb2 0x1a3e339868e8ddb 0x1e7250ec41f09d5) (w 0x19840024a1f8196 0x112430746618cc6 0x198e07a812a8c1f 0x83a367c6730d9d))) (q (q (w 0x50c0af4a2183ba 0x19ce33986c69447 0x2074363c2c90ff5 0x183413d85e2944b) (w 0x28a620c83b2944f 0xf42358c6b10405 0xc0410746ef8dde 0x1cb4395430f861e)) (q (w 0x170c515c7150e57 0x276c1d94a2d89da 0x28c631988e2945f 0x28ce319863b11f5) (w 0x206251ac51b140d 0x17cc5184a378586 0xfc44f74a35946a 0x7840f985010a06)))) (q (q (q (w 0x23dc503863b1032 0xe5c28e851b06c2 0x114451a8633073a 0x203228ec51b140e) (w 0x17dc3fd49ef8be6 0x28e60cc80aa946b 0x147251dc2ad1469 0x17dc415451d8bde)) (q (w 0x28fe2fb8822947b 0x287a375c72d0dd5 0x17dc40d4a1f81a2 0x106420f875c9483) (w 0x291604081629487 0x13b2523c6d706a1 0x1402524c1311212 0x6243d04a4b8b1e))) (q (q (w 0x1be43434a4d8326 0x197432d8004949f 0x17dc51b88368cb7 0x28de0f088188cbb) (w 0x214a528c2c91031 0x28dc0e78383142e 0x28de28e88c9139a 0x41c529c90d1239)) (q (w 0x2946528886c94ab 0x18c252bc18909d1 0x15dc5024a598662 0x28de2f78a36940b) (w 0x73c52dc1070535 0x28460c08a1094bb 0x1b5c52fc7370d11 0xd44531c12b14c3))))))) (q (q (q (q (q (q (w 0x299e193829c94cb 0x18c2534c633146d 0x29b611f8a6b8c0a 0x1441618a6f83da) (w 0x29c42fb882694e3 0x28dc534851f020e 0x2902538c9cd0a3a 0x18c411f81ed0586)) (q (w 0x147c0288a710c0a 0x29aa538ca3714d2 0x147c5388a738546 0xa72538ca3714d2) (w 0x27145358843063e 0x1bec538846b039e 0x29a428f83830d92 0x1e7a37dc51d146e))) (q (q (w 0x8fc4fc84e90976 0xd84539884d14d6 0x180c24d83930a3e 0x147428d8a3714d2) (w 0x27340c984e708a2 0x271637d86750e1e 0x27e427484bb0f55 0x285c4618a6b047e)) (q (w 0x1c3c0c9839306c2 0x139c22886030936 0x1bec33a89c50a3e 0x147451b851b14d2) (w 0x1bee1c181cf139a 0x285c42e82c914dd 0x29ba4e2c1cf0522 0x20e24fcc2c90566)))) (q (q (q (w 0x27164e289f914e6 0x1ffa4fcc1010f81 0x1bec4e24a6f8586 0xe0c28e8a3714d2) (w 0x14764e6851f00a2 0x22ac37dc48d0745 0x147c53649c586c2 0x29a602d8130946f)) (q (w 0x14451b8a7303d9 0x11945074a378a3e 0x29b42468a1894db 0x73c1c18a3703c2) (w 0x180c28e89cd00a2 0x12344554a198a36 0x281c24d4a37872e 0x180c50c8a3709ce))) (q (q (w 0x271251bc51b0a3a 0x14451b84790806 0x146c28e86031432 0x2f422e49c58c66) (w 0x28de2fa88609433 0x3e4081824d0d3d 0x4c41a9801b0bea 0x1a2436d82810256)) (q (w 0x19b433786710d82 0x13ac38887130e2e 0x32417881930832 0xd841c986188cdb) (w 0x11e44d3461980a2 0x19c62f6880c8cdf 0x18642ff89a7141d 0x267c40c8813138e))))) (q (q (q (q (w 0x2714161836100a2 0x1a261be85028c33 0x1a7e1a98a61025d 0x2852360c5ed115d) (w 0x282c30cc51d0c32 0x267e4e2851d1176 0xa6a4e3c5f11175 0x294233ac6750d92)) (q (w 0xb2431f46c98be2 0x282e2f888528c7f 0x2702528c14102b9 0x1441b083a3091a) (w 0xe5c23c89289383 0x271450549299382 0x24a433687b89383 0x267c1cb839d1152))) (q (q (w 0x224c3fc88f7139a 0x285c464466d938a 0xe0c2f88a330cda 0x27044e289cd039e) (w 0x27062f8886c8cdb 0x253a336c9c50cda 0x19b633683490be2 0x29b6236897109d5)) (q (w 0x2062538c1010f91 0x7844e28a738be2 0xdf42314a758cda 0x29e605e846094ef) (w 0x29ee22382790bc5 0x2ee06e81410175 0x206253ec44704f2 0x282437d4a7f856e)))) (q (q (q (w 0x1fea37dc3610c06 0x23fc4b04a81856e 0x13b438b87190db6 0xbe431d88330832) (w 0x20dc260818908ca 0x1c5c31f881c8e2f 0x24a43ce8a811036 0x11e40fb8a751062)) (q (w 0x27144e683610746 0x100c37d851d0c32 0x7de028851b133e 0xdcc28ec5ed1055) (w 0x15420683cf0c7f 0x1a14387812f09da 0x1e743a481890982 0x20c408389290c8a))) (q (q (w 0x19b440d8827106e 0x18644e289cd0706 0xe5c02884030df6 0x267c28d81f7091a) (w 0xadc30c87fa83ef 0x29d437d41f783ee 0x267c28d80510806 0x21421f41f783ee)) (q (w 0x18660d280a10152 0xd44322c97b09d9 0x1c5e2fc89848cdb 0x17dc45d474983ee) (w 0x2841f7843e9253 0x12144ae43ef8152 0x2a24b0c1f70a36 0x191c2e9499f80ea)))))) (q (q (q (q (q (w 0x27362fb885a938b 0x1441b0896113c9 0x146c24c895c92c3 0x20624b0c1f712c2) (w 0x17c44b081f7059a 0x258624c83a283ef 0x1d2216fc2df0631 0x17bc41241f783ee)) (q (w 0x1d26135899e8633 0xc6e18d82070639 0x180a18ec4910c05 0xd84503840312c2) (w 0x124c405496180a2 0x281c20186030746 0x27960288361133f 0xd42503c5f11051))) (q (q (w 0x124c3014295852a 0x146c20183a314eb 0x22f2541c05106c2 0x2a0c3c38845142e) (w 0x285e0fb8383039e 0x20a4541c5f71159 0x285c504860308fe 0x7dc28d89e50586)) (q (w 0x27940f0899e93cb 0x7dc28d805106c2 0x140228dc51b12c2 0x15e42de496187e2) (w 0x27965318352933f 0x285e17c818706a5 0x18f4531c2c31015 0x235c50381f70a36)))) (q (q (q (w 0x7dc28d863d0c66 0x174c1f685ce8a37 0x2a1620e83b6940f 0x1492543c0950151) (w 0x48a544c54309e6 0x58a545c009000e 0x16bc1074a8d8106 0x46c2258472951f)) (q (w 0x2a4e08087ca9523 0xbf617e8309041d 0x1ca2184c4f30a45 0x10b427847378e6e) (w 0x1c7e396871e952b 0x1492374c7370dd1 0x1cca39bc1cf0706 0x2a662348a979222))) (q (q (w 0x22ea54dc14305c9 0x2a7e2f28a9d8bd2 0x2292550c5830c3d 0x1492551c8c5070e) (w 0x3a422f4aa58092 0x2aa62eb8630954f 0x13c2553c443154d 0xfd40464aab87da)) (q (w 0x19a63348004955b 0xcea557c0910151 0x166c318433b8682 0x2ac617085e28683) (w 0x18c236ec6df0db9 0x152c1e64ab3940a 0xbfc1074ab58872 0x13cc2904ab78616))))) (q (q (q (q (w 0x1a7636f869c9573 0xe9a55dc39b1569 0x15cc2d943a786c2 0xe961b083a48b67) (w 0xe8a27ac36509e9 0xd8c22743a386c2 0xdfe1af837e889f 0x16521c0c35f0701)) (q (w 0x15c42cb45958ae2 0x2a9e23d8aa68b2f 0x75a2c0c56d0b01 0x6dc0ec41d7836e) (w 0xdb61ad836c83b3 0x6ea1c7c35d071d 0x6d40de41bb836a 0x6f60858a66836b))) (q (q (w 0x247a490c3df1241 0x199c002491f8ae2 0x197e32f80048ccf 0x80a002c6650009) (w 0x1abc10146658d5a 0x85e35b82168407 0xf42356c6f107a1 0x1bd41e846af8de6)) (q (w 0xfa637b83e887a3 0x19fa10bc747042d 0x1cb41f4467f8e5a 0x1a3638c868c87d3) (w 0x1a6234dc7190d35 0x1cfc33246998dbe 0x197e3a0865e8ccb 0x19e2101c7410405)))) (q (q (q (w 0x1cc434046798e62 0x1a8639886a08d03 0x1b82353c7310d4d 0x1c9400246b78e62) (w 0x1ab639286ac800b 0x1a4233dc70d0cf5 0x1c3437146918e1a 0x1b8638687088dbf)) (q (w 0x1aba333c70d0ccd 0x1b4434946af8e1a 0x1aae36886aa8d27 0x4a1ecc3d90025) (w 0xd7c009436386c6 0x1b463f3801286bf 0x4a1acc3590025 0xd94009436186c2))) (q (q (w 0xf561ea801286cb 0x4a1efc3df0025 0x220400946e39006 0x1bce43880128de3) (w 0x4a37ac8750025 0x225400946f790ae 0x1c3644680128e13 0x4a38cc8790025)) (q (w 0x22140094725907a 0x1cc63bf80128e5b 0x4a39fc87d0025 0x1d6c00947419042) (w 0x4e3d280128e8f 0xf82008c01107c1 0x3c1f0400b8016 0xf861eb8920801f)))))))) (q (q (q (q (q (q (q (w 0xd8a3adc0671575 0x1174231844706ea 0x3c00888908eff 0x24b23d2c8f30016) (w 0x78429247e7864e 0x208636782989007 0x17362c284330b99 0x20f626384d1001d)) (q (w 0x165442bc2230c41 0x118c1f885d910e3 0xd3a43ac92b08ba 0x179c45748799376) (w 0x20b2440c5e910fb 0x173a442c823070e 0x20aa446c54d0b42 0x213a44ac8330a72))) (q (q (w 0x1f22490c8470a72 0x227255ec7d10a7a 0x22da55fc5390a7e 0x23a2560c8af0a72) (w 0x1872561c52f0a72 0x179c471487190e2 0xc9c41f4ac58bca 0x17ac4154ac78f92)) (q (w 0xfc44384ac98bce 0x24bc3028acb88b6 0x208c29e882a959b 0x2b460f08522959f) (w 0x117a569c1931405 0x293c2294ad588ee 0x293e25d80cb0262 0x1894310821b1355)))) (q (q (q (w 0x98412b820e9357 0x2b5e07c866084c3 0x2b66209841707a1 0x170a56dc5d908e5) (w 0x9cc54d4add9326 0x15b42b785bc9537 0x2b8607c829895bf 0x1882571c4d70f49)) (q (w 0x143414ae58c12 0x1a0e1f9808c800b 0x2b9e3ab81990f41 0x2b8a574c0ef08b9) (w 0x110c23b84dd1306 0x2bb6078845c95d7 0x1bda577c0bf0ccd 0x1bde005800f0022))) (q (q (w 0x2bc6040806f0155 0x16ea557c065155d 0x40c56b4af38af2 0x2bd607f829895af) (w 0x117257bc69d02d1 0x4c257cc0ef08ee 0x199435c4afb817a 0x1600280d68d73)) (q (w 0x1cf257ec4e10f85 0x198435e4aff8d1e 0x2c062d085d28d7b 0x1c1c06180bf0985) (w 0x2c0e37786ad0cc2 0x1882582c58b0659 0x21a2583c28f0bb6 0x21b2584c6350c72))))) (q (q (q (q (w 0x2c2658488fb0c86 0x2c2e116822f02d5 0x1f02586c44308c1 0x110c57c4b0f89c2) (w 0x2c46016835e95f3 0x2c4e1768323069d 0x2c008800f0de1 0x2c5e376873a962b)) (q (w 0x2c6622180ef08c1 0x26ee1a989bb0bf5 0xa6a37bc8670ded 0x162c4c34b1b81fe) (w 0x18d44a643118622 0x2c7e0088360963b 0x160635787230b01 0x1c8e1ab8b050ba9))) (q (q (w 0x2c162d281e70a45 0x1c62590c6350621 0x230c008800b001e 0x13ac4ed83b89647) (w 0xe6408f847293b7 0x27764ee84ec964b 0xd9c3478afb1619 0x276e27589db0e36)) (q (w 0x2bee52f86d7069d 0x188a593ca610261 0x1a6c0b54b298c12 0x2cb648982989657) (w 0xee634586eb0771 0x98c12c832f1565 0x6843914ab38c86 0x9b6327826d087a)))) (q (q (q (w 0x14942908241041d 0x18842c585d70c12 0x10bc3d247238c4a 0x37c22e4b2f8846) (w 0x2cce2d285269663 0x83c4f1858b0c3d 0x2cde0078b10966b 0xa7259cc00b0701)) (q (w 0x2cee0978915922a 0x1f2259ec4e10f95 0x18ec5044b3f89c2 0x2d0e27087c49683) (w 0x83a5a2c633130d 0x13aa131c26304b2 0x2d260988b479212 0x2d2e07780f10025))) (q (q (w 0xe661c88399163d 0x149a58fcb2d0da5 0x2d3e1cb8b4d8c52 0x24d25a8c0df06c1) (w 0x1941e64b538886 0x2d2e06f8b4a96ab 0x1494290824103d9 0x291e52f8a468483)) (q (w 0x117a27ac57509e9 0x1141e34b5781be 0x16662d3859896b3 0x24ba2d3c08502c5) (w 0x2540534b5b8b12 0x16a41a2863096bb 0x2d8604880a096bf 0x1f325b1c63b0c05)))))) (q (q (q (q (q (w 0x1640974b6581fe 0x2da617b835296cf 0x2dae07f83270531 0x5aa5b6c3f10701) (w 0x9420b5c0ff064e 0x74c14b46b98d72 0xecc4374b6f864a 0x299a5b8c35d06b6)) (q (w 0x146c2914a6781fe 0xe925b9c5210a37 0x1cea1d2c519080a 0xdcc0e6451992f2) (w 0x2dde085846896eb 0x2de60c8841b09d5 0xe9a5bdc5f51019 0x17d43fd4b7d880e))) (q (q (w 0x17b440c4b7f901a 0x2e0e20183a69703 0x20625c2c5e71019 0x17a44034b878bca) (w 0x2e2e2f288169713 0x205a5c6c64d0c39 0x160c30e4b8f8bd2 0x1bfc38f850e9723)) (q (w 0x2e562f788189727 0x20625cbc5ef100d 0x16845594b998ce2 0x2e6e2f889949567) (w 0x2062552c0471549 0x26fc2744b9d8982 0x203c1c38974973f 0x24044074975900a)))) (q (q (q (w 0x2e8e28c84ea9743 0x2e9640685391029 0x24025d3c63914d5 0x107c2e14ba99222) (w 0x2eb603383629757 0x201a5d7c5f7100d 0x17cc4034bb193de 0x10641c38a6c9767)) (q (w 0x201429b880e976b 0x2dd61ba8b74976f 0x188a5dcc5331029 0x17ac3fd4bbb8b1e) (w 0x161c0e38500977b 0x2f0629f8814977f 0x148a5e1c10b1379 0x13aa0fbc52103ee))) (q (q (w 0x13cc2804bc5830a 0x150c27984fe978f 0x2f2e07a84689793 0x20125e6c44308e5) (w 0x2dd42314bcf8906 0x3c406f86e296eb 0x2f4e186894897a3 0x2f562a184f303ed)) (q (w 0x144a5c9cb9308d9 0x110c22d496992d2 0x2f6623c8b9697af 0x2f6e243837308b5) (w 0x269a5bac48716e9 0xe1c2354bdd88ea 0x242c37383b697bf 0x2f8e21c85d497c3))))) (q (q (q (q (w 0x56a1b4c36908a5 0x2e7a0b8c17102e6 0x6dc14b41738962 0x2f96083846a852f) (w 0x20025f3c4f30bc5 0x17d443f4be9859a 0x116c015845c97d7 0x2fbe161880097db)) (q (w 0x6245274bf1903e 0x2fce2f78872949f 0x207a5fac18909d9 0xb0c40f4bf78bee) (w 0x2fee064812a97f3 0x21fa5fec1930255 0x17c45f84bff8bda 0xc9c1a84c019126))) (q (q (w 0x30162f8881e9807 0x1c0a603c35d17c9 0x17ac44748219042 0x302e2f488729813) (w 0x122c4a54c0d8916 0x303e2f288929297 0x3046076837508c5 0x28a2609c5eb103d)) (q (w 0x30561ad835d0a7e 0x123c43b8be50ef9 0x1bb460a886f08ee 0xd74399873b1222) (w 0x21fc1b9886e982f 0x305c2fd85e70a7e 0x187260cc45d08c2 0x179c43f4c1b8c6a)))) (q (q (q (w 0x2f9454b85fa983b 0x21cc5ed886e952f 0x179c2f4853f10fe 0xb044004c1f8bf6) (w 0x24ce1ae89329843 0x16b4611c3930a41 0x309e1ae846a984b 0xd66008800b06b1)) (q (w 0x1892614c21f0395 0xc343104c2b861a 0x2c5e58b85fa985b 0x117a617c4fd08c1) (w 0x70c4004c3186e6 0x30d64888be49867 0x187a61bc8770e66 0x30e62c786050616))) (q (q (w 0x2f944888733183d 0x11d46054c1f86ba 0x30f627989c89877 0x2fb261fc3730a0d) (w 0x17dc5f84c418886 0x310e3028b5e97e3 0x26a2622cbf110e5 0x248c0954c478c92)) (q (w 0x312e20184729893 0x2952624cc4908d5 0x6744e14c4d81a2 0x313e2b08b629387) (w 0x1882628c6330c41 0x18146284c538c92 0x315e2a7860298ab 0x41c1ae818914a5))))))) (q (q (q (q (q (q (w 0x31662b3880094a7 0x13a258fcb1f069d 0x166c2874c5b830a 0x317e36988fe98bb) (w 0x275619389d51259 0x180a602c2c31809 0x150c3014c618a92 0x2ffe5ff889298c7)) (q (w 0x224a632cc5910dd 0xfc42ca4c678be2 0xd6c1ae8a2898d3 0xc9c0c283509453) (w 0x2fde1618bf698d7 0x5a4636c69b0d99 0x31be07f8b6b064e 0x3112638c6331411))) (q (q (w 0x120c3014c739412 0xff4224800e98eb 0x120c1e689ad08e6 0x180a63bc047009a) (w 0x1402329c47f0ca6 0x1342394c798b06 0x30063198c00809b 0xb2442a819314d9)) (q (w 0x168444584191002 0x311263dc10706ba 0xa242804c458912 0x118c27d860298fb) (w 0xe0263fc8751256 0x4ba640c5830b12 0xdcc27f4c8380ba 0x301c166877c990b)))) (q (q (q (w 0x322613585d2990f 0x2c5a602cc051125 0x2ff258bcc150a7e 0x110c56a4a7994f2) (w 0x11dc22d4ad586e6 0x322e23b8982982b 0x64450e4c8d8886 0x323e2c18c1a943b)) (q (w 0x110c23d80e508b9 0x324e21183ce9923 0x305264ac7330bf5 0x223a60ac8770886) (w 0x307c4454c97981e 0x31be0bf8c6e983f 0x127a64ccaab0c49 0x121c6054c3b9876))) (q (q (w 0xc9c0bf834e9937 0x2dac26a87c4993b 0xd745f287030d9e 0x17e461d847510ee) (w 0x30ee64d883b024a 0x307a64dc2690ba9 0x268c43b89970bb2 0x207c3288475060e)) (q (w 0x17ac449887f10e6 0x21542f285e70bd2 0x1df260fc83b1876 0x303a606cc1f181a) (w 0x20040e185010b06 0x30ee1b98462983f 0x2e346074c9f81d2 0x17a4439845b09f2))))) (q (q (q (q (w 0x303460f85d70bba 0x303e2ac880089f3 0x111c1b144f989f2 0x1df40cf87c4983f) (w 0x24ce1ae8be51266 0x3072650c44708b9 0x3c1ac44f989f2 0x8942cb43599112)) (q (w 0x30ce61985029113 0x140a651c4471861 0x17644d14ca589e6 0x224c22d88550c6e) (w 0x1a3c09585e5030e 0x21dc0838be50e06 0x2f407787a317ae 0x21cc1b9846306ba))) (q (q (w 0x20ec610877d0bd2 0x17ea4d1cc1d181a 0x21cc22e8443186e 0x14fc606835d0bd2) (w 0x21bc41d84f91116 0x15409d4c219346 0x24cc61383b501ea 0x1ccc39d89110dda)) (q (w 0x117422188770bf6 0x302c29f835b06ba 0x303441d8c210efa 0x13e444589a310de) (w 0x2f94266887686b7 0x1df42fd87331222 0x21bc29f835d01d2 0x222c4d1835b1816)))) (q (q (q (w 0xd6e609883b09f2 0x13e622d85d90c39 0x319a376c3eb07da 0x2140af49338c92) (w 0x2fae2ae8bea9347 0x180a605c2230b2d 0x223c161881f17d6 0x2fe25f5c80106b6)) (q (w 0xd6c4478beb1266 0x276436b49339002 0x223c622893297d7 0x28a443d435b86b6) (w 0x3194375852b06b6 0x2d0c18f8af49267 0x2ffc287859b14d6 0x1df45b886e70e3a))) (q (q (w 0x1b2c295835d059a 0x316443784191266 0x220c2ae835b10f6 0x28a641d88010aa2) (w 0x220c514890110ed 0x316443788010aa2 0x321a499c9330dfe 0x1df2514c83b1222)) (q (w 0x220c5ea82cd18f6 0x2dc429d853510fe 0x21bc20c8a290dce 0x1b9e1ad887b1076) (w 0x215443981931899 0xb2440f848d0efa 0xd741618603059a 0x28a61ad887b1076)))))) (q (q (q (q (q (w 0x1b9e40089330dce 0x24cc3738c7310ed 0x24ce39585be8dcf 0x1492373cc010dcd) (w 0x153c1cb824118ee 0x319a5b8c4f31687 0x2fc44398a090c8e 0x222c2b08bef103e)) (q (w 0x12345f94bef8dce 0x1b9c445856116c6 0x191c514880097e3 0x222c2b08bf11126) (w 0x28a65f788770dce 0x10dc5f7c0850155 0x138c26d8359086f 0x1e8c3ac8a1b04d6))) (q (q (w 0x3243e2805500ba 0x64c5fe8b6b025e 0xb0c40f82c910aa 0x1b3c08386e71116) (w 0x1df460387030d1e 0x21ec514886f17d2 0xd66400883b06b6 0x21dc50486471809)) (q (w 0x222c400856306b2 0x2fdc43943598dce 0x310a1acc80106b2 0x14ac2fd46e78c6a) (w 0x221c3f286b88eb3 0x14042eb8c1a8d73 0x160c60788010386 0x17942f3889310fe)))) (q (q (q (w 0x223c6098359111e 0x14ac61947c586b2 0x118c2ee8c170bf6 0xdcc2f5881f1832) (w 0x2c5c43785e910e6 0x21ec41d87c51116 0x1f961ac888f06b6 0x3bc3d18a531829)) (q (w 0x207c1b987e5017a 0x21bc2f485eb10e6 0x20ec3e2888b162e 0xd64447835b10f6) (w 0x1e8e1ac888f183a 0xf323e2c5ab0b9d 0x6341a747e58726 0x21562478c9e9077))) (q (q (w 0x302243bc359192d 0x323c445488786b2 0x21cc42a886f162e 0x1df42f385e910fe) (w 0x223c1ad887b0f46 0x207c43b860506b2 0x11ec4d34359910e 0xdcc5eb435b81d2)) (q (w 0x21be15a88008f47 0x21de2818c2909fd 0x10e41e748878bba 0x269e06c8ca29117) (w 0xf3a50dc605191d 0x18dc4974a2980f6 0x2c5e2cd8a6a94a7 0xa9a437c86f06b1))))) (q (q (q (q (w 0x41c4bf4be98686 0x109c2cc4bf19072 0x1bd22ccc64107a6 0x22d4007800b0022) (w 0x2a6e19e8a9a97e7 0x96c1078a05061e 0x9542e7426584ca 0x2fde31289eb0b4a)) (q (w 0x180a5fcc5a10a4d 0xb40e54bff8912 0x301627f821d1803 0x265c30e85d70a02) (w 0x1e82603c6470b06 0x8d40eb4c098626 0x200a289c50f0a26 0x64c4e94c0d89e6))) (q (q (w 0x83c4f58b2893a7 0x303e29f85fa9653 0x2c00780110e61 0x37c3354c138f1e) (w 0x10b4007466b888e 0x14fc4744c158842 0xcec5354c178a6e 0x306e08382989833)) (q (w 0xb6c1074c1d9226 0x3086310861d0446 0x309e059828504f9 0x3032614c17717f5) (w 0x10c2354c0d8a8e 0x1ccc36789110536 0x1f72619c10d0e7a 0x27cc2344c378586)))) (q (q (q (w 0x24b40858c438d9a 0x31362f887de988b 0x4aa62cc5f10ff1 0x10644ee4afb95f6) (w 0x2d4e23b8b5298cb 0x1faa633c5e50fed 0x5e41a74c738bd2 0xc260f3830898ef)) (q (w 0x1f7263dc2a90fb9 0x160c5e34c878582 0x14dc3f887f30386 0x1442647c52b0a7a) (w 0x1fd264bc6cb0e3e 0x3252647c53f191e 0x27246394c959226 0x1fcc3f884f30386))) (q (q (w 0xa6c08387ec98e7 0x2aea64fc1b7099a 0x1fcc3fa86d100d2 0x14bc29c80df0fba) (w 0x110c5a987f108ba 0x11a2368c4870f46 0x1b443f687f3820e 0x1dcc64f86cd13e6)) (q (w 0x1fac63d87e1190e 0x323c3ee46d18bd2 0x17ec36887e916a7 0x1dcc64f89130e66) (w 0x1b4663d87e1190e 0x1b44647cc370fed 0x327e0e38a4a8da3 0x14ac0db8c950535))))))))) (q (q (q (q (q (q (q (q (w 0x329e27087ba992b 0x325408380ff0fda 0x1fdc3b98c7b0fc2 0x2b543f84c95986e) (w 0x17a42f387e90fd6 0x329a56ac5fb16a6 0x188258dc1b71636 0x244c3998ad50516)) (q (w 0x1f843f686051636 0x30dc3fb877318f6 0xa242ee89c895ab 0x4ac05e862108c2) (w 0xdcc4da87990312 0x179c3f487eb0fe2 0x1fbc2fd8b530bd2 0x1b343468c950da2))) (q (q (w 0x41c14d89130e66 0x30dc3fb877315aa 0x18140db8c7b0fc2 0x1e662d08a6a8da3) (w 0x1f72368cc870da1 0x14cc29c87e918e6 0x26ec2bc89068fd3 0x93c20f81950b86)) (q (w 0x1ccc2fd8c8e8b87 0x13843f647ef9226 0x1f741608773020e 0x18e43f183270f76) (w 0x6dc3f782970536 0xa5e3688c7b0fc2 0x1fd43fb853f0fd1 0xa5c29586350c66)))) (q (q (q (w 0xfc41bf42978da2 0x6de0db8a5a8da3 0x319a3ddc1dd1665 0xa5e14b87f9186e) (w 0x148c3f1c4050745 0x1fbe14b8c4c8fd3 0x13a23fac37308c1 0xe6c2924a5b8302)) (q (w 0x1f7258dc1e315ab 0xfb427f4b33856e 0x30de2d08b7296a7 0x1f7a4c8c4951321) (w 0x1652626c2970bee 0x2ffa633c3f5044a 0x41c6214c738c92 0x2ccc3f041b7836e))) (q (q (w 0x1fac18e8773036e 0x1fbc3fc8633189a 0x15742fa87f0836f 0x6dc14b87df0ee7) (w 0x16a455b41b78fba 0x1fbe1298a868fc3 0xff427847f180ea 0x2cce1f384c28ff3)) (q (w 0x310e21c848709e1 0x2e9a626c40d09d5 0x17ac3fb4c7b8662 0xa5c3ef81b70fef) (w 0x30de2a48c36836f 0x1f7c504863318b1 0x1dcc0db87ed052e 0x6de14b87df0fba))))) (q (q (q (q (w 0x1f7c0db85f70fd5 0xb41bf41b7852e 0x162421985d48ee7 0x1f7c0db87f68fbb) (w 0x21bc3be41b7852e 0x1df61fa8888852f 0x1e623efc6391871 0x11dc3d147998c6a)) (q (w 0x1fae24789a68f47 0x14423adc4950eb5 0x15343dd47ed8a5e 0x1dfe243877e8f77) (w 0x16620b5c17f02d5 0x2c244a943dd87ba 0x1fde31b8acc8b33 0x2cc2437c54d17ed))) (q (q (w 0x15546034889888e 0x205c03c876a934f 0x1d942978766959b 0x205c03488908ecf) (w 0x12bc25b83d09613 0x6dc0638aee9663 0x2c1c2ec8c2e95df 0x3bc18986210c4a)) (q (w 0x16ac0088b3697ef 0x7ec0fc83bd0ba6 0xfc40e685950702 0x1174230820f005a) (w 0x17643048607043e 0x26a458386250aee 0x1652016c0ef0626 0x319c0b141cd87ea)))) (q (q (q (w 0x189259bc625077b 0x248c5f24c0787e2 0x30be07d846a9247 0x24940954c39870e) (w 0x94435c86bc924b 0xe1c28746b9836e 0x1af64b987328a1f 0x178a4b9c8dd1629)) (q (w 0x3ec2344b158c0a 0x2d460788b5098b3 0x2d4423083bb08b9 0x323e084829a990f) (w 0x23f464ac5ed11c1 0x237c29e88a4994f 0x16bc2934abf957e 0x189e31385e29953))) (q (q (w 0x11b2655c5e711e5 0x179c465497192e2 0x32be2f288d6995b 0x2322658c5ed11f9) (w 0x62c3cb4cb38bca 0x60c3a64cb58e9e 0x2a3a0c1ccb502f6 0x2292547c5290ae6)) (q (w 0x116a65ac41f0836 0x4042344cb788ea 0xe3e372838e9973 0x1b9621a84290015) (w 0x4ba65dc5dd08c1 0x32fe0808cbd82fe 0xf9e27583e709d1 0x197a32dc1b70cb5)))))) (q (q (q (q (q (w 0x6dc334465f836e 0x19860db86608cd3 0x1aca333c1b70ccd 0x6dc35a46b3836e) (w 0x1ac60db86b08d6b 0x80a332c1b70cc9 0x6dc4ce4203836e 0x2c0e0db8b02933b)) (q (w 0x2b5a002c1b70009 0x10342ea41b7836e 0x1e4c23d88c695af 0x11e424887849983) (w 0x12143c14cc19982 0x1aa40ec4cc39156 0x1ab43834cc58cce 0x2302383cb330d5b))) (q (q (w 0x2cce44c88bf187a 0x330a61ec6670d65 0x23f2661c5f91982 0x17d44704cc78be2) (w 0x17c32d86769993 0x333620c85c09997 0x1cfa667c1071249 0x2344008800b001e)) (q (w 0x334633483d08e7f 0x1e0a669c3491301 0x179c3c44cd58bd2 0x1f863f08ba699af) (w 0x336606880c90f51 0x336e0d7848109e1 0x3376112822302c5 0x5fc66fc1011249)))) (q (q (q (w 0x814104831699c3 0x78c1d0852499c7 0x339e25c8c5a99cb 0x39c674c48f08c5) (w 0x841e34ceb86ea 0x1402676c37508c6 0x17a44794cef8ee6 0x33ce02483a299e3)) (q (w 0x148267ac5410a45 0x20c267bc52300a2 0x15c46424cf98bd6 0x15fc4ce4c858aea) (w 0x32162af8c8499f7 0x15d42bb84430bc5 0x41c33a4cfd84e2 0xe3e334838e99ff))) (q (q (w 0x13fa680c5e712e5 0x11a2600c5011802 0xe0c2334d038212 0x341e18f86309a0b) (w 0x1402684c5e711b9 0x83410588dd037e 0x2b420dfc5750ae2 0x20c2105c5750ae6)) (q (w 0x8362f585e7037e 0x1f522bac443196d 0x1872568c32709c2 0x32de2b885770c66) (w 0x342e17482ef0d69 0x34361c6810d08d5 0x22d2687c19306a1 0x17ac2f4883119fa))))) (q (q (q (q (w 0x136028804c99fb 0x2672688c1bf1025 0x17d446e4d138b3e 0x24c64988c1a9a2b) (w 0x344268bc24d1339 0x23dc2f888310bda 0x24445ef4cb7996e 0xd445308cbe9a23)) (q (w 0x2c9e593835294c3 0xb0c2ae8d151061 0x2962418c813196e 0x2ea52cc5730aee) (w 0x2ee22382790232 0x33e2655c8311955 0x23742ac81bf837e 0x23bc655883111e6))) (q (q (w 0x13543ea48dd9026 0x2b62477c4690202 0x32ae27484eb0962 0x32de07d81050cd1) (w 0x14ac299820b11cd 0x204c46e883111e6 0x8363ac820c8417 0x834399891111dd)) (q (w 0x20c4479878f1026 0x83426688c2841b 0x9341a6420d91a2 0x2b64275434d85ee) (w 0x23464188cf08eb3 0x234445a8c851a11 0x13ac20c88a31026 0x17ec39d89790326)))) (q (q (q (w 0x23cc10688dd0f1e 0x2e9c43388a39062 0x23dc105831f0ae6 0x22d654c85fa8417) (w 0x1e3c083883111e6 0x14ac29c81be91a3 0x20c447988dd1026 0x15dc31c8630837f)) (q (w 0x2b4443385738ae6 0x21340df88d11186 0x82e47b831f0416 0x228c433863914b1) (w 0x23dc46188d1109a 0x64c483834e9147 0x1e3c10685710aee 0x1cf436e820b11ee))) (q (q (w 0x23cc67e88a2841b 0x2bd43ea45719062 0x15c44268573066e 0x1cf4367820d10ce) (w 0x1e3c41888f30bf6 0x17940df820b11ee 0x295a0dfc83111e6 0xdc14d420b8982)) (q (w 0xc7c1a7420d820e 0x204c16081be8ae3 0x15ce3288c2a837f 0x33e22bbc0ed14ed) (w 0x6fe41888f3037e 0x11aa3c7c8790bf5 0x32dc33487d5871a 0x1ec44da88ec9027))))))) (q (q (q (q (q (q (w 0x101c04883a69063 0x1e62203c3c90152 0xc1c604484d8686 0x21e6189898890cf) (w 0x20a2451c1c90dc5 0x1e52461c7bf09aa 0x1ddc3c3876f10f2 0x237626a87c891a3)) (q (w 0x20ac419863712a1 0x1dda473c829106e 0x7ac29248ef99a6 0x14e048805291e7) (w 0x23de2a085a11571 0x25462c185570a0d 0x26d619183290d61 0x295e414895711ad))) (q (q (w 0x20ac41b8a1b1065 0x13cc2d08cf494b3 0x2b462eb84fe9533 0xa6257ac54109fd) (w 0x163c0e541098212 0x53c0a5834e9813 0x2bd62798af48297 0x83a197c1bf065d)) (q (w 0x6fc196420f837e 0x27ae0df89ea865b 0x2782187c1bf061d 0x6fc17e49e1837e) (w 0xcee0df833a85fb 0x278a55bc1bf156d 0x6fc00549e3837e 0x26ae0df89aa8017)))) (q (q (q (w 0x3a130c1bf04c1 0x6fc008400f837e 0x20f60df883c8023 0x1c8a136c1bf04d9) (w 0x6fc59a4723837e 0x2ce60df8b38966b 0x2aca131c1bf04c5 0x6fc1cc4ab3837e)) (q (w 0x30860df8c208733 0x30625a1c1bf1685 0x6fc4374c19837e 0x2dc60df8b7090df) (w 0x3052132c1bf04c9 0x6fc5944c15837e 0x1b960df86e49653 0x1f82510c1bf1441))) (q (q (w 0x2c3a041bf837e 0x321619286b28fc3 0x165252bca5710bd 0x2c7431183f519ba) (w 0x443924cd382c6 0x443844cf18016 0xc4c3028cd299eb 0x44007872c99a7)) (q (w 0x66c3a64cf98016 0x11aa0d0cae70342 0x3c3f04ae78706 0x161c2804cfd8022) (w 0x443714d098382 0xd141074d158016 0x206c06887789a33 0x1dc406887be9a37))))) (q (q (q (q (w 0x32962a38ca49a3b 0x33d6005800f19e9 0x347e17482ef0d65 0x20a2690c2f90f35) (w 0x141a691c78701a2 0x11aa692c5590b06 0x3444194d278712 0x3543bb4d298f22)) (q (w 0x1e2206aca1f0ede 0x349a50fc82b01a2 0x18d440a4d27821a 0x65c0ce874c9a57) (w 0x1e5c0d2874e9a5b 0x70c6524d2d9a5a 0x34c604a80a09a5f 0x34ce31b89eb1299))) (q (q (w 0x83a69ac057025d 0x30a269bc25504be 0x50c1074d398202 0x27ac0b1815d0106) (w 0xcfc19c820e9a77 0xcfe477877a8673 0x23be535840909c9 0x34f626d84e30ded)) (q (w 0x2c008800f0025 0x2d6c26d84e31a7f 0x8743124d418c6a 0x35164f186209a87) (w 0x34526a3c5df0a01 0x3c6784d15801e 0x352611881d899e3 0x83a6a5cc8f0212)))) (q (q (q (w 0x33c3344d4d85ca 0x134c67e4d4f8186 0x160c5684d518992 0xd5a568cb910ab2) (w 0x464448426384c6 0x1fa42924d53823a 0x32c3c947e98aa2 0x28ac2e04d558f6e)) (q (w 0x1bfc38f850e9aaf 0x35660e08a4a8a1f 0x17a415b82a91069 0x35762d285229ab7) (w 0x10a621484350f49 0x2a6e1078a051535 0x1e926afc96917c9 0x93c3b54d6189a6))) (q (q (w 0x35963268b909ac7 0x359e2c185590a01 0x2dca6b4c38714a9 0x19a26b5c5510b5e) (w 0x240e48183d11a1a 0x22a2397c6dd0e5d 0xac3684d6d8bde 0x25a2368c5030a02)) (q (w 0x2c0c409838d03aa 0x12dc06780c31662 0xe2c5364813895e 0x6045cf49698826) (w 0x35be2f688609663 0x14462cf81d30a21 0x1fa22bec57d19f5 0x1cbc1a84cfb954a)))))) (q (q (q (q (q (w 0x35ce2f9882a9ae3 0x2f545e4859b15e5 0x1e74186881c95e7 0x35de2f988e09aeb) (w 0x32fa6bcc5e90586 0x291c0974d7b8d1e 0x3552523c05d049e 0x13543ec4d7d90f2)) (q (w 0xd426c0c3271aff 0x20842344d838496 0x61c48c4d85820e 0x41c6be88790f6e) (w 0x17a446a88fd0f26 0x36062f488d51b02 0x36162f48d850f25 0x361e26d84e30f49))) (q (q (w 0x1edc18986230b1a 0x2e7a6c4c6050976 0x17a43c98193020e 0xc9c3ec85e91b12) (w 0x17bc47e8d811b0a 0xb0c43588511af2 0x17a44c28d5b0576 0xee61dc812e9af3)) (q (w 0x27826c0c63d0c05 0x13543df4d8586fe 0x1c0c36787e71b13 0x2074414810708d2) (w 0x26143bb88350592 0x35e46ad881b0bd2 0x36362498d809b17 0x291a375c6eb076d)))) (q (q (q (w 0x25a44094a47831e 0xb9c419882d15f6 0x180c31085630aa2 0x12e441b86330c0a) (w 0x20746c5819306b2 0x26143bb81070592 0x35e441a8d5b1036 0x10c66248138bd2)) (q (w 0x244414e8be51206 0x30c06786d31226 0x27ac57d834f0452 0x17fc302862105ce) (w 0x12bc40988370f3a 0xd6425c84bb096e 0xb2440e8d8b0326 0x26143bb8107106a))) (q (q (w 0x35e46ad881b0bd2 0x20746c58193173e 0x26143bb81070592 0x17a441a8d5b1036) (w 0x345c1a940c39af2 0x20cc41686dd12d2 0x11a437385af0e06 0x29ac31082e713d6)) (q (w 0x20dc3ce86330c0a 0x12e425d84b7095e 0x1efc067cb9f0326 0xc7c1908327064a) (w 0x20746c581930186 0x206c3bb82c9020e 0xd644c28d79106a 0x1a12061c5e91ab6))))) (q (q (q (q (w 0xdc428344b79a22 0x13443d248138b0a 0x13cc6b34903898e 0x83c5108d5c95f7) (w 0x2f7a68bc5d70c12 0x17dc06148219042 0x35e602c812c9ab7 0xf2c1e783fb074d)) (q (w 0x1b0e36187289b17 0x1ca6276897b06a5 0x3112287c50f1201 0x9242e04901864e) (w 0xe1c5f045c1881a 0x2f8633089b492f7 0x63c02e824f164d 0x311626387a4964f))) (q (q (w 0x246a6c7c17f0255 0x334248dc17f064e 0xd421c5c38d0716 0x2594668c195049e) (w 0xd4a6c8c41f032a 0xffc3d24d93849a 0x229c4a38a949b2b 0x93c5d54d9791aa)) (q (w 0x32161908c849757 0x36662d7834514d5 0x1c8a203c079080d 0x363a391c7bb13d6) (w 0x138c67847bb8202 0xe0c49b4cf189b6 0x366e4f586209b1f 0x28ae2dd8a2b09d5)))) (q (q (q (w 0x314a380c70108d1 0x12643014c53861a 0xcba6cfc54f1b3b 0x102431847df8fbe) (w 0x1f8c1204da18c0a 0x368e15f8a348fc7 0x29d26d2c54f14e9 0xb246d14a758ab6)) (q (w 0x369e2c5832e9b47 0x20726d4c0790fdd 0x36ae6d185f714de 0x261a6d6c5f7105d) (w 0x140a6d7c7991b4e 0x173a604c4ff1812 0x2acc2d087991b4e 0x238429d88f89b4f))) (q (q (w 0xddc0e485029b63 0x2e9e2d78ba69b67 0x2bea6dac5af0a45 0x7146524afb8386) (w 0x17dc3bb4db786ee 0x36ee2fb88349b73 0x205a1c9c3930a4d 0x17dc6dec8350576)) (q (w 0xcbc5d34dbf9b56 0xa6a5d3cab70616 0xcb41314c97992e 0x2c00786f284c7) (w 0x17a46df432d8022 0x237c29988d89b7f 0x83c5108db49b83 0x27461b889d09b6b)))))))) (q (q (q (q (q (q (q (w 0x36ac6df85e910d5 0x7dc2d2820e9b57 0x36fe2c585d70c12 0x27126e1c58b041d) (w 0x8642e74dc584b6 0x168c61142198b16 0x371e0c387ac9847 0x18144c38b5f13d5)) (q (w 0x1c0e549878b06 0x346619e8d189b93 0x30625e3c541178d 0x16cc5354dcb8b5e) (w 0x187455588708b67 0x34a42ad8d9c9557 0x163430e4d9d914a 0x136c271832c9b9b))) (q (q (w 0x374626d8d149b9f 0xd4a6e9c193199d 0x37560c98605134a 0x27aa6ebc0070fc5) (w 0x136c67c4dd99b32 0x37666ec862099f3 0x16ca6edc3ed10e1 0xb6c18b45b39b42)) (q (w 0x376e6ed861c9bbb 0x292a6efc37f1811 0x347a6a1c58f1a86 0x30743424de18496) (w 0x37962d783089bc7 0xfda689c59d1a25 0x16341b88431010a 0x6544b283529bcf)))) (q (q (q (w 0x1dac173841f1bd3 0x361c2c68de70c46 0x3845224deb8c0a 0x2e4255844e81c3) (w 0x9dc4f882e50173 0x12ae013868285cb 0x204a341c4751881 0x19343ee48138aae)) (q (w 0x29162a58c228fbb 0x2a6a1c7c35d071d 0x18d45ad4a9b861e 0x190e3218da69847) (w 0x15f2620c5491b7d 0xd741c5457d8ada 0x246e07f891a8717 0x344a4c3c635130d))) (q (q (w 0xc6a54d138ade 0x1c8e2a687228007 0x2cc2016cbf70059 0x19246d24b318202) (w 0x352e18f829897ef 0xb144058dd30ee9 0x36ac40287fd17ee 0xc7c60e87749b4b)) (q (w 0x26226d3c799058a 0xb142d7849b13c6 0x150c2798c6316e6 0xea431985f3101a) (w 0x11942288a3b1b4a 0x374c6d54da5946a 0x37b626d8c129b7f 0x36fc4058a7513dd))))) (q (q (q (q (w 0x18cc40287fd0eea 0xcf459a4def9476 0x28d41628dee867b 0x61c623879a966b) (w 0x36ac6df8a551016 0xb143ba4c478c0a 0x1ff41c38c471bdf 0x369451d8b35101e)) (q (w 0xfe41c74a3b946a 0x311e15687fc966b 0x356a520c2b71481 0x290451d48a19142) (w 0x36fc2fb88289b4b 0xb346dc8da51b7f 0x159c4504da59476 0x124c51f48a18a56))) (q (q (w 0x3694450c8a11b02 0x18246e14a3f9476 0x27ac6d2c6210c4a 0x37c615b881a9b87) (w 0x37ce2fb82cd0eed 0x359a6fac3950791 0xb0c51f4d678386 0x139c6df4a3f9476)) (q (w 0x1e740c38cce9bef 0x20b42798d6b1a66 0x356c2fb88e70a6a 0x37dc51e8dbf0c22) (w 0x36b45208dab0be6 0xb3415b877891cf 0x28fc4738df2947b 0x17409848e79476)))) (q (q (q (w 0xb0c4734a3f831e 0x13246b048e79476 0x29064738dba9477 0x358a03fc07f07d1) (w 0xfa66c38deb1bce 0x1e626b0c8e7102d 0x18d43028d99067a 0x358e6118d86867b)) (q (w 0x4aa6d6c2c10f25 0x41c6d64dbf830e 0x239c52082a910a2 0x21446e98dac9bd7) (w 0x239c5208dab0552 0x19d43424df39ac2 0x1a3c6df8dac9bef 0x37ac6d584690e06))) (q (q (w 0x18144d487b71ac2 0x29046f988d50c6e 0x9cc6da48e791ce 0x365c3fc8c449483) (w 0x1dba622c8d50c6e 0x1d626b0c18d0326 0x2e7c48884af0e1e 0x26a43cd44af88d2)) (q (w 0x181447387750196 0x28d41628633146a 0x107c3228cd08eb3 0x1d6440b4645832a) (w 0x150c2d68b728eb3 0xb6c1a34cd189e6 0x1b4a6cbcce30b66 0x37ae6878dad983a)))))) (q (q (q (q (q (w 0x297c6f9c20d025d 0x1b4c36b8df99226 0x41c41780ce9bf7 0x36a2067c0d10326) (w 0x17cc50f4da9887a 0x191c6304dfd91ce 0x14c4694882d1bff 0x239c41780c30a76)) (q (w 0x26f43694e018eb2 0x26941a74e03820e 0xc7c19080ce9c0b 0x380c6ea824b1c0a) (w 0x346c30289871b3a 0x64c1d480d5056e 0x3443ac881f1b56 0x33e6dc863311ce))) (q (q (w 0x1574067849b12b9 0x1d6422884651bfa 0x346a067c8e71a46 0x34746d582b71202) (w 0x33e4738759019e 0x33c3ac83a91141 0x169427789c49143 0x34a44168dc304aa)) (q (w 0x287c700853b0a62 0x20bc061852b01aa 0x208c06786490eb2 0x30e47380d11142) (w 0x131c41e80110fc1 0x184449e858d09a2 0x239c06780d10186 0xb0c3ac82cd1b72)))) (q (q (q (w 0x33e6dd80c38eb2 0x256c6aa83131639 0x35606780c311ce 0x66409780570ed5) (w 0x353c3818cd30d1e 0x23c405e84af08d2 0x64c4738d55111e 0x1e4c1548851020e)) (q (w 0x30c6d5875912b6 0x93412586b480af 0x1f641f48056895f 0xaa46aa88511202) (w 0x1d646d588e712b6 0x35447c80c3114e 0x15e06188d5019e 0x35541898a41051d))) (q (q (w 0x356406781c312b6 0x14d447088eb09e6 0x15c06a88f90a76 0x356c29588e7017a) (w 0x15e06188f10eb2 0x30c473895b1af9 0x203202bc0cf00ae 0x2012061c8050a7a)) (q (w 0x86430f40cf9782 0x1e642d0833b0b16 0x15a06ac6050c6a 0x30145e340578bd2) (w 0xe6c1b0421989e6 0x20ac297882c87d3 0x7c4446461f8bd6 0x160c5e386351532))))) (q (q (q (q (w 0x1d6657f812a83e3 0x1e2a3f0c33d0f81 0x83a41ec7890a5e 0x227a446c9e315ca) (w 0x236229ec53d0a5e 0x14f629e889d0a6e 0x3c008800b06c9 0x239e5618dc09143)) (q (w 0x36d2480c5d70c41 0x14cc416495b84ee 0x22924c3c5eb1066 0x227a50fc79100f6) (w 0x180a520c8a50a66 0x15e44974ac3891a 0x1efc3768d5095cb 0x2bfe0ba817f09e2))) (q (q (w 0x2f0630286331bb1 0x83c68a844513e1 0x18cc30e8d430b1a 0x150c3028de519a2) (w 0x15c40b88070ffa 0x13aa602cb7f09e6 0x3746504d1b9aae 0xcc61988da09943)) (q (w 0x13ac68ec9090255 0x2e9c4a44d238202 0x353e2d285d29a53 0x129e1be84a70d11) (w 0x215e3028857125d 0xd42602cbbd1809 0x58a6a8c34f1bc2 0x27226abc08101da)))) (q (q (q (w 0x14126adc4f30a8a 0xa9a6bec58d06f2 0x4043ec833912b6 0xe0c62481e101ea) (w 0x13cc2a38c0d1ab2 0xadc43588e10326 0x235219ccc050bea 0xce66028339056e)) (q (w 0x301419c82b71069 0x9342fa81ba8673 0x1b7433383530d46 0x13ac5a4871b00b6) (w 0x256e14084190326 0x256c29d86c30b75 0x213c423859b0832 0x15e42c4858d14d6))) (q (q (w 0xb9c678861d1842 0xd644a686051b32 0x256e62086208d87 0x3ec08286c30f81) (w 0x20fc41c881b0202 0x154402b88411586 0x1b0e610879881f7 0x18142758419109e)) (q (w 0x32a46c787c09883 0x1c6c62081dd1b32 0x4ac342868f1222 0x2104561883f01f6) (w 0x20e40c9855100ae 0xce442888450c66 0x4046bf40fb980a 0x5fc4924339856e))))))) (q (q (q (q (q (q (w 0xadc43583391afe 0x200c5f683e88673 0x9e62ef85e104f2 0x1074375c6eb0d15) (w 0x31ca51fca3f00ba 0x21444208c418aa2 0x301402b80fb0672 0xabc164885081f7)) (q (w 0x209207dcc0501f6 0x17ac40e43398bd6 0x36762f3882a9b1f 0x36ae10f821b0401) (w 0x36e627981c50d11 0x4642f387411056 0x35645644dbb823a 0x2fa42ef82771b6a))) (q (q (w 0x64c66f87bf1b76 0x15c2f588251052 0x363c60280fb03c2 0xd84401427781f6) (w 0x2b9c6064dbb86ca 0x179c342882b1222 0x13543df81010f76 0x215c6e54ae78bd6)) (q (w 0x363a6e0c6371a66 0x9dc60280fb15ce 0xbac17a86b284ef 0x9dc2a38ac895cf) (w 0x301415780fb180a 0x260c2ec8b8c84ef 0x17ac40d4dd58b12 0x1dda07dc0fb04ee)))) (q (q (q (w 0x378607d82778bd6 0x3ec6f08a3d0f25 0x1eec46140fb980a 0x20ca51ec10717fa) (w 0x1cec6078ac903e2 0x17ac40e8a3d0d1a 0x11ac2798736980b 0x244c4888ac90536)) (q (w 0x208c51e85530d0a 0x41c60285eb103a 0x30b40794a3d81f6 0x2f6c23185d9088e) (w 0x30161b98651090e 0x28f65de8d291479 0x2ca40a189a30b29 0x268e12e8253041e))) (q (q (w 0x216a528c0dd14a1 0x26f2594c86b1882 0x15446bf4c2d820e 0x37f626a87ca9bc3) (w 0x37866f08d7f18e6 0x35fa700c0570f76 0x1f9c6f04c419882 0x2ca470086851226)) (q (w 0x2f043e74b2980ae 0x36fc5fe87ad11aa 0xb426f0c1070f76 0x84c1a94e018522) (w 0x1a12109c2ef0502 0x28f45948de1185a 0x37643e14de181f6 0x381e3028a4d0302))))) (q (q (q (q (w 0xc7c3cc89fd10d1 0x1a3c489871b1836 0x217c703812b0d0a 0x18445948de112ce) (w 0x2ca607d8a3d020e 0x180a021c04317c9 0x21ac4a1855112ce 0x28f43088b291bc2)) (q (w 0x24c251ecd2900ae 0xb3a594c32702fe 0x34a451e80fb0522 0x37862a78ac2947b) (w 0x1ac433386a70005 0x1ddc2f587929c0f 0x1dd2705ca3d1c13 0x15c3c18c730aa2))) (q (q (w 0x383e16487749c1b 0x2f9a708c3451841 0x36d422a862105ba 0x1e242798a4b194a) (w 0x269414081b90bea 0x15444ae86050c66 0x10643618790994b 0x366c3b7818d09d6)) (q (w 0x25e43f387711b32 0x181435f86c51226 0x384c65282ce9c27 0x1e043bb82910ef6) (w 0x15c3c186331bc2 0x382c07d8e0d0f0e 0x28f47058e0f147a 0x28f62438c3a81f7)))) (q (q (q (w 0x329640183bb08c1 0x1eda705c5eb11a9 0x3243cd4e0d8bd6 0x3c008835e9c1f) (w 0x1182709c37d06f2 0x2c59c801106c6 0x17ac45c4b39801e 0x385e0c9878e9c2b)) (q (w 0x119a70cc03908d9 0x384c231435d86ba 0x1641c4890e9c37 0x29142a28b368713) (w 0x100c204849f0a42 0x12a41fa8bf30ff2 0x15cc480815d02c6 0x10263d4830d035a))) (q (q (w 0x12a642882af102d 0x15ce60784191745 0x33f2480c1050711 0xe0c5f24b37888a) (w 0x30ce6198cc49747 0x2b2270ecc1d0e65 0x387e6078823147a 0x73c2238ad50e81)) (q (w 0x1c0427987f51b6e 0x17ec4118ac90a56 0x1c37d4701981e 0x271465d83fb0702) (w 0x9546ae85890b06 0x122463188748df7 0x111c1b04ad58c92 0x11741cd83751c43)))))) (q (q (q (q (q (w 0x153c24683cd079e 0x111c55283629c47 0x117423180250bba 0x388e2a7848d1c46) (w 0x21bc39181dd0df5 0x16946ff848d0a92 0x30aa37dc6471b86 0x1c8e323830d12b6)) (q (w 0x21be42d82c9100d 0x256e2448dff15a9 0x1e5a56aca811035 0x31026ffc7ad09aa) (w 0x5fc16a8e0b0bd6 0x16ec4f589929883 0x784294859b0b5e 0x4bc1c183ad1016))) (q (q (w 0x1a3c488872b08d6 0x1cf439987390bba 0x1814607853f08ba 0x38346e088d50942) (w 0x32405e84651882 0x1e3a235c3a901f6 0x1f04318817f063e 0x135431b82e70b5e)) (q (w 0x14fc30289891a66 0x11ac428879f108a 0x1e82235c0fb0192 0x11ac41c885f1b82) (w 0x213a235c0fb0192 0x264e3da88d31b82 0xb52620cdc11bfd 0x17846ffcbe903c2)))) (q (q (q (w 0x310425087cf08ba 0x2f469483a908ca 0x13543e04c4181f6 0x3d40808c41108a) (w 0x324694899308d6 0x334619446b81f6 0xa6c14883590182 0x1b3c60d8325020e)) (q (w 0x5fc6bf8c0f0e7a 0xc7c49647c18a12 0x16bc3e186cf0c62 0x303c69984d50e7a) (w 0x264e31b860510d6 0xc7c53585af1a65 0xb9c4c987c11262 0x33123e0c9890c6e))) (q (q (w 0x349c60d829b064a 0x1cf439986cf1222 0x1f0446a885f181e 0x33406485091c1a) (w 0xd6408380fb0182 0x17ac47c47c18522 0x11ae2358d290f82 0x13c4263843517e5)) (q (w 0x1743af81ab0ff2 0x1f2c347885b197e 0x18dc26a873d0812 0x22b445b849f181e) (w 0xea423588b90f52 0x32405e805708ca 0x28f443a440981f6 0x1e9c31b846b890e))))) (q (q (q (q (w 0x370441f449f8f5a 0x3ec05e863708d6 0x264e3028dd88f83 0x382a11cc239133d) (w 0x2f4064849f0f82 0x366a204c40901f6 0x127e30288571b96 0x177c2f08ca504f1)) (q (w 0x9e60f0855317d2 0x38546948e010811 0x1b3c5b5440980ae 0x3c3bf8b388f83) (w 0x134450d8589098e 0x2f47058a53133f 0x15c70a840901f6 0xe3e209838e8813))) (q (q (w 0x5c2619c0c91c19 0x37fc2318d53004e 0x4044df8bc4804f 0x21ac20c80270fb2) (w 0x17845e985eb11f2 0x11941d484a108ba 0x102461980bd09ce 0xd14123402781f6)) (q (w 0x16bc0ee8253012a 0x2f120b8c1991a76 0x5c43ec8b6b12b2 0x64c493876b102e) (w 0x21444358419020e 0x2f401385eb11f2 0x3ec2048c3317a6 0x188c6d58594804f)))) (q (q (q (w 0xeec1b78ca913d6 0x1814230845d0fea 0xe41c743bb8aa6 0x11741df83ba871f) (w 0xe3c49b43bb88c2 0x25e43998911178a 0x41c4fc438f8e76 0x5840b68a8a877f)) (q (w 0x21c15389eb02c6 0xd843d2862b0b5e 0x200c61285230736 0x17842ee8447088a) (w 0x127c0f085530776 0x1cf41c78d7a810f 0x1194043881682db 0x17ac01388a7017a))) (q (q (w 0x2f4c16880fb1866 0x15c70a80fb1866 0x21e3698c9c804f 0x21443ec8c1d05ce) (w 0x264c18f862110d6 0x18d43cc8bd3093e 0x3242f587b70c0a 0xb3a013c02701f6)) (q (w 0x383a1c7c7230df6 0x102631982b7093e 0x19d22cac9930f59 0x13ac192870f198a) (w 0x188417389310712 0x1e8452681070c0a 0x1e7c3d384191a52 0x33406485090f6a)))))))))) (q (q (q (q (q (w 0x37844c983590182 0x2f44ad86330b2a 0x18146cc86c30192 0x1c6a2cac4090c66) (w 0xb2427587a10f82 0x1e9c3da879b0832 0x2c2a361c7970302 0x24c43668d1f0d36)) (q (w 0xc7c3d0892d1bd6 0x1b0c2a487990c86 0x1e9c0c083890cce 0x1ecc3d687970f3e) (w 0x217a1c4c3bf06b2 0x1a6e3e788451652 0x13961e983d709c9 0x18cc5ea85af1b35))) (q (q (w 0xe3c43846c38c0a 0xb9c34d84e50d86 0x16541c48bd30c42 0x18143198de10812) (w 0x32405e846512b6 0x9c07d80c1019a 0x9c15b88068713 0x216a204c38900ae)) (q (w 0x262462982e71652 0x216a2cac60500ae 0x1f2c3f3869b9a52 0xeb459a46fb80ae) (w 0x4bc49b84eb0072 0x1b3434689f312f2 0x165445681810df6 0x1f2c08084091082)))) (q (q (q (w 0x15c1c487a91782 0x30406680c90a12 0x3672013c02701f6 0x46408e87411b6e) (w 0x15cc41187fb04f2 0x46641980fb017a 0x13544148189109a 0x9c41a8057104a)) (q (w 0x47469482d0823b 0x1e645af8c20823b 0x20d213cc6050c6a 0x2f4c40e81930232) (w 0x20a413c811d0f3a 0x9c02b882509aa 0x4743ce8bd305a2 0x38645774119804e))) (q (q (w 0x9346e086b30f3a 0x32fc40d83230652 0x244464e834f06a6 0x1cf439986dd0d1e) (w 0x207c41780bd1c3e 0x5fc4c482e70202 0x15c4128d29103a 0x4744cf8832823b)) (q (w 0x209407d80bd14a6 0x4643df883500ae 0x48c153411d804e 0x200c291839b0c56) (w 0xeec2f085dd088e 0x48e24f81e10aa6 0x4041938e1d0e01 0x27446128b368713))))) (q (q (q (q (w 0x17ec44a84f30fea 0x1e7405f80c702da 0x154c1c4881b0246 0x20742b988230ff6) (w 0x2f428484651a52 0x20d402b882501f6 0x1efc08e88290302 0x48e01388330232)) (q (w 0x306417389311035 0x34a442b8621103a 0x47441481810c0a 0x168431a81190f7e) (w 0x9c0918799063e 0x20ac29d85ba8233 0x33f438a858d0e56 0x29ac26d859b09d6))) (q (q (w 0x184449e8c210af2 0x1e740c484190c0a 0x9e46cc89931066 0x378441185f909c6) (w 0x327456a411d8c66 0x34a4310881d05ce 0x1c6c36e86330c0a 0x3784411841909d6)) (q (w 0x4743df81810c66 0x209408c895b1052 0x9c07d80bd00ae 0x1c3c0a58a5a8247) (w 0x207460e879d0da6 0x190c18f881b071e 0x20cc2a4879901aa 0x20a408e87bf0246)))) (q (q (q (w 0x9c412811912b6 0x35607d80bd00ae 0x382208cc1991a75 0x12fc4ce411d81aa) (w 0x1b0c27288708247 0x5b631986051326 0x1ac4330810d08d1 0xd4c1908325049a)) (q (w 0x1c3c36e8911069e 0x3140c684eb0e36 0x26940b6876f01a6 0x18143c6829708ca) (w 0x10643bb89cb0ef2 0x2f44ad87870f22 0x18cc6f0878101f6 0x35402b8783023a))) (w 0x314694877a818b 0xc581aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11438305440071300866067),(2,207993875794555023565875363844),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(19,76473081297118850762317849),(22,1153060607123431581),(33,12617964789824101752839),(38,972895731106242695),(41,59847953106111429574983815),(43,16979255381),(63,578524555094182224912445523076310490021892),(67,15200409883701489688601),(92,117661972979867),(93,959367336615452819),(97,1026930677478531177),(98,9335133492213275885655),(103,1080973873006977129),(106,9335092931777203462169),(112,6936696433977102311557),(125,9335092931777203462164),(132,1396163717401862163),(138,689133764974657566),(140,9334836215053907296401),(142,9335169521010294849623),(145,17614238568165740544017971682778382365),(165,11806335077677747380245),(181,10551830374376292950030),(184,76473081247583107850338449),(185,4612122917624860639254),(193,711654512695975969),(208,725166955476254736),(218,1315106070263537668),(219,14647012062339038109700),(221,1315106069726666756),(222,11437373174605322436639),(223,1139543209829449917),(230,1080994217999040653),(235,1324087980348203014),(236,1324114368627269638),(248,1139543212379906217),(251,9187550532977523703905),(257,1769972931565568044),(261,1585335794820947993),(262,11437373169105750794247),(263,12483674284),(265,96725429056282854917668884),(267,126034501461787381667758092),(268,596758434119240263244606505128),(284,111229919670200759126196271),(288,70126220951332925597876358),(304,106115355779217),(305,633898145016036473604085645471),(306,8892145892378008592529),(310,626470506219228780348556173457),(315,98966248038424),(316,139104396042399),(330,19647332212727234408218646),(331,548888),(341,10268098612),(344,10268180534),(367,9298023808193998979227),(370,619038331847659695132846284983),(382,106115557081245),(388,8781695141208258961583),(391,103915996954781),(392,1153060609002479789),(396,116560313163828),(397,1135012671898681500),(398,1153058409375506585),(406,981897982156275784),(407,12953575596),(408,1153060606720876727),(409,8006697641899207491636),(410,1013428677374386336),(412,116560313131092),(413,12819292332),(414,1139543212379512991),(415,83567179104280),(416,140754267127919),(422,11806479219254303899693),(428,1491011),(429,118211795656857),(430,22951944259),(431,108311694327940),(432,109411205955716),(433,116008275722372),(434,124804368744580),(436,12544240884268099248148),(438,11953940565911115702276),(447,954875284611965060),(448,1026932878649892996),(453,262474421489161483201370275844),(455,344407132433991237691696971630080232161377),(457,8781695141206782714022),(460,8043748802220925706372),(465,963883583378350214),(466,1076488417469587590),(467,1035945575865442438),(476,257515709381282286892631638024),(478,72544293960492768682025108),(479,819741999438700567),(488,15053020595190753755202),(490,112709740839044),(492,113809252466820),(494,9298244508218461790415),(495,120406322233476),(496,77380587593325485431103688),(499,193520556679200),(500,1040442028197036164),(503,4868332964281059952614886513688712),(515,315820256148460409418912161107197832716433),(532,9150598490336890331256),(539,72845344589573134576918664),(551,981902380739747986),(565,77380587588825184137191572),(595,8560320698775210991749),(596,136352394838070),(597,108313439338637),(599,15089945617330784911409),(603,1265568125979009046),(626,123159665287326),(634,15436906723),(636,9445872506201884500164),(647,495453140528324681),(648,13208377720715449131055),(649,108209708009455643145977862),(652,3088737),(653,9187550532977523704007),(654,125356406186036),(670,1035953272043544681),(696,1441256888481579040),(697,544997683828957216),(698,123709488275652),(699,1031443076219117701),(702,309519165997544756919495245870),(704,2271899778577775274351287710793772),(715,1135039063399170220),(716,864759305693069376),(723,7564011834922329342097),(729,9445872508401847091374),(736,13577744987886713684072),(737,7464553207366021465375787568341009),(742,77380144857964065217847501),(775,1017933926738911410),(780,39881383643390443131807643919503704200),(783,1035953270701367401),(787,1157556511042060466),(799,7859218307239346413620),(801,1139543212447031489),(802,4169401060404111065105),(809,1121528813937500375),(813,1751936540138848260),(814,138555176222805),(815,1769950938648330244),(816,1787965337157812228),(817,1261090910939324436),(818,1751958533056086060),(819,1823994134176776196),(820,1842008532686258180),(821,959366236768223379),(822,29319845686888028522807328),(823,136903627808916),(824,15302197373),(825,3547445),(826,227052842434582),(828,3252489),(829,3318029),(831,3481873),(832,3252501),(833,123709488275589),(836,8560320698775009263749),(838,3514649),(839,3547417),(840,3318043),(841,3350811),(842,3416349),(843,3514653),(844,3547421),(845,1139537713545510976),(846,3547423),(847,19647258394216945212899336),(848,3252517),(851,3252519),(853,3350823),(854,12876304794493026664514),(855,14942340130748496445506),(856,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(859,3252549),(860,2271773491464582780496249394085892),(862,25300754502),(864,125358553669716),(867,136902151143476),(868,138555175731253),(871,3547447),(872,70126147164364328548991125),(878,3547457),(879,3318085),(880,3318109),(881,92368775725188),(882,1013429776952729733),(883,139104395583647),(884,3023177),(885,10367538587771379171336),(886,9445872495206566863053),(887,14610298737421724516418),(888,1026900988382969956),(889,900800198816596040),(890,954843394345042004),(891,981897982156210240),(892,3416405),(894,3449175),(899,20605184100368234344513846969725632540),(900,1134987379439861884),(902,1080944183911415920),(907,16711360564),(908,963850593599782998),(910,3383655),(911,3481959),(914,819735405523927094),(916,29319845686888028388589600),(917,3481969),(918,1035908187637710950),(919,3023169),(920,684627416702812184),(922,3449209),(923,1044962122310148135),(927,1008926177124515936),(928,810728206269186100),(930,3416445),(931,657604719426961424),(932,72845455238512379174199438),(940,1697874653382623252),(941,8892371098750474723463),(947,8486529173794392449040),(953,954875284611965093),(958,138554573168781),(959,1013427027636813958),(967,4464580475937247166496),(972,139104396042430),(977,125908511531209),(978,1117012568181407864),(989,10330568530181138620436),(994,77380144848956864486310063),(995,711649014467035166),(1002,1540287703248191495),(1006,9335137996365679403184),(1007,139103590424767),(1008,76473450461700404931903518),(1009,4848070369274782622717381442863238),(1010,70126220906302428560302216),(1011,1396163717603188767),(1012,616563963369094323334083297414),(1013,1031441426146336915),(1014,13208413752811003355174),(1015,62870599741582824055120008),(1016,62870599741582824055185553),(1017,188022327271449),(1018,1031441426750709908),(1019,76473413554725100480798930),(1020,1153045214162182304),(1033,1085493418036633764),(1040,3800421132488084480022),(1048,9445768893167710289948),(1053,11806353092076257116189),(1054,8486529178192438960152),(1066,1031441426146566297),(1067,17181941933),(1075,1139514621720789020),(1079,136903425425472),(1080,9445872513900076630220),(1082,77380587588826833606058132),(1083,70126147164355531113824388),(1084,139103321890973),(1086,125358553636948),(1088,15302557817),(1090,8486403092793753395252),(1091,70126147096801536703266948),(1092,118761551470739),(1093,72846340934460285912645768),(1094,1153060604975890604),(1096,1116972980930379896),(1098,8855464075059792781364),(1104,124809201172684),(1105,8449424029661579591814),(1114,66527433515030),(1121,98962489376798),(1128,5608368697541545656344),(1134,123708480487454),(1139,1080990369707925609),(1143,77380587516763741875585182),(1145,8560329705973257527431),(1147,132506655170758),(1151,11806208974138932191261),(1152,391853301903335431),(1153,136354543009912),(1154,8855473083358559150134),(1155,139105000063037),(1156,2892057),(1157,227054990180374),(1158,154487222747158),(1159,3210048738393241862152),(1160,3383639),(1161,3383607),(1162,1265545583842869270),(1163,154485544902678),(1164,2287643980713353723924),(1165,3136239256746529644569),(1166,10330568524683647590420),(1167,594282855571058041966338416809),(1168,8855464076159304409142),(1169,1265559328744988697),(1170,391830761445179412),(1172,138552693194805),(1173,9445872506201884500116),(1174,1396163717401862175),(1175,17181941996),(1176,26296534932603932728623129),(1177,15680241429891399680048),(1178,7969952822025367494789),(1179,1540278906014392345),(1180,10268639296),(1181,16980582636),(1182,1062948476428419124),(1183,1157562001754161216),(1184,10268180532),(1185,8006751685094735937600),(1186,977347095474798616),(1187,977347096280104984),(1188,16980123836),(1189,1013427028241064089),(1190,17181941948),(1191,141303955292224),(1192,9335137994714801275044),(1193,9445597725044983496768),(1194,1153060609002373220),(1195,16980123829),(1197,9335174024612942618772),(1198,139104932921560),(1199,226505905537056),(1200,8560320698774472663204),(1201,235851754373152),(1202,176478126473248),(1203,141295566651456),(1204,34155954870289456265691158),(1205,9335137996365948010692),(1206,8006751703236677795904),(1207,8707894651363880632489),(1208,194069641347094),(1209,1026940575633997924),(1210,69520614082128731253170208),(1211,8560329705974398525606),(1212,3514721),(1213,31435871731116695655464968),(1214,8523368657784919367830),(1215,8053587992),(1216,12147228696),(1217,972894631594926281),(1218,10268639284),(1219,1080990366486700137),(1220,16980385980),(1221,138548666081304),(1222,689132662241525788),(1223,972894631259349140),(1224,9445818456958035034265),(1226,756688860037677108),(1227,1153060609002873020),(1228,4169401057655868932128),(1229,8855126288044705611828),(1230,262470492037476332793191841836),(1232,968384434159108228),(1233,42041703709560324840048536948695081105),(1235,9335174030110768922792),(1236,1153060609606459549),(1237,1153060605445677230),(1238,8560262140434176327816),(1239,3416373),(1240,7969952819276588228755),(1241,8855464059666629992472),(1242,14610298723676822274079),(1243,69218862391239811863486612),(1244,7895931627206777421888),(1245,4464580475937112850464),(1246,27716673558),(1248,138551350526005),(1249,65289410566464070132859025),(1250,76473745654672370307825840),(1251,138552692867125),(1252,8560320698775009566884),(1253,136901479825432),(1254,116561117970485),(1255,136899398647832),(1256,9335097462319832735945),(1257,711652310518341665),(1258,391851654850732063),(1259,1589806406750928928),(1260,3449161),(1261,4361245458677495051804528760528904),(1262,257520848017045989606123896840),(1263,5829855722268025618455),(1264,76171182117838041390874820),(1265,139100905971886),(1266,19647258394216945212899348),(1267,9335097462319832735908),(1268,1139534964633067667),(1269,139100905914525),(1270,124259512500402),(1271,15302197333),(1272,1126024165750956215),(1273,3514711),(1274,2810167),(1275,1139534965237235890),(1277,116558433525784),(1278,1585329197751541792),(1279,3579082717203660242976),(1280,136903560536150),(1281,12987016787981905764384),(1282,16845750444),(1283,9445818464106941358256),(1284,1153058409375523029),(1285,138550679355445),(1286,1121515618522431560),(1287,117661167575174),(1288,3579060201952221798408),(1289,3210048754887929675798),(1290,136903426220116),(1291,11806479192864883712025),(1292,118761551708181),(1293,16980517093),(1294,1585329197751148561),(1295,8855198339041673674776),(1296,1040433780048076967),(1297,6936818032816711508108),(1298,136901277777972),(1299,124258908332179),(1300,70125667467947571225632921),(1301,34156213174255431157678112),(1302,279807093712985204193264795680),(1303,13023869734385554604100),(1304,1157562008733712484),(1305,141303955292272),(1306,12080971861),(1307,125357210992693),(1308,62870636590033324993511560),(1309,1117016416337518712),(1310,1031448024021803156),(1311,279805883643345844957060694033),(1312,8855473093254163800136),(1313,900799097895395409),(1314,1085494518957596873),(1315,34154847921516098097430545),(1316,29319845686869884097691656),(1317,9335097462319832473764),(1318,864776896871931929),(1319,3579051193653321211912),(1320,7859159740101816459411),(1321,16980476129),(1322,3210048751038095368212),(1323,1008874492694888500),(1324,810716110164623412),(1325,1585320401322631193),(1326,1396207699544694809),(1327,3449113),(1328,215421214167837361072901398536),(1329,136904231526496),(1330,19647332181193240051105812),(1331,11437274089914821238809),(1332,10330505461644010881029),(1333,140754468847806),(1334,3579060207452397240342),(1335,136902084042816),(1336,7379409246058533036055),(1337,16912810037),(1338,1153058409174278345),(1339,1031443076219043973),(1340,693310805048222702762715193366),(1341,1126024165952250003),(1342,7859137221553789517971),(1343,138555176706172),(1344,136901480054836),(1345,123159530176565),(1346,99136086640974748803276808),(1347,62870636662092569238446216),(1348,1121523316177813670),(1350,6936754982421794029713),(1351,8523413684433733386406),(1352,972895730301067411),(1353,7822131103828367581207),(1354,9445746394416463552672),(1355,4464580488032411901977),(1356,132506655170726),(1357,815247201609703581),(1358,138552693194873),(1359,16913170553),(1360,9445872513900143747260),(1361,8855401035659521876039),(1362,1044962122310688903),(1363,968391031027835033),(1364,140753462124734),(1365,633901773896658352168423325856),(1366,1067447680156934276),(1367,62871559003799854343397511),(1368,1017928977191755954),(1369,132506654875825),(1370,72846304040972138493558920),(1371,139101174472878),(1372,1071984270167023814),(1373,72846304040972138493051015),(1374,8412616104406569263134),(1375,1080989268317249641),(1376,8855464092651978825812),(1377,1153058409375506633),(1378,16913301625),(1379,7379517371482253041727),(1380,15302295673),(1381,5192923331761425261497769799622866),(1382,1117003217701371920),(1383,8412616116501197168692),(1384,9445872508951535845545),(1385,106389641527147772022104089),(1386,136901277696052),(1387,9445818463007429492817),(1388,123314603042287727034376258),(1389,1130522268155822230),(1390,911200342696349283335164002352),(1391,1657386792460812336),(1392,1396149973036507155),(1393,1117010918913966200),(1394,17181941869),(1395,14905446628856040898589),(1396,972894631594729629),(1397,1117010919383703672),(1398,972894631594729605),(1399,14942159953224739758086),(1400,62871559003799854209179781),(1401,7464543298107294409687738402742352),(1402,1085497268072390852),(1403,15975159608603635302422),(1404,968391031363379357),(1405,9335137995816191828137),(1406,118210385412126),(1407,42540427871885339337343057334399934489),(1408,9445818460808339390640),(1409,168797668150216573936684183442075429158916),(1410,8892375605650314944687),(1411,9445872479811256221844),(1412,9150490364358582894712),(1414,118211795779732),(1415,118209714241566),(1416,108312969494662),(1417,11806479192865621934111),(1418,139103389237426),(1419,140754468454511),(1420,968391031027835037),(1421,8560329705973458739335),(1422,16980517052),(1423,2398355985748178763798),(1424,139104395632813),(1425,981902380337037398),(1426,7969961829224622252167),(1427,34154847921514998585786385),(1428,3210026235790281138201),(1429,15827585656013958856718),(1430,227053312335894),(1431,9150670547930928717944),(1432,436899747228540953),(1433,574468863618817452035002777672),(1436,68916815457829984342179988),(1437,18740379517029239962648584),(1438,118211727753246),(1439,118210922348574),(1440,1121528813937418453),(1441,75264155684704446714396840),(1442,139104932954300),(1443,154487893917728),(1444,3579028655863706583048),(1445,959366236432547868),(1446,1157552663086809254),(1447,9482671416008282546342),(1448,959376134184804486),(1449,8560320698774741164228),(1450,70125667467947571359654023),(1451,7969952822025031950483),(1452,65289669010057028514799751),(1453,140754468872397),(1454,62870636662092569238446220),(1456,53198639737299335484866695),(1457,136905372795096),(1458,7895918079571503816727),(1459,10330505461644010897415),(1460,11806479192864883843104),(1461,1396151622303997977),(1462,1067478469435760772),(1463,1396172513696210991),(1464,75264155698215245596508328),(1465,1121527164670107874),(1466,68009936571616385723310228),(1467,188022327271455),(1468,1585320400047513617),(1469,15302197301),(1470,1035945575395221638),(1471,15302295720),(1472,16912810085),(1473,126458200121478),(1474,15302197369),(1475,16912810105),(1476,14228455545),(1477,16644374653),(1478,1139548160853377249),(1479,16644374613),(1480,1153060609606951141),(1481,4058752127208035762198),(1482,16912810069),(1483,14228455549),(1484,16913301672),(1485,756688860038013012),(1486,1134999471584419869),(1487,436899747228549142),(1488,1540357527672905801),(1489,1540340479806595097),(1490,1080989266169765993),(1491,139103724642493),(1492,227056064061513),(1493,111225344855152483302383633),(1494,7785431306752970793092),(1495,14228455477),(1496,15302557864),(1497,14228455525),(1498,34155954870289455863037974),(1499,1035937876733272169),(1500,1080956277666685031),(1501,1139548160047677613),(1502,12080971897),(1503,8892375604550803300525),(1505,227054990057503),(1506,1585320400517603359),(1507,1085497268072390820),(1508,1121526065091354820),(1509,22952468567),(1510,972895731307823254),(1511,1121515618656649288),(1512,959366237707739270),(1513,16980123805),(1514,1121527164602982497),(1515,118761685950660),(1516,1121515618656649341),(1517,1031448024021876937),(1518,123709488275604),(1519,1540287703248609302),(1520,2150098845719631791801134055735300),(1521,77380144848956865694474416),(1522,1540278906014588953),(1523,1126026915805282482),(1524,824256599485046934),(1525,2695489),(1526,118761551708293),(1527,62871706577752443885592712),(1528,7084369445413185912855),(1529,981901280825409620),(1530,12986944727638283100185),(1531,1139547610426384585),(1532,1085495069048881318),(1533,10330415389651731947542),(1534,10330613566177009647636),(1535,1153058409375604949),(1536,71335183677961894102401192),(1537,11806208971389683367967),(1538,5132016674271801893052489774858372),(1539,1153060606586691772),(1540,626467786025566774630070681732),(1541,1135039063399170237),(1542,1040457421293019305),(1543,206716307120201),(1544,972894630990553221),(1545,981897982155882520),(1546,1013429776953188487),(1547,1080990362527146057),(1548,1153060608801169580),(1549,1396163717401862169),(1550,1860034479021023257),(1551,117112149426308),(1552,1153060609606541486),(1553,16980517069),(1554,1044962122311262409),(1555,102266796662933),(1556,10330415389101976133654),(1557,1153060608667033757),(1558,227054990057497),(1559,1540278906014343187),(1560,8449581680390569533588),(1562,1860034479557894169),(1563,136905372786914),(1564,12618036865012607426579),(1565,1031443076219478164),(1566,262463237744553761983627837444),(1567,8707908163812835532964),(1569,9445818456958840676512),(1570,626472621248932607867834925080),(1571,136901345738806),(1572,3210048738393241862164),(1573,972895731106570390),(1574,193528073035808),(1575,136905372664009),(1576,139105000169660),(1578,16980582588),(1579,1153058409308422345),(1580,188022327025683),(1581,1585320401322909727),(1582,1612420065218322502),(1583,15200409883701489688605),(1584,1153058409979633880),(1585,1153058409308528856),(1586,279805884528888644087987830792),(1587,131957302001805),(1588,1080994217999245484),(1589,11806353092075787255839),(1590,2547999),(1591,292764214429433881),(1592,1139547610493411541),(1593,1139547610493493461),(1594,1153058409375523017),(1595,11806208975238779363357),(1596,9335137996365948010660),(1597,139104194404535),(1598,8707908163813707849909),(1599,77380587629365827322159252),(1600,9335137999112780685444),(1601,10330505461644010897425),(1602,14905446628856175190060),(1603,7859258841836291530886),(1604,77380144857964063808102545),(1605,968391031967555785),(1606,118211795853513),(1607,1396163716931960851),(1608,118211795460249),(1609,72846340893922941463986312),(1610,136354743689336),(1611,4058752127205888016406),(1612,77380587521266241387331744),(1613,77380144848956864553558185),(1614,11806208974138932191257),(1615,9335097462319832539309),(1616,118761551274131),(1617,8449581680389965119635),(1619,138555109965944),(1621,1010265462141191375150966652960),(1622,125359358943328),(1623,138553498476640),(1624,138555109081189),(1625,138552827387990),(1626,1080973868241920017),(1627,15089828501747556081668),(1628,188022327074841),(1629,124808865546388),(1630,10330469432297236119560),(1632,977398225181523992),(1633,1121515609998917656),(1634,30830043577577798159613956),(1635,138555109081141),(1636,136354743648309),(1637,21763099804354644795244548),(1638,111225344864159682557190192),(1639,391843406298685460),(1640,136904701681871),(1641,9335079421528614609044),(1642,116558434082840),(1643,125354527105048),(1644,954848886466486293),(1645,9445746393866908999833),(1646,1067448230181314708),(1647,391830761847857172),(1648,391848903789715476),(1649,864795044384989340),(1650,8560329705974398263431),(1651,12987070831176964382751),(1652,959377234703098004),(1653,117111478493317),(1654,7969952820925856006277),(1655,584377824689863854081204355269),(1656,112162401148982),(1657,963883583378350217),(1658,1135026966690889852),(1659,1071984270166999175),(1660,1035941177684385894),(1661,5050894465311299326956853083291785),(1662,981897982156111924),(1663,1860034478551121945),(1664,1026940575633997945),(1665,188022327271443),(1666,22952861783),(1667,140754267521087),(1668,8892375604550803234985),(1669,15089914069593136472110),(1670,1540287703248461831),(1671,11806353092076257017881),(1672,1860043276791914518),(1673,279808000370424893023302664236),(1674,119860593524904),(1675,76473819441645366543745193),(1676,12819202207),(1677,34156213156237183216386080),(1678,1589788262325731348),(1679,14905446628856040955950),(1680,756690507694350397),(1681,29319661219429147404869652),(1682,9335137994714465509540),(1683,1540278906215915527),(1684,16980435137),(1685,141304224088176),(1686,725163654659670032),(1687,1040457421158785193),(1688,53199193144132843315757192),(1690,10330320810210796642311),(1691,132503634845865),(1692,10330568523584068886553),(1693,76470978278226308315119761),(1694,112163072237632),(1695,981897982155915292),(1696,1139543207547469852),(1697,9445872504003733766317),(1698,1153060609606459566),(1699,1062977070777655460),(1700,1324114369768120326),(1701,170437120548886),(1702,75564874335436931207626906),(1703,77380144830941916288123055),(1704,1000352269977598010409617891360),(1706,9150287705672744869909),(1707,7859159740101682143365),(1708,9335097462319832473769),(1709,1040457422299799716),(1710,8892375605650314879142),(1711,31435871731111196889497625),(1712,702645111263600673),(1713,1139547061341118584),(1714,1139548160853319905),(1715,9335137994716478873769),(1716,31133049917338538226163732),(1717,1121523315976298665),(1718,138551887568968),(1719,125357211492416),(1720,1661864000788758560),(1721,125356405858356),(1722,9334903780586948034588),(1723,136354743648341),(1724,10330505457795518857223),(1726,9335083949870810767524),(1727,136354542321694),(1728,136904768757976),(1729,11806425149670294937632),(1730,5111761501465225093730987721425028),(1731,136353133355128),(1732,123707138146334),(1733,574473699433001609407595872390),(1734,136904768757961),(1735,105565196853312),(1736,508960088569397265),(1737,11806425149670160703520),(1738,9150661540731674001528),(1739,42540427909027770981550462414351483036),(1740,1153060608331341983),(1741,1153060609606402205),(1743,1153058409308299417),(1744,140754468593854),(1745,16711688277),(1746,1153060609002537134),(1747,8377261639232542929594538867220535),(1748,72845197011121893276901521),(1750,1445703313302937625),(1751,9445872508951670038716),(1752,9150666049822886010953),(1753,8560320698774204096645),(1754,8560329705972452130985),(1756,8560329707623531487365),(1757,70126220757662196286144644),(1758,136352394838068),(1759,10330469431197724491796),(1761,1153060609002422429),(1762,626472924403076057561709273233),(1763,8264843959344669401113),(1764,810742502202318983),(1766,1153060609606852813),(1767,112163609108552),(1768,113263389245599),(1769,3579060199205053341716),(1770,76473450434697501014073545),(1771,4848070369274782622717381442863237),(1773,9445872513900076630225),(1774,7084410015749225414812),(1775,42041541452770861791971978035911262340),(1776,1153058409308397769),(1777,1265559328208117785),(1778,1044962122512392367),(1779,9335083938325132976273),(1780,3579028674007997480977),(1781,29319661151891647279530009),(1782,927853684095909912),(1783,136901345738776),(1784,1121495274603593780),(1785,767607452374289978878517755911),(1786,70125372315538792245166215),(1787,154485075001366),(1788,1042470337879146586326182313991),(1789,97019507005258390101475335),(1790,123709285892126),(1793,176477455179801),(1794,96723511441684222307713056),(1795,4516322870451773115206901572833039801252888580),(1800,1153060609606541471),(1801,1031444175731146949),(1802,136353669611573),(1803,36573843402994766265679897),(1805,8449590689239293083796),(1808,959382732462407812),(1809,9187518997333227937940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c3108ce31841 0x3142a48799071e 0x1e1c4e586330c0a 0x47407d80bd12b6) (w 0x31606a80570f06 0x2b2207dc24f0ea1 0x244051410d86fa 0x28e04980a08123)) (q (w 0x3a08ec5eb1121 0x116a0b6c3eb07fe 0x441c4c36306be 0xf84219800f0016) (w 0x122c4c884f10ff2 0x162c131438f8c9a 0x98e31086250c12 0x11721c0c38108b5))) (q (q (w 0x111422d43bb888a 0x6ee00f81ba87ff 0x36ba204c0c919c1 0x324492449f974e) (w 0x165608381890b17 0x8662c185410431 0x2b220cdc19b04c5 0x211a131c3071436)) (q (w 0x2a84564462b8bce 0x2e12321c2630c0a 0x181455086430576 0x179c4a9426384c6) (w 0x179c43046438c22 0x1bee48987e68d87 0x1c063b5805d114d 0x6fe185832f037d)))) (q (q (q (w 0x178a391c4450bc5 0x13d418b87c185ba 0x23bc2228a1b10ae 0x2db218bc6050f32) (w 0x309c13e84610012 0x18846cd83169007 0xc5e3028a6b0b52 0xd1a426c0ad18dd)) (q (w 0x31521a3c205040e 0xd8c3e049279bba 0x44005800f041e 0x1e6427184db09ea) (w 0x188461086e70c0a 0x2d6c3028a1b10ae 0x3cc23047c18dce 0x44005800f06c6))) (q (q (w 0x9f24a9c58d1c26 0x25662f184610166 0x116a4c8c6051c21 0x264e30e8bed16da) (w 0x4c22b0c5611585 0x181c70946eb8dd6 0x1dd24cfcb9115a2 0x8fc44649a5930a)) (q (w 0x1b3c6a58a6a937f 0x11b45c987030b36 0x20342988387020e 0x15844028def1436) (w 0x11840038b6c9397 0x2f420183a3125e 0x1a144df8bfd17f2 0x30dc3cc8da70bba))))) (q (q (q (q (w 0x2c84232880f0a92 0x41c15f8a6f0ac2 0x311c50d8def1396 0x272e2ec845a937f) (w 0x36924aac4f712a9 0x17ac41449f9956e 0x34dc3e2820e94df 0x160c2eb86091ab2)) (q (w 0x162459c47c58ab2 0x3402545c3e11256 0xe02568cb5b098e 0x1f144cf438197da) (w 0x2c2e24789828f8b 0x2cd624580e910e9 0x28a59bc36308b5 0x2902051c3df00c2))) (q (q (w 0x2cd45644a41982e 0x2d7e2f388de9673 0x31f25d3c0b101e5 0x2e444cb89a70bae) (w 0x2aaa4d3c5550b06 0x122443a81370c0a 0xe062ec83809557 0x18943108b6d1395)) (q (w 0x2925e0c28b01e2 0x12ac0d980250816 0x1fe426985c716da 0x2a2c4958463084e) (w 0x1bb41c0440b8622 0x13ec4e544ab9bb6 0x13e22e3c6250c42 0xd8a27cce1312a6)))) (q (q (q (w 0x17646e6892b801e 0x13e422d8ca10aee 0x171c63944f99c26 0x378c3dd45c78912) (w 0x14d44314a8b864e 0x16ca60bc86910b2 0x215c0ab8ddd19c6 0x24445d14c219312)) (q (w 0x4bc0e786850a4e 0x223259dc1071676 0x16a46e24ba38622 0x30ce26d8972984f) (w 0x2c72620c4e31ba1 0x6343c78c5385ce 0x1e64016831f0f2e 0x2af63e987bf157a))) (q (q (w 0x2d6c637c4e319f1 0x66e186819a98fb 0x32963d881890f15 0x1054654c4bf09d9) (w 0x4ec2238bac997f 0x255c3214ce188ba 0x33ac6704cf98b6a 0x43c1af4ce1891e)) (q (w 0x123c67084630226 0x44e0cb810f99d6 0x1ebc680c0e5021d 0x6140c687890fa2) (w 0x30ca699c1750326 0x1bec62f4c3389c6 0x211c61987d118bf 0x2e8c17385a91832)))))) (q (q (q (q (q (w 0x2ef2590cb21163a 0x25545c24c33860e 0x352e0638b0292ab 0x1d2a6a9c1891239) (w 0xf1a6bdc76f0316 0x367624780771a0a 0x2ef26d2c3870d79 0x369e0c6879b005a)) (q (w 0x35d2619cc330ffd 0x25243ff486790ce 0xdcc6ce4c339866 0x123c22d4d7590b2) (w 0x272c3104d9d86e6 0x25062f589409397 0x20126d5c9551029 0x17ac3fd857310aa))) (q (q (w 0x148a6d7cdab170a 0x13cc2d78631047e 0x8fe2958bb9101e 0x136c65d8d7d1a29) (w 0x368414582890f7a 0xc7c39989111972 0x278c11f878f0bf6 0x15cc4028373177a)) (q (w 0x36bc3ba860505ce 0x36ac6198b8512aa 0x202c4a68c331b4e 0xd3c1268c84847f) (w 0x15cc402494d86a6 0x2b9c11c862292ab 0x6344dd8d0f05ce 0x4c400b81508473)))) (q (q (q (w 0x2ef634c868f018e 0xb9c357841715b9 0x2b760c689bb0472 0x2a2619c4171951) (w 0x214030800f0856 0x58c52881450dc6 0x186072815d01c2 0x6645788aaf0dc5)) (q (w 0x1940f2805281c3 0x355c10d86e304de 0x9244dd82e70c46 0x6643fe8a7d01c2) (w 0x1ef41c180f5020e 0x103465c846708d2 0x1e6c2b984eb100a 0x64c1a48605102a))) (q (q (w 0x3860778cd280a7 0x33820f2c6ad0985 0xef4311426f9796 0x1e740898822877b) (w 0x12cc56e41138f7e 0x1ce4395873d0dba 0x33ac60446ad8bf6 0x1ffa53ec37310aa)) (q (w 0x2abe273823f0c72 0xf3a56ecd750ead 0x3942314af18a8a 0x203c2798a7c9813) (w 0x9ba53ec52b019e 0x123c6044ca981ca 0x286c40a4c0986e6 0x13a2670c573170a))))) (q (q (q (q (w 0x33844024d758966 0x1d1c20f870c9b4f 0xe0c1e3807700ce 0x215444384670aae) (w 0x13ac2068ceb1b3a 0x1cec4bc87331222 0x19e3f5848f06e6 0x1de2738d2b047d)) (q (w 0x17ec5c280671b4d 0x1ed40cb8d0080cf 0xe458143c78fae 0x32dc6df812f08da) (w 0x267470b82d9177a 0x8e4125824d15ce 0x20443ba8ad90d5e 0x1cf434786dd0c22))) (q (q (w 0x30cc6ba87390e56 0x13a4399891106ba 0x1cec4bc84eb0826 0x2abc03b86050bf6) (w 0x14c3a8423980ce 0x1ccc4888aaf0eea 0x107c2da823900ce 0x1cec4bc84eb00ee)) (q (w 0x8645d040538bf6 0x2e1412d80610626 0x20142fd87331222 0x46404a8175021e) (w 0x1ef40c6879b01ca 0x14c0ca8751030a 0x1ac60f4061955e 0x8ec709861908c2)))) (q (q (q (w 0x2a3c27184db03d2 0xe0c1c3880f09e6 0x82404a80610d7a 0x43c08c8805040a) (w 0x1e6c3de875101ca 0x5d42fd8b8509ce 0x14c0ca818d030a 0xdcc6744061955e)) (q (w 0x64c030877480cf 0x8fa029caaf00a6 0x29f2030c4e70c6a 0x14c5c280611772) (w 0x178c14387f480d7 0x111c222892a80ef 0x27446128db300ee 0x18142798d5b018a))) (q (q (w 0x1845dc80cf101e 0x14c2958b8500d6 0x186327826280a7 0x15cc035c5eb1065) (w 0x12cc56c4077857a 0x2b2210cc4eb09d2 0x1bec3214239857a 0x96e55e87c2847f)) (q (w 0x8fc12d827918f9 0x1ccc1d48ba90bd6 0x96e2fd85b50472 0xf32131c2c10f7d) (w 0x123c03d85651a0a 0x1ccc4888b5b1b9e 0x96c2f5823f04c6 0x16d411c873300a6))))))) (q (q (q (q (q (q (w 0x1cec4bc84eb081a 0x207213cc6350bf6 0x18d412d428799f2 0x2634160811284b7) (w 0x14c02b8287031a 0x96c31a85eb047e 0x8e42fd873304f2 0x1fc469d423f8b6a)) (q (w 0x8e4361425b81ca 0xa1e2f582aa84f3 0x32a43cb423f847e 0x340441f42ab8f92) (w 0x20ca321c2b50f3e 0x21562f587f18582 0x29f611f80530ae6 0x1e9a547c3c71149))) (q (q (w 0x43a557c75d04b6 0x208a087c8a51336 0x360a137c26f0582 0x266e4a68ae7064a) (w 0x3a44178abd8d5e 0x15c087841304de 0x1d4a087c125052e 0x6743f8841f0582)) (q (w 0x14c6ba8263021e 0x9ba087c3e709d6 0x2634547841f1a5a 0x9e437d85eb021e) (w 0x1b74029805714fa 0x8fc39989110e7a 0x17ec39d897909d6 0x8fe2f3889c833b)))) (q (q (q (w 0x20fa0cec19d050d 0x17ac4c64263856a 0x8e40c286c284df 0xb0440e4297833a) (w 0x2212361c18d0bd6 0x1efc3ce875302e2 0x1af42f58a7d8582 0x8e41d482970d86)) (q (w 0x9e40ca85fb00a6 0x3a45644297833a 0x2f2c4e14297852e 0x3a46c746c390b2) (w 0x25b43e187570d86 0x24440c6817b0316 0x1e820c5c5fb0e66 0x1b0e42c87c31a02))) (q (q (w 0x123c03d8bcb0275 0x62c1378053047e 0x17ec399891100ae 0xa5c0ce81750472) (w 0x166403080768277 0x1862b986110df6 0x215203bc64f1935 0x4ec02985731436)) (q (w 0x363c16380528317 0x6760c680530582 0x286c09d418b8316 0x1da412d87d68473) (w 0x106c69682390f6a 0x13ac2b98061081a 0x1cec4bc873300a6 0x62c09d84f70bf6))))) (q (q (q (q (w 0x263453e86bc80c3 0x2f0c4a081950bd6 0x14c02b818b00c2 0xa1c1d485fb0e66) (w 0x20e4154881c80c3 0x25b41b98a288317 0x15642c1807710b2 0x96e2af83ce847f)) (q (w 0x287c4528373091e 0x17ac411426f824a 0x244456e82bd050f 0x25e4275840d0e66) (w 0x18409d85fb0e76 0x123c03d825a852f 0x107c14b425b86e6 0x18402b823f04de))) (q (q (w 0x25e4275840d04b6 0x14c09d85fb0e76 0x286c2f5810e847f 0x1cf436e823f0df6) (w 0x1cec4bc87331222 0x674030813b0bf6 0x2abc5bb87c8821f 0x286c65a875d034a)) (q (w 0x13ac206825b0f4e 0x109469f419d80a6 0x123c12d843107fe 0x8fe3d3874d06e6) (w 0x25412983fd0c31 0x2abc3ae80750232 0x65411f80e500ce 0x2ddc15582c70d86)))) (q (q (q (w 0x43c0ce81750472 0x1ccc488805309ce 0x4ec2fd873b12f2 0x96c131406780c2) (w 0x25e402984eb081a 0x18409d85fb0e76 0x190c155410f80ce 0x5d41588185031a)) (q (w 0x24440308067021e 0x18602985fb0e66 0x2532033c2a9107d 0x741b6410f95ce) (w 0x17ea00ec3b70766 0x17744e8413b8a32 0x8e66198abc833b 0x1f0c0c48bd30f2d))) (q (q (w 0x41c5ef42638ee2 0xa5e0838bfa84df 0xaae06680c10cd1 0xac627583ad08d9) (w 0xeb643282bb105d 0x11b41fc84b31605 0x6427584e907ce 0xfe668180048767)) (q (w 0x6410683ad0766 0x15c308812b025e 0xeb6083829106b2 0x2f4c1ab82670e99) (w 0x118a19bc3370c72 0xd5e0778ae9123e 0x2c741ab89b70941 0x2074077862319a6)))))) (q (q (q (q (q (w 0x219c13183370f42 0x5d40c481810322 0x1a3c4888979075a 0x1cf4399873b0d9e) (w 0x11942f5833f0bf6 0x18402984e70bf2 0x36942fd42638c0a 0x1e4419e878a866f)) (q (w 0x37b219bc573066e 0xcf631a8b5b09c6 0xa441ac8d750471 0x6644db8cd2867f) (w 0x1dbc1d6c0ef0626 0x107c209874b067e 0xcdc3c0833d0f22 0x1cf436e805309d6))) (q (q (w 0x1dc43c6873b12f2 0x98c2fd87330df6 0xcde2f580610eee 0x26ea19ec4a106ad) (w 0x14665814f013a 0x340c27584e90562 0x1ccc488829106b2 0x642fd873b12f2)) (q (w 0x1e5c31a802c829f 0x53a158c7bf0fae 0x41c5fe812f041a 0x1a3c3678057066e) (w 0x17ac13185fb0e7a 0x286c19e8622829f 0x3840778313136e 0x64c0c687770ede)))) (q (q (q (w 0x98c2f5814f02ea 0x139c2fc84650c0a 0x9b2070c06100a6 0x66c6bd8da9156e) (w 0x53e0ba864f0aca 0x1de402982a90eed 0x66e2f5806101c2 0x98e2af83730791)) (q (w 0x2072136c2af0f41 0x14c2f5881b055e 0x17ac416433781c2 0xd5e005892a867b) (w 0xc5c16e84db0bc6 0x18c46d085a9041e 0x13d470b8a7b063e 0x2c7450d885705ce))) (q (q (w 0x139c232863516b6 0x66c1a48061018a 0x1cc38643178c0a 0x341413143b380d2) (w 0x1aac0eb87ec8a33 0x1ab410c85b70496 0x104c27487330e3a 0x17ec39d897909d6)) (q (w 0x33f44d18bee8b33 0x128c3f784e313d6 0x16643ce87070332 0x10341f3835d1056) (w 0x1e4275841309d2 0x1cac30285c30ea6 0x20cc2b988230e72 0x11a408087bf020a))))) (q (q (q (q (w 0x244439d8979105e 0x184402b85fb0e66 0x1d4c41180790a32 0xc5c41985c30ae6) (w 0x14c30285eb1036 0x244439c872b01c2 0x25e4275840d0e66 0x66c19b85fb0e76)) (q (w 0x18603080c5067a 0xc5e15482bb1071 0xcde31a85e71641 0xb419b8d410561) (w 0x9fc31a8b5b1436 0x14c0708061062e 0x213a158c19b0202 0x244423482b10552))) (q (q (w 0x38403085fb0e66 0xaa441c42b180a6 0x18415d8052862f 0x75c1c18514866f) (w 0x211c2db824b04c6 0x8642cc86ad0d56 0x103427487330e3a 0x1d5403c84eb0826)) (q (w 0x25e439c872b0b86 0x15cc41f85fb0e76 0x75c1d6879e83af 0x15cc41f83bf0eaa) (w 0x181439c872b0b86 0x244423481050562 0xcdc18b85fb0e66 0x66c029806101c2)))) (q (q (q (w 0x75e02980610552 0x14c0eb82a91095 0x27220ebc06101c2 0x24441ae42b18abe) (w 0x75e0eb85fb0e66 0x179c42381c31ab5 0x1f844278573107e 0x1ccc48884690202)) (q (w 0x1840cd80530bf6 0x75e0eb80e11092 0x75a18bc5e711b1 0x18602980610552) (w 0x38441c8bd30f3d 0x66c03081890326 0x9b45e98d8e81c3 0x1840c4819300a6))) (q (q (w 0x38415480e10336 0x3143c5406180a6 0xdcc1f483ca81c3 0x36e4247807b0fd6) (w 0x14fc43088590337 0x29620ebc52b0a72 0x14cc136c6110bd6 0x2b2219bc0610a5e)) (q (w 0x14c19e81f183e2 0xfb41f584fe86bb 0x66c29f8822875b 0xcf42f588951066) (w 0x14c19b80e106ba 0x9b219bc0610a56 0x1ac030852f0b6a 0x49406a833d0a66)))))))) (q (q (q (q (q (q (q (w 0x33e2035c061066e 0xdcc4a8426d8c6a 0xcde16081c30f02 0xcdc1aec2c10f11) (w 0x18429b852f00a6 0x145615d8860866f 0xdcc2ccc2bb10b1 0x14c28a81c31a4a)) (q (w 0x16de03085370a5e 0x2d6c0168b210f5d 0x1842978a1b0c6a 0x218a297c06b0b6e) (w 0x9b403546198576 0x190e3698e0484db 0xd72355c2c10f15 0x2bec029835d8bce))) (q (q (w 0x14bc03580530d56 0x1af650d83168d5b 0x1e6418f8c1d0c85 0x190e35e86050c6a) (w 0x21242f38afb108d 0x14bc13686ad0c86 0x21a2136c06b00a6 0x190e299852f8576)) (q (w 0x18620ebc1d710d1 0x179c28a46438c86 0x166235ec0530d5b 0x70c6ad852f0a7e) (w 0x14c35e852f8c86 0x1666136806b00c2 0xc9c3d781710fa1 0x104c6f58765067e)))) (q (q (q (w 0x13ac05e85b9083e 0x1b4c342870f17fa 0x236c0838053185a 0x26cc5af80610a72) (w 0x18402988e70582 0x1e2c299879082e3 0x19d4285846c867f 0x1a1453c450b9222)) (q (w 0xb0419f8107185a 0x29041b982b10bba 0x14c0b881c300c2 0x1af616087908ceb) (w 0x1af429f82c10f01 0x9cc48f85e28d7b 0x1b0e3028db50606 0x13cc64f87078a02))) (q (q (w 0x5c40e186751a5e 0x5c6030852b00a6 0x34bc29f8373107d 0x5c4482884f1242) (w 0x14c035826d0b32 0x187c030406b80c2 0x18429b828682e3 0xffc21186f684db)) (q (w 0x123c12d82c71616 0x10f40c1459986e6 0x53c32780771856 0x13fc2ee85990ef6) (w 0x14ac19e826d06e6 0x14c0b8858300c2 0x60e3278c2a829f 0x3292136c8590f4e))))) (q (q (q (q (w 0x1d320c1c8630306 0x193c03b8c2b087a 0x9ac21e840680ef 0xdcc03b87c30eae) (w 0x6440c1853704da 0x53c09281890302 0x14c23281710b06 0x1de0ba80610a56)) (q (w 0x14c03b85b70c31 0xb1c6c7407780d6 0x1dc0298981018a 0x35457d86ac829f) (w 0x14c03b814f024a 0xf340258b7c80ef 0x123c03d843d0e92 0x14ac29e883d0ece))) (q (q (w 0x8fc60482868097 0xcf429b827700a6 0x64c0ca804b031a 0x14c030806b02ea) (w 0x1aaa025c07708ca 0x64c029804b066e 0x14a025c06b00ee 0xd7206ac04b03e2)) (q (w 0x64c02580d515f6 0x12e035805300ee 0xe9c007819d1615 0x96c1ff83cb07f6) (w 0x1de1b9848f00f6 0x1840298643130d 0x1ab406240d58096 0x53e06a805304f2)))) (q (q (q (w 0x5c63d3853f0f69 0x14bc06282c703ad 0x18402980d5029e 0x1dc19f40d58096) (w 0x1de29588e71482 0x2afc6998539078d 0x44a0a7c185031a 0x3942f587f10a7e)) (q (w 0x53c0cd86bd02e2 0x1dc0c2818d0a56 0x12c03580d50326 0x44e232805300c2) (w 0x26cc0e18d5b0d79 0x64c03b8113018a 0x1194035804b01aa 0x353a025c06100a6))) (q (q (w 0x312035cba304aa 0xd8a03bc2b50552 0xaa456440d58016 0x208a089c04b00a6) (w 0x44a0a7c82d0a6e 0x14cc43141139436 0xaa44c3417190d2 0x44c025806100a6)) (q (w 0x12e029804b00ee 0x121c6ea40539016 0x13442638d1480c3 0x14c5c28a530b1a) (w 0x44e073888680ef 0x2cd46ed8c2109e1 0x60e302863710ea 0x66e1e780490789)))))) (q (q (q (q (q (w 0x20aa0cec04b1959 0x75e2f585e70a2a 0xbc463b41f180ee 0x19342688ad0847f) (w 0xd24245818304db 0x60e66b81f1033a 0x1f5213bc26d0339 0x2bbc0874279820a)) (q (w 0x3434143c1871b7e 0x8a44238337820e 0xb444682a90f5e 0x262411185eb1056) (w 0x236c46f8a530c6e 0x12c2f388cb10fe 0x1cf434786dd00ee 0x239c2fd87331222))) (q (q (w 0x60e0f8818304ee 0x386a0f8c7c51ac9 0xcfe24584d1098e 0x39c0078e13166d) (w 0xcfc26884c701b2 0xcfe529858d0916 0x20a20f8c64d03e1 0x1dc2f587870582)) (q (w 0x60c19f83c78096 0x145626a8770880f 0x303c39e86dd11fe 0x1774158452f8f22) (w 0xb9c297453d97b6 0x12c30888d11312 0x14bc15487788a5f 0xaec3bd853d0f02)))) (q (q (q (w 0x7c420387770386 0x60c03b85eb078e 0x17ac15d8828878f 0x2a5a203c04b10be) (w 0x3bc65d452f870e 0xac428882870f5a 0x3434297889b06e6 0x234c1548845020e)) (q (w 0x1b74467887b1436 0x1c74488873d0d1e 0x70c20385fb0e66 0x101e02585eb1052) (w 0xdcc69281c314dd 0x14cc29b88d31136 0x14f2203c04b080e 0x206a297cc05038a))) (q (q (w 0x2a5c0c582bb055e 0x14f20c5c5eb070e 0x207442c85998386 0xaec29788228b6f) (w 0x4942f5818b0b6e 0x1dc0c183c7080e 0x2904321852e8317 0x7c4092818b02e2)) (q (w 0x1dc0c183c7080e 0xf2c034836282e3 0x157c5ed85771942 0x1f243cb848706e6) (w 0x9be488826e8317 0x29a2297c10117bd 0x1a94354865f15de 0xaa426a83be8b6f))))) (q (q (q (q (w 0x12c29788c31a22 0x17ec3998911080e 0x327417389888c33 0x166452c461f8dba) (w 0x332a321c4f7114a 0x4bc56f80bf049e 0x61c19b8dbf018e 0xa441ac8d0d020e)) (q (w 0x208c43c87a68ceb 0x19d426a818a8d57 0x242c64b838303a6 0x1ccc488868f0dba) (w 0x7c432187390e56 0x186430f81070c22 0x62e20385fb0e7a 0x70c48e863715fd))) (q (q (w 0x121c51e853d017a 0x15bc2cf83370d56 0x1b7414883590316 0x1ccc488873d0d1e) (w 0x7c430c86430bf6 0x208a0c5c611080e 0x2372033ca3d00ce 0x2f43dd88c30b32)) (q (w 0x12c30c818b00ce 0x17ec39e868f080e 0x5c403b81830bd6 0x30541e74067878e) (w 0x7141d9870d02e3 0x2f6c29e83ff088e 0x14cc520848706e6 0x101c0f880670a56)))) (q (q (q (w 0x19e03b8183078e 0xc5a0c1c6371671 0xb04416418b80ce 0x19c03b878b0bd6) (w 0x19c15d833c862f 0x37cc143433780ee 0x21241148107067b 0x20c415489e3030e)) (q (w 0x18dc4c485eb105a 0x23a447288830c22 0x12c466818b03e2 0x1a3c36786dd00ee) (w 0xcdc43185fb0e7a 0x5c2114c31700ce 0x111c0e2872d00d2 0xdcc5ed853d07fe))) (q (q (w 0x62c0f88a41090e 0x19c46682290a56 0x60a033c04b00ee 0x2c6a0b8c19d04da) (w 0x199a0c1c5dd0aa6 0x278a0c5caef14d2 0x17741698b07160a 0x152c243845d16ea)) (q (w 0x2e8a114c64d0622 0x75c5c2426d8412 0x33cc144820083af 0x34dc2d284270a4e) (w 0x15343108ba300d6 0x1934188826d1442 0x175c6ae888c80d7 0x9b4510854d00d6))))))) (q (q (q (q (q (q (w 0x2e12035c64d0622 0x1e3a136cac906ba 0x278c0c385af1a0e 0xb9c3cb86050c6e) (w 0xb9c64e84d50626 0x26242fd873d0dba 0x75c564819d00ce 0xaa431541d784da)) (q (w 0x75e5c28ac903ae 0x1fda136c18b0d65 0x60c3bf43118306 0x3120c1c48708ba) (w 0x1194035806702e2 0x30c55f819d00ce 0xd8455a406b83ae 0x1d6c3bf80d9026a))) (q (q (w 0x121c5d2864d1886 0xe6c5a840c399d6 0x8a42e9823b0a4e 0x10e45d189570b4a) (w 0x17e45d280c30c9a 0xc4437840c38a56 0x3c406f84870bce 0x75c061818304ee)) (q (w 0x19c0ce8ac900d6 0x30e27e828e80d7 0x34ba025c04b14dd 0x12c57d81c30e0e) (w 0x13cc02985471ab2 0x312025c06700d6 0x12c0358067067e 0x4d611e820080a7)))) (q (q (q (w 0x34bc6ac81f10d85 0x151c27981c30a02 0x1ac025807700a6 0x193c435404b80ce) (w 0x12c40b40538c8e 0x1ae32387c080cf 0x205a03bc649102d 0x5c65bf804b1bde)) (q (w 0x19c0c1c9bf1015 0x41c536419d96fe 0x20543fe8a4d0832 0xab40b883871016) (w 0xb40ce8067057e 0x18cc033417196fe 0x1b6c55e417182e2 0x20140b8880e833b))) (q (q (w 0x21d42058c7282e3 0x122416282bf1782 0x5c45bf802d00ce 0x1de025817100ee) (w 0x1814318859b1a35 0xc740c180c482e3 0x1dc03386470a92 0x13946cc888c8307)) (q (w 0x1194302885710e2 0x75e03b8183018a 0x7c60c681950e99 0x205420c80fb02e1) (w 0x23bc04881f1100a 0x4dc09c8363124e 0xf5c06c80e701ca 0x376c43a8993039a))))) (q (q (q (q (w 0x1194497885710e2 0x124416281830692 0x1814033831d0a56 0x19c31981d71016) (w 0x31415f87fe81f7 0x4e603b806701f6 0x19c09c82cb0ffd 0x2aac062406781f6)) (q (w 0x12244ad8c611782 0x19e03380770c92 0x149203bc04b102e 0x23d207dc3970aa6) (w 0x168c55c41398be2 0x118c089845a82e3 0x60e2f887168227 0x29820e6cba912bd))) (q (q (w 0x7b20ebc32702fe 0x7c6291852100a2 0x21c2114c72f0b7d 0x202211dc60707ae) (w 0x217211ec8c7059a 0xa9a13bc85b0096 0x15c413431180a2 0x12c4034317904a)) (q (w 0x22aa19bc057063b 0x15c37a433f8bee 0xcdc404435d8096 0xece2f388c6866f) (w 0x22421e3c51709e9 0x15c40444078bd2 0x15c5f9440b900e 0x17a441a44e59646)))) (q (q (q (w 0x145e1af857489fb 0x1b945f9800f0022 0x1bb4220453d886a 0x131429e8807071e) (w 0x194451a8cdb0ff2 0xaf615e8481035e 0x1d0229ec5f71171 0x17a4412456f8bd6)) (q (w 0xaf616382bc8b33 0x131454a82c71a29 0x6bc15e84cb0902 0x17a419c42bd8ca2) (w 0xce656d861c858f 0x1482240c5f70e81 0x4aa2cfc5ad073a 0x357a00cc12f0032))) (q (q (w 0x19a21c6c1d5071a 0x244c52f8ae10032 0x6f22d2c6d30dae 0xcc01b816b18da) (w 0x4bc67380050067 0x1a14387884d0032 0x6f608386fb1516 0x1c3c097809d09d5)) (q (w 0xd440838c1d0d0a 0x1814311409d9b5a 0x13cc2a185208b7f 0x23dc0288a988c33) (w 0x18ae709845a8c3f 0x2f72321c54d1a2d 0xb34371467581de 0x1bd458c80128d57)))))) (q (q (q (q (q (w 0x2102356c4b90982 0x9da35ec84300ae 0x150c28146c38bd2 0x1c1e5d4870e8dcb) (w 0x22ba38ecd130b75 0x12dc6df472f8bea 0x12c45644b78192 0x135c67e474980ae)) (q (w 0x12c18b474d89ba 0x155443b475b904e 0x1d9e2f887408ecb 0x1d023b4c55d0dc5) (w 0x17d437847998bea 0x1f0631985b28f5f 0x1bc23e8c583178d 0xa6439247d58bce))) (q (q (w 0x1fb60c285728fc3 0x1fbe30286351541 0x33323f8c5ed0de1 0xadc37148319ae2) (w 0x215616186e2907b 0x1b8a3acc7590bf5 0x63c1a948658576 0xdc0964867849e)) (q (w 0x5fc26787c690ef 0x17a435587a490f3 0x1bd41ea83d907be 0x21e4609835f0aea) (w 0x1aae1ea83d907be 0x11ec24284070de9 0x21e61b1836108e6 0x21e243dc5e90de9)))) (q (q (q (w 0x64c0c28c13022a 0xf641ef86ab0e7e 0x1f1a08ac46507aa 0xbdc64246ab89c2) (w 0xadc0904879929a 0x31443d2487f88e6 0x1cfc30281150ae6 0xf7c1ea83d9099a)) (q (w 0x220e08a834f05ce 0x2256241856712b9 0x1b8c441832d080e 0x220e1ef83d507b2) (w 0x116c23b85730de5 0x1cfc08a836306be 0xf7c1ea83d9099a 0x4c1788740919f))) (q (q (w 0x21fa009cc91154e 0x233c3d2847909c2 0xd7c44186f50026 0x1b8c1a7836306c2) (w 0xf7c1ea83d9022a 0x120c4fe86f28027 0xf64266873f022a 0x1b6c4bc83df07aa)) (q (w 0x3d415087e08de7 0xd942f186f308e6 0x244c302836306c2 0x101e20380130da6) (w 0x272407d81f50795 0x1b8c396897308ee 0x14ac2998539065a 0xf7c1b285fb181e))))) (q (q (q (q (w 0xf541ec836106be 0x138409040fb8dea 0x11cc22f82a10266 0x178c07d87a508f2) (w 0x1b5c39a84070dea 0xd7c1ef83650026 0xd8c1ea83d906c2 0x14ac4f040138c0a)) (q (w 0x3ee39a89730bf6 0x4c099c5e50e11 0x69409e815c83eb 0x1a7469f816901c6) (w 0x48438d82e705f2 0x3d427489ff0f8e 0x1cfc356847309c2 0x1da44f040e38e12))) (q (q (w 0x11e437a85f312e6 0xf7c1ea83d906ca 0x38a09ec35f0b6a 0x19143a3813d055a) (w 0xd8c1b0835f0d5a 0x1c24266873f022a 0xf640fa87a50026 0x1c243b383d507be)) (q (w 0xc9c35540138026 0x9c458a40e38026 0x1c4c2f680fa827b 0x1ab4156889109d2) (w 0x38c392813d0e12 0x4541b1835f06ca 0xf541ec84cd0e7e 0x1bd2071c5b507be)))) (q (q (q (w 0x38c2b740fb8bee 0x38c41e87a481c7 0x13843e383270e4a 0x4c1ef83d507b2) (w 0x38e16187408027 0x1bda08ac47908bd 0xf7c1ec801310ca 0x1bda09ec56f07aa)) (q (w 0x4f43d280130592 0x1b8c1ea83df07b2 0x4f62a782408027 0x27820d2c55b13c1) (w 0x22444b9835d0abe 0x16d41c4848d0bea 0x4c591835f06ca 0xf541ec83df065a))) (q (q (w 0x38e07180fb0dc6 0x3ee2608b4b08c1 0x4ce448835d0265 0xf7c0098b2301c6) (w 0x116a071c3d507b2 0x38c37141f5891a 0xa862ae89e081c7 0x1e62196c8550901)) (q (w 0x184415086f110aa 0x16d41b2835f07aa 0xd7616680c48543 0x1f04302820912b1) (w 0x1c0c3678c1b063e 0x1cc415b872517ca 0xd7c1b285b5059a 0xd74396838706c6))))))))) (q (q (q (q (q (q (q (q (w 0xcb437a82a10e12 0x4c59180e310aa 0x1b8c1ef83d507b2 0xa86245846281c7) (w 0x4c59180e30265 0x38e1ef83d907aa 0xe742f184ad0021 0x17bc47e413389e6)) (q (w 0x182c391432d80ae 0x101e19688b88713 0x120636e868f050d 0xf1429ccb5313c1) (w 0x1aae2f488aa8adf 0x24232fc0c10cbd 0x34466f409180ca 0x1bc62448c7e8d5b))) (q (q (w 0x3e4087c18b021d 0x105425e84ec8317 0x5c61ce81708de7 0x28237ac373110d) (w 0x13fa050c0ab0802 0x1bd461844018b0a 0x1c8e2f88a328deb 0x4ba207c40f14d9)) (q (w 0x75602c81d51bee 0x41c0e983251425 0x45622181148e4b 0x6462c832b1989) (w 0x4ba195cc1d19fe 0x2d5a01fc059007e 0x15fc30a472d888e 0x34d412842fb85f6)))) (q (q (q (w 0x80c33386bb020a 0xd4c1a7822d0d66 0x56c16f816284a3 0xb7e1f2836c82b7) (w 0x384a1b6c4f30dc9 0x39415043e589b2 0x13cc28d86188543 0x1c457883a689b3)) (q (w 0x1904580451b800e 0xe641c8800a8d77 0xe6623c8bd68723 0x244467f873708d9) (w 0xde423146e5820e 0x1cd62ae87fa8e63 0x1fea39bc2cd0ff5 0x4443a0473f8ace))) (q (q (w 0x1ac3df4747822e 0x2b0a035ca25064e 0x2ed441187678ace 0x135431988290326) (w 0x207416783270f7e 0xa4403588330d8e 0x41c2328837062e 0x230a035c7170eee)) (q (w 0xb9c1a78c9d0326 0x221448586d318aa 0x1ddc16781070ece 0xd24148871700d6) (w 0x1da628488370c66 0x20b41ae8de100ed 0x20dc31984f70ed2 0x3142488c628ed3))))) (q (q (q (q (w 0x1f1e0c98bb48f33 0x1fec2ae8bff1052 0x41c416882b1046 0x20f62ad8ac28fc3) (w 0x1e6438b87770fc2 0x20dc31987691056 0x18cc39a8a088ed3 0xd1c4934735906e)) (q (w 0x20dc15c84e11922 0xb3c44a8992868f 0x11e441b86330c0a 0xd1e1a387350886) (w 0xa942f183c708e5 0x215c197429f853e 0x2824302829f068e 0x110c23c88370c66))) (q (q (w 0x32344c9429f8e6a 0xa7c6d084d719fa 0x181423c84430e6a 0x257214fc8370c66) (w 0x2082152c8370e7e 0x1ddc40d810700d6 0xd7416682b7105a 0x209c152882300ce)) (q (w 0x37c2035c837053e 0x22142988b93020e 0x19c3bb80c5105a 0x1ac199848d0922) (w 0x18cc2fc8a6b0b36 0xa7c4138451106e 0x30d4043406b9056 0xb9c3df881b103a)))) (q (q (q (w 0x18844c8833b065e 0x314442860510ae 0x18cc24684910eee 0x1ac41b829f104e) (w 0x30743878a5a810f 0x313c2b18066854b 0x206c40e87691066 0x257442b833b065e)) (q (w 0x20dc319806b010e 0x2892033c29f104e 0x19c27b8a590ed2 0x208a035c29f104e) (w 0x6040808bb5107a 0x131c26d88290f7e 0x163419d8da119fa 0x1ddc49e885714b2))) (q (q (w 0x20b4035881b0572 0x209c03384f70f32 0x20dc31985f9053e 0xc5c2c6874c80cf) (w 0x17e449e883700ce 0x1ac6b9882480d7 0x191c2b0406780ce 0x21e1d78af280d7)) (q (w 0x19a14fc00701e5 0x194a18bc82b0bda 0x5f41dc43478ac6 0x157428e417d883a) (w 0xf1e2f7806686bb 0x20d239ac31900cd 0x2aa40fb46c78d8e 0x19c2f7833283ef)))))) (q (q (q (q (q (w 0x1cfe23c87348667 0x1d6c3b4c5e5106d 0x5660a181588f33 0x110c22e80b313d9) (w 0x161457a47e189e6 0x1f840b88cfd1c26 0x20cc6728db90e82 0x53c29f84f30ff6)) (q (w 0x2b243d1852b1046 0x34245138db482e3 0x20cc6728db90e82 0x2b3c29f84f30ff6) (w 0x5c423b8823029e 0x19820a7c52b0886 0x2720b8c05b00b2 0x11e418c409d8326))) (q (q (w 0xdcc2ee81a48633 0x1dda0d2c48d1862 0x179441a4741930a 0x1f7e3ef8da09043) (w 0x1c45d6482d8c72 0x193e32789f880e3 0x1b1a046c2210119 0x151c67242218bca)) (q (w 0x11943cc483d89e6 0x21fe1d0847290cb 0xdcc22380dd08c1 0x11dc4c1874c9107) (w 0xc5a44ac4431046 0x39c41a811506fa 0x43422f41158e8e 0x1d1c073847b0886)))) (q (q (q (w 0x18ac564410d822a 0x11ec2218c4b09ae 0x13a2086c985021a 0x3414f41158276) (w 0xa7e0c88c828277 0x95c13082fd1445 0x135c4a98ac884af 0x1874185832f1b42)) (q (w 0x20dc30289490c72 0x1e74363810d0982 0xdf61be8b0c8617 0x20a41858bd30ed1) (w 0x1472185c6c7099a 0x1d3423c845b06f2 0x16141fb47478886 0x2142f6882b1c26))) (q (q (w 0x13ac5bc840d0ea6 0x15cc39d883312f2 0x1d1c41a814f0bf6 0x135c26e84c10f3a) (w 0x20a4185881d0326 0x4343bb874d099a 0x308c4194747912a 0x20dc03388350ae6)) (q (w 0x20a40c988950e8e 0x4343bb84cd0e9a 0x3562185c30b103a 0x1e523a3c4f30a8e) (w 0x197a3b4c819059a 0x10c4048465f819a 0x3dc07e8be08123 0xca419186648f3b))))) (q (q (q (q (w 0x19961cd88f28647 0xb92415c2a91031 0x90c15348958676 0x2252461c1e70612) (w 0x9c427982a705b6 0x112c22385d9040e 0x291400842db816e 0x14041f8837f0b2e)) (q (w 0xb9418182890a06 0x1764103800909e6 0xb96226844b088e 0xa8e17282a305b5) (w 0x9c41518a050bc5 0xa8e103820909e6 0x327c1568b8b1055 0x13cc0f081e7041e))) (q (q (w 0x18bc2f141e18546 0x9c405880b5054e 0x2c627981e10a46 0x71c2808223051d) (w 0x274430380108447 0xb962f788b885b7 0x2a7447e444d8bca 0x178c16d8c87089a)) (q (w 0xab408d80b70746 0x2c4111820f1186 0x7842928523080a 0x9c4279800d0546) (w 0x83c2278ab08163 0x1b442c383db051e 0x7246d985010746 0xc0c10740b7800e)))) (q (q (q (w 0xdec111828f0b2e 0x2dc28185010da2 0x7ac1b081c91b66 0x13cc29185210612) (w 0x353205bc0b104e2 0x16bc19d80b913c6 0x13cc64f8b150c0a 0xdfa05cc0b704e2)) (q (w 0x14040e48b110cca 0x113c1eb859713c2 0x9c42798a050bc6 0x2dc2d080b90162) (w 0x1b44332835e8173 0x71c11185030056 0x786058827109e6 0x2e2151cdbb0dc5))) (q (q (w 0x36cc1d140b983c2 0x230c292804f06c2 0x13cc05c81e70b62 0x2de05b80b104e2) (w 0x11147098401001d 0x13c15382e30bc6 0x83c138851f0746 0x2dc2798b05177e)) (q (w 0x1a241af40b98b46 0x303437142db8a06 0x14940f582db0392 0x2dc27980b10172) (w 0xd840e482da8173 0x13cc291852103d6 0x1c32171c0b70162 0xb6c0e4830981c6))))))) (q (q (q (q (q (q (w 0x88c22c850287b7 0x18bc19d85e3038e 0x7ac292804f054e 0x2c413884f307b6) (w 0xa8a05bc2e3016e 0x2dc05c86651b66 0x2de05884f305c6 0x2c416d81c31145)) (q (w 0xe8447940b989e6 0xc0c2d185968447 0xdec14785010016 0x13cc1af802b1622) (w 0xac45185028057 0x79c0f0820f0c1e 0x9c42928c0d0a42 0x2dc11180b90162))) (q (q (w 0x186c2cb402b89e6 0x83c2f181e71aba 0xa3c005860f0892 0x140c28086d106f6) (w 0x9c40f083610392 0x13cc11180b90162 0x2dc015839d072e 0x2c622489f68057)) (q (w 0xac2a38543171d 0xbe075802e816f 0xac2a380b7100d 0x2e60258b86816f) (w 0xac2a38543102e 0xac2a38809016e 0x79e1bc846083c3 0xd8408d866b0266)))) (q (q (q (w 0xe842218b5106fa 0x2de13880b703c2 0x42099c44303cd 0x19ac256813309ba) (w 0x9c422185e30236 0x4c386411b89e6 0x7ac31685288027 0x786078837c8267)) (q (w 0x78400980df0235 0x13cc22185e30266 0x2dc015854104e2 0x2de2f288fa8027) (w 0x151c05cc0b91011 0x150c40b80130056 0x2022009c02b0a8e 0xe24007411b8096))) (q (q (w 0x4c5c441338b5a 0x150c40b802b0a8e 0x1e12009c02b0a8e 0x13fa015c78300ae) (w 0x79e2c881e19c26 0x22a20f5c5f11191 0x33c40b42238be2 0x22e402b88c6819f)) (q (w 0xfd41f98bc884e3 0xb6e28d81ca8547 0xa72171c54309b1 0x6dc33080d710ee) (w 0x352414d40d78d02 0x41c509437b8532 0xcb62f4832c8713 0x36e2198c6390661))))) (q (q (q (q (w 0x18ec63043978a8e 0xfce32485c6873b 0x1bc2200c4871305 0x18e424f444d8c92) (w 0x12b64a38c44893f 0x95a1c2c385081d 0x14d44bd41a98352 0x103e0c08d2284af)) (q (w 0x7520bec05d02f9 0x365c18d41d58206 0x8e60c682388637 0x56a26cc4390d75) (w 0x1e5228dc77d19ba 0x1794429451f8bca 0x14a655986ba8a4b 0x168e454853f11f5))) (q (q (w 0x5042e3c00b0611 0x17c44764145828a 0x183e2f4885a8bb3 0xdde2a283770a05) (w 0x25da16bc2d70531 0x242316c4f30a8a 0x19343124091810a 0x199602b8d6c8c5f)) (q (w 0x19ae02b804b1161 0x188a340c1710d61 0xc7440c46bb93d6 0xedc16f83b4863b) (w 0xed6162806685bf 0xde41dbc5f511c5 0x1b4623f844308b6 0x33d4368891b1175)))) (q (q (q (w 0x133c26284cb0fb6 0x21b43b482c3106e 0x206415b88530592 0x1b8e4ea87da8da3) (w 0x1544476838709aa 0x22ec3b38bff1152 0xb24436863d0cba 0xadc42986d11192)) (q (w 0x16bc50246d19032 0x1c3615f80668de3 0x1db2415c44517b5 0x150c12048778322) (w 0x17a447e48958bba 0x91612280a49147 0x7da461c3a30481 0x228a467c63b0b42))) (q (q (w 0x19a410c465d8cba 0xb0440c48a3800a 0x236e222894a91a3 0x187246ec3950799) (w 0x4343ef84d712a6 0x2b2431c860517a6 0x8863638221106e 0x2092472c39b16a9)) (q (w 0x2c7a473c4b90616 0x169465542ed85da 0x1b6c0e885a592f2 0x41c1258d0f052a) (w 0x169436d41d18326 0x17bc06b45a5820e 0x1b3c34781090032 0x1ad417c8cab0e36)))))) (q (q (q (q (q (w 0xbb41a6834f0d62 0x206c0e881070326 0x19c2fc86c7103a 0x169206bc82f103e) (w 0x35c36986d71bf2 0x19c40f882f0326 0x41c2fc86c7103a 0x41c6fd40d79036)) (q (w 0xdc01c838891df 0x41c48b8107025e 0x30e44fa8108806f 0x1a9c330805f03b2) (w 0x93c12586b10cf2 0x207c59686d306a2 0x245c00c812f05da 0x206c083882f006e))) (q (q (w 0x17e4363881d05ee 0x3164330403980ce 0x92c36686b113e6 0xbdc01c8295053a) (w 0x245c00c82ed103e 0x41c033882f006e 0x17e4363881d1036 0x17e4363881d163e)) (q (w 0x362201bc81b020e 0x35c414803702fe 0x2a042fc86c7103a 0x362201bc7170eee) (w 0x207415b881b064e 0x1fec01b85f90d8e 0xe62448b62806f 0x1cd401b88330ac6)))) (q (q (q (w 0x7662798316806f 0x180a01bc0370ff5 0x209c23f806706ba 0xde31e87fb006e) (w 0x10c414ecd910ea5 0x20a42fc86c7103a 0x1e414e4351806e 0x1efc1938351079e)) (q (w 0x20743a6837109c2 0xdc41485f90d8e 0xa76033851d0ace 0xa7614e8c4f1065) (w 0x19a1a8c56316c5 0xd7601b882911ce 0x30f214ec29d1be1 0x6401f8233015a))) (q (q (w 0x5ac0b4834d17fa 0xc9c07f8a671626 0xd4427088330f7e 0x1b74367868f0d3a) (w 0x1ddc0c984e90e36 0x19c40f882f059a 0xd742fc86c7103a 0xdc414829d1046)) (q (w 0x2b63fd82b71036 0x20745fe80bd08c5 0xdc41485f90d8e 0x5ae0568827020e) (w 0x8ce35a824d16d1 0x1a3c36d871b1956 0xc84192816b0d1a 0x206c627883301ae))))) (q (q (q (q (w 0x19c40f882f056e 0x20a40c980ad104e 0x17e4363881d006e 0xa7639a87fb06ce) (w 0x18541d7834b1459 0x1c443478745025e 0x10640c98a030e36 0x93417b89e4869b)) (q (w 0x12f4231899d017a 0x15f42f78825069a 0x20cc06b8321064a 0x41c1c2817306a2) (w 0x19c40f882f1036 0x17e4363881d0326 0x2b441380371052 0xa7441187fb06ce))) (q (q (w 0x1fa14ec7fb056e 0x185433d86af05ee 0x1b74240874510f2 0x280c38d87110e2a) (w 0xc94190857d0832 0x4bc02c8019053e 0x12e41fc407f8326 0x6402c807f0982)) (q (w 0x1bf452f8bfd025e 0x5cc1c2881f105e 0x20a40c98067020e 0x17e4363881d006e) (w 0x2b4c25e86ae80ff 0x64c36b871310f2 0xe140b9807f06bb 0x2a0440d80d7020e)))) (q (q (q (w 0x64c033881f105e 0x20a42fc86c7103a 0xa740568827006e 0x18fc0b5429d9066) (w 0x19c40d83c7104a 0xadc52f829d1046 0xc94119416b8ff6 0xadc40d80d70642)) (q (w 0x5ac36b87131956 0x207c41788330ff6 0x64c056882700ce 0x1b1c40e80371052) (w 0x2b63fd83510bf2 0x63417c84c10e51 0x87c1f682da82d7 0xdb45e489e10ade))) (q (q (w 0xa764b88c5a8467 0x2b62fc80ad0e81 0x1642608c2f0009 0x64097834d0756) (w 0x1bf452f807f17fa 0xc84192835d0afa 0x41c06b838502e6 0x19c40f882f0522)) (q (w 0x207401b88290326 0x20cc56a85f90d8e 0x209c3bb8823186e 0x2b401b849b08a2) (w 0x1cdc0ec80ad0e7e 0x20a40c9899880ff 0x17e4363881d006e 0xadc0de881a81af)))))))) (q (q (q (q (q (q (w 0x40414e87fb0982 0x20a40c98067103e 0x17e4363881d006e 0x7e456b8a6c83b3) (w 0x384c67e85850a0e 0xdc41484e309b6 0x2a04167863b0aaa 0x207401b88290326)) (q (w 0x7643df85f90d8e 0x35e3bb80d71066 0x1ddc06b810715a9 0x2b423288850936) (w 0x1fc01b87371046 0xc644134037862e 0xde0568067006e 0xdc2fc83a90665))) (q (q (w 0x19e4108037815a 0x20dc3ad810d0b31 0x19e01b883500ce 0x27c203fc4c117e9) (w 0x13f2056c20f140a 0x1e6441a40d7806e 0x641c5410d806e 0x219441a41d988da)) (q (w 0x88416341f9806e 0xdc41a81f9104e 0x53c18581148443 0x20740c980d7104a) (w 0x20a403387770442 0x7e44138037106a 0x19e1128aac806f 0xde08684cd006d)))) (q (q (q (w 0x1ac206bc1031af1 0x2b840b8812705ae 0x131c26884e4821b 0x131c5914115952a) (w 0x121c27887f907da 0x152c294412794a6 0xaec01b414f8872 0x886183803683f3)) (q (w 0x2b12112c5c10799 0x132c00742c78096 0x15045df42d7898a 0x17a445742db89e6) (w 0x6a469843078096 0xc1c56241a985fa 0xc1e2fb803685fb 0xc2e0c989d715a5))) (q (q (w 0x2b8a18bc5f1006d 0x45c43f431989ba 0x117422286f68667 0x19721a6c0ef131e) (w 0x23ea1a8c0570bde 0xb2440a435d8be2 0xe2e32e88ba8713 0xc221d5c2bf006d)) (q (w 0xe2a1d7c0ed01ba 0xb245d743c78be2 0xfe432a856087f3 0xb8a1c4c3ab0712) (w 0xe2440243f98b42 0x199444c43898592 0xe2a240c47f112e 0x15c45b44fd8bde))))) (q (q (q (q (w 0xe541e2451d8096 0x14a62f58036878b 0x6a228ec51d11f5 0x1ea2037c06f0102) (w 0xaec29441a98bd2 0x2a4426283908a53 0x121c4c7455588fa 0x15f62f288a88adf)) (q (w 0x22b215dc2bb1031 0x19ac46045998bd2 0x18fe3a488bc8b83 0x282a332c2c30ff9) (w 0xdc2a184f31ab2 0xde42cb466b8586 0x150c279836d0a02 0x214c16183168cf3))) (q (q (w 0x32844a981e08cf7 0x210c67280e30fc2 0x148c202867b018a 0x150c27981f31512) (w 0xe5c42782c3059a 0x38c05985e28d8f 0x210c67284430cde 0x140433c8617018a)) (q (w 0x150c27983970d8e 0x19ac16182cd18c6 0x17dc42040b3909e 0x2ce16180370166) (w 0xdc05986471415 0x19e2059cc630586 0xa3423146178396 0x1ff2335cd5b06e6)))) (q (q (q (w 0x199406240b38166 0x2cc24884791086 0x1d1c3218b908167 0x2cc18388408c87) (w 0x72460040b38cca 0x27842cb837f0a02 0x8140f483a307a6 0x13cc0f885230a42)) (q (w 0x7a611483528393 0x2ce3fe80b30cf5 0x7c653f8013062d 0x8a62a184f3094d) (w 0x13cc6f2846f0159 0x8745a243a38a86 0x25741d18a4b0b1e 0x150c27982b70816))) (q (q (w 0x202210ec0b303e2 0x4c0f880c5056e 0x150c10e82b918e2 0x1bda059c0b303e2) (w 0x79e502860b03ce 0x269a0f8c6d111ad 0x14ec632421d8c8e 0x11be2f881f08747)) (q (w 0x182e6ab8a5101c5 0x7a2331c68f0cc5 0x17d401b4665849e 0x211c33dc2c30cf3) (w 0x38a363c2b70166 0x1ff2071cc111942 0x15c3d546fd8d8e 0x2cc5bd47138f52)))))) (q (q (q (q (q (w 0x1bf415680370d8e 0x1b1e5ca88068167 0x1b0237ec5dd12f9 0x168455446c18bde) (w 0xc3c0b14729986e 0x1cde2068a6c8e6b 0x1cfe43085ed10d9 0xc1a3a0c2ad006d)) (q (w 0x37c14743078586 0x3c4167474784ea 0x36fa3a4cceb08c6 0x281c69e474d820e) (w 0x57a3a9c5a104d6 0x115c0a185e305ba 0xa8c10f851b041e 0x1bdc0f0836d1a5e))) (q (q (w 0x33446b581e71c26 0x136c2a884f307f2 0x154431d87528287 0x21b40a18d6e83cf) (w 0x29343e182c3018a 0x119424d81750302 0x1c3a10fc4e7024a 0x115e27982a38dca)) (q (w 0x13043d081a10285 0x17b4430845709da 0x2cc13f802710da 0x494232849b0aa2) (w 0x21a420c821f09ce 0x50e42c875703ce 0x2fc02c85b706f5 0xb0c01b41a1825e)))) (q (q (q (w 0xcaa0a1c14303cf 0x1c6c387868f1222 0xcae083829106b2 0x21a431d85a11911) (w 0x13ac2a8840d0832 0x50c3e189010656 0x216405985090eae 0x106c5a34143843e)) (q (w 0x216410f8143053e 0x250a0a1c0b3020e 0x17e40a183a906a2 0xb0c4e080368287) (w 0x50e0a1855112ba 0x6643b68a430cc9 0x16443be815b1c46 0x166c67a857907da))) (q (q (w 0x13cc1718cd103c2 0x233c47d85f511c6 0x24c43ed831f09b6 0x2f40c985511652) (w 0x50c2f887b90716 0x9fc01380c90166 0xec04f415b824a 0x199c489867f0536)) (q (w 0xa7c64286850d16 0xa441ac805d148e 0x182a01dc4190326 0x1f6c33381990062) (w 0xa441ac8327190a 0x1234071409f91ea 0x27c3b6803b1152 0x23d464286670062))))) (q (q (q (q (w 0x233c47d829106b2 0x2cc0838deb063e 0x49413f80270716 0x1db40cc85a68077) (w 0x138c47d8cf5049e 0x58204fc4db119e 0x226044816302de 0x346404484e319e9)) (q (w 0x1f6a04fc4db013e 0x1b344f9809f1972 0xbbc01d834b1836 0x2f42a8815b05ce) (w 0x17c43dc80cd0182 0x9c06480b30286 0xdea01dc12504fe 0x23d410186a50086))) (q (q (w 0x49413f80270a12 0xc84192829b1222 0x2ff434289131836 0x84c2f880b3020e) (w 0x1a1c34689af0db6 0x2cc083803b17fa 0x74201dc1430326 0xd6465586b5064a)) (q (w 0xd4a021c1930522 0x1d1436d8615042a 0x27e17b86870d1a 0x16944bc83210085) (w 0xa441ac86db11de 0xc8417641438326 0x4240868cca82b7 0xd640e8809d069e)))) (q (q (q (w 0x83400c81430522 0x1c6c367868f025e 0x41c0c9815b0086 0xc947038c84813b) (w 0x4bc00c820d013a 0x10c38d86cf0d1e 0x64c0ad829106b2 0x1c3c5e24043820e)) (q (w 0xec0f3409d8df6 0x93c6f4403b8592 0x31463887848213 0x17c43b4410d8f06) (w 0xdc2a882cd021a 0xc9c58f410d8586 0x2f9a0b7c10b0287 0x148a0e8c60904f6))) (q (w 0x4d6510820f026a 0x202c086c3070219 0x836631880c8407 0x13c210fc10d0ee9) (w 0x318c5bd427b8956 0x125c3088649076a 0x5c7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11438305440071300866067),(2,207993875794555023565875363844),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,127008962437301),(12,1261025489527685125),(14,6653432566578965862614287772098630),(19,76473081297118850762317849),(21,1139528367697231896),(22,1153060607123431581),(23,59244043621148172366184581),(25,26296534901062790404972551),(27,1474612),(28,1121528813937500373),(29,9187518973136522108953),(31,10330505465492771381255),(33,170159960956097680743144504392896873701397),(37,139102516093015),(38,972895731106242695),(41,1157564208629350464),(43,16979255381),(48,9335137992516583399625),(51,130302598029444),(53,1139547611097374921),(55,497710233437109199591428989061),(56,950370032562618505),(59,9335079439123485098071),(63,12987070831176628543513),(67,500937021014793877947694687402670017781769),(68,61964495758257750625460372),(70,918838238302544004),(72,61964864567030738534408327),(78,3579060207452061884447),(79,10367633169960086642720),(80,7637744768020833730696),(81,4442283510989952532075843041722500),(86,1017928976788996268),(88,1139534965237276850),(89,16711999542),(91,138554572218480),(92,117662039736441),(93,959367336615452819),(97,71637304308265030409142420),(98,1139537711398584407),(103,1117024662406365289),(106,8043730788922128744582),(107,10330505474288394600455),(112,9334863232799689334808),(113,7969952817074611994737),(125,527425932573040667241065750621),(132,4169401053807041282065),(134,136904701190168),(135,239478005799084820490659234402112782990398207102697478),(137,574473397201542199400822276249),(138,633901772974213054394434920608),(140,9334836215053907296401),(141,1139528367764471929),(142,1116972980930379829),(145,17614238568165740544017971682778382365),(147,633901772974204046644685832278),(153,72241841135666774467297415),(154,574474002033265277804783894664),(156,16912310325),(157,810733705035423879),(158,616563963369035775440288284806),(161,2398346975798601441302),(162,72543150154257864512987270),(165,11806335077677747380245),(167,1085494518890438849),(172,56826413324834500674486412),(173,4611978784842451255318),(181,4612122911576070422557),(182,1076480171736342663),(183,3210026235790281146399),(184,14647043593583743614985),(185,4612122917624860639254),(190,279805883643336819066108297233),(193,16711360637),(197,239478005799084820490659234402112782990398207102738438),(205,8560262142083443753095),(206,582582189664245382157008212443590100779037),(208,421996660030802705517647504845879403266069),(210,623997044287571266022216900756),(212,116558702518300),(218,1315106070263537668),(219,14647012062339038109700),(221,1315106069726666765),(222,170157302114651187086601204246794580754457),(223,139104395731133),(228,343044507523967478318510351267505494212776),(230,3800466176182147686432),(232,9335092958719131476115),(234,3800358072195683131399),(235,26296534901072136656592904),(236,465552803077886750912658966577954018213906),(240,71335183677961896652873934),(242,2515281262251981731506388558430236),(243,16711491636),(244,279807698323392388059114111008),(245,138552827101237),(248,138555176222816),(250,1121513419298119876),(251,77380440005869244704604257),(252,12953395252),(257,1121523315841433624),(261,1585335794820947993),(262,9445854489054595580004),(263,12483674284),(265,96725429056282854917668884),(267,126034501461787381667758092),(268,1010265461698437987234662842397),(270,1139547611097505960),(271,136904701050904),(272,139101174472756),(273,138551887462453),(274,61149193859985030140541259505046765672),(276,9187519006129857929349),(281,1544941851038667772241983850765064289042293542670860353689),(284,479170744036687511012086748975743252226077),(285,1153060608935755995),(286,117658012811350),(287,11806208975238309601309),(288,70126220951332925597876358),(290,72240992360238507778736264),(296,239478005787934450217542915456459301486157282133819396),(299,34155954825249611298553864),(301,8449568166842304110745),(304,106115355779217),(305,69218862422772157221511304),(306,8892145892378008592529),(310,3122248619648405961909656206986831367122337798),(311,15237474523479364001817),(312,1139547059529613432),(315,9335016377178527531072),(316,1540287703248216071),(317,5192923328738667936553635033972896),(323,3568500366793346693032449944603238202729480198),(330,19647332212727234408218646),(331,84628017354219986402648089),(334,29319845718415974894657558),(335,10330613570575056158737),(336,1013427027301343385),(337,106696263910696990475214873),(338,29319845718411576177057817),(341,15089733919008555704326),(344,8449626716386238996644),(349,138551418593404),(350,1139534415212847257),(355,125358620745815),(363,123709488201863),(365,1085494519158710445),(367,6653432566578965862610439078215684),(369,9335174024612942250137),(370,136353669947512),(381,14020088508101261893661),(382,125352446558295),(387,16711491669),(388,131951194325124),(389,279803768724151304958333386777),(391,103915996954781),(392,7342659925882862485639),(395,1474685),(396,136353871921272),(397,5192891139274003639908327134314652),(398,756672915240050772),(401,14352044306644888551455),(406,16643711061),(407,12953575596),(408,139102114029751),(409,8523368657784918974599),(410,1013428677374386336),(411,139102583586937),(412,77380587570805837959577750),(413,12819292332),(414,239480747976776573400703100599740962307555846994993174),(415,117661971955765),(416,140754267127919),(419,1121528813467656361),(422,534854479872142645218675761216),(424,712789),(427,981900731069595794),(428,1491011),(429,118211795656857),(430,138554572144693),(431,108311694327940),(432,109411205955716),(433,116008275722372),(434,124804368744580),(436,12544240884268099248148),(438,1121523316177797284),(443,8523427210626784854149),(446,1031442526463230085),(447,954875284611965060),(448,9261292464478787043528),(450,3579060206902842753046),(452,136902150586440),(453,16913170556),(454,3837386685925652897799),(455,9335137992516583030937),(456,981902929958609095),(457,8781695141206782714022),(459,1040457422299537541),(460,136903627808964),(462,136905372786904),(465,279804977834523933116106801160),(466,1076488417469587590),(467,1035945575865442438),(469,16711688244),(470,1044961022799651021),(471,1080981019094589574),(473,136353803968598),(475,138553766936629),(476,257515709381282286892631638024),(477,120411020501140),(478,626473226597592412882832957588),(479,819741999438700567),(482,70125667467950870096281735),(483,16913170485),(488,15053020595190753755202),(490,112709740839044),(492,113809252466820),(493,594281345004146896828609216646),(494,9298244508218461790415),(495,120406322233476),(496,77380587593325485431103688),(498,8449577176790673694879),(499,193520556679200),(500,1040442028197036164),(503,4868332964281059952614886513688712),(505,9335174023513430991036),(508,136905372786917),(511,120411020501188),(512,1013427028241260745),(515,136353669906519),(516,3210026231940379811865),(517,139102583947432),(519,3579060207449779937300),(532,9150598490336890331256),(539,72845344589573134576918664),(550,9335174029560744943764),(551,981902380739747986),(565,77380587588825184137191572),(567,138555175993397),(576,9187491977934755397704),(591,139104396042433),(595,8560320698775210991749),(596,136352394838070),(598,76473708396327772757753880),(599,15089945617330784911409),(603,255041944922882352690147565590),(620,8892375605650247983280),(626,9335034403677772824780),(634,15436906723),(636,5192923325413752957197884228796568),(638,16913170517),(645,15237483539475651289110),(647,495453140528324681),(648,13208377720715449131055),(649,108209708009455643145977862),(650,123705258917912),(651,8302003224196970233988),(652,846820205733622880186276053079),(654,1080932088410931287),(655,138548666638360),(658,138550679904310),(660,12953395321),(663,12618036865012607475737),(668,76171182117838041390915780),(670,136353669906485),(682,8302003219252859297939),(688,1153058409979486409),(695,1013427027905683604),(696,1441256888481579040),(697,544997683828957216),(698,123709488275652),(699,1031443076219117701),(702,138551887863880),(704,2271899778577775274351287710793772),(709,3209972177199845023766),(714,3579060193707361017881),(715,1135039063399170220),(716,123159530381408),(719,1044962122311327951),(721,9298239987019668201577),(729,9445872508401847091374),(735,16980476092),(736,1139537163924217958),(737,7464553207366021465375787568341009),(739,8855419053362740609158),(742,77380144857964065217847501),(748,138553900974133),(773,527419282152768146927441199217),(775,116561118437440),(779,41875732781497202035038913498015137924),(780,1121527164602982598),(783,132506655170695),(787,1157556511042060466),(789,8449590689239293116622),(790,1040457422434017446),(791,1139543212715417788),(799,1139533865389334624),(801,9445872508951670333609),(802,4169401060404111065105),(807,139104395731118),(809,1121528813937500375),(813,1751936540138848260),(814,16912449621),(815,14499438108649850052614),(816,1787965337157812228),(817,1950141653927010324),(819,1823994134176776196),(820,1842008532686258180),(821,8523427205130032324789),(822,29319845686888028522807328),(823,136903627808916),(824,15302197373),(825,3547445),(826,1013428127954018461),(828,1474661),(829,16711491685),(832,2150116177182228783602249391816713),(833,123709488275589),(836,8560320698775009263749),(838,3514649),(839,3547417),(840,3318043),(841,3350811),(842,3416349),(843,3514653),(844,3547421),(845,1139537713545510976),(846,3547423),(847,19647258394216945212899336),(848,3252517),(851,3252519),(853,117661972242518),(854,3210116303932994347033),(855,14942340130748496445506),(856,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(859,3252549),(860,2271773491464582780496249394085892),(861,1139548160517324957),(862,1139528367697477686),(864,15302557821),(865,1139528366354800704),(867,16913170600),(868,138555175731253),(871,3547447),(872,138555177050236),(878,3547457),(879,3318085),(880,3318109),(881,76168156365343117472702519),(883,139104395583647),(884,3023177),(885,257515709381291294091886362632),(886,9445872495206566863053),(887,14610298737421724516418),(888,138004750196908),(889,12987070831176427577376),(890,4706086069875033720009534223843460),(892,3416405),(893,1860034479222349855),(894,8523418197930911801494),(896,9150485859658302169097),(899,194070715228233),(900,1134987379439861884),(902,136902150684724),(905,1139528367697264668),(907,16711360564),(908,963850593599782998),(910,500914421643819640010504582637496452988972),(911,3481959),(913,141303955193909),(914,31133049903833238445875225),(916,1153058409979633854),(917,3481969),(918,972894630655205523),(919,125358553333813),(920,1031443076219510932),(922,6678505068989487677580),(923,7711175919807901204502),(927,138553767493696),(928,16711606324),(930,3416445),(931,959370086870974611),(932,534854479687652686483510591621),(934,84628017399257081986621460),(940,4464580457792821968916),(946,616566985794377865346520776836),(947,1153058408100339881),(948,138555176222744),(953,954875284611965093),(958,138554573168781),(959,1013427027636813958),(967,4464580475937247166496),(974,2150098845719631791801134525636612),(977,125908511531209),(978,1117012568181407864),(983,1026900988382969909),(989,10330568530181138620436),(992,9335174029561080299694),(994,77380587638373577205129385),(995,279805582297411222432221700118),(1000,1139543212379906212),(1002,1026900988382969977),(1006,9335137996365679403184),(1007,1153060608197386433),(1009,4848070369274782622717381442863238),(1010,70126220906302428560302216),(1011,1396163717603188767),(1012,616563963369094323334083297414),(1013,1031441426146336915),(1014,4464621025926817783839),(1015,139104396026044),(1016,1026900988382969981),(1017,188022327271449),(1018,1031441426750709908),(1019,76473413554725100480798930),(1020,1153045214162182304),(1025,4807495641106408451693006390984883),(1033,1085493418036633764),(1045,1031448024424554697),(1046,139103590539457),(1048,2292184663456931848695686485114912),(1053,11806353092076257116189),(1054,1040457422433755271),(1062,2398324444605855211539),(1066,1121495822816559236),(1067,17181941933),(1075,11806425149670160539665),(1079,136903425425472),(1080,9445872513900076630220),(1082,77380587588826833606058132),(1083,9297807599672186118169),(1085,954843394345042041),(1086,125358553636948),(1088,15302557817),(1089,1031441426146369683),(1091,70126147096801536703266948),(1092,118761551470739),(1093,72846340934460285912645768),(1094,1153060604975890604),(1096,1116972980930379896),(1098,616563963479761275878819299462),(1104,124809201172684),(1105,3925084980185476482971337183888275180758286340),(1114,66527433515030),(1121,4706091024657542326584348369027206),(1127,9187564043776405520481),(1128,138550613057660),(1133,1013430326977274009),(1134,70125667467950870095790215),(1138,70126220906302428157190279),(1143,11843201538727830822919),(1147,132506655170758),(1151,11806208974138932191261),(1152,391853301903335431),(1153,136354543009912),(1155,139105000063037),(1156,2892057),(1157,227054990180374),(1158,154487222747158),(1159,3210048738393241862152),(1160,3383639),(1161,3383607),(1162,1265545583842869270),(1163,154485544902678),(1164,2287643980713353723924),(1165,3136239256746529644569),(1166,10330568524683647590420),(1169,1265559328744988697),(1170,391830761445179412),(1172,138552693194805),(1174,1396163717401862175),(1175,17181941996),(1176,26296534932603932728623129),(1177,15680241429891399680048),(1178,7969952822025367494789),(1179,1540278906014392345),(1180,10268639296),(1181,16980582636),(1183,1157562001754161216),(1185,8006751685094735937600),(1186,977347095474798616),(1190,1000352269977598010409483690016),(1191,141303955292224),(1192,9335137994714801275044),(1193,5132036482521540800242596785127576),(1194,7379454300749256466464),(1195,16980123829),(1196,619038331810757203084573065396),(1198,139104932921560),(1200,8560320698774472663204),(1201,235851754373152),(1202,176478126473248),(1203,141295566651456),(1204,34155954870289456265691158),(1205,9335137996365948010692),(1207,8707894651363880632489),(1210,69520614082128731253170208),(1212,3514721),(1215,8053587992),(1217,972894631594926281),(1220,16980385980),(1221,138548666081304),(1223,972894631259349140),(1226,756688860037677108),(1227,1153060609002873020),(1229,1000352269977598010409147957277),(1230,262470492037476332793191841836),(1231,77380587593330982787858601),(1232,968384434159108228),(1234,92367030222872),(1235,9445872513350387933352),(1236,1153060609606459549),(1237,1153060605445677230),(1238,8560262140434176327816),(1239,3416373),(1240,7969952819276588228755),(1242,14610298723676822274079),(1244,7895931627206777421888),(1246,27716673558),(1248,138551350526005),(1250,76473745654672370307825840),(1251,138552692867125),(1252,8560320698775009566884),(1253,9445872495206566756540),(1254,116561117970485),(1255,136899398647832),(1256,9335097462319832735945),(1257,711652310518341665),(1258,391851654850732063),(1260,3449161),(1261,4361245458677495051804528760528904),(1262,257520848017045989606123896840),(1263,5829855722268025618455),(1264,76171182117838041390874820),(1265,139100905971886),(1266,19647258394216945212899348),(1267,9335097462319832735908),(1268,1139534964633067667),(1269,139100905914525),(1271,15302197333),(1273,3514711),(1274,2810167),(1277,116558433525784),(1280,136903560536150),(1281,12987016787981905764384),(1283,9445818464106941358256),(1284,1153058409375523029),(1285,138550679355445),(1286,1121515618522431560),(1287,117661167575174),(1288,3579060201952221798408),(1290,136903426220116),(1291,11806479192864883712025),(1292,118761551708181),(1293,16980517093),(1294,1585329197751148561),(1296,1040433780048076967),(1301,34156213174255431157678112),(1303,13023869734385554604100),(1304,1157562008733712484),(1305,141303955292272),(1307,125357210992693),(1308,62870636590033324993511560),(1309,1117016416337518712),(1311,279805883643345844957060694033),(1312,1080990367828877417),(1316,29319845686869884097691656),(1317,9335097462319832473764),(1318,864776896871931929),(1319,3579051193653321211912),(1321,16980476129),(1322,3210048751038095368212),(1323,1008874492694888500),(1326,1396207699544694809),(1327,3449113),(1329,136904231526496),(1330,19647332181193240051105812),(1331,11437274089914821238809),(1333,140754468847806),(1334,3579060207452397240342),(1336,7379409246058533036055),(1337,16912810037),(1338,1153058409174278345),(1339,1031443076219043973),(1345,123159530176565),(1346,99136086640974748803276808),(1347,62870636662092569238446216),(1348,1121523316177813670),(1349,3210026233039891406868),(1350,6936754982421794029713),(1353,7822131103828367581207),(1354,9445746394416463552672),(1355,4464580488032411901977),(1356,132506655170726),(1357,815247201609703581),(1359,16913170553),(1361,8855401035659521876039),(1362,1044962122310688903),(1371,139101174472878),(1373,72846304040972138493051015),(1374,435580207154399965940830382033066233430045),(1375,1080989268317249641),(1376,8855464092651978825812),(1377,1153058409375506633),(1378,16913301625),(1379,7379517371482253041727),(1381,5192923331761425261497769799622866),(1382,1117003217701371920),(1385,106389641527147772022104089),(1394,17181941869),(1397,1117010919383703672),(1398,972894631594729605),(1399,14942159953224739758086),(1403,15975159608603635302422),(1404,968391031363379357),(1406,118210385412126),(1412,9150490364358582894712),(1414,118211795779732),(1415,118209714241566),(1419,140754468454511),(1420,968391031027835037),(1422,16980517052),(1423,2398355985748178763798),(1425,981902380337037398),(1426,7969961829224622252167),(1427,34154847921514998585786385),(1428,3210026235790281138201),(1429,15827585656013958856718),(1430,227053312335894),(1431,9150670547930928717944),(1432,436899747228540953),(1433,574468863618817452035002777672),(1435,7969952814325094727812),(1437,4827787959666002072814074915397640),(1438,118211727753246),(1439,118210922348574),(1440,1121528813937418453),(1441,75264155684704446714396840),(1443,154487893917728),(1444,3579028655863706583048),(1446,1157552663086809254),(1447,9482671416008282546342),(1452,65289669010057028514799751),(1453,140754468872397),(1454,62870636662092569238446220),(1456,53198639737299335484866695),(1457,136905372795096),(1458,7895918079571503816727),(1459,10330505461644010897415),(1461,1396151622303997977),(1462,1067478469435760772),(1463,1396172513696210991),(1464,75264155698215245596508328),(1465,1121527164670107874),(1468,1585320400047513617),(1469,15302197301),(1472,16912810085),(1473,126458200121478),(1474,15302197369),(1475,16912810105),(1476,14228455545),(1477,16644374653),(1478,1139548160853377249),(1479,16644374613),(1480,1153060609606951141),(1481,4058752127208035762198),(1482,16912810069),(1483,14228455549),(1484,16913301672),(1485,756688860038013012),(1486,1134999471584419869),(1487,436899747228549142),(1489,1153060609002479790),(1491,6641530511650326749316),(1493,111225344855152483302383633),(1496,15302557864),(1497,14228455525),(1498,34155954870289455863037974),(1499,1035937876733272169),(1501,1139548160047677613),(1506,1585320400517603359),(1508,1121526065091354820),(1510,972895731307823254),(1511,1121515618656649288),(1512,959366237707739270),(1513,16980123805),(1514,1121527164602982497),(1516,1121515618656649341),(1517,1031448024021876937),(1519,1540287703248609302),(1521,77380144848956865694474416),(1523,1126026915805282482),(1524,824256599485046934),(1525,2695489),(1526,118761551708293),(1528,7084369445413185912855),(1531,1139547610426384585),(1532,1085495069048881318),(1534,10330613566177009647636),(1535,1153058409375604949),(1536,71335183677961894102401192),(1537,11806208971389683367967),(1539,1153060606586691772),(1541,1135039063399170237),(1543,206716307120201),(1544,972894630990553221),(1546,1013429776953188487),(1547,8855473093258928529472),(1548,1153060608801169580),(1549,1396163717401862169),(1550,1860034479021023257),(1553,16980517069),(1554,1044962122311262409),(1555,76473745654669070162059409),(1556,10330415389101976133654),(1559,1540278906014343187),(1560,8449581680390569533588),(1561,12987016787980898795549),(1564,12618036865012607426579),(1565,1031443076219478164),(1567,8707908163812835532964),(1568,13691584671),(1569,9445818456958840676512),(1571,136901345738806),(1572,3210048738393241862164),(1573,972895731106570390),(1574,193528073035808),(1577,16980516925),(1578,16980582588),(1579,1153058409308422345),(1580,188022327025683),(1582,1612420065218322502),(1583,3210026235790281138205),(1585,1153058409308528856),(1586,279805884528888644087987830792),(1587,131957302001805),(1588,1080994217999245484),(1589,11806353092075787255839),(1591,126457528705126),(1592,1139547610493411541),(1594,1153058409375523017),(1596,9335137996365948010660),(1597,139104194404535),(1599,77380587629365827322159252),(1600,9335137999112780685444),(1602,14905446628856175190060),(1605,968391031967555785),(1606,118211795853513),(1607,1396163716931960851),(1608,118211795460249),(1609,72846340893922941463986312),(1610,136354743689336),(1612,77380587521266241387331744),(1614,11806208974138932191257),(1615,9335097462319832539309),(1616,118761551274131),(1617,8449581680389965119635),(1619,138555109965944),(1623,138553498476640),(1624,138555109081189),(1625,138552827387990),(1627,15089828501747556081668),(1628,188022327074841),(1629,124808865546388),(1630,10330469432297236119560),(1631,12986944719391476154397),(1632,977398225181523992),(1633,1121515609998917656),(1634,30830043577577798159613956),(1635,138555109081141),(1636,136354743648309),(1639,391843406298685460),(1640,136904701681871),(1642,116558434082840),(1643,125354527105048),(1644,954848886466486293),(1648,9334809172561394999328),(1649,864795044384989340),(1653,117111478493317),(1654,7969952820925856006277),(1655,584377824689863854081204355269),(1656,112162401148982),(1659,1071984270166999175),(1661,5050894465311299326956853083291785),(1665,188022327271443),(1669,15089914069593136472110),(1670,1540287703248461831),(1673,279808000370424893023302664236),(1674,119860593524904),(1676,12819202207),(1678,1589788262325731348),(1679,14905446628856040955950),(1680,756690507694350397),(1683,1540278906215915527),(1684,16980435137),(1688,53199193144132843315757192),(1692,10330568523584068886553),(1697,9445872504003733766317),(1698,1153060609606459566),(1699,1062977070777655460),(1701,168797668150216573936684183444274720972806),(1704,1000352269977598010409617891360),(1705,84628386433217747979804692),(1706,9150287705672744869909),(1709,1040457422299799716),(1711,31435871731111196889497625),(1712,702645111263600673),(1713,1139547061341118584),(1715,9335137994716478873769),(1716,31133049917338538226163732),(1722,1585320401255530525),(1723,136354743648341),(1726,9335083949870810767524),(1727,136354542321694),(1728,136904768757976),(1730,5111761501465225093730987721425028),(1731,136353133355128),(1733,574473699433001609407595872390),(1734,136904768757961),(1736,508960088569397265),(1737,11806425149670160703520),(1738,9150661540731674001528),(1741,1153060609606402205),(1742,1031441426750709913),(1743,1153058409308299417),(1744,140754468593854),(1745,16711688277),(1752,9150666049822886010953),(1753,8560320698774204096645),(1758,136352394838068),(1759,10330469431197724491796),(1761,1153060609002422429),(1763,8264843959344669401113),(1764,810742502202318983),(1766,1153060609606852813),(1767,112163609108552),(1769,3579060199205053341716),(1771,4848070369274782622717381442863237),(1773,9445872513900076630225),(1774,7084410015749225414812),(1775,42041541452770861791971978035911262340),(1778,1044962122512392367),(1779,9335083938325132976273),(1781,29319661151891647279530009),(1786,70125372315538792245166215),(1790,123709285892126),(1793,176477455179801),(1800,1153060609606541471),(1801,1031444175731146949),(1802,136353669611573),(1808,959382732462407812),(1809,9187518997333227937940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c171818303e1 0x8ca101c10d043e 0xdcc279854f058a 0x81c13e423399a2) (w 0xb142c88dc885c7 0x2f241b689e11186 0xa44279854319a2 0x4343ff42ed8166)) (q (w 0xcae08687750596 0x87a1a5c48d0cd5 0x43440641838306 0xb8e171813286f7) (w 0x2dca1dac96106d9 0x115e05982910fc6 0x2d0a04ec4190139 0x2cc14884830dfa))) (q (q (w 0x12ae4ae8768892f 0x60c242837b0a86 0xde400682e286f7 0x8a417684570c2e) (w 0xb144ae838b0466 0x60c08680b30522 0x80c5ea854309e6 0x37346ef422987f2)) (q (w 0x1c3028633058a 0x126424884570716 0x43427985430452 0x1dc45742298306) (w 0x22fc51880571b3e 0x4341bd822911c6 0x351416742298306 0x2f5430286330b5e)))) (q (q (q (w 0xa4411487890f2a 0xd24101810d0166 0x2022086c1830656 0xb1433c418380ee) (w 0x2ec2086c10d043e 0xb0c059829116e2 0x2e5a101c2c30816 0x80c1c580370586)) (q (w 0x41c5b24203806e 0x1b441618670843f 0xdc1018bf70696 0x108460a80d48453) (w 0x348440c40d5885a 0x20240268b4e8467 0x315c161839d0612 0x1d22171c9350a9e))) (q (q (w 0x109471142ed86ea 0x644077834d0eae 0xafc0868193149a 0x11140b685208657) (w 0x5b622e84630bba 0x1c6c27686331739 0x4340598d530d1e 0x202422182e28697)) (q (w 0x2f4077879b0696 0x315c161840d02da 0x5b62a7832b1112 0xd2c20f839d1029) (w 0xb0c3a8879b1012 0x11405e80ef092e 0x5b447283cd1c46 0xcac2a78c570586))))) (q (q (q (q (w 0xd9409e416d94c6 0xafc176888902da 0xfa405982910586 0x80c114888905da) (w 0xb0c0598291057e 0x110c507413d806e 0x5b6444885515da 0x15242fe8c7f1731)) (q (w 0x3c42ee88950482 0xb0c059829115da 0x1524120420382da 0x5b410183650612) (w 0x222416180b30522 0xa2c62a8b9882db 0x80e2a182c308ba 0x110c0c1c1831731))) (q (q (w 0x80e2a182c30406 0x2d320c1c2c30305 0x5b40c18443009a 0x189a026c2030c06) (w 0x13cc301845d050a 0x178422c80c28453 0x118c146836c8187 0x9041bc81328483)) (q (w 0x13cc30c82290bc2 0x1360b68203009a 0x11140c18e130481 0x1340b683a1073e) (w 0x1341d081828407 0x8a4291418382da 0x80c0c184f30a86 0x4f40b6804d00a2)))) (q (q (q (w 0x8cc3ff404d806e 0x4f600785c680a3 0x150c406804d1765 0x4f20b6c0370586) (w 0x375c6c2413d8022 0x2dca0c1c4f30392 0x2ec427986030c52 0xdc161804d02da)) (q (w 0x5b607f8cbc809b 0x80e2a184f30769 0x71c14186f117cd 0x60c1eb844f0406) (w 0x13cc16187e3001a 0x60e05982910a86 0x279c2c682890c49 0x16c430384e48453))) (q (q (w 0xdb4144888d0c42 0x60c64f822906fe 0x2cc14887e3000e 0x60e161854309e6) (w 0x8a642d805710b9 0x17fc0c1840b0391 0xdc05982910586 0x60e1fc804d0a86)) (q (w 0x13424981e71015 0x11fc53141838306 0x60e02680370306 0x11fc46585f31159) (w 0x19720e4c183009a 0x17cc45f80570d82 0x1ca20c1c1c90306 0x60c50a41c9863e)))))) (q (q (q (q (q (w 0x11fc42e4183806e 0xb9c58f423390be 0x1a1c5b382868483 0x61c14883590daa) (w 0x60c2448a62850b 0x4aa0c1c04d006e 0x2a6c34782110086 0x6f427587bd0e36)) (q (w 0xd643ff88111032 0x41c0a380370522 0xdc01685090832 0xeac0fb85af102a) (w 0x119424d86010166 0x139c026810d024a 0x180446783a90306 0x1342ff8183009a))) (q (q (w 0x7de2ff802c8087 0x60c02181930ffd 0x10e0f383ab021a 0x17bc40c831318a9) (w 0xdc4048479100e 0x79c0218211809a 0x126c23282108087 0x60c273804d024a)) (q (w 0x84608681e70752 0x2f5410881f71731 0x79c0c1804d006e 0x136c044813c8513) (w 0x6f447d40899a32 0x16b404487bd013a 0x7dc40487ff0326 0xd64108847901de)))) (q (q (q (w 0x79c0a38183009a 0x2cc14883ab021a 0xdc0218243061e 0x27cc68140898512) (w 0x4ac60d80050d9a 0x126c342805b08a2 0x41c60e8b3b1202 0x494148835908ca)) (q (w 0x92414a41f78752 0x1ef40e78a0701fe 0x13742708bf91a2a 0x7dc404847109ae) (w 0x139c02687ff0326 0x79c021831f028e 0x152405983ab021a 0x2240c185a10c76))) (q (q (w 0x43460e80b28087 0xd6411c88148113 0x1b6c40887ff0522 0x7de347871b0d1a) (w 0x7dc044863b0391 0x244c0018171025e 0x293414883590a12 0x2cc08681070306)) (q (w 0x1a9c021879b0756 0x4bc05f81708007 0x1bbc00186850e9a 0x60c526829106b2) (w 0x1ffc059810d020e 0x10c3cd88110756 0x2262598b9e8007 0x1b3c34781a10e99))))) (q (q (q (q (w 0x2240018cbf0e36 0x41c3ff879b070a 0x2cc14883590a12 0x4341d58043149a) (w 0x27ba001c8090306 0xc23c880707f2 0xd9c04341a1809a 0x4c41b48453101a)) (q (w 0x1c5434786f90e56 0x1064501871b0e22 0xeac52681a1102a 0x1e6c06581830976) (w 0x11e4403810d0086 0xe0f3804d0006 0x1b4c342814b0255 0x28340f388068087))) (q (q (w 0x21e026800303ce 0xc0268bcf1011 0x21c01b80570586 0xe043845109fa) (w 0x13624684791131 0x22aa043c6dd0ae1 0x13602688970906 0x32e1c5848d1151)) (q (w 0x9fc01385f70099 0x60e001810d024a 0x68611582351061 0x9c0e4c5f5117d) (w 0xc086812504fe 0x8ae2fa80028423 0xc13f8027067d 0x2f2211ac10d024a)))) (q (q (q (w 0x90e2a184f319de 0x2a240f98dc903d9 0x2cc14884050b62 0x230a0f6c00304fe) (w 0xa262798007072e 0x31542c682dd0265 0x13cc6a1820f1276 0x181c5f341338a86)) (q (w 0x16345914295888a 0x82413e829503c2 0x7cc3f4800d0266 0x350c0f682890396) (w 0x9fc01380b30522 0x13cc08681250006 0x60c1d485ff0a86 0x84424488bd17aa))) (q (q (w 0xc13f8027046a 0x2022099c10d024a 0x83c0e8835f03c6 0x2f5420285b11512) (w 0x9fc0138489117a 0x1a2408681250006 0x115427985431496 0x8d4108813306da)) (q (w 0x9fc01388088397 0x7b608681250006 0x4d2104c2dd18a9 0x7b41048a2119f6) (w 0x292c0e58b23052a 0x150c11a81330406 0x9fc013821109e6 0xea408681250006))))))) (q (q (q (q (q (q (w 0x288454441338306 0x90c6ef84710b1e 0x11e40c183a907ae 0x242a184f30266) (w 0xa44001827f04fa 0x17fc30e40098166 0x176c004813d0b1a 0x4f42c6893a8013)) (q (w 0x4cc27980090162 0x191c32189a68013 0x4f2004c0090163 0x9fc600858d09ae) (w 0x81c2a184f30006 0x60e26b8132826b 0x7141af844b03a1 0x4f42c682031792))) (q (q (w 0x2409a883d0306 0x2666880b10266 0x11e4004822b115d 0x2600185f70266) (w 0xa443018551059d 0x9fc08681250166 0x832058c0090006 0x2600482c90c96)) (q (w 0x8ac00486330161 0x2c600183c70013 0x4f2059c5f10005 0x242374133885a) (w 0x2cc46441358006 0x18a463141838012 0xc1db847917aa 0x4d40c180090166)))) (q (q (q (w 0xec40c40038162 0x2cc0f8810d0006 0x2ffc24040038012 0x266c68d810c7a) (w 0x159c2ae867b1139 0xab418b40098012 0x2c616080368077 0x352059c6490c05)) (q (w 0x20ac5ed83cf088e 0x305446e40d586e6 0x1c37a410d827a 0x117c03882c51b16) (w 0xdcc2ad84990006 0x5fc3ff41358fd6 0x135c68a41838f7a 0x74615f83168397))) (q (q (w 0x20320f6c5f50e19 0x195440c81ed134e 0x2e0c67641ed83a2 0xafc079813b0407) (w 0x110c05a81af035a 0x10b42008a950ade 0x122432b80031a2a 0x203411d8b80816b)) (q (w 0x7b426880b51056 0x1f7c27c40b58cae 0xafc2b5803714e6 0x2d46c084c70596) (w 0x195c0f680030912 0x102a0d6cb97016b 0x6b440c81ed899a 0x2b9451540b5816a))))) (q (q (q (q (w 0x203415f8678835b 0x8267098398840f 0x135c6d187df100e 0x81c0e888190c96) (w 0x83668e84ec840f 0x2f4c4bf85950f35 0x2d440585f90692 0xafc01b82b30ffa)) (q (w 0x74440c82071012 0x135c7098c68816b 0x24bc42b845b037e 0x202422184dd0c42) (w 0x205c31c86050096 0x205c0e8cb87016a 0x354c3ba4207816a 0x2e2a108c0bd132a))) (q (q (w 0x2d45c7422b816a 0x81e1038807046b 0x33c5db849f1031 0x205c23b85fb0bca) (w 0x179418e40cf816a 0x33c144c8090487 0x33e40380b5102e 0x205c40482350485)) (q (w 0x255c01b4243816a 0x1ef407f8c29052b 0x1dd4115881909c2 0x1cf4347824308f6) (w 0x81c11a8807019e 0x3ee07d8036819f 0x33c3cd8bd3170d 0xcda067c0b5102e)))) (q (q (q (w 0x81e05a881709c2 0x181431c81bf0c41 0x8ac5e98818837f 0x201c64689548487) (w 0x6fc01b88150bee 0x1ef468a817b12ae 0x205c198820709ae 0x2d440b8b87016a)) (q (w 0x5ee3fe82430f36 0x6fe2f285e90639 0x5ee0bd82079012 0x5ea121c207102d) (w 0x33e05a8817019e 0x2d440b84750511 0x8d440380cf1016 0x205c11a880703a2))) (q (q (w 0x1e8c5c240cf816a 0x8ac18e880902f7 0x74605a881708a2 0x72e26e8c230395) (w 0x44e24783730225 0x3452115c54b09b1 0x110c23b84dd1306 0x5ec144423589ae)) (q (w 0x19d401b417b88a2 0xafe2f78b9a8513 0x3bc3cd805111fd 0x4ac34686db059e) (w 0xafc3ba80ff02fe 0x1ffc05e86110522 0x1462f78807019e 0x3452067c0ef006d)))))) (q (q (q (q (q (w 0x1ff215fc4d71896 0x13843de80510076 0x2e5c23c844308ba 0x1c6c105403b9032) (w 0xab43fe82110d1e 0x265407787750f36 0xb0601b84511012 0x28e2161c48d131d)) (q (w 0x1ef4487805504ca 0xdc4008107037a 0x1e6c05a87ff0326 0x20543a88085188e) (w 0x20141c3841916f2 0x13ac3cd840d0586 0xdc001880f0416 0x2d43ff81930582))) (q (q (w 0x41c623420b9012 0x244462c81d884cb 0x82c38d870f0d1e 0xf8c13281731022) (w 0x64c001880f006e 0xec40480b50ffe 0x17c42fc89a51032 0x202201dc6c71032)) (q (w 0x2f4418b41d986a2 0x1ef402887fd023e 0x20645ca880709c2 0x2e544038443057e) (w 0x17c4160411f8076 0x47a0ecc1d9100e 0x47e40c81d917b2 0x1b1a0ecc419145d)))) (q (q (q (w 0xda105c11f0cde 0xc4ba427584ea 0x17e40c989a4857f 0x1ef2160c0b50ffe) (w 0xab43fe81bd09c6 0x11145cf8d150982 0x2d43ff880108ba 0x1c5c3ba82650582)) (q (w 0x31043de4265806e 0x200415687fd037a 0x130401b80b50ffe 0x1dd4132848d057e) (w 0x20642f882c10e2e 0x82c404811f0076 0x1cd201dc819172e 0x14dc54b40ef81de))) (q (q (w 0x324109411f870e 0x157c40b4265830e 0x9f613f827c855b 0xda074c0e9006d) (w 0x9fc079428f851e 0x3ae075803681e7 0xda06dc0db006d 0xa2c01b40df81be)) (q (w 0x3c607880368517 0xda146c28d006d 0xa0c01b42a98552 0x9ce13980368507) (w 0xda15fc301006d 0x70c01b42c18606 0x71e0e380368387 0xb3a161c27f05a9))))) (q (q (q (q (w 0x9fc16842c584fe 0xb461898036859f 0xda16ac9a9006d 0x278c01b42e3861e) (w 0xc0658c803685db 0xda181c935006d 0xd6c01b430f95f2 0xc5e13f88868627)) (q (w 0x338a016c02d006d 0x2a6c01b431d84fe 0xcde6d980368657 0xda18dc27f0635) (w 0x9fc013434b9ace 0xd3613f8958804f 0x200a1adc27f1bb9 0x9fc4a9436984fe))) (q (q (w 0x38613f80e086db 0xda1bdc27f09f1 0x9fc3b2437f9746 0x31613f80c48717) (w 0xda1cbc27f174d 0xbc01b439d8e5a 0xe7e1ed8036805f 0xda09dc27f0275)) (q (w 0x236c01b40138026 0xeae46880368743 0xda15dc2bb006d 0xb6c01b43b58e8e) (w 0x30e061803685b7 0xda089c27f0225 0xc458403781de 0x13cc1bb40ef9172)))) (q (q (q (w 0x32643fc813c84ff 0x243ba43778ca2 0x23021edc3a90f26 0x102a1f4c0ef00ae) (w 0x1334368844d0012 0x133413843f98752 0xfe447e863708d6 0x177415689e087f3)) (q (w 0x18441b98c31034a 0x6962b7848707f2 0x10160d28c9507f1 0x10b630682730bc5) (w 0x69420280090ce1 0x4ca0d2c3f90752 0x2a3419541338842 0xafc14742e385c6))) (q (q (w 0x1eec435427384e6 0x39e0738a76857f 0xfe660880dd07a9 0x1554202c4430801) (w 0x110c23e8bec8843 0x11f42218b250a2e 0x2d645e644218842 0x13141c884728897)) (q (w 0x110c23e82d70242 0x42090c4050842 0x108620284cb098a 0x48621084cf0241) (w 0x36422d82d706bd 0x1014221847d19d6 0x101666b879285af 0x11f422e82d70241)))))))) (q (q (q (q (q (q (q (w 0x14dc2fd41218886 0x1a0c640857485af 0x1972210c1210c5e 0x6a43db444f80ae) (w 0x16142ab84fe8353 0xbc458f437186e2 0x157c0e1850688a7 0x115e2fb8cc288ab)) (q (w 0x1166404852910b9 0x217422c8a01118d 0x46e08d881688b3 0xdcc1e7855b0485) (w 0x110c3f5807104b6 0x156c40b4243891e 0xfb42cb41138226 0xb344b781c1165e))) (q (q (w 0x11142ee83730562 0x2a089c1130486 0x17ac089425b87f6 0x48e25981228227) (w 0xf2c1f683fb06ad 0x123c1b9855f12de 0x1fac03884450bba 0x274412d43fb8486)) (q (w 0x96e2ee83cb062e 0x96c2ad84430235 0x1c424783730226 0xfec3f584450486) (w 0x12c2f283aa80e3 0x3a409a88171012 0x367422183fb00e2 0x111c25380f280e3)))) (q (q (q (w 0xdcc22d84630bba 0x3a089c55700e2 0xd8c1b880691926 0x32842ee8445062e) (w 0x155c1b9845b0aee 0x108c1e241138226 0xe7459b411b801e 0x66a09ac3730226)) (q (w 0xc0a08dc11b085e 0x4d2121c3370bba 0x44c12183730236 0x87c42141138aae) (w 0xffc089411b877e 0x11dc05c411386e6 0x21dc3ca41358226 0x1e140c887608487))) (q (q (w 0x179462682430096 0x1c40898477087a 0x1e5452e82008487 0x25442e588531192) (w 0x17ac0e184550552 0xdcc121871b0d9e 0x4d41e0855700e2 0x90e2f2811308ee)) (q (w 0xd5a12dc50b0d09 0x32ba181c447088a 0xd5e23b83178c7e 0x90e08984870486) (w 0xd5e089848706ad 0xf641b8c0691be9 0x11c02282a6873b 0x13c18840458792))))) (q (q (q (q (w 0x161c0e38506808f 0x71e15d886c809f 0x44c23b8a1b1965 0xaee2f287da854f) (w 0xf642f580df1975 0x11dc5c183c900e6 0x4d41b884f30226 0x90e1b985570486)) (q (w 0x32ea10fc21f13bd 0x6040958311817a 0x12c038851e86e3 0x96c3ac43c1854e) (w 0x179447683110256 0x13cc02583c10302 0x22841b984db043e 0x44c23b88130486))) (q (q (w 0xaec1ab82a700e2 0x204c12188a109b6 0x70a10fc2a70096 0x4d410f82438bd6) (w 0x155c12189c8843f 0x149209ac21f026a 0x4d423b88430096 0xaa405c41358226)) (q (w 0x17ac0898477026a 0xcec02380448173 0x27242ef8373009e 0x1a141b840458aae) (w 0x41c68c87d90df6 0x11c197886a808f 0x155c027848711aa 0x1234463885106e6)))) (q (q (q (w 0x44c05c894508ee 0x36f2023c4510752 0x13e05c8113091a 0x1f6414e84c10379) (w 0x3c1e484db0706 0x64c169839d00d2 0x2144083804f1286 0x1c40068007008a)) (q (w 0x223c22883a9128a 0x2e4463848711aa 0x204c0898477091a 0x1f62006c55706e6) (w 0x231c59880459b0e 0x205a027c5dd01f6 0x4d642880fb8552 0x11441d4804f1289))) (q (q (w 0x2354006881308ee 0x44c243848d0172 0x362ab89c906e6 0x18c2027cdbd10d5) (w 0x17242e285d7008e 0x155c4e4800d0a0e 0x123405c80fb06e6 0x70c40b400d8226)) (q (w 0x2e4089848d001a 0x160c22a8816801b 0x2e41b9800d11fa 0x362f88113091a) (w 0x2e40068a1b11f9 0x2352006c113091a 0x21ac0c9817f1afe 0x66a023c0710f26)))))) (q (q (q (q (q (w 0x30446508891055a 0x20ac099848706e6 0x36f205cc00d11aa 0xe9a079c07101e6) (w 0x1c2538ced0a8a 0x134c2ee844701e6 0x121c1b9845b08c6 0x235441581330242)) (q (w 0x5dc3ec8047001a 0x1c43c980b90f6e 0x37606e8ca28173 0x4f2079c263102d) (w 0x34048811389b6 0x1f640c8876b02ea 0x2e40c487b70302 0x182a048c0710f26))) (q (q (w 0x3ca037c30900de 0x1940488425072a 0x5d400688f900de 0x1f640c8876b008e) (w 0x2e40c487b70302 0x1edc44180710f26 0x1c43c980b90312 0x1960768b08808f)) (q (w 0x32ea037c0dd1876 0x1961b9888300ca 0x272401188831611 0x8e032806f0786) (w 0x1a3c38d8a1d1599 0x32402a80470262 0x3447c80230f6e 0x1a7a011c0710f26)))) (q (q (q (w 0xed442882e7020e 0x70c154824f1612 0x23e440b8acd00e6 0x11c0388793001a) (w 0x196011886b00aa 0x8c03281f903a1 0x1963d188c68047 0x8458440238046)) (q (w 0x2354243837308c6 0x111c22d40218046 0x235424383730042 0x8e402740218046) (w 0x1a3434786db0e36 0x41c6a989690112 0x1e4c478888f10a2 0x1edc6ad88eb01f6))) (q (q (w 0x11c05e80cf051a 0x23e43d188c700e2 0x70c1584023801a 0xdcc0118cbb102e) (w 0x121c15680d48047 0x84011806f91aa 0x1be010806e8047 0x361a048ccc70045)) (q (w 0x77c5f485df13a2 0x41c08088510fb2 0x244038879301ea 0x313413140b98abe) (w 0x312434783830e36 0x8402380b90032 0x1c43c98023019a 0x54441889100de))))) (q (q (q (q (w 0x103428c40b9902e 0x1a3c488871b09d6 0x1bc01080470d0a 0x376157886a81ab) (w 0x20ec06e40ed85e2 0x1294349813f05b2 0x1b540a881550432 0x1b144d7869712f2)) (q (w 0x6c00b80ed0502 0x34e414b813110a2 0x4478888f01aa 0x2e43db8817019a) (w 0x11c011806f0f26 0x6038800d11f2 0x26bc0a8801f0501 0x403240178d2a))) (q (q (w 0x86465b812a8003 0x7e02f8b488037 0x2fa416181f30561 0xdcc3fa8cbb0bc2) (w 0x98c161405f80e2 0x7e084801e80cb 0x2f400f840d00c9 0x361c2c6805f120e)) (q (w 0x41c3ec838310a2 0x11a465c846701ea 0x11c1d4886b0c0a 0x19dc00688f90042) (w 0x223c0008c590cb6 0x9c475891104f2 0x1e8c46380910046 0x7e038879300de)))) (q (q (q (w 0xcc426d836d125d 0x1f6202fcbd30c72 0xa5c428805f1a72 0x1edc10c871b0d1e) (w 0x3164334801f17a6 0x23c4447891104f2 0x23e40378001008e 0x8c01388eb001a)) (q (w 0x231c03887930122 0x32400d401f8f46 0x23c44478bd30f6e 0x1a1400080910046) (w 0x3447c801f0e1e 0x1c43c987a3118e 0x4f200dc04700de 0x51c6f381e50946))) (q (q (w 0x9e308800d08a2 0x3246df8cb70431 0x98c20180270f6e 0x223c00d886b102e) (w 0x8c000802111e2 0xf9c27486850122 0x104c2068a1d0ed6 0x1e4c00f870f09d6)) (q (w 0x11c3d188c700e2 0x6037800d11f2 0x15ca00dc4cd040d 0x1ffc40a801f8326) (w 0x202c4028bd30396 0x206464887750036 0x860df88090bca 0x20142f28ce11031))))))) (q (q (q (q (q (q (w 0x202c010879b0312 0xc4c3ba401b8036 0x17ac0df88090036 0x1374104401b82f6) (w 0x135c638856b0043 0x6c40b80030396 0x18ac3384027846a 0x11e422184cb098a)) (q (w 0x9c105880b1032 0x114a013c01b102e 0x1dd2023c3270216 0x156c4ae405f8572) (w 0x19600d8817091a 0x4dc162828b18a9 0x113411d813309e2 0x12342da80b50c92))) (q (q (w 0x1be032801b102e 0x2240fb821118fd 0x1e6c6b0810712d2 0x114438b802d0eea) (w 0x9c40480b50ffe 0xc407848d0b6a 0x18cc037880b0ffa 0x1f02037c01b102e)) (q (w 0x31fc072831d06b6 0x1bc1628c5510ae 0x16d405a80030c66 0x1be00d8817091a) (w 0x1bc3a0806516f5 0x1132032c01b102e 0x2ed4624880b017a 0x2d43de81830202)))) (q (q (q (w 0xc40783870b6a 0x194402801b102e 0x3102037c0271012 0x1814319806f1b9a) (w 0x19403b801b102e 0x205c02f80271012 0x39418d405f8036 0xc22683f309aa)) (q (w 0x163462040718c66 0x202c04e87bd1276 0x2d43ff871700e2 0x20142da801b102e) (w 0x9c404806500ee 0x202a038c05f0ffa 0x41c03784d50f8e 0x17c3fe80710eea))) (q (q (w 0xc4078065100a 0x6c40b80b50ffe 0x1da02fc0271012 0x6c40b806b1436) (w 0x17c40a80271012 0x3122032cb9900bf 0xae43ba81830202 0xe1c05e80510ffa)) (q (w 0x1ef4709880508c6 0x135426884c714ea 0xc40780b500ca 0x122440c80271012) (w 0x205c02f803b1016 0xec405863d0036 0x6e00d881700be 0x163468a40279712))))) (q (q (q (q (w 0x102c49d84dd09ae 0x6c01388170076 0x2e5400d81ec804f 0x9c405801b100e) (w 0x2040758162804f 0x14620885ba8077 0x27ba02fc5f1089d 0x6e00d8807004e)) (q (w 0x4cc4c483550669 0xe2424985b5098e 0x80c1b140278752 0x15bc200813b088e) (w 0x131c26887a50dda 0x121c5e982951a52 0x494013865104e2 0x114402b86aa804f))) (q (q (w 0x9c2f5829480cb 0x6bc08a4027899a 0x1ae3288783092a 0x12c3c289b9024d) (w 0xd24273806500d6 0x1be1ed806b8ca2 0x1bc0d782cb0959 0xea427384cd00d6)) (q (w 0x19411e4027804e 0x7e400d406580ae 0x1be164801a80d7 0x267c664407184e2) (w 0x6c32882c904e2 0xe9419c408189a2 0x1bb42c487dd0ba2 0x9643d2813b072e)))) (q (q (q (w 0x193c262845d061a 0x1a0c22184750842 0x134401386510a7a 0x6a048c081057a) (w 0x17ac0408091068e 0xd541bd827a8103 0x3322048c6510912 0x26240488a530b1a)) (q (w 0x9c268808107ae 0x17ac48140918bd6 0x1c2048c06f0122 0x244038c4cd0bd6) (w 0x2d662a8e148123 0xb2c1bb848b1171 0x6bc32886210c0e 0x2042f582bd00ca))) (q (q (w 0x36405140658122 0x4f4181826108ba 0x39c3768441011a 0x1c4245827b09e2) (w 0x19417f830d156e 0x13440408091035e 0x9e03580270ca2 0x6a032c58d0279)) (q (w 0x12c440407183ce 0x32740f38d7e8103 0x2460f38792811b 0x244c26a87e70fb1) (w 0xb9c04686d303ce 0x380c64e8d7e811b 0x20404680908147 0x79c435408d9312)))))) (q (q (q (q (q (w 0x2060138081011a 0x20445f81e70765 0x5d462440818162 0xe1c43a827b017a) (w 0x218c4bf8bf10ac6 0x122400186490c06 0xea4114886b10ba 0x275452a8514811b)) (q (w 0x333c0704091870e 0x9ec05e81750122 0xb34301856310ea 0x2461d486490912) (w 0x332205cc19f071d 0x23404081c90122 0x2d2048c291004e 0x13543e58b2905ce))) (q (q (w 0xb34015833f00ae 0xa44046809104e2 0x2f7a02bc081004e 0x17ac02b408d8526) (w 0x301c1c040578102 0x6a040c9cb0c42 0x5e4023405780ae 0x2d615a801a8123)) (q (w 0x18142d9831d0c41 0x376354851281ab 0x1e4a073c1c10035 0x156400d40eb8bca) (w 0x3ce154801a81db 0x22aa03ac0750035 0xadc00d40f5860e 0x4560e4807081f7)))) (q (q (q (w 0x191c08a87c51721 0x3d400d41158036 0x280442e4115822a 0x136c6e6813c8243) (w 0x49e31986051b42 0x18cc00d876701e9 0x4840c981ac81eb 0x1e1426a88bd0832)) (q (w 0x226429a85f9047a 0x166c46288c101ea 0x45400186050c62 0xadc42140f58c66) (w 0x1f34500885d064e 0x45600d831f01ea 0x5fc08a824118a9 0x8f43c2811b0f9a))) (q (q (w 0x45607d88430bf2 0x181408a8e1101e9 0x2c8a07ac1210c66 0x6a08ac4db09c6) (w 0x159400d41218a9a 0x4ee2ae801a826f 0x6a0bbc1e30035 0x45c44841798386)) (q (w 0x77400d41118222 0x5ee00088e0822f 0x6a0c1c2af0035 0x2400d419b859a) (w 0x6b6565861c8013 0xf820d7c5670035 0x2cac36641bd80a6 0x23aa0dfc92d0216))))) (q (q (q (q (w 0x32820e0c5350a7e 0x5fc3c341c3890e 0x1e1a0e4c9d30f9e 0x1d8a0e5cd611b8e) (w 0x1e1a0e8c74b0326 0x1e4a0eec18f032a 0x1e4a0efc7d902fe 0x5720f1c7b7030e)) (q (w 0x1f5206dc14101b6 0x12c35e415d8696 0x137409e41ed9086 0x15644b541f389ae) (w 0x7e6100801a83ef 0x22100c0ed0611 0x158c00d42038752 0x8262f5806a840f))) (q (q (w 0xc240fb838b0239 0x4763d7835f06ca 0x87403b420b8e12 0x12c3d2848d03ce) (w 0xc241ea83d907be 0xd8c1af845b0e12 0xe2c2b0807683cf 0x7dc3d740778c8e)) (q (w 0x12c3d281e700ee 0xf641af83650612 0x1de38483d507be 0x79e32382071411) (w 0x22441b2815d0035 0x1c64384830903ce 0x21ec384811d00ee 0x476105807080ef)))) (q (q (q (w 0xfa2099c4390265 0x7740e8415d8b82 0x7762438a9483a3 0x143a0f3c17f1805) (w 0x15b42c041f78a62 0x5e06980168417 0x682084c41f0211 0x66417141a18462)) (q (w 0x8762f083688423 0x6a10fc25d0035 0x99c00d422984be 0x8d6134801a8463) (w 0x6a11cc5470035 0x154c00d423b8abe 0x90e135801a8483 0x6a12ac2550035))) (q (q (w 0x7f400d425384a6 0x1e603c801a83fb 0x6a03dc07b0035 0x18c00d406d80da) (w 0x1a6034801a80c7 0x6a0ffc1ff0035 0x76c00d41fb83f6 0x7160e2801a83b7)) (q (w 0x6a039c0730035 0x1dc448401b8162 0x5e42814077823a 0x4762f880768163) (w 0x8041af83650162 0x7be0f781f88403 0x1de03b82010fe1 0xc242d083610a41))))))))) (q (q (q (q (q (q (q (q (w 0x806184812106ca 0x476448811d00e1 0x218a12cc44708c1 0x96e001878b0596) (w 0x8a61148255041d 0x976453852f118d 0x97e2c283790a0d 0x15d444c804b0af9)) (q (w 0x5e2130c48706f2 0x1752131c25f0bd6 0x98a133c2350cb2 0x12c05b42638a56) (w 0x98429f8263118a 0x5e205bc3790aea 0x986281858d198e 0xde429584f309fe))) (q (q (w 0x35fa131c489016e 0xa04362868d057e 0x2f43c9886b05e6 0x2e3447e826704d3) (w 0x5e40f085d71976 0x10cc12f85850372 0x229c13181c111f2 0xf4c29580b7118e)) (q (w 0x122c1bc857507ae 0x175205bc489090e 0x98e11a865901da 0x99e2eb861d198d) (w 0x2a12135c651198d 0x99a13cc76b0e02 0xf5c1e981e104d6 0x99a146c48907ea)))) (q (q (q (w 0x1412133c48907ea 0xfd41bc826703f6 0x7ee244826b051a 0x331a133c279114d) (w 0xde421a83f70b1a 0x41c254426b8912 0x229c20e88eb04ae 0x98a12bc7010ed6)) (q (w 0x1aa131c4330b0a 0x7ee1bc83f703f6 0xf5c0fd842904ad 0x15d4463848b0f26) (w 0x98c47c848706f2 0x37c23041fb8912 0x1b40318077088e 0x6c4118826b0156))) (q (q (w 0xfb42c6877d04ae 0x121c13188f903f6 0x1e4c1bc8575118e 0x23f20d8c4890916) (w 0x6e40bc8b8d04d2 0x78428385d71976 0xf5c1e9858501da 0xde42ba88c70916)) (q (w 0x9b20fdc1b10912 0x414126824b05b2 0x4ac0a88353069e 0x1b540f187b71872) (w 0x214488868d0d2e 0x1dac35f86c5135e 0x223c4788a3f0502 0x1f603e83870f26))))) (q (q (q (q (w 0x1dac1338beb10cd 0x1f406487b7010a 0x1e4c0dc817905e6 0x4d203ec8a7070e) (w 0x24346df4105820e 0x17c405e8387020a 0x28fc3b580850f6e 0x1f42828cbb017a)) (q (w 0xe1c2458793016e 0x121c45388c711d6 0x15d40fd88f910d6 0x122447e81b106f2) (w 0xde427783f714a6 0x21442f880f280fb 0x23f43a1826f020b 0x21ac190810482a3))) (q (q (w 0x1ba400e410591fa 0x344c20886df0b76 0x92c082899d0d66 0x13dc50b834f049a) (w 0x1edc17c888f11e2 0x14200ec8fd10d6 0x31c16f40518b3a 0x1bbc35b81710262)) (q (w 0x297c3958c3900a2 0x1b5c36c891113b2 0x23c427b801d0da6 0x12d43db8387111e) (w 0x1edc17c81510c2a 0x1c0200ec8fd10d6 0x1f6404c890f014a 0x41c58f832706c6)))) (q (q (q (w 0x7f41738851005e 0x178414780f303fe 0x118412c820f0162 0x5e406782731976) (w 0x15d446384870be2 0xe1c244848b0f26 0x121c4538575118e 0x1e4c228801d0912)) (q (w 0x229c2ba88c70916 0x122447e886b090e 0xbe1298b5c803b 0x63c3b585f1006e) (w 0x740ba81e303be 0x16343be859111fa 0xf8c277807d0af2 0x23ac2458793016e))) (q (q (w 0x12240fd88f910d6 0x78200ec1b106f2 0x13cc1e9823904c2 0xde4244801d07ae) (w 0x13cc11c8500803b 0x1465388780806f 0x1f63ca804b0f05 0x257204cc04b112d)) (q (w 0x5dc29340a5835e 0x71434440b78736 0x180a082c23909e6 0x119418b41518276) (w 0x2d820c7c19b11aa 0x30e40b841b180c6 0x135c032892e8373 0xbfc1a64065905a)))))) (q (q (q (q (q (w 0x21c4497862107e2 0x1da0fdc605052a 0x2e005800f0022 0x13fc63c87dd0ee5) (w 0x2e4417085d70452 0x3e0768583132e 0x141a008c02710b5 0x384c2c280ed02f2)) (q (w 0x7fe2a085cc83fb 0x2a118c4270015 0x2a12bc4c909a6 0x131c005425989a2) (w 0x14020eec1dd09a2 0x3542130c58f01ce 0x3ca131c79d0cce 0x63c45e42678bd6))) (q (q (w 0x9a625783d0831f 0x22da135c5eb0035 0x225c136c783003e 0x1664307826b0bd2) (w 0x9e65ad800a84df 0x2a7c146ca1b1101 0x2102137c26f0527 0x162400542a781e6)) (q (w 0x136c00542a989ae 0x25e04b800a855b 0x242a157c4cd04dd 0xb5c39984d51526) (w 0x22ac1c3826b0f06 0x17a444b88b1055e 0x184c38e426f84de 0x9ba157c4b1097a)))) (q (q (q (w 0x4454f426f8412 0xad620984ea8563 0x18d45ad84d70015 0x181416a42b789ba) (w 0x1b3c5b58b3c8577 0x6c3c185fb0e7a 0x22c445b85330bd6 0x3cc2f4885b1082)) (q (w 0xadc54f42bd8bd6 0x8940fc42bd857a 0x30bc0e783830a1a 0x4bc0028055191e) (w 0x41c686891d0032 0x244439e868f0d9e 0x17ec39c872b0e66 0xa9c0bc823b0a66))) (q (q (w 0x64c43e814710e6 0x22b4135849d0f06 0x216c2f5826f0bf2 0x22c445b82bd1156) (w 0x351c14742258bd2 0xd4c2de82e70af2 0x73c28681f90492 0x1402a8c8f185e)) (q (w 0x247400c812f017a 0x1cf434786cf0dba 0x41c0bc87390e56 0x17ec39989111a1a) (w 0x5fc6fe42bf8a66 0xa9a0bfc01b0f06 0x21cc11d817f057e 0x6c3c18147116e))))) (q (q (q (q (w 0x17ac13782251102 0x22c415e88ab10b6 0x6346ba417f8bd2 0xa1c1928298844b) (w 0x244415381071a1a 0x1ccc36e86cf0d1e 0x9ac3c185fb0e7a 0x22dc299817f0f52)) (q (w 0x21cc459885b0bd6 0x17a415e88ab1162 0x6043ca417f8526 0x8240bf426f8fb6) (w 0x89c1f6843e82ff 0x28604180ab0142 0x9fa104c18f0f0d 0x11244f48201038a))) (q (q (w 0x2744130800b041e 0x45c0bb84f30482 0x16bc67b41c58c5a 0x13cc61281c4844f) (w 0x87c05541c58482 0x9e2055c1990106 0x2af213cc64109a2 0x6341128c33056a)) (q (w 0x22b4135826c844b 0x714440426b8bd2 0x17a40bf826b112e 0x17a40bf869b153e) (w 0x16e42fd41c5953e 0x1c3c3998c6b178a 0x216a135c6fb0da6 0x3cc420826b052a)))) (q (q (q (w 0x1e0a135c5e90bd6 0x1ccc488801b0fe6 0x22ac45b8897181e 0x4642d780b684db) (w 0xec06d80bd0402 0x1e0c08381930eb2 0x1d7c16881990036 0x1cac11285c30f52)) (q (w 0x1cec39c86dd12f2 0x21cc45985fb0e7a 0x210413587cb0c0a 0x9042f485eb01e6) (w 0x3094089403b82fe 0xec56084f313a2 0x3cc420826d0482 0x9ac3e5817f0bd6))) (q (q (w 0x22dc45681c51156 0x1ac42d403b8bd2 0xee2f485eb0076 0xd1404a8253048d) (w 0x2a7a06dc5af022e 0x44e266803b8076 0x6a41738c5f0f95 0x18dc15d898909aa)) (q (w 0x210401d85eb0bf2 0x17a408988ab04ce 0x5fe1f88c0a8227 0xec1588113153d) (w 0xee54f828d0bd2 0x83a089c58d14a5 0x6043bd41a9885a 0x7fc00541c595fa))))))) (q (q (q (q (q (q (w 0x7fe2d08641098e 0x8063c88b6b0fad 0x1b6031806d0611 0x98a112cc8d03e5) (w 0x3b40fc40f781ee 0x16340f0424782f2 0x2dac3e7413d827a 0x213a0f0c6cf108a)) (q (w 0x7842be85730402 0x1cf436781250392 0x62c14341e18bf6 0x26844d883908317) (w 0x80623b8c1109ae 0x13cc16d81170351 0x15cc42741179532 0x2c3c41c8c23030a))) (q (q (w 0x2c266884510a6 0x1f5a0d4c4dd09ae 0x13d40fd42638ae6 0x308c31c8d2900ca) (w 0x1fb43c841fb8886 0x99e3c387710ef6 0x1e3a135ce131619 0x2c3455f83f1120e)) (q (w 0x245c09580bd04d6 0x308c30280ff064e 0xec26e84d70016 0x9b413187ce84db) (w 0xea427084cd0392 0x137426b800b1846 0x21a40e2857284c7 0x6a4133826314ae)))) (q (q (q (w 0x133461182950626 0x137426b800b09c2 0x7f456241a98076 0x9bc2b988fb038b) (w 0xec0d488d70756 0x135c00584e1099a 0x17ac07985eb09ba 0x140c07380ac8353)) (q (w 0x2afc6f284f31c26 0x6a2056c03b0a56 0x322c3c040e78bca 0xec22185eb0626) (w 0x39c26e84d70016 0x20fc136857c8353 0x13742218a41015a 0x39c59f803b09ae))) (q (q (w 0x2b4611857c815b 0x60e0c181fa815b 0x263c1fc84310895 0x1d3c23b836f0402) (w 0x6440c08b3f0f2e 0x135c00584e10312 0x9b441f419189ba 0x138442c80f303c2)) (q (w 0x6a40c885eb099a 0x7860738b3f0076 0x7840fdc2950af9 0x7120f0c0e70bd6) (w 0x135c00581e11846 0x71601d85eb09ba 0x137426b80ad0015 0x39c01d81a90322))))) (q (q (q (q (w 0x7ec42c40ad838a 0x322c07385eb015a 0x135c005803b0886 0x323444d40ad89ba) (w 0x135c005803b01ce 0x2b626680ad09ba 0x66421b80970151 0x25c215800a812f)) (q (w 0x1e0204bc243086e 0xaa449d40a98336 0x19cc10940e789ba 0x66404b41918dba) (w 0x6a648a8bfc812f 0x175c2d583ad0015 0xc620e2c5d50b9e 0x106c4ed41e19846))) (q (q (w 0x7ee453876b0e02 0x364a000c0011991 0x354419483231a16 0x7f615a871b0dba) (w 0x7f4100c4e10fb1 0x23e4382870b0dc2 0x23c464887930326 0x18440f284c31172)) (q (w 0x78444788f1028e 0xf8c18c41478bee 0xd241674147828e 0x18c1f741fd9922) (w 0xebc0ab82530126 0x163413585bf0d76 0x181427383d31992 0x7ec18c88b9044a)))) (q (q (q (w 0x32443c98193044a 0x167c09e40639172 0x14ac6d881c109e6 0x229c0a384a300c6) (w 0x23e42fb88b9044a 0x24e073806383c2 0x166c38d808714d5 0x225c20c8a2b09d6)) (q (w 0x31d2043c633116e 0xb9c0c28087035e 0x31543198579167a 0x66c3c140879276) (w 0x18c0498086827b 0xfc449d41478bee 0x13aa0fdc39903e6 0x2f320ecc41903b2))) (q (q (w 0x13ac1c1871b0cc6 0x51a0ecc41903b2 0x51e031809303f6 0x22dc29a804d12b9) (w 0x31c4295846501de 0x18c04981470a56 0x1e74095404d8bee 0x1b743478191047e)) (q (w 0x2d243ec871b00b6 0x223c47884e109d6 0x3304031c0c9031a 0x229c20c87b708ca) (w 0x24e0f088f9044a 0x178c16e80b504f9 0xccc1f884f50b7e 0x312c08e87a51c26)))))) (q (q (q (q (q (w 0x181408880d909ae 0x110c22d845d17da 0x364031879281b3 0x89445384190126) (w 0x22e40f088f90f6e 0x14b40bd88a680c7 0x18a049c8eb0382 0x18e02687b70976)) (q (w 0x7cc06a859306b5 0xc49d8c550c66 0x18c026834901ce 0x18e07f8142809b) (w 0x7ca088c04d198d 0x64c0ec412b86de 0x23b447d85350ed2 0x2f409585f11152))) (q (q (w 0xe6423c866f06ce 0x4442f889290006 0x2824494412b809a 0x17c410385b51466) (w 0x13602681110256 0x22b2088c4df07c9 0x191c1038a090ca6 0x7ec26688ac8257)) (q (w 0x134237804d0256 0x1dc01480a08257 0x57c0d8814100da 0xc5410281990232) (w 0x4aa014c083043e 0x133446a40838bee 0x136041804d0143 0x20e5c885830389)))) (q (q (q (w 0x2732095c2531a61 0x1cba0a0c0e703f6 0x1bc0a041438bee 0x50602686c9009a) (w 0x51e1d7837d00ed 0x2e4407686070105 0x14e029864f046a 0x196032818310e1)) (q (w 0x21ac4b3860503c2 0x14f43088141009a 0x1360a08cc70282 0x20e0b881b7025d) (w 0x5064358027198d 0x22e44b3860500c9 0x331c2fb86110692 0xd240298cc880cb))) (q (q (w 0xdac02d8a4e80a7 0x1940298cc682bf 0x1b74347810e80a7 0x1c6c192810301f2) (w 0x1064569830b041a 0x89445c40658326 0x32403288a70bee 0x223c478804d05e2)) (q (w 0x3542032c8f90f26 0x3e402d8667190a 0x8340c8813101ae 0x1a3c36e84190326) (w 0x7f2081cad30e36 0x40c06888b90522 0x235443588f9114e 0x43e02688f1111e))))) (q (q (q (q (w 0x43c0b8c0010a79 0x21ac3c980650f6e 0x1a02032c8d500a6 0x4c411682d9015e) (w 0x9940a98353041a 0x64c17880c91076 0x138407b87d8815f 0x644098803500b6)) (q (w 0x1b743478193041a 0x23e420c8ad30e36 0x223c46a886b114e 0x47201ac04d11e2) (w 0x2ec4708093020a 0x1043ec83a318ca 0xc402c812f01fa 0x26d468f8d928063))) (q (q (w 0x354427087d90652 0x30401886670cc2 0x21440c98035019a 0x19cc34c80af0f6e) (w 0x2b4c38d86dd0d1e 0x21ac45388f90832 0x134478888f11aa 0x14c03281710a7a)) (q (w 0x78466340318f26 0x3466440318062 0xc2020c53d006b 0x330429e4031899a) (w 0x14e018812508ca 0x17dc01880d91171 0x83a018ccc700a6 0x14e09589eb02b2)))) (q (q (q (w 0x2102032c06f10bd 0x1bc07d885b0206 0x17dc45b88b310e6 0xc423c804d015f) (w 0x1bc043885a8177 0x22dc00188b10a6a 0x2ec06889c7010f 0x119422b803108f2)) (q (w 0x17dc44b40bb8062 0x2ec018847901b3 0x246c27087ce8177 0x8cc45680fb108a) (w 0x11e43c3846500de 0x2ee01880bb08fe 0xc207bc0030bb1 0x110c0d640fd80de))) (q (q (w 0x344043410f8c0a 0x18cc0a8810f015e 0x21e05d8031009a 0x40e1ac81031415) (w 0x2f422f84dd1c25 0x110c4e081390206 0x1341e3806f01f6 0x21c01880bb09ae)) (q (w 0x40e07d8102823b 0x4c629a853b11b1 0x1cfc09c8a190205 0x3444e341038886) (w 0x47407e8103015e 0x21c05d8031009a 0x27ea026c08706ba 0xc43198151021e)))))))) (q (q (q (q (q (q (w 0x1344c5804d0176 0x54408780d8809b 0xc405d82230c66 0x84087404d809a) (w 0x2a0a010c4d70c66 0x840a1813b0166 0x11bc01880bb009a 0xc40cd8031009a)) (q (w 0x13607d88388043 0x6bc50485f51461 0xf1a043c7a30be2 0x21c24181af12ba) (w 0x218a010c0310042 0x2d02043c00300de 0x39c1e340af840e 0x860188021015e))) (q (q (w 0x28aa018c0c5198d 0x16544288c7b0b36 0x624463892f0af2 0x10640108bd30f6e) (w 0x24c453802711aa 0x23f44b380c504e2 0x8443588f9118e 0x7439840af8f26)) (q (w 0x2be2f880ae803b 0x23ac0108031118d 0x2be0b880ae8167 0xe141e882ab1249) (w 0x1c1c10c40bb9202 0x12dc375805b196e 0xe1c20c81930192 0x10640c981cc81a3)))) (q (q (q (w 0x23e401088c701b3 0x64c2c540e7914e 0x101c00080e681fb 0x1e4c01088c70166) (w 0xb9c05140b3815e 0x331c01088c71312 0x235405788510f26 0x11ac45340a38166)) (q (w 0x24945c980bd070e 0x166c0808021118e 0x215c60c87d903be 0x18dc26a88eb0126) (w 0x23e401088c7018a 0x2cc46a8793015e 0x231c2038cc70146 0x308c3d240938042))) (q (q (w 0x9c25081bd09c6 0x331c43580930042 0xa7c4848b78804f 0xd4013853c8147) (w 0x9e2fb88b90126 0x22435783b101b9 0x223c65f838514da 0x4a402c838711e2)) (q (w 0x60408080c9052e 0x231c01387d90f26 0x2f4c66340af8042 0x1c3c05787b710d6) (w 0x1bfc488868f0e3e 0x1e4c475825d0e06 0x8445380270fb2 0x9e01088c70062))))) (q (q (q (q (w 0x9e01380410125 0x9e013814111a9 0x173c2ea86ed1b29 0x358c049404187c2) (w 0x358c47e40af998e 0x15404b87008167 0x2ce2f880b281bb 0x59c0b48237011d)) (q (w 0xa741f381e5094a 0x23e478888f070a 0x23c0b983e70175 0x197c34e870f0cfa) (w 0x3124381891100ba 0x24dc50889010d5a 0x2bc3ec81010812 0x23c444788eb070e))) (q (q (w 0x64c01088a7118e 0xc43c9802711aa 0x1354018c021118e 0x90c21b8902811f) (w 0x1edc02a87010356 0x77c0808409121e 0x1e4c013808f0fb2 0x23ac1c380930062)) (q (w 0x8446388fd018a 0x9c2013c5f1114e 0x9c0498021006a 0xc649c8027998e) (w 0xd62c6858f0115 0x2144045c0b5004d 0x4fc2598154811f 0x5c35082810376)))) (q (q (q (w 0x199c35880d30bea 0x1a441928321049a 0x20ec1a98d031a4e 0x19cc34c8911129a) (w 0x1c6c388870f0dba 0xbc40c6841909d6 0x5c05988f8802f 0x21440b288f1111e)) (q (w 0x8446388a70062 0x23a049c027016a 0xc404987d90122 0xd2047c021118e) (w 0x58c1de8667002a 0xb9c1778907190a 0x223c3b581091b22 0x2743ec819711e2))) (q (q (w 0x349c68188f90062 0x39430288c7114e 0x23c3db802104e2 0x2140294015804e) (w 0x1d401480359b0e 0x139c13880e5002a 0x214404e87d9032e 0x231c47c8031114e)) (q (w 0x9c04787b70042 0x13ac3878911198e 0x5645388f90832 0x9c401480e50069) (w 0x1dac6638075032e 0x2743ec8015032a 0x229c018802710a2 0x1edc2738021118e)))))) (q (q (q (q (q (w 0x9c05a88f9011e 0x361c0b787d8802b 0x231c6118b1d05ce 0xd603a80968053) (w 0x8400a8029198d 0xd2014c03110a2 0x23c3db802709b6 0x1f640ca876b002a)) (q (w 0x22c0188029030a 0x1102000c53d0002 0x13c43fc86ed0852 0x1f640cf84c9198e) (w 0x17c45c848b0122 0x446a8021118e 0x18dc6634015804e 0xc43db80150053))) (q (q (w 0x5600088d510a2 0x541d484ad198d 0x1edc04887d9033e 0x23540138125118e) (w 0x8401888510002 0x13c41f58902802b 0x122c1508029006b 0x446a8015034e)) (q (w 0xe4a00ac53d004e 0x2e466340298b5a 0x9c00088d5002a 0x14c04887d880a7) (w 0x21440188021118e 0xa8432080348063 0x122c01887b7034e 0x5400088d5004e)))) (q (q (q (w 0x601380b50a7a 0xc12d82971091 0x9e0378000802b 0x2018c107096d) (w 0x66c000403581f6 0x17e07d884480a7 0x7341a48b470029 0x49c3e940158832)) (q (w 0x11c46c8075863e 0x3242fa81071232 0x5400180e110c6 0x1e3400b877a808f) (w 0x11c5da810b020e 0x34200bc01506b2 0x1de442488390a6a 0xc00a80171096))) (q (q (w 0x32452a401586b2 0x23a43c88aa3109e 0x407a8003002a 0xd0c06a40158042) (w 0x32420787d3002f 0x8407a800301c2 0xacc0e680010c66 0x8400080f50832)) (q (w 0x5c3eb4047802a 0xacc43484b70202 0x5402388e90f22 0x407a86330006) (w 0x1bc3bd40158042 0x400a8189031a 0x1e5c1598016802b 0x2ed408381010f3e))))) (w 0x1ec43b787b50c66 0x401080f50006 0x8f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16643981365),(1,2040039),(2,207993875794555023565875363844),(4,16711950408),(5,14631420108),(6,132506520821961),(7,77380587593330983593214152),(8,1139534415010627648),(9,127008962437172),(10,42041703640226010310952409813339250717),(11,5192923328738741574892996602855477),(12,1261025489527685125),(13,1253428),(14,8449622212786879889528),(15,4464621025926817783833),(16,14429388853),(17,9150616501986083668020),(19,12952993845),(20,1044962121036144806),(21,1139528367697231896),(22,1153060607123234868),(23,7674633752569565028492),(24,255041944922882353791269838873),(25,26296534901062790404972551),(26,12281905205),(27,129757876101284),(28,1121528813937500373),(29,1736825),(31,10330505465492771381255),(32,348491185593042024690709618747785174450296),(33,1020090702294815356998461366294),(34,136353133035550),(35,42041703531286076747324114288718905372),(37,139102516093015),(38,136902083084342),(39,136347495432244),(40,7379409281793667956759),(41,10268639285),(43,9335079445721493610551),(47,136904230830134),(48,9335137992516583399625),(49,2398346975798601441305),(50,136904230830144),(51,130302598029444),(52,13490004103),(53,1581108),(54,131951194415241),(55,2040001),(56,2039860),(57,13490004101),(58,626472924366146538960889307166),(59,9798992004),(60,13490069641),(61,13490135177),(62,5608368711287790272536),(63,12987070831176628543513),(64,77380587534777040806412476),(65,8052809881137044397161287738605572),(67,16710942784),(68,3579078225696647258134),(70,103366957998183282588966951),(72,3210026233041367851037),(75,8892312515668482334856),(76,9334953287748799856712),(78,34155733464316877956636703),(79,10367633169960086642720),(80,136353871233120),(81,436889297707253777),(82,139104932790473),(84,136902620020760),(85,7674624744820420255880),(86,1761401),(88,1044961022799544372),(91,1071984270166794375),(97,71637304380335269904613428),(101,1135044009858662472),(103,117108525670452),(104,1260136400722607958985023474503641435002347545),(106,633901773527678414904399986741),(107,10330505474288394600455),(108,34155954870289455863308313),(109,127005338362001),(110,5030634334698386401216854006898697),(111,117107988783156),(113,7969952817074611994737),(116,117108257234996),(117,136349643415576),(118,16175145189),(119,116556286443604),(120,117107988668468),(121,1499188),(122,139104932773974),(123,138555176042549),(125,2039991),(126,29319661151886697732186134),(130,127008962683013),(132,508960088569380881),(134,4868352777064750424823605132066951),(136,1031442526463631519),(137,139103590686925),(138,117661435682902),(139,1085494519158947892),(140,9334836215053907296401),(141,963870386418819095),(143,4464575984432985858073),(144,16175145191),(145,2150175606465101724096830399414301),(147,9335174029561013190815),(149,6457081089159628685448),(152,1035953266204942409),(153,123709689569481),(154,136347495350324),(155,16175145161),(157,16712016101),(158,136903425425432),(162,72543150154257864512987270),(163,72543998754054537867313286),(165,11806335077677747380245),(167,1085494518890438849),(168,140754200338648),(173,4611978784842451255318),(174,1139537163924963430),(175,3579051196402100281349),(181,4612122911576070422557),(182,10330469445491778330632),(185,4612122917624860639254),(187,15503515783),(188,15369281588),(190,279805883643336819066108297233),(191,1135039063399112893),(197,29233155004771096251301176074476658079882593640454),(199,123159664861280),(205,2039961),(206,582582189664245382157008212443590100779037),(208,279805884528803071295477833760),(210,8855450582408221589624),(212,240180014953576495066407682068),(215,16712016073),(218,1315106070263537668),(220,983027758150590121552694681609),(223,3210012722241076453390),(224,1117019159009239113),(225,1013427027636887699),(227,138546787123252),(228,1008893188150665249),(229,1008892088639037473),(230,3800466176182147686432),(232,1008889889078911009),(234,3800358072195683131399),(235,26296534901072136656592904),(237,11745419399),(238,1153045213960806560),(239,9150296712871999447073),(240,1139547061341577336),(241,9150287705672744706081),(243,11806208971389683359769),(244,279807698323392388059114111008),(245,138552827101237),(246,1139528365683712054),(247,574473698178451860763951825030),(248,138555176222816),(249,16107888844),(250,1121513419298119876),(251,495452590638293065),(252,1044931881714614408),(255,1085494519159070926),(256,136353871233054),(257,16711950537),(259,16712081641),(260,123159664394264),(261,277331515718263861816842534956),(262,29319845686869884097708052),(263,12483674284),(264,6420183096313271951412),(267,126034501461787381667758092),(268,1010265461698437987234662842397),(270,586852495252202081757682884661),(272,139101174472756),(273,138551887462453),(274,131955825483977),(275,1044962122311000199),(276,16174760113),(277,1085494518890438832),(280,1085491219885859020),(284,15638257893),(285,15638241481),(286,117658012811350),(288,15638257865),(289,16174686353),(290,72240992360238507778736264),(291,8892362064610836152372),(296,239478005787934450217542915456459301486157282133819396),(297,11879702673),(298,16174686383),(299,15101165727),(300,15101280460),(303,8892375604549931081892),(304,1139538264443338925),(308,2292174755704676234238833057022001),(312,1139547059529613432),(313,842263300809064500),(314,12013690932),(315,9335016377178527531072),(316,139104395993306),(317,5192923328738667936553635033972896),(321,12013838388),(322,69122147955566191652788911287486849046),(324,1013428127953821748),(325,12684795956),(327,846774597487591476),(337,106696263910696990475214873),(338,29319845718411576177057817),(342,13826097311),(343,4103507276490550193379988303330092996650025004),(346,1585329197751590944),(347,16980517079),(352,139100906020916),(355,125358620745815),(360,139100905775156),(363,206716307038281),(370,136353669947512),(374,139100905914420),(381,14020088508101261893661),(382,125352446558295),(384,968391031027638324),(385,117112150016204),(391,968391031363182644),(396,136353871921272),(405,783720903834050612),(406,16643711061),(411,8560320698774203703348),(414,239480747976776573400703100599740962307555846994993174),(416,140754267127919),(424,712789),(428,1491011),(430,138554572144693),(447,1153060609002422324),(450,3579060206902842753046),(452,136902150586440),(454,3837386685925652897799),(463,594281345004146896826260308020),(464,1013430326977044532),(474,959370085729984564),(475,138553766936629),(476,257515709381282286892631638024),(477,120411020501140),(479,819741999438700567),(494,9298244508218461790415),(514,136354743910424),(519,3579060207449779937300),(534,124258908332084),(550,9335174029560744943764),(551,8322211925),(553,19647332212729982784610326),(556,14362001472),(567,138555175993397),(597,1121523865060605976),(603,255041944922882352690147565590),(634,15436906723),(648,13208377720715449131055),(654,1080932088410931287),(668,76171182117838041390915780),(688,1153058409979486409),(695,1013427027905683604),(714,3579060193707361017881),(715,1135039063399170220),(721,9298239987019668201577),(735,16980476092),(736,1139537163924217958),(748,138553900974133),(783,132506655170695),(802,4169401060404111065105),(819,1823994134176776196),(822,29319845686888028522807328),(838,3514649),(839,3547417),(856,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(860,2271773491464582780496249394085892),(862,1139528367697477686),(865,1139528366354800704),(871,3547447),(872,138555177050236),(878,3547457),(881,76168156365343117472702519),(883,139104395583647),(886,9445872495206566863053),(889,12987070831176427577376),(893,1860034479222349855),(896,9150485859658302169097),(905,1139528367697264668),(911,3481959),(913,141303955193909),(914,31133049903833238445875225),(917,3481969),(923,7711175919807901204502),(930,3416445),(940,4464580457792821968916),(948,138555176222744),(959,1013427027636813958),(977,125908511531209),(1000,1139543212379906212),(1010,70126220906302428560302216),(1015,139104396026044),(1019,76473413554725100480798930),(1062,2398324444605855211539),(1067,17181941933),(1079,136903425425472),(1093,72846340934460285912645768),(1096,1116972980930379896),(1105,3925084980185476482971337183888275180758286340),(1114,66527433515030),(1143,11843201538727830822919),(1147,132506655170758),(1151,11806208974138932191261),(1152,391853301903335431),(1153,136354543009912),(1157,227054990180374),(1159,3210048738393241862152),(1160,3383639),(1161,3383607),(1169,1265559328744988697),(1170,391830761445179412),(1176,26296534932603932728623129),(1177,15680241429891399680048),(1181,16980582636),(1183,1157562001754161216),(1186,977347095474798616),(1191,141303955292224),(1198,139104932921560),(1201,235851754373152),(1202,176478126473248),(1204,34155954870289456265691158),(1212,3514721),(1215,8053587992),(1220,16980385980),(1221,138548666081304),(1229,1000352269977598010409147957277),(1230,262470492037476332793191841836),(1237,1153060605445677230),(1238,8560262140434176327816),(1240,7969952819276588228755),(1246,27716673558),(1248,138551350526005),(1250,76473745654672370307825840),(1255,136899398647832),(1258,391851654850732063),(1262,257520848017045989606123896840),(1266,19647258394216945212899348),(1269,139100905914525),(1274,2810167),(1281,12987016787981905764384),(1285,138550679355445),(1288,3579060201952221798408),(1292,118761551708181),(1293,16980517093),(1294,1585329197751148561),(1301,34156213174255431157678112),(1305,141303955292272),(1307,125357210992693),(1309,1117016416337518712),(1316,29319845686869884097691656),(1317,9335097462319832473764),(1318,864776896871931929),(1327,3449113),(1330,19647332181193240051105812),(1331,11437274089914821238809),(1333,140754468847806),(1334,3579060207452397240342),(1347,62870636662092569238446216),(1349,3210026233039891406868),(1362,1044962122310688903),(1373,72846304040972138493051015),(1374,435580207154399965940830382033066233430045),(1377,1153058409375506633),(1379,7379517371482253041727),(1382,1117003217701371920),(1385,106389641527147772022104089),(1397,1117010919383703672),(1399,14942159953224739758086),(1403,15975159608603635302422),(1419,140754468454511),(1422,16980517052),(1423,2398355985748178763798),(1427,34154847921514998585786385),(1428,3210026235790281138201),(1430,227053312335894),(1433,574468863618817452035002777672),(1437,4827787959666002072814074915397640),(1443,154487893917728),(1457,136905372795096),(1461,1396151622303997977),(1462,1067478469435760772),(1463,1396172513696210991),(1493,111225344855152483302383633),(1498,34155954870289455863037974),(1501,1139548160047677613),(1521,77380144848956865694474416),(1523,1126026915805282482),(1534,10330613566177009647636),(1535,1153058409375604949),(1541,1135039063399170237),(1543,206716307120201),(1547,8855473093258928529472),(1549,1396163717401862169),(1550,1860034479021023257),(1553,16980517069),(1555,76473745654669070162059409),(1567,8707908163812835532964),(1569,9445818456958840676512),(1572,3210048738393241862164),(1577,16980516925),(1578,16980582588),(1582,1612420065218322502),(1587,131957302001805),(1588,1080994217999245484),(1591,126457528705126),(1596,9335137996365948010660),(1599,77380587629365827322159252),(1619,138555109965944),(1624,138555109081189),(1629,124808865546388),(1634,30830043577577798159613956),(1639,391843406298685460),(1642,116558434082840),(1644,954848886466486293),(1656,112162401148982),(1676,12819202207),(1679,14905446628856040955950),(1701,168797668150216573936684183444274720972806),(1705,84628386433217747979804692),(1706,9150287705672744869909),(1709,1040457422299799716),(1711,31435871731111196889497625),(1716,31133049917338538226163732),(1723,136354743648341),(1726,9335083949870810767524),(1741,1153060609606402205),(1752,9150666049822886010953),(1759,10330469431197724491796),(1761,1153060609002422429),(1767,112163609108552),(1769,3579060199205053341716),(1773,9445872513900076630225),(1781,29319661151891647279530009),(1808,959382732462407812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1dbc023806f1499 0x14200ac001002a 0xacc42c80fd002e 0x1e043d38595107e) (w 0x3d43198003002a 0x5602980010042 0x233408384b700c9 0x226c3d6805f0006)) (q (w 0x8407a80150412 0x840f540158002 0x41c25b886c802f 0x1764037898b0be2) (w 0x5c00080530006 0x11e00a8a0b002a 0x14d444988f501a1 0x262c15989c10be2))) (q (q (w 0x11c000835d01ee 0x200bc015002e 0x5e02380170572 0x5c023c5f10f71) (w 0x541114017802a 0x542374017802e 0x7aa00ac0170002 0x5e000802101ea)) (q (w 0x18cc028c1af1585 0x216429884100a7 0x22e22780010b2a 0x2514047c1af0955) (w 0x113c1d480010116 0x17c401a8017002a 0x123405280468117 0x5400085f70f52)))) (q (q (q (w 0x333c02f40158116 0x8410488bd0192 0x1eb403281cb0002 0x40108015031e) (w 0x11e0a88056802b 0x24fc03788591072 0x113c00884890042 0x5427381f1002e)) (q (w 0x407d85f10002 0x19611e878480bf 0x401080f508dd 0x1d4229408b89ce) (w 0x212408380570122 0x840018187113e 0x1bb412b40758002 0x1af40d1848909e2))) (q (q (w 0x2c9c083811b0eaa 0x8406482f1096e 0x352048c0010c92 0x20fc0838453063e) (w 0x7c432480750122 0x22c0c3834909ce 0x4001801500be 0xc442740758be2)) (q (w 0x1d447488c5114a 0x17c00080030042 0x66c3c54031806a 0x1de203ac00300bf) (w 0x1924244819b008e 0xae0cd802a808f 0x139c00081f1008e 0xc400a85f10042))))) (q (q (q (q (w 0xd400a80010012 0x5410180008013 0x4ec4ae40098012 0x1e7c389848900ae) (w 0x1443d3403181f6 0x7c438986490062 0x54000802109ce 0x2322004c5f10012)) (q (w 0x34641a0401581ea 0x60439387c30b76 0xe1c20c8bb51216 0x41c02640318c0a) (w 0x215c2bc897f0062 0x21644368c171276 0x21c4a7806f10be 0x8400080150006))) (q (q (w 0x1bc4ae886c8063 0x401881af091a 0x400a844f10de 0x1bc43440318042) (w 0x2122018c0010062 0x49c07d87d31652 0x29ac2cd8a2b0262 0x1c6c36e834f063e)) (q (w 0x24ec173857909d6 0xc20c863318aa 0x14c44f40358326 0x23b402f8003006a) (w 0x7e201ac003119a 0x27ac4d5404784a6 0x2c5c515404d84a6 0x366c2bc811b068a)))) (q (q (q (w 0x1814319893b176a 0x2401a85350832 0x64c0108001002a 0x376c053405f8062) (w 0x664026809518ce 0x1f243ae831f024e 0xb9c0318109163e 0x315449d81071b36)) (q (w 0x17c41f86050c66 0x8400080150012 0x407d80310326 0x1c7c62e8a6a809b) (w 0x11b43e786ff1a32 0x211417381071652 0x14d43198c5510ae 0x13444d80fb070e))) (q (q (w 0x400a8031006a 0x41c5da404d8042 0xd4454819310a6 0x7c401080150062) (w 0x407d8001009a 0x17e212800a809b 0x14e2029c0530001 0xdcc1e781f50bba)) (q (w 0x38c03483b7091a 0x134029848d035e 0x2026c0010012 0x742029c04d0152) (w 0xfb41fa802f0336 0x5d426d84e30016 0x18143198d9b1276 0xbc0cd81c8805f)))))) (q (q (q (q (q (w 0xbc20c81cc805f 0x25140478052805f 0x5401a844f005e 0x13410480010012) (w 0x1343b480310042 0x319c095402f8002 0x1d7c09380790332 0x24c408487cb063e)) (q (w 0x24ec17389eb00c6 0x2ed444b819318aa 0x22ec001815d0012 0x840008015089e) (w 0x3ec35e40358326 0x113c45d8035009b 0xd60108001002a 0xc401a81070099))) (q (q (w 0x113c01788ad1176 0xd60108001002a 0x54227802b1175 0xbc01a80010042) (w 0x12340fb88a48057 0x49c63f859b11be 0x1f5c18f80bd14d6 0xb9c0318931124a)) (q (w 0x23a40838a3318aa 0x23ec22788b70006 0x3ec427402f8326 0x5401888d3005e) (w 0xbe000802b0042 0xac017819b0f21 0x55c13d402b8002 0x192402881510102)))) (q (q (q (w 0x1b44004844d0912 0x962004c02b0002 0x210402b84c70226 0x292017c89701f6) (w 0xac368802f0926 0x400a844f0012 0x1a403b40098042 0x10544ee401580e6)) (q (w 0x17c4004402b897a 0xe1c491812c8013 0x1954436402f820e 0x16543d040318c8e) (w 0x103420787c2806b 0xd46cd8c270dce 0x24017805d0eae 0x40018863002e))) (q (q (w 0xff4181402f8c0a 0x87427a89c50bc6 0x286c49d85a904aa 0x3243d08d9b060a) (w 0x308c3028b1d005e 0x9c42f886d1072 0xc103803101f6 0x400483a910de)) (q (w 0x216c0068a36804f 0x16d4013838910b2 0x42013c0010012 0xc401386d117fe) (w 0x17c40008009040e 0x31bc3e940118bee 0x314c4984027864e 0x64c6118027005f))))) (q (q (q (q (w 0x400188cd11da 0xa6a013c0170012 0x64c6244031811a 0x1f3a01ac017020e) (w 0x188437382e71652 0x7c43d686051b36 0x12dc1c38009006a 0x4400b8107004e)) (q (w 0x138c15640358002 0x347c5948797009b 0x2712028c0170f66 0x366c2d482550e6e) (w 0x1c940ea866700a2 0x12dc1c382070326 0x40088017020e 0x1460048c230c0a))) (q (q (w 0x366c37389d50f9d 0x2430280510f5a 0x5c08384b7070e 0x25c3b640518022) (w 0x2cb2029c05500ba 0x1a1448989110062 0x41c26d8053025e 0x7c43dc81930dc6)) (q (w 0xd406680c100a2 0x12dc1c383590012 0x5c0838001004e 0x373c56340278022) (w 0x226c6118193005e 0x81c5b185610196 0x5c00080110012 0xc66e98016805f)))) (q (q (q (w 0x4ba01ac6e71b85 0xf411786b90136 0x1a1417782e913aa 0x1bec03181bf1bd6) (w 0x336401a87cb064e 0x64c01880cd0182 0x9c01788bb115a 0x41c00880090b6a)) (q (w 0x366a013c5f1002e 0x1e7c3aa840d184e 0xefc07e80a314da 0x308c41f838719e2) (w 0x81c42980850c0a 0x400188490012 0x5c01388450326 0x3a001c5f10022))) (q (q (w 0x81c010805717fe 0x11bc1d480010012 0x3e00184e70002 0x4004820717fd) (w 0x225c249895c8023 0x2410386d10022 0x17c400780030002 0x41038038801f)) (q (w 0xc00788410012 0x5a001c00101f6 0xe001800f86a2 0x400185b50e45) (w 0x66c4e740038012 0x275402687708023 0x8400180651846 0xe1c008898b0012))))))) (q (q (q (q (q (q (w 0x66c010806500ea 0x46000800312fe 0x66c3c0800d0f11 0x400480030bea) (w 0xc000813d0022 0x23b2000c5eb001e 0x2b446440038b82 0x3e05688bc8013)) (q (w 0x214a008c4330461 0x2b445f401783da 0x9e218805e8043 0x4640138253150d) (w 0xbe03c84db0332 0x30fa018c0991131 0x179c01040358476 0x2aec1ba80768073))) (q (q (w 0x121c09b80151116 0x90c4d881b2807b 0xf41ee800b03ba 0x13540a7822b090e) (w 0x3409b84c70c82 0x146227807c807b 0x6a029c4d103fd 0xb44311405d8002)) (q (w 0x388408b405f8002 0x430f88f7020a 0x1e5408f800300cb 0x22a4004846500ba) (w 0x3cc00b406f801a 0x24232806f002f 0x14cc45a406f8002 0x24083806f11f6)))) (q (q (q (w 0x2862039c05d0f2a 0x168c60587590186 0x356c05883f10942 0xc2798239006e) (w 0x139c2fc817900e6 0x41c03784650326 0x402e87950012 0x40048465002e)) (q (w 0x14c08f800280df 0x1bc46b800d1152 0x1743ca800908ca 0x2dac26a87da80a7) (w 0x14cc2fd873d0d9e 0x2a940fc407391ae 0xed41cf807582ee 0xfc42cb8c0b0436))) (q (q (w 0x13cc11c80370162 0x14c47d80730006 0x1bc02e879502f2 0x5c000800908ca) (w 0x26000800908ca 0x71a029c00100d5 0x1e12004c0010012 0x24025806f815a)) (q (w 0x186c5f3407380ba 0x1f60008275076a 0x1f32040c00101e5 0x1cf43678b6b022a) (w 0x12c46285330bf6 0x21e0358276810b 0xd4599858d010a 0x13dc018800d0476))))) (q (q (q (q (w 0x2b4039817908a2 0x3600080090096 0x1b0c5b586e70f99 0x1cf411082ed0d9e) (w 0xc2eb82d70c46 0x160c07687d118f2 0x2402580ad02f2 0xe0008073001a)) (q (w 0x7c45e811304ad 0x1cf43678b6b0f9a 0x21c02588c5181e 0x24228800d0006) (w 0x5c00080ad00e6 0xc02001c001015a 0x1c2004c0010222 0xc47e800d8002))) (q (q (w 0x1740068792802f 0x23e2018c003003f 0x11a01ac00d056e 0x76c1dc876b00aa) (w 0x1f6410780ff02fa 0x51c5dd836709f6 0xc04004827300be 0x21443d188a7019e)) (q (w 0xed42da8081001a 0x2b4a004c00102f2 0x25e43698dbf0296 0x2dac36689130d1a) (w 0x1edc10080ff064e 0x2044288009008f 0x181420c886b0326 0x5c01880350382)))) (q (q (q (w 0xc3d1800d114e 0x2416880468013 0x1e8c0408851114e 0xc4358031006a) (w 0x260008017001a 0x1f410782271121 0xdc082842d1496 0xc00484f30472)) (q (w 0x340bc80170886 0x284000806b0002 0x8a2004c003001a 0x18d43f780410582) (w 0x4011858301da 0x1a3425f819c802f 0x64c0838d53041a 0x5c06c88f88063))) (q (q (w 0xd60008023114e 0x35f4428809d0089 0xd447584f30026 0x139c250801711f2) (w 0x1743c98023114e 0x5e447e8009118e 0x26000800310d6 0x2446a81131205)) (q (w 0x1c4029800311fa 0x17407540038002 0x5fc28140098006 0xc3088239006e) (w 0xa009c00102f2 0x97c18c40178bca 0x400b817901da 0x91a01ac01711f2)))))) (q (q (q (q (q (w 0x402a87010486 0x2407f82008083 0xabc5694047802e 0x1b3417b872b12f2) (w 0xd645b580630d96 0x8040c984190522 0x56c01188a70382 0xd40048193008e)) (q (w 0x5c475800311aa 0xfc40f940478002 0x13cc11c80370162 0x16d4023800102f2) (w 0x400b804f006a 0xd600b88c7099a 0x2134480805b0009 0xa441ac8a111516))) (q (q (w 0x243a023c0010326 0xeec02387d901ba 0x128422887b7019e 0x41c0c9812508ca) (w 0x11e00088d5114e 0x4bc015809f1339 0x357c0e781d30082 0x56c478829106b2)) (q (w 0x41c0c9838502e6 0x1852015c8a7070e 0x1b743a28251042a 0x1fc0b5871b0e22) (w 0x645fe83b1017e 0x56c1488359025e 0xbe426081070326 0x1854379820a8083)))) (q (q (q (w 0x1a3c04f87450e36 0xbe401580410d0e 0x23ac1c380470982 0xd6427b88f900ca) (w 0xe140b988f10522 0xd408381930006 0x235401188a70012 0x23aa015c001002e)) (q (w 0x1d44484041976a 0xfc42cb83b50436 0xdc08280130162 0x16d402084f30472) (w 0xc30881930056 0xd408388a702f2 0x5c46a80090046 0x400b804f0002))) (q (q (w 0x5e412f89028057 0x400b802b01da 0x306c4fa81b88083 0x1a1417b812f0d62) (w 0xa441ac8b2d163e 0x112023c10702b6 0x33c00e8047064e 0xac47880030f6e)) (q (w 0x241c38d5f03a6 0x10447c81c1006a 0x5c4758023114e 0x53410b401d8002) (w 0x6d412682fb0afe 0x31c57786a30d66 0xbe414287451ad2 0xe1c6af81d3003a))))) (q (q (q (q (w 0x13dc0e088eb071a 0x229c478829106b2 0x1040ad88f90046 0xd40838003002e) (w 0x24ca00ec0010012 0x1a2c20e824f0b36 0x124097876b0a4e 0x5dc0fc805500da)) (q (w 0x165c1da821b073e 0x4c058857907e2 0x742798239006e 0x229c0bc80030c22) (w 0xd40048023020e 0x400b804111f2 0xc26a81de8007 0xac0048017024a))) (q (q (w 0x4d40008017009e 0xe0068001002e 0xc00d8cd50f25 0xc01d40098002) (w 0x5e00182e48027 0x113c47e82b7118d 0x23e400188b9002e 0x2b340fc40178026)) (q (w 0x6a4124824f039e 0x64c07f832714ca 0x762c681f28037 0x231c30282d10c46) (w 0x22e425c844f11fa 0x8e00085b50006 0x22e422784e1118d 0x1f642f7802b8006)))) (q (q (q (w 0xc45c801b8036 0x14c435823b02f2 0x76c0fc40358002 0x1dac03b820f04a6) (w 0x191419b8261002a 0xa3c19385df04ea 0x23f401582d10fb2 0x40bc82730476)) (q (w 0x8c01a80bd0bde 0x14c43580031172 0x4c0048851002e 0x8c6aa801a8047) (w 0x5e411d805310d6 0xc45c8009024a 0x400b801310a2 0x16d400e85be8037))) (q (q (w 0x113c463801711fa 0xb4400980031172 0x76000801311fa 0x1c6c33386dd1335) (w 0x834569805901f2 0x355425d815f1492 0x21ac0c9801d0f6e 0x22e4004812506b2)) (q (w 0x106442888f10006 0x5c009801b114e 0x22e42f7800100d6 0x2600680030026) (w 0x37a009c001019d 0x414540178002 0x7600080f08037 0xb42011c0010505)))))))) (q (q (q (q (q (q (w 0x4002402b8002 0xd6000830e800b 0xcaa016c0010059 0x41bf40378002) (w 0x11600082888083 0xc02023c0011145 0x41d040498002 0x13e00080e88097)) (q (w 0x22e2000c0010421 0x3c46a40558076 0xc2f48054801f 0x16426688c680b3) (w 0x1541968009001e 0xe040800d0006 0x26001805d0809 0x5e00b801d00ed))) (q (q (w 0x1e4a00ec003194d 0x147447c405180a2 0x16e00b877e80b3 0x28ec0d980670489) (w 0x2f8c2e9800700d2 0x4dc030805b1886 0xb445382550872 0x193413880570082)) (q (w 0xc040885100a6 0x2600680088083 0x8202dc0d70315 0x8600188e105fa) (w 0x7e02e806f003d 0x82028c05d00a1 0x14400f405d8bce 0x1462f98054803f)))) (q (q (q (w 0x1b32030cc230099 0x21443ec8b6b12c6 0x64c57588a70832 0x7ba031c1e111f2) (w 0x1c01282050436 0x17c0118b6d18d2 0x62a011c0030092 0x64c20c8511168e)) (q (w 0x1a3c5b7805a804b 0x2bbc01287210d9e 0x25940c981d51336 0x10640c980230f6e) (w 0x15a400788a70a5a 0x133457585e311f2 0x142427a844303c2 0x23c400f802106b2))) (q (q (w 0x231c42888fd0c0a 0x84028800300ba 0x2a2c369814a8047 0x9619382a50df6) (w 0x1edc012804111a9 0x18d4030802d0fb2 0xb62328271024a 0x1a1442680190009)) (q (w 0x41c01286fb1516 0x26f439340058326 0x17c3b585791756 0x18143db8013005e) (w 0x1f64083846504e2 0x164296838d000a 0x113c47e8021005a 0xd6400f88510046))))) (q (q (q (q (w 0x105c018402580ba 0x64c4cd8abd15de 0x6405f8046805f 0x1b6c52f89791b7e) (w 0x94044802f0dae 0xd640c98969071a 0x14b4083844f11e2 0x214447e802d00b2)) (q (w 0x84011801f00ba 0x262400d81a4804b 0x7c016802511aa 0x8c232827110a2) (w 0x16200dc05d11fa 0x64c3ec8061176a 0x14c41c688d5000a 0x41c00d88a700ae))) (q (q (w 0x23f40118465089e 0xd6400f805d10a2 0x842f680030042 0xc01c401b8102) (w 0x36c0558036803f 0x1f92010c079004e 0x2005c00b0266 0xb1c00f400181b6)) (q (w 0x38a00fc0030076 0xeec2b78015021a 0x5624380130386 0x32c2011c5f301dd) (w 0x7c46388e1056e 0x137c0a240258006 0xfc40b0800700c6 0x17c0158c6716da)))) (q (q (q (w 0x4c00486050092 0x231c01a8045001e 0x32c4001801f004a 0x1e001801f11c2) (w 0x9e15a8af70e35 0x7c0038d7701dd 0x8a003c0030036 0x231c00d88e1044a)) (q (w 0xae001801f004a 0x9e0918149004d 0x31c05f868f0105 0x9c501820d0e36) (w 0xbd4175824b0d62 0x3fc20c88ff03ce 0x2fc6624027864e 0x36fc00c803f0342))) (q (q (w 0x1b5c4898a5f14ce 0x80407f80270da6 0x23c41ac84cd001e 0x1edc47c801b10a2) (w 0x36c4092800703c6 0x2401588a7004a 0x1e001801f118e 0xc9c00280331675)) (q (w 0x184658400f8326 0x4842d0800f0fb2 0x6c47588e106b2 0x1c004801f10a2) (w 0x5b2007c00308a2 0x1437d86850066 0x32ec1518a1c800b 0x1f6447c804d06de)))))) (q (q (q (q (q (w 0x1dac0098451000a 0x1f6400784db0042 0x1c0048451000a 0x23ac120835910a2) (w 0x10a00cc01b003e 0xcf2010c107183a 0x1c6c36e86cf0d1e 0x23bc6a54025820e)) (q (w 0x9a455e82f513ca 0x13ac10c84130d6a 0x841928321004a 0x12fc0c981070112) (w 0x941928c1c8043 0x9e0c984e90e1e 0x13b4336824b0049 0x84013402b8326))) (q (q (w 0x643db801d0c22 0x3c47c88f1114e 0xd6442880070012 0x1c041dc4019803e) (w 0xea4231800106ce 0x41c00d88eb0026 0x114400287d90326 0x10646d8835910a2)) (q (w 0x128400f800f11f2 0x1c23280190752 0xc004812509ce 0xac19280248003) (w 0x1edc2f680211406 0x23e400c84190002 0x23844788359001e 0x240c9801f10a2)))) (q (q (q (w 0x23840118003000e 0x6001801f0036 0x90403d856f0015 0x16025848b009e) (w 0x2645380571961 0x21444708793000a 0x1c232801b11d6 0xc00f800111aa)) (q (w 0x90c38081d6800b 0x1f642e9803d0492 0x1904263801104f2 0x214409085a109aa) (w 0x2354003801b11d6 0x14092801f0002 0x15ec17c81e88017 0x1fdc3b588fd049e))) (q (q (w 0x166c181840d0876 0x2dc01489ad079a 0x5c0bb839b00d2 0x69424387b703c6) (w 0x23ac4708241002a 0x49400088d50036 0x7c00588f9000a 0x1c23280090006)) (q (w 0x2384428800111aa 0x6c0118003003e 0x204001801f11c2 0xb1c22c4001801a) (w 0xc0008055015a 0x14029886a800b 0xec6bb40018002 0x34001800108a2))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h64 h81 h92 h110 h111 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4020 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u101 Z1988 101),(R u92 Z3098 92)⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,(R (R Z1309 u25 25) u28 28),Z2256,Z3415⟩,⟨Z519,Z1532,(R Z2589 u122 122),Z3722⟩,⟨Z784,Z1761,Z2776,Z3928⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),Z2042,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z400,Z4108,Z400,Z400⟩,(R u92 Z1370 92),Z2274,Z3491⟩,⟨Z559,Z1554,(R Z2641 u123 123),Z3792⟩,⟨Z811,Z1811,(R u127 Z2837 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2060,(R u127 Z3298 127)⟩,⟨⟨Z462,Z4126,Z462,Z462⟩,(R u92 Z1434 92),Z2345,Z3564⟩,⟨Z645,(R u127 Z1597 127),Z2674,Z3868⟩,⟨Z922,Z1862,(R Z2884 u64 64),Z3965⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,Z1222,(R (R Z2168 u110 110) u122 122),Z3321⟩,⟨⟨Z496,Z4145,Z496,Z496⟩,(R u85 Z1482 85),(R u127 (R u111 Z2427 111) 127),Z3635⟩,⟨(R Z722 u110 110),(R u101 (R u65 Z1698 65) 101),Z2690,Z3908⟩,⟨Z971,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u111 (R u101 Z1998 101) 111),(R u121 Z3138 121)⟩,⟨⟨Z293,Z4092,Z293,Z293⟩,(R u92 Z1325 92),Z2261,Z3434⟩,⟨Z528,Z1540,Z2594,Z3747⟩,⟨Z790,Z1774,Z2793,Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2046,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨Z404,Z4112,Z404,Z404⟩,(R u92 Z1422 92),(R u111 (R u101 Z2317 101) 111),Z3505⟩,⟨(R Z587 u44 44),Z1561,(R Z2646 u123 123),Z3828⟩,⟨Z817,Z1818,(R u127 Z2841 127),Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u121 Z2102 121),Z3302⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,(R u92 Z1438 92),(R u111 Z2412 111),Z3572⟩,⟨Z681,Z1606,Z2678,Z3881⟩,⟨Z929,Z1867,Z2899,Z3969⟩⟩,⟨⟨⟨Z177,Z4075,Z177,Z177⟩,Z1226,(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3327⟩,⟨⟨Z501,Z4150,Z501,Z501⟩,Z1501,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3654⟩,⟨(R Z747 u47 47),Z1726,Z2694,Z3914⟩,⟨Z981,Z1931,(R u58 (R u57 Z2949 57) 58),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2017,Z3158⟩,⟨⟨Z331,Z4098,Z331,Z331⟩,Z1341,Z2265,Z3447⟩,⟨Z542,Z1544,(R (R Z2616 u49 49) u59 59),Z3759⟩,⟨Z795,Z1796,Z2798,Z3936⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R u21 Z1140 21),Z2050,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4117,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1426 92),Z2332,Z3521⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 Z1586 127),Z2650,Z3854⟩,⟨Z823,Z1837,Z2851,Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u20 20),Z2117,Z3306⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,(R u92 Z1443 92),(R u127 (R u111 Z2416 111) 127),Z3613⟩,⟨Z692,(R (R Z1631 u28 28) u64 64),Z2682,(R Z3900 u20 20)⟩,⟨Z953,(R u37 (R Z1888 u5 5) 37),Z2909,Z3973⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,(R u121 Z1265 121),(R u111 Z2201 111),Z3337⟩,⟨⟨Z505,Z4156,Z505,Z505⟩,Z1512,(R Z2487 u110 110),Z3666⟩,⟨(R u111 Z757 111),Z1750,(R u101 (R u85 Z2736 85) 101),Z3919⟩,⟨Z1016,(R u101 Z1937 101),(R u58 (R u57 Z2953 57) 58),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4032 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),Z2028,Z3188⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2269,Z3458⟩,⟨Z550,Z1548,Z2626,Z3763⟩,⟨Z805,Z1800,Z2804,Z3941⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2054,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1430 92),Z2341,Z3545⟩,⟨(R u92 Z605 92),Z1591,Z2658,Z3862⟩,⟨Z883,(R Z1844 u44 44),Z2878,Z3959⟩⟩,⟨⟨⟨Z150,Z4067,Z150,Z150⟩,Z1217,Z2152,Z3310⟩,⟨⟨Z489,Z4141,Z489,Z489⟩,(R u21 Z1461 21),(R u111 Z2421 111),Z3617⟩,⟨Z718,Z1659,Z2686,Z3904⟩,⟨(R Z959 u20 20),(R u101 Z1894 101),(R u121 Z2940 121),Z3978⟩⟩,⟨⟨⟨Z186,Z4084,Z186,Z186⟩,(R u121 Z1277 121),Z2252,Z3353⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,Z1516,Z2573,Z3708⟩,⟨Z780,Z1755,Z2753,Z3924⟩,⟨(R u92 Z1026 92),(R u37 Z1959 37),Z3052,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4021 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u111 (R u101 Z1995 101) 111),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,(R u92 Z1316 92),Z2257,Z3417⟩,⟨Z520,Z1533,(R Z2591 u122 122),Z3724⟩,⟨Z786,Z1765,Z2790,Z3929⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),Z2043,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,(R u92 Z1372 92),Z2276,Z3495⟩,⟨Z560,Z1556,(R Z2642 u123 123),Z3816⟩,⟨Z812,Z1813,Z2838,Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u127 Z3299 127)⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,(R u92 Z1435 92),Z2354,Z3566⟩,⟨Z647,(R u127 Z1598 127),Z2675,Z3873⟩,⟨Z924,Z1864,(R Z2885 u64 64),Z3966⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,Z1223,(R (R Z2169 u110 110) u122 122),Z3322⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u85 Z1488 85),(R u127 (R u111 Z2428 111) 127),Z3639⟩,⟨(R Z723 u110 110),(R u101 (R u65 Z1703 65) 101),Z2691,Z3909⟩,⟨Z972,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u111 (R u101 Z1999 101) 111),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1326 92),Z2262,Z3436⟩,⟨Z531,Z1541,Z2604,Z3749⟩,⟨Z792,Z1782,Z2794,Z3933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),Z2047,(R u127 Z3246 127)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R u92 Z1423 92),(R u101 Z2320 101),Z3506⟩,⟨(R (R Z588 u28 28) u44 44),Z1570,Z2647,Z3829⟩,⟨Z818,Z1822,Z2842,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R u121 Z2106 121),Z3303⟩,⟨⟨Z472,Z4133,Z472,Z472⟩,(R u92 Z1439 92),(R u111 Z2413 111),Z3577⟩,⟨Z684,Z1608,Z2679,Z3895⟩,⟨(R Z930 u81 81),Z1868,Z2901,Z3970⟩⟩,⟨⟨⟨Z178,Z4076,Z178,Z178⟩,Z1227,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨Z502,Z4151,Z502,Z502⟩,Z1503,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3656⟩,⟨(R Z749 u47 47),Z1727,Z2696,Z3915⟩,⟨Z982,(R u101 Z1932 101),(R u58 (R u57 Z2950 57) 58),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4029 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1077 21),Z2019,Z3178⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,Z1358,Z2266,Z3449⟩,⟨Z543,Z1545,(R (R Z2618 u49 49) u59 59),Z3760⟩,⟨Z796,Z1797,Z2799,Z3937⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1141 21),Z2051,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1427 92),Z2333,Z3524⟩,⟨(R u92 Z594 92),Z1587,Z2652,Z3858⟩,⟨Z824,(R Z1839 u44 44),Z2855,Z3955⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z1214,(R (R Z2139 u41 41) u44 44),Z3307⟩,⟨⟨Z476,Z4137,Z476,Z476⟩,(R u92 Z1445 92),(R u111 Z2417 111),Z3614⟩,⟨Z694,(R (R Z1632 u28 28) u64 64),Z2683,Z3901⟩,⟨Z954,(R u101 Z1889 101),Z2910,Z3974⟩⟩,⟨⟨⟨Z183,Z4081,Z183,Z183⟩,(R u121 Z1268 121),(R Z2220 u123 123),Z3339⟩,⟨⟨Z506,Z4157,Z506,Z506⟩,Z1513,(R u121 Z2516 121),Z3668⟩,⟨(R u111 Z763 111),Z1752,(R u101 (R u85 Z2742 85) 101),Z3920⟩,⟨(R u92 Z1017 92),(R u101 Z1938 101),(R u58 (R u57 Z2954 57) 58),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2029,Z3193⟩,⟨⟨Z359,Z4105,Z359,Z359⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2271,Z3465⟩,⟨Z554,Z1549,Z2630,Z3764⟩,⟨Z806,Z1801,Z2806,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1156 85),Z2055,(R u127 Z3295 127)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,(R u92 Z1431 92),Z2342,Z3546⟩,⟨Z613,(R u127 Z1592 127),Z2659,Z3863⟩,⟨(R Z906 u20 20),Z1846,(R Z2880 u64 64),Z3961⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z1218,(R (R Z2164 u110 110) u122 122),Z3317⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,(R u85 Z1475 85),(R u127 (R u111 Z2424 111) 127),Z3618⟩,⟨(R Z719 u110 110),(R u37 (R u1 Z1666 1) 37),Z2687,Z3905⟩,⟨Z968,(R u101 Z1895 101),(R u121 Z2941 121),Z3979⟩⟩,⟨⟨⟨Z187,Z4085,Z187,Z187⟩,(R u121 Z1280 121),Z2253,Z3378⟩,⟨⟨Z516,Z4163,Z516,Z516⟩,Z1520,Z2579,Z3716⟩,⟨Z781,Z1757,Z2764,Z3925⟩,⟨(R u92 Z1030 92),(R u101 Z1985 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4017 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u92 Z1317 92),Z2259,Z3432⟩,⟨Z521,Z1536,(R Z2592 u122 122),Z3742⟩,⟨Z787,Z1770,Z2791,Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z2044,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,(R u92 Z1373 92),(R u37 Z2285 37),Z3500⟩,⟨Z565,Z1558,(R Z2644 u123 123),Z3823⟩,⟨Z814,Z1814,Z2839,Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u127 Z3300 127)⟩,⟨⟨Z465,Z4129,Z465,Z465⟩,(R u92 Z1436 92),(R u111 Z2409 111),Z3569⟩,⟨Z648,(R u127 Z1599 127),Z2676,Z3874⟩,⟨Z925,Z1865,Z2888,Z3967⟩⟩,⟨⟨⟨Z174,Z4073,Z174,Z174⟩,Z1224,Z2170,Z3323⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,Z1496,(R u111 Z2430 111),Z3651⟩,⟨Z724,(R u101 (R u65 Z1704 65) 101),Z2692,Z3910⟩,⟨Z979,(R u37 Z1906 37),(R u58 (R u57 Z2947 57) 58),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),Z2011,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z298 u69 69),Z4096,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1328 92),Z2263,Z3437⟩,⟨Z532,Z1542,Z2613,Z3756⟩,⟨Z793,Z1785,Z2796,Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2048,(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R u1 Z411 1),Z4115,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1424 92),(R u101 Z2322 101),Z3517⟩,⟨(R (R Z589 u28 28) u44 44),Z1582,Z2648,Z3830⟩,⟨Z819,Z1825,(R u127 Z2849 127),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,(R u121 Z2109 121),Z3304⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,(R u92 Z1440 92),(R u127 (R u111 Z2414 111) 127),Z3578⟩,⟨Z689,(R (R Z1628 u28 28) u64 64),Z2680,Z3896⟩,⟨(R Z932 u81 81),Z1869,Z2906,Z3971⟩⟩,⟨⟨⟨Z179,Z4077,Z179,Z179⟩,Z1228,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3331⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,Z1504,(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨Z751,Z1737,(R u37 (R u21 Z2710 21) 37),Z3916⟩,⟨(R Z983 u81 81),(R u101 Z1934 101),(R u58 (R u57 Z2951 57) 58),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4030 u20 20),Z35,Z35⟩,(R u21 Z1080 21),Z2022,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R (R Z1362 u25 25) u28 28),Z2267,Z3452⟩,⟨Z545,Z1546,(R Z2619 u59 59),Z3761⟩,⟨Z797,Z1798,Z2802,Z3938⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),Z2052,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1428 92),Z2339,Z3525⟩,⟨Z602,(R u127 Z1588 127),Z2653,Z3860⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1842 u44 44),Z2859,Z3957⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z1215,Z2145,Z3308⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,(R u92 Z1446 92),(R u127 (R u111 Z2418 111) 127),Z3615⟩,⟨Z697,(R u92 Z1644 92),Z2684,Z3902⟩,⟨Z956,(R u101 Z1890 101),Z2911,Z3976⟩⟩,⟨⟨⟨Z184,Z4082,Z184,Z184⟩,(R u121 Z1271 121),Z2250,Z3341⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1514,(R Z2537 u81 81),Z3670⟩,⟨Z777,Z1753,(R u101 (R u85 Z2745 85) 101),(R Z3922 u20 20)⟩,⟨Z1018,(R u101 Z1941 101),(R u58 (R u57 Z2955 57) 58),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),Z2030,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z372,Z4106,Z372,Z372⟩,(R (R Z1366 u28 28) u59 59),Z2272,Z3467⟩,⟨Z555,Z1552,Z2636,Z3784⟩,⟨Z808,Z1808,Z2812,Z3944⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1159 85),Z2056,(R u127 Z3296 127)⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,(R u92 Z1432 92),Z2343,Z3547⟩,⟨Z618,(R u127 Z1595 127),Z2661,Z3864⟩,⟨(R Z907 u20 20),Z1855,(R Z2881 u64 64),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,Z1220,(R (R Z2166 u110 110) u122 122),Z3318⟩,⟨⟨Z492,Z4143,Z492,Z492⟩,(R u85 Z1478 85),(R u127 (R u111 Z2425 111) 127),Z3619⟩,⟨(R Z720 u110 110),(R u37 (R u1 Z1672 1) 37),Z2688,Z3906⟩,⟨Z969,(R u101 Z1896 101),(R u121 Z2942 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z247,Z4086,Z247,Z247⟩,(R Z1282 u81 81),Z2254,Z3384⟩,⟨⟨Z517,Z4165,Z517,Z517⟩,Z1529,Z2586,Z3719⟩,⟨Z782,Z1758,Z2767,Z3926⟩,⟨(R u92 Z1033 92),(R u111 (R u101 Z1986 101) 111),(R u92 Z3096 92),(R Z4018 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4023 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,Z1322,Z2260,Z3433⟩,⟨Z522,Z1539,(R Z2593 u122 122),Z3746⟩,⟨Z789,Z1773,Z2792,Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,Z2045,(R u127 Z3239 127)⟩,⟨⟨Z403,Z4111,Z403,Z403⟩,(R Z1393 u123 123),(R u111 (R u101 Z2316 101) 111),Z3501⟩,⟨Z567,Z1559,(R Z2645 u123 123),Z3826⟩,⟨Z816,Z1817,(R u127 Z2840 127),Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u121 Z2100 121),Z3301⟩,⟨⟨Z470,Z4130,Z470,Z470⟩,(R u92 Z1437 92),(R u127 (R u111 Z2411 111) 127),Z3570⟩,⟨Z671,Z1600,Z2677,Z3875⟩,⟨Z927,Z1866,Z2898,Z3968⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,Z1225,(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3325⟩,⟨⟨Z500,Z4149,Z500,Z500⟩,Z1500,Z2435,Z3652⟩,⟨(R Z746 u47 47),Z1712,Z2693,Z3911⟩,⟨Z980,(R u37 Z1907 37),(R u58 (R u57 Z2948 57) 58),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2016,(R u121 Z3150 121)⟩,⟨⟨(R Z323 u5 5),Z4097,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1339 u122 122),Z2264,Z3439⟩,⟨Z539,Z1543,(R (R Z2615 u49 49) u59 59),Z3758⟩,⟨Z794,Z1788,Z2797,Z3935⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R u21 Z1132 21),Z2049,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1425 92),Z2330,Z3519⟩,⟨(R (R Z590 u28 28) u44 44),(R u127 Z1583 127),Z2649,Z3832⟩,⟨Z822,Z1834,(R u127 Z2850 127),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,Z2112,Z3305⟩,⟨⟨Z474,Z4135,Z474,Z474⟩,(R u92 Z1441 92),(R u111 Z2415 111),Z3579⟩,⟨Z690,(R (R Z1629 u28 28) u64 64),Z2681,Z3897⟩,⟨Z936,Z1870,Z2907,Z3972⟩⟩,⟨⟨⟨Z180,Z4079,Z180,Z180⟩,Z1230,(R u111 Z2197 111),Z3333⟩,⟨⟨Z504,Z4155,Z504,Z504⟩,Z1511,(R u111 Z2466 111),Z3665⟩,⟨Z753,Z1749,(R u37 (R u21 Z2716 21) 37),Z3918⟩,⟨(R Z988 u81 81),(R u101 Z1935 101),(R u58 (R u57 Z2952 57) 58),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4031 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1102,Z2025,Z3186⟩,⟨⟨Z335,Z4103,Z335,Z335⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2268,Z3456⟩,⟨Z547,Z1547,Z2623,Z3762⟩,⟨Z804,Z1799,Z2803,Z3940⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),Z2053,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1429 92),Z2340,Z3528⟩,⟨(R u92 Z603 92),(R u127 Z1589 127),Z2655,Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1843 u44 44),Z2869,Z3958⟩⟩,⟨⟨⟨Z146,Z4066,Z146,Z146⟩,Z1216,Z2147,Z3309⟩,⟨⟨Z484,Z4139,Z484,Z484⟩,(R u21 Z1449 21),(R u127 (R u111 Z2420 111) 127),Z3616⟩,⟨Z709,Z1656,Z2685,Z3903⟩,⟨(R Z957 u20 20),(R u101 Z1891 101),(R u121 Z2939 121),Z3977⟩⟩,⟨⟨⟨Z185,Z4083,Z185,Z185⟩,(R u121 Z1274 121),Z2251,Z3351⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,Z1515,Z2541,Z3675⟩,⟨Z778,Z1754,(R u101 (R u85 Z2746 85) 101),Z3923⟩,⟨(R u92 Z1020 92),(R Z1957 u110 110),(R u58 (R u57 Z2956 57) 58),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4036,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),Z2031,(R Z3206 u122 122)⟩,⟨⟨Z378,Z4107,Z378,Z378⟩,(R u92 Z1368 92),Z2273,Z3488⟩,⟨Z558,Z1553,Z2639,Z3789⟩,⟨Z810,Z1810,Z2813,Z3945⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2058,(R u127 Z3297 127)⟩,⟨⟨Z460,Z4125,Z460,Z460⟩,(R u92 Z1433 92),Z2344,Z3563⟩,⟨(R Z644 u5 5),Z1596,Z2664,Z3866⟩,⟨Z920,Z1859,(R Z2883 u64 64),Z3964⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4070,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1221,(R Z2167 u122 122),Z3319⟩,⟨⟨Z495,Z4144,Z495,Z495⟩,(R u85 Z1481 85),(R u111 Z2426 111),Z3620⟩,⟨(R Z721 u110 110),(R u101 (R u65 Z1692 65) 101),Z2689,Z3907⟩,⟨Z970,(R u101 Z1898 101),(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4087,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1288,Z2255,Z3395⟩,⟨Z518,Z1530,(R Z2588 u122 122),Z3721⟩,⟨Z783,Z1760,Z2768,Z3927⟩,⟨(R u92 Z1035 92),(R u101 Z1987 101),(R u92 Z3097 92),(R Z4019 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
