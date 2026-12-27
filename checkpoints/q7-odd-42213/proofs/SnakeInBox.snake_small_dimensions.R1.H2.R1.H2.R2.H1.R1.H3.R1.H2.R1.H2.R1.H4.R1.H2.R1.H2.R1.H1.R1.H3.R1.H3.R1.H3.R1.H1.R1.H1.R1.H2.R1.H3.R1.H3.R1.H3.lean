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
private def s1872449 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 62129722662989) (lf 141838207991812) (lf 141838207991812)) (node (lf 12617949332) (lf 3547567) (lf 12617949332) (lf 12617949332)) (node (lf 1695949) (lf 125354526933016) (lf 1695949) (lf 1695949)) (lf 53332555702301)) (node (node (lf 117110136316053) (lf 13577312605488510795824) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311931) (lf 3424585) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040730831) (lf 1638472) (lf 16040730831) (lf 16040730831)) (lf 1585320401457348640)) (node (node (lf 1261025489527668744) (lf 2072827) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1581121) (lf 3514795) (lf 1581121) (lf 1581121)) (node (lf 14430150867) (lf 131953475846196) (lf 14430150867) (lf 14430150867)) (lf 130857454854342)) (node (node (lf 123708011454623) (lf 17249050865) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 3506553) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622509781) (lf 125357748158536) (lf 123709622509781) (lf 123709622509781)) (lf 15638257893))) (node (node (node (lf 1122313) (lf 139104127590605) (lf 1122313) (lf 1122313)) (node (lf 1499317) (lf 3522841) (lf 1499317) (lf 1499317)) (node (lf 6241787981) (lf 86871887822876) (lf 6241787981) (lf 6241787981)) (lf 53332690001999)) (node (node (lf 1237015) (lf 2048210) (lf 1237015) (lf 1237015)) (node (lf 139101174472885) (lf 3260747) (lf 139101174472885) (lf 139101174472885)) (node (lf 1712209) (lf 1867876) (lf 1712209) (lf 1712209)) (lf 1153045214564909216)) (node (node (lf 103914654638229) (lf 68726792364093) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421857) (lf 3506535) (lf 106115691421857) (lf 106115691421857)) (node (lf 118761551708308) (lf 123157516910646) (lf 118761551708308) (lf 118761551708308)) (lf 1908841)) (node (node (lf 56628540203047) (lf 17249018081) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661570236615) (lf 85771570872336) (lf 117661570236615) (lf 117661570236615)) (node (lf 123709622493385) (lf 125358553464916) (lf 123709622493385) (lf 123709622493385)) (lf 15638257865))) (node (node (node (lf 10268844169) (lf 62129856897103) (lf 10268844169) (lf 10268844169)) (node (lf 1482905) (lf 3506487) (lf 1482905) (lf 1482905)) (node (lf 15906480325) (lf 109961632350236) (lf 15906480325) (lf 15906480325)) (lf 123710025162959)) (node (node (lf 30238247673863) (lf 991285) (lf 30238247673863) (lf 30238247673863)) (node (lf 1564735) (lf 3539287) (lf 1564735) (lf 1564735)) (node (lf 62128917192777) (lf 2064508) (lf 62128917192777) (lf 62128917192777)) (lf 129757943210180)) (node (node (lf 53328528793625) (lf 140754468831420) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747322053) (lf 3457393) (lf 117111747322053) (lf 117111747322053)) (node (lf 188022797295638) (lf 117660629778496) (lf 188022797295638) (lf 188022797295638)) (lf 62129454243913)) (node (node (lf 1450033) (lf 141304224555201) (lf 1450033) (lf 1450033)) (node (lf 44535120453641) (lf 126453501706256) (lf 44535120453641) (lf 44535120453641)) (node (lf 119311307448473) (lf 125358687682646) (lf 119311307448473) (lf 119311307448473)) (lf 136904835899593))) (node (node (node (lf 15944596496403) (lf 16040911055) (lf 15944596496403) (lf 15944596496403)) (node (lf 2039961) (lf 3473729) (lf 2039961) (lf 2039961)) (node (lf 6375989319) (lf 109961766567966) (lf 6375989319) (lf 6375989319)) (lf 15101321375)) (node (node (lf 100066162573463) (lf 827445) (lf 100066162573463) (lf 100066162573463)) (node (lf 35738356211743) (lf 3318163) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709085524113) (lf 116560312827956) (lf 123709085524113) (lf 123709085524113)) (lf 129757943210180)) (node (node (lf 53328528744465) (lf 140754267390142) (lf 53328528744465) (lf 53328528744465)) (node (lf 125358017413317) (lf 3375481) (lf 125358017413317) (lf 125358017413317)) (node (lf 119311441748167) (lf 136352327729216) (lf 119311441748167) (lf 119311441748167)) (lf 66527500738633)) (node (node (lf 12953460881) (lf 3227907) (lf 12953460881) (lf 12953460881)) (node (lf 8560262138234951729288) (lf 98966247473176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 53332555816989) (lf 131956697071716) (lf 53332555816989) (lf 53332555816989)) (lf 16712081641)))) (node (node (node (node (lf 1409359877) (lf 13429788191944442740780) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 3211529) (lf 1499191) (lf 1499191)) (node (lf 1794253) (lf 126454038577176) (lf 1794253) (lf 1794253)) (lf 105181121517887267174711324)) (node (node (lf 117110136348821) (lf 13577312605488242360368) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738221977645) (lf 3490121) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040714439) (lf 1736788) (lf 16040714439) (lf 16040714439)) (lf 1585320401457250336)) (node (node (lf 10604478619) (lf 16980599003) (lf 10604478619) (lf 10604478619)) (node (lf 1441187619047702560) (lf 3539297) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14698586323) (lf 138550545711156) (lf 14698586323) (lf 14698586323)) (lf 15973810407)) (node (node (lf 123705863938201) (lf 17249050849) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687883271) (lf 3539321) (lf 56630687883271) (lf 56630687883271)) (node (lf 119311441764553) (lf 126457259802696) (lf 119311441764553) (lf 119311441764553)) (lf 136905372803303))) (node (node (node (lf 40133852209157) (lf 131957302001868) (lf 40133852209157) (lf 40133852209157)) (node (lf 1581239) (lf 3309867) (lf 1581239) (lf 1581239)) (node (lf 7315628109) (lf 1277980) (lf 7315628109) (lf 7315628109)) (lf 53332690001951)) (node (node (lf 30238247673875) (lf 1024121) (lf 30238247673875) (lf 30238247673875)) (node (lf 139101174472861) (lf 3293515) (lf 139101174472861) (lf 139101174472861)) (node (lf 53331750395977) (lf 1884262) (lf 53331750395977) (lf 53331750395977)) (lf 1153045214162190496)) (node (node (lf 88521357615255) (lf 140754468946156) (lf 88521357615255) (lf 88521357615255)) (node (lf 9445602264933595480224) (lf 3309933) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 118761551593620) (lf 125356540198966) (lf 118761551593620) (lf 118761551593620)) (lf 66527500755045)) (node (node (lf 15570698376) (lf 141304224751857) (lf 15570698376) (lf 15570698376)) (node (lf 126457663258823) (lf 1179664) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904298930389) (lf 126458065109076) (lf 136904298930389) (lf 136904298930389)) (lf 136905372803301))) (node (node (node (lf 13490135177) (lf 62129856897071) (lf 13490135177) (lf 13490135177)) (node (lf 2039989) (lf 3522871) (lf 2039989) (lf 2039989)) (node (lf 1695823) (lf 1294366) (lf 1695823) (lf 1695823)) (lf 15101321431)) (node (node (lf 47832447000599) (lf 1024101) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 3277149) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709085573265) (lf 100067638165556) (lf 123709085573265) (lf 123709085573265)) (lf 15839592677)) (node (node (lf 35736342732825) (lf 17249034479) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377215173) (lf 3482023) (lf 125908377215173) (lf 125908377215173)) (node (lf 188022327394326) (lf 125357211287616) (lf 188022327394326) (lf 188022327394326)) (lf 66527500755017)) (node (node (lf 62126769446959) (lf 141303956250849) (lf 62126769446959) (lf 62126769446959)) (node (lf 12101532530700077023300) (lf 85772107743256) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904298930377) (lf 136353804124246) (lf 136904298930377) (lf 136904298930377)) (lf 16712016101))) (node (node (node (lf 46730922074131) (lf 131957436235982) (lf 46730922074131) (lf 46730922074131)) (node (lf 1548349) (lf 3506497) (lf 1548349) (lf 1548349)) (node (lf 7449862223) (lf 1474612) (lf 7449862223) (lf 7449862223)) (lf 14967038111)) (node (node (lf 1253401) (lf 696373) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 3440993) (lf 12953575583) (lf 12953575583)) (node (lf 132505178546321) (lf 123157382692916) (lf 132505178546321) (lf 132505178546321)) (lf 1892455)) (node (node (lf 53330676293657) (lf 140753462083774) (lf 53330676293657) (lf 53330676293657)) (node (lf 125358554284229) (lf 3424633) (lf 125358554284229) (lf 125358554284229)) (node (lf 999917878962176198) (lf 138551351017536) (lf 999917878962176198) (lf 999917878962176198)) (lf 66528037642313)) (node (node (lf 16174686353) (lf 3252619) (lf 16174686353) (lf 16174686353)) (node (lf 8560262142083443769480) (lf 105563317338136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 53332555767885) (lf 136354743648356) (lf 53332555767885) (lf 53332555767885)) (lf 16712016073)))) (node (node (node (node (lf 1543577607) (lf 139104396091621) (lf 1543577607) (lf 1543577607)) (node (lf 170428463505430) (lf 3375385) (lf 170428463505430) (lf 170428463505430)) (node (lf 1794255) (lf 131951596797976) (lf 1794255) (lf 1794255)) (lf 1826911)) (node (node (lf 98966516727957) (lf 132507057856721) (lf 98966516727957) (lf 98966516727957)) (node (lf 68723839311925) (lf 3195211) (lf 68723839311925) (lf 68723839311925)) (node (lf 13893165199) (lf 1753174) (lf 13893165199) (lf 13893165199)) (lf 1585320401323032608)) (node (node (lf 88521223397525) (lf 2056411) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 3359079) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14698602707) (lf 105565330604086) (lf 14698602707) (lf 14698602707)) (lf 15571148998)) (node (node (lf 123708011454609) (lf 17249050817) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023060679) (lf 3219847) (lf 127008023060679) (lf 127008023060679)) (node (lf 136903762043093) (lf 131954818023496) (lf 136903762043093) (lf 136903762043093)) (lf 136904835915977))) (node (node (node (lf 40133852274697) (lf 138554573168844) (lf 40133852274697) (lf 40133852274697)) (node (lf 2039991) (lf 3359031) (lf 2039991) (lf 2039991)) (node (lf 14027432133) (lf 98966515908636) (lf 14027432133) (lf 14027432133)) (lf 12913148743045081579550)) (node (node (lf 30238650343447) (lf 991333) (lf 30238650343447) (lf 30238650343447)) (node (lf 139100905971869) (lf 3359063) (lf 139100905971869) (lf 139100905971869)) (node (lf 62128917192781) (lf 1966192) (lf 62128917192781) (lf 62128917192781)) (lf 1876069)) (node (node (lf 1318945) (lf 1153060609606910140) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 3285391) (lf 1613893) (lf 1613893)) (node (lf 1761367) (lf 109964048269376) (lf 1761367) (lf 1761367)) (lf 57731273498697)) (node (node (lf 163831125229612) (lf 141304224751841) (lf 163831125229612) (lf 163831125229612)) (node (lf 126458200178887) (lf 116557896908816) (lf 126458200178887) (lf 126458200178887)) (node (lf 123709622493337) (lf 131955623329876) (lf 123709622493337) (lf 123709622493337)) (lf 132506789388489))) (node (node (node (lf 7674638256168252850312) (lf 16175194343) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1581209) (lf 3375425) (lf 1581209) (lf 1581209)) (node (lf 5436465223) (lf 98966650126366) (lf 5436465223) (lf 5436465223)) (lf 123710025162911)) (node (node (lf 47832447049751) (lf 1024053) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244511) (lf 3211615) (lf 35738356244511) (lf 35738356244511)) (node (lf 132506252353741) (lf 105565196386356) (lf 132506252353741) (lf 132506252353741)) (lf 15571132612)) (node (node (lf 53328528777241) (lf 140754267521246) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 3506545) (lf 125908377247941) (lf 125908377247941)) (node (lf 1540282755446259734) (lf 126456722931776) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 66528037642341)) (node (node (lf 62126769446957) (lf 9482761497348356702400) (lf 62126769446957) (lf 62126769446957)) (node (lf 12101532530700077023240) (lf 86871619387416) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 6376104027) (lf 131956428636256) (lf 6376104027) (lf 6376104027)) (lf 15638241481))) (node (node (node (lf 15944596496389) (lf 1974385) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738222026805) (lf 3522881) (lf 35738222026805) (lf 35738222026805)) (node (lf 14027448519) (lf 1490998) (lf 14027448519) (lf 14027448519)) (lf 14966972575)) (node (node (lf 1261025489527685140) (lf 25233924200) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819292319) (lf 3473761) (lf 12819292319) (lf 12819292319)) (node (lf 132506252353681) (lf 125356405981236) (lf 132506252353681) (lf 132506252353681)) (lf 1612349146718330950)) (node (node (lf 53330676293649) (lf 137454927200446) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 3449251) (lf 1630279) (lf 1630279)) (node (lf 999917878962176150) (lf 116561655005256) (lf 999917878962176150) (lf 999917878962176150)) (lf 132506789404901)) (node (node (lf 1482805) (lf 3293443) (lf 1482805) (lf 1482805)) (node (lf 8560262142083443753096) (lf 109961363914776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68725987057749) (lf 131956831289446) (lf 68725987057749) (lf 68725987057749)) (lf 1941613)))) (node (node (node (node (lf 2617319431) (lf 139104396091597) (lf 2617319431) (lf 2617319431)) (node (lf 170427993604118) (lf 3424537) (lf 170427993604118) (lf 170427993604118)) (node (lf 14631420108) (lf 136349643374616) (lf 14631420108) (lf 14631420108)) (lf 53332690034775)) (node (node (lf 116558702772373) (lf 2056403) (lf 116558702772373) (lf 116558702772373)) (node (lf 35738221912093) (lf 3244363) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040845519) (lf 1835104) (lf 16040845519) (lf 16040845519)) (lf 1153045214564909264)) (node (node (lf 103914654638235) (lf 2072701) (lf 103914654638235) (lf 103914654638235)) (node (lf 1441187618913386528) (lf 3457383) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 118761551708356) (lf 109963377180726) (lf 118761551708356) (lf 118761551708356)) (lf 130857454854342)) (node (node (lf 7084274890716363292816) (lf 17249018097) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127008023109831) (lf 3383707) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904298930391) (lf 117661971955796) (lf 136904298930391) (lf 136904298930391)) (lf 16712016103))) (node (node (node (lf 9740205138888510980100) (lf 1957999) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581237) (lf 3473719) (lf 1581237) (lf 1581237)) (node (lf 15906513101) (lf 105563585773596) (lf 15906513101) (lf 15906513101)) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 991317) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565801316508) (lf 3490135) (lf 105565801316508) (lf 105565801316508)) (node (lf 53331750395921) (lf 2031736) (lf 53331750395921) (lf 53331750395921)) (lf 130307766132933)) (node (node (lf 35736342749209) (lf 140754468946108) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042054213) (lf 3375473) (lf 55531042054213) (lf 55531042054213)) (node (lf 188022797295686) (lf 116561118134336) (lf 188022797295686) (lf 188022797295686)) (lf 66528037642343)) (node (node (lf 7315267629) (lf 141304224686305) (lf 7315267629) (lf 7315267629)) (node (lf 1646665) (lf 125353990062096) (lf 1646665) (lf 1646665)) (node (lf 136903762026697) (lf 136353669906516) (lf 136903762026697) (lf 136903762026697)) (lf 16175145189))) (node (node (node (lf 1220629) (lf 16175194319) (lf 1220629) (lf 1220629)) (node (lf 2040001) (lf 3440961) (lf 2040001) (lf 2040001)) (node (lf 6376005711) (lf 105563719991326) (lf 6376005711) (lf 6376005711)) (lf 15101321423)) (node (node (lf 47832446984199) (lf 827477) (lf 47832446984199) (lf 47832446984199)) (node (lf 35738356211759) (lf 3293535) (lf 35738356211759) (lf 35738356211759)) (node (lf 132506252353737) (lf 109963242962996) (lf 132506252353737) (lf 132506252353737)) (lf 15839568068)) (node (node (lf 53330676293661) (lf 140754267521214) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924391109) (lf 3539313) (lf 116561924391109) (lf 116561924391109)) (node (lf 1540282755446259734) (lf 131954281152576) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 62129454227529)) (node (node (lf 62126769446929) (lf 3195139) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912455614661) (lf 1245208) (lf 114912455614661) (lf 114912455614661)) (node (lf 1126021967331868826) (lf 126459138850916) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 136905372803273))) (node (node (node (lf 117108525703317) (lf 13577312605488510992464) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738222026781) (lf 3547567) (lf 35738222026781) (lf 35738222026781)) (node (lf 14966989007) (lf 1572928) (lf 14966989007) (lf 14966989007)) (lf 1843297)) (node (node (lf 1261025489527685128) (lf 140754200363224) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105565935550622) (lf 3490145) (lf 105565935550622) (lf 105565935550622)) (node (lf 8855378520966094717072) (lf 126455917625396) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1612349146718330918)) (node (node (lf 123705863954577) (lf 17249050873) (lf 123705863954577) (lf 123705863954577)) (node (lf 56630151028807) (lf 3473785) (lf 56630151028807) (lf 56630151028807)) (node (lf 972895731106496662) (lf 123158724870216) (lf 972895731106496662) (lf 972895731106496662)) (lf 128108608659657)) (node (node (lf 12685058197) (lf 3514795) (lf 12685058197) (lf 12685058197)) (node (lf 181425459019852) (lf 123155503644696) (lf 181425459019852) (lf 181425459019852)) (lf 68725987057741) (lf 68727060930661)))))
set_option maxRecDepth 65536 in
private def p1872449 : Prog := (q (q (q (q (q (q (q (q (w 0xa32156c2e70559 0x89c12a428d85ce 0x51c10280d886ff 0xe060a182430496) (w 0xa12022c0450085 0x5460a88383855a 0xe1612582270291 0x92a01ac0350109)) (q (w 0x2641ac43878482 0x904132824e8713 0x8601081488717 0xd5c1a98205070d) (w 0xb94152435b86b6 0x25604a8388854b 0xe2a1c4c241049d 0x97c11f438d8152))) (q (q (w 0x6c610281b0871f 0xc1a15fc2c1057d 0x25604a82fb012e 0xc1e048808f05f5) (w 0xe22126c2410499 0xae4155438984c6 0xe4603680ff0516 0x5221c9c09b049d)) (q (w 0x2b412743958282 0xb6e16e82da872f 0xb9c1624399852e 0xb9e1218176858b) (w 0x6d2036c28b00d9 0xabc0a7428b81a6 0xa820a7c29104fe 0x95213fc2bb05ba)))) (q (q (q (w 0x4c40d242558482 0xa860b2823e8523 0xa22151c2c10545 0x9e400042898502) (w 0xa04149427984f6 0xa0615380fe84f7 0xaf4149c2d305a1 0x69413f80f2854f)) (q (w 0x9fe09880cf03ae 0x33e06781d701e5 0xf2143c2dd050d 0x95a014c029002e) (w 0x5941ca42af8482 0x4600880148577 0xad200ac25f04a9 0xa960c680ff054a))) (q (q (w 0x8fa008c07b0021 0x4440d942b582e6 0xb4c16342bd836a 0xb1e15682d88583) (w 0x214ec29f0539 0x9dc000427d84fa 0x9de15480fe8003 0x207fc2ab01fd)) (q (w 0xb3413b400185ca 0xa7e15c82b684ef 0x3fa13ec2b904f9 0x40c1c040ff8572) (w 0xaae13d80848553 0xe140a581110415 0xae61cc80c2856f 0xb36117822d06d1))))) (q (q (q (q (w 0xb460e581d506f9 0xcf2169c20b0495 0xa4216ec22d0462 0x90412c42e580b6) (w 0xda6015827884b3 0x57a100c201043d 0xb2c101415f844e 0x6413e420381fe)) (q (w 0xe0608d821e8597 0x962018c03106d1 0xa2417140bd817a 0x6c00c818286d3) (w 0xa0413b82790566 0x60e04d80c28037 0xe6411e42778162 0x8540e142b3818e))) (q (q (w 0x5d40c641e383c6 0x93612f824c831b 0xe1a1ccc21b04a9 0x99c11f4207840e) (w 0xe7601180808737 0xb601680b90109 0x1aa1cfc11101b1 0xafc17043a18012)) (q (w 0x49609280ec8747 0x68a1d2c2050495 0x37c0de43a78746 0xa9c0d242118422) (w 0x2ac1c543a98446 0xeae0a081468717 0xeb60b480d3028d 0x54a1cac1610729)))) (q (q (q (w 0xcc0a943af81c2 0xece02d803c8763 0x82155c2ab0561 0x984125402182da) (w 0xec4163823c8563 0xec6055824e858f 0xf21dac0d30371 0x5940ae43838706)) (q (w 0xe6e0fb839a876f 0x55a1dcc25f049d 0x9041dc41578706 0xee612f82588707) (w 0xd605c814f0069 0x53e0b38273047d 0x8fa139c2050365 0xe161c2814b035e))) (q (q (w 0x522158c2050561 0x34c0a543bb803e 0xb9e0c782e6877b 0x43c0a382270495) (w 0x6140d1410d821a 0xf06075815a877f 0x5721d5c0d30755 0x904158415d828a)) (q (w 0xe1e13183868563 0x252052c0a50185 0x8fa1e1c3450066 0x2b418743c582d6) (w 0x7460e88210878f 0xb9a108c1db0479 0x76c1be4145828a 0xcc04242e783a6)))))) (q (q (q (q (q (w 0x6fa1bec28d010b 0xaba147c28f0582 0x48c0744215842a 0x5bc1cd40e98386) (w 0xb0613683c48247 0xeda08fc11f0355 0x98410a439b8282 0x58e0b183aa842b)) (q (w 0xbbe17781cb05e1 0x20200ec01d0595 0x952165c023015a 0x444128425584c6) (w 0x5460a8803c85e3 0x8a20dec0e10379 0x8b4197425384a6 0x47e08f81a88757))) (q (q (w 0x80a1dbc161028d 0x1be10f822300de 0x682101c2630179 0x8fa084c1a30212) (w 0x8e41bd43c984d6 0xf2e098822286f7 0xc1a0a8c03302a1 0x61c14043078182)) (q (w 0x5041e041878312 0xede0a083b68783 0xde071803702a5 0xeba071c05b0189) (w 0x2c0184153855a 0x29602d80a48063 0x21a1e6c07300d9 0x3ca003c033000e)))) (q (q (q (w 0x8f2079c1170232 0x66410141178572 0xae613182588407 0xe22054c0a9078d) (w 0x80c19d40ad815a 0xc5619983150686 0x80e1a382030631 0x6e2183c30705f1)) (q (w 0x1b20dcc20503da 0x7840da40b7816e 0x274051806c8633 0x28e0f781b0813b) (w 0x45a0d8c0a10721 0xc1c17d40a18142 0x3a607481c485f7 0xa9c111430783ce))) (q (q (w 0xa9e13783a48447 0x6fa088c1110419 0xcd20dfc21300d2 0xcba055c30d0156) (w 0x24c1974343845e 0x9a411f43a5845e 0xe961d2831a878f 0xa120b9c173078d)) (q (w 0x86412a415382a6 0x2c415583ae84ab 0x8ec1d242858772 0x4d609a81aa8557) (w 0x2da027c04f0079 0xbc02740b38166 0x95c0938258809f 0x7c415a40b78482))))) (q (q (q (q (w 0x21e1478086824f 0x95e1bc81cf06ed 0xaba0eec1dd0365 0x824125428f8436) (w 0x43e08782d2855f 0x92a147c0b7051d 0x5941e0410f821e 0x81e1308206856b)) (q (w 0xf20dec1cd0379 0xe4c06141cd80a6 0xcf40e5833e85a7 0x8140ee433d8462) (w 0xda61b4803c83bb 0xde618081cb0605 0x7660ec81cb06c5 0x7641b081d306ed))) (q (q (w 0x95e168825683b3 0x75619681d50651 0x8c41a081cf067d 0xd940e7836285a3) (w 0x5be0b7823e8683 0xa2a111c2230345 0x3540db41df83be 0x940a443638412)) (q (w 0xc74046832e8727 0xce61188338874b 0x3121e0c2310635 0xf1e04f80a7079a) (w 0x1b604f80a700d9 0x9204fc23105f1 0xeb40a582270762 0x29e069827102d2)))) (q (q (q (w 0x5ba1d8c097065d 0x5a41de41e583ca 0xef606a810682d3 0xe9e1088131074d) (w 0x521e6c231065d 0x534183419d833a 0x7961e6825f03ca 0x7941e6c2ab0645)) (q (w 0x8441d182e483cb 0x7960f2831a85cb 0xd6a1d1c0d9028d 0x8a21adc247045a) (w 0x6721e7c1070286 0x7dc0b7419d842e 0x78e0f1832a82df 0x2ba0a3c227028d))) (q (q (w 0xe240a180210776 0x84057421782da 0x69c031812106fe 0x860cb816d023e) (w 0xd02031c38d0781 0x89c1d140af85ce 0x93c1cf8146823f 0x5b603f812184a2)) (q (w 0x436087810d023d 0x51a08fc16b0709 0x6be128824f035e 0x952113c16b0582) (w 0x6040d24197832e 0xd6a095c12b0303 0x2aa0d2c21d071a 0x51c12740a98152))))))) (q (q (q (q (q (q (w 0x30c03a80b28157 0x7c0a54147818e 0xc6a00fc0d302e2 0xcd20a5c2310122) (w 0x3f212ac3450112 0x8c419b40fd83ea 0x5c400980fc8583 0x2241a340fd81a6)) (q (w 0x1b6036814685cf 0xc5c02a838b0611 0xcc1d7414785ea 0x68c07881548613) (w 0x6a078c12b030e 0x4240aa811502f2 0x60200dc1a30342 0x3c00d8187025e))) (q (q (w 0x9e4000828301e2 0xc7a000c0030032 0xe2c1864003811e 0xb2c19a400f811e) (w 0x1c000800f061e 0xcc123803d007e 0x32c03c82e8801f 0x6605d82650716)) (q (w 0x64187839d0669 0x14402c80a9028e 0xafc007804d00aa 0xb8413d8289055a) (w 0xbec11e82e305b2 0xbca007c14b0462 0x52c17b40198596 0xab412380008037)))) (q (q (q (w 0xfc17082bf05b2 0x611e82e30512 0x418d82cb0615 0xecc01f827b000e) (w 0xcc11e82e30512 0x600782310036 0x16c02b801905f1 0x52c00782310002)) (q (w 0x1e118833e8003 0xf02007c22d0651 0x418e4019811e 0x6e0fa828a8003) (w 0x61e080890001 0xc0a028c22d06ed 0x77416e405583ca 0x1e613081a480b3))) (q (q (w 0xbf4054c0d30371 0x24418040bb8122 0x74c0e580bb0197 0x23c1a940bb8002) (w 0x426047834c81e3 0x72c07880a301a6 0xca2051c00103a6 0x45600081cb0562)) (q (w 0xf02095c08f06a9 0xa54169412f80f2 0x5560488302828f 0x32e158822d0195) (w 0xac402841798782 0x2c41be814680a3 0x1441208261042a 0x8b4158834a80a3))))) (q (q (q (q (w 0x454097817900a2 0x456047835680a3 0x3c2097c12b039e 0x76c08440f1845a) (w 0x42609781df022a 0xc1208ac1d50001 0x2ba0a3c303039e 0x45400081798036)) (q (w 0x61e04883048303 0x61c0ed809105f9 0xcb40ed8320830f 0x408a818103be) (w 0xcf4000405180a2 0x40e982c0822b 0x40e48007076a 0x4aa08ac115040a))) (q (q (w 0x792051c1150146 0x3ea03cc0a300f2 0x4c09d8011024a 0x7641bc82ef02e2) (w 0x7c16040118392 0x1c0e9809f0616 0x16c02e801100ae 0x5340008051009a)) (q (w 0x2ec0aa400780f2 0x14403c805b000e 0x1e402d80cb00b2 0x474076400780a2) (w 0x5c400980fd01f2 0x4bc168401181a6 0x792009c0070002 0x79200fc01301e2)))) (q (q (q (w 0x4009801f0212 0x440a34013800e 0x460e48257015e 0x7540ef81870781) (w 0x144009805b0022 0x60a68001000e 0xb72003c08903c9 0x4615880010112)) (q (w 0x4e1ab81cf06a9 0x400380110301 0x73400e806c8003 0x1e019803700a6) (w 0x41a008c063063d 0xe241318021042e 0xcea00ec3870412 0x411882ff0122))) (q (q (w 0x44060801c803f 0x4617b800f003e 0xd7a00ec0e1058d 0x2241a4801d0036) (w 0x7600082310676 0x74c1ba80a906bd 0x76000801d039e 0x954047808b0665)) (q (w 0x7e11880e1058e 0xcda010c01b0699 0x7c010808f014e 0x4400e803b0462) (w 0x4bc053401f801e 0xec00f8013015e 0x3c008801d0562 0x7e15683088027)))))) (q (q (q (q (q (w 0xc72010c02f075d 0x7c01083150112 0xb641568001048e 0x6c1b2401f847a) (w 0xcdc05683108043 0x1a4003c0070036 0xab4144829d010e 0xcc158802105b2)) (q (w 0x7411e82e3003e 0xbc1098006805f 0xab41718289053a 0x7c010823d05b2) (w 0xcda003c01d0562 0x80a010c16905ce 0x8400b804f0036 0xa2400e801f000e))) (q (q (w 0x3c118823d05c6 0xac40bc80110026 0xc9a003c32b001e 0x65c1e740018002) (w 0x3c00083630482 0x5b415b4001800e 0x46178820a800f 0x4e07281e90389)) (q (w 0x93c02580470085 0x414154813e8037 0xeb4087401d8206 0x7e121801d026e) (w 0x90c0a2801b02b9 0x50c00f401b8352 0xaac010c36f003f 0xbe0d4805f034e)))) (q (q (q (w 0xde09f82250791 0xdc09b8127021d 0x90c1258103020a 0x6a402f81a7005e) (w 0x71c07b8318805f 0x7240e7820f06d6 0xb6c149823d0442 0x26c06382970532)) (q (w 0xdb4094824f021e 0xdb403b824b03fa 0xa9c1664037826e 0xbb401b813f0087) (w 0x4141558001069e 0x10a01bc2430206 0x40c082813f003a 0x12c0ae401d8486))) (q (q (w 0xbc01b8367028a 0x6a4026806100be 0x8bc0174037834e 0x69c02f801f006e) (w 0x41a8402f8352 0x1140bb4037869e 0x10e12181430292 0x76c08b80b104b1)) (q (w 0x26c021835d06da 0xdc09e8243049e 0x134017801d00ca 0xaac00d81a9034e) (w 0x8940f9810e8037 0xdbc12581a7047e 0x6a4121801b0086 0x96200dc2ab005e))))) (q (q (q (q (w 0xce200ec0670192 0xce200ec01d072e 0x49c010801d0122 0x6a4121824f021e) (w 0x4dc09c801f005e 0x6e15581a70036 0xc9400ec0010799 0x5040b08392803f)) (q (w 0xbe11683728043 0x70200dc18f0035 0xae201bc21901ce 0x8c1ca40438326) (w 0x10e05880428047 0xcb4022c2b10661 0x802023c2110456 0x54c01f404b825a))) (q (q (w 0x13e0da8328807f 0xcba028c2390635 0xe3c08840578132 0xa3a02cc1b50366) (w 0x26417b405d84be 0x504114405f865e 0x196117832280c3 0xf2c07a80710741)) (q (w 0xa4c17082a30262 0x8ac198406785be 0xc94036c01d00d3 0x186120806080e3) (w 0xf3a03cc1e10651 0x52c02f4087848a 0x8ec191405f85ee 0x23e11983288117)))) (q (q (q (w 0x86c089822b00dd 0xa4c10f810b03c2 0xe9c108817505be 0x6b40e4820f05ca) (w 0xcb4098805f00b6 0x2460f9832e80df 0x5fc152406f80de 0xb141c181bd0662)) (q (w 0xb3c0ba809b0172 0x88c1d480c7018a 0x17c098805b0796 0xa7c0c6409f8652) (w 0x6c2051c0b90166 0x26c1c1833102fe 0x68c0ba80a30186 0xb1415f81bd0522))) (q (q (w 0x4c402d82cf05aa 0x932051c32900be 0x7fc198805d04ee 0x1d403980a3043e) (w 0x4c410e805b013e 0x29e195832900be 0x68c0ba802d0549 0xafc0de804b0522)) (q (w 0xa6c14682c50526 0xb605382950532 0x86c08081130416 0x7cc0f383290656) (w 0x17c02d8131043a 0xcba025c20f0392 0x44c105822d005a 0x4c410e805b0202)))))))) (q (q (q (q (q (q (q (w 0x6ec0eb81ad00be 0x5415f83be805b 0x7fc05383310536 0x4c402f805b03fa) (w 0x28a053c1d7035a 0xb1404f81bf00ea 0x87c16b82cf053a 0x75c0d68131014e)) (q (w 0x6ec10e802d0436 0x62415a8324813f 0x33c0d18323030a 0x74416482a3057e) (w 0x16c016809f01be 0x6ec09880ef00be 0x6cc15e820c805b 0x28e046831c813f))) (q (q (w 0x972053c1fd036d 0x83c12d82750482 0xa92054c0b1030a 0x1e2056c391016a) (w 0x46410d8067019e 0x97419180ad0226 0x61410e824100c2 0xa8c02d83a702ea)) (q (w 0x1cc03a80b105c2 0xa4c10f810b0796 0x4c40ed823d05be 0x74192805f05ca) (w 0xca403781b280cf 0xcc413a81ff04b6 0x2a410f81fd00ce 0x4c40cf821d0162)))) (q (q (q (w 0xa4c02d83a7030a 0x30402f823d05be 0xe42033c32f03b6 0x2840bf82490702) (w 0xa4c0ba805b022e 0x38c039807505be 0x17c11e82e3053a 0xf4018804080df)) (q (w 0x2040448017063a 0x3fc140809d0636 0xc8a018c09b00be 0x29c0308329019e) (w 0x464079821f019a 0xc8a01ec1310236 0xf4018817b00c2 0x1bc198801d064a))) (q (q (w 0xa8c14980e300e6 0xb7c0ba829d0512 0xe9c17282e305c2 0x4c40ed8117047a) (w 0xcaa018c05f00b6 0x12c01980e9050a 0x97c00a80bd063a 0x3bc0a6818b0626)) (q (w 0x13a01ec18500be 0xb6107804b005a 0x28a025c2370651 0xe6408080d7005a) (w 0x87412f801500c2 0xf4192818501de 0x561958031065e 0x9041c781590451))))) (q (q (q (q (w 0xc9400a81e7038a 0x56018832f007a 0xb0c14e81830705 0x16c09880150346) (w 0x56018832f00be 0x294016c0930635 0xcbc02f82c3053a 0xf600a83310062)) (q (w 0xc419780850145 0x17c0528295051a 0xaea027c0150662 0x13c192839b0052) (w 0xcbc0528297050e 0x4c40d181850062 0xf4148817d0646 0x54198805f00b6))) (q (q (w 0x56018832f005a 0x5040e182530541 0x19a014c32b03ce 0xca2018c015011a) (w 0x71406e827f013e 0xee419881e702fa 0xc7405c83130336 0x87401483230062)) (q (w 0xcac058805f00b6 0xcac183801500ce 0xa600a806701de 0xc619882350059) (w 0x54058806700ba 0x5601481bb043a 0xec2014c22b065d 0x7cc04f403d803a)))) (q (q (q (w 0x23c198404f8652 0x414081808680bb 0x27c034809080cf 0xc9202ec21d00ba) (w 0x5418f8061007a 0xd0c191403d80ba 0x5418f8097007a 0xc840b1800e802b)) (q (w 0xcbc00e8325002a 0x8f201ec32f00ca 0xf4034405d86d2 0xa2c045403d865e) (w 0x54190832903e2 0xf3200ac239007a 0x54016406f8516 0x7c40374015807a))) (q (q (w 0x1be1198330807b 0x3ac083815f055d 0xec0ca81910072 0x13a01cc01b00be) (w 0x89a027c21d00de 0x9b4003811f00fe 0x7cc02c400782d6 0x87400a832702d6)) (q (w 0x6ac024812080b3 0x16415b810d004a 0xec10e80ef000e 0x5ac027826d00be) (w 0x2aa003c015064e 0x142008c2510022 0xca415b801100fe 0x5ac0038321007a)))))) (q (q (q (q (q (w 0xc9c027826d043a 0x24c18d808b002a 0x2040308026800f 0x7419282b30136) (w 0xc2c02f80530076 0x96003832f039e 0xef401c8133034d 0xedc008801b01a6)) (q (w 0x204044802702c2 0xf602181168073 0x1dc17580390136 0x8740dd81cf004a) (w 0x741928015064e 0x14c003832f0076 0xf2012c30b00be 0xc9c009832103b6))) (q (q (w 0xcbc00e8325002a 0xc2c02f8053000e 0x6bc01b83bc8027 0x5841db80110036) (w 0x4c04d8081004e 0x17c01d80250656 0xc9400a8327043a 0xc003832f003a)) (q (w 0x9f41e380c28007 0x1400580430056 0xa240448041063a 0x11c02e82e3053a) (w 0xc940b1832103b6 0x14c003832f003a 0x9c0078015064e 0xcbc01d8081002e)))) (q (q (q (w 0x9c418f805f000e 0xc2c00a83270006 0xcac0e7803c800b 0x14c002809b0026) (w 0xc138831f00be 0x54193801d064a 0xe1858007065e 0x1619180070685)) (q (w 0x1c197800300d1 0xc9c01180048007 0xcbc0388003002a 0x1c19783c1000e) (w 0x160b3815a8007 0xcba003c04b0645 0x64c002400b80d2 0x4611a8330800b))) (q (q (w 0xcb2009c26b02dd 0x7b40d940158006 0xe001832d040a 0x74192806100c9) (w 0x760f180148037 0x53a011c14b00ad 0x7dc0a7402583d6 0xae155835c804f)) (q (w 0x7201bc09300a1 0x4340d5401d8376 0xee155834e8073 0xaa01ec23906e1) (w 0xae0b98269078a 0x7ec0f9803706c1 0x1fc18d402b8056 0x10603e8054806f))))) (q (q (q (q (w 0xeaa010c07d0041 0x9e1948015004e 0xb32021c0630761 0xb419740478002) (w 0xb40174047808e 0x55a017c04706e2 0x5c0d3804d030a 0x38415b810d0072)) (q (w 0xd5404a83c303f2 0x5ac00e826d047e 0x3bc01d835906a2 0x11e0cc82f48077) (w 0xd4023803302ad 0x10201ac18501c2 0x1340c2803502a2 0x43401c8017034e))) (q (q (w 0x26411f81f9056e 0xdec077826d02d6 0x10c01d802f007a 0xbc11883cd0106) (w 0x4040758004802f 0x9406d80d90282 0x940054005803a 0xe00a80270006)) (q (w 0xcc400a80250051 0x540f7801504e6 0xc00280288017 0x8401b4005802a) (w 0xe5409a80490046 0x14198826f0242 0x2c06d80d902c2 0xe92001c0150006)))) (q (q (q (w 0xc840378001002e 0xca4001832501a2 0x7bc00a400581aa 0x4009832e8017) (w 0x5406c808f0662 0x60028003064a 0x540f582730061 0xc94036832f0002)) (q (w 0x3bc01540018006 0x7ac15e80d70007 0xc8c117832f002a 0xc06d40058002) (w 0xc8c117832f000a 0x7e41e440018002 0x59400a808f0662 0xc94003800f065e))) (q (q (w 0x3409183208007 0x24035807b05d6 0x540fc800700be 0xfa002c00f065e) (w 0x234190831d0066 0x17c001826702de 0x741958015000e 0x16c002800f065e)) (q (w 0x3c1978097063e 0x602f8001064e 0x40f582730021 0x112001c02d002a) (w 0x4001832f0456 0x6c1984001802a 0xa84045802c8007 0xc197826b03f2))))))) (q (w 0x2da001c331002a 0x19c083819d017e 0xc8c046826b040e 0xc00f82ab065e) (w 0xcba001c331002a 0xe00180970032 0x23c00580010369 0x6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872449 : (runProg 5 (evenMask 217) (s1872449,get4 s1872449 0) p1872449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h20 h44 h58 h64 h81 h92 h110 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1872449 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2765,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3339,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1889 101),Z3932,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2344⟩,⟨⟨Z501,(R Z2883 u64 64),Z501,Z501⟩,⟨Z1504,Z3654,Z1504,Z1504⟩,⟨(R u101 Z1987 101),(R u81 Z3994 81),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R u127 (R u121 Z3132 121) 127),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1606,Z3763,Z1606,Z1606⟩,⟨(R u121 Z2093 121),Z4046,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z813,(R u127 Z3292 127),Z813,Z813⟩,⟨Z1773,Z3863,Z1773,Z1773⟩,⟨Z2250,Z4106,Z2250,Z2250⟩,(R u84 Z2677 84)⟩⟩,⟨⟨⟨Z141,Z2796,Z141,Z141⟩,⟨(R u92 (R u84 Z1422 84) 92),Z3439,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u37 Z1907 37),Z3940,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2387⟩,⟨⟨Z512,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z512,Z512⟩,⟨Z1539,Z3666,Z1539,Z1539⟩,⟨Z2011,(R u81 Z4002 81),Z2011,Z2011⟩,(R Z2484 u110 110)⟩,⟨⟨Z709,Z3178,Z709,Z709⟩,⟨Z1635,Z3791,Z1635,Z1635⟩,⟨(R (R Z2166 u110 110) u122 122),Z4056,(R (R Z2166 u110 110) u122 122),(R (R Z2166 u110 110) u122 122)⟩,Z2647⟩,⟨⟨Z954,(R u127 Z3296 127),Z954,Z954⟩,⟨(R (R Z1813 u67 67) u97 97),Z3896,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2260,Z4116,Z2260,Z2260⟩,(R u84 Z2683 84)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2812,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z3578,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u101 Z1937 101),Z3949,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2413⟩,⟨⟨Z520,(R u58 (R u57 Z2950 57) 58),Z520,Z520⟩,⟨Z1553,Z3724,Z1553,Z1553⟩,⟨Z2028,(R u81 Z4014 81),Z2028,Z2028⟩,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z784,(R (R Z3210 u110 110) u122 122),Z784,Z784⟩,⟨Z1749,Z3829,Z1749,Z1749⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z4069,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,Z2653⟩,⟨⟨Z1182,Z3306,Z1182,Z1182⟩,⟨Z1825,Z3911,Z1825,Z1825⟩,⟨Z2264,Z4125,Z2264,Z2264⟩,Z2687⟩⟩,⟨⟨⟨Z460,(R u127 Z2849 127),Z460,Z460⟩,⟨(R u92 (R u84 Z1440 84) 92),Z3617,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u37 Z1969 37),Z3969,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u127 Z2418 127)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u58 (R u57 Z2955 57) 58),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1559,Z3756,Z1559,Z1559⟩,⟨Z2055,Z4039,Z2055,Z2055⟩,(R (R Z2593 u82 82) u122 122)⟩,⟨⟨Z795,(R u127 (R Z3260 u123 123) 127),Z795,Z795⟩,⟨(R (R Z1761 u66 66) u97 97),Z3858,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2198,Z4076,Z2198,Z2198⟩,Z2661⟩,⟨⟨(R u84 Z1225 84),Z3321,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1868,Z3923,Z1868,Z1868⟩,⟨Z2333,Z4144,Z2333,Z2333⟩,(R u84 Z2691 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2778 u53 53),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z3352,Z1341,Z1341⟩,⟨(R u101 Z1891 101),Z3933,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2354⟩,⟨⟨Z504,(R Z2884 u64 64),Z504,Z504⟩,⟨Z1511,Z3658,Z1511,Z1511⟩,⟨(R u101 Z1996 101),(R u81 Z3996 81),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u121 Z3137 121),(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3764,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2096 121),Z4048,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R (R Z2642 u83 83) u113 113) u123 123)⟩,⟨⟨Z816,(R u127 Z3293 127),Z816,Z816⟩,⟨Z1785,Z3864,Z1785,Z1785⟩,⟨Z2251,Z4107,Z2251,Z2251⟩,Z2678⟩⟩,⟨⟨⟨Z156,(R (R Z2802 u86 86) u117 117),Z156,Z156⟩,⟨(R u92 (R u84 Z1425 84) 92),Z3524,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u37 Z1913 37),(R u81 Z3942 81),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2389⟩,⟨⟨Z515,(R u58 (R u57 Z2947 57) 58),Z515,Z515⟩,⟨Z1542,Z3668,Z1542,Z1542⟩,⟨Z2022,(R u81 Z4004 81),Z2022,Z2022⟩,(R Z2487 u110 110)⟩,⟨⟨Z751,(R (R Z3205 u110 110) u122 122),Z751,Z751⟩,⟨Z1656,Z3816,Z1656,Z1656⟩,⟨(R (R Z2169 u110 110) u122 122),Z4057,(R (R Z2169 u110 110) u122 122),(R (R Z2169 u110 110) u122 122)⟩,Z2649⟩,⟨⟨(R u84 (R (R Z1038 u82 82) u83 83) 84),Z3301,(R u84 (R (R Z1038 u82 82) u83 83) 84),(R u84 (R (R Z1038 u82 82) u83 83) 84)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u81 Z3899 81),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2261,Z4117,Z2261,Z2261⟩,Z2684⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2813,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z3579,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z1958,(R u81 Z3962 81),Z1958,Z1958⟩,(R u127 Z2414 127)⟩,⟨⟨Z522,(R u58 (R u57 Z2951 57) 58),Z522,Z522⟩,⟨Z1554,Z3746,Z1554,Z1554⟩,⟨Z2046,Z4034,Z2046,Z2046⟩,(R (R (R Z2589 u82 82) u113 113) u122 122)⟩,⟨⟨Z789,(R u127 Z3239 127),Z789,Z789⟩,⟨Z1752,Z3830,Z1752,Z1752⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z4071,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,Z2655⟩,⟨⟨Z1191,Z3307,Z1191,Z1191⟩,⟨(R Z1839 u44 44),Z3918,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2266,Z4130,Z2266,Z2266⟩,(R u84 Z2688 84)⟩⟩,⟨⟨⟨Z463,(R (R Z2855 u87 87) u117 117),Z463,Z463⟩,⟨Z1500,Z3618,Z1500,Z1500⟩,⟨(R u37 Z1972 37),(R u81 Z3984 81),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u127 Z2427 127)⟩,⟨⟨Z565,(R u58 (R u57 Z2956 57) 58),Z565,Z565⟩,⟨(R u127 Z1589 127),Z3760,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2056,Z4041,Z2056,Z2056⟩,Z2594⟩,⟨⟨Z796,(R u127 (R Z3262 u123 123) 127),Z796,Z796⟩,⟨(R (R Z1762 u66 66) u97 97),Z3860,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2217 u123 123),Z4077,(R Z2217 u123 123),(R Z2217 u123 123)⟩,Z2664⟩,⟨⟨(R u84 Z1227 84),Z3322,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1869,Z3925,Z1869,Z1869⟩,⟨Z2340,Z4145,Z2340,Z2340⟩,(R u84 Z2693 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z2790,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3432,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u101 Z1895 101),Z3936,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2382⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2897,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1513,Z3663,Z1513,Z1513⟩,⟨(R u101 Z1997 101),(R u81 Z3998 81),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z698,(R u127 (R u121 Z3143 121) 127),Z698,Z698⟩,⟨(R (R Z1631 u28 28) u64 64),Z3784,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2102 121),Z4050,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R (R Z2644 u83 83) u113 113) u123 123)⟩,⟨⟨Z823,(R u127 Z3294 127),Z823,Z823⟩,⟨Z1799,Z3868,Z1799,Z1799⟩,⟨Z2252,Z4110,Z2252,Z2252⟩,Z2681⟩⟩,⟨⟨⟨Z159,(R (R Z2803 u86 86) u117 117),Z159,Z159⟩,⟨(R u92 (R u84 Z1429 84) 92),Z3572,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u101 Z1932 101),Z3944,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z2408 u63 63)⟩,⟨⟨Z518,(R u58 (R u57 Z2948 57) 58),Z518,Z518⟩,⟨Z1545,Z3716,Z1545,Z1545⟩,⟨Z2025,(R u81 Z4010 81),Z2025,Z2025⟩,Z2541⟩,⟨⟨Z777,(R Z3206 u122 122),Z777,Z777⟩,⟨Z1712,Z3823,Z1712,Z1712⟩,⟨Z2170,Z4067,Z2170,Z2170⟩,Z2650⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3302,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3907,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2262,Z4120,Z2262,Z2262⟩,Z2685⟩⟩,⟨⟨⟨Z404,(R u127 Z2837 127),Z404,Z404⟩,⟨(R u92 (R u84 Z1437 84) 92),Z3614,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u37 Z1959 37),Z3964,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2415⟩,⟨⟨Z531,(R u58 (R u57 Z2953 57) 58),Z531,Z531⟩,⟨Z1556,Z3752,Z1556,Z1556⟩,⟨Z2051,Z4035,Z2051,Z2051⟩,(R (R (R Z2591 u82 82) u113 113) u122 122)⟩,⟨⟨Z790,(R u127 (R Z3258 u123 123) 127),Z790,Z790⟩,⟨Z1755,Z3831,Z1755,Z1755⟩,⟨(R (R Z2195 u44 44) u59 59),Z4072,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z2658⟩,⟨⟨Z1197,Z3316,Z1197,Z1197⟩,⟨(R Z1843 u44 44),Z3919,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u37 Z2278 37),Z4137,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u84 Z2689 84)⟩⟩,⟨⟨⟨Z470,Z2859,Z470,Z470⟩,⟨Z1501,Z3619,Z1501,Z1501⟩,⟨(R u101 Z1985 101),(R u81 Z3986 81),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u127 Z2428 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u127 Z1598 127),Z3761,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2057,Z4042,Z2057,Z2057⟩,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z797,(R u127 (R Z3263 u123 123) 127),Z797,Z797⟩,⟨Z1765,Z3861,Z1765,Z1765⟩,⟨(R Z2219 u123 123),Z4103,(R Z2219 u123 123),(R Z2219 u123 123)⟩,Z2674⟩,⟨⟨Z1288,Z3325,Z1288,Z1288⟩,⟨Z1870,Z3928,Z1870,Z1870⟩,⟨Z2341,Z4150,Z2341,Z2341⟩,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z2793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3434,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3937,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2383⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u121 Z2940 121),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1514,Z3665,Z1514,Z1514⟩,⟨(R u101 Z1998 101),(R u81 Z4000 81),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2482 u110 110)⟩,⟨⟨Z700,Z3158,Z700,Z700⟩,⟨(R (R Z1632 u28 28) u64 64),Z3789,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2164 u110 110) u122 122),Z4053,(R (R Z2164 u110 110) u122 122),(R (R Z2164 u110 110) u122 122)⟩,(R (R Z2645 u83 83) u123 123)⟩,⟨⟨Z824,(R u127 Z3295 127),Z824,Z824⟩,⟨Z1808,Z3881,Z1808,Z1808⟩,⟨Z2255,Z4114,Z2255,Z2255⟩,(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2806,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z3577,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u101 Z1934 101),Z3946,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2409⟩,⟨⟨Z519,(R u58 (R u57 Z2949 57) 58),Z519,Z519⟩,⟨(R (R Z1547 u86 86) u93 93),Z3722,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨Z2026,(R u81 Z4012 81),Z2026,Z2026⟩,Z2579⟩,⟨⟨Z783,(R (R Z3207 u110 110) u122 122),Z783,Z783⟩,⟨Z1726,Z3826,Z1726,Z1726⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z4068,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,Z2652⟩,⟨⟨(R u21 Z1080 21),Z3304,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1818,Z3910,Z1818,Z1818⟩,⟨Z2263,Z4121,Z2263,Z2263⟩,(R u84 Z2686 84)⟩⟩,⟨⟨⟨Z459,(R u127 Z2840 127),Z459,Z459⟩,⟨(R u92 (R u84 Z1438 84) 92),Z3616,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u37 Z1960 37),Z3966,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u127 Z2416 127)⟩,⟨⟨Z532,(R u58 (R u57 Z2954 57) 58),Z532,Z532⟩,⟨Z1558,Z3755,Z1558,Z1558⟩,⟨Z2054,Z4038,Z2054,Z2054⟩,(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨Z793,(R u127 (R Z3259 u123 123) 127),Z793,Z793⟩,⟨(R (R Z1760 u66 66) u97 97),Z3832,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2196 u41 41) u59 59),Z4075,(R (R Z2196 u41 41) u59 59),(R (R Z2196 u41 41) u59 59)⟩,Z2659⟩,⟨⟨Z1202,Z3319,Z1202,Z1202⟩,⟨Z1845,(R u81 Z3921 81),Z1845,Z1845⟩,⟨(R Z2325 u110 110),Z4141,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z2690⟩⟩,⟨⟨⟨Z498,(R Z2880 u64 64),Z498,Z498⟩,⟨Z1503,Z3620,Z1503,Z1503⟩,⟨(R u101 Z1986 101),(R u81 Z3988 81),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2435⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z3099 u122 122) u123 123),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3762,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2060,Z4043,Z2060,Z2060⟩,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z812,(R u127 Z3291 127),Z812,Z812⟩,⟨Z1771,Z3862,Z1771,Z1771⟩,⟨(R Z2220 u123 123),Z4105,(R Z2220 u123 123),(R Z2220 u123 123)⟩,Z2676⟩,⟨⟨(R u92 Z1326 92),Z3337,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3931,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,Z2343,Z2764⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872449 ok1872449)
