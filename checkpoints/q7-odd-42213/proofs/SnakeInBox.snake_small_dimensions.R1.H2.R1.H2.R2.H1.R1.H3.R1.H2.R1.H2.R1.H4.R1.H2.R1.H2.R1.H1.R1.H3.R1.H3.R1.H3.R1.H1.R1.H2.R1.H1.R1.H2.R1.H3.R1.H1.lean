import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 16643981419) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15369609413) (lf 132507057823917)) (node (node (lf 112711552868493) (lf 105562780467216) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446929) (lf 14027448519) (lf 1007667)) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 14967070875) (lf 14020088513050675216444)) (node (node (lf 35736342749209) (lf 136351656640566) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 9003074083391570215076) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 8486466157489704943750) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 100065759117336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 14027448465) (lf 2007157)) (node (node (lf 88520954912905) (lf 1925283) (lf 88520954912905) (lf 88520954912905)) (lf 4228358203) (lf 121510666272924) (lf 14093884496544902529086)) (node (node (lf 106113677893785) (lf 14362894422) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 1071984270166769830) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 1794253) (lf 9372026984762365821102)) (node (node (lf 29139004465171) (lf 11275567132) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 6241804357) (lf 16443547829)) (node (node (lf 120409073885339) (lf 15302197348) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977629) (lf 122610245099679) (lf 141304359002305)) (node (node (lf 55528894275589) (lf 14362083414) (lf 55528894275589) (lf 55528894275589)) (lf 96716463925156082222497824) (lf 136904835915945) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 14027432077) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 100066161770526) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 122060220711062) (lf 17181909224)) (node (node (lf 8117414157133615890572) (lf 12080472116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 8634112179769926238370) (lf 3252619)) (node (node (lf 56628540203047) (lf 17046683744) (lf 56628540203047) (lf 56628540203047)) (lf 1153027620231151792) (lf 1007723) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 17046683755) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1026932878448541828) (lf 139104127590605)) (node (node (lf 25840603766799) (lf 126453501706256) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 16040845519) (lf 111830139851395718072385586)) (node (node (lf 118208171532423) (lf 12886237248) (lf 118208171532423) (lf 118208171532423)) (lf 104465886920854) (lf 68725987057755) (lf 139105067180221)) (node (node (lf 35736342732825) (lf 13087801408) (lf 35736342732825) (lf 35736342732825)) (lf 35738356146207) (lf 108203214782563847118798918) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 15638077639) (lf 140203907735783)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 132505178579089) (lf 8121131061)) (node (node (lf 84122707067016) (lf 16644333688) (lf 84122707067016) (lf 84122707067016)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 141304358887647)) (node (node (lf 864779649745617040) (lf 15302418532) (lf 864779649745617040) (lf 864779649745617040)) (lf 140200551866551) (lf 66527500755045) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 1925327) (lf 62129856716849)) (node (node (lf 3556941829) (lf 10469769244) (lf 3556941829) (lf 3556941829)) (lf 33538661834789) (lf 565269) (lf 8523800679)) (node (node (lf 1286173) (lf 16107503728) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 1004422578034032798) (lf 141304224751857)) (node (node (lf 95119098552453) (lf 15772336214) (lf 95119098552453) (lf 95119098552453)) (lf 11806208975238511067168) (lf 132506789388457) (lf 3326265))) (node (node (node (lf 11342520453) (lf 3383707) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (lf 9002857884217955877012) (lf 712729) (lf 8389615675)) (node (node (lf 86441664369572614550798358) (lf 138550545711156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 1597507) (lf 2056427) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 1044931881915941000) (lf 139654083887216) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15503843527) (lf 9298240007368015970476)) (node (node (lf 113810124972175) (lf 138548129792016) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 62128917192783) (lf 2007219)) (node (node (lf 7895918115861830975622) (lf 14362001443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136309) (lf 6510321693) (lf 9445872513900345131196)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 127557309087940) (lf 140203907735727)) (node (node (lf 10134659219) (lf 10201423896) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 712787) (lf 958565)) (node (node (lf 17044376608787) (lf 17046986878) (lf 17044376608787) (lf 17044376608787)) (lf 9224227824150620029082) (lf 69825498701903) (lf 140203773386943)) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (lf 7084410014100092207262) (lf 1621361844068098148) (lf 3227955))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 1679437) (lf 13577312605488510795824)) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (lf 93091568025198314593337380) (lf 6376054867) (lf 7986667575)) (node (node (lf 121506840682651) (lf 100067638165556) (lf 121506840682651) (lf 121506840682651)) (lf 95509714816837451367415836) (lf 6510338141) (lf 1157564759124410608)) (node (node (lf 125905424130181) (lf 139652339056726) (lf 125905424130181) (lf 125905424130181)) (lf 106115691323553) (lf 16712081641) (lf 3375425))) (node (node (node (lf 11342651529) (lf 3506559) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 5436465223) (lf 1007733)) (node (node (lf 87421443301523) (lf 15771877406) (lf 87421443301523) (lf 87421443301523)) (lf 93694038668630720082395158) (lf 991257) (lf 16980599003)) (node (node (lf 88521357582479) (lf 13087719478) (lf 88521357582479) (lf 88521357582479)) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3547567)) (node (node (lf 127005875314855) (lf 15435915366) (lf 127005875314855) (lf 127005875314855)) (lf 811075) (lf 62129722662957) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 127008023109831) (lf 62129856897103)) (node (node (lf 82209907429036952849072140) (lf 10200834072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751733905) (lf 53331750395921) (lf 1859795)) (node (node (lf 2214797333) (lf 15301640227) (lf 2214797333) (lf 2214797333)) (lf 66524816023605) (lf 8389369885) (lf 9445872510601273245884)) (node (node (lf 88521357631633) (lf 136352327729216) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405495) (lf 131407143297191) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 127557309071496) (lf 140203773255855)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 14430134419) (lf 16712114405)) (node (node (lf 87421711769747) (lf 1376323) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311931) (lf 69825364418639) (lf 1153061708313116862)) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (lf 35738356260913) (lf 136905372803303) (lf 3473717))) (node (node (node (lf 9731907719) (lf 3375485) (lf 9731907719) (lf 9731907719)) (lf 4228243471) (lf 7315628109) (lf 132507192074417)) (node (node (lf 1237015) (lf 10603487262) (lf 1237015) (lf 1237015)) (lf 93091568025198314593222676) (lf 122609976533143) (lf 140754200461544)) (node (node (lf 6936696433977169445004) (lf 117659824472116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 6510223393) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 1925216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728433) (lf 1925227) (lf 3506497))) (node (node (node (lf 42333143965709) (lf 9663963152) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622097) (lf 7449731143) (lf 974931)) (node (node (lf 100615985504407) (lf 139648580960286) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730989123407757334) (lf 6376104027) (lf 16846119099)) (node (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 9003074085041039229124) (lf 3326221)) (node (node (lf 127005875298439) (lf 138553901154406) (lf 127005875298439) (lf 127005875298439)) (lf 1859779) (lf 68726792429613) (lf 3227993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824393) (lf 16644923512) (lf 97318121824393) (lf 97318121824393)) (lf 13758931077) (lf 139104396091597)) (node (node (lf 112711552835717) (lf 13087408144) (lf 112711552835717) (lf 112711552835717)) (lf 11216124826914795126800) (lf 14966989007) (lf 811091)) (node (node (lf 100615985488019) (lf 12214255651) (lf 100615985488019) (lf 100615985488019)) (lf 104465887019174) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (node (lf 35736342749201) (lf 138550679928886) (lf 35736342749201) (lf 35736342749201)) (lf 35738356211759) (lf 9003074085041038983332) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 14027382981) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 105563317338136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 132505178595473) (lf 8389599349)) (node (node (lf 720660063086346376) (lf 16107044899) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124083) (lf 138553297944732) (lf 14093884496544902398014)) (node (node (lf 106113677861009) (lf 786499) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 1071983720075411622) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3473779) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 3556941843) (lf 98966515908636) (lf 3556941843) (lf 3556941843)) (lf 33538930286643) (lf 5570600981) (lf 8523817079)) (node (node (lf 120409073901723) (lf 15436415078) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311925) (lf 140202699579599) (lf 141304358969585)) (node (node (lf 10773132750418740527108) (lf 125358687682646) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 11806208975238779568176) (lf 15638257833) (lf 3424567))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 14832738501) (lf 141303419117745)) (node (node (lf 30238650327059) (lf 105563719991326) (lf 30238650327059) (lf 30238650327059)) (lf 1098981675319574692) (lf 999917328870719638) (lf 2056315)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 1876069) (lf 3260675)) (node (node (lf 56628540137479) (lf 126459138850916) (lf 56628540137479) (lf 56628540137479)) (lf 1153027620231151776) (lf 1941739) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 17047576702) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 139104127590573)) (node (node (lf 43432789811215) (lf 15771762704) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 16040714383) (lf 2056437)) (node (node (lf 118209782210711) (lf 1597475) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 8389369947) (lf 141304224653501)) (node (node (lf 35736342732817) (lf 117660629778496) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956079) (lf 108203214782563847118798886) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 14027382921) (lf 132507192058063)) (node (node (lf 1543675923) (lf 10201333784) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 16174948497) (lf 8389566565)) (node (node (lf 87971199107208) (lf 16912449571) (lf 87971199107208) (lf 87971199107208)) (lf 12819341499) (lf 53332690034719) (lf 141304358887615)) (node (node (lf 1335331) (lf 15436636262) (lf 1335331) (lf 1335331)) (lf 105015642808479) (lf 66528037642343) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 1794243) (lf 62129722499121)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 33538930286613) (lf 6241689621) (lf 8523800663)) (node (node (lf 85837127663781805736280084) (lf 16644374648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33538661785629) (lf 1144036915530088606) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 131955757547606) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 16712016101) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 14832738445) (lf 9445818464106941382832)) (node (node (lf 47832446984199) (lf 10603986974) (lf 47832446984199) (lf 47832446984199)) (lf 1098981675319459988) (lf 8120885273) (lf 8523833435)) (node (node (lf 86441664369572614550798350) (lf 139650057355316) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 103915996946589) (lf 107598678076773038304280612) (lf 3416479)) (node (node (lf 96218610196615) (lf 136354743648356) (lf 96218610196615) (lf 96218610196615)) (lf 565315) (lf 1941613) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 385069) (lf 138555109113976) (lf 385069) (lf 385069)) (lf 15503909063) (lf 9298226494919463764140)) (node (node (lf 927828394321764486) (lf 139647641436176) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030833321) (lf 53331750412305) (lf 2056419)) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 68725987057741) (lf 9445872513900345000124)) (node (node (lf 53330676293657) (lf 12885778496) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672815) (lf 108203214782563297027211302) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020201997) (lf 114362498449544) (lf 132507191861423)) (node (node (lf 10403094675) (lf 15771828248) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 745555) (lf 7852564533)) (node (node (lf 32437673631771) (lf 12080971828) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 53332689936415) (lf 1153061709118554334)) (node (node (lf 811043) (lf 16107724912) (lf 811043) (lf 811043)) (lf 9371810785588751483038) (lf 132506789404901) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 5436448837) (lf 13577312605488242360368)) (node (node (lf 99516339658901) (lf 136349911810076) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337364) (lf 122609976631495) (lf 2039929)) (node (node (lf 121506840682645) (lf 105565196386356) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187765) (lf 53332690051153) (lf 1157564759124345024)) (node (node (lf 99517413499013) (lf 15301640288) (lf 99517413499013) (lf 99517413499013)) (lf 141300197744817) (lf 136905372803241) (lf 3408193))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 6376005711) (lf 958563)) (node (node (lf 100615582834835) (lf 131951999451166) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407855654) (lf 8120967193) (lf 16980598971)) (node (node (lf 122606352326807) (lf 117659958689846) (lf 122606352326807) (lf 122606352326807)) (lf 7084401006900703232156) (lf 128108474179749) (lf 3383707)) (node (node (lf 127004935774343) (lf 15772467302) (lf 127004935774343) (lf 127004935774343)) (lf 1614019) (lf 68727060930637) (lf 3424597)))) (node (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (lf 1925293) (lf 118211393151111) (lf 62129856897071)) (node (node (lf 82209907429036952849072136) (lf 10939990040) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607913) (lf 62127843418129) (lf 1859763)) (node (node (lf 84626873552489231146975240) (lf 15302156388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11511308769138242404376) (lf 139103053766813) (lf 2089087)) (node (node (lf 88521357598865) (lf 138551351017536) (lf 88521357598865) (lf 88521357598865)) (lf 140200686117051) (lf 1071984270166999238) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3506545) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 12175328519692063703106) (lf 9372026984762366017742)) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 14698569875) (lf 16712114357)) (node (node (lf 120407194837147) (lf 1597608) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 69825364418591) (lf 1148555359906676926)) (node (node (lf 1859747) (lf 16913031292) (lf 1859747) (lf 1859747)) (lf 35738356228145) (lf 16175145191) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 14027432133) (lf 141303419363537)) (node (node (lf 30238247673875) (lf 10940039198) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995749) (lf 122060220809414) (lf 140754200461544)) (node (node (lf 8117288054694580748428) (lf 12080382004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021045) (lf 12986944728738600452128) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 16107044960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197728417) (lf 893035) (lf 3522881))) (node (node (node (lf 9887797121270329483268) (lf 10939924496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446959) (lf 7449862223) (lf 974899)) (node (node (lf 118208171548823) (lf 1376291) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730988573316399126) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 18144022470673) (lf 12214689846) (lf 18144022470673) (lf 18144022470673)) (lf 9298023808193998979228) (lf 9003074085041039229092) (lf 3457297)) (node (node (lf 6715398561535624495238) (lf 139653412798566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 110016824881924623630434348) (lf 3490139))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 16912449643) (lf 128104984289447) (lf 128104984289447)) (lf 15369543813) (lf 139104396091565)) (node (node (lf 918828892453732493) (lf 117657408552976) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 16040730831) (lf 811059)) (node (node (lf 118208171532435) (lf 12215148598) (lf 118208171532435) (lf 118208171532435)) (lf 104465887019158) (lf 1810525) (lf 114852565098911132447113276)) (node (node (lf 53328528793617) (lf 139650191573046) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211743) (lf 1892455) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 15637995717) (lf 69826438094895)) (node (node (lf 7674638256168252850312) (lf 10201096216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320592) (lf 16174948557) (lf 8121131109)) (node (node (lf 720660063086346376) (lf 16107462768) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341787) (lf 138553297830044) (lf 14093884496544365527102)) (node (node (lf 725166411895472272) (lf 1597536) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200686117023) (lf 1908841) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 1695939) (lf 1974385)) (node (node (lf 3556974613) (lf 105563585773596) (lf 3556974613) (lf 3556974613)) (lf 31339638579237) (lf 761925) (lf 8121147495)) (node (node (lf 981871590655615122) (lf 1376363) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221912093) (lf 122609976598687) (lf 141304358969537)) (node (node (lf 10773348923200854310916) (lf 126458199326806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11806208975238779568160) (lf 136905372803301) (lf 3473719))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (lf 11879702671) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 47832446984211) (lf 10603749406) (lf 47832446984211) (lf 47832446984211)) (lf 1098981675319574676) (lf 794711) (lf 8523849851)) (node (node (lf 34636696870935) (lf 131953475846196) (lf 34636696870935) (lf 34636696870935)) (lf 106115557073053) (lf 55531981545509) (lf 3293443)) (node (node (lf 10846928735012479320070) (lf 15301697636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1153027620231053472) (lf 1958123) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 136355548954736) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12027664488512300269574) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 8781650092566125265038) (lf 2007267)) (node (node (lf 118209782145159) (lf 1335363) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558581) (lf 6510321741) (lf 139104664527037)) (node (node (lf 53328528777233) (lf 12885688384) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956063) (lf 108202919607636519910162470) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 3288702989) (lf 15637995657) (lf 132507192058031)) (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 1080978823360118928) (lf 1024117)) (node (node (lf 87971199090824) (lf 16912769148) (lf 87971199090824) (lf 87971199090824)) (lf 12685107379) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 303139) (lf 1925187) (lf 303139) (lf 303139)) (lf 140200551833775) (lf 66528037642341) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 1925339) (lf 13577312605488510992464)) (node (node (lf 99516071190675) (lf 126454307012636) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 12544308438262308438036) (lf 8523800631)) (node (node (lf 85837127663781805736280076) (lf 16912810108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810925) (lf 1144036915530023070) (lf 141304224686273)) (node (node (lf 99517145063557) (lf 136353804124246) (lf 99517145063557) (lf 99517145063557)) (lf 106115691421873) (lf 136904835899561) (lf 3277117))) (node (node (node (lf 10268844169) (lf 3441023) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 15906480269) (lf 9445818463007429755056)) (node (node (lf 84023517438318590189256710) (lf 125354929586206) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 991329) (lf 8523833403)) (node (node (lf 86441664369572614550765582) (lf 105565330604086) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3449251)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 581699) (lf 68727060930661) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736881380318609442) (lf 139654620758136) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 14430036103) (lf 1957999)) (node (node (lf 927837191354310790) (lf 85772107743256) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 62127843434513) (lf 2056403)) (node (node (lf 1677910037) (lf 786467) (lf 1677910037) (lf 1677910037)) (lf 66524816023607) (lf 68725987057693) (lf 9445872513899808129212)) (node (node (lf 53330676293649) (lf 15772155968) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672799) (lf 131407277777095) (lf 3178789))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 127556637982856) (lf 140203773452495)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 679955) (lf 958517)) (node (node (lf 50029859676187) (lf 12215189558) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026805) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 1351843) (lf 16643981379) (lf 1351843) (lf 1351843)) (lf 9371806279240076607646) (lf 136904835916005) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 7315529805) (lf 13577312604388730732592)) (node (node (lf 99516071190661) (lf 138548935098396) (lf 99516071190661) (lf 99516071190661)) (lf 93091568007182266614972436) (lf 122609976631447) (lf 13872496543863466164280)) (node (node (lf 103914654638221) (lf 12080144436) (lf 103914654638221) (lf 103914654638221)) (lf 106115557187741) (lf 6510321745) (lf 1157564758855909568)) (node (node (lf 125906229502117) (lf 15435874400) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744801) (lf 16175145129) (lf 3440961))) (node (node (node (lf 15944059559941) (lf 83572547584016) (lf 15944059559941) (lf 15944059559941)) (lf 8781505959783715618958) (lf 7449747535) (lf 958515)) (node (node (lf 118207768879251) (lf 136350046027806) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855638) (lf 1549304248956272664) (lf 17114816731)) (node (node (lf 122608365609119) (lf 12214599734) (lf 122608365609119) (lf 122608365609119)) (lf 9298023808194401697948) (lf 130307497435301) (lf 3244301)) (node (node (lf 100617059360903) (lf 131956831289446) (lf 100617059360903) (lf 100617059360903)) (lf 1630403) (lf 68727060930605) (lf 3473749)))) (node (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 127007486173319) (lf 69826572574799)) (node (node (lf 114910844690577) (lf 11275534360) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 62128917192721) (lf 1728691)) (node (node (lf 88520954929301) (lf 15435874339) (lf 88520954929301) (lf 88520954929301)) (lf 11511308769138242387992) (lf 139103053652125) (lf 69826438225983)) (node (node (lf 106113677910169) (lf 139650862661696) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 1071984270166999206) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 1695949) (lf 9372026984762366017710)) (node (node (lf 7748434236364146507923) (lf 86871887822876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 761939) (lf 16980549861)) (node (node (lf 102814874558611) (lf 14362673238) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 69825364353055) (lf 141304359002361)) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (lf 35738222010417) (lf 132506789404841) (lf 3522869))) (node (node (node (lf 10268778631) (lf 3416479) (lf 10268778631) (lf 10268778631)) (lf 7449468943) (lf 14832771277) (lf 141303419363505)) (node (node (lf 30238650343447) (lf 11275583518) (lf 30238650343447) (lf 30238650343447)) (lf 103915996881045) (lf 122060220809366) (lf 17181909236)) (node (node (lf 8117414157133615939732) (lf 125356405981236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 6913040483) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 16643981408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197630113) (lf 909419) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 11275468816) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605713) (lf 7449731087) (lf 1007715)) (node (node (lf 100615582834823) (lf 1376419) (lf 100615582834823) (lf 100615582834823)) (lf 105015642841255) (lf 14967087323) (lf 14020088513050675347548)) (node (node (lf 35736342749213) (lf 15772074038) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 8707908163813707907236) (lf 3358995)) (node (node (lf 8486285992611741450374) (lf 16107044971) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6778626117) (lf 139104396091621) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 16913358972) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311429) (lf 132507057627309)) (node (node (lf 918828892453707908) (lf 9664462864) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 16040714439) (lf 679987)) (node (node (lf 118209782145171) (lf 12885426211) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 6510321755) (lf 14020088509751603462204)) (node (node (lf 53330676293663) (lf 12885450816) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956087) (lf 61029942616103) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 13356277897) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252833928) (lf 13087473688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14027432081) (lf 991349)) (node (node (lf 87971199107220) (lf 16643981347) (lf 87971199107220) (lf 87971199107220)) (lf 8254906427) (lf 1826911) (lf 14093884494345342271550)) (node (node (lf 864779649745649808) (lf 15301640259) (lf 864779649745649808) (lf 864779649745649808)) (lf 105015911309471) (lf 62129454243941) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1794255) (lf 62129856946225)) (node (node (lf 3557007381) (lf 117658213859356) (lf 3557007381) (lf 3557007381)) (lf 31339638579221) (lf 761877) (lf 8121147447)) (node (node (lf 981886983952629915) (lf 1925288) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311917) (lf 140202699579551) (lf 141304358904001)) (node (node (lf 99517413531813) (lf 14362173526) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 16175145189) (lf 3522871))) (node (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 30238650327047) (lf 13087522846) (lf 30238650327047) (lf 30238650327047)) (lf 1098977826827436180) (lf 991319) (lf 8389615707)) (node (node (lf 52228882882575) (lf 136351522422836) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472877) (lf 59930430971941) (lf 3326211)) (node (node (lf 10847144907794593103878) (lf 15772450916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1153027620096835744) (lf 1925347) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957384) (lf 138554572243056) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14430101703) (lf 8855504637150434525356)) (node (node (lf 96216999387271) (lf 136349106503696) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 1712209) (lf 2007251)) (node (node (lf 6715326495144419672198) (lf 1597603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 8389402717) (lf 9445872513900345131228)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705591) (lf 108203214755541699262988326) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 15638077637) (lf 140203907735759)) (node (node (lf 82814444134824463330082835) (lf 126454038577176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 1728595) (lf 8389566517)) (node (node (lf 1269787) (lf 17046683683) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 53332690001951) (lf 140204578824415)) (node (node (lf 319523) (lf 1925315) (lf 319523) (lf 319523)) (lf 140200551833759) (lf 1621361844068098150) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 1053962173398220994) (lf 13577312605488510992432)) (node (node (lf 99516339626131) (lf 15771861020) (lf 99516339626131) (lf 99516339626131)) (lf 93089501971846011145191444) (lf 1761367) (lf 7986798647)) (node (node (lf 85837127663781805736230924) (lf 17047027838) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810909) (lf 1144036915261587614) (lf 141303956250817)) (node (node (lf 125906229469349) (lf 138552827412566) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 15638241449) (lf 3350935))) (node (node (node (lf 11342585993) (lf 3473791) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 8707854109071898083468) (lf 974965)) (node (node (lf 84023517546404981246148614) (lf 126454441230366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772698647) (lf 794649) (lf 17114833147)) (node (node (lf 88521357615255) (lf 12214362166) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971869) (lf 107598678076771388835266596) (lf 3514795)) (node (node (lf 100616656707719) (lf 139653278580836) (lf 100616656707719) (lf 100616656707719)) (lf 680003) (lf 62129722662989) (lf 3359055)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 1433773) (lf 139654889193596) (lf 1433773) (lf 1433773)) (lf 15503777927) (lf 69826572574823)) (node (node (lf 1187857) (lf 86871619387416) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 62128917192781) (lf 2056371)) (node (node (lf 2214797335) (lf 1335392) (lf 2214797335) (lf 2214797335)) (lf 35737953542169) (lf 8389369933) (lf 9335178535360133824700)) (node (node (lf 88521357631641) (lf 131954281152576) (lf 88521357631641) (lf 88521357631641)) (lf 69823216607263) (lf 128108608413863) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 127557309087880) (lf 140203773452463)) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 14698602707) (lf 16980582645)) (node (node (lf 10404369013426366930962) (lf 12886278208) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026781) (lf 69825364451415) (lf 1153061709118423230)) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (lf 1581121) (lf 15638257893) (lf 3424565))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 5167947789) (lf 132507192107185)) (node (node (lf 810733704834072708) (lf 139648446742556) (lf 810733704834072708) (lf 810733704834072708)) (lf 93091568025196665124454420) (lf 118211661586583) (lf 141303956283625)) (node (node (lf 121508719763613) (lf 13087703092) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472891) (lf 6510321697) (lf 1157563659344281792)) (node (node (lf 125906229436549) (lf 876640) (lf 125906229436549) (lf 125906229436549)) (lf 106115557105825) (lf 16712016041) (lf 3473729))) (node (node (node (lf 24740957921293) (lf 86871082516496) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 6375989319) (lf 1007735)) (node (node (lf 87421443301511) (lf 138549069316126) (lf 87421443301511) (lf 87421443301511)) (lf 93696104703966975552176150) (lf 1794139) (lf 17114816699)) (node (node (lf 8191210140077751713934) (lf 125356540198966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808194401632412) (lf 134705543946405) (lf 3293453)) (node (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 1728707) (lf 68726792429645) (lf 3490133)))) (node (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 127008023044231) (lf 69826572574767)) (node (node (lf 6493974569610265067656) (lf 98966247473176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 16174948559) (lf 1126034062429536434)) (node (node (lf 88520954929289) (lf 15436374118) (lf 88520954929289) (lf 88520954929289)) (lf 1531963) (lf 138553297944780) (lf 14093884496544902529118)) (node (node (lf 88521223381137) (lf 14362001475) (lf 88521223381137) (lf 88521223381137)) (lf 106115691372703) (lf 1044962122311188646) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1679555) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 10469269532) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 680005) (lf 16980549813)) (node (node (lf 120407060603027) (lf 1376352) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977645) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 55528894341157) (lf 17047249022) (lf 55528894341157) (lf 55528894341157)) (lf 35738221944865) (lf 16712016103) (lf 3359031))) (node (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (lf 91277957943850287122137102) (lf 15906513101) (lf 132507191877809)) (node (node (lf 30238247673863) (lf 98966650126366) (lf 30238247673863) (lf 30238247673863)) (lf 134702859460773) (lf 118211594469526) (lf 16712106216)) (node (node (lf 8117414155484147122316) (lf 126455917625396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138605) (lf 15504023779) (lf 3227907)) (node (node (lf 1368103) (lf 16912449632) (lf 1368103) (lf 1368103)) (lf 869299194305052832) (lf 876643) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 98965710602256) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 100949364644900102929432590) (lf 1007699)) (node (node (lf 118207768879239) (lf 12080021539) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 14967070931) (lf 14020088513050675347516)) (node (node (lf 53328528793629) (lf 131953610063926) (lf 53328528793629) (lf 53328528793629)) (lf 35738356244535) (lf 9003056068993060733092) (lf 3211543)) (node (node (lf 8486322021408760414342) (lf 16108052592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6778560517) (lf 132507057823949) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28660be83850789 0x270250dc3151269 0xbaa50ec4ed09ce 0xc12170c2e10d22) (w 0x73417042eb856a 0x28863728722943f 0x562511c6cd072a 0x8920acc23f0482)) (q (w 0x1c8a120c39b0746 0x52512c6790cfe 0x203a513c05d00ce 0x28a6419880f90ba) (w 0x1c5638c868b0e29 0x1ad438cc0c505a5 0xd841724a2b8552 0x28be2a184da945b))) (q (q (w 0x288a518c8690f7d 0x217442d4a338a6a 0x160a51bc801146b 0x7122bec57d0d1a) (w 0xc3ac875b0f2a 0x1d6610183de8b07 0x1c823adc69b0b39 0x1a543994a398c2e)) (q (w 0x28f634082f49477 0xaa417a4a3f8e46 0x1372521c0e91483 0x21a44334a4581f6) (w 0x1c8c524c859148f 0x1b2c29d8a4b8e02 0x3dc00a4a4d8dca 0x28d44194a4f81e2)))) (q (q (q (w 0x294e32686fd14a3 0x295635d86bf1425 0x295e4ef874b1319 0x162252cc19d0255) (w 0x21743c44a5b8aba 0x219c43488488f13 0x1bbc3a0871294bb 0x1edc427878a94bf)) (q (w 0x298642e87d28f17 0x298e3a2873d1335 0x298c50b874b1339 0x299e0ce88ea94cb) (w 0x1afc52f4a698256 0x21a43ff4a5f86c6 0x20fc3444a6b90ce 0x1cf4370483f8ee6))) (q (q (w 0x1eda537c5d714db 0x20042ad4a71909e 0x29a44c64a738ed6 0x277c53789dc94d3) (w 0x15253ac9e1127e 0x1d044cc4a77882a 0x29e65328a13142a 0xbcc53dca310f65)) (q (w 0x29fe2eb86e094fb 0xc12540c9351302 0x21743f84a83875e 0x2a1e2e78578950b) (w 0xb5a544c31105a9 0x167a3c5c14f0f16 0x2a362098a8b83e2 0x201a547c4130b3d))))) (q (q (q (q (w 0x29843da48079012 0x2a4e403855a9523 0x29cc3f84a9590e2 0x104c26f47f1899a) (w 0x1fce42787f294e7 0x1c4254bc6e50e41 0x10542704a998dde 0x1c8a54ec5471537)) (q (w 0x21a43e84a9f870e 0x2a8e2d489d29543 0x22f2552c6a70999 0x21a442c48bd8342) (w 0x2aa651887d0954f 0x892555c5d10dc1 0x9541794aad851e 0xaa4544425584b2))) (q (q (w 0x175c329894884b3 0xb3a544c5a50ba2 0x20c2167c2d90cea 0x19d640c82d990d2) (w 0x25a635d86b712d1 0x1c52557c5d70dbd 0x2aa41e44ab18bfa 0x1dbe3b7878c9567)) (q (w 0x10ec3d487fd0fd5 0x7bc183478d842a 0x2ade14d83e0956b 0xf9255cc4150029) (w 0x1eaa55dc19d074a 0x9623d5c2150ed2 0x133253ec31114fa 0x1a3c26f4abd944a)))) (q (q (q (w 0x1054560c6df157f 0x1ed442e884a9587 0xaa43638a7c958b 0x2b1e15e830494fb) (w 0x288a522c5471489 0x492535c55b14d6 0x65c46e4ac9832e 0x10d422d84369597)) (q (w 0x2b3e11c8224959b 0x52568c85d0f69 0x164a4dbc929136e 0x1a3c3894ad38d92) (w 0x1474301871495ab 0x2b6620a84de95af 0xc2256dc36f05c9 0xea41124add83d2))) (q (q (w 0x2a8655088668753 0x294a56fca910795 0x1b942f686170b4e 0x1fde40487f695c3) (w 0x2ae2571c50f1171 0xa6c1084ab987ea 0x2b9e34e84de95cb 0x23aa574c1a11319)) (q (w 0x6dc1064aeb832e 0x213c4264aed836a 0x2bbe36a884d8faa 0x21a440c4af18792) (w 0x2bd6375872295e7 0x85257bc69d060d 0xb6443347a98f52 0x83a57cc72105b3)))))) (q (q (q (q (q (w 0x190a57dc5c303e6 0x1a443874afd890e 0xa3c0e3821095ff 0xbd43b587c09603) (w 0x96418882a90f6a 0x4b2581c6c70d52 0x52582c1a101a6 0x3d446dc8db11ce)) (q (w 0x23a2473c0fb01fe 0x239c48989a1149e 0x2c2628a814e960f 0x6dc0dc83071209) (w 0xad435f8ada9617 0x3f4079801495b7 0x175414d820e961b 0x26fc5868984961f))) (q (q (w 0x2c4e55483c49623 0x217a58aca7110bd 0x2c543804b17909e 0x2c6e2f687069633) (w 0x49258ec5150e01 0x1d0c4e84b1f80da 0x165c36f4b219396 0x1b942f68b209647)) (q (w 0xf2a590c7010e0e 0x844096827702f2 0x2fc0de893d00e2 0x24f2592c2d305a2) (w 0xaa4593c97303e2 0xc345934b25964a 0x1db43e987b7164a 0x2c8442d885f0ed6)))) (q (q (q (w 0x156a3b6c6e10686 0x221438e8b21831a 0x123c13b82990ca2 0x34421c8211118e) (w 0x4b417d802f005a 0x29640ce80d9149e 0xaa43668a3311d2 0x6dc03881f112e6)) (q (w 0x1b409542fb83be 0x20cc17d893c8e3b 0x1dac3df88671002 0x1bf442c885b0ee6) (w 0x27444e586e50bda 0x1db44c587450e9e 0x25644e1850f0dc2 0x1adc35d86b9139e))) (q (q (w 0x104c4548b230d42 0xbee277859707ea 0xe1450c8aa905e1 0x1dce51888588edb) (w 0x21641e285570e01 0xbcc3df88690fa2 0x219e37283870d9a 0x1b34380877305e5)) (q (w 0xbca3b9c6e5070e 0x1f441e24a4f870e 0x3440658014964b 0x2986530885a964f) (w 0xe143838b29878a 0x4a2595c5ed030e 0x2cbe06c8b2d817e 0x289c598c0d10259))))) (q (q (q (q (w 0x289a586c0f3161a 0x2c3409581270196 0xbee27282fa944f 0x219a586c6b70dbd) (w 0xb42433c3430d5e 0x1abc1a785151632 0x2cce0c388969633 0x1f0a59ac6ef0e65)) (q (w 0xbcc3e1c86d109e 0x211c3af4b378e46 0x89259cc0030f4a 0x1c0259dc35b06da) (w 0xb9a59ec76b10b6 0x146c2814b3f856a 0xaa4179413b8276 0x1b345a1c30d1683))) (q (q (w 0xd741b88224968b 0x1d9e3b4876686bb 0x2d123b4c2bb0449 0xe1c59b4b45870e) (w 0x2d26378869e968f 0x2cda5a5c6e50e01 0x1b943668535072a 0x2d360de82d4966f)) (q (w 0x1c025a7c8590e01 0x2a441e24b519652 0x290a5aac2d316a7 0x1bdc1124a438da2) (w 0x2d5e53086fe8def 0x2d661a186af0796 0x1bfa5adc5f50dfd 0x1fcc42f4b5d8c8e)))) (q (q (q (w 0x1d843af80028fe7 0x9a413083e08ebf 0x2d7e24786668ec3 0x6dc0fb87690609) (w 0x2d8e15a82e296c3 0x293a3e3c7710f8d 0x1d3c49b4a4f8626 0x2d964a085ed1292)) (q (w 0x31418782a905a9 0x1dc63b887bc96cf 0x2d8a59ccb390429 0x1e9410a41d583aa) (w 0x2da634282f28f4b 0x10ea5b5c67d0ad1 0xd4c11247e78fce 0xdac1ac822496db))) (q (q (w 0x2986530870696df 0x201441bc839106d 0x1cf43a18a0e96e3 0x285c3a48a1096e7) (w 0xb41724b7396e6 0x2dde11f82e496eb 0x2de635a80c505a9 0x1b341c38ab3149d)) (q (w 0x2df603e816096f7 0x1c8a5bfc60b0af5 0x293e5278b818d02 0x2de237bc5e90ded) (w 0xcc25c1c1ad0362 0xe1417c4b858576 0x1bbc39a4b878da2 0xbe433d82f09713))))))) (q (q (q (q (q (q (w 0xbe6348830485e3 0x1c02589cb131685 0x216c5c5c2d30d02 0x1c1a3b5c76b0f6a) (w 0x2e2a42dc5ed0692 0x2e3635788630f76 0x4b25a3c6cd168d 0x65c0934b8f82f2)) (q (w 0xe145a14b91964e 0x2d4e5a982d09727 0x1bfa5cac5ed0df9 0x4b25cbc5f5069a) (w 0x289c0fd8b9980e2 0x14c1fa81b7164e 0x2c9e1a788c4944f 0x1b7a592c1791649))) (q (q (w 0xd7c5b64b9b8d76 0xdd410c837a96db 0xdee53d82d286eb 0x1b8253dc4e91381) (w 0xbec4f04b9d8b2e 0xc345cd895a973f 0x26342cb81f112ea 0x2e745cf82fb0e8a)) (q (w 0xf125d0c2fb127e 0x2c945134ba382f2 0x1db43df88c910d2 0x77c1c280e91726) (w 0x2e623b6c6d10552 0x2fc4648a27832e 0x1ecc38382d30a32 0x2c5c3834b2590b2)))) (q (q (q (w 0x232416985190f6e 0x3640948b91017e 0x2c9443487bf05ee 0xaa40db81df00e2) (w 0x2704368876d11d6 0x2e8402983f50826 0x24fc0f8897503da 0x1ae44e985ed0d42)) (q (w 0x256c1a1874313b6 0x1d144c68b230d76 0x2e745cf873d13be 0x151c4e0476d85f6) (w 0x23ac1be80e10e76 0x19dc5c98b4305ee 0x213c3e0885f0dfe 0x28ac3da87b710ba))) (q (q (w 0xd0c154876d1156 0x1aec4e9895b0bda 0x2c8c34586a10d72 0x2e8449f81f112ea) (w 0x1d144ed89df131a 0x2e745cf873d0e86 0x38617d859903be 0x166629d838d0e45)) (q (w 0x15aa3b6c0f90609 0x1ef440882d50d0a 0x219442f87dd109e 0x19ac22f86648f6b) (w 0x1ef613580948f6f 0x9023dfcaf90c9d 0xa561f183e7052a 0x1c4434b823905c5))))) (q (q (q (q (w 0x185c38f4af9847a 0x4cc09a878c9647 0x2e4616c8652964b 0x213c4364b9d8e3e) (w 0x85c10c83b2973f 0x99c11d82a29743 0x20425d2c3e507c6 0x2e9e37f8b17962e)) (q (w 0x2dd615a8b7516c5 0x41c5d4c4b909bd 0xd541b282249757 0x2066553881886ab) (w 0x15742f6858b0dfe 0x76c1714aa78d56 0xc1a5d6c219056e 0xb825d7c05100a6))) (q (q (w 0x121c3204bb1837a 0x1884311878c9767 0x2ede2df86de976b 0x2074327884f1069) (w 0x2ee613481fc906b 0x2eee34e8af7060a 0x4aa41ac8350b15 0x2ebc5dc4bbd808e)) (q (w 0x40426f8307060a 0x1b9430b8aa69773 0x185c2f68834954f 0x8c1734bbf8aba) (w 0x193a5e0c0d5025a 0xa341f24a299452 0x2f1633e85889787 0x1fce26687f30e09)))) (q (q (q (w 0x2f1e35583fd0bee 0x2072408c84f1021 0x1b945ce4b9f973e 0x207e41c881e973b) (w 0x2ee65dc81011615 0x2c925e4c0671661 0x146452640898112 0x17b437f4bcb869e)) (q (w 0x149c1be8a20979b 0x137c2cb8306979f 0x20e44094bd18202 0x4ac01081269027) (w 0x2f5635c86de97a7 0x16e437045b58b6a 0x2f6606982e097af 0xe641ce82970449))) (q (q (w 0xc0a5edc3e307ce 0x8c1704bdd8742 0x13c0fd40218042 0x1c425efc2690602) (w 0x98c5674be18bfa 0x2f8e024859e959f 0x2f962d186930e69 0x2f9e346869b05c5)) (q (w 0x2fa6346869b05cd 0x9041f282670e69 0x1d9e3b3800297d7 0x52c0a780771649) (w 0x139c4e44bed82f6 0x1b2c2cc4bef8202 0x2fce19583b297e3 0x1c021d4c3ad0751)))))) (q (q (q (q (q (w 0x75c1734bf58a32 0x9b41814bf78d82 0xbac134830697f3 0x2a843934bfb856a) (w 0x162a5fec617078e 0x2fec5f94bff8aba 0x105c21b4bf385d6 0x2dde5bb82e69803)) (q (w 0xc22601c6bb0db9 0x1c9c602c1df06fa 0x302630b864e980f 0x1f6a605c3331761) (w 0x21cc1e387db8fba 0x303e1308308981b 0x163a608c3a905d5 0xe841754c138aba))) (q (q (w 0x1236048848c982b 0x207260bc6f70e69 0x99c37b481d909e 0xd9c1ab8224909f) (w 0x85c10e83789833 0xe7460783e49837 0x2f2e3578bca981f 0x30762f68a61078d)) (q (w 0xe343728c0d0b31 0x1f743c94c1f8d96 0x166637285988f27 0x1ce439b86310ded) (w 0x308607c8a828def 0x308e1af829707cd 0x309634583a30e6d 0x2f7a026c04d0f79)))) (q (q (q (w 0x6dc0ff47bd836e 0x190e2f2864283ff 0x108231dc5e50c75 0x179431f442187ea) (w 0x18f62f2863c8c7f 0x10222b0c3f90ac1 0x6dc0fd440987e6 0x8060db820083f7)) (q (w 0x19020fec1b703f9 0x178c30746418bca 0x18462f186108c1f 0x76a309c5e30c25) (w 0x6d40ec41db836a 0x7760da81dc83b3 0x2cfa57ec5e515f9 0x6d45674b3f8d76))) (q (q (w 0x2ece2f28bb2959f 0x17ea516c0d31459 0x6bc0f245fb8bb6 0x79e0d781e683cb) (w 0x1032159c1b10565 0x6b40e143ed87da 0x10362ee86268387 0x28aa0e2c1ad0389)) (q (w 0x1aa412c4627861e 0x28ae0848a9c84b3 0x2c4254ec05f15f5 0x1ad45b34afb9262) (w 0x2d9e35e8b7e9623 0x1c8a5bfc6c91471 0x1b3454f4bdf8d86 0x29f63548a7c953f))))) (q (q (q (q (w 0x16625c3c0e9170d 0xdb457c45998d96 0x1ed635987b495f3 0x2efa110c2211759) (w 0x169c5534bad8b4e 0x2efe28b8bc6954f 0x30725bdc31316f5 0x1b245fe4bc78d56)) (q (w 0x2ed62ee8bb497fb 0x160a5dcc2ed1771 0x1d940014583835a 0x1d763ae80028ecb) (w 0x2ba001c7630005 0x1e8410a40af8efa 0x1df63d182148ec7 0x97a10ac7a70429))) (q (q (w 0x1ec4159425f8f5a 0xca63e583288567 0x10ea3d0c7e50875 0x1fac21d47a38fd2) (w 0x10ee3f6843a8f4f 0x13ea23fc7ef08fd 0x210434444fb8ff6 0x1ec642286888f5b)) (q (w 0x1e42344c8430d11 0x21a4057479190d2 0xca64348328815f 0x1eb223fc86908fd) (w 0x20e43bd47ad90ba 0x97e41c825e8ef7 0x1e3a27dc80909f5 0x21543b1478f8fba)))) (q (q (q (w 0x1d7642b875c8ec7 0x1e823bec8570ef9 0x211c3cb47a190ae 0x1e7e423879e8f2f) (w 0x1fe23e5c8470fc1 0x211c15947dd908e 0x1e6641787988567 0xa3f0c82f1049)) (q (w 0x20bc10a4003905e 0x1e8e41787a2842b 0x1f8a3bbc7fd0eed 0x1ff43b247e38ffa) (w 0x1e9e3fe87a68ecb 0x1de23c3c7cf0f0d 0x1f3c3e447798f9e 0x1f3e4d780148f93))) (q (q (w 0x52222c4450029 0xfcc00a43f787ee 0x1f96485801487e7 0x521f4c3e90029) (w 0xfe400a43f587ea 0x10fe21f801487f3 0x52225c44b0029 0x26a400a47e99276)) (q (w 0x1fb64c480148fd7 0x523f7c9bb0029 0x26cc00a47f9937e 0x1ff64d080148ff7) (w 0x52404c9710029 0x229c00a48259356 0x20e64d28014905f 0x52420c9570029)))))))) (q (q (q (q (q (q (q (w 0x4c22740159106 0x210e487844e8027 0x113a005c00b089d 0x248442140118022) (w 0x1f3e49087ce889f 0x1f922b0c1bb0ac1 0x24341f441ab8356 0xfe60dd83f887d3)) (q (w 0x1fa23f2c6bb16e9 0x246c3f547e991fa 0x1fb648487ec8fd7 0x1fe23f7c92d0fdd) (w 0x24943fd47f99262 0x1ff648987fc8ff7 0x2092404c9051011 0x226c4174825923e))) (q (q (w 0x20e648b8838905f 0x52420c9011081 0x1afc57c401590f6 0x21165b083089087) (w 0x2a9a423c6c91759 0xe3457848558d92 0xd041a188d490af 0xab41558b3890bb)) (q (w 0x2ddc01181da90d3 0x4c4db487b85ce 0x220e501800b0022 0x229e07e80f307e5) (w 0x14641e5876b0fa5 0x1dae06386b50682 0x241607e80f3136d 0x2ffa485c6ab1799)))) (q (q (q (w 0x1c4a487c617180e 0x77248dc60f048a 0x170c54e820d0472 0x2b14169491f83e6) (w 0x248618882a90daa 0xf12492c3a90609 0xe34426c6d5109a 0x16f43148664925b)) (q (w 0x1cdc13883b09277 0x257a4abc6ef166a 0x26124b8c9650c2e 0x2bc24c4c38d070a) (w 0x2bbc50c49a18502 0xfd421a49a5862a 0x26a607980fd114e 0x26ae1a183491185))) (q (q (w 0x26be57b81ef07ed 0x2ba48dc91b0e1d 0x5b2057c2ad0262 0x5b404581690112) (w 0xaa41bd8a428113 0x26ce1c2830d055b 0x26ee07e80f30fd1 0x1cdc39c823b109d)) (q (w 0x151c1d283e507c6 0x26fe1d183e4909f 0xf92521cadf05a1 0x18543904a9d873a) (w 0x2b1615382f4954f 0x27e131826f013d 0xadc56fc02d05c5 0x19f437e42218442))))) (q (q (q (q (w 0x1aac4078a350ad6 0x2bc6377873695df 0xb94016824303b5 0x1c54389869705c6) (w 0xadc11082e495f3 0x2ce606d875e8443 0x10ea57ac52915e9 0x19325b0c491092e)) (q (w 0x1a5426f4b758bde 0x150425b813a975b 0x41405e413b8de2 0x33c09c82b90972) (w 0x36c15882f4819f 0x42c1cf830481b7 0x220a5e6c2b50273 0x2bc42448c078a7e))) (q (q (w 0x8543e64c1d9712 0x185c5ff435186a2 0xe5429a87268f9b 0x30a62348712984f) (w 0x30763778a99183a 0x220a615c40f145d 0x2d82616c5450a82 0x1b242c44c2f826a)) (q (w 0x104c4fb855d0c2e 0x4c3f64c318816 0xbca619c00b0022 0x443fc4c358d02) (w 0x2bc261bca0b0016 0x185c2c44c398e82 0x12840534c3b8aba 0x1f4031800b187b)))) (q (q (q (w 0x31061c88722987f 0x6b40d9856b1231 0x37e06f8b389887 0x28fa59cc1091535) (w 0x202c3ff87c7148e 0x31162f68568947f 0x2bba623c6e51215 0x2b62624c5ed0a1e)) (q (w 0x15142704ad98212 0x313637487009897 0x4244db433d867a 0x9443904c4f820a) (w 0x1d0454c4c51849e 0x315608584de98a7 0x93c1268c3518a1 0x315e20984da986b))) (q (q (w 0x2cd262cc2b505c9 0x1cfc5784c5b8e7e 0x17941368b3a98bb 0xd7c37b4c5f836e) (w 0x31863a383a107c2 0x1c1a159c2b30f59 0xce46264c638456 0xfe01f858e98cb)) (q (w 0x319e128824d17fd 0x31a635f836318b1 0x1cda01fc03d007d 0x31ae37783af0a8e) (w 0x15a2636c6290cd5 0xd8c5b14c6f8aba 0x104c2cd4c718d7e 0x31d631485bb18e7)))))) (q (q (q (q (q (w 0xf12609c6c51825 0xe041e24c778666 0x2dae5b586fe98f3 0x1faa63dc03107e5) (w 0x1fae00580130022 0x1682117c22f18c5 0xdf43914c638c52 0x31ee0da8c7a98fb)) (q (w 0x30ca63fc52709c1 0x102c63f4c33932a 0xe261c483c898ff 0x2a62640c6ed0e41) (w 0x1afc1b68c838c0a 0x321600983f486db 0x167263cc33918f1 0x1bda643c62d03ee))) (q (q (w 0x1d1c1d08c61052e 0x2c00887fc98c3 0x137a644c9c90026 0x1c92645c415021a) (w 0x2a84392c7270cee 0x146c44147278792 0x2e7c3924c8d8a3a 0x313c61684e0991f)) (q (w 0xbd43408a9e989f 0x1bda648ca31148e 0x305a649c7470482 0x1d1c14b828d0482) (w 0x325658b8568982f 0x10da64bc40b09c1 0x220a64cc5bb0826 0x28ca64dc49f094a)))) (q (q (q (w 0x2ca45a54c9d8f86 0x327e37987109653 0x328647b8535142d 0x1aec5b187e503b5) (w 0x1f961758bf31742 0x208a5f9c01118f5 0xd245a84ca38f8e 0x2d5c1e24b518a2a)) (q (w 0x14c429487a696af 0x14c429487e6994b 0x282c0098c36994f 0x32a63668720986f) (w 0x1b345188a47149d 0x32ae4398724949f 0x32b62a085451865 0x2a62541c10b1505))) (q (q (w 0x17b432a4caf8e7a 0xa5c14682249963 0x6e40da82e29967 0xdb61b68240996b) (w 0x321265bc69705cd 0x1fea642c40f082a 0x32e64ff80130022 0x32ee3e88a3105e9)) (q (w 0x156a648c6cd1921 0x28fa5b8c65516e2 0x100c21c4a3f8d9a 0x1bf265fc4a7197b) (w 0x29841e54cc18dce 0x1382530c3470bea 0x151426d4cc38826 0x102421a4cc5881e))))) (q (q (q (q (w 0xe1c6484cc7959a 0x166c13681fa9923 0x18c65f41fb8b3e 0x1642558436997f) (w 0x10dc56684ac9993 0x15862f385609997 0x333621b80250861 0x2eea667c4090861)) (q (w 0x334617684d71616 0x18fa56fcadf05c9 0x2bc459a8cd384e2 0x335e6148cae99ab) (w 0x18c20184a70865 0x105408684e099b3 0x337625c83f699b7 0x11c66fc4090865))) (q (q (w 0xe343934ce187ee 0x1d0c36c4ce38a6a 0xe2613c838899cb 0xbd2673cc670791) (w 0xfb2674c0dd070a 0x7841794ceb8082 0xbda676c6cf0706 0x1d9406f8cef83c6)) (q (w 0xf2a06fc7a90f4a 0x7a4181427d84fa 0x33ce29f84da99e3 0x33d631485bb0b35) (w 0x167206fc6cf01bd 0x33de38d859b01c2 0x148a67cc3430dfd 0x1b82291c5250882)))) (q (q (q (w 0x294a292c5d10e9e 0x1efa67dc6170dca 0x1fa23dfc5ed0dca 0x4ac0668cfd80ba) (w 0x32c67e4cff824e 0x2f244dd81270256 0x2ee42098baa99fb 0xaf405b8bcb127a)) (q (w 0x49c095805d0fd2 0x2de67e88c117a6 0x2f2e03380d50259 0x2b1c3f44cfd99fe) (w 0x33fe5e9812b00ba 0x33f407880f70fd1 0x1fa2680c9331796 0x32cc54e4d03808e))) (q (q (w 0x2f6e5ed83571832 0x1fce33e86830fe5 0x19fc40a87f70999 0x1aac3f987050ad2) (w 0x341608081268e0b 0x1b72683c629182d 0x342e3b68d098d22 0xc1418482bd1a05)) (q (w 0x2f8a686c10117a6 0x17fc3364be3808e 0x6f43b882d69a1f 0x344e02e812a9a23) (w 0x291c51988dd01ee 0x1454372870110b2 0x345e3a286dc9a2b 0x3456357834f1a29))))))) (q (q (q (q (q (q (w 0x1c0468cca370ab5 0x1abc372834f093a 0x230443e894d1292 0x68c3a5874f129e) (w 0x346e0bc8d170342 0x347607f80f50fd1 0xd0c2f68c950e0d 0x40449a4c958d66)) (q (w 0x1cf458d894c9a3f 0x2bcc523890f129e 0x243e40087ff146a 0x24f458dc10109b9) (w 0x314a690c5270a5e 0x18c460c83e10cae 0x7d41844d239712 0x1b9459e886a9a4b))) (q (q (w 0x14541a78a21167b 0x404686812a9a4f 0x34a6276893e9a1b 0x2f6a695c7411711) (w 0x1840964bdb8e9a 0x614460887d01a2 0x26ec07c88dd02fe 0x26ee0bc8cff02f2)) (q (w 0x40467fc4e51279 0x34be34883051a5b 0x149c68d4d318dba 0x139449e8d0d09ba) (w 0x34bc69683050d3a 0x1b7268dc50f1a62 0x2534697c6b70e96 0x34a44a58d1b1a63)))) (q (q (q (w 0x16fc5dc4d1b927e 0x1a3c37084e5127a 0x34ce49f86dd0d22 0x2da69ac0cb0fd1) (w 0xf54272893d0202 0x24fc697894d1a66 0x23741d0894f06fa 0x252a05bcd1b073e)) (q (w 0x24fc05b8d1b89da 0x1adc3a486dc816f 0x2ee417d83069a67 0x139449e810109be) (w 0x34de36f868f0d22 0x1ec09a877916c1 0x67c4608b090296 0x21f4080806d0256))) (q (q (w 0x6fc272849d127a 0x201c2b5855b059a 0x217c431878f1022 0x1c1c1fe83ff10ca) (w 0x25242ae85ed192a 0x172c2e889431282 0xd0c69b85a50b7e 0x1ad44a289390a1e)) (q (w 0x24fc0c383191296 0x137a69bc0b7126e 0x33fc69cc10115ee 0x30ec5ff840b03be) (w 0x185c392886d103a 0x25044a7838d0d92 0x16fc2e5873d1286 0x1b7c36e89490b4a))))) (q (q (q (q (w 0x34dc4a686b71a66 0x24dc49f83191296 0x3845dd4d37816e 0x4042708baf15ee) (w 0x348429a893d0d3a 0x23f469b85270a5e 0x24dc18c894b127e 0x243c2ad4d21816e)) (q (w 0x25242888341093a 0x1744460887d1282 0x65c0cd85cb0b4a 0x343468586df0d92) (w 0x149c348894f1376 0x13745dc8a450756 0x14c4a18bbb03fa 0x3e435a88fd05f6))) (q (q (w 0x2f4c681812a921f 0x137c34e876d02ea 0x3e448784e11756 0x4ac02487e8921f) (w 0x137415e817517a6 0x34e457b83070612 0x1b82487c0f9121e 0x243c67f49bb8e86)) (q (w 0xc644a58d2111ba 0x2de49f80b7126e 0x18fa487ccff127d 0x309439984870b2a) (w 0x1656347868b09b6 0x9dc612c49d0ca9 0x251c14a83e710fa 0x2fac1aa4d0391fa)))) (q (q (q (w 0x1274549436586ca 0x16542938d031076 0x21f42d286450bda 0x25244a388fd052a) (w 0xe6c43e81851966 0xd941f1829507ce 0x23f44a38a4511ba 0xa560d0868f0d16)) (q (w 0x49c26f80491a69 0x68407d8a5917a6 0x17b42e8894886cb 0x28cc4358a350dfa) (w 0x253c372836511ba 0x34bc4a6850f052a 0x1ae44a0868f0dc2 0x1de403d42958dba))) (q (q (w 0x156c24e849716c2 0x4d44a785950a4e 0x52c51981c1037e 0x291c40382d71612) (w 0x216443187710f1e 0x25242f6870710ca 0x251449c817f0ba2 0x250428782a90d6a)) (q (w 0x16561a780c70d72 0x29643bcc42d09bd 0x23042ca88dd01f6 0x1b8436e868f052a) (w 0xa56697894d0d6a 0x1c7c30b84131285 0x12e426f84dd0a4e 0x3ec68a8bd30fd2)))))) (q (q (q (q (q (w 0x291c51988dd033a 0x1ad41a7870110b2 0x1b343a789490a1e 0xa543a2894f0dca) (w 0xfda2cacd2f129a 0x296425c8a9380ba 0x2f2447e80fb06ca 0x172c5ea43658342)) (q (w 0x28d437e8b6517d7 0xd9446e8a3310d6 0x253c37285951182 0x253428782950e8a) (w 0x24dc4a5890f1a5e 0x2dc49a830d0622 0x76a05bc93f0d6a 0x2e451681590d82))) (q (q (w 0x8417087e90572 0x2c141b08127008a 0x346a0acc0d30342 0x2dc499893f0d76) (w 0x13943bc893c852b 0x286c4a58b9b06cb 0x4a443d869d056a 0x56449b80d3127e)) (q (w 0x165614a80b71266 0x286e02280210fd1 0x185c61382d91511 0x127436685bf1286) (w 0x67c46e887d0502 0x253c50d812d032e 0x1b74699873d1292 0x24d417282b91736)))) (q (q (q (w 0x34c4a68adb06de 0x286e4998159126e 0x21ec03082b90fd1 0x34c0cf812d008a) (w 0xccc5d88c48945b 0x127432a8bc71066 0xe144a485ed0502 0x24d446e85a50ba2)) (q (w 0x24f408080fb1736 0x34c50d850f09ca 0x24cc0ac8937032a 0x1654516887d1a36) (w 0x24cc49f8941052a 0x172c5cd4159816e 0x56449f8d1b052b 0x1fa20acc0b71266))) (q (q (w 0x4b407880f700c2 0x4aa2cac19b024e 0x286e02b819b01ee 0x14d4516c6170e49) (w 0x216c4a64a89871a 0x291c544894f0e7a 0x216e40087ff146a 0x1ec0e187970ee9)) (q (w 0x13241fe8b090466 0x20442b58569003e 0x1c1c432885f0f1e 0x63c28883490bda) (w 0x4d427d401f8d62 0x1f7c3d086eb0966 0x30ec5ff804107da 0x21c42488497103a))))) (q (q (q (q (w 0x185c544855b10da 0x1cf44a785350d92 0x157442d801f129a 0x16fc2e889431292) (w 0x133c36e8b9b0b4a 0x63c28889451272 0xa544a086b10d76 0x2dc49981591182)) (q (w 0x7e49f8cff127e 0x33f45e580f10fd1 0x35406687e8852b 0x237427dca1b0b2a) (w 0x2dc499887d003e 0x156c2938b38803f 0x185c329883b100e 0x253a2cac281093a))) (q (q (w 0x16fc4a185951456 0x2e6c2d285d11292 0x3343f4818f0a22 0x21ea2caccff01aa) (w 0x4a42e583650d3a 0x139449e80fb1736 0x230449f85950d76 0x7c05b893302b2)) (q (w 0x33f45e58d1c86cb 0xd940d384e5127a 0x2dc499801f012e 0x346c0ac893f076e) (w 0x9041f1401f927e 0x13ec43e43659846 0x6360bf818d11ba 0x201c0b48c2f0ab5)))) (q (q (q (w 0x28cc43988710f26 0x67414a44fb872a 0x13ee29a84fa852b 0x13ec46e80f70529) (w 0x1b744a6874f1292 0x36469689351a5e 0x63428889451272 0x63635d8d17129e)) (q (w 0x2d9443e849d19f5 0x33f42e589430346 0x1aec68b894f0b7e 0x24dc3a789490b4a) (w 0x144435686dd1736 0x34c449b818d0d76 0x34a44a5831d0f92 0x564460801f126e))) (q (q (w 0x2dc499893f0226 0x2de58b8706803f 0x56609380450259 0xc409683db05c1) (w 0x2ddc0ed418d804a 0x404182429585ce 0x32c06887e8863b 0x166c17d859c89f7)) (q (w 0x1dd61d5876c8b2b 0x1b6a3cbc55f0af5 0x13bc44e45c58b8a 0x2fe200fc01f1077) (w 0x1d242e2485b84e2 0xdb61b68d228b8b 0x2c8a50dc04f03f9 0x1ae42e24adb8d92))))))))) (q (q (q (q (q (q (q (q (w 0x15743558c448b8b 0x2d9621e85209647 0x19325bbc4130861 0x185c56d82d985b2) (w 0x2fe63a287369763 0x292a617c26103f9 0x1ad43728519069e 0x311635c86dc9497)) (q (w 0x24fa67ecb9f0e41 0x169c2b5401f803e 0xcbc5674d038aba 0x2e6a197c3e707c6) (w 0xc4c1e44d0b8bae 0x345653f89389a1b 0x21641e18b5d0e41 0x1eb441f87d310d6))) (q (q (w 0xfbc154830d0686 0x2d761c386e507e2 0x267a68ec4e51345 0x13b44d14d2189ca) (w 0x34b6208859a9a47 0x18a43994d358c6a 0xd0c41f8b4e9a6f 0x2d3e1f883ef0552)) (q (w 0x49a69dc0c705a5 0x212c36a4d3d833a 0x350603881289a7f 0x333a197c32f05c1) (w 0xd9c3884ccf999a 0x350e30586bd0dde 0x1adc6a2caaf1271 0x35263b888169a8f)))) (q (q (q (w 0x2c7a6a5c40f09bd 0xc3c17a4d4d8336 0x37615480dd1a9f 0x28ba6a8c5d71271) (w 0x32ec1e24d538832 0x104c2df8acc9977 0x355e35d82e49aab 0x3726acc6e5153d)) (q (w 0x14426e40dd872a 0x3fc54d4d5b89b6 0x357610c81da9537 0x106e084841b09c1) (w 0x357e1c281870791 0x138424184b70021 0x13c21b8acd09be 0x1a3436f4d61808e))) (q (q (w 0x35962fe857a9ac7 0x2d726b3c04f09bd 0x2f8c6634b5d8d5e 0x105c36c868d0d72) (w 0x1cda6b4c0050b7e 0x1b7a669c73319a6 0xc341694d6b8b4a 0xb4a6b6c2a90d5e)) (q (w 0x1a5456a4d6f8682 0x35c615487ac95ab 0xf126b9c2a905a5 0x12e405e4d758302) (w 0x35de07a80cd0572 0x1b5264fc5fd193d 0x98c3344d799092 0x35f62e789389af7))))) (q (q (q (q (w 0x1ce25f0c6bd17c1 0x2d3a6bfc483090a 0x1c421b4d818dca 0x361620985a09b07) (w 0x35445cd4d878b86 0x2d726c5c9551b13 0xd1c5ad4b5d8d9a 0x36361c382f496b7)) (q (w 0x1b7a6c7c5d30dc1 0x20dc3284d918b82 0x36561a182d09b27 0x32aa6cbcaf30b1d) (w 0x12e45394cab8f8e 0x7ec6b0859e9b33 0x23926b0c5bf0826 0x1ae452289a71656))) (q (q (w 0x35443a986df0d1e 0x191437d850f0686 0x1ad468e899f1a2a 0xedc4d184ef114a) (w 0x26e2595c96f061a 0x269a595cb2b1a8e 0x20fc35c8859172a 0x1b34372850f0dbe)) (q (w 0x1d2c4de89b91aa2 0x1ad459589870e8a 0x25bc1f883ef0552 0xfc66c58d151346) (w 0x1b34372850f169d 0x1d244de89871372 0x25bc36c8ce50e9e 0x1ad41f889b11346)))) (q (q (q (w 0x26f43668d809657 0x1b843a78743130e 0x1adc4dc89a30a1e 0x36244aa86b51656) (w 0xfc44d885d112de 0x21ee038887a87e3 0x25be254807f014d 0xf124c3c49f0cd5)) (q (w 0x120c21949b1831e 0x26f607f84e100ba 0x26d2595c05d0249 0xfc61f88b4f9a46) (w 0x33960d080d302b9 0x137268ac1870789 0x2f545a74d1d896e 0x351e0f8820c969f))) (q (q (w 0x2d3a6a8c0fd1a25 0x1cf436e4b4f9afa 0x1d2436d4d7d8d6e 0xe841844d818d6e) (w 0x13b46a289b49b13 0x5e405f87f09a8b 0x10e40958129091e 0x149c2eb80710a1e)) (q (w 0x13745398bb91372 0x351434786910d6e 0x40427689b50d62 0xfac1f784e5133e) (w 0x268c5a789a707e2 0xfbe038843887d7 0x29ca3f8c1f1060d 0xbc09449a78d1e)))))) (q (q (q (q (q (w 0x12469c4025804a 0x11042a64b4f808e 0x5d4204872d1a8b 0x103c0958bd50dc2) (w 0xc1426e8427084a 0x9415e84b91756 0x5d42a64d8b8202 0x1b74182843d0e5a)) (q (w 0x1a7425b8af719c2 0x35442e5842f0d1e 0x2b0c645841519b6 0x4040128d8b07d2) (w 0x348c4da83eb121a 0xfa64d18d2107e2 0x4aa1f5c5b91b01 0x21ec094442f80e2))) (q (q (w 0x137420f8cdc90f7 0x99c320490d89c2 0x73c15b82e299bb 0x2ab61428aac99c3) (w 0x10ea690c02f0811 0x762691c45909f2 0x128424641d98062 0x6540c38876891b)) (q (w 0x2cce0c98b3290ef 0x360606180c90ecd 0x2c0088013105d 0xea45c44d8b9166) (w 0x91419582249b37 0x32e2122c7130e1e 0xb4a65cc9ff0016 0x12dc679486990d2)))) (q (q (q (w 0x1b941a78b1c99e7 0x36761a68700963b 0x1a3434983690e21 0x8d611a87069b3f) (w 0x3686139848b0c7d 0x2b441a6823505a1 0x6c46ca4235946a 0x2cdc4814d95835a)) (q (w 0x3ec08088d91b47 0x23ea6d2c1b1035e 0x3cc6d3c1ab00ca 0x6bc59b8da99206) (w 0x369a6d5c0450362 0x36ac46c8dad81e2 0x684093812d008a 0x3dc6d3812c9b57))) (q (q (w 0x2f02078c19d01e2 0x316415a81ab07b6 0x2cdc48180fd01e6 0x23fc0d780f111b2) (w 0x1b946d588bf1632 0x368a078c1ad0362 0x6741ea88d905d6 0x23fc35d80f1024e)) (q (w 0x1b946d588bf1632 0x1d2c49789151256 0x6b40d881af0e8a 0x4a403888fa81e3) (w 0x21e403588fa9633 0x2fc58c4c598502 0x368e2e08b9a9633 0x236407c8b471205))))) (q (q (q (q (w 0x36ae0228dac968f 0x2ace5c383851565 0x61c02281af1b52 0x369a6d4cdab11b2) (w 0x24546d4891101ea 0x2cfc47f4da7808a 0x6ac1e280230686 0x240c43980f30fb6)) (q (w 0x61c1c68b3717e2 0x1b9402281b1035e 0x14b45a38da51222 0x24bc3728da51222) (w 0x1d243a1892b122a 0x6bc6d38c591246 0x2d1e07889070362 0x24525f8c6af1b29))) (q (q (w 0x3ec4888c5989ca 0x67c14088789b2b 0xd043a488bf1246 0x2fc41e483c51256) (w 0x1f045188ad10fa2 0x5e40d7838505e2 0x369e55788fa9b4b 0x192c2ad4da98d6e)) (q (w 0x67c45f85150e0e 0x248c297828110f2 0xf2c4978743122a 0x201c3e988650b32) (w 0x1eec5688771148e 0x2fc435783430f66 0x4044888da91256 0x4b40bc8da51206)))) (q (q (q (w 0x3646ca88d9168e 0x23ea297c0f1120e 0x1f441e28333143e 0x6ac1c282f11462) (w 0x40407f80f51206 0x3640788907035e 0x14bc47f8d9511b2 0x67c1a488be943f)) (q (w 0xa043e88879078a 0xe145c38ab31462 0x23ea43cc179035e 0x3cc59f81ab039a) (w 0x6ae43c890301fa 0xad43ed8c771aad 0x2cdc2cc890310e6 0x248c3a1892f071a))) (q (q (w 0x6bc50f89110356 0x236407889070362 0x24ac29788ff1b2a 0x4b448a81791b52) (w 0x3c605f8b19168e 0x369a0d5c82d0819 0x175c47d440d8d76 0x20b606a8bf68a5f)) (q (w 0x33c243cc8551239 0x2c5c37e48bf873a 0x236648c85ed1886 0x2ee250fc10109bd) (w 0x43455a4ab397a2 0x249c2768914956b 0x3f4183440d881a 0x13b44934b1983de))))))) (q (q (q (q (q (q (w 0x2cde0388210924f 0x4aa59fc17d0789 0x28c46bc4b47969e 0x2e1e34e82e6969f) (w 0x162a5e8c55f18e5 0x1f0c3904c43991e 0x323e2e988fa98ef 0x236648c86ab11b1)) (q (w 0x1c7a678c52715b5 0x1b6a6cac6e50a5a 0xd4c6704da58ea6 0x9045e14da78d82) (w 0xd961b28c2316da 0x103447f831717e1 0x2fc6346859c9787 0x33da4c3c62f130d))) (q (q (w 0x91c3074c238c52 0x3c444c4da988da 0x6b40d88b8305aa 0x3c620688ff0d6a) (w 0x306269fcad11a7d 0xe341e24dab8c62 0x1b6c3468cf69b5b 0x36be3a185b90c52)) (q (w 0x26ea611c5b91845 0x4046a04c8f991e 0x23ec44c80bf1b63 0x2d145e182d71206) (w 0x1c0443287c70ee2 0x24bc37289150a1e 0x1adc4958343191e 0x6b40d881af0d42)))) (q (q (q (w 0x3164488840d11fe 0x6c42e986de8363 0x1d3c6c741b191f6 0x6c60d889071787) (w 0x323e34786911771 0x24520d8c1b111f5 0x143c48a4d8f89de 0x24ac2f683430e0e)) (q (w 0x1b7c35c86b71232 0x23fc35a81b11246 0x175c3b88865081a 0x21e44974db391f6) (w 0x24ac39681f10686 0x21e617c84dd060e 0x1bf42f68bd51231 0x24ac48a86e50a1e))) (q (q (w 0x1b843a2874b125e 0x1ad40d889230bae 0x1dc4432840d11fe 0x36ce47d8db3120e) (w 0x103447f83171705 0xfec21a4b839b66 0x24742b780710826 0x217c2d3881111f6)) (q (w 0x17b437286fd11b2 0x1d142878919125e 0x1b8449589150d72 0x363c44c8d2f0dbe) (w 0x316448881b3035a 0x23fc35a81b11246 0x24620d6c52f081a 0x1ae435b810110f2))))) (q (q (q (q (w 0x240c47d868f0d22 0x6bc078830d0dbe 0x6c4491840d11fe 0x2e0c44c852f1b66) (w 0x316448881ad120e 0x4b2078c52f0dc2 0x3c449341ad80ca 0x6be07a8d9881e3)) (q (w 0x199433684850c85 0x6ce30287148363 0x2452206c37d1495 0x2e7c56d40f181e2) (w 0xfa61f488a48a5f 0x32ba43cc4631a41 0x1d046a148998d6e 0x23662d48c12914b))) (q (q (w 0x339247dc6bd193d 0x16fc58648ff86c2 0x241e2ed8d229207 0x2ba488c6c119c1) (w 0x1b3461340af8182 0x24662d38c3a922b 0x335a48ec31319d1 0x60c1c449238dde)) (q (w 0x249e3578b1c8713 0x248248fc005123d 0xe1c52749218d8e 0x24be0c78b509257) (w 0x1fca527c6cd1869 0x1afc57c46738ce6 0x2be60c38ce28fe7 0xd920c6c02f0319)))) (q (q (q (w 0x1b0c49643658e8e 0x269636389a4925b 0x2daa42bc6c310ad 0x9fc5304b1d8d56) (w 0xdb63a3836c94c3 0x152e2a584470a9d 0x248a2a7c6c91231 0x1b2c6ca49198e7a)) (q (w 0x247e02f891e9247 0x349a490c6a91241 0x1afc1b64b518d5e 0x10d40178cc686db) (w 0x252c037888e96d7 0x252c02f89b69707 0x2ea60588ba89827 0x2eac26f8b0b135d))) (q (q (w 0x2c2e0e38c70935f 0x10ea613c6c91885 0x2fca61ac5070a1a 0x70416a4bf38026) (w 0xb546a4856c9877 0x2da42c54c438d66 0x93e128824f16d3 0x7923f5c9e70fd5)) (q (w 0x7bc1064037806e 0x3d43fc4c5980b6 0x1406b4c9f81fe 0x17bc2b44caf801a) (w 0x39415882f68bdf 0x3d4066812681cb 0x2de05b8d028563 0x219a66bc6910fe1)))))) (q (q (q (q (q (w 0x4c00a48678552 0x338644580110016 0x338e12682570ca5 0x9f2672c3470e01) (w 0xf4076427d8322 0x1382076c2f505e6 0x1382674c04f00a6 0x1b52690c0450092)) (q (w 0x2e443924a5d94ba 0x1402c8cde9723 0x14dc29c878c99bf 0xaac38c453981e2) (w 0x246c305870e8e33 0x2c960788b248c17 0x2ed25f6c0f117d9 0x3c40014bb581e2))) (q (q (w 0x1d76078875c8007 0x1d7a3b3c0f10ecd 0x3c43b2475f81e2 0x1ea607887a88ecb) (w 0x1eaa044c0f10111 0x3c43d247ab81e2 0x1d8e07887628f4b 0x8523bec0f10ef9)) (q (w 0x3c43c6421581e2 0xd4607883508f1b 0x21a206fc0f101bd 0x3c46c0486981e2) (w 0x348e1c68d7481e3 0x2e02693c4ef127d 0xc40ee4b818cf6 0x84421c85fd0c0a)))) (q (q (q (w 0x156a6a1c5d50cce 0x192430e87ab186a 0x192612885dd04fe 0xb40d380cb136d) (w 0x83c10884ab03de 0x192450685d51a86 0x1c408081290256 0x18541db84e5139a)) (q (w 0x7bc107464984ee 0x19244c04d4380b6 0x61c0b188b71426 0xfa439186ed1442) (w 0x352629a838d0e4a 0x1a3435b859513f1 0x2e840ee4d758dbe 0x40409482f9005a))) (q (q (w 0x1c42728211139e 0x1adc35c88b91306 0x175c6c7c6df1b03 0xf1c13b8d491b2b) (w 0x1eec56888070fa6 0x61c0b1871b076e 0x36661c685351442 0x1c6c6d9c3b71b29)) (q (w 0xe3429a8a2102c6 0xc3418b801f04ee 0x2e04160818716aa 0xe3429a87230ce2) (w 0x36de5fe8d749b6b 0x13326dccb0d141d 0x1eac3c68c3507fa 0x1d245ea89ed037e))))) (q (q (q (q (w 0x35d431086231b72 0x177430a8a250dc2 0x1bb457a8a210e4a 0x19c45aa831707d2) (w 0x1f4c5428b810e46 0x1c9430a8db7078e 0xb5c6da85d71442 0xc3418b801f1b32)) (q (w 0xb040c38b550632 0x14d439186711702 0x170c4fb4a25871a 0x17545064bfd97fa) (w 0x81a5fecbfd1b6b 0x223c4fb806b03e2 0x9dc6da82811512 0x366416b81bd17fa))) (q (q (w 0xc5c45b82c1003e 0xc3418c8a251302 0x2e04391867116aa 0x36d61c681870a6a) (w 0x36de06580d1136d 0x36e6094812b034e 0x36ee27289cd0202 0x22dc62c816300e2)) (q (w 0xc1a04bc097037a 0x351c3ad8065120a 0xa74108475b83e2 0x25c506888f00d6) (w 0x36d43ad89f70c2e 0x6f451288b71302 0xc5c00f8d9905ae 0xedc5aa8319061a)))) (q (q (q (w 0x18545c081870582 0x14d439186710e4a 0xa746dd4097871a 0x8444fb8617141a) (w 0x18540b18c590eb6 0x35245fe475b916e 0xb041db82ed0eb6 0x1f6440381bd0e4a)) (q (w 0x61c04b82cd078a 0x2ff23adc38d0a6a 0x77c106820704ee 0x14d43ad8981168a) (w 0xf143e88a31037a 0x61c1c68097059a 0x28723adc8b700e2 0x289609489058202))) (q (q (w 0x25c06284ed0eb5 0x348c54882d08eb7 0xec0b54bfd862e 0x3c409b803b82d2) (w 0x351e27289cc9a47 0x260403881290202 0xb4418c830d116e 0x2ff404b80bf14e2)) (q (w 0x2e0439186710eb6 0x3522538c38d0a6a 0xf1c1e28319061a 0x2ff453887d51006) (w 0x2e040c382c10eb6 0xe3429a87230ce2 0x1f5627e854c8eb7 0x346a401c5b717a1)))))))) (q (q (q (q (q (q (q (w 0x1d943d4475b8eb6 0x2ac073825714e3 0x177429a8c91168a 0x36c44c142579462) (w 0x2fc0df8257129a 0x253212bc01d059a 0x2f464f686b9155e 0x22e427289cf04ae)) (q (w 0x95e29a838d0e4a 0x17164a085c51291 0x27a26a4c6b7155d 0x1adc36f8d330b9a) (w 0x36c63a48a7e9b33 0x5a22e2cd990b89 0x15a2056c0ab015a 0x84c31181c50b5e))) (q (q (w 0x15a60df85c48427 0x1e643f082130429 0x177401d81370f0a 0x1e6c4138212842b) (w 0x8543af87650f4a 0x14d424b84550ad2 0x348a109c6d30bba 0x11d4109843b0f0e)) (q (w 0x131c26480c70ab6 0x19f433885dd04ae 0x1c8c37680c5003a 0x2b43928a2115ea) (w 0xe3429a81870f22 0x203c40380c507d2 0xf143e887d30fb2 0x25c1c68187059a)))) (q (q (q (w 0x17145e842138eb6 0x11d43d184550ade 0x1e143c3855b16c2 0x177409b84c70992) (w 0xec063813787d2 0x1f644038535015a 0x1dfc07781688077 0x1394064875d026e)) (q (w 0x1f64403803b018e 0x19f457a8a210e4a 0x2ff41f4875b0dda 0x19c41098b53061a) (w 0x25c0568b810e46 0xee1c68535030e 0x9dc0b182c11b65 0x288438d803b078e))) (q (q (w 0x7c1868bfd0eb6 0x1c8c338821316a6 0x14d40c387911702 0x9dc6ca403b871a) (w 0x205c3ed8097878e 0x61c0b1871b076e 0x2b61c685351442 0x2b401d87d1012d)) (q (w 0x2ff45a9830d003e 0x1c6c16083b70426 0x28845c0818702c6 0xe3429a87230ce2) (w 0x335c6c8403b8eb6 0xc5c0628b54812f 0x252c0f88d86815b 0x3be4e689f71302))))) (q (q (q (q (w 0x170409bcd630b29 0x156c13b8b5e82d3 0x184c3ed8807078e 0x1c04220886510c6) (w 0x13743a98ba10a9a 0x1adc17c840f0a1e 0x2abc5b58d750d1e 0x4a42eb8beb14fe)) (q (w 0x13bc457810100e2 0xedc0b48979138a 0x1b0c36680ef0cee 0xec33786cb0d92) (w 0x61c29a87250c2a 0x5a638d8163071a 0x5a44a185bf026d 0x1b2436186cd01de))) (q (q (w 0x1c9430a803b0d96 0x2cda01dc535071a 0x5a613b80ef8bae 0x2aba109c4e512e5) (w 0x143c6c742158d72 0xf142eb801e84af 0xe3401d88730fb6 0x2d2c6c042cd830e)) (q (w 0x1c6c1db86df0d42 0x1c6c1db825688ab 0xc5c00f82cd08aa 0xf1c13b83c5061a) (w 0x28d41c688730fb6 0x58c0c3803b10d6 0x143c5a542578582 0x103c6a342cd8d5e)))) (q (q (q (w 0x31ec0798db888ab 0x115421b84350942 0x2cc281445580e2 0x12ec28281290a96) (w 0x156c0798bab0de2 0x2b342478c7b17e6 0x164a059c437086a 0xc7c16b86490d0a)) (q (w 0xaf418283b30d6a 0x4a405f802d136e 0x2cc20584210202 0x7a44fb86c908aa) (w 0x83c0de81df03e2 0xb3450980710422 0xfa438d82c1076e 0x260445b8d431406))) (q (q (w 0x190c33340b384ee 0x14d40b180b2859b 0x20744358a350ee2 0xf1c438880710da) (w 0xc6412b830d003e 0x21cc3ed83c5062e 0x2ce0c3838d0076 0x27dc506864b1a05)) (q (w 0x21ac40785c30baa 0x11562e789eb0d66 0x283436481df0f99 0x1c42ea89f7040e) (w 0x6f423ac5a50b86 0x20742e789eb08aa 0x15b222ac27710da 0x11d42ae81bd098a)))))) (q (q (q (q (q (w 0x170c4f589f70d66 0x169422a855b0b9e 0x7c12b88b70166 0xf1413b8319062e) (w 0x203c40e8807078e 0x21ac43688710fb6 0x14d41c6803b10e6 0x8e4333403b830e)) (q (w 0x169c61340b38486 0x79212bc55d0c2e 0x20e20f2c7a50f3e 0x2764009800b0022) (w 0x11d63b3843a88ab 0x188c1c98c771681 0x41c26e44bb83c2 0x1bc4290454b8972))) (q (q (w 0x34aa2b4c7110e2a 0x8c10445c59b56 0x1a5c57f4649841e 0x1b0c36289fa8d0b) (w 0x1d7634e831c8eb7 0xb44169801d0b05 0x85c10e83728b07 0x7cc20f859e86e7)) (q (w 0xc140f487688eff 0x31c5c547698612 0x1e1651a8ad10a32 0x2123c3c3a90e75) (w 0x2aa450c4799848e 0x34ea3cdc38505ea 0x251a3d1c6b50682 0x1f361e986e10b82)))) (q (q (q (w 0x168c15187bd0e39 0x31cc20985bb0b86 0x13c427388b31912 0x110c10f85e50436) (w 0xf442f3844d0892 0x1152151c7cd1406 0x8144a347cd89da 0x13c45e588b28fc3)) (q (w 0xb840e689469433 0x4041834aff81aa 0x2d7e1e98c02966f 0x3fc095805b128d) (w 0x139c64482b10f9e 0x110c57f8b5f1406 0xf341e8844d0892 0x2bfe5a782f4879b))) (q (q (w 0x3f44be83110552 0x27fc09585ab01b2 0xdf44a3829b00b6 0xa8c4f986c507a2) (w 0x2d3e1e689630d52 0x139c64480f5085d 0xf4422684490886 0x4b25a7cb4f0f9e)) (q (w 0x251a058c12b0162 0x175c4a34b4f969e 0x2d3c50186e116bf 0x29fc5014b4f87a6) (w 0x4044e4894709ce 0xf445a78bd307a6 0x2e8635b87109717 0x29fc501831115fd))))) (q (q (q (q (w 0xb410685a50d6a 0xf4c1be8065025a 0x8041e88bd301b2 0xaa45a78005043e) (w 0x25f436783cd12c6 0x251c15189f31716 0xf363728a388547 0x27621e9c6170f7d)) (q (w 0xa8c6c587bf89de 0xa8e2248443089a 0x28e62f185e91741 0x2c409580ff0f9d) (w 0x2bfe64b85908f9f 0x1cd25a7c5f50f19 0x102c2a74b8b8e8a 0x28e63a58a389743))) (q (q (w 0x286e1818a1b0609 0x110c22684490f99 0x2e2c5feca0317a3 0x2e2e2f485e50546) (w 0x4aa24ac4950f19 0x25f45f783090406 0x4aa63bc6d50622 0x1d665f783090eb2)) (q (w 0x1c3c22684430a41 0x28e41b485e90bc6 0x2f4450186b70e96 0x29fc5fe4a39940e) (w 0x1f3c6444bef928e 0x31dc4b18a1909ce 0x1c422684490886 0x14e407d8c888f9f)))) (q (q (q (w 0xe4c2f985f511e2 0x1c846048395071e 0x2144523883715b6 0x1c409587cf1092) (w 0x176413b875912fa 0x113422482a3135a 0x1b9430b86c90886 0x251c14d89ff1472)) (q (w 0xf741ec8b8b1416 0x2fac4f342a397de 0x154467d85ed071f 0x280c22a849d173a) (w 0xa6467082770546 0x1b24221844d0892 0x27fc5c58a0b0c2e 0xa8e51c89470536))) (q (q (w 0x16ac4f38beb1405 0xa6c4ff82a30b4e 0xa8e4a38a390d5a 0x362c29cc4ef08a9) (w 0x113422484430546 0x15ec0ec85788547 0x272427289d883b3 0x110e15189f30826)) (q (w 0x17662d187e10b35 0x17623acc04f1779 0xa8c4f984430bca 0x170c15042a38bce) (w 0x139c4e48c730b76 0x179c10f85e50436 0x2762221ca030546 0x17942e085d98b2a))))))) (q (q (q (q (q (q (w 0x17623e7c4430bce 0x110c3e782a10b72 0x179c10f85e50436 0x404095421b8546) (w 0x34406583f48543 0x1372221c19f024a 0x19544ff45d995ee 0x1f3e13b848f0cc6)) (q (w 0x1f3a3f0c1010611 0x21840388439106e 0x325438388b307f6 0xd0c2ae84ef0a1e) (w 0x258c4f385a70bda 0x1a8435d86b913fe 0x276437086df0e86 0x86c4f982a3132a))) (q (q (w 0x2f445018a6d140e 0xcd419f87aa8f9f 0x28e654883c29433 0x241a1e9c5a707a5) (w 0x2d2c0f1862101e2 0x1c8454f82d30dfe 0x291c5688a351686 0xf0c3e887d31462)) (q (w 0x1b241c3830d0552 0x3c61a186e50d6a 0xc0c18380f90765 0x88c10f86df0d22) (w 0x2e2e0788a06920f 0x2e765e88b9b1405 0x9dc1e98b0d140d 0x282c10d89f30d92)))) (q (q (q (w 0xf4e5e88a030f9e 0x1b844be87491715 0x265413b89ad120e 0x1f3c505821b13e6) (w 0x258c1518bd11406 0x1efc4594907973a 0xf4c4ff89070f7f 0x241e348830287a7)) (q (w 0xdf41c3897d0dbe 0xf4c5ea89e6935b 0x280c3e78a0b135a 0xf4e151899517a2) (w 0x15223e7c06d086d 0x113422480f90202 0xf4e1e98946889b 0x1cea4d6c6a50da9))) (q (q (w 0x142c37e444d889a 0x3ec2704b8b8dce 0xf4e5af83d2977b 0xf4c5f7c4ed1405) (w 0x40410043d393b2 0x7f25fec12b0eb2 0x359a101c0470406 0x186c3c64c0980a6)) (q (w 0xf4c1028b9c98ef 0x281c44c8a0a973b 0xf241998343070e 0x280c13b85e30796) (w 0xa8c4ca830d17a2 0x233c0cb8758992f 0xbb410f82010f46 0x2e4c47887d315a2))))) (q (q (q (q (w 0x28c410d89f30d9e 0xf4c0ef82a90fa2 0x26545ce8963061a 0x5e43ac48cf8546) (w 0xbb410088cf192e 0x258c1e9821b043e 0x2dac09648cf973a 0x80c2248421042a)) (q (w 0x25f40f7821f0436 0x280c1e98205119e 0x5e45fe817917a2 0xf4c10f821b0406) (w 0x1cb40ba83b297fb 0x4ac34782f909ba 0xa8c11181010dbe 0x81410f821b0406))) (q (q (w 0x280c467897d07a6 0x2dac094422397a2 0x88c210821f0406 0x854224821b03de) (w 0x233c4be83d3040a 0x282a101cbd11406 0xc044788c1f089a 0x281c1a1820301f2)) (q (w 0x17942f486df0d6e 0x814151899504ee 0x25f45ce896307a6 0x2ff45e88a03119e) (w 0x280c37082231392 0x1efc1e9820517a2 0x2e843e74203928e 0x127442c888b15e6)))) (q (q (q (w 0x143c52986fd091e 0x1ae44f385ed0b4e 0x1b9445986df0d42 0x27cc30b874b140e) (w 0x179c2f289d90b2a 0x1d14505874f13fe 0x8164ec84ef0dc2 0x1a44182872d09b9)) (q (w 0x6f43da421b8d1e 0x32544a384c901de 0x17b42d3855d0e0e 0x80c36f86b913ce) (w 0x179c2f2859513e6 0x1ab4370874313fe 0x2e6c4b183430a1e 0x8144ca8b0d140e))) (q (q (w 0x340c0de80ee843f 0x17b4383885f1022 0x281c1a186ad0406 0xe3c1028995161a) (w 0x2e6c4b1821f003e 0x1b843a189ff0a1e 0x16544f98b0d140e 0x156a10fc5e70bca)) (q (w 0x13744458527032a 0x13944e480fb0956 0x143c5a58863100e 0x199c24786df0d1e) (w 0x179410186e10ea6 0xec47886af0bc6 0x26545868a070686 0x258c10f8a0b040a)))))) (q (q (q (q (q (w 0x2ac2c142039736 0xc3415482d305ea 0x2d145ad890b03c6 0x1f1c37286af0686) (w 0x21ac51a88730ee2 0x2762055c387079a 0x80e5af87bf0406 0x242c32783b916fd)) (q (w 0x207c51a883110de 0x185c2f6881b15e6 0x1b2405542058dca 0x87e310871e8157) (w 0xe0464042238a62 0x1ba419d86fe8547 0xe3e3728ada8603 0x1e721d9c27f0785))) (q (q (w 0x1ea20f3c1e70efa 0x2dfa1c0c38b0702 0x109c2be43b9978a 0x19f42c543d3885a) (w 0x10b630b8adb084f 0x96e129825b0b15 0x80e4ec820317dd 0xe07680030f01)) (q (w 0x214c3b88b2d05a5 0x124c3c640ed8daa 0x3243af43898712 0x11ec23986528893) (w 0x11ce2fc86fe889b 0xb3a2f1c6e90dfd 0x11ca2f2c33f037e 0xce42f14473868e)))) (q (q (q (w 0x179e1d083048bc7 0xc122f4c1f90b3d 0x89238fc6e318fa 0xc1c1cc839d036e) (w 0xc1a3c0c203060a 0x16ec631479d856a 0x11c423c864c8f6b 0x11e63768c4088e3)) (q (w 0x1bb628b850b0fcd 0x1efe2fe85c70af9 0x222e0dc81b70605 0x15e2459c7411319) (w 0x80c12048cf8d26 0x89610182248483 0xd72422c2031089 0x80c5b7435d8406))) (q (q (w 0x251e1018b6c91e3 0x2b3a1aac20306a9 0x80c1d449638406 0x25f61018c188753) (w 0x30424cac2031675 0x80c49249c98406 0x2e101800a924b 0x4a008c2030021)) (q (w 0x80c60b40138406 0x279e1018c3e93b3 0xdb24f9c2031925 0x80c659436d8406) (w 0xd96101836493ff 0x2f6a501c2031a0d 0x80c6424a078406 0xcbe101832e9417))))) (q (q (q (q (w 0x3582122c2030489 0x80c6cd4acf8406 0x2ab61018aac965b 0x1da259dc20317e5) (w 0x80c3c347698406 0x80e10185c48f0f 0x171637482af107d 0x23225adca671155)) (q (w 0x2c4204b5f8342 0xe0e1c187a896db 0x2dbe00580131011 0x2ffa5cec74713b5) (w 0x445b64ba183be 0x18042bd4b6d8026 0x2d7a5e8c5c90396 0x4c3f44bdb818e))) (q (q (w 0x67445e4bef8016 0xf8c1cc8aac917b 0x2ab454e4bf387ce 0x2a765f9835712fa) (w 0xca5f9c2b712ad 0xd0c3834bfd80fa 0xcd419f87a89823 0x30661a488c0982f)) (q (w 0x23222b6c55d0ad9 0x2b2c4604c1f95d6 0xa742ea820e9597 0x15c62f68570987f) (w 0x310606580d11071 0x22f645e819711c5 0x318e06580d10fd9 0x2d8e36081cf16c5)))) (q (q (q (w 0x31f61d583a70449 0x10d421985d50959 0xcfc0df82d0990b 0x1fc615e87f09927) (w 0x2dba5f7c01117dd 0xe641124b6f8022 0x173c5568210992f 0x325a659c1cf1b4e)) (q (w 0x31441e14c97873a 0x335e30f864e8787 0x338632481dd0411 0x712683c2271769) (w 0x22fc4a341c58462 0x5c3b24231856a 0x342c27389dc917f 0x348e272895b09ca))) (q (q (w 0x242a36dc5c10db5 0x1bc61f4a5194a2 0x34ee1448210987f 0x8644ab4d438baa) (w 0x2f1630b8bc49ac3 0x8925ecc36f17b1 0xa045e34b6796ce 0x359e27289dc978f)) (q (w 0x26544888be716cd 0x2446106821104c2 0x33da5b3c5d31a75 0xb8269dc5c10c6e) (w 0x10e2478c0d311e2 0x331c21e84810812 0x36063ed883c9aeb 0x183e48c860f1131)))))))))) (q (q (w 0x22660e78aed1221 0x193a488cc5119ad 0x1f0456242298452 0x26443a289fa958b) (w 0x186c0f0858a98a3 0x17ce2f98b4e8c37 0x256a1d2c3a517f1 0x13a445b4b4f89ca)) (w 0x17f3 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317910084321058956377862563986749229162681122820),(5,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(15,1376313),(16,103366240837765),(18,108312164221061),(27,1324087980348203017),(29,4685909879624235917343),(31,108203214755541699262603271),(38,113260906135695),(68,3189150858733424164177580376726053472253952017),(75,1121523313090568342),(79,7047444454062500708488),(85,314474553079777614694311190581),(86,287221736446443471758726266905),(87,124824616379946375282081811),(88,87971199082632),(89,8892402627796626940069),(91,2535588436701712375976671587041316),(103,968373436358566035),(109,93696104730989123407650835),(110,93696437024583479422345241),(111,28317776302989068642133190450579977017154502541316),(112,1121523314164293758),(114,93696104843579114092019731),(118,208277734339242630065928237477985788534834),(119,1121493075581239449),(120,314474552710676099483480530992),(155,1121527164670107745),(156,968380035039117471),(157,1139531116677685405),(172,87971199090823),(180,1121489226954907697),(198,9482513769128321556613),(213,14462751817976295047214),(214,761196308224704645),(215,127008022667411),(216,633902075796053850299794063534),(217,9445872508950931800237),(225,1315079681447600132),(226,1315106070867517444),(234,9003042535651304448173),(236,604186074354943536044875022504),(237,1026915284316102788),(238,1026919682631049348),(242,32038674285319895036256262),(243,32040297616812779986280454),(253,70126220951332925597876358),(254,1035923583082487942),(255,1035927981128999046),(256,1035927981531652230),(257,77078356138407532741238946),(258,888879336213870784220666568769),(265,117659958779958),(266,16711983273),(269,9482775006496293314710),(271,115457101795695841048772687),(272,9003038032051945513128),(273,115457101795695841048797263),(274,102266259734690),(276,111225344864161882049978405),(279,14020088509750529368109),(280,7121294493398921978018),(282,1032479775975929093483795988525),(288,1148524020670759074),(290,633901773896676362166604251298),(295,59489240650537402473218025833338626086),(298,93696104703966975552249871),(299,38387564200851427920691238),(300,11363739315200122454036),(301,108203214755541699262930991),(303,128452426897000134244352014),(318,96716463916146683206115345),(330,73752887527039391577047172),(336,968374535937269896),(337,14093884494345342033979),(342,2352974934330993490893130210467860),(344,968373436425642131),(345,567656953438162344064341538077748683505682),(358,5152328797761643523430703074508974),(359,11363464596172608667668),(364,14130714927699797540944),(368,103366241058964),(373,104465887043734),(376,11437260579666835849238),(380,134702926586006),(381,1121523314164293729),(384,14020088509751603191861),(398,968378385771675801),(404,124826092160020613624643610),(407,77378373745324965554774164),(414,14020088509750529450013),(424,307041168527758110209454997532),(426,869298643609600157),(430,1139514621251829917),(434,9408924951217087725728),(438,9408979020801700700322),(441,864795044384989340),(442,1135012671898681500),(445,93998262389909286474366996),(448,14905541226988472623148),(449,122105418783589787358388268),(452,29231214818158094310440266906184670021275999264785),(455,14093884498193834369118),(466,9408965514402811355295),(468,1148522920622260386),(473,96718234826099057001693229),(476,63477898215840277688793395428265082942),(481,63477127484276548035401655723124785199),(486,115457101809206640602046526),(489,1062975419496824969),(500,548888),(501,139104932995303),(502,1468220762757849094),(503,1044949475913965721),(504,1491011),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(516,125358017388676),(518,57730893922608096234348573),(525,999917328669073543),(528,1035945575865442438),(531,108203399286036679835312166),(534,7748766872050815147554488925798438),(535,92919471218838),(541,15053020595190753755202),(543,923326993851793540),(545,492749102924242514252317917318),(546,932334193106534532),(548,14647012061239258005510),(549,986377388634980484),(550,13577312602189103489072),(551,119860593524899),(554,119860593524832),(568,13577312604388730724423),(569,114852565098911131977130029),(570,262470492037476332790507159556),(572,14093884494344268242975),(575,124825649582289029129879566),(582,8781650092015765151889),(586,18777495598733614405249227525909217297),(605,314473646569880338961296433199),(637,756691059329900678),(657,16913244316),(658,16712081601),(663,13245334269153927553118),(668,119860593524761),(677,122060220588179),(679,13208440776058035019846),(688,15436906723),(692,77380587606845629356540060),(694,107598678058758090038738980),(696,881451091183207301929778053156),(702,1062977070777794724),(705,419247151880939454853340902423288399151110),(714,9187550532977523703905),(716,14093884498192089227295),(730,16711999717),(738,1022576255735541137062188507191),(748,999917327058518166),(753,14020088509751603241019),(754,93091014645394101443600404),(755,1148524020133937302),(756,8560329705973257527431),(759,881448370989392170525762625604),(761,2535581007852476998544656895000622),(765,13429788193594314162220),(773,633901773896676373163666931885),(775,631425893781212124466986320044),(776,1135039063399170220),(777,1135037413527748780),(781,886400735609443500039457923119),(787,1387141674270367769),(797,1144046262788341966),(798,1144046262788341934),(799,1080995317645164718),(800,1144046262788145326),(801,1144045712428351662),(804,1044931881915957381),(825,37782916805584028181168148),(826,3023207),(834,1153060608667254963),(836,128150638416193211930918962),(877,1153058410180960425),(886,14610384314611744227394),(891,77380661380303427791585442),(898,7707625167042290613445144036737044),(906,1153060608667254972),(908,93091568025199964062130201),(910,87971199107217),(911,945862056861521402186907435102),(914,1720444884026638398),(915,314470018906806646048475709472),(940,91819959591047),(941,139653412757623),(942,968389931113570457),(943,1787965337157812228),(944,1153027620096827559),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(948,7010587001310781128854),(949,37781330191917463363649565),(950,855784546461016217),(951,3514653),(952,3547445),(953,21104030021515892747557267085877198886),(954,824256600089026713),(955,3318029),(956,1049456924771401865),(957,3481873),(958,1769972931565568044),(959,8560329705974398263431),(960,869295345343234198),(962,126035128903294064733364253),(963,77078245444448234050519202),(964,3416349),(965,19275672069133640936976286897315938316),(966,262470492037476332793191841836),(967,3547421),(968,3383583),(969,3547423),(971,9003074085041173471396),(972,1067465272343003277),(973,2393485283571957786742675004956694),(974,100617462005910),(975,3252519),(976,14499618272979467206722),(977,11363487114170745634845),(978,1783483730447679532),(979,14942340130748496445506),(980,1819512527466643500),(981,1842030525603495980),(982,126035018231867610875183154),(984,130568490055422470280331314),(986,1148550411634393254),(987,9445818464106941358256),(990,105014636109975),(991,1139543212245418148),(993,3137847),(995,3547447),(996,3350841),(997,3252551),(998,119860593524857),(999,1044949476048052369),(1002,1144036915731349662),(1005,3547457),(1006,3252569),(1008,968378385771577497),(1009,3318087),(1010,5152348602382944499075917903282326),(1011,14610298737421724516418),(1012,92368775725188),(1013,1026940575633997924),(1014,864771401797632064),(1015,1134987379439861884),(1016,1040432130579153043),(1017,77380587534779238151790760),(1019,3514709),(1020,1143994578694602878),(1021,1080944183911415920),(1022,963850593599782998),(1025,130857387729111),(1027,3514721),(1028,819735405523927094),(1031,3416421),(1032,3449189),(1033,3481957),(1036,3121511),(1038,3449191),(1039,3481959),(1042,1035908187637710950),(1046,1031423832416788613),(1047,684627416702812184),(1050,2393604140929220610521119093817382),(1051,3481969),(1052,80273342496864),(1053,11275534433),(1055,124826092412252981700476978),(1056,810728206269186100),(1057,1153060604975915181),(1058,1040435979809554582),(1059,38388006967746293204910118),(1062,2454463750953809455402135918673952),(1063,77380661263193892682203295),(1066,38388006967746293205008422),(1067,2576165636215955190224169480749087),(1069,131403921899695),(1070,1134992872366907445),(1075,314474552489310662051536216102),(1076,3434472669205577010997255577311419462680887300),(1083,711647912471830561),(1084,125359158239381),(1085,73752887527039390570430612),(1089,1117012568181407864),(1093,12752183459),(1100,9335097462316812542088),(1106,1148557008569901229),(1107,7268841412844082880644),(1113,1157565308946088000),(1118,5940558740992907526172),(1119,1824030971037630470),(1127,9261364533069216522436),(1132,13208413748962578186278),(1133,711649014467035166),(1139,968358042658701342),(1144,6678505071188846551193),(1149,9445872508951535780027),(1151,8117436686676624883865),(1153,16980582631),(1154,100615582834809),(1155,134702926586022),(1157,14020088513050473963580),(1158,8523395679379461947524),(1159,1753256),(1160,7748791630851748451635522859499567),(1162,14093884489946423025695),(1164,9408979025203169960124),(1165,633901773896676373164203933900),(1166,93696104744499372198453273),(1167,1040456870329131143),(1168,4464580473187998277652),(1169,14093884498193632993367),(1170,9408663734191759048854),(1171,14020097521897922011165),(1173,124826276771579287306551321),(1174,2576165636215955190226369040875551),(1175,309521886338924824917369618461),(1181,77380661380311127124476073),(1187,869298644079460514),(1195,633902378470167539338148495518),(1201,105015844151461),(1204,136905640345652),(1207,72845344589573134576918664),(1208,8855473082259450224692),(1214,1139516821281816738),(1219,9445881516150992003248),(1220,1144014365272825887),(1226,1139514621721690274),(1232,20106967047816328580607980009158869009),(1234,299616552193046385068060434461),(1235,134705678311574),(1236,70124449775646732236947588),(1237,810733703222796349),(1238,13872496543862660833336),(1239,64987068539191157731655734),(1240,96717644530288698296041501),(1241,287228385649131817761157406740),(1243,1116972980930379896),(1245,140204444623080),(1246,7933032305682778628231),(1247,9445881489758954578080),(1252,9408663735841026490518),(1260,9408924975956904779938),(1267,65893984233300869403254917),(1273,9408924967160811716770),(1279,1085473625552068770),(1281,9408924972108614082722),(1283,9335137974922383736992),(1285,8043748802220791185540),(1292,15089914069593136472110),(1293,8486358058452854882472),(1294,1753209),(1295,968389381894627481),(1296,14093884498194169839678),(1297,14093884498192558907423),(1298,824242854381551737),(1299,761195758737367188),(1300,13171484235866900856880),(1301,140202162249863),(1302,14093884491596093440062),(1303,1148536116574019782),(1304,3383607),(1305,14093884498192760234015),(1306,3416445),(1307,3121505),(1308,11400380605617169432624),(1309,1153061708313116883),(1310,93696289450634738238152726),(1311,106692389477358200485765142),(1312,93696104730989123407880214),(1313,2352920464364654436887582388551712),(1314,1148536116573626521),(1315,3383679),(1316,3137917),(1317,38388006990259340922232861),(1318,314474553190408551085338230815),(1319,115463853326510728799461423),(1320,13614260143428863828028),(1321,2535603292889062664220725840937040),(1322,134702322122872),(1323,1157562001754161216),(1324,869282149525799048),(1325,108203214782563847118823494),(1326,14130750960895399886904),(1327,1148557007965921461),(1328,309520072839492420532810653728),(1329,1157565308677881920),(1330,1157562001888608320),(1331,869283249036984350),(1332,5645379301272462032926),(1333,2576175533993503016825790451154975),(1334,140204713124072),(1335,140204713124009),(1336,262463237744553761983627837444),(1337,127008023134358),(1338,69277555032160),(1339,7932847631706153353351),(1340,1157494381789249600),(1341,14362083353),(1342,36572293687334791633207316),(1343,17181909161),(1344,140749703151670),(1345,1148536114761842847),(1346,3416405),(1347,9003074083391570215081),(1348,115457101755155197662339103),(1349,8560329705973257527465),(1350,8560329705974398378153),(1351,1044962122311327910),(1352,2629941),(1353,7785255666367503343748),(1354,14130642861308592652320),(1355,14093884498194169970750),(1356,9445881522748867313852),(1357,122060220342407),(1358,77380587377132908953485472),(1359,14093884496543291547703),(1360,3137857),(1361,1026887242541228128),(1362,12544330956260445290516),(1363,14094388902452215595070),(1364,2629943),(1365,17181909233),(1366,869296994543542434),(1367,16712106153),(1368,9445872508951536042172),(1369,70427862038360383542329497),(1370,968374537145360519),(1371,9445818439365111021737),(1372,968383332164452484),(1373,9445881489758954447001),(1374,7748722306209327001313305380241428),(1375,134704604430486),(1376,1121523864994103446),(1377,1121523864993710215),(1378,125734889705758666837647382),(1379,104465886789779),(1380,5866771764703841648776),(1381,756693258352181276),(1382,127557107761288),(1383,9187519004480523124904),(1384,3416373),(1385,108203546823956623799140390),(1386,1153060607593439420),(1387,9445872508949925167261),(1388,118211594150023),(1389,14093884496544566927454),(1390,855784546259771542),(1391,1098981675319574661),(1392,314474553190503135476223541328),(1393,1134990675491397656),(1394,8892375584755768656008),(1395,118210789007510),(1396,725165861937872960),(1397,725165861937872926),(1398,127554691555464),(1399,126035128867289459990429732),(1400,1153061709319749822),(1401,3383655),(1402,14093884494344469831742),(1403,116010759012502),(1404,38387453493345594139607071),(1405,9371635123209427206198),(1406,1144045712428294318),(1407,7261652348470038079608838326902822),(1408,8560158544446727987336),(1409,36572293687334791498874900),(1410,869294244422164616),(1411,689133764974657566),(1412,703187724824897537175839735820),(1413,9334921796642577686697),(1414,16980582632),(1415,1085473624411127944),(1416,1387138925356941337),(1417,2393485284176568275008929151631392),(1418,3121461),(1419,3121509),(1420,824256599686324359),(1421,999917328870596761),(1422,940942028867007175288410374204),(1423,720660063086346385),(1424,106389051217826614903808017),(1425,107599010140684363347304516),(1426,2150128559605231334346751075393563),(1427,7084252354570109820981),(1428,2576175539735826751411898984890400),(1429,720660063086346375),(1430,77380661434355418943291554),(1431,84121766518805),(1432,720662262310830213),(1433,711652310518341665),(1434,1153061709319880926),(1435,968374537145335961),(1436,122060220391559),(1437,981897982156251301),(1438,14130777986341454708796),(1439,96716463925156082222358557),(1440,93696104730989123407880230),(1441,93696104744503220824875046),(1442,11437553318590417379366),(1443,7932924198398115102855),(1444,9335151503865624019122),(1445,14020097521899197399100),(1446,93093376058319117262143508),(1447,12080308276),(1448,314474553264218049226603929629),(1449,2352920464969264934159934936088608),(1450,2352920464969264934159934936055828),(1451,2535603292888877994092713793224736),(1452,309521886043632799601534566432),(1453,869283245211238424),(1454,38388006967726499579748405),(1455,869283249036984348),(1456,123314603042287727034376258),(1457,1031427681043259561),(1458,121510666297500),(1459,9187564012436163166344),(1460,59489240650539215899052608955766726694),(1461,1044960471164297352),(1462,981897982156111924),(1463,981897982156128310),(1464,2292179711696774801765023678332960),(1465,1157562001888608368),(1466,111225344864159682825683021),(1467,1044962121573073092),(1468,11363446580124630417433),(1469,314456417052422382028715196441),(1470,66497856775238581375606917),(1471,14093884496544566927422),(1472,1720444882952634419),(1473,136348636741648),(1474,9224227824150620070042),(1475,1098994319703179412),(1476,1153061709319880894),(1477,1711436585663037531),(1478,129359674799147903906914324),(1479,84122572750881),(1480,314470926191642825358326612016),(1481,93696104744499372399837215),(1482,114852565098911132782731356),(1483,114852565098911132782338093),(1484,92919471218836),(1485,16712007861),(1486,1157565304919687264),(1487,3137895),(1488,108205022599515166275854437),(1489,11806641322452408827960),(1490,633897844481704544924962390160),(1491,13171538285660035973180),(1492,118210788761747),(1493,118210789040275),(1494,138003139313814),(1495,109413689344135),(1496,314473646385435442613838397520),(1497,1144046262788087982),(1498,314470321470415540720478142508),(1499,16712106215),(1500,69521167673649411661299865),(1501,69521019978091384634785926),(1502,999917328065093785),(1503,37783433323419794349195284),(1504,9002826357370088792197),(1505,136905372475561),(1506,886403456061535570322036416582),(1507,2535581005434108737882547497992209),(1508,87971467567237),(1509,99516540985477),(1510,968380035039142047),(1511,14094316880042885357686),(1512,9003096601389706879145),(1513,87971199107205),(1514,16712007909),(1515,140754200436967),(1516,1139510222534189209),(1517,7121168376110975983637),(1518,1148524020133937318),(1519,14093884496545103724606),(1520,9445872513900143747260),(1521,1044962122310688903),(1522,77380661366797577248817318),(1523,124807187701924),(1524,124806717800596),(1525,2040037),(1526,3166850113202627131669033295454382120826470417),(1527,119860593524904),(1528,1103512766160625830),(1529,5192928284427612482255913385091230),(1530,14020088513050674954269),(1531,1031423832416747653),(1532,136349643374679),(1533,100617462079638),(1534,59243416400319521383055493),(1535,108203214782563847118823462),(1536,1044962121102721159),(1537,17181909173),(1538,100615380787239),(1539,77078171589914098054824056),(1540,118211594215559),(1541,99515734925349),(1542,14130498728526183006240),(1543,9445602261084432236694),(1544,114852565071885135562416181),(1545,1116972981131706488),(1546,1148524020133961878),(1547,14905446628856040955950),(1548,756690507694350397),(1549,1135011022027219100),(1550,5192928284428571947153069450952824),(1551,725163659088871452),(1552,1148518522240098457),(1553,1148554810352263394),(1554,111225344855152483302244369),(1555,314470019275912684102266372134),(1556,77380587633871627382005948),(1557,140202162667727),(1558,9150589481488032718968),(1559,1035925232349929606),(1560,7261716721353888740840251425882213),(1561,981897982156210240),(1562,15053020599040051101762),(1563,1144034165945630846),(1564,1148557008100139198),(1565,762606126775057607192802918405),(1566,7637744768020833730696),(1567,132502493905041),(1568,707149264137011296),(1569,2109620692288900960889202582781972),(1570,17181909221),(1571,14020097521898996146236),(1572,126035128889807458127323172),(1573,968387732626989206),(1574,14020088509750529458235),(1575,74961333834901890245099640),(1576,9482747976646218530880),(1577,9408979022453853921468),(1578,968389381894627487),(1579,127008492937426),(1580,8560113501852780404871),(1581,1148557009375576286),(1582,1148557009375445182),(1583,1139542110049312935),(1584,77077913330981370322133154),(1585,7084256873568604831808),(1586,14020088509750529499195),(1587,108203214755541699464142895),(1588,1139516820879220884),(1589,9445881522746920722591),(1590,77380661380308928101482672),(1591,107598678076773038438522948),(1592,1139516820879220900),(1593,1071984270166999255),(1594,1148550411634622679),(1595,18777597050402363529304283675741339692),(1596,96718751605150747711701024),(1597,108312969494662),(1598,860288145685758111),(1599,118207567093831),(1600,14093884494345342009403),(1601,77380661434358721370620077),(1602,62267206873555965695885448),(1603,8892375605650314944687),(1604,981902380337037398),(1605,118211594346631),(1606,9335169515514481582200),(1607,9039940542241757790361),(1608,124826276771579287373799446),(1609,762606126775098141238918266925),(1610,2535581006341135292622127065735221),(1611,869299743725289634),(1612,1085494518219407496),(1613,1117025213370474616),(1614,11474446839726003904543),(1615,9371914347487110922366),(1616,9372080983420290474079),(1617,2941239),(1618,122408425186410819356295234),(1619,119688342092277903713206338),(1620,14093884496544365264951),(1621,1400689310483333182),(1622,8228216242957416915008),(1623,98966516703367),(1624,111225787599528250737033264),(1625,8449478080004202184840),(1626,134153036538019),(1627,1130537659036631188),(1628,1080983771162443888),(1629,2393485284176568275008928950255638),(1630,1044949476517675141),(1631,127557107327109),(1632,14020088509751603462235),(1633,127008492937366),(1634,118211594543263),(1635,1044960471164190852),(1636,1085495066833854599),(1637,8855482103757121126536),(1638,127557309087877),(1639,1044960471835836614),(1640,69521167678161807717236870),(1641,77380661420845722727334094),(1642,77380661434356521609445582),(1644,112713230590085),(1645,122060220588167),(1646,1144046262788145329),(1647,8412652158497523376263),(1648,70126110063690805182537894),(1649,13577312602188096593959),(1650,114852565098911131373150253),(1651,487337520944197132207103449395312938311712),(1652,122060220457095),(1653,1468220762757849127),(1654,93695551342177711003418671),(1655,767558491468895913001336619015),(1656,14094316844858177626215),(1657,140202431144134),(1658,1148550411634622662),(1659,9408961004756541432034),(1660,114852565098911132446892085),(1661,2576175539736601708340871393149008),(1662,13245334269154263154750),(1663,14362673249),(1664,756692709000028212),(1665,107598678099293235598630948),(1666,968374535937269908),(1667,428365641083155444199657586746),(1668,17181909171),(1669,16711590057),(1670,96716463925153332906426393),(1671,77380144830940816776732848),(1672,130872307921278477994967060),(1673,87971199107207),(1674,96717644530288698296041503),(1675,140204444647617),(1676,14056855885013754445856),(1677,16644374625),(1678,122060489285782),(1679,968366289130283062),(1680,122060220211335),(1681,11342110772),(1682,855784546259615879),(1683,1376281),(1684,1376377),(1685,1148557009173881022),(1686,1071984270166999247),(1687,16980582593),(1688,136902151045244),(1689,16980582641),(1690,1148545463832297679),(1691,9445881521099398504670),(1692,968382783818088601),(1693,9408961000907847622825),(1694,869282149525799060),(1695,11400632837986386247736),(1696,92919001432212),(1697,1085463728806461576),(1698,1144036914724708510),(1699,136353804124257),(1700,16980582569),(1701,118211594543254),(1702,716156463458975889),(1703,767558489956258394258014412822),(1704,100616052613255),(1705,1148544913002610895),(1706,1121523315238346888),(1707,1121499673456427156),(1708,14093884498192558989367),(1709,122060220809351),(1710,1026923530653311108),(1711,96717644530285399425548319),(1712,633902378470167539337879986334),(1713,16712007907),(1714,76473561187228334476247204),(1715,16643981399),(1716,140754200354951),(1717,16712106089),(1718,93091900089111838659616788),(1719,762606125446892033885715275796),(1720,1032478869355459468289500438581),(1721,93091568025198314727579668),(1722,1044960471768170628),(1723,968373436022988947),(1724,15200662117170553880632),(1725,77380144857966262831538351),(1726,17114833145),(1727,1153061706366836926),(1728,3023169),(1729,1044949476048183449),(1730,1071984270166909094),(1732,1148524020133838998),(1733,981897982155882520),(1734,767561212105432901075004178454),(1736,136905574113449),(1737,15680241429891399680048),(1739,124825944775242850415198246),(1742,114852565098911131373051949),(1743,9445872506202622533789),(1744,131957436235919),(1745,136904701288617),(1746,76776087826072565949726912),(1748,131957302001805),(1750,96718751334932021088878623),(1751,140204444623079),(1752,139104932995241),(1755,9150292209824074612856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fe2ff84010af9 0xf0a66bc5191191 0x120421043c38716 0xfec210c4350872) (w 0x1da663e87688903 0x2ffa6c3c40b16d5 0x2ebc1fa4d8f99fa 0x9861308200975f)) (q (w 0x30426cac211041a 0x1ad428c87a3162a 0x145c285878c9b33 0x369e1ea82f89b37) (w 0x1b826d5c4a50cd9 0xd541f34db38b82 0x78c53843558342 0x36e624e86529b6b))) (q (q (w 0xa041e44dbb9062 0xc346c64dbd832a 0xa046124d8d8552 0xdfe1bf83829b7f) (w 0x1c3a1c1c38d1459 0x1af43048401119e 0x181464b83e0919f 0x22941204dc18536)) (q (w 0x196632c89d8914b 0x1bbc39a848915e1 0xc0c3b08a1a93b3 0x370e136830895e3) (w 0x25126e2c26d0c7d 0x1ad46b84dc78bae 0x3726315866a9ae3 0x19b2580c0711601)))) (q (q (q (w 0x27fc2008b3b093e 0x15e62bd85790de2 0xc0a2bdc6bd1ac9 0x2ab41074b3b8576) (w 0x1a4c2bc4aad95da 0x17f435e8be111f6 0x276c2d689d28af3 0x2bb60388aec8b5b)) (q (w 0x18fa5f0c0cb0ff1 0x291c2164d6584ce 0x3e46074dcb95e6 0x1e45f64c0f833a) (w 0x1af44f54dcd829e 0x15e62e385789b9f 0x250a585cb0b192d 0x71431345a98b52))) (q (q (w 0x7a467041c59622 0x23ee47d89fe8c4f 0x3722588c3111ae5 0x18141124dc9893e) (w 0x1a2c0a085029ba3 0x18ac69641418d1e 0xdc43188b2c8c57 0x2a845c0437186ba)) (q (w 0x34b60c488c8965b 0x374e378851b0e2d 0x16826eac05d00a9 0x8926ebc61503be) (w 0x376634986f3190e 0x2e223cbc5b30f2d 0x28a46814ddb8c7e 0x377607c812a9453))))) (q (q (q (q (w 0x376a6efc765182d 0xaa43d14ddb93b2 0x89415d876c9bc3 0x9ec60b4de398fa) (w 0x31de30c8c769bcb 0x1474253807f08dd 0x2df2304c6090802 0xb42bf4b7d81a2)) (q (w 0x2cb65968b549bcf 0xaa41c38a3905a5 0x1e6623687989473 0x20b248cc6b71231) (w 0x52445e482d856a 0x17fe2e385fe917b 0x3632072c6d101c9 0x1aa45884d8d8d9a))) (q (q (w 0x18ae2dd862a9623 0x30ea6cec6af1b39 0xc344334c3b8d66 0x1c6635a871890cf) (w 0xf32102c5a70409 0x1abc5cb43cd8d92 0x88e3648222972f 0x15c2649c6b31925)) (q (w 0x1abc67c45718d56 0x30463578c1099f3 0x183a5cac6ab1729 0x1b3c30d460f8d6e) (w 0xdc639f83708c37 0x26ba11ac6af0469 0x1abc3c249af85da 0x12ee36684ba8f0b)))) (q (q (q (w 0x17ca5f9c2b517e5 0x1d346e045f38bb6 0x372e3648dca9b83 0x93a63bc5dd18ed) (w 0x1ad4056424f83c2 0x10b6364842c815b 0x28a238fc6970e3d 0xc3451c4a298b4e)) (q (w 0x2260bd80889473 0x93a3c2c34f0f09 0x67c096424f8d9e 0x37ae272893e9bd3) (w 0x1c4c38a86f31ba1 0x127c319866a8de7 0x365e6cb87b28c67 0x3e46a88c41024d))) (q (q (w 0x31026e8c8eb15d6 0x65c513842f01ee 0x37be6a48dea9bdb 0x2a62231c4630e1d) (w 0x2cb41e24a999852 0x30a66f78d66965b 0x22560c781931129 0x359e27484e51155)) (q (w 0xdcc6ed832b0761 0x37be30f872686e7 0xe1c3118cab19d9 0x16a62d489409957) (w 0xc126f8c4e71851 0xe1c49a4df38d36 0x1e5c11f81d89beb 0x50c28147978abe)))))) (q (q (q (q (q (w 0x2a8e55189d48287 0x1c4a6fbc0c91bbd 0x22d26fcc6930d1a 0x37bc3d44dfb80e2) (w 0xe0619a833f0702 0x179416781c110d1 0x37941c045e58d66 0x1dde3bb87a88703)) (q (w 0x6e60dc81b7060d 0x37961e28de50791 0x19b2131c2630449 0x1b6a6e0c29b1b82) (w 0xfd454546db8e96 0xd143d44def87f2 0xaa448e4337866e 0x24761b88ad6868b))) (q (q (w 0x152621e84410a91 0x1fc26fec28110f9 0x268444347f181e6 0x168c24580549bff) (w 0x234050441d883a 0xf9c134897c811b 0xf3c692448b87ca 0x1c45874d2592fa)) (q (w 0x17f42d98796961f 0x85c10c83b48b67 0xd9c1208202876b 0x85c10c83b08407) (w 0x1e5e24486688763 0x10da379c97d0de5 0x170c6c14e01893e 0x380e32186689b07)))) (q (q (q (w 0x25f2702c44f07ed 0x16ec6e44e07851a 0x7e60fc83029b93 0xdfa65accb51201) (w 0x38261e583c504fe 0x128625384a117dd 0x340a19bc3371c11 0x173c44c42c98592)) (q (w 0x2c2c3a68ab69133 0xe6459d4b0b86c6 0xd0459f4b3b955a 0x38261a08920967f) (w 0x382e24f84a50015 0x20e25c2c3991709 0x37d44a74e0d80b6 0x18fe243863e9beb))) (q (q (w 0x167a707c10114e5 0x2d5a708c4130b86 0x143c4eb4e138686 0x179c3488d169c2b) (w 0x386627689d69c2f 0x386e45884ef13ad 0x251453f821b155d 0x13b45004e1d8202)) (q (w 0x271c27788b11c3a 0x28264eb8a0912f6 0x17641be85270e49 0x371c36f4e1d8612) (w 0x371a70fc6b71b8f 0x371e08083050d22 0x1b5c6138bb713e1 0x1b5e2ee85df0b4a))))) (q (q (q (q (w 0x309e2f08e151729 0x264c613874f13f9 0x2e6c4f2896119f2 0x21ac51a86d717aa) (w 0x17742f085db0e4a 0x28146e3837d03be 0x33f42c646d79c3e 0x16942cb89f10d92)) (q (w 0x1374205868f0dbe 0x178436b852709c2 0x77c08085df0bba 0x2aca2c6cdc706fa) (w 0x1b74370868f0bae 0xbf66e382fd0b1a 0x21ac51a8e150df9 0xad44b086af1c3a))) (q (q (w 0x387c50282fd060e 0x4042ee85e10bb6 0xbf470c8a0085fb 0x1a3c26d42fd92f6) (w 0x165e66683f28b1b 0x271c50482fd1c35 0x176e2df859a85fb 0xcc61f0833113fd)) (q (w 0x10f425286430165 0x14cc2ad40b3842e 0x1c843238cf88bbb 0x1ecc3b88a4710ca) (w 0x1abc15482d31472 0x26ea2efc6cd0dca 0x7846c745e18ba6 0x372323c6cd0726)))) (q (q (q (w 0xd0449640dd8d9a 0x1ee3bb807a8daf 0x27323bbc3670e29 0x37c449e492d9852) (w 0xf3c56e897c93cb 0x282626c843293e3 0x168a51ccdf11911 0x22ea613c4db0d32)) (q (w 0x1c3a614ca1509e2 0x1c1a55fcbad157e 0x1532381c7030ce2 0x33f627084df09fe) (w 0x363e298861d0e49 0x371e31a84190b35 0x3856086810707e5 0x160e2fa85ed0b05))) (q (q (w 0x1d522facc650f49 0x386638a87170dde 0x136a01cc0390b1d 0xfdc26d4e1b8d3a) (w 0x125c5ba4e1f87ea 0x38861a0803a96eb 0x27fa711c3430075 0x1b9c2f94e258576)) (q (w 0xcf628a833d0e02 0xb3621e845b0599 0x83462c80651bdd 0x383222dc7f103e2) (w 0xbc21c4c5980ca 0x37be03482110cc6 0x104c0db81bb0b3d 0x14fc5b641bb9226))))))) (q (q (q (q (q (q (w 0x30242cb4e0d8a86 0x165e20981af0862 0x2aaa713caaf0fd1 0x17343f44e298e86) (w 0x38b653f87e89c57 0x24a447e85d715d9 0x170c3f4489b9136 0x382605f8e0895db)) (q (w 0x226c717c4ed122d 0x30c06480029137 0x30c22440038552 0xd8c35f8cb48893) (w 0xc445204cb59202 0x38c6277889a9483 0x1622719c61715f1 0x6ea675c58b19d6))) (q (q (w 0x142466041bb95da 0x2bb61608cb48a13 0x185c3728a510c9d 0x245a528c5ed0b4e) (w 0x13c44db4cc19c62 0x77c2d188249c6b 0xfdc1fa84de904b 0x13b44db4e379982)) (q (w 0x362c5838e369c73 0x112c22a8193030e 0x133c660843f088a 0x142e28587009c77) (w 0x11543f48a6f1c71 0x3304225843f088a 0x38e6037843494df 0x362c4048101135d)))) (q (q (q (w 0xaa41a18cba935f 0x10fc22287cc9c7b 0x1c0271fccc10896 0xaa417a86770a1e) (w 0x28d451886af1012 0xd0c1e287d10fa6 0x13bc4174e4181b2 0x39067208e438202)) (q (w 0x389e42086bb1c4d 0xfdc1fa84df1c82 0x29bc3f784551c76 0x112c2228e3f1106) (w 0x7a537ccc1087e 0x389c18b830d135e 0xfd471f888314de 0x3304225843f088a))) (q (q (w 0x29be2a38e1e935f 0x137a46dc38511b6 0x11541fb83f51c86 0x3304225843f088a) (w 0x389c46d88089c4f 0x387a46dc9af1982 0x111422589af8a9a 0xfd462a88db1982)) (q (w 0x209262accc107ee 0x1c9c4958a2d0c2a 0x291c66083f507f2 0xc4c1c383c90fa2) (w 0x20962938e1e87f3 0x175c71c492b9982 0x24ac1fc8281002a 0xfcc62a88090fd2))))) (q (q (q (q (w 0x1fe471d8cc107ea 0x153200ace3511b6 0xfdc1fa84df01f6 0x10fc00a8d8b11b6) (w 0x387c660844b088a 0xe5440440159982 0x38dc2678101160e 0x166c136864087f3)) (q (w 0x112c29c48db8b3e 0x20bc660843f088a 0x26ba1fcc3f90a73 0x3304222844b0216) (w 0xfdc1fa84df0e36 0x34bc3f7492b9982 0xaa46a749af9442 0x2e5471587ea98ab))) (q (q (w 0x210435d850f0dbe 0x34bc3f786e518aa 0x21cc43587c7146a 0x364583882f135e) (w 0x133c1fb83f509be 0x1b341fc80151866 0x111422a892b1012 0x58c660844b087e)) (q (w 0x112c222871b0a9a 0x20946608e1f1982 0x1f344db43f99982 0x112c222843f07f2) (w 0x38fc4db43f99982 0x1fae50f88088f9b 0x5461987451c59 0x330421f844b088a)))) (q (q (q (w 0xfe63e683f90ff2 0x112c1fc84e71911 0x1f36660843f088a 0x10d403884e9105d) (w 0x1fa43e688830bae 0xfe464483f507e6 0x330421f84450896 0x11163488b1887f3)) (q (w 0xcac10b83a306ed 0x30540278bdc8f9b 0x3f43fe404f856a 0x96c67347ef81e6) (w 0x2c1fc425b8aba 0x16404648259972 0x1f4c51a870280b3 0x16fc2088cce905f))) (q (q (w 0x32c2a081a69257 0x2cc3fc84dd186e 0x2b0c217868f0826 0x1b7c6638d7503ba) (w 0x27445f58c9f1a82 0x1d4c03885d709ca 0xedc27788bb14fe 0x26245a947f98df6)) (q (w 0x261447c830d0552 0xbec210810101f6 0x10d40948663041e 0x14018802d0872) (w 0x1ab444981950ff2 0x1d4c03885d70686 0x25ac27788bb14fe 0x10223fcc6fb076e)))))) (q (q (q (q (q (w 0xc417d81dd0166 0x30fc2558439086e 0x1c43a987f9042a 0xedc37d85d714fe) (w 0x6c23fcc4ef1176 0x23e610b82390486 0x2d4a4d7c5411a39 0x242a50fc6af0686)) (q (w 0x21841688b078d02 0x340c40b88130ee2 0x89258cc6af0bda 0x136a3c0c7810576) (w 0x138261bc59b0912 0x6b2244c4870912 0x62c1e541ad805a 0x2c1c16b418b8692))) (q (q (w 0x205c409877110c2 0x32262f686af1a06 0x1b9c28b8c771069 0x242c38383010cee) (w 0x169c2ae85ed0d5e 0x8346048d94906b 0x1fe60de87f89217 0x35040128be1034d)) (q (w 0x24c46f181010256 0x165c1004be180e2 0xa4c331843917c2 0x8445b38c09053a) (w 0x253c03887f9041a 0x2e6c3478a17133a 0x1b7c6998aab0a4a 0x139450a89d10ba2)))) (q (q (q (w 0x13bc45d893109da 0x24c635b8dce8ff3 0x2d601680b507e9 0x137a555c6071b55) (w 0x1bc43f4b6781ea 0x327e24184ac97c3 0x282e505840f0015 0x236c21e84851255)) (q (w 0x13bc44f4cb98bb6 0x120c22e8b6c99cf 0x1db446f4d4f89fa 0x1c8c2cc895106fa) (w 0x1b2e36586e5153e 0x356254fca490799 0x4924d5c9ab167a 0x20bc0c54b3d81a2))) (q (q (w 0x288c5248b948317 0x2e9439a482f8dca 0x3fc07a8840974b 0x35d6102854e9ab3) (w 0x20ba6c5c45d0871 0x28fc2ad4dab8a6a 0x25a455789329b9f 0x329c3758ada92d3)) (q (w 0x1bae3ef87cb0f42 0x77c2058ae70615 0x1f423d0c58b0b12 0x20745b447cb9922) (w 0x1a345db4ae78f8e 0x329e14781dc96d3 0x20ba4d3c9a7176d 0x13944ac4e1f8a1e))))) (q (q (q (q (w 0x38ae2d38c6e9c4f 0x102c209854f12bd 0x1cd46b283e09c5b 0x389671283e09acb) (w 0xd560d089bf06a9 0x24cc4b3874514fd 0x21cc573886c937f 0x2f5a573c6cd0e42)) (q (w 0x2f544b34e358e9e 0x85c6704e378b4a 0xbec2088bb319ba 0x364409b868d1972) (w 0x38dc4ae85a712be 0x24cc4df89670b4a 0x38b465c44118c8a 0x2e544ac885915e6))) (q (q (w 0x1704346850f1a46 0x19144b586e51b22 0x33aa5d9c96912ba 0x2bcc52386eb8dd6) (w 0x216424b849119bb 0x143c6918b9514a6 0x1aac372896112aa 0x25c42ae86c90bda)) (q (w 0x25ac4ae8bb312be 0x24cc4b38969137e 0x259c10a84110c8a 0x2f0c4b244119266) (w 0x256c4b389330822 0x25c62528d0e8823 0x23ee146897d11f5 0x256a4dfcc0d1441)))) (q (q (q (w 0xafc05e4bb389da 0x30362028420857f 0x29aa670c7471a6d 0x28ec5174a6b8a6a) (w 0x259c21486e0945f 0x256c7138cf31766 0x32a61c38ca89a1f 0x33943be85f30355)) (q (w 0x11f412e8c650dfa 0x2884392866f0d92 0x1e4c51a8a4702da 0x156c40588010ffe) (w 0x5b63728535071a 0x1b2a0d5c4ef12b5 0x227c4b4852d1a12 0x237a12ec7ff148e))) (q (q (w 0x347406c80fb02da 0x13dc4b4896112aa 0x14b412e855a88fb 0x97644f847d12b2) (w 0x256423ec0fb1a39 0x9740c388df09ca 0x343c4b581ab113e 0x256c6a78505091e)) (q (w 0x2ecc208895312ce 0x25a437d845d0a3e 0x147a12ecbb312ce 0x24ca28fc45d088e) (w 0x11f446f452d841e 0x17ce0c98187113e 0x147c5b6847d19cd 0x256422e89690df6)))))))) (q (q (q (q (q (q (q (w 0x2ecc4b3895b169e 0x2f246ac466f9a9e 0x148c277889f033e 0x259c68e89690df6) (w 0x31bc1fe8c768d97 0x1f4c579880f0b12 0x34262ae85a70fa2 0xdf41e482770a59)) (q (w 0x16240ef86150e76 0x1b2c256452d8b1e 0x237c0b6896b0e86 0x17cc68e80d90cde) (w 0x256428f8b6d09ee 0x1bec4ad825d169e 0x259c208896912a6 0x14146a7845d1766))) (q (q (w 0x976247896112aa 0x185c5798a470771 0x147e24e8b208773 0x33ba1f7c5d507dd) (w 0x150446f466f807e 0x259e5d989668d97 0x2c8629a838d0e49 0x2db62a0854516d9)) (q (w 0x23ea5d9c1051081 0x22944ec48fb8e9a 0x33be07d8a58914b 0x35323a0c7411149) (w 0xbfc27148a581f6 0x282c27042ff8d3a 0x343e205858889c7 0x1a0e257868309b6)))) (q (q (q (w 0x157c2db826d0b3d 0x18ee31d86410826 0x79251eca3d1951 0x31ec21a41e58082) (w 0x10cc23284629a6f 0x2a4a231c68f09a6 0xabc1944a9380ce 0x351621e8d448653)) (q (w 0x18be317854318b5 0x19a202bc0570119 0x329c106408d8e62 0x107c26f4c5b841e) (w 0xaf40838306994f 0x19d633a864c9a9b 0x10b2084c1091765 0x334a216ca2d180a))) (q (q (w 0x9c459a4bb38dea 0x9163778737048a 0x2c764078a351639 0x3432138c2710c81) (w 0x3fc5954b35870e 0x104c2e18cc69657 0x2e40ad4c0580e2 0x56e25c8ba909be)) (q (w 0x2e7e1c18b9f0a9d 0x34da550caa10789 0x160a5d4c1af0826 0x1c04383867d0cde) (w 0x1f1c3b88a3515e6 0x214c42588490182 0x1a8c2d586d51242 0xd3c18882a90d8e))))) (q (q (q (q (w 0xcac11d82628183 0x16625380588477 0x17a2131c6ab0a11 0x28744e6432b882e) (w 0x160e1fc87fa8a13 0x2d222f4c41f0bd1 0x101c2c04707896e 0x752203c6c103ae)) (q (w 0x7563608c97128e 0x1606443818311d5 0x1fee45484ef1381 0x10d2425c2bb12c5) (w 0xfd41f985830b76 0x2d26252843892c7 0xfe23bbc60d0eed 0x1b040eb82e50572))) (q (q (w 0x38bc1204d0d85c2 0x353e35b892c9a6f 0x1fba36dc6b70db5 0x6d405a47ef8202) (w 0x6d62a0847c816b 0x2c2a23ec19f16f9 0x1cfc6414aed95da 0xc0635783009617)) (q (w 0x25c2560c1011581 0x12e45b349718b8e 0x7561ce81d496cf 0x2aa5bec6ad1715) (w 0x1d342bc40ab96ba 0x16ce35e85b28af3 0x122a379c74d0de5 0x106461b448b836e)))) (q (q (q (w 0x2d1e07e8b468833 0x189a517c543145d 0x3c6924627842e 0xb3623282cc96bb) (w 0x24aa2cbc1b70b2d 0x1b241dc492b887a 0x2e2e3a68dc08773 0x62a61bc5d51bdd)) (q (w 0x1b3c337418b8692 0x19e633c86828cdf 0xdd2231c69508c5 0x5ec6e6437386e6) (w 0x5b60c3816c82f7 0x3422001c3e90005 0x99404a43758d62 0x1bda050c0a70142))) (q (q (w 0x145452642658752 0xfd41fb87ea8d07 0x1f2e3e58dac8def 0xaa418786af05a5) (w 0x29363728b948fd7 0x320e07a80ff1071 0xc86191832105e9 0xc8e2af85b7151d)) (q (w 0x162547c0d505c1 0x2a9c333405980fe 0x1f442d285eb148e 0x1b941e2884d16ae) (w 0x1dc43d146a38d46 0x3d405e4aa790ca 0x282c20a83f5027e 0x2b745e88224817b)))))) (q (q (q (q (q (w 0x2b7618282bb1be6 0x2f46154830d16a9 0x1db259ec0671679 0x1cb41824d09857a) (w 0x16fc34e8bbb19b6 0x349627289de9777 0x1db256ec69115b9 0xccc4264dad873e)) (q (w 0x31b63a38c6c9b83 0x31ca3e7c4130f9d 0x33341088dcd8cbe 0x36526f7c5d51b2a) (w 0x37be2ea8def0826 0x277c68584ed1425 0x32de3458cb69c4f 0x344a5c3c68f170d))) (q (q (w 0x389c4a64d1381fe 0xad45dd8ab29c4f 0x2ace6018b9b0202 0xb9c19981bd016d) (w 0x2cea05bc5ed05ca 0x11b43094b3b83e2 0x68c38e4247848e 0x1c762df8b7688db)) (q (w 0x2f2405880510b05 0x2df43c64b778256 0xabc65d445388a6 0x216c50d42af8672) (w 0x1b7c0f88bf08673 0x804107485b8b82 0x100c0ee8239042e 0x10e4347890b082a)))) (q (q (q (w 0x1c45578d55086e 0x12e426e4a1b8bae 0x38b6084801517e3 0x25aa717c0691979) (w 0x10546ba8e2d0a8e 0x10444a989690816 0x1a3c6d24e2d8da6 0x369627084df0a8e)) (q (w 0x36942098e2d12bd 0x6ac44f41098212 0x6ae5f582ed1436 0x1bec36984110211) (w 0x1e32084c64512d2 0x98c30d83470a66 0x2bcc5e38b7118ca 0x20cc418850f146a))) (q (q (w 0x257c2ae85a7184a 0x1aac4aa89610826 0x256c0ca89690bda 0x10444a983850502) (w 0x143c0c542638da6 0x54189815b1186 0x1c402f889f0352 0x42446f8263159a)) (q (w 0x25742f685d712b6 0x123c228896917d6 0x21fc140846104ba 0x10444a981ab094e) (w 0x6f46ca415b8da6 0x3094419880f1a06 0x1a46aa895f0b4e 0x21fc140815b000a))))) (q (q (q (q (w 0x254c4ad81ab094e 0x175c17686d30822 0x2fac4ae85ed0d56 0xef4381415b92d2) (w 0x20cc430852d0caa 0x312440987d31036 0x143c48581bd1a06 0x12dc2f686ab091e)) (q (w 0x25ac37a85a70aba 0x17cc4b4895f1aea 0x256c369841112a6 0x6a60188d948317) (w 0x25ac706818b0872 0x282c4af86cf1aea 0x254c480840b0826 0x175c17686d30822))) (q (q (w 0x56c4b48beb12ba 0x36520c5c069000a 0x38343a941ab8b0a 0x1a3434c86d909b6) (w 0x25a437d86d30822 0x18d4679800a84c7 0x257c13185951972 0x62c21a80310356)) (q (w 0xbb44ad800500d2 0x56c5f586450bae 0x136c70688da8317 0x1dfc00a84b90832) (w 0x10444a9841304c6 0x6ae32285d70da6 0x356405d805f021d 0x175c27084db198e)))) (q (q (q (w 0x383470f896a8177 0x98e4ad89690a4e 0xdd421c8dbd17c1 0x97453082af0812) (w 0x227c28183130a0a 0x3d405c80d90dea 0x13dc25b8d1d12d6 0x10545058d75002a)) (q (w 0x1b3c13180bb0816 0x61c1c281ab12be 0x56c0c5810911be 0x2fac4ae86ab0bda) (w 0x25a44ad89551202 0xbb4369841112a6 0x356467340158bae 0x32c6a040bb92b6))) (q (q (w 0x149c4d584ef113e 0x1ab428780bb1a3a 0x240450585e112d6 0x10444a9896912b6) (w 0x210400a89650da6 0x65c2174109882a 0x149c6a289ab19ce 0x2ec26e86ad0a1e)) (q (w 0x254c4b4895b12d6 0x210425c86d30822 0x25942f08109082a 0x1a3c5574109802a) (w 0x2ee08480bb09be 0x136c5358b6d11bd 0x382c43f84b7032a 0x3334566848f0956))))))) (q (q (q (q (q (q (w 0x143c369841112a6 0x3502084c95b12d2 0x26ac277889f01a2 0x10444a9852709b2) (w 0x25a428786ad0da6 0x123c1f7415b92b6 0x242c46f803114d6 0x25a428782ed01f6)) (q (w 0x56c26e841312b6 0x544b280690212 0x2b4a0adc0bb0bae 0x56c673418b83c2) (w 0x382c717415b92b6 0x61c36541ab8016 0x6ac25b815b0be6 0x10444a98109081e))) (q (q (w 0x25942eb895b0da6 0x2ee05d8069002a 0x259405d85e112d5 0x143c4b44015802a) (w 0x30dc3a940bb92b6 0x2c6c17c802d0e5a 0x13bc44f81011a82 0x25445578a7f0d1e)) (q (w 0x1bec3698411002a 0xaca084c95b12d2 0x188c5da87a50966 0x1bf46728ad30bee) (w 0x21b451a881d18ca 0x1b94364872310d6 0x149c1be872d12d6 0x152c20582f903be)))) (q (q (q (w 0x2a45d581071a9a 0x322c4af88410aba 0x1a3434786a1151a 0x8545578a7f12ba) (w 0x25842eb801512a2 0x10444a9896912aa 0x5608480bb0da6 0x137c5dd868f0db9)) (q (w 0x110a054c1011582 0x138405dc41500da 0x56e2528cbc8213 0x77200ac0151265) (w 0x83c1068239005a 0x8e62eb8b6b05f6 0x259c00a8b4f12b1 0x9763ae8b1a802b))) (q (q (w 0xe7c0858add0271 0xa6c2de8c6c84c7 0xace2098d82855f 0x1b1c1c281831341) (w 0xd1e2238bb28307 0xdd615c80cd1aad 0x27c0528461010d 0x27fa043c2170516)) (q (w 0xd8c35f88fb0442 0x2ac43f942218536 0xef61b280148517 0x52208c9470029) (w 0x14c21a444386c6 0x6f41fd820d1b2a 0x143c1a18b19192a 0x175c5cd89c1002a))))) (q (q (q (q (w 0x15742d3893d00e2 0x35f44e782ed0b0a 0x27345f589c313a2 0x2e643ed8ba28a07) (w 0x1c4381823910ca 0xd0c4e0893d0a1e 0x27145db86bb002a 0x2fac4e185ed0a06)) (q (w 0x27344e88d7d139e 0x1c0c55388c68a07 0x23a42878239144e 0xaa428183851382) (w 0x273c1a18071061a 0x16fc5cd80151206 0x5e45cc4503939a 0x177c37280bf16ae))) (q (q (w 0x17b41a18503070e 0x1acc2b18903139e 0x16fc5cd8015061a 0x1bd439b4503939a) (w 0x14ce2a18c068a5b 0x329a2efcbc515b5 0x149450845f381fe 0x1b6629288f28d97)) (q (w 0x1d14396ca7f1291 0x149439647f38a4a 0xf7417d820e8e5b 0x8e4346812d1972) (w 0x8e62eb8525176e 0x234429a839516a1 0x1b340ce81a10db2 0x1cb43a58a0f13b6)))) (q (q (q (w 0x210629287f30d96 0x6f447980f71b29 0x1dc452382d71466 0xd3c493886510b2) (w 0x21fe357897f0552 0x23445e48b77198d 0x2e6421780bf10fe 0x25242eb8dfb0472)) (q (w 0x276c16081130ac6 0x1b2c396874b141e 0x14944bf88410fe6 0x210627289ca8e5b) (w 0x14943968beb13d1 0x5468589488e5b 0xbaa396c5250e5a 0xf541ed8d57023a))) (q (q (w 0x210243fcc03056a 0x5ea420c9db0202 0x44c1f48397018e 0x269c4fa489f93fa) (w 0x2d4434186c91396 0x156c2498841113e 0x2194431878f100e 0x21fc00a834f124e)) (q (w 0x1b6446885150a6a 0x6740d089db111a 0x1fcc36581790346 0x283c5f589e90d56) (w 0x2236292872d1a5e 0x269c4e5868313b5 0xdf41ce834f03fa 0xc1418388d10db2)))))) (q (q (q (q (q (w 0x160c15e80cb1b5a 0x1b2c093842f17a6 0x2fac4f486ab0fe6 0x35442928d2f141e) (w 0x1494420872d111a 0x3342c146838e5a 0xad45e58aaf052a 0x354434180150d76)) (q (w 0x14943968beb111a 0x1a0e69289ce852b 0x1b2e1b1822107cd 0x276a1a3c53f068d) (w 0xa5436cc8b509de 0xe962a383a48e5b 0xa542778bc31139 0x2f0c49f47f38e5a))) (q (q (w 0x802396c72d0fe6 0x327406e47f384d2 0x21063468ace81bb 0x1eb2446c34f1241) (w 0x97a25ac0df096a 0x95431181e1049e 0x13b450642558726 0x94c6da425f8e5a)) (q (w 0xc443638a4105ee 0x1742c142538552 0x347244fcb3d024a 0x117c55f48b58a7e) (w 0x3dc52c48c388ba 0x344c2c140f780ba 0x160a468cbcb0562 0x97c4ed48df82b2)))) (q (q (q (w 0x33407a8d4084bf 0x24060388cb291f7 0xaf40d784b91771 0x344c2178bd30b06) (w 0x11c21949038202 0x41c2c1493380a6 0x38945784951821a 0x16ec2098ccc92a7)) (q (w 0x256614b8aaa92ab 0x41c70a83f50861 0x181c7014431821a 0xe6464b839d13fe) (w 0x41c21f495b887a 0x2bb41b1828a92bb 0x6bc0fe428b8e9a 0x74e0e98a8e83fb))) (q (q (w 0x1c410881cd1351 0x257e14d85d51982 0x1bda4b0c5d51601 0x102449941fd83fa) (w 0x336c67e8d45093e 0x74c4b081fd082a 0x2fec3c081d5128e 0x27045e682eb0f3a)) (q (w 0x75648b82ed09ce 0x7560ea895f127d 0x22aa0fec231127d 0x13b40ea823189e2) (w 0x75600a825f0e36 0xf8455b8a03185d 0x13c5ee81fd1267 0x245c4f083a1173a))))) (q (q (q (q (w 0x18c4ae41fd856a 0x91c30980a30a92 0x12ac33586690b8e 0x30540b98905034a) (w 0xd843a3836518c2 0x7d41a989ff06be 0x6dc4a3826d04d6 0x6dc4a381e9129e)) (q (w 0x18c5ee87f880c7 0x7f2031c1fd056a 0x24ca0b9c25f0ff2 0x1d1c0278bdd1116) (w 0x75403181730742 0x13e00a82b504be 0x129455585bb12b5 0x76c30285690742))) (q (q (w 0x2b7c2bc83e102a6 0x31a436582210516 0x1afc576836318e2 0xad40278cb50e9a) (w 0x1e5a027c25f002a 0x692031c54d093e 0x1c4215859f1b3e 0x6c42558b3b03e2)) (q (w 0x34a42ea8a9d1716 0x1d3464b89ff0c0a 0xe741cf839904be 0x54e1ce8cc112fa) (w 0x254a0b9cdf11381 0x97c3a68153156e 0xa5c48288448363 0x166a0eac74d07c2)))) (q (q (q (w 0x104c38a8df90cae 0x5bc0d2811102a2 0xaec5c280b903f2 0xa7c14b89ff108a) (w 0x16ec3a68a0707c2 0x25645f740b983aa 0x1a4c3788dd90c56 0x2adc0d885bb0172)) (q (w 0x2e612f874d02a6 0x5c402584ab0125 0x1a6c13a866b0616 0x321c31681f71b92) (w 0x13cc49f404b8b76 0x54614683e08223 0xa343a6804b140d 0x112c03380ec8097))) (q (q (w 0x1a7c15382bd1416 0x1aa430187090e1a 0x15843ad801f0666 0x3b608084df0b52) (w 0x18c18284fd0d09 0x1d740808b5d01da 0x303c50389e504ba 0x12c146874d113a)) (q (w 0x2e40a9811112fa 0xce2025c04f04be 0x16cc0ec86650d36 0x12c2e386bd0bfa) (w 0x54c3a6804f0582 0x2e44be828d06ce 0x112c51c404b84be 0x25c40d282630206))))))))) (q (q (q (q (q (q (q (q (w 0x2c3c61f864900be 0x7a455686330c4e 0x12c2ea8a9d13e2 0xda44be8357051a) (w 0x1d3402782c10172 0x1902025ccc104be 0x160a027c74f0e8a 0x18e66088a7158e)) (q (w 0x121c138872b0dc1 0x1a344838a8b0b3a 0x170436f81f10b82 0x106420988da8173) (w 0x2164523892312e6 0x16542878615149a 0x1a34347898512ea 0x36cc36f89830e8a))) (q (q (w 0x16d44bb85c10db6 0x1d4a076c0b912fe 0x29fc09b858d0e52 0x3b42e084131b22) (w 0x25d410980b912ea 0x1adc6c840b98172 0x2eda05cc0b901db 0x2e449a41039082)) (q (w 0x5435d8bb68223 0x16fc2098cb882a7 0x1634370872902df 0x2edc20981370d1a) (w 0x1cf463541718b7e 0x227408089a68363 0x44608880b909de 0x61409680611101)))) (q (q (q (w 0x2e467f41d582f2 0x2e605c893f0222 0x3772088ca91059d 0x38420ecc06d0336) (w 0x7d60f88bb70d1a 0x31ec42d865b07dd 0x359c22d87f114fe 0x270416085b9123e)) (q (w 0x25d405c85b503ea 0x2e6a0fac93f122e 0x2e40fa80150b72 0x7de58a8b4a83eb) (w 0x7e624f84a516dd 0x238424780d902d9 0x12dc2a08ccf14e6 0x25ec1f884f70882))) (q (q (w 0x20220b6c50f0826 0x2022022c045020a 0x137c34c84b917c6 0x2554495854d008a) (w 0x16d40b681f91932 0x1cb44b681f50b72 0x36bc4c284130c8a 0x1b7a022c0b912e6)) (q (w 0x104c022816d8b1a 0x11605c85b912e6 0x11602284e503e9 0x2e402283eb1305) (w 0x7e65eb80b8808b 0x196c3f684030e39 0x16542f4862b1866 0x7d42dc8699096e))))) (q (q (q (q (w 0x2eac05c81f90e9e 0x4da0fec0450826 0x322c3f68ccd0cb6 0x16e42098bab03fa) (w 0x7e43a7804503ea 0x13944c541fd8172 0x1d3c0fa81fd0427 0x520fec0b903f2)) (q (w 0x16e436f42219736 0x10c453942478172 0x1ff43f8893c84c7 0x216452389231152) (w 0x1b941a1850f0e02 0x5419586a103fa 0x226c13186150d76 0x7d434685950cb6))) (q (q (w 0x114123868f03f2 0x98c34180b90b72 0x196c3478749008a 0x7d4123868d0b2a) (w 0x2e40fc889b0b72 0x22a407c88e884c7 0xbec71184e5060e 0x98c4aa8ccd0d06)) (q (w 0x1a440fe8749008a 0x165432d86bb002a 0x16e40fa82470d1a 0x7d427781f90172) (w 0x91e27781f483fb 0x7c404b864915f5 0x22ec09b865d129e 0x7d42dc8045048e)))) (q (q (q (w 0x2e40fc874303fa 0x25e5bb8b6a808b 0x2e64e884e513c1 0x5c43468ba91bdd) (w 0x36440388c05123e 0x11417684ef1176 0x278405c8da30b7e 0x5205ccbeb129e)) (q (w 0x1d146d9418d831a 0x167430a8ca883eb 0x1dcc42c81df148e 0x1d920fcc6e51696) (w 0x324c1bf80eb003a 0xbdc07282d105a6 0xfc43e387711686 0x1b4418682a905da))) (q (q (w 0x3ae6d1801481cb 0x22a20fec0710471 0x16d40fe423989ca 0x7d42e08da30dc2) (w 0x159433941fd8472 0x21643b8883f05ae 0x31c1a7870110ca 0x2dda11cc6ad0a32)) (q (w 0xaa411c88c916be 0x368c34680151972 0x274c2f68bb700e2 0x1b9402286cd0962) (w 0x2e4455872d0c8a 0x1b6c34185b50b82 0x7d60fa81fd1382 0x23244d98ded11d5)))))) (q (q (q (q (q (w 0x1a340fc8519098e 0xaa435685c11b22 0x2e41a18045061a 0x263407589db1b5e) (w 0x3ae0fa88ab1382 0x3a41c281791975 0x37b462088eb1732 0xd0c2f68d991192)) (q (w 0x247c4e982a9061a 0x1b446d185b5002a 0x11445589c1131a 0x277a074c0eb03ea) (w 0x272a074c0e901da 0x7e405c8daf0a06 0x262c4e1830d0686 0x1a342e085b50da6))) (q (q (w 0x368c00a82a90d42 0x1adc341850f008a 0x3a40fa84e51b22 0xe01e800281d3) (w 0x1dc46c68b4505aa 0xaa41c386cd0f8e 0x22a2075c30d0d6a 0x3632074c0e91ace)) (q (w 0x149c06c87250f86 0x3b61c384db09be 0x21943e380031b19 0xe1c433803b1696) (w 0xd0c18686b50d9a 0xbd400182f283eb 0x39c6fb40038552 0x3ac6c682d105aa)))) (q (q (q (w 0xbb41f887c70ee2 0x3ae18686b50552 0x5e40cf885d1485 0x72401682a5025a) (w 0x19241068277037a 0x38407a858300ca 0x34ec39484db09ba 0xedc05c8c2319ee)) (q (w 0x1a3c022830d0552 0x1a343bf86e10d6e 0x3b2070c5c11b22 0xdea0fcc6150826) (w 0xd0c3b98b45098e 0x16542ce89df03be 0x1a3434786b703f2 0x1ad415485c11b22))) (q (q (w 0x1146d18015061a 0x16d40b841f981d2 0x7e405c8daf03fb 0x7e407088ab01d2) (w 0x3a46d180150d6a 0x22ac71a81fc81c3 0x7e607480e11146 0x4dc370865b0565)) (q (w 0x5c42e080e903f2 0x263209bc0e90b6a 0x5ba070c13701c2 0x1a340708e350e8a) (w 0x3a46c886e10b6a 0x3fc2c140e18b82 0x4de070893e81d3 0x24320b7c0e91219))))) (q (q (q (q (w 0x40a0b7c16f01ea 0x7e6070804505da 0x237a0fec0fb1895 0x34c1b082b10042) (w 0x33fa010c1a1160a 0x3860fc813701c2 0x300202bc19b00ad 0x302c381413797c6)) (q (w 0x143c2f68a351892 0x8e639e824483f3 0x91e20b8be30869 0x2532131c00b1c09) (w 0x2092135c9371832 0x1a22138c0130022 0x44131428b9026 0x1c4c27e827084c7))) (q (q (w 0x1bbc39e86b71232 0x146c28e8270851b 0xa9619a8b54853f 0xace53d84ef01c1) (w 0x196c66742d181c2 0xaca17dc5bf0bb6 0x35a40fd42b38826 0x114176804f1b66)) (q (w 0x176c2df859f04da 0x142048246809f 0x1b8417d84ac848f 0x176c667848500de) (w 0xbb42da824703f6 0x43a0fdc5bf008a 0xb4453984db0a82 0x7ec66380070016)))) (q (q (q (w 0xbb42ed8ccf090a 0x1a3c0708113008a 0x16fc2da8bb7048e 0x16fc6b180e10566) (w 0x2e639480b8821f 0x10fa0fdc4ef13bd 0x1a46d7854d020a 0x35540b8858d036e)) (q (w 0xb447088a730826 0x364448f868d0d1e 0x10f42da81530582 0x29ec0b8c10f0882) (w 0x3b405c40e181c2 0x18544c6868f0b1a 0x31cc0278d910dc2 0x54c02280e10826))) (q (q (w 0x5c4087843d0b7e 0x40c168404f96d2 0x116027804505da 0x1faa027c3851c79) (w 0x2e635786ff162a 0x2fd2070c30d1c79 0x29246234103869e 0x54e6858014821f)) (q (w 0x38ac180847108a5 0x17b42a786471762 0x203c30b82ed07e2 0x21bc41b886d103a) (w 0x28d43728b970d5e 0x169c0b8c38f10d6 0xb4c2658702836f 0x1abc5688a35163a))))))) (q (q (q (q (q (q (w 0x31dc2388a5a848f 0x178c5be85171b36 0xace2d385ed0e06 0xb462ae85a71929) (w 0x17b451a8b07048d 0x12e408284dc848f 0xaa41c38b5485f7 0x242465684e28617)) (q (w 0x216424b8cdc8657 0x17b42d38b9514a6 0x1b942ae86c90c2e 0x137407d88e28673) (w 0x7721abc5270a6a 0x5d46848d950166 0x1374195842f0fda 0x3ec6628ad90356))) (q (q (w 0x1a3c0388045036a 0xfba0bac5d70dbe 0x29ac016848f0812 0x1c4287896d1b2a) (w 0x2d4463188c48357 0x5e40d582f906fa 0x1b245618d41085e 0x1a3c1ab80451322)) (q (w 0x10d20d5c5d70dbe 0x13640808cc70352 0x1146a281ab01fe 0x238c03880150bae) (w 0x2634685821302ea 0x123c53541a98e36 0x31ec01683ef03aa 0x3d44b68d950fda)))) (q (q (q (w 0x6a426e8d5b1636 0x1d4c347817511c6 0x228c53f86df00e2 0x143c685821309de) (w 0x1c6c2eb80451336 0x175c5868beb131a 0x2704293816c82eb 0x275c52b84e902e2)) (q (w 0x175c2a7840b09de 0x5d439685a714fe 0x35c42608e2a82db 0x1ac437285ed149a) (w 0x28d4407855d0d9a 0x1cb40b6881b03f6 0x5b60ba8a7f0e96 0x1140b684ef13a9))) (q (q (w 0x28d46cd8a4c82db 0x211c42a881b0456 0x241c20581df0a9e 0xdf41cb83910b1a) (w 0xe3c1e685270a7a 0x11c4633845282e3 0xc042a7864f0c9a 0x207441b8e2b172e)) (q (w 0x21b4437880f146a 0x4e4475817110d6 0x17b434884e91382 0x1b2430b85a70dca) (w 0x268c4eb8a570dbe 0x5b4277897513aa 0x29fc39685d7008a 0x5b60a986b102ea))))) (q (q (q (q (w 0x144c2a986750dd5 0x1b241c782230672 0x17b437285a70aba 0x5b427789d282e3) (w 0x25c5cc416d97d6 0x28d449388cb0342 0x23b429a838f10d6 0x270c6858cef002a)) (q (w 0x27b44f1807109ca 0x14942eb8045115a 0x369a04bca7f0e96 0x25e20d4c9030202) (w 0x6f468188ef1b56 0x1c467781a91216 0x217c4088525008a 0x1b9453f85ed0dfa))) (q (q (w 0x6ae2eb86df0d1e 0x22c40b8c61702e1 0x27120eac3e9115e 0x7540d589c702e2) (w 0x216452383e9008a 0x1b9439685ed0dfa 0x6ae358850f09ca 0x316c10783dd0359)) (q (w 0x242c1ca825703be 0x6a465088f71306 0x1c436f8cef0d1e 0x27e434188b91c4e) (w 0x175c02280970356 0x14943968beb0e36 0x5b40ba8a7f0e96 0x9dc0ef8846812f)))) (q (q (q (w 0x1c42eb80ef041a 0x2bcc5d0820e81df 0x340c514880d04ee 0x17b403880ef037a) (w 0x1b2430b85a70d5a 0x275452b89d31156 0x5b404b85d7008a 0x2fac0ba872d14fe)) (q (w 0x363c5ba86ea812f 0x1ee45798a47106e 0x157430b86c90f66 0x35243a940ef8b4e) (w 0xedc322871b14fe 0x3546ab416d812e 0xbd41998015054e 0x1f6c3e383c51b1a))) (q (q (w 0x1fa448a818710e6 0x3d449a8df511ba 0x349c44e810101f6 0x252449f86c90c2e) (w 0x1cf43a48937129e 0x250c4a6801f0e96 0x14602880d9008a 0x50e25b85410285)) (q (w 0x2d020bac3610029 0x169c59141a98f8e 0x5c45248a4c8357 0x9c3f441718d56) (w 0x344c058812d0142 0x127443e81a300da 0x24fc2928949091e 0xd5446040a1913a)))))) (q (q (q (q (q (w 0x2dc440082770f0a 0x334c29380a10ab6 0x1a3c00a83a51856 0x1d1468b8c030d16) (w 0x133c2878171129e 0x23f44a2801f1272 0x169c693889d127e 0x25042f680451286)) (q (w 0x24fc67f85251292 0x1b405887e88143 0x614460887d1792 0x213c68988dd02fe) (w 0x253c3a284e5127a 0x5e42ac855719f6 0x2842d385ed0d56 0x349c44e8beb1282))) (q (q (w 0x2524022894311fa 0x1b6698893f0a4a 0x2861ff81c11885 0x34f20d6c06d1a35) (w 0x6b449f41c181f6 0x7ee694894a83ab 0x3612109c40f03f9 0x381c1f142238b76)) (q (w 0x103c4de422b87ca 0x17c4114856a8603 0x1f1c5238a3c8453 0x1b341c388531092) (w 0xce668987e88657 0xab40bc8d131279 0x54154834316aa 0x29c2156c0d309f6)))) (q (q (q (w 0x133438182370036 0x28d40718ced1612 0x1e6c5188789150a 0x19fc37487d10fa6) (w 0xd449789b10d02 0x33406a87e9127e 0x251400f8939002a 0x1b3c3568385017e)) (q (w 0x9ac0fd80451286 0x75449b817d0df6 0x2d5201ac8c10a32 0x9ac0be80350552) (w 0x2fc37d801f1182 0x1ab40ea8937070a 0xe1405f801f055a 0xd635681d5126e))) (q (q (w 0xd40eacd271139 0x8de3578d72806b 0x16944a481f91281 0x252c5cd8e2917d6) (w 0xd4519894f09da 0x2b4411b8015148e 0x1f443e9893f003e 0x8de1c2801f078a)) (q (w 0xab63188d7b0e69 0x1fc02b84fb163d 0x654460887d0952 0x1b449b8179031e) (w 0x174436f405781f6 0x1db41aac69100ff 0x15c594837d1bea 0x237428784ef113a))))) (q (q (q (q (w 0x7c71183430d5e 0x38a44a7806d126e 0x17445cd4057929a 0x334202bc057002a) (w 0x2c6c2ec84e100a6 0xaa46cc43578202 0x3442f680151182 0x4a449a894101aa)) (q (w 0x10543f4835717d6 0x24dc022801f09c2 0x23f4549894900da 0x2dc00a43618972) (w 0xe142e580e11282 0x2b343678187006a 0x3ec26b893511ba 0x2a4c1b080d90202))) (q (q (w 0x23f4347869d0972 0x1b449b80451286 0xd86356850f1292 0x250405b81f91589) (w 0x1aec5cd8beb0b4a 0xd41c280e1002a 0x24d446e86cf030e 0x137458d80d901f6)) (q (w 0x1144a1801f06c2 0x143c4a4806d126e 0x67c13540b78d5a 0x1f4c1e483c51bfa) (w 0x24d401a838503f2 0x23f400f8ab311a2 0x2fac4a085a7129a 0x61c4a480451286)))) (q (q (q (w 0xc72135c06d126e 0xb4c49a837d054e 0x1f4c3b88237078a 0x325412388650992) (w 0x9ac00a83431822 0x253c52288dd030e 0x5c42f685a70aba 0x7c49c8beb1282)) (q (w 0x24dc0228943128a 0x143c4a484cf00da 0x8de44e894d0d5a 0x237449a80350251) (w 0x5c44a785470152 0x135456685cb1282 0x8dc25c84d31526 0x143c277889d016e))) (q (q (w 0x253447e89451272 0x252426780451286 0x34c00a403580ae 0xd601a8cfe80af) (w 0x2de0da821317dd 0x174446e826b0ea5 0x300c01a806d016e 0xbac00a40d39736)) (q (w 0x34e069801484d7 0x64c46e80b71139 0xbae0368937030e 0x20ea05bc0b71075) (w 0x1b449b8e2301a6 0x253401a80b711ba 0x364367804e863b 0x150c05484e1126a)))))))) (q (q (q (q (q (q (q (w 0x23f400f8bef1416 0x1b449b80451286 0x13c25b8236809f 0x2dc46e889d01a6) (w 0x253c714803505d6 0xd6277894d063a 0x33fa027c2b90029 0xfd42704035806a)) (q (w 0x44005801311ce 0x34e1b58014816f 0x520e3c1c70029 0xb9c00a423785c6) (w 0xb8e17280148573 0x52172c3530029 0xba400a42e786be 0xb86170801485d3))) (q (q (w 0x5206bc2c101ad 0x35400a40cd819a 0xbae35d801481ab 0x5218ec6bf0029) (w 0x73400a43538d82 0xad615a8014839b 0x521afc2c106f1 0xadc00a42db85b6)) (q (w 0xd661ac8014856f 0x521adc35b0029 0x75c00a41cf839e 0x77616081dc83af) (w 0x5216ec2dd0029 0xdbc00a42df85be 0xd8e52a801486c3 0x521b2cb050029)))) (q (q (q (w 0x210c00a4369982a 0xdbe4ca801486d7 0x521bcc9c90029 0x2fdc00a437b9782) (w 0xe665f3801486ff 0x306a1cfcbe90029 0x33c00a43a58582 0xf8e52f8014819f)) (q (w 0x521f5cc5f0029 0x1f9400a436d86da 0x10665e5801487df 0x52197c32f0029) (w 0x300c00a442b9aee 0x10c643d8014885f 0x52220c8ff0029 0xb0465742b18562))) (q (q (w 0x114e41680148897 0x5222dc79d0029 0x32cc00a447197e6 0x125e5b18014890f) (w 0x52256c8f10029 0xb041b944c197b2 0xdce44c80148583 0x52203c4070029)) (q (w 0x389c00a44cb9a1a 0x13ce65b801489d3 0x52281cb870029 0x21fc00a451391a2) (w 0x152636580148a4b 0x520e9c1d30029 0x23ec00a437586ea 0x156648080148aaf))))) (q (q (q (q (w 0x52010c0210029 0x112c0ac401583f2 0x157430b8cea83f3 0x15a60688bfc8acb) (w 0x16560f0827b16f5 0x167605f86b505a5 0xb8a2cfc6a90dad 0x2c5415945a98d3a)) (q (w 0x6fc340867705a6 0x91c419881b1632 0xe2159c3430b4e 0xfc3cf811b006e) (w 0x1c642f2867b0f4a 0x33e4432877105a6 0xf2c13d82b30172 0x6fc2ae80c50bda))) (q (q (w 0x206c3c187d31632 0xde1a185a7048e 0xe615b835905d1 0xddc3e683d704e9) (w 0x19dc213403f843a 0x8762a38bbc8237 0x170c61387bd0e75 0x1a542708d350c6a)) (q (w 0xba620984db0d32 0xd661a681bf1631 0xdde28a8d19124d 0x1aac6378b170e09) (w 0x97e12f8996884f 0xb8a2d9ca5d1459 0x1cea2dac31d0886 0xb822dcc73307aa)))) (q (q (q (w 0x105466345bf8666 0x1e6420380848b83 0xe7c0d081a305ce 0x19c20282e10066) (w 0x1cca203c1d70832 0x136a2e5c6f50a7e 0x37c469243d387a6 0xf7c2788b5a8bb3)) (q (w 0x25f40858781051e 0x245c4e088eb12ea 0x26344ef85d9127e 0x92c1c583970726) (w 0x386c15c438b86fa 0x1ab408143938b1a 0x14d41ca82568207 0x176e3a68a1287bf))) (q (q (w 0xaa417b81651681 0xbde186830a82cb 0xc2e06880cb087d 0xd42115c74d0455) (w 0x1f1c1e28d8d0642 0xc861c386cd0fb6 0x5421a8c7ef06d1 0x2a7c67c41518e8e)) (q (w 0xc1c18482b506fa 0x1b941028bff03be 0x8162f686c90c2e 0x46a087c10f0799) (w 0x1f14573811b903e 0x178e1c38b450c2e 0x17964e685d317a9 0xd0c0fa81f705a5)))))) (q (q (q (q (q (w 0x7d6287830d0552 0x174c4e081130442 0x17944e186ab139a 0x262c37d871b0ea6) (w 0x27320fbc9cd14fe 0x16746f445e582a6 0x36fc3b8888500e2 0x1c0c41988c710ca)) (q (w 0x17b42d382471b32 0xd0c4e68045138a 0x270a2cec9c10a1e 0xaa4186859d042a) (w 0x272a2cec9cd0bca 0x7dc4e8859d0bc2 0x27320fbc9cd1316 0x5b44e8459d9b62))) (q (q (w 0x16744e589cd1afa 0x10220b6c1f7139e 0x9414981f7859a 0x23a407c87750ed2) (w 0x272c2f089d11c46 0x108428783fb05a2 0x1a446a78445139e 0x2abc03889c30442)) (q (w 0x27144898beb0bae 0x25cc4c589c1008a 0x5c20b6c9cd02da 0x267c4e382cd8a1e) (w 0x27444e08045138a 0x5b43a789cb0e8a 0x8544e18a7f139a 0x34bc4e74445939a)))) (q (q (q (w 0x24f40b689cd088a 0x11161a18b1282db 0x5b208dc11b0f89 0x13c171459d943a) (w 0x179622f86108bc3 0x35ba2f4c53508f1 0x2a541c146058d52 0x16641c68aa08c23)) (q (w 0x184e6be80348b33 0x252a313cd7d129d 0x2bcc3d0462d97d6 0xdf456d867d0d92) (w 0x37d41c188dd0216 0x24f438d86170e4a 0xe06280028707 0x1df433e87df19d5))) (q (q (w 0x18ce3648c810e42 0x14626e805109b5 0x282a316cd290c59 0xbda214c42908de) (w 0x2902237c0c70682 0x13ea01ecb41007a 0x33c433c44fb9a26 0x24da31ac6170cfe)) (q (w 0xab41ae41ad835a 0x1906252860315ae 0xd435b870b0db9 0x192427d81608c93) (w 0xd4699862d1b52 0x347a0b0c93f03f6 0x153c20584df01da 0x149c56d886d103a))))) (q (q (q (q (w 0x1c5434a86e300a2 0x24dc31689410e2e 0x185c35b86fb00da 0xce2076c0451286) (w 0x2bcc6dd433996ce 0x2ec2a7887d1bfa 0x169c49f88fd0816 0xce430b862d1282)) (q (w 0xec46e80fb167a 0x250c0b080ed0666 0x25240368937008a 0x184c4a780351a66) (w 0x34cc289893f03f6 0x3b649f81fb006a 0x25246fe8e330c4d 0x11401a89431a66))) (q (q (w 0x2b2c49b8d1b003e 0x52407681a1033e 0x34cc01a40ed927e 0xce6276894b02c3) (w 0x1cf430785431ac1 0x38cc207894f0152 0x11401a8943053e 0x25242768dfd1296)) (q (w 0x65c56589370672 0x23f40d0819f02ae 0x24fc0a4862d003e 0xd74307415781da) (w 0x2a44ec86390762 0x18b447e873d145e 0x24fc01a829f081e 0x337c3f440a981da)))) (q (q (q (w 0x9dc6fe84a113ce 0x2d9c054894f1c66 0xa7c28d851d081e 0x7c02280351286) (w 0x55c076893f0c5a 0x346c0b183b71292 0xd468d40a9927e 0x2a446e8213053e)) (q (w 0x24fc0d680ed127e 0x2a641d893f0672 0x14c45ba82290f19 0x20dc12d82a30a52) (w 0x1f6c5798a470706 0x251440587ff100a 0x15743588939003e 0x185c31689410b4e))) (q (q (w 0x2a449f40ed8d92 0x200440780ec8153 0x2a6054890e81db 0x1adc66a8b650471) (w 0x55e022873d068e 0xa342a382c1085d 0x23f439e81570a86 0xd46f5893d008a)) (q (w 0x6b6054806d127e 0x1f6c1f687e3066d 0x9ec43980410922 0x2a245cf83df0ab6) (w 0x1060c785351c66 0x22746fe819b1a01 0x378430b8d270e4e 0x237449c8df501de))))))) (q (q (q (w 0x253c0c780ed0082 0x24dc49f8511126a 0x37ac022894300da 0x18b44a080a91182) (w 0x10c211cc945003e 0x1a7425c83f701aa 0x75421780fb00a2 0x237411c85271672)) (q (w 0x3b40778de10082 0x24d40d6894f1bea 0x24e400f88fd128a 0x1144a1862d1282) (w 0x14446f5893d1292 0x23040368937031e 0xd435b86fb0152 0x147c43e4041927e))) (q (q (w 0x14441ab81d90a4e 0xd40d8894f01da 0x2a4460818f127a 0x1144a1806d126e) (w 0x24fc4a4883b1bd6 0x38844a740518082 0x1b74080873d07de 0x14446e84ef113a)) (q (w 0x24fc01a86b70082 0x24f405488c10c5a 0xd603689371bd6 0x19fc3d18b150205) (w 0x2e343fb84cd0d0e 0xd40b0893e8083 0x37c44e8403583f6 0x1b6142803480a3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287839156975481951380010592092181),(5,119860593524869),(8,119860593524871),(9,119860593524883),(10,1032486727631527872911997935668),(15,1376313),(16,8855405535413878857780),(18,108312164221061),(26,168),(27,1393954484703910892719129084686172580873502745),(28,9002853371271070253108),(29,4685909879624235917343),(30,767559398716689968332360032263),(31,42374254122180900571708623038769758350),(32,20771540421454855473681558825204949012),(34,2040039),(37,9372085506265330950256),(38,113260906135695),(39,12013690932),(40,139654957023358),(43,86321931657268),(44,7563885733583007129735),(49,72542818049827336828797060),(54,12953460911),(61,262466260059102798556430442500),(63,16712106225),(67,3914977999496187675971710406951044),(68,389300641935232441916208542080267184160785),(70,633902378027508749007809142960),(75,136900540096576),(79,7047444454062500708488),(80,257522057164118435732297777157),(85,38388006967746290789048373),(86,19647332235247982129446937),(87,124824616379946375282081811),(88,87971199082632),(89,76775681921134051743604901),(90,896314743211597958),(91,549711271832905644724637081630),(92,309521886043610281053641711636),(93,64987105338097116107686033),(94,35727262197876067590810383330254684292),(96,2535600816101920712779843645120541),(102,84122639949876),(103,968361341596360756),(105,103915459944500),(106,84122639835188),(107,702643465285042229),(109,93696104730989123407650835),(110,38388006895662307666550809),(111,28317776302989068642133190450579977017154502541316),(112,309520675531379683284700364822),(114,71946818293846412130159858474379812902),(116,8855405513423243591812),(117,589390163151646867578955267656499352240146),(120,314474552710676099483480530992),(123,106113543643271),(129,1711436586065240093),(132,67103315818233075869073553),(135,38388006967746293205024828),(136,11843079942089057009684),(141,11474428817081627369510),(155,1044962122311270535),(156,968380035039117471),(157,1139531116677685405),(160,9039904516195933970589),(161,9224362949183750496415),(168,9408924951217691918511),(169,16711491636),(171,631425893781194100171999559836),(172,87971199090823),(173,1085495067303542917),(178,767558489734897465372694536219),(180,1121489226954907697),(182,117658012811350),(183,72544072572557129944342660),(184,21104030014092485154350856367713730626),(185,16980295776),(186,106115556941876),(189,386578382959305066761281567924922548912145),(193,2454458798286957949166765570514961),(197,886403455581852662162558214191),(198,9482513769126442344500),(212,130870573684138970530095142),(213,13134644792563942072388),(215,127008022667411),(217,9445872508950931800237),(218,120410952949913),(219,2576175538829649066693219569819701),(220,12282257558),(221,8523129929066416734294),(224,968380033428299924),(225,1315079681447600132),(226,93098061459255695694307332),(227,95119098552372),(230,92919806599220),(231,125905424130100),(233,846771847970201652),(235,125905155432500),(237,1026915284316102788),(238,1026915284114505781),(242,32039153918684608174850087),(243,32040297616812779986280454),(250,2576175539736011313429877187059736),(251,5152328796552643907826530479620228),(252,720661712555008053),(254,968387732626989209),(255,1035927981128999046),(256,1035927981531652230),(257,9408979020801700765858),(258,3712052377868048269411659817984065),(265,118211392823449),(266,16711983273),(269,9482775006496293314710),(270,1148536115768320153),(271,115457101795695841048772687),(272,16712007732),(273,1085498367583903910),(274,102266259734690),(276,7464808182514804135206361469042733),(277,9335137974922853499040),(279,14020088509750529368109),(280,10201538656),(282,126035128795205474451865645),(283,1098981675118133300),(285,105016045478050),(288,1148524020670759074),(290,77380661434358720095813794),(291,1032479775865302696976548560949),(295,886458763716739079472035536943),(297,3456780220052196516919280683034774613589639172),(298,578539513006268212442194661313869657817135),(299,38387564200851427920691238),(300,11363739315200122454036),(302,999917327528419481),(303,16107044928),(304,1035927981732978822),(305,981900731069595794),(306,77380661380303427321823394),(309,104465886789684),(312,131956026753228),(318,96716463916146683206115345),(325,107901130937648173254590514),(330,136902150922352),(336,968374535937269896),(338,2352920464969228040671787516952596),(342,77380661420846272885686447),(343,9408924972109620846761),(344,968361891083739188),(345,11419353195387184428735865348962374615281340629012),(346,12282388532),(347,12550823988),(348,1098976176620339252),(351,7748474768760792842387),(356,7220825055145248243908484553678899),(358,2576175538829649066693219771400258),(359,11363464596172608667668),(360,309519165776233375327597371445),(364,14130714927699797540944),(365,103915862663220),(366,103914923008052),(367,134702859329588),(368,103365100077108),(369,1098981675118002228),(370,106115557187636),(371,106115557072948),(372,1148544913472413903),(373,16712114228),(376,11437260579666835849238),(379,314471831225602389870454767636),(380,134702926586006),(381,122060220391571),(382,7181353014),(383,8191322751510859112615),(384,968387732492722311),(389,7563894739682481840262),(398,16980549684),(400,4828284219529459777915237605325971874923118614),(401,127008962699430),(404,124826092160020613624684570),(405,113945944467105218839371798),(407,77378373745313420347080756),(408,5192915901399372249449100794413210),(414,517249969260299925194123394567616422330397),(418,93696104744499372399779865),(419,9445881515601102069975),(424,77076142267887915081842740),(425,16443547700),(426,16712081587),(427,8486502191233452277913),(428,37783101291044110783127597),(429,139100906020916),(430,1139514621251829917),(431,9298010295745312423989),(432,139100905775156),(433,134698496884788),(434,869281050014056500),(436,1148524020133707828),(437,1153060604707446836),(438,9408979020801700544564),(439,1139514621251829812),(440,77078356138405333248000157),(441,1139536611148628020),(442,1121499671577124916),(443,314474552489441279634735104029),(444,9408663730892552978484),(445,9002812836675132104756),(447,1031422181135917108),(448,67128589932964404224782481017440477216),(452,29231214818158094310440266906184670021275999264785),(453,4686031507602916499503),(455,14093884498193834369118),(457,8191322751509583790132),(460,124807187562548),(463,124805576818740),(466,1135011021691519029),(468,1148522920622260386),(473,96718234826099057001693229),(474,1144019320927789214),(476,124826276857169123924820030),(478,9408924951215812640820),(481,7748672788607977055102741042888751),(486,14093884498193834369086),(489,71335072965966209152745609),(497,1148557007965921332),(500,548888),(501,1139542110049198132),(502,1468220762757849094),(504,1491011),(505,887298196832829572),(506,896305396087570564),(508,80273342496881),(515,8449478064609629872180),(516,125358017388676),(518,57730893922608096234348573),(520,869298643609600052),(524,87971198967860),(525,999917328669073543),(526,69823804943402543954854023),(528,8560325195776425787526),(531,2535568626940816239306471794769940),(532,4787225613019065034863730715017356),(533,968358592548855860),(534,7748766888976957276835357435682910),(535,17181909044),(541,15053020595190753755202),(543,923326993851793540),(544,8117436673482284015668),(545,139101174472756),(546,2535593373953062369972965937037344),(548,1787965339506745350),(549,85771907293237),(550,13577312602189103489072),(551,119860593524899),(553,1031424930250530868),(554,119860593524832),(557,100616455241780),(561,633901772900421572850433499272),(566,106113140965521),(567,38387674710153792818774045),(568,633902378470167539337678536756),(569,114852565098911131977130029),(570,262470492037476332790507159556),(572,14093884494344268242975),(574,8117414155484079988869),(575,124825649582289029129879566),(576,8560325195772399239237),(579,8449478073406662443060),(580,131406069620886),(581,9445872482559699771552),(582,8781650092015765151889),(586,18777495598733614405249227525909217297),(587,1031427681043161140),(598,6420205617060791918644),(602,171559418060985621485493547106140721390246825567769100644532822020),(605,38387896242220013063675951),(608,1139500876215558196),(613,8449455543861774262324),(625,8191336271656999207062),(628,16912449588),(633,137999716352052),(641,116009483796532),(644,16644751446),(645,14020088513050675208252),(649,1080982118807576628),(655,106389641527148872808505361),(657,16913244316),(658,9187347844051558932532),(662,1153061707239350462),(663,13245334269153927553118),(665,9408956492909435781240),(668,83572682702980),(676,77380587593311188155629620),(677,122060220588179),(679,13208440776058035019846),(683,968366838886064180),(684,8449478073406662582324),(688,15436906723),(690,59489565191378213216601385787728773198),(692,59243416400322270162124933),(694,107598678058758090038738980),(696,107599010140684363212816420),(700,9335137994714264338594),(701,9335137996365948010660),(702,1062977070777794724),(704,711647912404721697),(705,131951194325124),(710,134705074331846),(714,2576145825244878819315182056243225),(715,70126220901799928511389849),(716,314474552120375782776435376159),(718,14362550358),(719,2576165632587738844808485624078365),(724,1098994320172810292),(726,1080989263015518304),(729,21103948896836493624020395472378642488),(730,1139516820543406132),(732,9408965508355497402529),(735,90169886089268),(736,8560316189122900320388),(738,1022576255735541137062188507191),(741,1153061708313092311),(748,1015895),(749,9482743479098401587320),(750,106389051208812818512216095),(751,7748766872050815147554488925798470),(752,1098981673104728116),(753,2576145825548512271807736621473830),(754,1135039063399211180),(755,1148524020133937302),(756,14093884494344469569567),(759,881448370989392170525762625604),(761,1040449725516685447),(762,8032775075259130361906439567818796),(765,13429788193594314162220),(767,132506520756388),(770,762607636604166552172183658516),(772,1139536613564719249),(773,633901773896676373163666931885),(776,21103786600415720133422095515993243679),(781,108203030288100962167349295),(789,132506655146191),(791,1148557009375387855),(793,4259929638372505564529667108835480893705797676),(794,945894396807558010311237492819),(797,9372026984762030350542),(798,1144046262788341934),(799,1080995317645107374),(800,633902378470293667067024654493),(801,1144045712428351662),(803,314473646274736963223181254703),(812,9408924973208125710498),(823,7261870192367526728186649626689543),(833,16913186940),(849,2687522940597810392166052726667888137140109344),(876,16107372656),(886,14610384314611744227394),(889,76473561187221734990135458),(891,64985740238497216365363254),(897,1711436585126035516),(899,9335151503865624060082),(906,1153060608667254972),(911,115461676862963292084027486),(914,1720444884026638398),(915,314470018906806646048475709472),(918,16711688304),(928,9408979014205570556066),(940,91819959591047),(942,968389931113570457),(943,1787965337157812228),(944,1153027620096827559),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(949,37781330191917463363649565),(950,855784546461016217),(951,3514653),(952,3547445),(954,824256600089026713),(955,9445872497405053116589),(956,1049456924771401865),(957,3481873),(958,1769972931565568044),(960,7121267466852751392918),(962,1878069767848763421),(963,77078245444448234050519202),(965,19275672069133640936976286897315938316),(966,262470492037476332793191841836),(967,3547421),(968,3383583),(969,3547423),(977,11363487114170745634845),(978,1783483730447679532),(979,14942340130748496445506),(980,1819512527466643500),(981,1842030525603495980),(982,126035018231867610875183154),(984,130568490055422470280331314),(986,1148550411634393254),(987,9445818464106941358256),(991,1139543212245418148),(995,3547447),(996,3350841),(997,2576098772038406225591369034096662),(999,8560329699926614417553),(1002,1144036915731349662),(1005,3547457),(1006,3252569),(1008,968378385771577497),(1009,3318087),(1011,14610298737421724516418),(1017,1035932929870848134),(1019,3514709),(1020,139654150996065),(1021,14362542166),(1025,130857387729111),(1027,3514721),(1031,3416421),(1032,3449189),(1033,3481957),(1036,3121511),(1038,3449191),(1039,3481959),(1047,314474553079768622890031177759),(1050,517249969199427935163387257256507420803110),(1051,3481969),(1052,80273342496864),(1055,124826092412252981700476978),(1061,860288146155643045),(1062,2454463750953809455402135918673952),(1066,38388006967746293205008422),(1067,2576165636215955190224169480749087),(1070,1134992872366907445),(1076,3434472669205577010997255577311419462680887300),(1083,711647912471830561),(1084,125359158239381),(1089,1117012568181407864),(1094,37783396443427600794361876),(1098,702645111263600673),(1101,1335320),(1103,72541452842130601743122578),(1106,968361341327933585),(1113,1157565308946088000),(1114,140202431144086),(1118,725165861937610782),(1119,1824030971037630470),(1121,77380587476226396823011478),(1127,9445872504003733717197),(1132,13208413748962578186278),(1133,76775645027646455489872070),(1148,77380624486820780614983845),(1153,1080982120351137945),(1157,574473699396090096414495113352),(1158,8523395679379461947524),(1160,7748791630851748451635522859499567),(1162,14093884489946423025695),(1165,633901773896676373164203933900),(1166,633902378470253114877692625053),(1168,4464580473187998277652),(1170,9408663734191759048854),(1171,14020097521897922011165),(1174,139104865665144),(1176,139104663568484),(1181,77380661380311127124476073),(1192,1080982120351064196),(1194,1085494518219407493),(1195,633902378470167539338148495518),(1196,9445818460806594437293),(1201,8523125425466923597956),(1207,72845344589573134576918664),(1208,1153054011127603376),(1214,1139516821281816738),(1219,9445881516150992003248),(1220,1144014365272825887),(1234,299616552193046385068060434461),(1236,70124449775646732236947588),(1238,13872496543862660833336),(1239,120410952949910),(1243,1116972980930379896),(1245,140204444623080),(1247,2576175540340363448195508410384416),(1273,9408924967160811716770),(1281,9408924972108614082722),(1284,8228216245156708540552),(1285,981902929958592674),(1292,15089914069593136472110),(1294,1753209),(1295,309504657153562302308401053728),(1296,14093884498194169839678),(1297,14093884498192558907423),(1298,824242854381551737),(1301,140202162249863),(1302,14093884491596093440062),(1304,3383607),(1305,14093884498192760234015),(1306,3416445),(1307,3121505),(1309,1153061708313116883),(1311,106692389477358200485765142),(1312,93696215663658443332821014),(1314,1148536116573626521),(1315,3383679),(1317,38388006990259340922232861),(1318,14020097521898996146268),(1319,115463853326510728799461423),(1320,38388006967746293205008432),(1323,1157562001754161216),(1325,108203214782563847118823494),(1328,309520072839492420532810653728),(1329,1157565308677881920),(1330,1157562001888608320),(1331,869283249036984350),(1332,5645379301272462032926),(1333,314474552489432272435614580767),(1334,140204713124072),(1335,77076953830054865602134148),(1337,127008023134358),(1338,69277555032160),(1339,7932847631706153353351),(1340,1157494381789249600),(1342,36572293687334791633207316),(1343,17181909161),(1344,140749703151670),(1345,1148536114761842847),(1346,3416405),(1347,9003074083391570215081),(1348,115457101755155197662339103),(1353,950348592085876873),(1355,14093884498194169970750),(1356,77380661434362020106969276),(1357,122060220342407),(1361,1035953266741813344),(1362,12544330956260445290516),(1364,2629943),(1367,16712106153),(1370,968374537145360519),(1371,9445818439365111021737),(1372,968383332164452484),(1373,9445881489758954447001),(1374,7748722306209327001313305380241428),(1375,77380587570808036982833302),(1376,9187523502031695700121),(1377,1121523864993710215),(1380,5866771764703841648776),(1382,127557107761288),(1384,3416373),(1385,108203546823956623799140390),(1386,1153060607593439420),(1388,118211594150023),(1389,14093884496544566927454),(1392,314474553190503135476223541328),(1393,1134990675491397656),(1394,8892375584755768656008),(1396,725165861937872960),(1397,725165861937872926),(1399,126035128867289459990429732),(1401,3383655),(1402,14093884494344469831742),(1403,116010759012502),(1404,38387453493345594139607071),(1406,1144045712428294318),(1407,7261652348470038079608838326902822),(1409,36572293687334791498874900),(1412,703187724824897537175839735820),(1413,9408979022454189424813),(1416,11363739317949035880468),(1420,309519165776233357734605922340),(1421,999917328870596761),(1423,720660063086346385),(1424,14093884489946423107615),(1426,2150128559605231334346751075393563),(1427,7084252354570109820981),(1428,2576175539735826751411898984890400),(1429,968361891083747463),(1430,21103847425351937794003856275733217300),(1431,84121766518805),(1432,720662262310830213),(1433,711652310518341665),(1434,96718751334929271772938265),(1435,968374537145335961),(1436,122060220391559),(1438,720662262310944901),(1439,96716463925153882997776413),(1442,11437553318590417379366),(1443,968374535937269895),(1444,1085495067304034440),(1445,14020097521899197399100),(1446,93093376058319117262143508),(1448,314474553264218049226603929629),(1449,2352920464969264934159934936088608),(1450,2352920464969264934159934936055828),(1452,309521886043632799601534566432),(1453,869283245211238424),(1455,869283249036984348),(1456,123314603042287727034376258),(1459,118210788794515),(1461,1044960471164297352),(1465,1157562001888608368),(1467,8855333459677899071624),(1468,11363446580124630417433),(1470,208915598770267),(1471,14093884496544566927422),(1472,1720444882952634419),(1473,136348636741648),(1476,1153061709319880894),(1478,129359674799147903906914324),(1479,84122572750881),(1480,314470926191642825358326612016),(1481,93696104744499372399837215),(1482,14020088513050473963612),(1490,5192928283521582204839591849230480),(1491,13171538285660035973180),(1492,70126220901775185808523398),(1494,138003139313814),(1495,7342628397935618048132),(1498,314470321470415540720478142508),(1502,999917328065093785),(1503,37783433323419794349195284),(1508,87971467567237),(1511,14094316880042885357686),(1512,287221736446443472858439221268),(1513,87971199107205),(1517,7121168376110975983637),(1519,14093884496545103724606),(1522,77380661366797577248817318),(1525,2040037),(1526,3166850113202627131669033295454382120826470417),(1528,122060220317843),(1532,136349643374679),(1535,108203214782563847118823462),(1538,8523422700977695957124),(1540,118211594215559),(1542,70126184071364370066620549),(1544,14020088505352482988085),(1545,1116972981131706488),(1547,14905446628856040955950),(1550,5192928284428571947153069450952824),(1551,725163659088871452),(1552,1148518522240098457),(1554,111225344855152483302244369),(1556,139654620971134),(1557,140202162667727),(1558,9150589481488032718968),(1560,7261716721353888740840251425882213),(1562,15053020599040051101762),(1564,1148557008100139198),(1565,93091014604860055328292869),(1566,7637744768020833730696),(1568,707149264137011296),(1569,2109620692288900960889202582781972),(1570,17181909221),(1572,126035128889807458127323172),(1574,14020088509750529458235),(1575,74961333834901890245099640),(1576,9482747976646218530880),(1577,9408979022453853921468),(1578,93696104730988573517619222),(1579,127008492937426),(1580,761192459464155232),(1582,1148557009375445182),(1590,77077913376038258994585776),(1593,1071984270166999255),(1594,1148550411634622679),(1595,279808000370424893023302664236),(1596,96718751605150747711701024),(1597,108312969494662),(1598,860288145685758111),(1599,118207567093831),(1601,968358042658701408),(1602,62267206873555965695885448),(1604,309519165776233357734404456468),(1606,9335169515514481582200),(1607,9039940542241757790361),(1608,124826276771579287373799446),(1609,93091014645394101443641389),(1611,869299743725289634),(1612,1085494518219407496),(1613,1117025213370474616),(1615,1080986520142839952),(1616,9372080983420290474079),(1617,2941239),(1618,122408425186410819356295234),(1619,1040449725516660871),(1621,314467903286622317148817997871),(1624,111225787599528250737033264),(1626,139101174259764),(1629,2393485284176568275008928950255638),(1630,1044949476517675141),(1631,127557107327109),(1632,163),(1633,127008492937366),(1635,1044960471164190852),(1636,1085495066833854599),(1637,8855482103757121126536),(1638,127557309087877),(1641,77380661420845722727334094),(1642,77380661434356521609445582),(1643,85770296361053),(1644,112713230590085),(1645,122060220588167),(1648,9408965510005369061569),(1649,13577312602188096593959),(1652,122060220457095),(1654,93695551342177711003418671),(1655,968380033428299912),(1657,140202431144134),(1658,1148550411634622662),(1660,14020088513050138124341),(1662,9371914376627323388054),(1665,107598678099293235598630948),(1666,968374535937269908),(1667,428365641083155444199657586746),(1671,108206203191135883687157858),(1672,130872307921278477994967060),(1673,118208238657671),(1674,96717644530288698296041503),(1675,140204444647617),(1678,122060489285782),(1680,122060220211335),(1681,11342110772),(1685,1148557009173881022),(1686,702614322790277145),(1687,16980582593),(1689,16980582641),(1691,1148524020670759033),(1692,968382783818088601),(1695,11400632837986386247736),(1696,92919001432212),(1697,1085463728806461576),(1698,139652943683742),(1699,136353804124257),(1701,118211594543254),(1702,118209782268051),(1705,1148544913002610895),(1710,1026923530653311108),(1711,96717644530285399425548319),(1714,5192928283521582371481575832928444),(1715,1245271),(1717,16712106089),(1718,93091900089111838659616788),(1720,126035018231857714196570165),(1724,15200662117170553880632),(1726,17114833145),(1727,1153061706366836926),(1728,3023169),(1731,1044960467875856455),(1732,1148524020133838998),(1733,1044956623343747208),(1734,11437553318590417379350),(1735,14093884491595690663998),(1737,15680241429891399680048),(1739,93393873465262491872837670),(1741,309517049787010571166598676524),(1742,14020088513049064284205),(1744,131957436235919),(1755,9150292209824074612856),(1756,111225344864159682556985361),(1758,96718234970215894479208465),(1759,111225344855152483302383633),(1760,3833675032247264563819316886568992),(1761,1076464776828543126),(1762,1080995317645164711),(1763,9408884439714182652111),(1765,124826276857169123925016614),(1766,72846340961487382174638257),(1767,21103462059577629325639993877820866582),(1768,824245053740023838),(1769,9335151509363181977757),(1770,7305658334849832960135),(1771,1044962120431427623),(1773,77380661434356521609183406),(1775,2150098845719558045365482201071620),(1776,11363487114170879877149),(1777,6752292051881731285145),(1778,8194885795656482901275589967519776),(1779,73753035317191153525366917),(1785,124807321936022),(1791,196022750313508371283484521473945767444512),(1792,1085495067438268552),(1796,45036951361120873535152157),(1797,132505782591621),(1799,1040449725516931225),(1801,2535603292888877994092713524764704),(1803,1148554807130644630),(1804,626472622282310627745756348604),(1806,115460348697398782632910958),(1808,4685909879623765975069),(1809,4686035998006323879967),(1812,17114800369),(1816,1335393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153a054c1cd05c1 0x3ec49640ed8a5e 0x58627688aa81df 0xd20d6c4ed116d) (w 0x172401a41b18396 0x75624b80348397 0xd20ecc6e70a15 0x144446a41f183e2)) (q (w 0x1ac01a41fb8a1e 0x1b4c0b687fa80d7 0x10f422385208473 0x106063804084b7) (w 0x5ae29e808b02d5 0xd2142c5bd0069 0x350c4ed428d8baa 0x275439a89e110aa))) (q (q (w 0x81c0ef81ed04da 0xf5c1e784e9006a 0x13cc19984430822 0x24018818d05c2) (w 0x264e980d5025a 0x4d429e81e308e9 0x53451188d90262 0x1e3c5798a4713aa)) (q (w 0x1c0443288590826 0x35144ee83930816 0x10bc28c86e508a2 0xf6c03984e9010a) (w 0xcc199844305ce 0x5c08983e905c2 0xd940e088eb13ae 0x4b45af81a302f2)))) (q (q (q (w 0x4044ba871b0d62 0xd2039c0d50252 0x274c039818d839a 0x1d1421740738012) (w 0xf6c50487368383 0xb9c1e7808508c2 0x63417084f30066 0xd94004807313c2)) (q (w 0x354094812d0346 0x1ce10880348013 0x2606a84070011 0x1c0048c590069) (w 0x21605480348013 0x20e2004c0090b39 0x8462ce80090562 0x1e403b83290f19))) (q (q (w 0x1e4c3c7816b029a 0xe54380886510b2 0x25d429689e10dca 0x92c13584f70a02) (w 0x10441e783db028e 0x275c48b833305ca 0x76a0a6c179025e 0x5ae1708c831a82)) (q (w 0x5ac0e3c1c70069 0x53417082e306a6 0x68c5af88870a32 0x844574819d14ce) (w 0xedc08983e90d4e 0x16d4274842b1906 0x167441c80cd009e 0xf6c158414d8012))))) (q (q (q (q (w 0x5344ee842f06ea 0x262ce80091072 0xd202dc05b0069 0x28d452689d30b9a) (w 0x25d41ca83cd10d6 0x14646898a670a4a 0x27844ed80211192 0x277c0e089d50e9e)) (q (w 0x114697842f0442 0x274c2ac8034829b 0xe3c4358a35149a 0x3c20a84e10a4e) (w 0x5ae5af851901fe 0x168c0f9c1f30069 0x107c67e86990912 0x3fc0b589d5194e))) (q (q (w 0x10220b5c71b033a 0x84618084370b8e 0xd424385d5198d 0x276c002800f00ba) (w 0x32120b5c41502d6 0x141b984090602 0xd4135c05d082a 0x13a420a84e11a8a)) (q (w 0x67407f871b02d6 0x11a4629416b8346 0x10ca14fc44307c6 0x31da151c46508be) (w 0x1714430822f16fa 0x203440986550c9a 0x17b4577856b1066 0x30144e989d50aba)))) (q (q (q (w 0x12944ed8035090e 0x44c1f48433091e 0x1b1c3538005001e 0x1694228814d13ba) (w 0x276a117c05d159a 0x15b42b889d518ea 0x2a944e987f51026 0x6f411783fb0ae6)) (q (w 0x12bc0a689dd0d4e 0x1a3c14f84e90d32 0x2b342d28129017e 0x13842a1826300ba) (w 0x3fc26f88b5001a 0x9b41398054829b 0x10441ed83cf0e6a 0x1740a6823700ab))) (q (q (w 0x146434e8bad001e 0x150c131829f09d2 0x1a3c45a800d09c2 0x5ac4f080ff09be) (w 0x48402a414d96be 0x1a3c0078503046e 0xc7414f400f8d3a 0x25d420a814c80ab)) (q (w 0x140b589e106a2 0x10720a6c59d0012 0x73c01a416b8d32 0x16740a68d12839f) (w 0x1a3c2d440098012 0x6841de8020829b 0xae2117c1131136 0x74a131c0cd009e)))))) (q (q (q (q (q (w 0x6ec4b141d385ce 0xa7e08083688377 0x16d215cc74d0a91 0x144a160c0cd009e) (w 0x160a15cccb50572 0xc062ab8d4101aa 0x121c0e68ab9198d 0x1c42ea8cc115ca)) (q (w 0x13b400443298aae 0x6841978440866f 0x1d440fd805702ea 0x3a46a0432f8a0a) (w 0x351427040a98152 0x4742c18ab904d6 0x33bc05481a301aa 0x110c66082b900e2))) (q (q (w 0x28dc28f40a98582 0x234c4478535149a 0x23d44f584e9065e 0x97c0108a150346) (w 0x1c467784870152 0x33041db81530a26 0xca42ce8009066e 0xac44db40218b3a)) (q (w 0x3342f040a99a26 0x54e55c84de81d3 0x9ae4db80ff1252 0xae607a80ff136d) (w 0x101a010c0210069 0xf6c28942c181aa 0x340c0de84f30e6e 0x17b4381885f1022)))) (q (q (q (w 0x35416089eb0d56 0x90422184e90666 0x24a44f98a0d13ee 0x4aa160c1c105ce) (w 0xfd439b8d2107b6 0x137427086950972 0xb9c12082c10572 0x5d446985151252)) (q (w 0xb0622184e90382 0x4ac3ac804304e9 0x10e1ec83db0e52 0x22c23f840b1ba9) (w 0x1ffc51a8703067a 0xfa424e851f1002 0x2832045c5150226 0x68c447808b0c62))) (q (q (w 0x99c136827307ca 0x2eb2045c24b0c2a 0x10c04587351572 0xccc15c843f0d5a) (w 0x234c22184e90822 0x149c49482e70482 0x10ac0e088f50a66 0xb940ba8547028e)) (q (w 0x4a2045c2c10a7e 0x9d2133c0d500ce 0xef45d283d90e52 0x47c0ff84f30126) (w 0x1044032802300c2 0x35400282e70482 0x81e1038034823f 0x9ce279873504da))))) (q (q (q (q (w 0x158434f872f007d 0x75c16f82db03fe 0xf5c0498273039a 0x47c09681a307b6) (w 0x1406a826709aa 0xb042a385430116 0x5d42218411053e 0x70449482e70482)) (q (w 0x22e0f68034807f 0x90409683db17ca 0x104401f863705ce 0x19c06a81c11252) (w 0x13cc39a409389b2 0x2f4c09483db0046 0xb9c12080d50126 0x24a4208803f0c6e))) (q (q (w 0x1a5439a40938382 0xae421f8ca70086 0x14cc0a3842b0126 0xb940ba85470a7e) (w 0xfc31b82e70482 0x10e0e089290822 0x1a2c34b83db06f5 0x27cc0b7873b0e72)) (q (w 0x104401f86370086 0x70449482e70482 0xcdc2ce80210012 0xe6c55b81da807f) (w 0x3a40a383530432 0x13a2021c7470856 0x24e282850f07c6 0x90466a81d302dd)))) (q (q (q (w 0xdb460e825b0a66 0xd8c53c83e300aa 0x24a438d83b709d2 0xd202ac22f0382) (w 0x13344f583fb150e 0x147c4008a851892 0x223c2d281bd017e 0x12bc34c800f0252)) (q (w 0x2ae41518acd0d2a 0x9ac054805d08da 0x15435688d31252 0x24c11780e90a4e) (w 0xcdc2998009007e 0x3fc00280210382 0x840e08a0d0b3a 0x3540424009866e))) (q (q (w 0x14cc004843f001f 0xcdc01081c11252 0x2601f80e90b3a 0x3a40048a9b136d) (w 0x840e0803f001e 0x51a004c59d066e 0x33421582e11aba 0x137c13584150602)) (q (w 0x243478353148a 0x8bc00782b9116a 0xcdc010803f0382 0x22d402140098b3a) (w 0x67411782b9136e 0x2140e08929077a 0x3344db404385c2 0x10e0e0804301aa))))))) (q (q (q (q (q (q (w 0xcc415186590119 0x326c34a8533086e 0x24a41358a9b1572 0x22d4002800d0e8e) (w 0x484135869d01fe 0x3fc45a8145000a 0xfc021800d045e 0x24a400483bd033a)) (q (w 0xcdc2ce80210382 0x1240a684de80ab 0x3fc02a80498252 0x8401f80090086) (w 0x122004c59d066e 0x133c50e402181fe 0x10e5578034807f 0x2fac4e9404985d6))) (q (q (w 0x4b4011858280ab 0x29fc01a402382b2 0xd46918008810b 0x2363a280848013) (w 0x2782049c0970069 0x24a054c4e5011a 0x2a60548093876e 0xfec0d08b770869)) (q (w 0xd3c16584cd11ae 0x21845ca87030cfe 0x340c40a88130fee 0x242c28785ed037a) (w 0x314434789e113de 0x29fc0388aaf0e8a 0x1ad402283b70bae 0x5b410a86450012)))) (q (q (q (w 0x7c04b86d30152 0x7e1768295076e 0x2f2468980b10b05 0x2c641a788d70342) (w 0x1a3c4f7890b037a 0x1c4557874518a2 0x85404b85d714fe 0x5b40228009076e)) (q (w 0xa5432286d30152 0x7e01a801f05da 0x47e07a87790161 0x26120a2c6e50205) (w 0x31c64441479206 0x404540414d869e 0x240fc83f917a6 0x1a3c08f801f052a))) (q (q (w 0x5b43a286e11a2e 0xfe20acc6d30152 0x47c0ac8d131792 0x1d1468b86e10d1e) (w 0xa5436980a902da 0x25dc1668974823f 0xfa45f5890312f2 0x51c17e80450226)) (q (w 0xa54322801f023e 0x47e36980a902da 0x22220a3c53506ed 0xddc42c849d1b96) (w 0x3b44654159828a 0x372c4ea40ed919a 0x3b40a2815910b2 0x1d740ef84df0816))))) (q (q (q (q (w 0x149c1ea85a50612 0x323c1ab86dd0dbe 0x241db86e5012e 0x68c5f58295008a) (w 0x40408f81790342 0x25e36980a902da 0x20dc01a81691849 0x1c0c0a68861037a)) (q (w 0x17b42d3850f069e 0x27bc44989e111ae 0x40470b809713f6 0x2fac14a80450012) (w 0x5b408f81a10346 0x2a0204bc6d30152 0x25d416689850e8a 0x2fac04b897912ee))) (q (q (w 0xfa414a801f05fa 0x1b4c05480450226 0x25e2eb8034803f 0x24c1db8a650109) (w 0x1454381401f803e 0xf6c38b4093869e 0x83401a40a98e1e 0x47e44689de81db)) (q (w 0x6ea0a6c28d0869 0x33820acc4cf035e 0x11542a18dc70d26 0x24ec15785bd08be) (w 0x1d1c2e589171406 0x4040d241698c52 0xd20b6c3e5060a 0x1c4572416982d2)))) (q (q (q (w 0x90c27588ab006a 0x1d1c31485bb0cca 0x277469b89171406 0x5a60b489c1008a) (w 0x1edc6368d7f08a9 0x1cd437a89171406 0xa143a3862902d2 0x16b419189d482d3)) (q (w 0x11520b7c9db0b56 0x2a4c3158175959a 0x16ec48b869909fe 0x6ee0808378834b) (w 0x7062a2854108a9 0x7361a1830d0789 0x36dc2728d131399 0x1b345a888d30342))) (q (q (w 0x2429a801f072a 0x6846898db683a7 0x1f2418d41d7803e 0x4d45c0843b05a6) (w 0x291c5f6814b072e 0x126424987710f1e 0xd3c1bb886510b2 0x6140eb88d3124e)) (q (w 0x2734080846d111e 0x143c0e9898109ca 0x28041db811307d2 0x1ad405f8535003e) (w 0x60445541358012 0x42c0c0cb3311d6 0x34b445541858202 0x21dc2c041d3912a)))))) (q (q (q (q (q (w 0xad455a803483af 0x21d40c9888683b7 0x6440ca88aa83db 0x7be0f780348323) (w 0x282c0e0848d08a9 0x7e609d89170c12 0x9c20ffc6ef1531 0xd2106c53f0a86)) (q (w 0x38c41f9420b8416 0x174c01a42159072 0x50e37c81428433 0x7b2117c5450835) (w 0x2f6c00441918322 0x9ae660857883db 0x162139c6c71481 0xc346f040598332))) (q (q (w 0xa562a182e884eb 0x542030c0610ad1 0x1ab40ec41518746 0xa7e355847283b3) (w 0x18120dcc1b90f01 0x1b1c01e42af8632 0xb063118646807b 0x60a043c26f010d)) (q (w 0x113c05b4183862a 0x28606480a0816f 0x178a137c17d0b3d 0xc543e542cb861a) (w 0x39635980e485b7 0x177a16fc6e50785 0xc3422242e58d92 0xba6212842885cf)))) (q (q (q (w 0x952180c6c30b65 0x169c2b242558d92 0x8162d382048637 0x1a8a020c34f0081) (w 0xa3c01a43298d86 0xa461488034851f 0xd2149c2930069 0xa6401a41c98392)) (q (w 0xa6e14d80348533 0xd2197c5cf0069 0xa7401a43318b86 0xa261448034853b) (w 0xd2143c2870069 0x1c401a406f80de 0x196032803480e3 0xd202fc05f0069))) (q (q (w 0x7ac01a41e983d2 0x7460e8803483d7 0xd2034c0690069 0x83c01a42098412) (w 0x83e35682b2806b 0x532159c0710869 0x484039414d80e2 0xcde1ca82728243)) (q (w 0x226c10a83f50299 0x85629c85830226 0x1bda19cc87315e9 0xbb46a680ed03a2) (w 0xd4614e81a6867b 0x3b418181c9192d 0xd9633085e486af 0x266a1b4c1ef0429))))) (q (q (q (q (w 0xdb612f872d1a66 0x114457801f1321 0xa4c144822486e7 0x21c441082e486eb) (w 0x10f449484e285cb 0x143c6084377888e 0x1824299810886f3 0x284c44780d9142a)) (q (w 0x7346de82f51512 0x20c43ed87c7148e 0x1b3c0c38929107a 0xdee1c282a9061a) (w 0x1e940de844905a9 0xcd40ef81e30416 0x33b45c9827704fe 0x1f1c3b88d5f078a))) (q (q (w 0x1b3c0c386b50fb6 0x9fe1c282a9061a 0xae40e8840500c1 0x285430485330212) (w 0x21cc1bc8a891426 0x1c4197827f10ca 0x1864da8a011252 0x1f442c38a311725)) (q (w 0xa046df8dbd0ca2 0xdec030888f093a 0x186367830d070a 0x10541bcc1ef1a71) (w 0x1c408081291b6e 0xe0e24885dc86f7 0x4921c7c3431ad9 0x12e4537439380e2)))) (q (q (q (w 0x24a44968a451456 0x3ec564439b9426 0x24b446980d100ce 0xe6e50985110736) (w 0xec6038828d086d 0xbd21dec73f1239 0xc0a1e1c3870d9a 0x16c10a430383de)) (q (w 0xf5e0658214879f 0x6846828bd3168e 0x343c27043d98202 0x1c8406c85270cfa) (w 0x1f1c1ca82730602 0x21245238af310a6 0x185c36186a90daa 0x7bc08683088603))) (q (q (w 0xece19f83b2821b 0x104c31d84851999 0x275440181f302b2 0x16ac2d6816f00e2) (w 0x8520b7c6450b4a 0x18ec2428137199a 0x104c40185b70abe 0x40419b8974826f)) (q (w 0xc446bc433781b2 0x40419b89751462 0x31ca1edc6a90d86 0x33f424486990662) (w 0x276c0b783db14e6 0xf7e20981630e36 0x2cfc464835d02bd 0x22c34686f3131a)))))))) (q (q (q (q (q (q (q (w 0x1c9430a82230b36 0x21cc5ef86e513be 0x140418883950fa2 0x28c43e385270faa) (w 0x40419b84db12ea 0x33f425b802f0056 0x19c24f8e0b086a 0x245c0b1871b12aa)) (q (w 0xcde1ef85bb0826 0x320c53981a51219 0x104c0d783df066e 0x127c10841a5922e) (w 0x137c67e88391526 0x846641891716ce 0x58c6a284090299 0x101410843378e36))) (q (q (w 0x1c6c038814d159a 0x572108c5c702c6 0x576199834315d2 0x4b21aec27700e5) (w 0x16b46ff43df95d2 0x8c2658179033e 0x1b1c02789db0042 0x263415a8975062a)) (q (w 0x23ac1c282e10012 0x1a7415a8a4512ea 0x86004898d05c6 0xcc42684050b59) (w 0x2bac0aa8385031a 0x4a42898c8302f2 0x25d4363831500e2 0x245c19980d30376)))) (q (q (q (w 0x144a011c009131a 0x1a9c0c18887033e 0xce004898d13b6 0x25d40dd81c705c1) (w 0x29142d688eb0066 0x8c010868f06a6 0x4a2010c6a7122e 0x221a011c10100e2)) (q (w 0x2bac574819f0306 0x1f1c1c282728067 0x36407d885311d6 0xc4436383930daa) (w 0x19c1ef404f92ea 0xcc02781271906 0x13e011897513b6 0xa54069ccf302e9))) (q (q (w 0x16ac03889d50826 0x13c01041558b4a 0x28744ed81550d4e 0x25d2010c4f11156) (w 0x5540f787590066 0xcc689404f93b6 0x1a740278b3712ea 0x310407f841509be)) (q (w 0x22ac4ed81550042 0x863538a1d09e2 0x19b2019c13d057d 0xcc1ba86670e52) (w 0x320c10a84b909ba 0x10e4185840308ca 0x245c56684a5082a 0x2d9a027c28d00e2))))) (q (q (q (q (w 0x320c10a88b51416 0x382c1d8413d922e 0xc407641839416 0x198c32f85ca8377) (w 0x60c0dd8439006a 0xa340388917027a 0x22ac50e8021009e 0x127c22a413d89e2)) (q (w 0x3fc20a88b50762 0x13c4455804f027a 0xec209ec021143a 0x60e22a8a0b093e) (w 0x18c439d41bb922e 0x104c08082010fe6 0x22d429f86f51812 0x13c0dd84b719e6))) (q (q (w 0x22ac50e8021027a 0xdd4333402189e2 0x4f61c28bd0809f 0x3ec59e84b90429) (w 0x23ac5758a451456 0x4a45618c408377 0xe140bc80e0857f 0x320c4ba8bc90d9e)) (q (w 0x88415f80d90202 0x6ec038809714ea 0x275438d801f131a 0x6ee01089dd008a) (w 0x25d430d820f0171 0x169c12381851036 0xc5c1a185ed006e 0x1574062898d13b6)))) (q (q (q (w 0x1ab43a2874305d6 0x2fac37086df13a6 0x1144ea89d71346 0x277404b8a6d13be) (w 0x83e0dd88ab0042 0x21404b821b0dbd 0xdc2a38180857f 0x1b7c34782eb09ba)) (q (w 0x27544eb89a3012e 0x2fac4e986ab008a 0x25d41898d7d13be 0x1d0c4ed88ab057e) (w 0x2344c642e3810a 0x1382171c2e30627 0x245c50584550a86 0x17c10a43df916a))) (q (q (w 0x137c56684b900d2 0x277410782e287c7 0x27020ddc1bb0042 0xb8e0dd820f9ace) (w 0x841f7c04913b9 0x132426382d087e7 0x6ac0f7848087eb 0x217c072881112ea)) (q (w 0x77c13b883510ca 0x6f40df80ed00e6 0x1c404b83f51912 0x1144ea89d71346) (w 0x7c4c683431382 0xfd671489da81cb 0xb8c0dd83f301ca 0x277402a802113ba)))))) (q (q (q (q (q (w 0x5cc4ef40218042 0xafa010c1bb0042 0x151c51d41bb8202 0x27743ab8a1d148a) (w 0x1a446108974857f 0x88436f80c7071e 0x18543b882bf012e 0xedc381864f10ca)) (q (w 0x23241a485190df6 0x334a171c6450042 0x151c07d86950912 0x1d5c15f8a1d148a) (w 0x1c403942bf93ba 0x15ac04b8277037a 0x218441b881105c6 0x15742f6870310be))) (q (q (w 0x191415f8beb13a6 0x1ab437d8585076e 0x8446483490a32 0xf7c0ad8ab8857f) (w 0x3ec10e84b91526 0x26ec4ee8a1d148a 0x276a0adc28d122e 0x25d215fc15b057e)) (q (w 0x2a0c09482671c12 0x2ae4522869d01f6 0x12e40ab89dd00e2 0x5cc5228547043a) (w 0x245c0ad82bf13be 0x55e47580211192 0x56e2d5815b13b5 0x26ec4e985a713b5)))) (q (q (q (w 0x16940ad89dd17d6 0x16820abc8eb02ae 0x8720adc41703e6 0x1144ee8a1d0826) (w 0x55e475815713aa 0x4a4093806b034d 0x87625480a282e7 0x2752133c13d12e9)) (q (w 0xbd44ee86cf008a 0xaa43d98a3104e6 0x25d413a8385061a 0x5ca139c0d90202) (w 0x55c1398163076e 0x25d215fc0211192 0x55c0be813d0376 0x8446480c70d6a))) (q (q (w 0x13423380a28377 0xa3414e80350872 0x2132171c4a7087a 0x18c4ea837d0d8a) (w 0x129c65f84390f9e 0x1e8a031c9db02aa 0xdf43b88305054e 0x1b1436a884d10a6)) (q (w 0x1ad4031833113aa 0x5541ef80710632 0x69c171826713b6 0x277403883df0256) (w 0x5f40b183b70376 0x55c13980c70d6a 0x8415f844b1192 0x4ac17181a680c7))))) (q (q (q (q (w 0x1ca0ddc07107be 0x10640c681a7053a 0x1c414681bb1906 0x55c0b183b70042) (w 0x1a9c0aa89a48377 0x7bc41c415593b6 0x8c22d80d5019a 0x27740aa89750202)) (q (w 0x232403181bb0092 0x54a031c1570042 0x8dc06a811d0d3a 0x21e208ec0e905c2) (w 0x129c38b8433039e 0x2ae40b983df0546 0x69c08e818d1906 0xc7407480710a26))) (q (q (w 0xd044ef81bb0dde 0x245c03183330692 0x58c1db80211192 0x3944e9406382ae) (w 0x38a45f5804913b6 0x270450e85d913ba 0x3622031c06301cb 0xf7a08ec0fd03de)) (q (w 0xe8c100895901fe 0x7c4ee83a11a6e 0x8020a9c74702d2 0x11540b68acd082a) (w 0x27cc1af853f065a 0x80c11f81a3074a 0x1cc0a983e107ca 0x1c41468987006a)))) (q (q (q (w 0x2aec0b48009122e 0x8020a9c7470536 0x840a941559812 0x54e0728063131a) (w 0x354c198841301a5 0x5d2069c07101ca 0x12dc1988413052a 0x34e03880e501a6)) (q (w 0x121401785b90259 0xf7c22a8c8309aa 0x1a541598acd086e 0xf740904157896e) (w 0x4a40958cd3005a 0x135c2078ab909a6 0x12e434a891702ae 0xf746e2820682af))) (q (q (w 0x4ac669802d0b72 0x103c55c84d30252 0x5a625c869509ae 0x3064ef85190181) (w 0x4ac2f380a912ea 0x7c4ee80091346 0x2a634e868f0d2a 0x25d466988b3023d)) (q (w 0x16ac004810109aa 0x7c4ee89db13aa 0x118a08fc695131a 0x2a4291845d1166) (w 0x1154151811f09c2 0x232406389d513b6 0x26340b484b70012 0x22cc48d40a9922e))))))) (q (q (q (q (q (q (w 0xf7c08089750182 0xcbc054843d04b6 0x268c34a868f02ae 0x7c4ee80091192) (w 0x2a64ea89db131a 0x17ac46c88190e05 0x1cc19782e913a6 0x6e406b828f0106)) (q (w 0x7a420582bd016a 0xf7c26f85e703be 0x8c08e8d89116a 0x146449089750202) (w 0x245c4ef8523069e 0x31c00f89dd0b56 0x94a041c0091192 0x2bc41f8b03064e))) (q (q (w 0x340c25f80d90be2 0x28c44098c430252 0x1ee42ae8017005a 0x2c444e981dd0f66) (w 0x6f419783110552 0x1f84103803512ea 0x3594036826d0666 0x268c69b8ddb1a56)) (q (w 0x33bc47586a913ae 0x232406385ab0d8a 0x22cc3778c2b0012 0x7c4ee80a90106) (w 0x276c03880d313aa 0x844c680e502a6 0xc4469f40af80c6 0xe840de897504b2)))) (q (q (q (w 0x18346ed846b0492 0x85c147877706ce 0x22cc1a38455015e 0x31c0548c2b0106) (w 0x2435480211192 0x16ac362807101ca 0x54c4ed80d313aa 0x18c4c6801f13ba)) (q (w 0x22ac27883ee80c7 0xfd2054c0630107 0x1ae44ef89d3006e 0x62418b80430d6e) (w 0x22ac46489d71346 0xc4c35a804513aa 0x22ac27889dd0152 0x12d2010c02100c6))) (q (q (w 0x153c411881b0f8e 0x149c19d858d0816 0xb0405c83590142 0x1b2418782a9036e) (w 0x17b437286b5018a 0x6aa031c5a70aba 0x157440787ad097e 0x24441c881e48153)) (q (w 0x21ac2c4858b079a 0x1b2430b881b1066 0xb2405440af8dca 0xd64057880f048e) (w 0x17b437286b50d92 0x322205cc5a70aba 0x8a2060c2c50586 0x21ac05786350516))))) (q (q (q (q (w 0x304054881b1066 0x25d409c88eb0172 0x17b42ae85a700c6 0x1a4452b89d30dca) (w 0x25c36f86e117d6 0x275c4d180c50d6a 0x185c0898d671382 0x2754364898d0e5a)) (q (w 0x278427889dd008a 0x13c44ee80490042 0x1384082883880c7 0x18d441f40a99672) (w 0x2e63648af3148e 0x29cc34c833111b5 0x104c47581fd01f6 0x844f08009034a))) (q (q (w 0x18c455801f13ba 0x1c453440c1931a 0x39647580fb01a7 0xc4406089d50602) (w 0x276c0b789e10012 0x22ac4c6801f13ba 0x2bfa060c02100c6 0x10b470e852703be)) (q (w 0x41630b8af3148e 0x274c0ef832f0679 0x185c48b854f0b22 0xf54305411f80e2) (w 0x1a3c3ae825b0372 0x137c67e81e91a8a 0xf6469c84e1175a 0x12520a9c19d0202)))) (q (q (q (w 0x1c5c2f5864d0936 0xdf41c583050d22 0x1c9438f847909ee 0x268c29387d50a9a) (w 0x277c4f086c313ae 0x282c306871082af 0x347434a868f07aa 0x89c0ab8b1b04ba)) (q (w 0x38740f481b912fa 0x103c08f881f10de 0x4a422581530816 0x20c40a289df00e2) (w 0x275430b810510b2 0x6745ad8887034a 0x40448188c908da 0x5bc060897507b2))) (q (q (w 0x1b0c004891713b6 0x18c455801f13ba 0x30601089e1131a 0x129430383d50cd1) (w 0x282c0958643052e 0x152c549839d192e 0x40458d825d1a3a 0x5ea08fc40f0826)) (q (w 0xe5c3c78a47043e 0x1464525886510b2 0x268c5ad80c70206 0x11b444386c313ae) (w 0xd3c4f086e50202 0x7c4ee804b13be 0x241ec88c90c8a 0x47c293841313aa)))))) (q (q (q (q (q (w 0x263403188ab0182 0x4aa081c9170042 0x22ac080810300e2 0x10343ae410380c6) (w 0x40c27084df0a4e 0x1b0c004804b13be 0x844f0801f13ba 0x232408080c10c8a)) (q (w 0x18c455898d07b2 0x278419b80d28097 0x138400280c10042 0x18c45580ff082a) (w 0x23ac56681c08207 0x844f082110b8e 0x1054270805d0182 0x40c03188ab01fe))) (q (q (w 0x3ec4d78e0a80bb 0x16ec4758215199a 0x27840d281af0826 0x7c4ee80090042) (w 0x3044c680631156 0xa6c039410380ba 0x1c033843518f6 0x3044c680631156)) (q (w 0x1c4663400780ba 0x30401089e10422 0x34c03188ab000e 0x18c45580071906) (w 0x17614680c0800f 0x77c1798ca311b1 0xaa4188829b006a 0x7b409240678012)))) (q (q (q (w 0x74453e8c83017e 0xd403981df037a 0x7c4ee80090536 0x2784361806713a6) (w 0x12c4ba80c10042 0x18c455801f13ba 0x102c08189d5131a 0x22ac038805d000e)) (q (w 0xe54072400780c6 0x27840258975000e 0x1e03188ab0042 0x77411282bb06ad) (w 0xd4076828f00da 0x2872025c33103e2 0x22ac00f89dd000e 0x2bda003c98d00c6))) (q (q (w 0x2a8c02ece0f03e2 0x40402e40638202 0xd415d837480bb 0x361c46c4067966e) (w 0x276c146806703be 0x4a402e89d5020a 0x21245798101122e 0xfc4e080630daa)) (q (w 0x274c35283190d86 0xfe01089e1000e 0x287441c81ef166d 0x289415a80d5019a) (w 0x282a01fc03f00c7 0x276c68e84e105c6 0x69c59685ab0a4e 0x245c0a4834104de))))) (q (q (q (q (w 0x2784475838d076e 0x1aa400383190042 0x2ae41bc40c182f2 0x23240658c4101a2) (w 0x2fc02e89d50182 0x245c03181290256 0x1a640128de68183 0x152c2708baf0d1e)) (q (w 0x169429382a71636 0x1b0c4268b2d16aa 0x34e05f86a90632 0x2d4012832f0afd) (w 0x1a7415e84df01ae 0x4341828df30d22 0x307c1a080d306fa 0x4a40958179032e))) (q (q (w 0x844f0891700c6 0x3040b1803f000e 0x10042e38b48804b 0x28740808024807f) (w 0x307c1a0884c804b 0x2322031c6a902f2 0x26bc05b40c1855e 0xfc0b182130382)) (q (w 0x8450e816f13b6 0x18041b28072816f 0x34e0e8857d0f7e 0x276c2d284050872) (w 0x35e0108a1d02de 0x14043728e130855 0x1efc26e85eb13be 0x1c01089e10afa)))) (q (q (q (w 0x374c46440e5896e 0xd0435e85fd0207 0x287c5a989df0666 0x3940de81cf0552) (w 0x10e455c84ab03ae 0xe1c18a8917086a 0x1c4f0802512ea 0x5bc4ed85a50d4e)) (q (w 0x287406b80b70042 0xccc1a0810281cb 0x40e50f8b5313be 0x5f40eb80bb1191) (w 0xaa41088103023f 0x6f40e785750aee 0x27841c38315122e 0x23ac50e80070042))) (q (q (w 0x23ac48b811e8207 0x277c0ae8328823f 0xdd426e857b09fa 0x4fc05e80330d36) (w 0x1c01089e11882 0x245c55c8415096e 0x11bc4644033943a 0x844211811f0066)) (q (w 0x844f08387062a 0x40c4758a1d000e 0x15c1a840338d4e 0xcc094812b00e6) (w 0x1c1db80e50206 0x1694353802512ea 0x28740b789db007e 0x60c06b80b70042))))))))) (q (q (q (q (q (q (q (q (w 0x245c0b789db007e 0x3802019ca1d0042 0x2de48b84551416 0xfc05b84b709bd) (w 0x1ca05eca1d0b8e 0x47c42b82770b8e 0x25d418a8a1d017a 0x23ac01089e1004a)) (q (w 0x35e01980070d4e 0x73c12c80c301d5 0x215c12780d7037a 0x44c4eb88eb023e) (w 0x214c3b887c7099e 0x275405e884915e6 0xfc05b84b714e6 0xcc36a8a1d0b8e))) (q (q (w 0x844f086a70d86 0x944ba8007062a 0x171c01f80b7135e 0x31fc1dc403f943a) (w 0x4da05eca47145a 0x276c05e89d5035e 0xcc36a8849007e 0xe1c18a86c30d4e)) (q (w 0x844f0802512ea 0xdfa019ca1d000e 0x214c3e383c3054e 0xf6c06a86a70daa) (w 0x844f083150d86 0x23ac64180d9000e 0x276a01fca1d01f6 0x10140b7843901a6)))) (q (q (q (w 0x169450e8c830042 0x944ba8033007e 0xb6c0d285be8067 0x2ea401788eb03ae) (w 0x36464180fb0a4e 0x12dc5398c570be6 0x12ac2528435016e 0x16b45518c990826)) (q (w 0x1c01089e10b4a 0xfe019802512ea 0xe1c1958dd705e1 0x1152061c8530f8e) (w 0x29cc27084b70906 0x2b3421b80c301b2 0x104c003802113c2 0xc5401f89ad0662))) (q (q (w 0x274c361802512ea 0x844f080070066 0xb840bc8dc08187 0x34e06a818d025a) (w 0x30605f8c410181 0x18c42680e31bbd 0x364060812502f2 0xaa46c6803d04aa)) (q (w 0x1a941c389d71346 0x214c3b887c710a2 0xc544d6884915e6 0x274c361802512ea) (w 0x844f080070066 0x30c4ea80d301af 0x1a941c38005002e 0x944ba8315007e))))) (q (q (q (q (w 0x1c01989d30d86 0x33f2061c02113c2 0x34e2f9841f02d6 0x276c475833709c1) (w 0x77c06989d5017a 0x212442987c7168a 0x274c3618315135a 0x30c641803f0066)) (q (w 0x1c0128975070e 0x34e20a802113c2 0xa8c55f828d0ea9 0x115428e8ab9198e) (w 0xabc4ef88c90276 0x18c09280bf071e 0x340698163045e 0xe1c36983b7122e))) (q (q (w 0xfc4d688530ee2 0xcc4e986c3062a 0x320c01089e1000e 0x944ba82a90186) (w 0x35c0648c3a801b 0xf2419a8a4f03ce 0x3040928179109a 0x2d1401e8c93001a)) (q (w 0x1a941c389d70552 0x214c3b887c70fb6 0xfc4d68849148e 0x1b0c0128975062a) (w 0x2784003803313a6 0x360618c830042 0xcc44ed80bd13a9 0x33455c8cc7051a)))) (q (q (q (w 0x30c641800d0252 0x245c01f89ad1092 0x25d41c383150d86 0x1c01089e1004a) (w 0x3650e803313a6 0x13443d882a90091 0x1b244398a210dca 0xe1c4ee804513aa)) (q (w 0x9601089e1000e 0x1f741a186ed1695 0x275c4d184f50442 0x44c003802113c2) (w 0x2a5c23d802513ba 0x1f1c51a88731442 0x1144ea86c90f82 0x27841c3800d13ba))) (q (q (w 0x2e3a012c0070042 0x23ac2108599005e 0x3e407e89a91382 0x844f089170202) (w 0x27741108343008a 0x335a019c007001a 0xdf40f78b291882 0x1adc021403d82f2)) (q (w 0x2774031c9df007f 0x1d4c04240bd801a 0x8437d8645017f 0xd2060c007076e) (w 0x276a061c1df04ee 0x277405e80c100fe 0x77c01a407f801a 0x9406182f28193)))))) (q (q (q (q (q (w 0x268c1c382a901e2 0x1c01089e10d92 0x2f406089db0432 0x274c2ae82eb0d42) (w 0x1144ea807f0d72 0x4aa012c00d13ba 0xc1c17c8129007a 0xd0c01289750066)) (q (w 0x1fc34886a105d6 0x278406089db0432 0x344ee80070042 0x34440394025817a) (w 0xc7c15583750f62 0x331c01884348067 0x1cc0ef8ad30816 0x75c1e3403d806a))) (q (q (w 0x58c01e8277053a 0x1c84436881d1ba2 0x7644648033176a 0x86428c84c7097a) (w 0x15742f6829f13b6 0x1b2448b89a30ac6 0x344ee804513aa 0xd0c012830d12ea)) (q (w 0x1c67c84590d5e 0x1fe01089e10dca 0x2ed416285f90add 0x131425e8033107e) (w 0x1c8c27c8517098e 0x217c5238811152e 0x245c4d1807f10b2 0x1abc372855d0d92)))) (q (q (q (w 0x274c08789db0432 0x275401089e117d6 0x1c0128343008a 0x341a019c00d13ba) (w 0xb1c3ba8de3177e 0x14dc41f88eb0556 0x2c6c4e084b10a76 0x291c54b87230a4e)) (q (w 0x157436489171346 0x1a4434786af0dca 0x43c4ed82190dbe 0x844f08beb13a6) (w 0x25d41a1804513aa 0x2d2a03fc007061a 0x1fc3e888590066 0x344ee802113c2))) (q (q (w 0x1abc0038343004a 0x1db41aa89da8067 0xe341dd88eb14a2 0x27841a1803306fa) (w 0x274c02289d50042 0x1c186897517d6 0x18c00689dd004a 0xfba012c00d13ba)) (q (w 0x1b82006c025001a 0x3404140258ea6 0x3405688aa8067 0x1c01089e1070e) (w 0x82a03fc0330552 0x2b60ef8083837a 0x1f1c3b88b4516f2 0x1c9c04b887304ee))))) (q (q (q (q (w 0xaa41c38317145a 0x25c04140bd8c2e 0x2d145bc827703be 0x1f6c3e38771166a) (w 0x2ae2041c2a9062e 0x5c05484dd0972 0x36c06f88eb01b2 0x245c4d183451b1a)) (q (w 0x34455831713ae 0x844f083870d9a 0x275401982a9000e 0x41f640a9808a) (w 0x2b4c2d38477038a 0x185c10581df0596 0xaa418b8b79037a 0x1f4459a8277012e))) (q (q (w 0x2a43e08a3115a2 0x208c4398b7f0cfa 0x1e5405e85270106 0x165460b87630fc6) (w 0xcd44ef8d3313b6 0x275c03f8343067e 0xe1c267800d1156 0xaa4003802113c2)) (q (w 0x277402289d50066 0x169c0fc89d28003 0x77c10082cb04da 0xbb4003802113c2) (w 0x186c319407f93aa 0x7e44e985a7089a 0x1fc10582870c7a 0xb5459c83bf037a)))) (q (q (q (w 0x19c433e852705a6 0x185c1d98b7f145a 0xe3c4ef8d3313b6 0x207c41b87d110e6) (w 0x1f1451887c715a2 0x74c62a80970f82 0x45c08c81810322 0x277402289d50002)) (q (w 0x34455831713ae 0x27841c386cd099e 0xcc15480070042 0x600688ab09e2) (w 0x274a03fc00d0461 0x276c3a98037188a 0xedc01089d71346 0x344558007062e))) (q (q (w 0x275401989df0d5e 0xc40fb4037808a 0x20e01a807303d2 0x28d452d81d91769) (w 0x1f443e9840b15e6 0x10dc18f85f70bf2 0x198c1ba8b590796 0x1b241a186e504ee)) (q (w 0xb3c2058d968153 0x20c0ef81bd086a 0xd0c054803500e6 0x366a054c55d0d92) (w 0x31e413e8b4b0c42 0x1f4c432803d05be 0x2b443b88af3148e 0x1cc0de82cf0f66))))))) (q (q (q (q (q (q (w 0x268c2558663110e 0x2784364831713ae 0x3445580c50042 0xd0c35789d30aba) (w 0x44205ec033000e 0x9dc5ac83cb0ace 0x2a405e84390106 0x245c4d189d30dc2)) (q (w 0x844f086e5062e 0x1144ea80070686 0x344558033018a 0x44ba80370ba2) (w 0x2fac4ef807f13ba 0x2772019c07f13ba 0x3445584f1007e 0x8144e940338066))) (q (q (w 0x27844ef8753188a 0x275400383b70042 0x61401f89db008a 0x44ba80070066) (w 0x25ba01bc07f13ba 0xdc2e880b7053a 0x6144d7807f13ba 0x5e40c0819103a6)) (q (w 0x1c00089750066 0x6006820f001a 0xe1c17b81151975 0x1c4000400d8552) (w 0xde02f80008067 0x2cb202fc0650429 0xaf4293830506fa 0x344ba81070a96)))) (q (q (q (w 0x278402289d50d92 0xdc03488390042 0xc5c000806f0322 0x12435a80c5000e) (w 0xcc45584f113ba 0x41a180628003 0x22ac27889dd0092 0x83c000c0070066)) (q (w 0x984076400d8066 0x212c01a403780e6 0x892031c309060e 0xea415d830903d2) (w 0xaf42f3407f924a 0x18c076408381e6 0x17e40df856a8153 0xd342fc8ba70d5e))) (q (q (w 0x117415640b78d5e 0x180c0ff870f06de 0x91205ec31d0dde 0x146c09d89570282) (w 0x77c59b40c18a7e 0x34e0de8206818b 0x35e146862902b5 0x11c11281c700e5)) (q (w 0xe940a8404783d6 0xf840ce83b481b7 0x85206fc36707ce 0x2e00580110026) (w 0x15f2008c1b304c9 0x822009c1cb039e 0x16c02f4047808e 0x8f4121807281cb))))) (q (q (q (q (w 0x3c6276802081d7 0x18e03181c906d1 0xa24023805f00e5 0x72c02b84ad0072) (w 0xe60e7835304c6 0x1ca02fc0910015 0x2cc2048c07f00c6 0x190400540f38342)) (q (w 0x1bbc39f862f0182 0x22d418582708183 0x84c51580fb0726 0x22d400540f99982) (w 0x36e207ec21301f6 0x146c00841038502 0xef41b8800b0a7e 0x17ba008c73f0c5e))) (q (q (w 0x14c01b410787fa 0x14fc005405381da 0x18c1478120821f 0x404481802300fe) (w 0x8e66080710106 0x4740118c0d0429 0x8e19780710106 0x6c430083d300e5)) (q (w 0x2c29f84b713e6 0xa3414d898712e2 0x40404840638e8e 0x562041c0710106) (w 0xcc403882b3080a 0x24619181f30826 0xa54088cacd04e1 0x104c198807119e6)))) (q (q (q (w 0x5646798e0a822b 0x35c14280710b2e 0x1a6420986290446 0x172c00540d798ea) (w 0x45e317873f017a 0x1e1a08cc2b7046d 0x47610b83ad1b86 0xc1439d863f05fd)) (q (w 0x65c07c411f8612 0x1a5c08e811e81f3 0x47e26c8cd8823b 0x43a090c44910d1) (w 0x1cfc62e862f017a 0x4de19d8c4c821f 0x476660811d0609 0x29209fc343164d))) (q (q (w 0x17e0cc896f00be 0x25bc02f84a30015 0xaac15240a5853a 0x36f46c081028283) (w 0x54627788b6828b 0x7920a9c03f06f6 0x3ec095415799c6 0x35f44c24159832e)) (q (w 0x11245aa415b9302 0x2e4c67681e31432 0x1f9c6f287d11462 0x141c35a8c350f4e) (w 0x61c18682a90a1a 0x1c5a0aec6cf070a 0x14cc15184df0d1e 0x11f415c81090176)))))) (q (q (q (q (q (w 0x131c4478b550666 0xe140ae8619028a 0x45447a89f7030e 0x22dc07c86ef00e2) (w 0xc3401f8a151402 0x14140ad82a909de 0x33040a983f10d6a 0x363c30e82d88213)) (q (w 0xe0438a87a70bd6 0x15542a882f70666 0x141c35a8505098e 0xe1c1868a010a1a) (w 0x220c02c8db6828b 0x23d409d8213114a 0x5140ca8187111e 0xfc4c088b70eaa))) (q (q (w 0xedc084871b09de 0x283202cc15307e2 0xa02cc059007e 0xe1c01d83c51552) (w 0x9340d440038d9a 0x1894392872710e6 0x1b341c3830d0a62 0x78408d84ba8213)) (q (w 0xc341548bb519da 0x1ac09d80a48237 0x6540c3888f11ea 0x30b467e40a582f2) (w 0x5162098cc307c6 0x12dc0af850109b5 0x331c5b58c9b0056 0x104c0488c99029a)))) (q (q (q (w 0xb52015c071051a 0x1f1c3b88b45015a 0x1c9c439814d84ee 0x46c60b8ca50e4a) (w 0xcfc01589f7176a 0x280417b81410666 0xe1c18682a9136a 0x2942638071051a)) (q (w 0x34cc35a84ef116e 0x1414283850d00b2 0xac0608a148057 0x16469983b71302) (w 0x29445b402b9982 0x17c44740598326 0x326c13b82791706 0x54c015405f8276))) (q (q (w 0x15bc0568b448057 0x9dc2ae87c7101e 0x16c42fd887310d6 0x20a441587250e4e) (w 0x50419f8a19176a 0x131c262855105ee 0x169428685070d6a 0xc3432289b51402)) (q (w 0xbda052c071070e 0xe18686b50006 0x20a42d780a502a1 0xc3228a011432) (w 0x17c1e440a5899e 0x28c429a87d111ea 0x209c2d78ced1956 0xe1c05281090f4e))))) (q (q (q (q (w 0x304154830d142a 0x143428386fb1302 0x16432289b51402 0x54c66083b70056) (w 0xccc263813c80b3 0x22dc03085eb1c32 0x1ad41db850509de 0xac2d3893113d6)) (q (w 0x54202fc059141a 0x1bec02f88f50736 0x27dc08a815080bf 0x260202fc05900be) (w 0x17e02f80a582a6 0x21cc39384c70299 0x1e346528d8f0c3a 0x143428386b5182e))) (q (q (w 0xcfc1c3830d0552 0x154c6c940ad866a 0x187c1e487270fae 0x1c42f580ad04f6) (w 0x13bc19988b70e2a 0x141418683870006 0x1d5405289b51402 0xedc267805f142a)) (q (w 0x164506802b0b4a 0x4ec109811080bf 0x22dc47a80ef0176 0x64c0c38b83111e) (w 0x169402c805f032a 0x22ea02cccc10056 0x1adc6b5405f89de 0x234a015c02b00b2)))) (q (q (q (w 0xae01f802b0a22 0x166015850f1425 0x254426c80691599 0x25c02186e10436) (w 0x1c6c01240a5841a 0x2b627788b8804b 0x10c052868f1636 0x194a05dca171306)) (q (w 0x208c41e8bff0186 0x57413f84910c32 0x27b40ac85a711ee 0x13bc45c8beb00e2) (w 0x26e40fd80bb0d9e 0x283c02289f9140a 0x1bc0ac40bb812e 0x61c44888b911ee))) (q (q (w 0x2ea037c1950326 0xedc2878097004a 0xc12012c0590056 0x330463e82250576) (w 0x181c57e804e8177 0xeac1d38c7d094a 0x352c4d783050016 0x42c347869109be)) (q (w 0x330410c80450086 0x260c0628592809f 0x2be41d8830d0816 0x207401e82770cc6) (w 0xcd45da8b2110da 0x1b2447b803b067e 0x564283850d0aba 0x7ec4f68b730d22)))))))) (q (q (q (q (w 0x2fac37086df00e2 0x26e44fc84ef1172 0x9432282190a1e 0x960158059008a) (w 0x4666080110181 0xae44788331b7d 0xf65958b3d0429 0x202cc19f163d)) (q (w 0x2c410a4001804a 0x960388bc91a26 0x2c64c6850f1335 0x3064c684ef1145) (w 0x31600080c39a5e 0x31400384ef15c5 0x371439a40078002 0x31618283090d2e))) (q (q (w 0xb942f4822902ad 0x1b2430b855d1b96 0x3be2d38a470a6a 0x12c6a680691825) (w 0x2772025ccc103e2 0x1c084c8b709de 0x234c0d08024800f 0x44cc80070a22)) (q (w 0xfc058410b93ba 0x1c085801f0002 0x1e4d7800a8003 0x892058ccc10481) (w 0x33044be410b9982 0x46e660836e8223 0x8ea0a0ccc11525 0x33043a0414d9982)))) (q (q (q (w 0x55e660822a82a7 0xe20adccc11571 0x330404140399982 0x2f666080bc8107) (w 0x5a2031ccc100c5 0x3304033415d9982 0x57e660837480cf 0x80a023ccc1008d)) (q (w 0x330403f41699982 0x45e660811680ff 0x1ea087ccc1021d 0x53c192801b08ae) (w 0x1f4c3b783c50296 0x1e145c6828104f6 0x2834530876b0082 0x284c1a086b51402))) (q (q (w 0x1060bf81468037 0x4a46f980b50afd 0x40418283fb09be 0x26043ae810d099a) (w 0x2b6c48a837d0cfe 0x2444fb8617145a 0x23d429a832f0d7a 0x2004542807119de)) (w 0x3dc7ff148e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118205553811509),(1,314466089602744992224726392864),(3,968387183273828502),(4,12953264180),(5,14631420108),(6,96),(7,103364361756724),(8,9408979020803177185437),(9,1085497267937902644),(10,1032486727631527872911997935668),(13,343045836792250741856663195420178744844308),(15,16711688345),(16,2089056),(17,77077876473541811802398873),(18,118208238690457),(21,8438096456904337678648885583290433),(25,1253472),(26,127555161342088),(27,8560325178182092259462),(28,1085493414815014964),(29,4685909879624235917343),(30,64985666469539169401208978),(31,2072825),(32,38388006895676051561898013),(33,2040052),(34,2040039),(35,8560127016499953066036),(36,2039860),(37,614088083364315038831399075893),(38,113260906135695),(39,9372067518257248526495),(40,139654957023358),(41,8560325187529149284488),(42,16710926432),(43,86321931657268),(44,707149264204234897),(45,10268778631),(46,127008022913177),(47,139648178307169),(48,185596552041456859082235800974343663895601427218079775),(49,1148550411500314817),(50,10268778629),(51,72846340889406145347920008),(52,1122437),(53,10268844169),(54,12953460911),(55,76170259442806650841866273),(56,1253513),(57,127555161325704),(61,264169072684882503719669397496347671536409795889954836),(63,140200014872726),(65,77077581258062846158569625),(66,2097401),(67,477902587829124472164515381380),(68,389300641935232441916208542080267184160785),(69,15503581351),(70,17114800321),(72,127008962699417),(73,14020088505352818434077),(75,2040041),(79,7047444454062500708488),(80,31435797993666801236852741),(82,9408961005855448948919),(84,1044935730005196936),(85,38388006967746290789048373),(86,138548666663009),(87,4638727885508245064030480805139944912011493407),(88,140200686117036),(89,76775681921134051743604901),(91,37783433336941040000999469),(92,68625756314934713543938613200231874610),(93,824254400864444566),(94,9445881522748665733172),(95,1144052860529279168),(96,12886147136),(97,139104932266048),(98,633902377990588229915568955542),(100,127555161096231),(102,84122639949876),(103,968361341596360756),(105,96768164429861),(106,84122639835188),(107,1148550411634532505),(109,77078319244919384315232309),(110,38388006895662307666550809),(111,633902076238582025793431773337),(112,309520675531379683284700364822),(114,10268852361),(116,1098981673440272436),(117,130307698565256),(118,127554490237064),(119,320305351912980045539036358937456181776089499176452127),(120,2089081),(121,869281050014056581),(123,106113543643271),(124,9408920459710611824793),(126,1148536116170973337),(129,111225344864159682557124625),(130,8377167535838923441221850459078759),(131,107598678099291036441133133),(132,16644243576),(133,12483674284),(135,9408979020803177168948),(136,139101174472878),(138,1148549861878718617),(139,9408979020804720877620),(140,1098981675722113076),(141,139100905914420),(142,631421964071223009182957887638),(143,8228216243504421150853),(144,4427117169060331327507315328045664531820625924),(154,477891102074458805522647490591),(155,14020088509750529450037),(156,968380035039117471),(157,1139531116677685405),(158,287221736372633977464543240212),(159,864776898751209525),(160,116008745582729),(161,990912328974688415),(162,628948501918118986584067063928),(166,12819341489),(168,136349643374689),(169,1148557008570015937),(170,8486470663287214555303),(171,1139543209829449888),(172,968361341596409992),(173,118210855846020),(174,5172608729671200618800309045764232),(175,16174760113),(176,10201538584),(178,767558489734897465372694536219),(180,1148557009375207613),(184,21104030014092485154350856367713730626),(185,7084261378817768210580),(189,386578382959305066761281567924922548912145),(197,886403455581852662162558214191),(198,11074052148),(213,13134644792563942072388),(214,136349643186200),(215,127008022667411),(216,15369347237),(218,120410952949913),(220,869295345074798742),(225,1315079681447600132),(229,16175145189),(230,96718677547956825695363104),(231,15369281588),(232,15369281669),(234,125906699345972),(237,118209782014004),(238,1026915284114505781),(244,12282355879),(245,11745419399),(247,12282290311),(249,15503515783),(250,2576175539736011313429877187059736),(256,1035927981531652230),(259,96768164659336),(265,118211392823449),(266,9798992004),(270,72845344589564887233036424),(282,126035128795205474451865645),(284,16711860310),(291,1032479775865302696976548560949),(299,38387564200851427920691238),(301,14832754844),(303,16107044928),(305,1098968479300739124),(309,1139543212245393596),(314,1387144423049437213),(319,4828427140117550644139781243108011603847979039),(323,11879702673),(324,16174686383),(326,1974505),(328,11879686289),(329,16174686381),(332,12953460881),(333,16174817457),(336,968374535937269896),(337,130305886830728),(344,968361891083739188),(345,127556637982873),(346,12282388532),(348,9150553418602596302968),(358,2576175538829649066693219771400258),(360,309519165776233375327597371445),(366,103914923008052),(371,309520675531379683284700413984),(380,134702926586006),(381,122060220391571),(382,7181353014),(385,104465887019143),(397,7261909813400660793041611460886606),(398,16980549684),(400,4828284219529459777915237605325971874923118614),(407,1908965),(408,1908967),(412,15938558901715424993342),(419,9445881515601102069975),(425,16443547700),(428,37783101291044110783127597),(429,139100906020916),(430,127554355789873),(432,139100905775156),(433,134698496884788),(437,1153060604707446836),(438,136897520074816),(441,136896043286552),(443,9150584977888606601336),(445,9150553435095673544824),(448,67128589932964404224782481017440477216),(449,106389641527147772424486943),(452,29231214818158094310440266906184670021275999264785),(455,11363757335096324431892),(460,124807187562548),(463,124805576818740),(472,132505111412889),(487,84122438541444),(491,707149264137011332),(500,548888),(501,1139542110049198132),(504,1491011),(524,87971198967860),(531,2535568626940816239306471794769940),(541,15053020595190753755202),(548,1787965339506745350),(549,85771907293237),(553,1031424930250530868),(561,633901772900421572850433499272),(566,106113140965521),(568,633902378470167539337678536756),(574,8117414155484079988869),(581,9445872482559699771552),(608,1139500876215558196),(628,16912449588),(644,16644751446),(649,1080982118807576628),(657,16913244316),(665,9408956492909435781240),(677,122060220588179),(688,15436906723),(701,9335137996365948010660),(702,1062977070777794724),(705,131951194325124),(715,70126220901799928511389849),(718,14362550358),(736,8560316189122900320388),(738,1022576255735541137062188507191),(748,1015895),(749,9482743479098401587320),(762,8032775075259130361906439567818796),(767,132506520756388),(776,21103786600415720133422095515993243679),(781,108203030288100962167349295),(791,1148557009375387855),(801,1144045712428351662),(823,7261870192367526728186649626689543),(833,16913186940),(876,16107372656),(897,1711436585126035516),(899,9335151503865624060082),(906,1153060608667254972),(918,16711688304),(940,91819959591047),(943,1787965337157812228),(944,1153027620096827559),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(951,3514653),(952,3547445),(955,9445872497405053116589),(957,3481873),(958,1769972931565568044),(965,19275672069133640936976286897315938316),(966,262470492037476332793191841836),(967,3547421),(968,3383583),(969,3547423),(978,1783483730447679532),(980,1819512527466643500),(981,1842030525603495980),(986,1148550411634393254),(1005,3547457),(1009,3318087),(1017,1035932929870848134),(1019,3514709),(1020,139654150996065),(1027,3514721),(1031,3416421),(1032,3449189),(1033,3481957),(1038,3449191),(1047,314474553079768622890031177759),(1051,3481969),(1070,1134992872366907445),(1084,125359158239381),(1089,1117012568181407864),(1103,72541452842130601743122578),(1114,140202431144086),(1118,725165861937610782),(1119,1824030971037630470),(1121,77380587476226396823011478),(1127,9445872504003733717197),(1148,77380624486820780614983845),(1153,1080982120351137945),(1162,14093884489946423025695),(1171,14020097521897922011165),(1174,139104865665144),(1176,139104663568484),(1220,1144014365272825887),(1239,120410952949910),(1243,1116972980930379896),(1245,140204444623080),(1247,2576175540340363448195508410384416),(1294,1753209),(1295,309504657153562302308401053728),(1301,140202162249863),(1304,3383607),(1305,14093884498192760234015),(1306,3416445),(1311,106692389477358200485765142),(1314,1148536116573626521),(1315,3383679),(1317,38388006990259340922232861),(1318,14020097521898996146268),(1329,1157565308677881920),(1333,314474552489432272435614580767),(1334,140204713124072),(1337,127008023134358),(1339,7932847631706153353351),(1340,1157494381789249600),(1346,3416405),(1348,115457101755155197662339103),(1357,122060220342407),(1374,7748722306209327001313305380241428),(1375,77380587570808036982833302),(1376,9187523502031695700121),(1377,1121523864993710215),(1382,127557107761288),(1384,3416373),(1386,1153060607593439420),(1388,118211594150023),(1389,14093884496544566927454),(1392,314474553190503135476223541328),(1401,3383655),(1402,14093884494344469831742),(1404,38387453493345594139607071),(1412,703187724824897537175839735820),(1413,9408979022454189424813),(1421,999917328870596761),(1426,2150128559605231334346751075393563),(1431,84121766518805),(1438,720662262310944901),(1445,14020097521899197399100),(1446,93093376058319117262143508),(1448,314474553264218049226603929629),(1450,2352920464969264934159934936055828),(1456,123314603042287727034376258),(1461,1044960471164297352),(1470,208915598770267),(1476,1153061709319880894),(1480,314470926191642825358326612016),(1481,93696104744499372399837215),(1492,70126220901775185808523398),(1494,138003139313814),(1498,314470321470415540720478142508),(1502,999917328065093785),(1511,14094316880042885357686),(1513,87971199107205),(1525,2040037),(1528,122060220317843),(1532,136349643374679),(1544,14020088505352482988085),(1556,139654620971134),(1557,140202162667727),(1558,9150589481488032718968),(1560,7261716721353888740840251425882213),(1564,1148557008100139198),(1565,93091014604860055328292869),(1566,7637744768020833730696),(1575,74961333834901890245099640),(1604,309519165776233357734404456468),(1606,9335169515514481582200),(1608,124826276771579287373799446),(1612,1085494518219407496),(1613,1117025213370474616),(1615,1080986520142839952),(1616,9372080983420290474079),(1621,314467903286622317148817997871),(1624,111225787599528250737033264),(1629,2393485284176568275008928950255638),(1630,1044949476517675141),(1635,1044960471164190852),(1636,1085495066833854599),(1637,8855482103757121126536),(1641,77380661420845722727334094),(1645,122060220588167),(1652,122060220457095),(1654,93695551342177711003418671),(1655,968380033428299912),(1657,140202431144134),(1658,1148550411634622662),(1662,9371914376627323388054),(1665,107598678099293235598630948),(1672,130872307921278477994967060),(1674,96717644530288698296041503),(1685,1148557009173881022),(1689,16980582641),(1699,136353804124257),(1711,96717644530285399425548319),(1720,126035018231857714196570165),(1733,1044956623343747208),(1742,14020088513049064284205),(1744,131957436235919),(1758,96718234970215894479208465),(1766,72846340961487382174638257),(1767,21103462059577629325639993877820866582),(1769,9335151509363181977757),(1804,626472622282310627745756348604),(1808,4685909879623765975069),(1809,4686035998006323879967),(1812,17114800369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x291c30b891501dd 0xfec1ca8abc816b 0xcc402582b31302 0x27ac05a89f70826) (w 0x203c523883700f6 0x1ffc4028807150a 0x2804000855b1002 0x33bc47a85350d6a)) (q (w 0xae2025c10900e2 0x11b4053812d004e 0x127444781a30532 0x233a013c071091e) (w 0x54c00584011b16 0xd9c56a407b865e 0x334c058825b1856 0x2d32053c6ef1872))) (q (q (w 0xd2c044820705de 0x34ac0bd837d07a2 0x163c30a861903be 0x4ac447840b0b12) (w 0x2804000846d09be 0x1c467788f5136a 0x1e4c08480c70d6a 0xaa4405878f0ee2)) (q (w 0x1ffc579861b0d9e 0x1b413680d2816b 0xccc0888b8905ae 0x11743bb87150162) (w 0x136420182a30866 0x42435a80710572 0x230c231406d8a66 0xaa403680b502ba)))) (q (q (q (w 0x157450685a7018e 0x1c41a3807b13d6 0x149c084811513ee 0x202c3b8853308a2) (w 0x4041d080c480db 0x2d601681dc80f7 0x1ec4c0806d0ab5 0x45405385270a86)) (q (w 0x9c0258a1514f2 0x33bc47a817f018e 0x2834469800100e2 0x1bec084899913ba) (w 0x14d45de88f48097 0x2f4c10a406d8a4e 0x1ee07d819d01ee 0x74415c8bf10429))) (q (q (w 0xcbc0388a9b006e 0x202c6888052814f 0x149c299855b159a 0xcbc4c082a9014e) (w 0x9c03880010046 0x2c92011c109141a 0x32c4326838304a2 0x1e3c41b88070296)) (q (w 0x2194430886307fa 0x32240498427037e 0x8c4f585ed0b4e 0x5fc0208a15018e) (w 0x1c40138cef11ea 0x26644da8a010002 0x28341a786af0212 0x23d2011c8d313ee))))) (q (q (q (q (w 0x9c03d8a150082 0x6bc4cc8a0d022a 0x12c50980230212 0xa011c9dd11a6) (w 0x9e1a0818f099e 0x52c6d0812f02ed 0x1dbc07d85470e76 0x1eec47a86ef06fa)) (q (w 0x4f400d8b55142a 0x1ad4063800304ea 0x426782a9061a 0x6e1a0818f0212) (w 0x185c08288310205 0x6c42be40418d92 0x7a420080bb01d6 0x16942d380a913d6))) (q (q (w 0x66c441888f0082 0x388447a8213135e 0x10608480710202 0x12e2a383af0239) (w 0x28a03dc54306ed 0x220c04a8081094e 0x12c0d3829100f6 0x285403f88b5042e)) (q (w 0x240c094844b0082 0x27dc1db8a0d00e2 0x8c00d89810202 0x6e08488d313ba) (w 0x388447a8c2d1779 0xcc408a8acd142a 0x6c209810900e2 0x6e46989dd0046)))) (q (q (q (w 0x81c088802d010d 0x122c0ab83e70246 0x8e14d81a300d6 0x81c0888029013d) (w 0x122c0ab83e70572 0xa6c0d1806b0046 0xa4c040821c8047 0x404150807f034e)) (q (w 0x1ea412582008053 0x4cc09487650896 0x52c06c80e701c6 0x1d43c8876f0112) (w 0x1ecc3dd807700f2 0xb615482d70f16 0xf840ee80050fe5 0x223c016833304d6))) (q (q (w 0x8c06f80c70d6a 0xe545a88a130e9a 0x28044da80011302 0xa6c03981bd006a) (w 0x234c0bf801b051a 0x285429a89f70d92 0x4240388cef11ea 0x4d42ed88f88047)) (q (w 0x4040f481290372 0xd40398a150046 0x23d400d828d0536 0x8e084807119de) (w 0x2c40aa868f1615 0x1d1c0b483e10ec2 0x80400285c0805b 0x18c041802d01b6)))))) (q (q (q (q (q (w 0xa6c03880350046 0x2664084801b051a 0x9c469400593ba 0xa4c3334023942a) (w 0x7a405d86430c0e 0x3ec146807100ce 0x26bc64d88830426 0x3ec10980231302)) (q (w 0x6c50a803b11ea 0x8e46983410212 0x1ebc3af80750505 0xf04116877d0f4a) (w 0xe14099813103c6 0x33b4367834102ca 0x26da013c2a9061a 0x3f417d84a5197a))) (q (q (w 0x1c414685471456 0x52c013814e805b 0x2b44518876f0fa6 0x31c13a87b30f76) (w 0x191450089b50002 0x234c0c783410036 0x1340148882804f 0x404033807b116a)) (q (w 0xb447a80271302 0x42400d828d00e2 0x1401183b713ee 0x7cc5d4400593ba) (w 0xa6c0388073006a 0x50464c40238b76 0x3ec4d78a731936 0x8c4cc4027835e)))) (q (q (q (w 0x3884084801b000a 0x23d44ee88d3142a 0x42400d8005004e 0x1a6464d85968047) (w 0x8c67a87b519e6 0x6c00285bb0826 0x14d430840058212 0x32c072401b830e)) (q (w 0x3ca011c12b024e 0x8c07a82b901ca 0x42400289990342 0x56c1518abe8047) (w 0x2cf464688830196 0x3ec109813b024a 0xc6c4f54029832e 0x192c3f1881d00c2))) (q (q (w 0x2be41c0886d0922 0x14d401d8a890036 0x284c01488f5030e 0xdec4c0830d0156) (w 0x280400084cf00e2 0x1b2430b80050212 0x285401183b70eaa 0x1d9a00dca0d13ba)) (q (w 0x26c04c843b0032 0x78c07181670a56 0x2e4c17a83830ab6 0x1f64518877b100e) (w 0x36f424e87d10fae 0x1b3c18682a90502 0x9200cc385030e 0x644478029833e))))) (q (q (q (q (w 0x1ec45a888308a2 0x8c50089b50002 0x424002837b1302 0x32340708a12805b) (w 0x67c03e847d187a 0x357c6de8277111e 0x32ec51883330fa2 0xb406c82b905ea)) (q (w 0x3e447a8187070a 0x2604154830d0d9e 0x14038837b0046 0x27dc00d8a0d0212) (w 0x2b34627401b93ba 0x49c59e80cb02b6 0x424002819701f6 0xd62fe8dd2805b))) (q (q (w 0xec46638c9b0d7a 0xa3406580d102b6 0x103c1d8404180e2 0x38c3af404b893e) (w 0x12641c4404d81ce 0x28fc648855b0fa2 0x18629a8387030e 0xd64f589310069)) (q (w 0x1eec52387f71579 0xd461d83ff0f66 0x184073804d0892 0xaa450089b509ee) (w 0xccc29a8387061a 0x284c01d8335067e 0x26da01ac6b51c46 0x10e454d840317e2)))) (q (q (q (w 0xd464d88830a9a 0x26040008059111e 0x12c01d83330082 0xb447a8e231426) (w 0x424038800506f6 0xd64ee8a15051a 0x223c24c8af50711 0x11f42ad87d110e6)) (q (w 0xae451f8c910642 0x1e94646803501b2 0xccc19f83351426 0x14d401d8e231956) (w 0x26d40008a15070e 0xc3415481491402 0x23d40c389810d9e 0x1c4002837b005a))) (q (q (w 0x42402589dd051a 0x28d411a85f4806b 0x740f087d3009a 0xb9c07081cd16aa) (w 0x284c1a186af143e 0x61c01a83850022 0xc34367802d11ea 0x1c41bd89810552)) (q (w 0x28044da8001051a 0xedc4ee80050212 0x1ec45a8882800b 0x6c00280228023) (w 0x14d46e7400593ee 0x38c45f8cc68037 0x61c00d838101ce 0x26d4000806d0076))))))) (q (q (q (q (q (q (w 0x42421b848f1402 0xc341c380050826 0x260401688f513ba 0x45402e8023142a) (w 0x42419880710122 0x6a00eca0d000a 0x514247830d01b2 0x28544c08989030e)) (q (w 0x174011804b0762 0x16ec209800101ae 0x1400e802711ea 0x32ea002c9dd0212) (w 0x13bc1b9401b965e 0x8e27788ac803b 0xc421c848f15c2 0xbec2c18069006e))) (q (q (w 0x9e56c86af05da 0x21ac51a8a4d0045 0x1b94013852715b6 0x2e442c402780be) (w 0x1b942d3855d149a 0x22b406e88ec805b 0x17c35782a9005a 0x10c5f5868f004e)) (q (w 0x2b400e8097008a 0xb402a40278186 0x27544f089df0d6a 0x11415480c3004e) (w 0xfc40b88976804f 0x28d4057402d85fa 0x17b405b88e50063 0x169c2ae82cd149a)))) (q (q (q (w 0x1b9401681390046 0x2b402f84cf05fa 0x10c5f58691003a 0x2fa00ec027007e) (w 0xc44754023807e 0x157452685ed016e 0x274c37281390b4e 0x27544f0897513be)) (q (w 0x10c00e8beb0d22 0x9c17e803f0046 0x1200ec045099e 0x741db80bf007e) (w 0x7636c8001000a 0x302011ca630109 0x1400e8027811a 0x862778020805b))) (q (q (w 0x48426185c50f49 0x33b43378771071e 0x1f0440d886510b2 0xd6412380a11822) (w 0x169c2ae85ed05a2 0x1abc1a18beb115a 0x22c445788b90d9e 0x25c53680450042)) (q (w 0xc3417683f10552 0x1400e8001005a 0x32c40de835c805b 0x204441b848f0ad6) (w 0xfec42f88610872 0x17b416880691822 0x22b42c185a70aba 0x2945f58cdb0a96))))) (q (q (q (q (w 0x22bc45c88a10d5e 0x25c53680450042 0x74000802d004e 0x1d4a00ec6d9000a) (w 0x1b7c35b8085003e 0x14c1594021812e 0x6ac68183fb037a 0x163a013c5ed00e2)) (q (w 0x32c420582770192 0x1eac0cf8b611996 0x2df4462834d004a 0x186c09b80930e06) (w 0x204c579883310c2 0x1b3c013880d101e 0x1c408983e912da 0x15742d3898d1326))) (q (q (w 0x2c6a016c25f0bda 0x25c36f868f014a 0xdcc016898e8063 0x7c08980450046) (w 0x1a3c61586a117d6 0x8401880970dbe 0xaa400d813c8047 0x217200dc385061a)) (q (w 0x64448801b0052 0x1b3c13f8817020e 0x260c2d3855d030e 0x283c4f68a0511ee) (w 0xfa402289df13f2 0x1a845f580710226 0x1b7c3478a450d6e 0x8c0108031012e)))) (q (q (q (w 0x61c367801a8033 0x278c47689770037 0xc341c28d148053 0x2044013897911de) (w 0x3044432885f0fb6 0xd0c03880290bda 0x204c4308c108053 0x27544e980270bda)) (q (w 0x6c4bf40278052 0x9c4fa89db11e6 0xc401180190686 0x1a3c3508021148a) (w 0x1c45f580970dbe 0x14000801d008a 0x6e277800c8033 0x225c0fa804f1141))) (q (q (w 0x22ec35784cf1c46 0x1cb44518d331172 0x6400d88ab0c8a 0x142e889bb000a) (w 0x7d4470401d8032 0x2b6401b40219c46 0xb5c51981bd11c6 0x219442c8771148e)) (q (w 0x231409f80c7124e 0x62a011c2a905da 0x3674259878d176a 0x35c440e840b026e) (w 0x21ac43683b1146a 0x220424784930932 0x22f40cf8a6b1466 0xfa4011802502f2)))))) (q (q (q (q (q (w 0x1b944c980710226 0x56a011c9910d92 0x2314013c0cb01a2 0x4a41be85271496) (w 0x40456082f91636 0x1b242ae802312da 0xdb44c8899d131e 0x1c400f8645008a)) (q (w 0x1b7c350868f17d6 0x7d44fc401f8ba2 0x63c001402393f6 0x182014c8d510ba) (w 0xb61c383210672 0x2b0c094801707ad 0x1e9401680d9009a 0x224419f83351956))) (q (q (w 0x67c0018ca111ee 0x524037802502b2 0xfa450b8a050052 0x8c367830d0552) (w 0x1a8426780450226 0x1fe2001c0710dbe 0x44c267800303ea 0x174436f86a11a66)) (q (w 0x13c4774003803e 0x27ec4bc89f91c46 0x235200bcd33008a 0x4a447b8e21004e) (w 0x260c080804f1582 0x1c42e88d33142e 0xdc05980b48047 0x6d456c81290016)))) (q (q (q (w 0x114267802101f6 0x12c5f580710226 0x174436f86a10d1e 0xbe45e78b1a8043) (w 0x216452380210202 0x1a8434786c91696 0xd0c00b85d10dbe 0x1fe400f80030046)) (q (w 0x6400e8e290066 0x27da000c001000a 0x46a340038662 0x411c400593ba) (w 0x600684e5000a 0x32002c5d90471 0x13b4000401789ca 0x6607889e08003))) (q (q (w 0x274200ec0f113dd 0x3c4028401f81e2 0x8e07888ba8043 0x1e07d8213000d) (w 0x22a2000c0010019 0x3340d640278b3a 0xbc1448047042a 0xe641cf811b06b6)) (q (w 0x73c2fe857b0026 0x69a009c0010396 0x33240af87590286 0x1cc07680370016) (w 0x24403885ff00a6 0xe40e581cf0096 0x19401b40298002 0x148c014402d842a))))) (q (q (q (q (w 0x6b400083b70072 0x327a009c0270026 0x4640854029813a 0x3b41b581eb0236) (w 0xbe000805b00e6 0x3c076808b0235 0xbc10a802d00ca 0xa2017c00104c6)) (q (w 0x14c6748437159a 0x144c016807301da 0x98c048832f00e2 0x4c00081cf06a6) (w 0x227a009c1ad004e 0x3ec02b8197019e 0x244cc40278002 0x400984ed116e))) (q (q (w 0x4e5f584ef09ca 0x352014c0010199 0x40e140318002 0xd6000831c8067) (w 0xad201bc00106a5 0x416e40398002 0xfe00083608077 0x46a020c00106c5)) (q (w 0x41cf40438002 0x11e00080ce808b 0x1062025c00107d5 0x4158404d8002) (w 0x1460008452809f 0x1302029c00108e1 0x427440558002 0x176000851280b3)))) (q (q (q (w 0x15a00ac0010029 0x40e740578002 0x26000800880bf 0x632030c00101d1) (w 0x413140638002 0x19e00080bc80cb 0x3a034c00103a9 0x4024400f8002)) (q (w 0x1ae00081da8093 0x45a037c001021d 0x4c00640018002 0x1a0c002892c8027) (w 0x6600c89dc800b 0x22da00fc01f1399 0x13b400640238046 0x144032821480eb))) (q (q (w 0xde009805f006e 0x1ac01b8161116d 0x1465f5801b0026 0x5341034065943a) (w 0xdc02d81ef0606 0x4c034805f0072 0x14403289cd17f2 0x84002401397d6)) (q (w 0x1b344c040058d06 0x15c01e40218d86 0x2daa01bc0fb008e 0x4a4014803102b6) (w 0xe6009828d00e2 0x1cc0228dcd1931 0xae40188063005a 0xe414680ff01ea)))))))) (q (q (q (q (q (w 0xdc47a402d80e2 0x5e40c7818711a6 0x33f412d8712806f 0x18415c815b175a) (w 0x26fc02c4039801e 0x3c14080550666 0xae429a888f00c6 0x4a450688f5033e)) (q (w 0x1c40168027004a 0x26041c38021006e 0x1d44ee88b700ae 0x77c12b89f68043) (w 0x27ac01782070662 0x5ca012c01300e2 0x9401d80630572 0x10401c8043050e))) (q (q (w 0x58c41781a700b2 0x1d5450689eb1302 0x22dc016805d0e36 0x185c00140258026) (w 0x12740ad8b91198e 0x223c01480310502 0x23d407d819b0252 0x27744c08387004a)) (q (w 0xb402e8a0d00e2 0x40a001c013116e 0x27dc44788310c2e 0x30c4209819b15e6) (w 0xc29a806d11ea 0x17450689dd13d6 0xe00988b7005a 0x2b34012800711e9)))) (q (q (q (w 0x169c4fb841300da 0xb450680030b4a 0x26041c389eb00e2 0x844698511116e) (w 0x6c009807513ba 0xc03a89988007 0x1e01882148007 0x40403881290052)) (q (w 0x9645b802180d6 0x142400180750036 0xc00481508007 0x1394024807513ba) (w 0x2f4c1e74003801a 0x2445b400d8256 0x13415c40279332 0xca006c04f001a))) (q (q (w 0x27aa017c7630f2a 0x760018013003a 0x1cc400580530e0d 0x1bc39f862f00ce) (w 0x14ca000c0350002 0x12c134873b023e 0xfc0d38287040e 0xae400780630086)) (q (w 0xc0388a150dde 0x7ac0478a768017 0xa8c43c8e190086 0x56c10a84a70866) (w 0x15c0148031034e 0x1c400580110252 0x4c50a803500ba 0x15841db80010006))))) (q (q (q (q (w 0xc0098a150b0a 0x4a417d80068003 0x151c07d8a9b00e2 0x1403a8a150002) (w 0x6c00180590046 0x67c00a802a8003 0xba002c5ed00ae 0x13242e28b090466)) (q (w 0x6ac68183ff097e 0x1e3c57988110c36 0x1c0c432885910be 0x157400288d30692) (w 0x26043678a010d56 0x7400085ed0a1e 0x340168a0d0b4e 0x273445b801d006e))) (q (q (w 0x13bc001801900ea 0x600b80030032 0xc0b08021003d 0x16278800109ce) (w 0x6c00280250001 0x600b8003003e 0x28544e680d7116d 0x16001800113ee)) (q (w 0x2734000811513ed 0x1d400288b7142a 0xc00c84ef0006 0x12403a89dd09ca) (w 0x26740048c288003 0x9a001c0030002 0x400180f10036 0x92)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h20 h42 h44 h64 h92 h100 h106 h112 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z4156,Z988,Z988⟩,(R u100 Z1750 100),Z2792⟩,⟨⟨Z289,Z3903,Z289,Z289⟩,Z1202,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z548,Z3984,Z548,Z548⟩,Z1384,(R u101 Z2317 101),(R Z3181 u64 64)⟩,⟨⟨Z783,Z4062,Z783,Z783⟩,Z1557,Z2592,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),Z1817,Z2823⟩,⟨⟨Z401,Z3924,Z401,Z401⟩,Z1230,(R u100 Z2044 100),Z2946⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,(R u21 Z1449 21),(R (R Z2377 u106 106) u112 112),(R Z3233 u64 64)⟩,⟨⟨Z815,Z4084,Z815,Z815⟩,Z1586,(R Z2645 u123 123),Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u101 Z1891 101),Z2856⟩,⟨⟨Z465,(R Z3943 u20 20),Z465,Z465⟩,Z1288,(R u42 Z2122 42),(R u121 Z2981 121)⟩,⟨⟨Z654,(R Z4026 u20 20),Z654,Z654⟩,Z1512,Z2421,Z3294⟩,⟨⟨Z903,(R Z4124 u112 112),Z903,Z903⟩,Z1627,Z2682,Z3574⟩⟩,⟨⟨⟨Z178,Z3877,Z178,Z178⟩,(R u85 Z1156 85),(R u101 Z1935 101),Z2901⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,(R Z1335 u92 92),(R (R Z2221 u108 108) u123 123),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z723,Z4044,Z723,Z723⟩,Z1538,Z2537,Z3322⟩,⟨⟨Z954,(R Z4140 u112 112),Z954,Z954⟩,(R Z1654 u92 92),(R u37 (R u21 Z2720 21) 37),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u92 92),Z4160,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z1763 u106 106),Z2796⟩,⟨⟨Z308,Z3911,Z308,Z308⟩,Z1215,(R u101 Z1998 101),(R u57 Z2929 57)⟩,⟨⟨Z556,Z3988,Z556,Z556⟩,(R (R Z1392 u92 92) u123 123),Z2332,Z3193⟩,⟨⟨Z789,Z4066,Z789,Z789⟩,Z1561,Z2615,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u100 Z1850 100),Z2837⟩,⟨⟨Z406,Z3930,Z406,Z406⟩,(R u57 Z1239 57),Z2053,(R u57 Z2950 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4012,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1470,Z2385,Z3245⟩,⟨⟨(R Z828 u112 112),Z4088,(R Z828 u112 112),(R Z828 u112 112)⟩,Z1592,Z2649,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u101 Z1896 101),Z2869⟩,⟨⟨(R u42 Z479 42),(R Z3952 u112 112),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1293,(R u44 (R u42 Z2132 42) 44),(R u57 Z3010 57)⟩,⟨⟨Z671,(R Z4030 u20 20),Z671,Z671⟩,Z1516,(R Z2430 u112 112),Z3301⟩,⟨⟨Z921,Z4128,Z921,Z921⟩,(R Z1631 u64 64),Z2686,Z3587⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3881,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),(R u101 Z1939 101),Z2909⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,Z1339,(R u44 (R u42 Z2227 42) 44),(R u57 Z3112 57)⟩,⟨⟨Z747,Z4048,Z747,Z747⟩,Z1542,Z2562,Z3328⟩,⟨⟨Z967,Z4144,Z967,Z967⟩,Z1659,(R u101 (R u85 Z2746 85) 101),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u92 92),Z4164,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u100 Z1797 100),Z2803⟩,⟨⟨Z335,Z3916,Z335,Z335⟩,Z1220,Z2019,(R u121 Z2934 121)⟩,⟨⟨Z560,Z3997,Z560,Z560⟩,Z1398,(R u42 Z2342 42),Z3206⟩,⟨⟨Z794,Z4072,Z794,Z794⟩,Z1569,Z2619,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R (R u100 Z1865 100) u108 108),Z2841⟩,⟨⟨(R u65 Z434 65),Z3934,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R u57 (R u42 Z2067 42) 57),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z619,Z4016,Z619,Z619⟩,Z1496,Z2390,Z3257⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4095,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1600,(R (R Z2673 u20 20) u36 36),Z3557⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),Z1905,(R Z2883 u64 64)⟩,⟨⟨Z496,Z3957,Z496,Z496⟩,Z1310,(R u44 Z2171 44),(R u57 Z3015 57)⟩,⟨⟨Z701,Z4034,Z701,Z701⟩,Z1525,(R u44 Z2436 44),(R Z3311 u112 112)⟩,⟨⟨Z925,Z4132,Z925,Z925⟩,Z1640,(R u100 Z2690 100),Z3614⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3885,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u57 Z2915 57)⟩,⟨⟨Z539,Z3976,Z539,Z539⟩,Z1362,(R u44 (R u42 Z2239 42) 44),(R u121 Z3137 121)⟩,⟨⟨Z755,Z4052,Z755,Z755⟩,Z1546,Z2567,Z3339⟩,⟨⟨Z971,Z4148,Z971,Z971⟩,(R u37 (R u1 Z1678 1) 37),Z2766,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),Z1808,Z2812⟩,⟨⟨Z377,Z3920,Z377,Z377⟩,Z1225,Z2026,(R u121 Z2942 121)⟩,⟨⟨(R u44 Z578 44),Z4001,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1407,(R u42 Z2348 42),Z3210⟩,⟨⟨Z805,Z4076,Z805,Z805⟩,Z1580,Z2639,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R (R u100 Z1870 100) u108 108),Z2852⟩,⟨⟨(R u65 Z443 65),Z3938,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z2974 121)⟩,⟨⟨Z645,(R Z4020 u20 20),Z645,Z645⟩,Z1504,Z2399,(R Z3262 u123 123)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4099,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1608,Z2678,Z3568⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3873,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1143 21),(R u37 Z1913 37),Z2892⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,Z1314,Z2214,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z718,Z4040,Z718,Z718⟩,Z1532,(R u44 Z2453 44),Z3317⟩,⟨⟨Z930,(R Z4136 u112 112),Z930,Z930⟩,Z1647,Z2700,Z3618⟩⟩,⟨⟨⟨Z262,Z3898,Z262,Z262⟩,Z1190,(R u37 Z1970 37),(R u57 Z2921 57)⟩,⟨⟨Z544,Z3980,Z544,Z544⟩,Z1366,(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4058,Z777,Z777⟩,Z1551,Z2588,Z3380⟩,⟨⟨Z982,Z4152,Z982,Z982⟩,(R u101 (R u65 Z1704 65) 101),Z2771,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1021,Z4157,Z1021,Z1021⟩,(R u100 Z1751 100),Z2793⟩,⟨⟨Z292,Z3905,Z292,Z292⟩,(R Z1205 u20 20),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z550,Z3985,Z550,Z550⟩,(R (R Z1389 u92 92) u123 123),Z2325,(R Z3182 u64 64)⟩,⟨⟨Z785,Z4063,Z785,Z785⟩,Z1558,Z2593,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u100 Z1845 100),Z2824⟩,⟨⟨Z402,Z3925,Z402,Z402⟩,Z1231,Z2047,(R u57 Z2947 57)⟩,⟨⟨(R Z612 u92 92),Z4009,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u21 Z1452 21),(R (R Z2378 u106 106) u112 112),(R Z3234 u64 64)⟩,⟨⟨Z820,(R Z4085 u112 112),Z820,Z820⟩,Z1588,(R Z2646 u123 123),Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3839,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u101 Z1892 101),Z2858⟩,⟨⟨(R u42 Z469 42),Z3944,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1289,(R u42 Z2126 42),(R u57 Z3000 57)⟩,⟨⟨Z660,(R Z4027 u20 20),Z660,Z660⟩,Z1513,Z2425,Z3295⟩,⟨⟨(R Z904 u20 20),Z4125,(R Z904 u20 20),(R Z904 u20 20)⟩,(R Z1628 u64 64),(R u100 Z2683 100),Z3575⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3878,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z2905⟩,⟨⟨Z524,Z3966,Z524,Z524⟩,(R Z1336 u92 92),(R Z2222 u123 123),Z3105⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,Z1539,Z2541,Z3323⟩,⟨⟨Z956,Z4141,Z956,Z956⟩,(R Z1655 u92 92),(R u101 (R u85 Z2736 85) 101),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z4161,Z1038,Z1038⟩,Z1765,Z2797⟩,⟨⟨Z309,Z3913,Z309,Z309⟩,Z1216,(R u101 Z2000 101),(R u121 Z2931 121)⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,(R Z1393 u123 123),(R u42 Z2335 42),Z3199⟩,⟨⟨Z791,Z4069,Z791,Z791⟩,Z1562,Z2616,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u100 Z1851 100),Z2838⟩,⟨⟨(R u1 Z408 1),(R Z3931 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u100 Z2056 100),(R u57 Z2951 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4013,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u85 Z1475 85),Z2386,Z3246⟩,⟨⟨Z830,Z4090,Z830,Z830⟩,Z1596,Z2652,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u101 Z1898 101),Z2875⟩,⟨⟨Z486,Z3953,Z486,Z486⟩,Z1300,(R u42 Z2135 42),(R u57 Z3011 57)⟩,⟨⟨Z694,(R Z4031 u20 20),Z694,Z694⟩,Z1517,(R Z2431 u112 112),Z3303⟩,⟨⟨Z922,Z4129,Z922,Z922⟩,(R Z1632 u64 64),(R u100 Z2687 100),Z3589⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,(R u85 Z1167 85),(R u101 Z1940 101),Z2910⟩,⟨⟨Z532,(R Z3972 u112 112),Z532,Z532⟩,(R Z1340 u92 92),(R u44 Z2233 44),(R u57 Z3117 57)⟩,⟨⟨Z748,Z4049,Z748,Z748⟩,Z1543,Z2563,Z3331⟩,⟨⟨Z968,Z4145,Z968,Z968⟩,(R u37 (R u1 Z1666 1) 37),Z2753,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),Z4165,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1799 100),Z2804⟩,⟨⟨(R Z348 u69 69),Z3917,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1221,Z2020,(R u121 Z2939 121)⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,Z1400,Z2343,Z3207⟩,⟨⟨Z796,Z4073,Z796,Z796⟩,Z1571,Z2620,Z3467⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,(R u21 Z1082 21),(R (R u100 Z1866 100) u108 108),Z2842⟩,⟨⟨(R u65 Z437 65),Z3935,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R u57 (R u42 Z2070 42) 57),(R u57 Z2955 57)⟩,⟨⟨Z621,(R Z4017 u20 20),Z621,Z621⟩,Z1500,Z2391,(R Z3258 u123 123)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4096,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1603,Z2674,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u37 Z1906 37),(R Z2884 u64 64)⟩,⟨⟨Z497,Z3958,Z497,Z497⟩,Z1311,Z2207,Z3052⟩,⟨⟨Z710,Z4035,Z710,Z710⟩,Z1527,Z2437,(R Z3314 u112 112)⟩,⟨⟨Z926,(R Z4133 u112 112),Z926,Z926⟩,Z1641,Z2691,Z3615⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u57 Z2916 57)⟩,⟨⟨Z541,Z3977,Z541,Z541⟩,Z1363,(R u44 Z2242 44),(R u121 Z3138 121)⟩,⟨⟨Z757,Z4055,Z757,Z757⟩,Z1547,Z2583,Z3341⟩,⟨⟨Z972,Z4149,Z972,Z972⟩,(R u101 (R u65 Z1692 65) 101),Z2767,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1064 85),Z1809,Z2813⟩,⟨⟨Z378,Z3921,Z378,Z378⟩,Z1226,Z2027,(R u121 Z2943 121)⟩,⟨⟨Z586,Z4002,Z586,Z586⟩,(R Z1419 u20 20),Z2365,Z3211⟩,⟨⟨Z808,Z4077,Z808,Z808⟩,Z1583,(R Z2641 u123 123),Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3831,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),Z2853⟩,⟨⟨(R u65 Z447 65),Z3939,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u121 Z2976 121)⟩,⟨⟨Z648,(R Z4021 u20 20),Z648,Z648⟩,Z1507,Z2401,(R Z3263 u123 123)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4100,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1611,(R u100 Z2679 100),Z3569⟩⟩,⟨⟨⟨Z175,Z3874,Z175,Z175⟩,(R u21 Z1144 21),(R u101 Z1932 101),Z2893⟩,⟨⟨Z515,Z3962,Z515,Z515⟩,Z1319,(R (R Z2217 u108 108) u123 123),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z719,(R Z4041 u112 112),Z719,Z719⟩,Z1533,(R Z2459 u64 64),Z3318⟩,⟨⟨Z932,(R Z4137 u112 112),Z932,Z932⟩,Z1648,(R u37 (R u21 Z2710 21) 37),Z3619⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3899,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1191,(R u37 Z1972 37),(R u57 Z2922 57)⟩,⟨⟨Z545,(R Z3981 u20 20),Z545,Z545⟩,Z1367,Z2299,Z3158⟩,⟨⟨Z779,Z4059,Z779,Z779⟩,Z1552,Z2589,Z3395⟩,⟨⟨Z983,Z4153,Z983,Z983⟩,Z1712,Z2777,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z4158,Z1022,Z1022⟩,(R u100 Z1754 100),Z2794⟩,⟨⟨(R Z297 u69 69),Z3908,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨Z551,Z3986,Z551,Z551⟩,(R (R Z1390 u92 92) u123 123),Z2329,Z3183⟩,⟨⟨Z786,Z4064,Z786,Z786⟩,Z1559,Z2594,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1847 100),Z2826⟩,⟨⟨Z404,Z3926,Z404,Z404⟩,Z1232,(R u100 Z2049 100),(R u57 Z2948 57)⟩,⟨⟨(R Z613 u108 108),Z4010,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u21 Z1461 21),(R (R Z2381 u106 106) u112 112),(R Z3235 u64 64)⟩,⟨⟨(R Z825 u112 112),(R Z4086 u112 112),(R Z825 u112 112),(R Z825 u112 112)⟩,Z1589,Z2647,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u101 Z1894 101),Z2859⟩,⟨⟨(R u42 Z475 42),Z3946,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1290,(R u44 (R u42 Z2128 42) 44),(R u57 Z3001 57)⟩,⟨⟨(R Z666 u69 69),(R Z4028 u20 20),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1514,Z2426,Z3297⟩,⟨⟨(R Z906 u20 20),Z4126,(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1629 u64 64),Z2684,Z3577⟩⟩,⟨⟨⟨Z181,Z3879,Z181,Z181⟩,(R u85 Z1158 85),(R u101 Z1937 101),Z2907⟩,⟨⟨Z528,Z3967,Z528,Z528⟩,(R Z1337 u92 92),(R u44 (R u42 Z2224 42) 44),(R u57 Z3106 57)⟩,⟨⟨Z736,Z4046,Z736,Z736⟩,Z1540,Z2551,Z3325⟩,⟨⟨(R Z957 u20 20),Z4142,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u92 92),Z4162,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R Z1787 u36 36),Z2799⟩,⟨⟨Z331,Z3914,Z331,Z331⟩,Z1217,Z2009,(R u121 Z2932 121)⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,Z1395,(R u42 Z2340 42),Z3202⟩,⟨⟨Z792,(R Z4070 u112 112),Z792,Z792⟩,Z1563,Z2617,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1079 21),(R u100 Z1854 100),Z2839⟩,⟨⟨(R u1 Z411 1),Z3932,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1245 57),(R Z2061 u112 112),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4014,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u85 Z1478 85),Z2388,Z3247⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4092,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1597,Z2658,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u101 Z1901 101),(R Z2880 u64 64)⟩,⟨⟨Z488,Z3954,Z488,Z488⟩,Z1302,(R u42 Z2142 42),(R u57 Z3012 57)⟩,⟨⟨Z695,(R Z4032 u20 20),Z695,Z695⟩,Z1518,(R Z2432 u112 112),Z3305⟩,⟨⟨Z923,Z4130,Z923,Z923⟩,Z1634,Z2688,Z3602⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3883,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1168 85),(R u101 Z1941 101),Z2911⟩,⟨⟨Z534,Z3973,Z534,Z534⟩,Z1341,(R u44 (R u42 Z2235 42) 44),(R u57 Z3118 57)⟩,⟨⟨Z749,Z4050,Z749,Z749⟩,Z1544,Z2565,Z3333⟩,⟨⟨Z969,Z4146,Z969,Z969⟩,(R u37 (R u1 Z1672 1) 37),Z2764,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4166,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u100 Z1800 100),Z2806⟩,⟨⟨(R Z352 u69 69),Z3918,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,Z2021,(R u121 Z2940 121)⟩,⟨⟨(R u44 Z569 44),(R Z3999 u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1401,Z2345,Z3208⟩,⟨⟨Z797,Z4074,Z797,Z797⟩,Z1572,Z2626,Z3488⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,(R u21 Z1083 21),(R (R u100 Z1868 100) u108 108),Z2849⟩,⟨⟨(R u65 Z440 65),Z3936,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),(R u57 (R u42 Z2074 42) 57),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z622,(R Z4018 u20 20),Z622,Z622⟩,Z1501,Z2392,(R Z3259 u123 123)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4097,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1605,Z2675,Z3564⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,(R u21 Z1141 21),(R u37 Z1908 37),(R Z2885 u64 64)⟩,⟨⟨Z499,Z3959,Z499,Z499⟩,Z1312,Z2209,(R Z3074 u64 64)⟩,⟨⟨Z711,Z4036,Z711,Z711⟩,Z1529,(R u44 Z2446 44),(R Z3315 u112 112)⟩,⟨⟨Z927,(R Z4134 u112 112),Z927,Z927⟩,Z1642,(R u100 Z2692 100),Z3616⟩⟩,⟨⟨⟨Z258,Z3895,Z258,Z258⟩,Z1180,(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨⟨Z542,Z3978,Z542,Z542⟩,Z1364,(R u44 (R Z2248 u36 36) 44),(R u121 Z3143 121)⟩,⟨⟨Z760,(R Z4056 u112 112),Z760,Z760⟩,Z1549,Z2586,Z3375⟩,⟨⟨Z979,Z4150,Z979,Z979⟩,(R u101 (R u65 Z1698 65) 101),Z2768,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z1810,Z2814⟩,⟨⟨Z399,(R Z3922 u20 20),Z399,Z399⟩,Z1227,Z2031,(R u121 Z2944 121)⟩,⟨⟨Z592,Z4003,Z592,Z592⟩,(R Z1420 u20 20),Z2375,Z3231⟩,⟨⟨Z809,Z4078,Z809,Z809⟩,Z1584,(R Z2642 u123 123),Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u101 Z1889 101),Z2854⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,(R u121 Z1277 121),(R u44 (R u42 Z2118 42) 44),(R u121 Z2977 121)⟩,⟨⟨Z650,(R Z4024 u20 20),Z650,Z650⟩,Z1510,Z2402,Z3291⟩,⟨⟨Z883,Z4101,Z883,Z883⟩,Z1617,Z2680,Z3570⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3875,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1145 21),(R u101 Z1933 101),Z2894⟩,⟨⟨Z518,(R Z3963 u20 20),Z518,Z518⟩,Z1331,(R (R Z2219 u108 108) u123 123),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨Z720,Z4042,Z720,Z720⟩,Z1536,(R u57 Z2490 57),Z3319⟩,⟨⟨Z934,(R Z4138 u112 112),Z934,Z934⟩,Z1652,(R u37 (R u21 Z2716 21) 37),Z3620⟩⟩,⟨⟨⟨Z284,(R Z3900 u20 20),Z284,Z284⟩,Z1196,(R u37 Z1974 37),(R u57 Z2923 57)⟩,⟨⟨Z546,(R Z3982 u20 20),Z546,Z546⟩,Z1378,(R u101 Z2304 101),(R Z3179 u64 64)⟩,⟨⟨Z780,Z4060,Z780,Z780⟩,Z1553,Z2590,Z3401⟩,⟨⟨Z985,Z4154,Z985,Z985⟩,(R u42 Z1729 42),Z2790,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u92 92),Z4159,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1757,Z2795⟩,⟨⟨(R Z298 u69 69),(R Z3909 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z554,Z3987,Z554,Z554⟩,(R (R Z1391 u92 92) u123 123),(R u42 Z2330 42),(R Z3184 u64 64)⟩,⟨⟨Z787,Z4065,Z787,Z787⟩,Z1560,Z2601,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u100 Z1848 100),Z2829⟩,⟨⟨Z405,Z3927,Z405,Z405⟩,Z1235,(R u100 Z2050 100),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4011,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u21 Z1462 21),Z2382,(R Z3236 u64 64)⟩,⟨⟨(R Z827 u112 112),Z4087,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1591,Z2648,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u101 Z1895 101),Z2863⟩,⟨⟨(R u42 Z478 42),Z3951,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1291,(R u44 (R u42 Z2130 42) 44),(R u57 Z3003 57)⟩,⟨⟨(R Z668 u69 69),(R Z4029 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1515,Z2427,Z3299⟩,⟨⟨Z920,Z4127,Z920,Z920⟩,(R Z1630 u64 64),(R u100 Z2685 100),Z3579⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3880,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1159 85),(R u101 Z1938 101),Z2908⟩,⟨⟨Z529,Z3968,Z529,Z529⟩,(R Z1338 u92 92),(R u44 (R u42 Z2226 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z742,Z4047,Z742,Z742⟩,Z1541,Z2554,Z3327⟩,⟨⟨(R Z959 u20 20),Z4143,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z1658 u92 92),(R u101 (R u85 Z2745 85) 101),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u92 92),Z4163,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u100 Z1796 100),Z2802⟩,⟨⟨Z332,Z3915,Z332,Z332⟩,Z1219,Z2011,(R u121 Z2933 121)⟩,⟨⟨Z559,Z3992,Z559,Z559⟩,Z1397,(R u42 Z2341 42),Z3205⟩,⟨⟨Z793,Z4071,Z793,Z793⟩,Z1566,Z2618,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u100 Z1856 100),Z2840⟩,⟨⟨Z429,Z3933,Z429,Z429⟩,(R u57 Z1248 57),Z2064,(R u57 Z2953 57)⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,(R u85 Z1487 85),Z2389,Z3251⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4094,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1598,(R (R Z2672 u20 20) u36 36),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64)⟩,⟨⟨Z491,Z3956,Z491,Z491⟩,Z1309,Z2170,(R u57 Z3014 57)⟩,⟨⟨Z697,(R Z4033 u20 20),Z697,Z697⟩,Z1519,(R Z2433 u112 112),Z3308⟩,⟨⟨Z924,Z4131,Z924,Z924⟩,Z1635,(R u100 Z2689 100),Z3613⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3884,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1169 85),Z1957,(R u57 Z2914 57)⟩,⟨⟨Z536,Z3974,Z536,Z536⟩,Z1349,(R u44 (R u42 Z2236 42) 44),(R u121 Z3132 121)⟩,⟨⟨Z751,Z4051,Z751,Z751⟩,Z1545,Z2566,Z3337⟩,⟨⟨Z970,Z4147,Z970,Z970⟩,(R u37 (R u1 Z1677 1) 37),Z2765,Z3680⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R u85 Z1060 85),Z4167,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u100 Z1801 100),Z2811⟩,⟨⟨Z353,Z3919,Z353,Z353⟩,Z1223,Z2025,(R u121 Z2941 121)⟩,⟨⟨(R u44 Z572 44),(R Z4000 u112 112),(R u44 Z572 44),(R u44 Z572 44)⟩,Z1406,(R u42 Z2346 42),Z3209⟩,⟨⟨Z804,Z4075,Z804,Z804⟩,Z1573,Z2630,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1086 21),(R (R u100 Z1869 100) u108 108),Z2850⟩,⟨⟨(R u65 Z441 65),Z3937,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨⟨(R Z643 u5 5),(R Z4019 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1503,Z2394,(R Z3260 u123 123)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4098,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1606,(R u100 Z2676 100),Z3566⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,(R u21 Z1142 21),(R u37 Z1912 37),Z2889⟩,⟨⟨(R Z510 u106 106),Z3960,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1313,Z2211,Z3089⟩,⟨⟨Z713,Z4037,Z713,Z713⟩,Z1530,(R u44 Z2448 44),(R Z3316 u112 112)⟩,⟨⟨Z929,(R Z4135 u112 112),Z929,Z929⟩,Z1646,(R u100 Z2693 100),Z3617⟩⟩,⟨⟨⟨Z261,Z3897,Z261,Z261⟩,Z1182,(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨⟨Z543,Z3979,Z543,Z543⟩,Z1365,Z2276,(R u121 Z3144 121)⟩,⟨⟨Z776,Z4057,Z776,Z776⟩,Z1550,Z2587,Z3378⟩,⟨⟨Z980,Z4151,Z980,Z980⟩,(R u101 (R u65 Z1703 65) 101),Z2770,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),Z1811,Z2815⟩,⟨⟨Z400,Z3923,Z400,Z400⟩,Z1228,(R u100 Z2043 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z596,Z4004,Z596,Z596⟩,Z1447,(R (R Z2376 u106 106) u112 112),(R Z3232 u64 64)⟩,⟨⟨Z814,Z4083,Z814,Z814⟩,Z1585,(R Z2644 u123 123),Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u101 Z1890 101),Z2855⟩,⟨⟨Z459,Z3941,Z459,Z459⟩,(R u121 Z1280 121),(R u44 (R u42 Z2119 42) 44),(R u121 Z2979 121)⟩,⟨⟨Z651,(R (R Z4025 u20 20) u112 112),Z651,Z651⟩,Z1511,Z2420,Z3292⟩,⟨⟨Z901,Z4102,Z901,Z901⟩,Z1620,(R u100 Z2681 100),Z3572⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3876,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1154,(R u101 Z1934 101),Z2895⟩,⟨⟨Z520,Z3964,Z520,Z520⟩,Z1332,(R (R Z2220 u108 108) u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z722,Z4043,Z722,Z722⟩,Z1537,(R u121 Z2516 121),Z3321⟩,⟨⟨Z936,(R Z4139 u112 112),Z936,Z936⟩,(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37),Z3644⟩⟩,⟨⟨⟨Z288,Z3901,Z288,Z288⟩,Z1197,Z1983,(R u57 Z2924 57)⟩,⟨⟨Z547,Z3983,Z547,Z547⟩,Z1381,(R u101 Z2313 101),(R Z3180 u64 64)⟩,⟨⟨Z781,Z4061,Z781,Z781⟩,Z1554,Z2591,Z3424⟩,⟨⟨Z986,Z4155,Z986,Z986⟩,(R u42 Z1732 42),Z2791,Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
