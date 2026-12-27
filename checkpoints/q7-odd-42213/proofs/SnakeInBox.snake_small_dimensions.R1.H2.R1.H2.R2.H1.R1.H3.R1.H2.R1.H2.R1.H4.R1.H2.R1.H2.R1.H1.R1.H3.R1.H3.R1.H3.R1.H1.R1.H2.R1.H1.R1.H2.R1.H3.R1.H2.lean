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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 1053962173398220994) (lf 132507192107241)) (node (node (lf 96217938927759) (lf 139648580960286) (lf 96217938927759) (lf 96217938927759)) (lf 33538930286629) (lf 761925) (lf 8121147449)) (node (node (lf 87421711769747) (lf 13087801408) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 17248805073) (lf 17249050873)) (node (lf 811043) (lf 35738222010417) (lf 15638241449) (lf 3440961))) (node (node (node (lf 10000343173) (lf 139647641436176) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 15906480269) (lf 1007735)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680295) (lf 991257) (lf 16980598971)) (node (node (lf 103914654638235) (lf 16107724912) (lf 103914654638235) (lf 103914654638235)) (lf 103915996946589) (lf 57731139018789) (lf 3326211)) (node (lf 99517413499013) (lf 1153027620231053472) (lf 62129722662957) (lf 3490133))) (node (node (node (lf 9597689991) (lf 16107044888) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126800) (lf 16040714439) (lf 2056371)) (node (node (lf 29139004497941) (lf 1376363) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 16980353243) (lf 139104127525053)) (node (node (lf 86441664369572614550765582) (lf 15301697636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956079) (lf 108203214782563847118798886) (lf 3490077)) (node (lf 127005875364007) (lf 125907840311429) (lf 8855504637150434525356) (lf 3539303))) (node (node (node (lf 11342520453) (lf 136349911810076) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 16174948557) (lf 16980582645)) (node (node (lf 84023517438318590189256710) (lf 136351522422836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819325083) (lf 17114587355) (lf 140203773386943)) (node (node (lf 35736342749201) (lf 16912449643) (lf 35736342749201) (lf 35736342749201)) (lf 105015911309471) (lf 66528037642341) (lf 3391797)) (node (lf 1417379) (lf 14027382921) (lf 140203907735727) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 6241755205) (lf 141303419347121)) (node (node (lf 927828394321764486) (lf 12080930868) (lf 927828394321764486) (lf 927828394321764486)) (lf 93091568007182266614972436) (lf 12544308438262308438036) (lf 17181909236)) (node (node (lf 120407060603027) (lf 12885778496) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 140752388325584) (lf 17249050817)) (node (lf 1859747) (lf 11806208975238779502624) (lf 16712016041) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1335320) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 6376005711) (lf 1007699)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 93696104703966975552176150) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 6936696433977169445004) (lf 16913031292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7084401006900703232156) (lf 107598678058756990325784612) (lf 3547567)) (node (lf 8412490009117514285188) (lf 680003) (lf 68726792429613) (lf 3318163))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 16040714383) (lf 1126034062429536434)) (node (node (lf 3557007381) (lf 16912810108) (lf 3557007381) (lf 3557007381)) (lf 66524816023605) (lf 14832738461) (lf 9445872513899808129212)) (node (node (lf 105014032031887) (lf 138553766936676) (lf 105014032031887) (lf 105014032031887)) (lf 69823216672815) (lf 131407277777095) (lf 3522847)) (node (lf 8486322024707295297670) (lf 14430101703) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 42333143965709) (lf 11275583518) (lf 42333143965709) (lf 42333143965709)) (lf 3959873587) (lf 1974481) (lf 16980549813)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026805) (lf 14967038111) (lf 1153061708313116862)) (node (node (lf 88521357631633) (lf 136355548954736) (lf 88521357631633) (lf 88521357631633)) (lf 140200551833775) (lf 128108608659625) (lf 3522869)) (node (lf 1532079) (lf 1044949476048404616) (lf 140203773255855) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 100065222246416) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 82209907429036952849072136) (lf 1335363) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 846776247694688404) (lf 122060220809414) (lf 2056315)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 140752388227232) (lf 17248952513)) (node (lf 10773132750418740527108) (lf 106115691421857) (lf 1007723) (lf 3195211))) (node (node (node (lf 13221798021) (lf 12885426200) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 5302181903) (lf 679987)) (node (node (lf 12013723795) (lf 12080971828) (lf 12013723795) (lf 12013723795)) (lf 104465887019174) (lf 1810525) (lf 14020088513050675216444)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 9003074085041039229124) (lf 3277079)) (node (lf 56628540137479) (lf 1728707) (lf 132507057823917) (lf 3424613))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 62127843418129) (lf 991349)) (node (node (lf 85771907383428) (lf 12080144436) (lf 85771907383428) (lf 85771907383428)) (lf 4094124083) (lf 1826911) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104918) (lf 131956831289446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 1071984270166999206) (lf 3162411)) (node (lf 1044931881915957412) (lf 14430036103) (lf 69826572574767) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 1728595) (lf 8121147479)) (node (node (lf 819742003734659206) (lf 126456051843126) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723570860061) (lf 140202699612375) (lf 141304359002305)) (node (node (lf 12953329823) (lf 139654620758136) (lf 12953329823) (lf 12953329823)) (lf 9371810785588751548590) (lf 16712016103) (lf 3473719)) (node (lf 3288703013) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 126453501706256) (lf 4630618117) (lf 4630618117)) (lf 4228243495) (lf 15906480325) (lf 974965)) (node (node (lf 7674566190327676371080) (lf 15302156388) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857884217955877012) (lf 999917328870719638) (lf 8523833435)) (node (node (lf 51131384602653) (lf 15435874371) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472885) (lf 15504023779) (lf 3227907)) (node (lf 125905692598437) (lf 106115557105825) (lf 2056427) (lf 3342667))) (node (node (node (lf 4764803079) (lf 15301640216) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 14966989007) (lf 2007251)) (node (node (lf 29138736029715) (lf 1597608) (lf 29138736029715) (lf 29138736029715)) (lf 855784546461073558) (lf 6241755165) (lf 139105067180253)) (node (node (lf 34636696870935) (lf 136353804124246) (lf 34636696870935) (lf 34636696870935)) (lf 35738356211759) (lf 9003074083391570215076) (lf 3490073)) (node (lf 127005338443943) (lf 6778560517) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 9731907719) (lf 125354795368476) (lf 9731907719) (lf 9731907719)) (lf 106114751733905) (lf 14027448465) (lf 8389566517)) (node (node (lf 30238247673875) (lf 126455917625396) (lf 30238247673875) (lf 30238247673875)) (lf 12685107379) (lf 69825364418591) (lf 14093884494345342271550)) (node (node (lf 18144022470681) (lf 16107044971) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117047) (lf 1908841) (lf 3309867)) (node (lf 1044931881915941000) (lf 127008023044231) (lf 140203907735783) (lf 3391859))) (node (node (node (lf 918828892453707908) (lf 10604077086) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482805) (lf 14430134419) (lf 8523800631)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 140202699579551) (lf 17249067249)) (node (lf 864779649745649808) (lf 35738356260921) (lf 16175145189) (lf 3178813)) (node (lf 3020201997) (lf 1695939) (lf 13577312605488510992432) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1679437) (lf 141303419363565)) (node (node (lf 113810124972175) (lf 1376291) (lf 113810124972175) (lf 113810124972175)) (lf 93089501971846011145191444) (lf 761877) (lf 8121032761)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 68723570745373) (lf 14966988961) (lf 141304224751809)) (node (lf 1351843) (lf 96716463925156082222497824) (lf 16712081641) (lf 3473729))) (node (node (node (lf 11074084997) (lf 10469212184) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 8707854109071898083468) (lf 974931)) (node (node (lf 1543675923) (lf 16107462768) (lf 1543675923) (lf 1543675923)) (lf 93694038668630720082395158) (lf 1794139) (lf 17114816731)) (node (node (lf 121506840682645) (lf 16643981379) (lf 121506840682645) (lf 121506840682645)) (lf 139100905971885) (lf 59930162274341) (lf 3350935)) (node (lf 125906229502117) (lf 1153027620096835744) (lf 68727060930637) (lf 3539285))) (node (node (node (lf 10134560903) (lf 16643981336) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 13893165199) (lf 1859795)) (node (node (lf 1946361877) (lf 1925288) (lf 1946361877) (lf 1946361877)) (lf 66524816023607) (lf 14832853149) (lf 9445872513900345131228)) (node (node (lf 88521357615255) (lf 15772450916) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956063) (lf 108203214755541699262988326) (lf 3522845)) (node (lf 127005875298439) (lf 1026932878448541828) (lf 9298240007368015970476) (lf 3309933))) (node (node (node (lf 11342585993) (lf 138548935098396) (lf 11342585993) (lf 11342585993)) (lf 3691421747) (lf 14027432081) (lf 16712114405)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 14967070879) (lf 1153061709118554334)) (node (node (lf 35736342732825) (lf 16913358972) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866551) (lf 132506789404901) (lf 3424565)) (node (lf 1532077) (lf 15637995657) (lf 132507191861423) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 7315497029) (lf 132507057660081)) (node (node (lf 927837190414786694) (lf 12215148598) (lf 927837190414786694) (lf 927837190414786694)) (lf 93091568025196665124454420) (lf 1761367) (lf 16712106216)) (node (node (lf 837756402579759250) (lf 15772155968) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187741) (lf 122060556337312) (lf 17249018097)) (node (lf 1351717) (lf 11806208975238511067168) (lf 9150666052579048063144) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1376280) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 7449747535) (lf 1007667)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 93696104730989123407757334) (lf 14832853147) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 17046683715) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401697948) (lf 107598678076771388835266596) (lf 3383707)) (node (lf 8412526040113556504708) (lf 811075) (lf 110016382146554406048989228) (lf 3514795))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 132504104607919) (lf 8781650092566125265038) (lf 2007157)) (node (node (lf 3556941829) (lf 17047027838) (lf 3556941829) (lf 3556941829)) (lf 66524279119897) (lf 16980353181) (lf 9335178535360133824700)) (node (node (lf 105014031999119) (lf 139653278580836) (lf 105014031999119) (lf 105014031999119)) (lf 69823216672799) (lf 131407277777063) (lf 3178789)) (node (lf 92919941079177) (lf 15503843527) (lf 62129856897103) (lf 3375473))) (node (node (node (lf 9887797121270329483268) (lf 98966650126366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691405331) (lf 1712273) (lf 16443547829)) (node (node (lf 118208171532423) (lf 13087719478) (lf 118208171532423) (lf 118208171532423)) (lf 35738222026781) (lf 17114587343) (lf 1148555359906676926)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833759) (lf 136905372803303) (lf 3359031)) (node (lf 1532067) (lf 127556637982856) (lf 9372026984762366017742) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849055752) (lf 1597603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1098981675319574692) (lf 122060220809366) (lf 8523849851)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 140752254009504) (lf 9482770506747171700928)) (node (lf 10773348923200854310916) (lf 141300197744829) (lf 1941739) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 548888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 7449862223) (lf 111830139851395718072385586)) (node (node (lf 14161207443) (lf 12215189558) (lf 14161207443) (lf 14161207443)) (lf 104465887019158) (lf 8389369947) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 14362173526) (lf 1302559) (lf 1302559)) (lf 35738356244535) (lf 9003074085041039229092) (lf 3375385)) (node (lf 10846928735012479320070) (lf 1859779) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 132503030833321) (lf 1513254010252525584) (lf 8121131061)) (node (node (lf 98966516703378) (lf 13087703092) (lf 98966516703378) (lf 98966516703378)) (lf 4228341787) (lf 69825364451415) (lf 14093884496544902529086)) (node (node (lf 8191210140627843104910) (lf 136354877866086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200686117051) (lf 1044962122311188646) (lf 3195179)) (node (lf 8560081976655523119240) (lf 15503777927) (lf 69826438291535) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 12550856883) (lf 712787) (lf 8121147447)) (node (node (lf 963857191810515078) (lf 12214689846) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738221977645) (lf 122610245099679) (lf 141304358969585)) (node (node (lf 10805813393) (lf 139654889193596) (lf 10805813393) (lf 10805813393)) (lf 9371810785588751483038) (lf 136904835915945) (lf 3506487)) (node (lf 4094042157) (lf 1695949) (lf 1974385) (lf 3441021)))) (node (node (node (node (lf 2483200005) (lf 131951059927056) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 13758931085) (lf 1007733)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098981675319459988) (lf 991319) (lf 8523833403)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557073053) (lf 8634112179769926238370) (lf 3252619)) (node (lf 99517145063557) (lf 869299194305052832) (lf 1941613) (lf 3178833))) (node (node (node (lf 2617434119) (lf 15435874328) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 16040730831) (lf 2007219)) (node (node (lf 1677893651) (lf 14362673238) (lf 1677893651) (lf 1677893651)) (lf 35737953558581) (lf 8389369885) (lf 139105067180221)) (node (node (lf 52228882915351) (lf 138552827412566) (lf 52228882915351) (lf 52228882915351)) (lf 35738356211743) (lf 9003074085041038983332) (lf 3522841)) (node (lf 100616656707719) (lf 15369609413) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 11342520455) (lf 126454307012636) (lf 11342520455) (lf 11342520455)) (lf 132504104607913) (lf 16174948559) (lf 958565)) (node (node (lf 30238650343447) (lf 12080472116) (lf 30238650343447) (lf 30238650343447)) (lf 12685107355) (lf 69825364353055) (lf 141304358887615)) (node (node (lf 18144022470673) (lf 16108052592) (lf 18144022470673) (lf 18144022470673)) (lf 106115691307167) (lf 62129454243941) (lf 3326251)) (node (lf 385069) (lf 8486466157489704943750) (lf 132507192058063) (lf 3252619))) (node (node (node (lf 25840603766799) (lf 131951999451166) (lf 25840603766799) (lf 25840603766799)) (lf 33538930286643) (lf 14698569875) (lf 7986798647)) (node (node (lf 32437673631771) (lf 138550679928886) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311917) (lf 140202699514015) (lf 141304358904001)) (node (lf 303139) (lf 35738356260913) (lf 132506789388457) (lf 3277117)) (node (lf 7315234853) (lf 1794255) (lf 13577312605488510795824) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 5436448837) (lf 132507192107217)) (node (node (lf 113811198713999) (lf 1376419) (lf 113811198713999) (lf 113811198713999)) (lf 93091568025198314593337380) (lf 565269) (lf 13872496543863466164280)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (lf 95507501207548606221221916) (lf 17248805025) (lf 17249050865)) (node (lf 1368227) (lf 11806208975238779568176) (lf 136905372803241) (lf 3522881))) (node (node (node (lf 13221568645) (lf 10603446296) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 1695823) (lf 974899)) (node (node (lf 1812127763) (lf 16643981347) (lf 1812127763) (lf 1812127763)) (lf 93696104730989123407855654) (lf 6376104027) (lf 17114816699)) (node (node (lf 121506572181645) (lf 16644595832) (lf 121506572181645) (lf 121506572181645)) (lf 139100905971869) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 125905692565637) (lf 565315) (lf 68727060930605) (lf 3277149))) (node (node (node (lf 11208302727) (lf 16912449560) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 16040845519) (lf 1859763)) (node (node (lf 1677893637) (lf 16107503728) (lf 1677893637) (lf 1677893637)) (lf 66524279136281) (lf 139103053766813) (lf 9445872513900345131196)) (node (node (lf 105014166282391) (lf 131956697071716) (lf 105014166282391) (lf 105014166282391)) (lf 69823216705591) (lf 108203214782563847118569510) (lf 3440927)) (node (lf 6715398561535624495238) (lf 1630279) (lf 9298226494919463764140) (lf 3211631))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 16174948557) (lf 16712114357)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 14967038159) (lf 1153061709118554302)) (node (node (lf 35736342732817) (lf 17046683755) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866527) (lf 136904835916005) (lf 3473717)) (node (lf 1925293) (lf 127557309087940) (lf 140203773452495) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 11275468816) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 5167947789) (lf 9445818464107210014928)) (node (node (lf 927837191354310790) (lf 12885426211) (lf 927837191354310790) (lf 927837191354310790)) (lf 93091568025198314593222676) (lf 122609976631495) (lf 17181909224)) (node (node (lf 981871590655615122) (lf 131954281152576) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 140752388325536) (lf 141303956250817)) (node (lf 55528894341157) (lf 11806208974138999439392) (lf 893035) (lf 3227975))) (node (node (node (lf 11074183301) (lf 12080021528) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 6375989319) (lf 811091)) (node (node (lf 14161191059) (lf 17046683683) (lf 14161191059) (lf 14161191059)) (lf 105015642841239) (lf 16846151899) (lf 14020088513050675347548)) (node (node (lf 8117414157133615939724) (lf 17047249022) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298010295745849426076) (lf 107598678076773038304034852) (lf 3293453)) (node (lf 1368103) (lf 1614019) (lf 139104396091621) (lf 3375461))) (node (node (node (lf 13355901063) (lf 11275567132) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 1712209) (lf 8389599349)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 139103053652125) (lf 9445872510601273245884)) (node (node (lf 122606218043535) (lf 15435915366) (lf 122606218043535) (lf 122606218043535)) (lf 69823216607263) (lf 128108608413863) (lf 3227941)) (node (lf 128104984289417) (lf 13893165191) (lf 62129856897071) (lf 3408241))) (node (node (node (lf 86321394720901) (lf 105563719991326) (lf 86321394720901) (lf 86321394720901)) (lf 12282405043) (lf 16174948497) (lf 8523817079)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311931) (lf 14966972575) (lf 141304359002353)) (node (node (lf 10805829789) (lf 139654083887216) (lf 10805829789) (lf 10805829789)) (lf 140200551768223) (lf 16175145191) (lf 3408183)) (node (lf 1053944579064430754) (lf 127557309087880) (lf 8855513644349823500462) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 114908697043081) (lf 14362632278) (lf 114908697043081) (lf 114908697043081)) (lf 1098981675319574676) (lf 118211594469526) (lf 8389615707)) (node (node (lf 51131384569883) (lf 14362894422) (lf 51131384569883) (lf 51131384569883)) (lf 106115557138605) (lf 1859683) (lf 3162371)) (node (lf 99517413531813) (lf 106115691323553) (lf 1958123) (lf 3260747))) (node (node (node (lf 1105927) (lf 1597464) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 6375989263) (lf 2056437)) (node (node (lf 7748434236364146507923) (lf 12886278208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617260679318) (lf 68725718605853) (lf 114852565098911132447113276)) (node (node (lf 52229017165851) (lf 15772336214) (lf 52229017165851) (lf 52229017165851)) (lf 35738356244511) (lf 8707908163813707907236) (lf 3408153)) (node (lf 100617059377319) (lf 1613893) (lf 139104396091565) (lf 3506533))) (node (node (node (lf 13745036271621) (lf 13087506460) (lf 13745036271621) (lf 13745036271621)) (lf 106114751766673) (lf 1712335) (lf 8389566565)) (node (node (lf 98966516703364) (lf 117659824472116) (lf 98966516703364) (lf 98966516703364)) (lf 94905178124558541550665754) (lf 69825364451359) (lf 14093884496544902398014)) (node (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372719) (lf 1071984270166769830) (lf 3244331)) (node (lf 1044928033423917192) (lf 127008023109831) (lf 69826438291503) (lf 3539313))) (node (node (node (lf 112711552966797) (lf 125354929586206) (lf 112711552966797) (lf 112711552966797)) (lf 12282388627) (lf 679955) (lf 8523800679)) (node (node (lf 1677910025) (lf 15772074038) (lf 1677910025) (lf 1677910025)) (lf 35738221977629) (lf 140202699579599) (lf 17249067257)) (node (lf 12953329821) (lf 9371806279240076607646) (lf 15638257833) (lf 3522871)) (node (lf 3288702989) (lf 1679555) (lf 62129856946225) (lf 3473789)))) (node (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 15906611405) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 1335403) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 712729) (lf 17114833147)) (node (node (lf 85837127663781805736230924) (lf 1597547) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472877) (lf 1876069) (lf 3260675)) (node (lf 125906229469349) (lf 1153027620231151792) (lf 68727060930661) (lf 3391829))) (node (node (node (lf 4764917767) (lf 876568) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 14027448463) (lf 2056419)) (node (node (lf 29139004465171) (lf 15302197348) (lf 29139004465171) (lf 29139004465171)) (lf 31339772813337) (lf 68725718491165) (lf 141304224522429)) (node (node (lf 86441664369572614550798358) (lf 139652339056726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 1892455) (lf 3293467)) (node (lf 127005875314855) (lf 13758931077) (lf 130307497500845) (lf 3424615))) (node (node (node (lf 92918464454789) (lf 10469859356) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 14027448465) (lf 7852564533)) (node (node (lf 30238247673863) (lf 15772057652) (lf 30238247673863) (lf 30238247673863)) (lf 16845873339) (lf 12913148743045081579550) (lf 141304358756543)) (node (node (lf 35736342749213) (lf 16643981419) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117039) (lf 66527500755045) (lf 3211569)) (node (lf 10994736881380318609442) (lf 14027382981) (lf 132507192058031) (lf 3375481))) (node (node (node (lf 43432789811215) (lf 136350046027806) (lf 43432789811215) (lf 43432789811215)) (lf 31339638579237) (lf 680005) (lf 7986667575)) (node (node (lf 50029859676187) (lf 139650191573046) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311901) (lf 17248805085) (lf 17249067201)) (node (lf 319523) (lf 35738356228145) (lf 16712016101) (lf 3375425)) (node (lf 7315365933) (lf 1925327) (lf 13577312605488242360368) (lf 3383707))))) (node (node (node (node (node (lf 1335429) (lf 9663873040) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 6241787981) (lf 132507192107185)) (node (node (lf 783713206245908614) (lf 12080021539) (lf 783713206245908614) (lf 783713206245908614)) (lf 93091568025198314593337364) (lf 6241689621) (lf 140754200461544)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 95509714816837451367415836) (lf 17248788689) (lf 141304224686273)) (node (lf 1466531) (lf 11806208975238779568160) (lf 16175145129) (lf 3547567))) (node (node (node (lf 10000375941) (lf 286744) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 5436465223) (lf 1007715)) (node (node (lf 10134659219) (lf 16644333688) (lf 10134659219) (lf 10134659219)) (lf 93696104730989123407855638) (lf 14967087323) (lf 16846119099)) (node (node (lf 121508719730829) (lf 16912449603) (lf 121508719730829) (lf 121508719730829)) (lf 139100905906333) (lf 107598678076773038304280612) (lf 3514795)) (node (lf 125906229436549) (lf 581699) (lf 68726792429645) (lf 3211615))) (node (node (node (lf 13355786375) (lf 17046683672) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 14966972559) (lf 1728691)) (node (node (lf 3556974613) (lf 16644374648) (lf 3556974613) (lf 3556974613)) (lf 35737953542169) (lf 16980353229) (lf 9445872513900345000124)) (node (node (lf 87421577519247) (lf 136354743648356) (lf 87421577519247) (lf 87421577519247)) (lf 69823216705567) (lf 128108608643271) (lf 3490079)) (node (lf 8486285992611741450374) (lf 12027664488512300269574) (lf 1957999) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 10940039198) (lf 24740957921293) (lf 24740957921293)) (lf 3557187603) (lf 14027432081) (lf 16980549861)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 17114587351) (lf 1153061709118423230)) (node (node (lf 35736342700049) (lf 17047576702) (lf 35736342700049) (lf 35736342700049)) (lf 105015642808479) (lf 15638257893) (lf 3506485)) (node (lf 1433763) (lf 114362498449544) (lf 140203773452463) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 98965710602256) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 122609976533143) (lf 140754200461544)) (node (node (lf 981886983952629915) (lf 136352327729216) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665309) (lf 1153043565163184288) (lf 17249018049)) (node (lf 55528894275589) (lf 106115691421873) (lf 909419) (lf 3293511))) (node (node (node (lf 13221666949) (lf 12214255640) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 7449731143) (lf 811059)) (node (node (lf 10403111059) (lf 17046986878) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 9224371956933029675162) (lf 14020088513050675347516)) (node (node (lf 8117414155484147122316) (lf 125358687682646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808193998979228) (lf 130307766132933) (lf 3457297)) (node (lf 56628540203047) (lf 1630403) (lf 132507057823949) (lf 3391845))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 106114751766697) (lf 62127843434513) (lf 8121131109)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 1135028616763637916) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 15772467302) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405495) (lf 1071984270166999238) (lf 3227943)) (node (lf 792726454291169416) (lf 15503909063) (lf 69826572574799) (lf 3441009))) (node (node (node (lf 95117487743109) (lf 10603749406) (lf 95117487743109) (lf 95117487743109)) (lf 12550840499) (lf 16174948497) (lf 8121147495)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860085) (lf 17114587295) (lf 17249067261)) (node (node (lf 10805829777) (lf 138555109113976) (lf 10805829777) (lf 10805829777)) (lf 7084410014100092207262) (lf 132506789404841) (lf 3424567)) (node (lf 1417261) (lf 127557309071496) (lf 9372026984762365821102) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 6493974569610265067656) (lf 15301640227) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1098977826827436180) (lf 122060220711062) (lf 8389615675)) (node (node (lf 51129505521685) (lf 15302418532) (lf 51129505521685) (lf 51129505521685)) (lf 106115557138589) (lf 6913040483) (lf 3187075)) (node (lf 95119098552453) (lf 141300197744817) (lf 1925347) (lf 3293515))) (node (node (node (lf 2617319431) (lf 14362001432) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 14027448519) (lf 2007267)) (node (node (lf 1220629) (lf 1376323) (lf 1220629) (lf 1220629)) (lf 104465886920854) (lf 8389369933) (lf 14020088509751603462204)) (node (node (lf 52229017165847) (lf 131955757547606) (lf 52229017165847) (lf 52229017165847)) (lf 69823350956091) (lf 9003056068993060733092) (lf 3424537)) (node (lf 96218610196615) (lf 6778626117) (lf 132507057627309) (lf 3539301))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 16174948559) (lf 1024117)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 69825364418639) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 1071983720075411622) (lf 3260715)) (node (lf 1044931881915957384) (lf 118211393151111) (lf 110620845065368920025317422) (lf 3359091))) (node (node (node (lf 918828892453732493) (lf 126454441230366) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550824083) (lf 14698602707) (lf 8523800663)) (node (node (lf 84626873552489231146975240) (lf 131953610063926) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 68723839311925) (lf 122609976598687) (lf 141304358969537)) (node (lf 12953329809) (lf 1581121) (lf 136905372803301) (lf 3522875)) (node (lf 4094009381) (lf 1794253) (lf 13577312605488510992464) (lf 3506557)))) (node (node (node (node (lf 9463472261) (lf 138548129792016) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 14832738445) (lf 958515)) (node (node (lf 7674638256168252850312) (lf 1925283) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638441930791) (lf 8120885273) (lf 16980599003)) (node (node (lf 88521223397525) (lf 16107044931) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472861) (lf 59930430971941) (lf 3293443)) (node (lf 125905424130181) (lf 1153027620231151776) (lf 62129722662989) (lf 3424597))) (node (node (node (lf 4765048839) (lf 1925144) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 14966972615) (lf 2056403)) (node (node (lf 3556941843) (lf 15436415078) (lf 3556941843) (lf 3556941843)) (lf 66524279136309) (lf 12839492372788972978204) (lf 139104664527037)) (node (node (lf 86441664369572614550798350) (lf 126459138850916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356146207) (lf 108203214782563847118798918) (lf 3440925)) (node (lf 127004935774343) (lf 15369543813) (lf 139104127393965) (lf 3457383))) (node (node (node (lf 9731907717) (lf 131951865233436) (lf 9731907717) (lf 9731907717)) (lf 8855301943827497320616) (lf 1712333) (lf 958517)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 12819325107) (lf 14967070935) (lf 140204578693311)) (node (node (lf 35736342749209) (lf 16644923512) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117023) (lf 66528037642343) (lf 3375413)) (node (lf 1433773) (lf 13356277897) (lf 140203907735759) (lf 3408249))) (node (node (node (lf 87420906365063) (lf 138549069316126) (lf 87420906365063) (lf 87420906365063)) (lf 33538661834789) (lf 6241804357) (lf 2039929)) (node (node (lf 10404369013426366930962) (lf 12885450816) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810925) (lf 14967087265) (lf 141304224751857)) (node (lf 417827) (lf 35738356162593) (lf 136904835899561) (lf 3408193)) (node (lf 11879686309) (lf 1794243) (lf 13577312604388730732592) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25d60ae833b070d 0xa46148863b0535 0x68606781a10642 0xa4214dc26d0565) (w 0x1b524bbc0cf0336 0x19e41a589798d26 0xd4c1ae81ec92f7 0x554026844a86a7)) (q (w 0x884112811109da 0x1fc43d7435d83d2 0x25f633583c28f5f 0x1b2636686350d91) (w 0x197c366c0c7050d 0x13d4248497f84c6 0x260e3fe876a9303 0x1fc43f749858e66))) (q (q (w 0x106c20b812e930f 0x14d431b853a9313 0x1c5c3a581928a6b 0x1b4a29dc0010e2a) (w 0x18fc37147158b92 0x47c054810a8e2f 0x262e31582a6823f 0x98c153498d8daa)) (q (w 0x26463fe87fa931f 0x1ac436a89938fda 0x13941e48496932b 0x58c06180f6932f) (w 0x266e4c387cc9333 0xa1a4cec5f70d5a 0xb1c17a899f8182 0x25ba30ec6310c3a)))) (q (q (q (w 0x24424d0c6650cd2 0x1a224d1c7010e1e 0xd6c0f649a58e02 0x145c29f435186a2) (w 0x1fec3fe87dc86b7 0x1624330868e934f 0x22c4471868f8e02 0x21f40b8890e9353)) (q (w 0x26b63f8877e9357 0x26924d7c7eb0f21 0x11a428449a58cc2 0x26ce34e86c69363) (w 0x1cae39587d70c65 0x1d7a3b1c7e30ec5 0x162434647d79306 0x26de1b582b2936b))) (q (q (w 0x210a3cec7f10f39 0x14c24dcc8390afa 0x26dc42349bb8b02 0x26fe0de8552937b) (w 0xf3c2a949c1879e 0x20dc4e0882a9387 0x1d824e2c82f1076 0xe0e1c189c7935a)) (q (w 0x27124dec9bd105d 0x271641d882b0aea 0x1b424e4c3cf0929 0x198434449cb8d26) (w 0x1e7e3f1879e939b 0x1b4a4e7c4e90925 0x1a7436249d18d26 0x27561e8849693a7))))) (q (q (q (q (w 0x27524ebc33d0da9 0x1ff43be49d989ce 0x26ce37789b293b7 0x1fb24eec6510911) (w 0x260c3be49df8ffa 0x278e2c1868c93c3 0xa0a4f2c24f03d9 0x1f2a141c28d0c3e)) (q (w 0x279e3dc828d8ffa 0x238e332866111c5 0xe2a4f4c5890d15 0x1c9c3a049eb93c2) (w 0x1d643d487968e4f 0xad23a0c1dd07e2 0x9c414a49ed8376 0x27c61e8801493df))) (q (q (w 0x1b1a4f9c1950521 0x27de33489f58632 0x1d6e0ee87230eb5 0x1f7a4fcc6390929) (w 0xaca4fdc7610fe2 0x19a436349fd84ea 0x10441f649ff864a 0x7fc0f64a0187d6)) (q (w 0x280e3f8876083ff 0x249645389250029 0x1334502c5b30d91 0x21042b08838899b) (w 0x28260de8554940f 0xada505c3250529 0xd8c0f64a0d836a 0x276e4ed87fa941f)))) (q (q (q (w 0x156c4ce4a118716 0x284e349859d0b92 0x27c23d0c7ab0f41 0x191c24a49f1875e) (w 0x285e28286c6942b 0x28660c1818503a9 0x1e0450dc7e30fc1 0xe2c50fc685143b)) (q (w 0x288e3fe87b89443 0x12ba512c6470569 0x131c2844a278d3e 0x1d663ac81dc9453) (w 0x1b4c146c28d0ff5 0x28ae22085f08ff7 0x1832516c7110c29 0x18ec3614a2f8832))) (q (q (w 0x11ec08484ae9463 0x19d44ed87148213 0x28d631a86e69467 0x1d8415387250ed9) (w 0x5251bc2bf04c6 0x282a438c86710e2 0x75a505c26d0cd2 0xe1a51cc58704b6)) (q (w 0x1d8c3f94a3b93c2 0x28f63f187f28ec7 0xa0c51fc7630d61 0x8d40ab838c9483) (w 0x29164c986ae9487 0x1ac415289830fd9 0x291e349833d0cf2 0xa92524c33d0549)))))) (q (q (q (q (q (w 0x292e33c833d1476 0xe1c4d6c9ad0fdd 0x293e330868a949b 0x1f12528c6a70c91) (w 0x175c3e2c3f1135e 0x29561a1838a94a7 0x1dba52bc69d0dc5 0x2966400876f8fc6)) (q (w 0x43aa87db0e31 0x14dc10485c294b7 0x8240ec4a5d8a62 0x7b252fc5c30406) (w 0xa12530c3110646 0x13142574a6384c6 0x16e42984a65820a 0x9dc350864894cf))) (q (q (w 0x29ae13182a494d3 0x29be33c8a6d8576 0xc9e189832703d9 0x5540a782e106e1) (w 0x1c86391872094e3 0x7b2391c2710169 0xa5c14a8361040a 0x27ba539c26d0536)) (q (w 0x33c50549ef819a 0x29de34986ac94eb 0x1922537c33d14dd 0x1a4c3584a798d3e) (w 0x29f61a7839e94f7 0x29fe477859d11ed 0xa1c540c9c7070d 0x10dc2db84009507)))) (q (q (q (w 0x2a161d786150c1e 0x2a1e30a82030c19 0x7b2544c60d0b8a 0x26b43574a8b8d4a) (w 0xbdc32c838d151b 0x2a462d286ae951f 0x1cea549c5f50d5d 0x30c427473b8e52)) (q (w 0x2a5e3328686952b 0x254cc79f0fe5 0xe7238cc71b0e32 0x171238dc227043e) (w 0x2a6e3078615082a 0x1ab2528c47714a1 0x9b4149440b8816 0x1dd63948774953b))) (q (q (w 0x292254fc1b903d9 0x1ca43b44a498582 0x1da652d81dc8e53 0x2a7252dc59b0d59) (w 0x1d540ee4aa18346 0x2a8e31782a48eab 0x2a9646581bd11f9 0xfc2553c6270a49)) (q (w 0xc240f647938f26 0xc8418781ec9553 0x2ab64d686b69557 0xa523e8c7d30fa1) (w 0x81414a4aaf805a 0x197c0638288840b 0xcf44f58a489563 0x31c54a49eb8cf2))))) (q (q (q (q (w 0x19e406d82aa952b 0x2ad631586d49567 0xd2c5594a499492 0x8d4173839a9567) (w 0x2ade1ac86e48737 0x2ac2545c5991515 0x22d255cc17b02fe 0x1cda55dc8b30582)) (q (w 0x9cc17247378fc6 0x2afe34e86e4957b 0xa8e15586250545 0x29b2155c63b0565) (w 0x1c404e4a3b9476 0xa1c31586b09583 0x1c943b087ef1587 0x1fdc3b38ac28e4b))) (q (q (w 0x2a40a747618cb2 0x1fbe19d8a6c8153 0x1ab2536ca810509 0xbfc3574a818b3a) (w 0x26bc3d34ac58b4a 0x8fc1c447a787e2 0x2b1e332868a935f 0xcba554c3151551)) (q (w 0x17e2195c32b03c6 0x2352197c6d1051a 0xa1a564c82d093a 0x27841514acb8fae) (w 0x15343464acd8716 0x2b46274850a959f 0x1dac3fe875f12fd 0x24f433e80df0552)))) (q (q (q (w 0x244c17b81ad079e 0x2b3c38089730e1e 0x232c0de88fd04c6 0x14dc20c853295a7) (w 0x2b4e569884695ab 0x15345698ac711c9 0x239415d8aa495a7 0x1c3c4898ad3158e)) (q (w 0x19222a6cacf0a9a 0x1ff43d64aa588f2 0x55c1c3476b8ed6 0x2b3c37a854c8ffb) (w 0x13641a186d48a9b 0x185420a860e959f 0x1fee3fd85f88c1f 0x3ce008800d01e5))) (q (q (w 0x1d02569c5c90da1 0x200256bc0fb01fa 0x1c2c3434ad98fc6 0xdca56ec56b15b7) (w 0x1a2256fc1df03c6 0x2b8e3328ae18e1e 0x1abc572ca3d0f61 0x2ba6272849095cf)) (q (w 0x2a72575c1750659 0x1242557c26d155e 0x1252576c47709be 0x2bc60738aef88f2) (w 0x1b9a579c0e71249 0x7b257ac35909ce 0x1b9a185c30b0636 0x277c3dc431b89de))))))) (q (q (q (q (q (q (w 0x145c2ce85410d5e 0x277e2be868a8f73 0xe8a3dcc6550f71 0x13c15a4af782ea) (w 0x133c2844af9809a 0x29c016892495f7 0x2bf61368295153a 0x1d0257fc4410bdd)) (q (w 0x1542580c5d30baa 0x15c43454b038a32 0x17e43f187ce960b 0x1ee23e7c5410f7a) (w 0x1f3a583c6930b92 0x2c2628b85c90b3a 0xe841d183550615 0x7b41858a7c9617))) (q (q (w 0x29f658582570496 0x144a586c6270a7d 0x1ad2587c4c708be 0x1ec254cc4891532) (w 0x3f408d47b18fc6 0x2b6656c87bc81fb 0xe7c1d1825706a1 0x1efe3e987be9623)) (q (w 0x1442589c4e90a21 0x143258ac45b09ca 0x2b5a58bc4df0986 0x16743574b1980f6) (w 0x1b942a582b09637 0x1f4c3d94b1d86b2 0x2c7e331868a8f67 0x15ac34645658aca)))) (q (q (q (w 0x87c1d04b218e16 0xcc406b82b29647 0x2c9e3208294964b 0xd3c1aa825703d9) (w 0xac2594c39f0746 0x28f43f04b2b8382 0x7b251ec6b10fc3 0x40c1724b2d869e)) (q (w 0x2cc61ac82b0965f 0x2cce01080230521 0x71257ac6fd15e9 0x2cd611382af0096) (w 0x7fa59bc5ad0d89 0x11c2a941ff8442 0x2cee01285369673 0xa4a522c2e71489))) (q (q (w 0x185259ec6370c8a 0x1e259fc57908d2 0x1c840004b418842 0x4740338ad68e43) (w 0x125a033c15b0236 0xc0c0334b4389ce 0x4f403e807b15ae 0x56c39f87450282)) (q (w 0xb9c198839e80f7 0x2d161258aa88e8b 0x2c8e1aa8b230561 0x2aa255bc635156d) (w 0x2d1e1d183a106aa 0x283a5a4c2d706e5 0x12ec3584a0f86d2 0x19ac0d382969697))))) (q (q (q (q (w 0x2d3e11582b0969b 0x9b414d82270569 0x2d4635081ed044f 0x2d225a9c5170a81) (w 0xfb25a4c29b044e 0x81414b4b5587a6 0x2d5e2738492840b 0xada5acc6650d11)) (q (w 0x1e125adc1ad0662 0xd0c1c447858f0e 0x2d7e507829a96bb 0x2d225b0c5170a85) (w 0x9b414a822714e6 0x2d8e1ac829a94e7 0xe825b2ca8b0dc9 0xac25b3c17106a2))) (q (q (w 0x1f8c3de4b698096 0x1f8e1128a8a8f7b 0x2dae18e830d03d9 0x2db60ef81e90659) (w 0x1d225b7c5190a9d 0x152437147498f0e 0x2b3e3498ace8a93 0x1ba437385e11515)) (q (w 0x255417e885a96e3 0xa9c19886e696e7 0x2ca25bac62b0d22 0xe8a5a2cb47168a) (w 0x1b9a5a3c31504ae 0x2dde54581ed06ca 0x81e01482070351 0x81a59ac1851669)))) (q (q (q (w 0x166435442078306 0x17c62ca85f08b33 0xf6a2f5c5950bd5 0x16542f643db875e) (w 0x146e1d9851a8bdb 0x25f21e1c3ad0785 0x6140e246a9875a 0x7260c281c8838b)) (q (w 0x17ba0e3c185038d 0x164c2e045ef8b2a 0x170e2c985c28b83 0x6a22e2c5930b89) (w 0x60c0d541a98306 0x25f62ca8a2a8357 0x7fa515c6651539 0x165457f41ff8306))) (q (q (w 0x278e38589e295ff 0x6ca2d5c58d0b55 0xe9c1e3417d82fa 0x6460bd81908367) (w 0x64a1e3c58f0bad 0xaf44bf419382f6 0x25fe33a87148baf 0x275a5bcc66d0da9)) (q (w 0x19dc56749d78cf2 0x7960f28a84959f 0x2c222c9c59314bd 0x156c5834a5f8ab6) (w 0x27ae16089ea950b 0x2dd2580c58f1601 0x88c1ae4b078c42 0xd762ad87b88447)))))) (q (q (q (q (q (w 0x229dc17b0a75 0x1c74000471f8e3e 0x1c763a881dc8003 0x7723a8c75303b9) (w 0x1ddc16a41dd8eae 0x1d4e3c883f085ab 0xfc23abc79507e1 0x1e641f847778f2e)) (q (w 0x1fc43ec863287e3 0x1cbe3e9872e8c67 0x1d1a39cc7ab0e71 0x1e1c3a147478f56) (w 0xb563c382d48e87 0x1c723c3c7e90f11 0x1fac3a8471d8fd2 0x1d4e3f587528ea3))) (q (q (w 0x1d3a3a6c7db0e99 0x1f6c3c6474f8fb6 0x63e380008f13 0x1d5a0eec7c703b9) (w 0x1ea439647578f8e 0x1cf63d4873c8e5b 0x1c7a3c6c7a90f1d 0x1ea43bb471f8f52)) (q (w 0xfe61fc80148eef 0x521d8c3b10029 0x247400a43ad875a 0xebe1d780148f1f) (w 0x521d9c3b30029 0xffc00a43f587ea 0x1e4645c801487ff 0x523cac9170029)))) (q (q (q (w 0x24a400a47979202 0x1ea649680148f33 0x523d5c9210029 0x23ac00a47b9922a) (w 0x1f4e48d80148f8f 0x523ecc8350029 0x204c00a47db91a6 0x5642a80148fd3)) (q (w 0x1002009c0130801 0x2420047eb9126 0x3e00784008013 0x146a200c89f0fd5) (w 0x22743c7451b8312 0xece0c483b28f1f 0x1e423f5c665155d 0x22643ca4791910a))) (q (q (w 0x1e5e44787968f2b 0x1ea23ccc8ab0f31 0x228c3d547a9915e 0x1ee644a87b88f57) (w 0x1f4a3e3c88b0f8d 0x20a43ec47d39136 0x1f6e44487da8fb3 0x523f4c80b0fd1)) (q (w 0x19d452f40159096 0x202e33a8a848fe3 0xe32111c00b0445 0xd0c5104813943e) (w 0xbd417b8862906b 0x99c132876890ab 0x3c009892484cf 0xfba3b4c95f0012))))) (q (q (q (q (w 0x218e2bc8469077e 0x12ec1c687250efd 0x222e064865f05ea 0x1b1a449c6551635) (w 0xa1a44dc5c10416 0xafc131868513f6 0x22e650782b2913f 0x204a469ca1d070d)) (q (w 0x1a12475c2c905ea 0x24061a188d391a6 0x2456234858707d9 0x295c373822f06dd) (w 0x172446c49178d3a 0x8fc510491b91be 0xb0c50f8974923b 0x9b40cd82969243))) (q (q (w 0x2542496c6691253 0x213a4fdc55d0ac2 0xec2427c2f705fa 0x1b0a50eca250376) (w 0x193c4a4489b9136 0x116c2844a1f8c9a 0x4f458c81409443 0x154252fc14100fa)) (q (w 0x8043f14a85837a 0xe841cf86e70dd2 0x2cb23f1c4f906be 0xe8c1cf824904aa) (w 0x2c261aa83a0955f 0x2abe5578b6b0492 0xa4a58cc5c70da5 0x1a743734b1b805a)))) (q (q (q (w 0x95412481ec965b 0x95606c87188493 0x2cba5bac63f0929 0x36c4c64b7b84de) (w 0x11dc532498d8696 0x2d2532c69f09e6 0x404138847901ca 0x9ac1534b7d819a)) (q (w 0xd5c15940d981b2 0x21f41368b7f81da 0x1a843634b8191f2 0xc1c0ee877a9707) (w 0xc1e20e86c683bb 0x14fa3bdc3c91301 0x254c28b85c90cea 0x1e5a5c2c3c5079e))) (q (q (w 0x2e1e004800f0026 0x1ea25c4c62b0549 0x2e2e4b38009001e 0x2e36036805f0141) (w 0x14fa5c7c6f11659 0x2e4e28b8b918b92 0x25e03f8071012d 0x18ca5cac3470da9)) (q (w 0x37412a4b9788fe 0x956076886c81bb 0x27525ccc0db054d 0x1d2409e49d581d6) (w 0x16742924b9b900a 0x16443578960973b 0x1a4c4494b9f8b1a 0xc163bc83049743)))))))) (q (q (q (q (q (q (q (w 0xbc43bcc6970d61 0x39407589249747 0x2bce0778af2974b 0x2e9e10a82170da5) (w 0x2e9a5d4c0ed0929 0x85610a82131712 0xa525c4c3cf0921 0x1bb452b4bab84da)) (q (w 0x2ebe1b58b2c975b 0x1de25d8c6ed1659 0xf42a1477985da 0x85c1098b52807b) (w 0x2ed63d987e49767 0x2ede33483191755 0x185201ec03b0079 0x145c2924bb98bb2))) (q (q (w 0x19a418c8a9c9777 0xa6432086c6977b 0x1b425dfc6690632 0x153a5e0c5910b1e) (w 0x19bc5b04bc3879e 0x2f1619b838696c3 0xeb25e3caa70d5d 0xcd41c34bc98062)) (q (w 0x3c3ca433585da 0x2d4a5e5c0090026 0x17642aa4bcd8cde 0x2f260c18bc8979f) (w 0xae25e8c0d7092d 0x134424b4bd381da 0x2e1e4858b8697ab 0x2f525ebc6470925)))) (q (q (q (w 0xcfc1c54bd5878a 0x2f6634d86d2867f 0x274a5edc5df14ad 0x2f7633483230b6a) (w 0x16aa5efc013075d 0xf1a2d5c7770f86 0x2cd424c47c38f92 0xbb45e247c98dd6)) (q (w 0x2400787b8978b 0xe7249ac9350026 0x190c2a74be186aa 0x15b41e785d90932) (w 0x2f9631e86ea97c7 0x2f3c5f1854f166a 0x29ea5e7c3cf0bb2 0x105c0984be3930e))) (q (q (w 0x2fa6579849297cf 0x1b5e36c86210dad 0x21f236cc38b13b6 0x2b6436b4beb81da) (w 0xa9c31589d697db 0x2dc25f7c9831322 0x2d925f8c6fb06a6 0x1bec12b824b06a6)) (q (w 0x2fce4c886d496cb 0x14925e7c56d179d 0xf1424b4bf595ca 0x2fe61e783ec97ef) (w 0xcf4526ca4d14f5 0x2ff635086c497f7 0x2cb452b822f16ed 0x1fac0d44bdd97ba))))) (q (q (q (q (w 0x3c20d4c665153a 0x2ffe2498491009a 0xa6c5a48adf0351 0x30063ba87c09693) (w 0xdb45b84c03854a 0x2a365468386980b 0x2e2a603ca5901b1 0x1b4a5c5c9670026)) (q (w 0xbf43584c098cf2 0x260c4c88a489817 0x201436b4a498cf2 0x303e07689b6981b) (w 0x7b2608c73701ed 0xa4a609c2570496 0xa5a60ac1870306 0xf445ef4c178c82))) (q (q (w 0x3c3d54bdf8792 0xa9a60cc95b0026 0x2fba60dc77d1306 0xef41f74bef8cf2) (w 0x1694556838c983b 0x1641f64aad85f6 0x28041e183ea983f 0x2fbe19e8bee9843)) (q (w 0x154c2a7822b0389 0x146e2cb851a838b 0x308e1f6802507c9 0xa52612c3c307c9) (w 0x8bc2f64b1b9636 0x30a65968a57184f 0x28ce3498a330715 0x30ae1e880ef092d)))) (q (q (q (w 0xf9a616c4790761 0x9b46074c2f8786 0x30ce2ef8a889863 0xe2a19fc237067d) (w 0xcec1534c359766 0xfc0d94c3781b6 0x36c19d81409873 0xce40d782a49877)) (q (w 0x6c41544c3d8cf6 0x1d643aa871f01ba 0x10ac213853e81bb 0x27c00f809c8553) (w 0x8ee11d838c8857 0x64261fc1b50561 0xcec1514c4183f6 0x19ec06e4c4381b6))) (q (q (w 0x153c2a6855081bb 0xbdc357454d8d9e 0x311e1718598988b 0x1c362c1870d0d19) (w 0x27404f801f00f1 0x31264d288c880f3 0x13b4625c4550a21 0x53c116808a989b)) (q (w 0x18cc3ff408b82a2 0x1724349832e845b 0x2d64458432f8cea 0x314637a8688989f) (w 0x314e346857d1179 0x12622380490119 0x1fea223c43f07b5 0x22ea3fdc59d0d26)))))) (q (q (q (q (q (w 0x1e145ae4c558936 0x285e27f8a1696bb 0x2a6262bc5ad0d85 0x122254cc6270c5a) (w 0x149431487b50f42 0x1ed632a8a990d6a 0x2d9254cc70f0d19 0x11459c4b658bb2)) (q (w 0x16745fa86b69673 0x23125fac65d05ee 0x1a2262cc8bd0ac2 0x2324381c6610e06) (w 0x198437f868898b7 0x31762be8b1e8dff 0x1b5a62fc57d158d 0x2b9435b4c618b92))) (q (q (w 0x2d3e1178b4e98c7 0x319607180e90f21 0x319e42680cd0f21 0x2da61368b690535) (w 0x2d3c634c04b038d 0x2adc5988b1d0566 0x22c415e88b306b2 0x20ac31a863b0cca)) (q (w 0x12c3c84ab78dee 0x2c7615982b1014e 0x2e72569c67515a5 0x17da5cec5170caa) (w 0xa362e48ad3051a 0xb3446382c7189d 0x1bdc3734c4f916a 0x2c7658e8baa8def)))) (q (q (q (w 0x1994635c4a1118d 0x12844154c6d9056 0x31c624e88ba98df 0x31b46378ae1118d) (w 0x31ce234861698db 0x265208ac1150279 0x197c34984bb0602 0x5d411a8b0a932b)) (q (w 0x265445f884d065e 0x1a342ce85590ae2 0x221446189e3118a 0xcc416588c70e1e) (w 0xaf445983591196 0x31d64158c6d1162 0x314a63bc6630d11 0xb2c463870f18ea))) (q (q (w 0x31244158c6d1162 0x31b445882cb118e 0x2b643694c759056 0x22fc2e48b9318f3) (w 0x15644f18571118a 0x22f424883c50d26 0x1a344d288c90cc6 0x1c3c34486390662)) (q (w 0xd5c43484d91176 0xaf445983591196 0x31b445882cb118e 0x136663a84d11056) (w 0x19d445f85710d19 0x22cc1ac88cb09b2 0xb2c463870f057a 0x136663688b11056))))) (q (q (q (q (w 0x71c40582e70e35 0x198c45e8571117e 0x6b43468ab71196 0x18ec15982b10096) (w 0xaf4459870f0d12 0x31b445882cb118e 0x2c8a55bc4d91056 0x77c0f4871b15d6)) (q (w 0x2adc462856b038e 0x18ec15982b10096 0x22cc38786890d1a 0x22c416588c7057a) (w 0x1aac26c882b18da 0x1a260bb8aae89b3 0xb2c46384d91891 0x13664158c6d1162))) (q (q (w 0x2c72557c3211541 0x22c4332826d0fd6 0x22d416688c7058e 0x2ade41584d91576) (w 0x2bae41584d9189d 0x71a58ec49d1055 0x9b41588b69160a 0xb1c45886651576)) (q (w 0x136445a82cd118e 0x33c5a64b239056 0x202c4ef88bc989f 0xb9c59181c1117e) (w 0x9b41588ab7035a 0x2aec16388b10cca 0x1c2c46286f51196 0x231c57587011192)))) (q (q (q (w 0x20ac26c88b5059a 0xb1c62f88b093bf 0x136445a82cd118e 0x13a45a44ab79056) (w 0x9b457c80ef092e 0x202c1c087f09647 0x2aec0d681c3117e 0x1c2c46286f51196)) (q (w 0x231c57587011192 0x20ac26c88b5059a 0x6a262fcab7117a 0x21a456f8acf148a) (w 0x22ec62f82b501d2 0xb1c458826d1646 0x1bd446586931576 0x22f42ce865513be))) (q (q (w 0x232438588c5156e 0xb344638aeb0e02 0x6a641584d9116a 0x26444bf8b05117d) (w 0xb1c45886650fda 0x232c349870b118a 0x2bac38088c90dea 0x136445a82cd118e)) (q (w 0x277e4ef83311056 0xbf43f58c670529 0x199455d826d05ce 0x1c0446482c71162) (w 0x22d416688c715d6 0x6a60d4882b09b2 0x16740d489df0d5d 0x1a4c55b88bd0caa))))))) (q (q (q (q (q (q (w 0x1c0446588c51192 0x231c57586f50e16 0x20ac26c88b5059a 0x145c2ad85268353) (w 0x277e234851089b3 0x2b1a522c70f0a19 0x1bd43464ab78b12 0x2f22567c5891577)) (q (w 0x2b7e148829504e2 0xcec575c2c10715 0x317e4da88b69647 0x1fb41c28a930da5) (w 0x18cc395877f0ffe 0xea413182bb05ee 0xea619e86930756 0x1492549c5e10dd1))) (q (q (w 0x1c144d84bb5976a 0x15845da868498cf 0xe961d583a50c9e 0x2ed60b9846b0a15) (w 0x153a636c4a11065 0x1b8a63ac5e50796 0x11542854c7b8bb2 0x13ac3744c7d89ca)) (q (w 0xbf453d4c7f8bbe 0x320e06482869903 0x321603a85bd041d 0x16cc612cc231849) (w 0x1b12643cc7308d2 0x16ec333869d063a 0x322e39487b69913 0x36c646c2bd054d)))) (q (q (q (w 0x12c42444c8f84c6 0x306e60d83869923 0x324e1e785711401 0x275a64ac5c70a7d) (w 0x2b6429f49d78d26 0xeac1d385c912fe 0x1a2c2b988b6992f 0xbdc4494c999232)) (q (w 0x323e1a58c8e9937 0x144264ec66518a1 0x1342494c9f82de 0xf5c24b404d8922) (w 0x11dc00743d781d6 0x280424a84970872 0x3286022804b07da 0x14ca651c0eb0931))) (q (q (w 0x12c24a4ca58b5a 0xea632c83a8994f 0x1a32654c16d0a19 0x134428445778aee) (w 0x1b8c61386e69957 0x32be2ac868a995b 0xa1a658cc4d1959 0x32ce13186590576)) (q (w 0x13262bc66718ad 0x58c1c34cb58c7e 0x32e627489d4996f 0x142a65dc263050d) (w 0x57c1c34cbd88be 0x1422660c33b197f 0x16b45fe4cc389ce 0x33163ee868497fb))))) (q (q (q (q (w 0x170a663c2210c25 0xb9c0954cc9841a 0x3336276850a9997 0x27d2513c4df144d) (w 0x199c59b49f58e12 0x333e5018286966f 0x334621c843b0dd1 0x15d4669c3cf0aa9)) (q (w 0xea633c83a899ab 0x24ac493891f11fe 0x1bd4380870b0e1e 0x2a4617d8a9099af) (w 0x3366264816d0a15 0x327a66dc33d054d 0x317c4914c9f89de 0x82c2e14c5f98da))) (q (q (w 0x247c6578c9699bb 0x326433289270d26 0x234433c833d0cca 0x1c3c66b892b11fe) (w 0x317c37a87010e16 0x2346636892311d2 0x23a638585850d19 0x303262fc5730d15)) (q (w 0x32842a94c0d8eea 0x7162b883cf038a 0x1852636c0730141 0x1bb45ee4c9788ae) (w 0x326623b849297bb 0xfba650c69d15e9 0x6f40ea4caf88d2 0x337e0de82b499af)))) (q (q (q (w 0xa5a670c6391391 0x2f6a671c26d0cd6 0xe9c5c84bdb89d6 0xdac15c43a78756) (w 0x2e460ce8ce28757 0x33962ba806103a9 0xf9461184190785 0xfcc22d8c3299cf)) (q (w 0xd945bd4c338df2 0x124c1ec8c2c96f7 0x8942f74c2d892e 0x279612189e499d3) (w 0x1f8a675c519137d 0x1f623f1c6fd02e2 0x20fc004800f0026 0x2a605380a899db))) (q (q (w 0x289e2608477144d 0x33be22a845f001d 0x1b0c10582d703d9 0x2460c4cf18d8e) (w 0x7c0e74c1992b6 0x840e74cf38052 0x99c1434cf5805a 0x33ae2b48cea84cf)) (q (w 0x17b267bc1fb0d6d 0xa1267cc2310892 0x261c50182ff19ee 0x33ee2b98ac699ef) (w 0x33f633289e91105 0x30fa67fc5891105 0x12844524d0186aa 0x3bc4f648a5904e)))))) (q (q (q (q (q (w 0xbf40ae88d293db 0x341631c80b49a07 0x75267eccfd1149 0x2c0a683c19b0042) (w 0x260c6624b038382 0x342628c8bc2998b 0x1502685c19503a1 0x16144414bed97da)) (q (w 0x343e2688ad29a1b 0x325a688c6f50d0d 0x65c0ec4c978bbe 0x34562c48a989a27) (w 0x1a4c39587ed1125 0x1bd438588ad1142 0x221c32c818102fe 0xbdc446417f99fa))) (q (q (w 0x33f4443870f02fe 0xf1422683e482ff 0x10e428948ad876a 0x34661a183869a2f) (w 0x176434386370a99 0x144a2a6c6f30ad6 0x1a322b5cc731486 0x1a2a343c70b1a1a)) (q (w 0x5fc34645858b0a 0x14ac357847f0c42 0x22a42ce82f70d6e 0x1a2c3318661112e) (w 0x1a1c450818102f6 0x1ecc67e88870cbe 0x162439487f90eca 0x3454446417b9106)))) (q (q (q (w 0x2ae20bdc88302f6 0x5ec67e8887058e 0x5fe67f8a9882f7 0x5fc446817b104d) (w 0x5fe28c89c082f7 0x185a0bdc17b1149 0x14ae2d9818188ca 0x1242343cbf70a85)) (q (w 0x2b6456946f389ce 0x5cc2358b8c904f 0x1260a680489107 0x32220a6c4211991) (w 0x15745b046f18de2 0x22362ae8bcc910f 0x2aba44bc2c11885 0x199c5fe48a18cd6))) (q (q (w 0x22a633489f4914b 0xe9a4e0c571149d 0x15a40bf43a78cea 0x27d62ad8b9282ff) (w 0x30ea521c2c1186d 0x58419f4aaf82be 0x2ae61608cc0867f 0x88a1fec3fd1865)) (q (w 0x19cc44f422387f6 0x292619e8a48913f 0x1a2210ac6790429 0x194c47546898e12) (w 0x2406336890091d7 0x20d2490c6731241 0x19545e348358cda 0x2ab611e8aac96c3))))) (q (q (q (q (w 0x3525c9c705190d 0x27d2069c0d3000a 0x194c44f40d58cea 0x231c031881c913f) (w 0x231c02d892493eb 0x2bbe0538aee978f 0x2fb25e6c1951779 0x9544734bed8cea)) (q (w 0x2ff63778a5684ab 0x131634f84c513fd 0x1b224ffc51b0c91 0x322c2944c338832) (w 0x1502144c65d0512 0x250c5e54aa39546 0x16d419186c89797 0xde01b817c8b6b))) (q (q (w 0x126261bc59f0a49 0x318c26c4c3b88ee 0x318e68b850c9887 0x8ea643c35f0635) (w 0xec070423b82ce 0x125a070c2a7054a 0x125a644c04b009e 0x1a12645c043008e)) (q (w 0x39461649a7934e 0x3306008800509d2 0x1b42664c3cf15d9 0x1b32269c69909a6) (w 0x117400446cd84ca 0x1bbc5d74cfd88ce 0x2b5e0bd8ad6975f 0x19a03dc17b00f5)))) (q (q (q (w 0x5ec580406782f6 0x60bd80009603 0x1c62390c17b0e41 0x5ec38f471982f6) (w 0x1d660bd87588e3f 0x1d6a52fc17b14bd 0x5ec3aa475b82f6 0x1c760bd871c8eab)) (q (w 0x1d023a8c17b0ea1 0x5ec0ee474182f6 0x3760bd80dc83bb 0x32fa0bdc17b04cd) (w 0x3b44e742678686 0x2ad63128ab4997f 0x33fe477855d11e1 0x2322684c5671a11))) (q (q (w 0x1d2c0c94d0d93d2 0xb1c0638a828327 0x6f42b485509a2f 0x6f466a4d1b8a32) (w 0x347633189e899ab 0x2fb268fc5f10c21 0x2fb628b85c90ab6 0x5f63aa874f02f9)) (q (w 0xa4c59982710fb1 0x2bde1858af69a43 0x348e23c80e70925 0x742619c4171865) (w 0x28c2011c1d70046 0x19bc4ab4a318c82 0x15d42a84d258cda 0x61454f4d278c8a))))))))) (q (q (q (q (q (q (q (q (w 0xa1c00d853a953f 0x69429a453b850a 0x10a621485f6834b 0x1f744c885cf0da2) (w 0xca2368c7e50fa2 0xf1a194c1df03d2 0x32456143c7842e 0x2b0e4c38a030976)) (q (w 0x1da694ca0f0dd5 0x27844ba4077841a 0x34ae19d82a713c3 0x34b632f82f51905) (w 0x19f415e80df054d 0x3314153467d84c6 0x16244614cc584c6 0x1c5634987149a5f))) (q (q (w 0x1fea698c4a119d9 0x135458047fb8b92 0x1a12699c6d312f2 0x151251ec693147a) (w 0x16943a04bf797ee 0xac463482b29a6b 0x34de2b88a9898d3 0x2a162cb85951509)) (q (w 0xfba69cca250925 0x9b41584d3b80c6 0x7dc0fe85269a7b 0x4b4013812a9a7f) (w 0x4ae4e38384804f 0x1a32096c55b0ff5 0x18ec15847fb8e16 0xcf447a868b1a83)))) (q (q (q (w 0x2c7c4a14d438662 0xbb417d87409287 0x35163278684963f 0x351e34a84b30d59) (w 0x1a126a4c36b0635 0x13c6534d4b8ca2 0x329e2e68740809f 0x14ea6a6c6930d5d)) (q (w 0x98c14382a70146 0x2a4444981b10576 0x1a4c32c82f714de 0x261c40287290eea) (w 0x28e19e87150ffe 0x154447a81ad14dd 0x16562cb8595150a 0x202c38a81ad1a85))) (q (q (w 0x1dd42ca894f0cea 0x224c3f689910ff2 0xbdc37a89670d26 0x2a644858ac711ba) (w 0x293c4b1870b12b6 0x34bc4a188c30d1a 0x17e41bd897e8b2b 0x261c3e588031126)) (q (w 0x16743dd8a230f7e 0x28a1bdc6930b92 0x310429240a38cea 0xcdc5ec45258a52) (w 0x1a5425286ac8a53 0x1a5c17786ae8b2f 0x1654250895e9187 0x7cc3a04595907e))))) (q (q (q (q (w 0x23763498ad2907f 0x193433689a712f1 0x242e11e838491eb 0x17da4a1c331070d) (w 0x261c2d186ad080e 0x253e3f287d10fbe 0xcde1a083370eb1 0x25fa4adc3570741)) (q (w 0xf7c29a495f961a 0x6b42a243df87c6 0x258e31385408a8b 0x15024b3c5c915a6) (w 0x1cc210cc219043a 0x1c62000c0e10002 0x13bc5d740e18196 0x1cc63778b2c843b))) (q (q (w 0x12fe3ab87a5097d 0x3423abc5a90d5d 0xb65db8bbd005a 0x1e423d2c6970d5d) (w 0x6341414a85834e 0xbec3ab4baf85e6 0x15b423483e48eaf 0x2ef62b683e4976f)) (q (w 0x31062d685790c2d 0x2d423d2c2ed0f49 0x70c2a94b518b2a 0xd540c281ec9a5f) (w 0x165415982b5069e 0x353e13682b49a87 0x10be213842f0bed 0x1e4a5cac69b1729)))) (q (q (q (w 0x1ab23c9c4b70966 0xd645c74d518c56 0x61c0c282b0971f 0x35561ac86e69aa7) (w 0x7b21a9c59506a5 0x16541a841ed8b2a 0x2a6e2ca8a9a86a3 0x2aaa193c595064d)) (q (w 0x165452e4aab8b2a 0x2aa62ca8aa894bb 0x2a22185c5950615 0x16545854a898b2a) (w 0x2c462ca8b109617 0x7fa5a2c5951689 0x165450741ff8b2a 0x2ca62ca8b28941f))) (q (q (w 0x2daa5b3c59516cd 0x16545304b6b8b2a 0x2dde2ca8b7694c3 0x2d7a539c59514e5) (w 0x165445c4b5f8b2a 0x262ca80089173 0x3a124c5950491 0x1654009400f8b2a)) (q (w 0x2f762ca8bdc8027 0x304a5f8c59517e1 0x16545b24c138b2a 0x29f62ca8a7c96cb) (w 0x1a225efc59517bd 0x165467846898b2a 0x7162ca81c499e3 0x33ba4f2c59513c9)))))) (q (q (q (q (q (w 0x165467e4cef8b2a 0x2bde2ca8af699fb 0x2a7a694c5951a51 0x9a439545958b2a) (w 0x355e5548290953f 0x209234bc697153d 0x1c445a24a9f82e2 0x356600487da968b)) (q (w 0xc126adc0e9056d 0x4c3cc43058e3a 0x117c22a8b8a9abb 0x4c00787d29717) (w 0x15d41f24d5f8012 0x358e20c85c49ac3 0x35626b2c587195d 0x14ca6acc013001e))) (q (q (w 0x359e2bd81990b62 0x14d26b4ccf70a75 0x35ae2bd81990b62 0x1e426b6c30d13c9) (w 0x27926b7c0090026 0x35c61d1839f069e 0xc345b589e51611 0xdb4549430d9ae2)) (q (w 0x2c261b681ec9527 0x20ba48bc26f122d 0xbdc35b4d73818e 0x240078d5c9aeb) (w 0x14ec0f883849abb 0xbcc3ac4d77850a 0xbf44264d7985d2 0x15ec2d685349af7)))) (q (q (q (w 0x61c0c182969afb 0x210406388de9aff 0x208c064882c9b03 0x161c6394a95952a) (w 0xb34161882e9b07 0x14b62ce852c9b0b 0x3ce0c280f30569 0xda45078aab13e5)) (q (w 0x91c12981ec93e7 0x362608181ec9b0f 0x362e335819d1539 0xd861b3836103d9) (w 0xc7e0ba831f1ae1 0x1f624adcd6d12b5 0x35b641180cd019e 0x363623485870c29))) (q (q (w 0x7b26b7c00f1add 0x9b466f4d8f869e 0x337c32289be9b23 0x8fc4754d938aea) (w 0x36560de82b091d7 0x35c26adc1bb1ab5 0x2c9c4fb495b92b6 0xc7a593c6690632)) (q (w 0x5c44ad431f8e12 0xd546c7495b8e12 0x365e2e886d29b1f 0x36665308221039d) (w 0x366e6758aff1a35 0xf1e36983c70709 0x3676422895b1061 0x29f2287c45b0a1d))))) (q (q (q (q (w 0x2e9c1c24a7d8e22 0x36862e885f89b3f 0x208a6cec8291b39 0xc7e4228829063e) (w 0x6b40de888d1075 0x2c2c121830a9b47 0x38c4924b0b9ae2 0x2bfc2a84d7181d2)) (q (w 0x218406188429b4b 0x14d40a680328187 0x73c1008a0e829b 0x8bc57f4da78562) (w 0x364c66f8d27056e 0xef41f34aff837a 0x350c5394d2788be 0x2c2a6c9c26d040a))) (q (q (w 0x2aa26d4c1750e1e 0xa3c6cc4d019a02 0x34061368d009b33 0x224a6d5c3db07d1) (w 0x130c3b4499b9336 0x7b45458b7a9b5b 0x161c12381d896f7 0x40468282949b5f)) (q (w 0x25a682c271019a 0x1724586409780ae 0x2a9e5538a80961b 0xfcc21b83c307dd) (w 0x1e143ea4db19842 0x36d65d38da09b67 0x2f626dbc1f10bf1 0x8b634d8269045a)))) (q (q (q (w 0x337204bc251012d 0x6bc2a0469b8776 0x168c69a4cdd8b9a 0x130c26480129a6b) (w 0x1bde1af86f69b73 0x1baa6ddc21b0da5 0x12744214dbd8bd2 0x37062658ca89b7f)) (q (w 0x2c2a602cc0516ed 0x17945fe4b0b82ea 0x36b62648dac9b87 0x37162d783bb0a69) (w 0x36821a0c3411b3d 0xefc29a4d9f8472 0x1da26d0c581033e 0x280c6b44dc788be))) (q (q (w 0x31e663c8b529ad3 0x7226e4caf9075d 0x1d8c6ba4dcb843e 0x373632f84bb1a5a) (w 0x1d026e7c56919ad 0x321a6e8c4b70966 0x104c66887690d46 0x13bc0b8850d0a22)) (q (w 0x1324676435f86be 0x33466738c72990f 0x32a26e9c5730d19 0x13bc6584ca989de) (w 0x12ec4114cb182da 0x60c0c281d09bab 0x5b427789de9baf 0x376e041809e9bb3))))))) (q (q (q (q (q (q (w 0x916128824503d9 0x1b62291c5230bf1 0x131c3b44ddd846e 0xaec66d4ddf8982) (w 0x15d466b4cdb84c6 0x378e11c85f89bc3 0x26ce26583271365 0x4526f2c34318c1)) (q (w 0x18ac4bf41158232 0x1bc637883528233 0x1a7437284451659 0x379e2608d6e965b) (w 0x37a6158871b18d1 0x14da6f5c3c307d1 0x32926f6c3bf034e 0x9cc1584ca58cce))) (q (q (w 0x28644f281d69bdf 0x179e2f385509433 0x19a6f8c2250bd9 0x2af2033c11d00d2) (w 0x8945814abd8d42 0x36966d285529607 0x22fa620c4691881 0x157c49f4df38aba)) (q (w 0x22946094df5928a 0x32ee15f8cba914b 0x16560f685950bcd 0x18322f3c3bb14cd) (w 0x276c55a45e38bc6 0x379e5878de694cf 0x250a1b2c3651611 0x17b455f494382ae)))) (q (q (q (w 0x2c262cd85fa957f 0x2afa6fbc4151135 0x37dc3614abf965a 0x37e611c8d789bef) (w 0x2a0a653c5cb194d 0x2ad41434a6794ce 0x1df43bf89911406 0x4ac1434dfb870a)) (q (w 0x1da095c263067a 0x13c461d40778842 0x37162bc8dc49877 0x134a5edc6ef17b5) (w 0x1c1429544d38cee 0x29de3268a768a57 0x277a66dc67919b5 0x19ac6f64dfd8e16))) (q (q (w 0x31063828c409bdb 0x2f7265dc6531975 0x197c3664bdd89f2 0x4b633a812c8d9b) (w 0x1c521bdc55b06f5 0x196456247158cea 0x3ce0c380f2958b 0x2dea296c6550a59)) (q (w 0x5d453e4b7b9556 0x311632c8c4494fb 0x2a026bac6591ae9 0x1c2c6ec4a818caa) (w 0x337633d8cdc9bb3 0x2b0a67bc65919ed 0x9b448b4ac38cb2 0x34d62c68d34922f))))) (q (q (q (q (w 0x329a1afc6fd06bd 0x35fc5394ca78b1e 0x2e4e6208b9294e7 0x259a68bc65f1a2d) (w 0xd1411649678cea 0x32c66ec8cb0845b 0x297a095c2bb0255 0xc944f7415b82b6)) (q (w 0x5a404b4a5f8cd2 0x2b0e1808ac2812f 0x32c2116c6790459 0x26e46884cb18dea) (w 0xed464849b9908e 0x7f60fe85f89923 0x376622f84550011 0x312a183c30713a5))) (q (q (w 0x299c1c34dff89d6 0x38064d28dbe94cf 0xdb627d836d1b79 0xca455f82d706dd) (w 0xdbe3808c768653 0xcf42ea8c0d1879 0x2afe2df800889f7 0x303611e82390eb5)) (q (w 0x18326decdf31179 0x2cdc2348a610bc2 0x16b62d6869d0dda 0x3802666c4551999) (w 0xcf44594df38936 0x361c0f285949c07 0x20e42ae883a83cb 0x29845c181ec9c0b)))) (q (q (q (w 0x27ec6fa4b838cd2 0x1914139859493f7 0x16560de8a0f0562 0x336a6cdc22f1b35) (w 0x63c0bd4df581ae 0x5ee32e8baf0506 0xad232ec72d0eb1 0xe2a0c3c187030a)) (q (w 0x1cb619b83871bf2 0x4140a38cfd0131 0x8c10481aa828f 0x8840f6402383a2) (w 0x381e11e83369bf3 0x38261d983af137d 0x51a68dcd9b1a35 0x5ea0a3c06d02da))) (q (q (w 0xbe43ac4d9b9af2 0x381c1c64e0b85d6 0x76c6bc4e07870e 0x208a0edc72d1c0e) (w 0xd0c533472d85ea 0x35e6132828694cf 0x54a703c46b07dd 0x10ec21c82331b12)) (q (w 0x36265878cec8873 0x383616582c7121d 0x262707c2631485 0x201a012c02b004a) (w 0x8fc406402b91d6 0x384603f809891d7 0x384e208843b001d 0xdd23e1c75b0f85)))))) (q (q (q (q (q (w 0x2cda1bac1df03c6 0x138463d4b378c7a 0x67432082929c2b 0x142270bc31913ee) (w 0x2b2c33e4e1988aa 0x2b2e2758dc28cfb 0x1e22dac5b51705 0x1c8203cc1df049a)) (q (w 0x3054444424d80aa 0x1e604080788e43 0x136222cc4591bb5 0x157c4204b8384fe) (w 0xd3c6f74c159076 0x37c66d4a199432 0xfbc02383e481bf 0x2dac1c88c3e9b87))) (q (q (w 0x11840044c3f8c8e 0xe9c48f4ddb88ae 0x1b2e20c86ca874f 0x37be0f581e90b69) (w 0x232a69ec1bd1a79 0x18fc3794e039c06 0x15d42a94e1b95ea 0xbdc5464e1d879e)) (q (w 0x38862b988c09c3f 0x3142711c4a11079 0x139c5c48e258c72 0x24cc4a68e2312ba) (w 0x1f843424e2792ca 0x11042c185ec8fc3 0x124437386e306d2 0x3144712868d0c6a)))) (q (q (q (w 0x2572712c4e70dea 0x20f47128e298942 0x14f44b288f31266 0x161c6894e279c4e) (w 0x134436b4e2b80c2 0x38b615b8d390662 0x12425b7c5db16dd 0x26d44604e2f8c72)) (q (w 0x253406a89590e16 0x1fb451183c5079e 0x16442c686ad1c63 0x5d45224e338cae) (w 0x1fac17b88da948b 0x38c45cf4e3585ce 0x217452289091c6a 0x195c71984b10976))) (q (q (w 0x19d44a64a4592c2 0x6a44c88c5f0da6 0x57c5cf8a8d0fda 0x16442c68e350686) (w 0x2422718c9610b1e 0x3b443c8e3115c2 0x291424884970c72 0x1e3a522c9610cae)) (q (w 0x29166918a451856 0x38a45228c5d1281 0x23cc4998e27107a 0x29164d2895c9283) (w 0x29124a0c9411c46 0x36a442e4a458942 0x2f043ff8ac31182 0x236c710894d0cea))))) (q (q (q (q (w 0x253644e8ae30d1a 0x2f060af83431c3d 0x236c5e0894d1211 0x16442c6865716b2) (w 0x1e3a4a6ca4512c2 0x9b433289ef13da 0xbf471a88db10ba 0x261c1338c4505ce)) (q (w 0x20143ff88c10f0a 0x1c3c48483430dae 0x25342c785910b1a 0x217641e8a4512c2) (w 0x6a41638d151211 0x253455b88da929b 0x38a441e885d0352 0x13442748879107a))) (q (q (w 0x23cc4998e271282 0x21e607682b290bb 0x311246dc5710a9d 0x1c643c949338b36) (w 0x1c2c4b547939066 0x1b4c2fa8c449283 0x1d7c39489910ff2 0x196413182870256)) (q (w 0x31e24a6c6790d26 0x27be33c8349035e 0x12ec14387630d69 0x291618086590192) (w 0x304a63cc679191d 0x2d1c5888b670612 0x2c463778c288613 0x2bc16d81210215)))) (q (q (q (w 0x47c01942db8286 0xebc0f1820d0412 0x1342e083dd07c2 0x1b1c36486670922) (w 0x47e057814305b6 0x11dc51382db9932 0x229c286869f07ee 0x24e4260850908d2)) (q (w 0x36cc2fd43dd9be6 0x11a463b8df687c3 0xf7434f84c10cc2 0x20da1eec4c10a12) (w 0x37cc64c8b478942 0x1304286814307ba 0x2d9e5138b468287 0x50e1ee8df30286))) (q (q (w 0x17040f082db168d 0x18e425781210d92 0x1a7c6f983f71136 0x1b1c0908b6685b7) (w 0x37cc34f82db0cce 0x1424235817908d2 0x50c260850d06ee 0x47c0f5810a8243)) (q (w 0x2d1a085c493015e 0x305434241eb9be6 0x1706250882c85b7 0x20ba44dc4a11049) (w 0x14325b3c2cb057e 0x42e28484690216 0x5d4447811f0925 0x7ac23b8a270216)))))))) (q (q (q (q (q (q (q (w 0x143434f83f70242 0x130428484690286 0x23a445d410b87ba 0xbd4480411f9272) (w 0x1ae32e806a8243 0x239a0a1c22f06e1 0x20221b8c2cd058a 0x42a1eec16702be)) (q (w 0x1a7e384865d89be 0x202631c8c3f0d8d 0x7ac447ce011271 0x22ea0f5c9a50d3e) (w 0x13846aa469f9be6 0x30a64f2839c944f 0x3862647c3c90921 0x39c6a14d5589ca))) (q (q (w 0xb61368bcd005a 0xacc05a834f021d 0x2f3613a847901ce 0x13fc1d78abf0d91) (w 0x2afe4cb8493092a 0x36a6384830d03d6 0x202426389970011 0xe446d4863f143a)) (q (w 0xc344f682b31a86 0x1c24585895b179a 0x28345b54da983d6 0x285c2494a0d8722) (w 0x190431d8647141a 0x36a6384830d1b52 0xab613982ad1851 0x30a61ce82e513c9)))) (q (q (q (w 0x124432485470a35 0x151c03083b08a8f 0x16ec10481d1039e 0x30a46c78395055e) (w 0x43418686c5142e 0x3bc0f5895b1616 0x83a2a3c709055a 0x12441d7819719e6)) (q (w 0x18fc27f86b919e7 0xf8e1f184908d73 0xf8a6d9c4a10ed1 0x8c0e78db309ca) (w 0x16ec011c5bf0412 0x363c15786b90d92 0x18fc35089e5073a 0xc344d281eb0a8e))) (q (q (w 0x8a1f1c0ef0e12 0x199c31c89a503d6 0x1b2427f8cf28047 0x363c1ca82af0046) (w 0xf8c31a86391852 0x2f34086830d055a 0x7ac4ad87091616 0x8ca011cda901de)) (q (w 0xebc00484430882 0xab626384ff0922 0x142421b84150011 0x38742f543e38922) (w 0x22400482330b66 0x36ca044c3e309ca 0x269404483f907ea 0x19141568a31055a))))) (q (q (q (q (w 0x2dac61f81b50562 0x3bc01183910732 0xb40698bcd1b52 0x2c2c4ad830d0d12) (w 0x8e65081eb0e12 0x269401184a1114d 0x27941cc8abc8047 0x285c69c4089872a)) (q (w 0x6ec50686410c76 0x1c2418680ef13da 0x140c24783e68467 0x73c51883e30062) (w 0x28340da82ad0562 0x7ac1c88b6b187e 0x1841198709061a 0x18fc2638808855b))) (q (q (w 0xabc4cb8abf0012 0xe746c78197039e 0x8cc3ec8061055a 0x34c5e6810d0112) (w 0x3674089830d005a 0x1aac011831f1052 0x8e0f5870906ee 0x37cc25089a51271)) (q (w 0x8e6f98023106e 0x19a016c4e5191d 0x19e1738b6b0422 0x30ac6918c230761) (w 0x139422a83c9005a 0x1c0c01188c68113 0x1394625410d8942 0xeb45ef8bb683d7)))) (q (q (q (w 0x4c0048c191abe 0x4344154211801e 0x37cc49a40238046 0x12443218556821b) (w 0xab632184908467 0x1f62186c4e901e1 0xc3424a431f8942 0x19745ef80230922)) (q (w 0x1dbc39f430d8e12 0x2074470806718f2 0x257443e80c310c2 0xc64468884311f2) (w 0x20b454a889e80cf 0x20ba1c8c4cb0942 0x19c1c883e38942 0xb9c26584b10046))) (q (q (w 0x128442340678632 0x19c281c9710723 0xb400740678d8a 0x1c2432e830d0a8f) (w 0x265c0b880f0861b 0x16ee006840103d6 0x14bc2ac857d00cd 0x322c1f383ed0786)) (q (w 0x7ac272815702ee 0x33bc00784251aaa 0x18fc31c83b11972 0x8c2dd8bdf061a) (w 0x231a033c7090cba 0x26940e7830d98de 0xc7418c83990356 0x12c1f38c330776)))))) (q (q (q (q (q (w 0x1c24587845f0086 0x2734463431d87a2 0x280c2eb457d8e12 0x31e4619876d05ce) (w 0x23e443e88e107ce 0x15f42c4805b1086 0x2c3c0b8845f0046 0x2dd445483d10e12)) (q (w 0x1b0a2bec4c707a2 0x20b22ddcb7513f2 0xb9c250882f113e 0x272454a86390d8e) (w 0x8c2be867f0b16 0x2dd44548b0f02ea 0x16e467385590b66 0x16ec20c83e700b6))) (q (q (w 0xf4422f8709098e 0x10641f3805b1196 0x131c1e8831d0b76 0x56a18ec70908be) (w 0x1d1c55885d703ee 0x31e43b687731406 0x2efc3ed82bd04c6 0x540c180db0696)) (q (w 0x1e3c3d488710fd2 0xc741fa87d90f8e 0x5dc0ba84d101a2 0x2c3c22f850902e2) (w 0x1c240338403098e 0x2400ac02311a2 0xc07840678026 0x35420fbc01502b7)))) (q (q (q (w 0x186c35b431d8c3e 0xf542a7457d8d66 0x39c1d645bf8bca 0x139c398461f81de) (w 0xe601c85428d13 0x11e413a80e70169 0x1ae632384908d67 0x1c0e1d783b10921)) (q (w 0x2d62398c49b1205 0x2fcc3be473f8e16 0x1dbe1c3861b0e8f 0xe843c7c2731825) (w 0xc2c1cf480998d2 0x24cc29a495b82ea 0xa0c143818b0c56 0x104468f493385ee))) (q (q (w 0x98c33e441187e6 0x6140c485528cfb 0x22544fcc3cf139b 0x28c62618400941b) (w 0x1e4255ec25b1bad 0x15fc3c84abf8ae6 0x2f3617b8384977f 0x1b4a518c4c91461)) (q (w 0x1934349866d134e 0x13763d384dc97e7 0x1e423d3c4e717f9 0x132465e4bfd8b0e) (w 0x2fc06580009853 0x10b43a0400184c6 0x38605f80e0885b 0x125c0458443029d))))) (q (q (q (q (w 0x442c487908117 0x2a6654c800d000e 0x1c8617382f70e41 0x170c0c4818315a9) (w 0x6240c181e10a66 0xd145ec4189977e 0xd1615f898e83c3 0x14fa0c4c6630311)) (q (w 0x1c524c7c5411872 0x34543c84bbf8662 0x30e60b88b129867 0x27e261fc4130a19) (w 0x340038011157e 0x2afe24e882893f3 0x17e24fcc9f9112a 0x156c2e486931336))) (q (q (w 0x16240e8499b8b3a 0x22bc4cd8235110a 0x60c3328721193a 0x1f4c54c8797030a) (w 0x34003801113f2 0xcc45ec47219156 0x1fb46a9817d1322 0x1f1c109823d007e)) (q (w 0x202c4cd835b1126 0x172433a86930146 0x156c44e889106f6 0x1e5c17b89f90fa6) (w 0x3400380111532 0x1a44658884a9123 0x35d462288670976 0x1ca44c187f91486)))) (q (q (q (w 0x19ec17b85d70ebe 0x3400380110fa6 0x3144457484b84c6 0x3524079489d9122) (w 0x18d442587c71c4a 0x224445786f5113a 0x20a42ce87210fb6 0x2a643cb88ab13f2)) (q (w 0x3ce00680070022 0x17cc07981891131 0x269400680070022 0x626250892481e7) (w 0x59c1c640f381e6 0x3cc4144721847e 0x3ce0068011000e 0x1f4a3cbc46b15a1))) (q (q (w 0x1c0a2abc1ad0aae 0x17245f9484b89ce 0x227616188918abe 0x33b2455c0f30e05) (w 0x22ac274887102be 0x3cc1fa83f907fe 0x22be25986b09157 0xfaa425c0f31095)) (q (w 0x168c35649f980c6 0x312e2b98e089533 0x19943ca8c9b0fb5 0x261c2c4868b0cc6) (w 0x312c3e98de50ffe 0x26943cc86930f22 0xebc438849109a2 0x212c3d480f30762))))))) (q (q (q (q (q (q (w 0x3cc1d883af1752 0x31842e385568fa7 0xebc1d986d91492 0xe2c3be899101e6) (w 0x1c0a2abc2c1067a 0x27e2524c0f309a2 0x155c11f87e90b12 0x1f4c3e387911492)) (q (w 0x22ac07983af075a 0x33b40c4884b0f52 0x3cc1fa83f907fe 0x2ec062871e8aaf) (w 0x153c11585ee8177 0x1e244c747c78aa6 0x155c6198b868f13 0x3cc1fa83ff07f2))) (q (q (w 0x212e1318c8c8fa7 0xfd43e98d311249 0x22ae07983f907fe 0x1f624fccd011b15) (w 0xffc4558935093a 0x22ae07983f507f2 0xbc41818db50e81 0x132178c4bd096a)) (q (w 0x7942a7493589be 0x15bc31e86a30d4a 0x79637c8c7b0bb2 0x42a352c1bb039d) (w 0x105c3654a498dde 0x2cc2365c6370c7a 0x2ea61368b630096 0x29dc36882f11125)))) (q (q (q (w 0x1f7c4c3859d0d26 0x1f943e887dd1322 0x30ce166883685e3 0x30d628b82191869) (w 0x22aa625c6f51951 0x4c63dcc190012 0x1384646c45f19de 0x1bd42868c630a26)) (q (w 0x16602c8e1098c7 0xf2e2b883cb1849 0x29b25b7c3d516dd 0x224a536c65905ee) (w 0x1fd41428c8f8c56 0x13643db87b30e52 0x7b2142c6590b3a 0x124264dcd4304e6))) (q (q (w 0x125a650c54f088a 0x2ba2222c441088a 0xcc44254ae987aa 0x29c05781289953) (w 0x44625581109963 0xc0e18185a50af9 0x12ae17e81650719 0x326265ec70b0aed)) (q (w 0x1c2c2844cf389be 0x323c1454d1f88b6 0x1edc3d987290fea 0xa2e2ce865909b2) (w 0x1a5425b8ca70f9d 0x224c35b88c30c42 0x156c28b859d0cb2 0x1ece12d81d08d6f))))) (q (q (q (q (w 0x164a3dbc3cf176d 0xefc6d083ef08be 0x58c0608a828b27 0x1b4a5dbc2630576) (w 0x26443c989d70866 0x1df400d80bd0076 0xe1c5368a831836 0x98c15d8a4b17f6)) (q (w 0xcf45db86790d26 0x232200dc2fd0cb2 0x2ee205ec96b11d2 0x152471747938df2) (w 0x1bd47128c510c6a 0x16dc0c0454989ce 0x2f7c1e480089497 0xfcc21d83ca976f))) (q (q (w 0x2a321e5c8db0f8e 0x4b246dcd2b0c56 0x1c523a2c99b0e8a 0xcc43578bdf9326) (w 0x8d41d183a105ce 0x1a4c32a859d0e8a 0x34c647488b08e8b 0x2932118c2310119)) (q (w 0x264c5404d398686 0x34e26a4c69312f6 0x173c6e84d5185fa 0x36861bd80d49b3b) (w 0x7b25f6c33d17d9 0x5142884da9845e 0xf1450a82b89b67 0x28562a0853f035a)))) (q (q (q (w 0x1df23c4c7890ea9 0x3943814dd797de 0x2a8a6fbcc2d01d6 0x32b2551c7750f7a) (w 0x38bc31a83c9079e 0x380637a84e71a22 0x14741e586371609 0x38661e785710be6)) (q (w 0x386670c8c5d11ad 0x28ca52ac15f14a9 0x34544584e1d8686 0x18541058da89c3f) (w 0x2eea6d4c2d70c2e 0x35446c4e218ab6 0xe72711c3c5079e 0xe726f8c6e51be2))) (q (q (w 0x2a8c400478f8f1e 0x2a8e33c86d3100a 0x229270fce1f11c1 0x2d2452c24b16d6) (w 0x12b43244b6b84ee 0x2ae05380ab0926 0x8c224cc0ed0931 0x5ac0a842318892)) (q (w 0x1c5c4c0415181da 0x11262458ac882d7 0x10de21d843702d5 0x257a256c33d1811) (w 0x257e2e48a231322 0x2606326866d1479 0x22923edc0e50fb5 0x170447047078e0e)))))) (q (q (q (q (q (w 0x1bc63788b2c8b83 0x1244452c3c50a7d 0x154a238c4710c5a 0xf3c28c85670456) (w 0x12b22f5c5eb0bde 0xfc0be462d9316 0x262e2358c9e91c3 0x2eda51ec4e71621)) (q (w 0x13d45d64ac98a56 0x158c5b74b118bbe 0x2cb61ec84948ac7 0x2dbe13a80e70569) (w 0xd6a4f3c9e70bed 0x2eb633a837b0ab6 0x35623edc0eb0fb5 0x259a604c4df09ca))) (q (q (w 0x35324b3cc6116b6 0x1a8c6564b5b8c9a 0x33c41178a56993f 0x142a52bc69d0dce) (w 0x261c5b04cf182e6 0x8bc2f74b618f5e 0x2bae19e8aea8bdf 0x37946a6cad901a9)) (q (w 0x6cc3c3879a9c4b 0xfc213823f08a6 0x15045d6828d065e 0x19d42e4855b06f6) (w 0x6ce2ce86930a2e 0x135c19b840f0eed 0x272c36986af0d62 0x1ca44c887f909a6)))) (q (q (q (w 0x114e34986770ebe 0xbc0ec86070a69 0x66c5c8857b0042 0x135e4ed838689a7) (w 0x181e16b82011bf1 0x11e40784677839e 0x139c2488b430f0f 0x16623180588f37)) (q (w 0x191c1e2854517a5 0x118e0768493092e 0x34ba2a2cd151191 0x17bc2a84bad87a6) (w 0x389e16b8baa9bf3 0x2b471380b30535 0x29c14d40b38cd6 0x192416e82e31756))) (q (q (w 0x19ac13685190166 0x14cc1058a9c8167 0x14640e081ed0346 0xb7605980110cd6) (w 0xb7413680a70569 0x14cc10582989757 0x7b2713c66b0346 0x15445d58e27169e)) (q (w 0x146400880b305ba 0x37b41d740b384da 0x15442a781850386 0xeb20c2c0b30a32) (w 0x389c29b802f175a 0x19ac13685190346 0x2be42a942dd8166 0x2be613685190386))))) (q (q (q (q (w 0x2cc57c8e090f21 0x229a57cc5191bda 0x14cc3018a970936 0x60c07988a3112a) (w 0x19ac28c818515f2 0x61645587aa8307 0x170a1ecc3d91a5d 0x14cc00483110bb6)) (q (w 0xbc5e483c10532 0xc463358519075a 0x29441888a850a6d 0x27340e082dd03da) (w 0x9b42a98ceb0a9e 0x60c1ec80b30cd6 0x2ce0c183cf0a32 0x29e2079c0f31145))) (q (q (w 0x2aa4550418388ee 0x21220e0c66b1b1e 0x22e453942dd82be 0x2ca102c26d040a) (w 0x33c0c240b38ace 0x37cc41b4311819a 0x10cc2528a528783 0x2de436982170bea)) (q (w 0x1f9c3c2866d070a 0x1aac5cf87dd1322 0x29ec3498c45081e 0x1f7c4c3864d05ee) (w 0x7fe13981fe842f 0x1f122a7c46107dd 0x260435783c7081e 0x1294349866d0c9a)))) (q (q (q (w 0x1f9c3c286930d62 0x1f744c887df130e 0x10cc326866d0d0a 0x22aa1e3cbf311ea) (w 0x19ac0d3829504e2 0x128441446038522 0x29ea3e2c3530f57 0xcf417e8385135a)) (q (w 0x40e0818152912b 0x3ca451c661111d 0x138452449ad957a 0x179e33385e6939b) (w 0x230a513c6a3144d 0x11dc49a48c38cb2 0x1e5e0b78796926b 0x10da0f0c67903c1))) (q (q (w 0xd540e0443789ea 0x292632b8d468383 0x385a051c3a90145 0xf5465043a98cd2) (w 0x294e3038da894a3 0x5aa0a8c35702a1 0x163c3e1416b89ea 0x1f0e6bf8d9286af)) (q (w 0x19f22d6c5790b59 0x1c44184467d857a 0x84620082108613 0x257a208c4190821) (w 0x35fc102495f8cea 0x26e64dc8842840b 0x85a238c62308e1 0x10f421c42178592)))))))))) (q (q (q (q (q (q (q (w 0x10f632c8bc08873 0xbc22c9c0610b25 0xca419542f18ac2 0x641980008653) (w 0xd3c6c789e51a15 0xcae4d681bd1a7a 0x3852311c4690f25 0x2dc2539c6f90d46)) (q (w 0x325c6764a79941e 0xbec11d4a85908e 0x16c41298c728477 0x2a863d58a0e952f) (w 0x1e4a517ca2f1511 0x40463d479396ca 0xeec1084abd820a 0x14f43db85631992))) (q (q (w 0x38bc52b42118be6 0xa1a2b1c4e70dde 0x295e13182bd0cb2 0x243a57ccd8f0561) (w 0x1a4c54047318e62 0x1964180899e96cb 0x2e7e1df8536933f 0xb4616882cf054d)) (q (w 0x270e28c85671385 0x184202cc07300b1 0x15642cd89911632 0xe1c4698a8d0efa) (w 0x12b258cc64d0d26 0x135e0b1833d09ae 0x2c4e2748c3f1625 0x254c5d5c4a11075)))) (q (q (q (w 0x359c0f64bc1934a 0x54a61fc64504e6 0x2a408081290c0e 0x24ec274887e8153) (w 0x2f206fc0df18f2 0x14464989551bca 0x1ce440280c701ee 0x1dcc3ba815f01b6)) (q (w 0x139406f887f1aba 0xb0426884e909be 0x14246dc80f0817b 0x25046fe846902da) (w 0xf3c4aa80d512d6 0x1340168949078a 0x18e43318e2f0926 0x280c3df85d710aa))) (q (q (w 0x35c66d876d0ee2 0x2f468686390926 0x21542eb40bd853a 0x3c43b68db91406) (w 0x19ec0a28509054e 0x35c4aa8dfd08d2 0xb41e78331184e 0x1b8c3738b57009a)) (q (w 0x314431a86391c5e 0x2f44b986f509ce 0x13613182c1053a 0x2f602685451221) (w 0x314206fc4370a21 0xfec267454591c6 0x2f605e854490ab 0x23ea2a2c5491575))))) (q (q (q (q (w 0x2f64228545017a 0x76c5dd859f0eed 0x136c26a877d0f5a 0xd0c2ad8e2512be) (w 0x38bc2808c2283b7 0x1f4c0af81db078a 0x27b407680e710fe 0x2584163804d11f6)) (q (w 0x238c325863b124e 0x345448886631292 0x1a344a080bd12e6 0x29520edc8450b12) (w 0x207c4af823f0efa 0xfbc1f5846b078a 0x21fc3e9834300c2 0x23ec4f680ed01ce))) (q (q (w 0xed442282c7009a 0x1a344a0855b03b6 0x238c31d80bd12e6 0x24442c486631292) (w 0x24ea0edc8c91a2a 0x15264228545893a 0x1c2c6fc41db83b6 0x26d40de8d950dea)) (q (w 0x1514016804d11f6 0x18e431b8d151222 0x21142c488e30c76 0x13646481db12aa) (w 0x38944a041db99c2 0x76c4aa868d1346 0x25cc1e284d110fe 0x2f424a8493139e)))) (q (q (q (w 0x162433189490c72 0x1362a4804d1192 0x2f646485890d16 0x1efc3ba88030c59) (w 0x2a0a0edc33d0f82 0x2baa2a2c2630576 0x30922a4c167047e 0x922cfc3e5082e)) (q (w 0x1bd44c540258106 0x1f4e6148bb68eef 0x207e08284c3095d 0x762471c0611a25) (w 0x2db438d48fb833e 0x249e37d8bb88e37 0x2d5a49dc635182d 0xf341f6494188f2))) (q (q (w 0x25ae57284d89293 0xa5c173818b1885 0x28624c5c59d052a 0x10842e249a3837a) (w 0x34fc5ad49cf841a 0x28664c387af0b52 0x307a255c23f0955 0x29243a04abb87a6)) (q (w 0x9a460d4405880a 0x28d46884bb985da 0x31a251ac4ef0dea 0x26d44584c17969e) (w 0x195c25d8894983f 0x2ee05d8758912b 0x6ca621c4bb17f5 0x12446ac84d10806)))))) (q (q (q (q (q (w 0x235c6d083c515da 0x2244f48c5d0c72 0x19fc70f88cf1112 0x162446c88e51352) (w 0x34c446f8e191162 0x307c37a844911aa 0x5cc6dc850a9113 0x1f6c4358ab9109e)) (q (w 0x155c60484790926 0xf2446b83bf0776 0xfb41f78e2307a2 0x1524407846b00c6) (w 0x201440087850f7a 0x162444488cd095a 0x1a4c70c891b1162 0x237c60f86f511ca))) (q (q (w 0x20b422488d51a62 0x19fc70f88cf1352 0xefc03083ee8893 0x203e0308c1c8fb7) (w 0x3042416c0091bb6 0x18ec61f486b80a2 0x22c610585329113 0x7446e7820307bd)) (q (w 0x33ac2b485950332 0x11242e04595837a 0x170603088fa8893 0x2d0219cc3390e39) (w 0xab45e1420d841a 0x233602281c8855b 0x19cc19d81611239 0x23561fd8c9e919f)))) (q (q (q (w 0x235e64c87d31685 0x110c46cc401176d 0x1c1e3838c408887 0x32ea287c4eb0a1d) (w 0x112246fc0c90602 0x15b43c948e59552 0xe0c143479388d2 0x11221c1c26305ea)) (q (w 0x102420543198632 0x102e25088448813 0xab22a3c9350a8d 0x1c1451442ad879e) (w 0x138c2768bca91f7 0x25604a844a9237 0x88e22e8223013d 0x27a023c0470129))) (q (q (w 0x1e54021804b0872 0x10e6039891a812b 0x40412480951795 0x54c0818155020a) (w 0x10e4036807302d2 0x25644c807106a2 0x1e543538277165d 0x1fc5e581ed0616)) (q (w 0xd4404a80830102 0x1b403980711132 0x9dc0938b2e812b 0x7b43ca86a70212) (w 0x20c040807f1796 0x1b403980711132 0x10c11141098872 0x4040f68bcb0f2a))))) (q (q (q (q (w 0x54c0818155020a 0x1c40b488990212 0x40e21c806d00e6 0x884023845d013d) (w 0xd941b081ed0286 0x127449740479132 0x49e07581099072 0xd8402381e914e2)) (q (w 0x53a023c89906ca 0x11c5e58105024e 0x25421c807302d2 0x422023c0710206) (w 0x1e54080814f01ca 0x10e40368169008e 0x2d409284ae808f 0x1e5423d82e305be))) (q (q (w 0x1fc0a48bcb03da 0x11c0a580830102 0x1cc03684390206 0x16aa023c89900e2) (w 0x1b4c21987411b2e 0x15c45e407392f2 0x2f2c041845d0132 0x1fe0b684c30992)) (q (w 0x2a43ca805d1179 0x26444c891b013a 0x2f2c041816d08ba 0x1fc02384c30992) (w 0x165468d4047808e 0x61203fc1bd0562 0x2c345694083965a 0x1c344da88c4812b)))) (q (q (q (w 0x127449b409d8e1e 0x40e27888d48153 0x207a082ccb90309 0x12844b4410989c6) (w 0x29644bd4125813a 0x13c464c412798f2 0xc0425d8a3e8287 0x21020a4c65311be)) (q (w 0xf341f24125824a 0x1aa420d8be68297 0xc6148803115be 0x27ea0a7c2750309) (w 0x54e2ac8c590656 0x55607780e70309 0x164a0b4cbd716fd 0x15d44d142218b02))) (q (q (w 0x203c47185c48447 0x96c2c38c730b82 0x11a438881a90493 0x1c44011824884ef) (w 0x139c53c424988d2 0xadc38d8c9a85bf 0x31a2195cd8f0536 0xb665b6832d05b2)) (q (w 0x2d6a196c78f1bd1 0x102c1c883518fc2 0x2d1427f84230b36 0x349419682e705b2) (w 0x349c2ac856d003e 0x123c0048c23077a 0x9dc23484e509be 0xcac16f8d8f0492))))))) (w 0x8c388800714fa 0x3f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839342269609615743143273851691014),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9372085518360630149252),(13,314474552821352054828417941533),(15,4888612900724457923525961331974260),(17,16980123831),(18,62871780459304331032797317),(19,8117414157133615939717),(21,23928558387878532827359213299402252312),(22,14430126287),(24,59546533407031705667272838),(27,1324087980348203017),(28,886400735277397600360252645383),(30,108203214755541699262603271),(35,8412710680550916104292),(36,122607224676495),(38,138555177214076),(39,118211594215559),(44,7563885733583007129735),(51,76776124579933179719811265),(53,262466260059102798556430442500),(57,285857938298936282707408083334315654616395251412582444),(59,130302598054029),(60,596749970605233053198351302801),(61,38365811920806453636391324482660539411576364630033),(63,72544072604064736223764642),(65,72544072541029182968316036),(68,1044953324942975138),(69,549710363109187388973622886534),(74,7748766872050815147554488925798470),(75,6383334645262242160775),(78,16711688304),(81,38388006967746290789048373),(84,131955757547545),(85,73752813911220226362613907),(89,127008962437301),(93,262463237744553761984097722374),(94,16913473660),(97,136349911810069),(105,12080873621),(106,13208440776058035019846),(108,93696104730989123407650835),(110,28317776302989068642133190450579977017154502541316),(111,9445881505704490688672),(112,1787965339506745350),(121,1966243),(126,703177750965524787600768081940),(129,9445881515601102069975),(130,1080982118740410500),(132,1126020317460029597),(133,140754468716763),(134,1139530566855147724),(136,995397782834733202),(138,708130115659372115451963482134),(140,14093884491596093177907),(143,132505513427030),(144,21103948891881104918316399135075590173),(146,16107708528),(147,38388006882151508784439321),(149,314471831225602389870454898708),(150,38388006967746293205024816),(161,140202431144086),(163,48060594305461619596001413),(164,4612235524106072006685),(165,1044949476652384391),(166,5111761501465224958596606862622853),(167,1080964527896445060),(168,67103315957858958371430554),(169,72543961761470707582050409),(170,1080982120351064196),(173,819742003734659205),(180,8191322748762079879318),(181,9445881514500583710918),(189,419245490366227134823456305071734728589318),(190,32038674285319895036256262),(191,1040457422433869993),(192,9445818463007429730480),(193,9335151503865624060082),(194,131951194325124),(195,12282257558),(196,1116972980930379801),(200,1315079681447600132),(201,1747451633954234372),(208,99517413433477),(210,8707908163811694452869),(212,1376313),(213,1026919682631049348),(217,2576175538829538377217729230372929),(224,8449478085502700003490),(226,9187519004480523124904),(227,1035923583082487942),(228,1035927981531652230),(237,888879335955602834946219499542),(238,307041168527758110209454997532),(240,1720444884026351671),(242,9408924972110560174242),(245,140751918456992),(246,102266259734690),(251,628950012448033051433407537298),(254,111225344864159680141066285),(255,860288146155643045),(258,9002875899716178198676),(259,125355601207437),(262,130302598029444),(264,132506655170775),(266,115463853326510728799461423),(267,7646782895130054670844387771531317),(268,108203214755541699262930991),(270,140204712583327),(272,1135039062862012549),(273,1040437629076971656),(275,100617462079638),(278,38387674912839417496821815),(280,131402243891334),(281,8781690632659889864870),(285,96718677547953526489161745),(290,837766848812695697),(292,1085473625350676613),(294,123615100138413450204356614),(298,7932964725840985636894),(307,96718751334932021088870425),(315,1135039610201612345),(321,11363464596172608667668),(322,309519165776233357734605922340),(324,2109620692288900960889202582781972),(325,309519165776233357734404456468),(326,314473646385435442613838397520),(328,103366241058964),(333,104465887043734),(337,11437260579666835849238),(340,108203214755541699263078479),(341,134702926586006),(342,1071984270166966487),(360,93696104726487173115076630),(362,130870721258093759498174490),(364,5111736729969242346973608329674908),(365,931003453577830118814900486168),(366,5829873724570430832665),(367,77380661380299579031126178),(376,62642445476905408454064726708182335517),(385,14020088508101261893661),(386,262462633392378466706752110620),(387,77380661434362020106969276),(388,8892199937772761645215),(389,869298643609600157),(390,2031784),(392,1080963426908545158),(396,139101174472756),(397,1153061709118161055),(398,1711436585126035507),(399,80273342496889),(403,1139514621251829917),(404,42540468473846978284891310308854055068),(405,633901469562017888138926719126),(406,5192893615154119108663922715328674),(407,314474553079800153585719427120),(410,96718677547955176494858271),(411,14905541226988472623148),(412,117571946960034927953240108),(415,11806208971939372064785),(416,7748672788607977055102741042888751),(418,93696215663658443332821014),(424,2576175541247943486330891066114104),(425,1148524020670759074),(427,33854018585804027250196524),(429,108203214782563847118823494),(430,2535603293493525574025291447631910),(431,1148554257374634104),(432,860288145685758111),(438,1148555357825917087),(439,16980582629),(440,864791192133902361),(442,1144019320927789214),(445,108505778346419773397311553),(449,19275124449027009377925083120063979540),(456,17046683769),(461,869299192425062449),(466,36574359983910066288353336),(467,13208949690512576405571),(468,77380587539282838114705577),(469,9408663734191356371094),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(480,16980295704),(481,125358017388676),(483,1416267481397000367316435525618113706220552248),(485,628948804444726307817910976710),(491,999917328669073543),(492,8560329705974398378119),(493,1035945575865442438),(494,711647910324084761),(495,1062975419496824969),(496,11843318662559812943920),(497,12214804534),(504,15053020595190753755202),(506,923326993851793540),(508,932334193106534532),(510,9408974517204690960591),(511,986377388634980484),(512,119860593524899),(514,517249969098023308741178281742587857846316),(516,14020088513050675093573),(517,16912449657),(520,628946386297930151885222052014),(532,111225344864161882050388047),(533,7674638256168252850309),(534,2150170653798176453410861072367660),(535,13577312604388730724423),(539,1153061706769506511),(542,2576175541549805776640902447751193),(545,981902929958592655),(546,131406069620886),(547,1035950524204638342),(548,1474612),(553,420610109544301462175157514935315024281644),(556,7637744768021773295752),(561,59487456038678643604649163526769541223),(568,108207052178212438181470291),(588,8191322758108935544991),(597,96718677764131257143500817),(598,14093884496544365289527),(607,307041169708493860410606764060),(610,1153060607526084765),(614,9445872508949925167261),(617,72846599206873573071593605),(619,2576168110281206163007028504797209),(620,107598678099293235598630948),(622,262472003637517751443241058334),(637,314467903286622317148817997871),(641,17047683198),(647,9445881516150186696864),(653,15436906723),(657,911158025127196121707256872997),(658,7221260810945623479514783197593604),(660,14093884494345342033979),(661,1139543212446818480),(662,107599010140684363212816420),(666,1062977070777794724),(669,419247151880939454853340902423288399151110),(674,287221736446443472858439221268),(675,118211594518663),(676,96718751551107551914565649),(678,140204444623079),(679,1085495067304034440),(683,7932757550916841644097),(689,9408979009258305142946),(690,16711999717),(693,53174312725013603862971525003053858872),(699,140754200436965),(702,1711436585126035516),(706,136905574195369),(715,14020088509751603486811),(716,1144052860663316666),(719,1044960472708284614),(725,2271899778577775274351287710793772),(726,9408979020804116619426),(730,77380587593326032837787810),(733,77380587570808036982833302),(735,9408884439714182652111),(736,1044961019443880069),(737,1135039063399170220),(738,1135037413527748780),(747,1387141674270367769),(753,77380144848956864553672879),(755,1139538264443338957),(757,9372026984762030350542),(758,1080995317645164718),(759,1144046262788145343),(760,1144045712428351662),(769,8449455562004655816817),(771,105016045478050),(775,9445818464106941358256),(782,11363568183911840456729),(783,7932987261437885997188),(785,1148550411701772464),(790,63476924660179302297729896441815949334),(793,126035018231867610875183154),(814,140754468692183),(827,57733181517058012800630920),(830,287228385538451353318900047892),(835,7261652348470038079605539724869670),(836,140204712845502),(839,16980582569),(843,1022576255735541137062188507191),(845,9298240007367680368829),(847,16980295848),(850,6752301057431852613767),(857,968374535534575763),(859,517249969199427935163387257256507420803110),(860,122060220711091),(868,1153060608667254972),(869,1139535514053419196),(870,11363464597822077575193),(872,933445177517486532621052477519),(875,1720444884026638398),(876,314470018906806646048475709472),(888,77380661434350472751751330),(889,140202162667718),(891,9408965514402811355295),(895,16980582641),(897,8191322731717166416004),(899,1139543212245393570),(902,16712081601),(906,14093884498193834369086),(907,1153061708313116883),(908,1787965337157812228),(910,1751958533056086060),(911,1823994134176776196),(912,96718234826097957221376017),(913,7748447747163028619411),(914,1032479775975929095683020595220),(915,3514653),(916,3547445),(917,124826092412252981700476978),(918,702597280091775000),(919,3481873),(920,136353804714048),(923,3449113),(924,3514649),(925,3547417),(926,3318043),(927,16712081589),(928,262470492037476332793191841836),(929,3547421),(930,633883636688441236072824627301),(931,11843381719552337100862),(932,3547423),(934,3252517),(935,3252519),(936,1769972931565568044),(937,14499618272979467206722),(938,1783483730447679532),(939,114852565098911131977130029),(940,1819512527466643500),(941,1842030525603495980),(944,129359674799147903906914324),(945,3121461),(948,1117012568181407864),(949,2924855),(951,2576158208877581997968002529034272),(954,3547447),(955,140204443951249),(956,14020088509750529499195),(957,140202162667727),(962,3547457),(963,7933050311282644934790),(964,3991994022093203360272890240274414771796033580),(966,3318087),(968,92368775725188),(969,1148550411634352290),(971,120960708763793),(972,1134987379439861884),(973,9408807860375622238342),(974,3416405),(975,3449173),(976,3514709),(978,14020088509751603241019),(979,140204713033943),(980,1143994578694602878),(981,1335417),(983,3416421),(984,3449189),(985,8892375584755768672420),(986,7707625167042290613445144036737044),(987,132506655056068),(988,963850593599782998),(990,3449191),(991,3481959),(993,9372044968370992496788),(994,1148524020670759033),(995,76775645027646455489872070),(996,5172633490890096238072543470485671),(999,2393604140929220610521119093817382),(1000,3481969),(1001,67103426737411388725264541),(1003,2548021),(1004,80273342496792),(1005,1044961021591363717),(1008,14056963984600561680440),(1009,1148536115432800415),(1012,657604719426961424),(1013,1121499673590669445),(1015,93696104744499372399837215),(1016,38388006967746293204910118),(1021,16712081640),(1022,11806641322452408827960),(1028,42540184495342543738152331938033320096),(1029,38388006967746293205008422),(1033,2454463750953809455401036138545184),(1043,13245334269153927553118),(1046,8892375598502147072133),(1050,2576165636215955190224169480749087),(1055,2150158270771006118243477641109550),(1061,93696104730988573517619222),(1063,810733703222796349),(1066,1135028616025440412),(1070,7181353014),(1073,132506520191109),(1077,127244497174535090051661844),(1080,711649014467035166),(1084,968378385771675807),(1089,96767560523909),(1091,13208413748962578186278),(1092,72846230064824316528500898),(1093,37781330191917463363649565),(1094,13208413752811003355174),(1095,139104865665144),(1096,38388007003780587916345400),(1097,14020088513050473963580),(1098,38388006751547669480865821),(1099,11437274089914821238809),(1101,10604191774),(1102,314474553374970576210902892599),(1103,4464580473187998277652),(1104,1031424932129906845),(1105,139104664338552),(1106,108206203191135883687157858),(1108,1139548159443738805),(1109,80273342496881),(1110,127548785221701),(1111,14020088513050675208252),(1112,73753035317191153055801508),(1116,9408663734191759048854),(1121,1711436585125765173),(1126,1035927981531652233),(1127,2454458798286957949166765570514961),(1128,1491011),(1129,2454463750953809455402135918673952),(1130,9445881515601102094555),(1131,77077212323164327993647254),(1132,981902930092851399),(1133,11419297443523356503000328712447608569970748006422),(1134,14093884498193834369118),(1136,32039153918684608174850087),(1137,1044931882184417413),(1138,869298643609600052),(1140,16712081577),(1141,756683909819277361),(1146,38388007003775639510040632),(1149,1139543211775754445),(1152,2576165636215955190226369040875551),(1157,96718234826099057001693229),(1162,132504440086664),(1163,633902378470167539337812926622),(1166,20106967047816328580607980009158869009),(1168,299616552193046385068060434461),(1170,1116972980930379896),(1171,77077913376038258994585776),(1172,9002835366219214913669),(1174,9334876759545986842757),(1177,517280377703750247552593811978326181847060),(1178,14698602631),(1181,138000857333908),(1184,140202162176147),(1185,11806776483217989402680),(1188,1044949476651892871),(1190,21104030014080092151882122247295901716),(1191,933444573054567718107344601165),(1197,9445602264932655841437),(1199,124826276857169123924820030),(1201,108203399286036679835312166),(1203,7748766888976957276835357435682910),(1205,115154464471884667940544548),(1210,96716463916146683877253149),(1211,846776247090651269),(1212,14093884498194169839678),(1214,1144045712428294318),(1215,14093884496544566927422),(1216,38388007003775639375806520),(1217,3383607),(1218,2547993),(1219,3416445),(1220,7564052382712138514580),(1221,40545125428329583929042467048068522076),(1222,7748648029807043665453314189025305),(1223,7261909810680282510471119617310798),(1224,3383679),(1225,3137917),(1226,38388006990259340922232861),(1227,14430101654),(1228,84627205701971148200394760),(1229,38388006967746293205008432),(1230,2535603292889062664220725840937040),(1231,93091900048575593386844185),(1232,134702322122872),(1234,2072825),(1235,14130750960895399886904),(1237,1116981226327506974),(1238,127556302217379),(1239,96718234826099057001496593),(1240,140753663410396),(1241,9408979022449692917917),(1242,17181909161),(1243,1148518522240098454),(1244,1098947586364833816),(1245,9003074083391570215081),(1246,6567757045053180526616),(1247,8560329705973257527465),(1248,16980582631),(1249,127008962699430),(1250,1017869596650553368),(1251,2629941),(1252,127008023134358),(1253,14093884498194169970782),(1254,17114833115),(1255,138554371768461),(1256,14093884498194169970750),(1257,9445881522748867313852),(1258,122060220391559),(1259,14093884498192558989367),(1260,140202162176135),(1261,3137857),(1262,12544330956260445290516),(1263,140753663410336),(1264,93996380822013768234164253),(1265,2040049),(1266,869296994543542434),(1267,13245271212161739063376),(1268,16712106153),(1269,314456417052422382028715196441),(1270,968374537145360519),(1271,314473646274736963223181254703),(1272,968383332164452484),(1273,631407152995754114171500994708),(1274,136348636741648),(1275,9445872513898734166197),(1276,8449478081104519176354),(1277,1080990369707925609),(1278,104465886789779),(1279,9224471041622993944754),(1280,127557107761288),(1281,3416373),(1282,9445872508950931939516),(1283,1080989263015518232),(1284,8781695141206178586793),(1285,1139511323186667668),(1286,127558852304982),(1287,1148522920622260386),(1288,14130498728525914570784),(1289,314474553190503135476223541328),(1290,59487313999912299240833095701996822626),(1291,9335178535359261147297),(1292,8458079279276121550873565743300653),(1293,3449209),(1294,63777589254200074196631684),(1295,138553766912117),(1296,1153054010657964239),(1297,3383655),(1298,116010759012502),(1299,1153061707037810871),(1301,1121499673590669476),(1302,8892402627796627103920),(1303,633901471333153050184327495877),(1304,121509860630685),(1305,2576175538829538215070548445495328),(1306,1148554809747947679),(1307,93393984208754786039144470),(1308,1085473624411127944),(1309,2393485284176568275008929151631392),(1310,9408979020254428192974),(1311,11400650854583918886972),(1312,2535603292888287675761057945911316),(1313,93696104744499372198453273),(1314,37783433354930696478933021),(1315,21104030021515892747557267085877198886),(1316,208915598770267),(1317,9445818460806594298029),(1318,2576175539735826751411898984890400),(1319,16980582632),(1320,8560329705974398599375),(1321,77380144830929270763659426),(1322,96718751334929821528743961),(1323,93091900066591091609247764),(1324,3137847),(1325,14020592917858611003484),(1326,623995533130310267332200071364),(1327,139100368904339),(1328,1139514621721690274),(1329,93091568025198314727579684),(1330,1139531116677685405),(1331,21103847425351937720198863931708792852),(1332,9335151503865019850899),(1333,93696104730989123407880230),(1334,309504657153562302308401053728),(1335,11437553318590417379366),(1337,140203907670235),(1338,1139511323186667653),(1339,14020097521899533074524),(1341,14020097521899197399100),(1342,1085473625350619293),(1343,8855464076159572877366),(1344,14020088513050473963612),(1345,2352920464969264934159934936055828),(1346,633898146455017629238124593176),(1347,9445818464106941382829),(1348,633901471333153050184327495884),(1349,1148555905367113890),(1350,2535603292888877994092713793224736),(1351,309521886043632799601534566432),(1352,114852565098911132782436397),(1353,9445881516150320652447),(1354,12080873493),(1355,9445818460808204886185),(1356,114852565098911132782657613),(1357,633901471333153050184327233708),(1358,1098981675453816996),(1359,106113676853272),(1360,1148522920622260345),(1361,2576168110282645202702860428959782),(1362,9224471039423098011795),(1363,63145550647122476797166260155119796292),(1365,851279847053607069),(1366,309520072839492420532810653728),(1367,86441664383096057816621070),(1368,11363446580124630417433),(1369,93696436745360301518741529),(1370,1720444882952634419),(1371,16711590057),(1372,11806208974138932191257),(1373,1044962121102794887),(1374,72543150154257864512987270),(1375,1335383),(1376,62870636653085369849487502),(1377,1878069767848763421),(1378,14020088513050473570349),(1379,16712007861),(1380,626470506219305353637587714210),(1381,140204712976591),(1382,160950945523586523114898718742),(1383,17114800297),(1384,990910129481449631),(1385,14093884496544566927454),(1386,9003056068993060806820),(1387,2150128559605231334346751075393563),(1388,3137895),(1389,136905574195432),(1390,136905574195431),(1392,16712106177),(1393,16711688373),(1394,3121509),(1395,13171538285660035973180),(1396,127008023134415),(1397,96718751334929271772938265),(1398,14698602694),(1399,118210788761747),(1400,118210789040275),(1401,9150553435095270719608),(1402,1148555358362935479),(1403,9445602257236074447005),(1404,7121267469051774681250),(1405,77380550614268394799202460),(1406,614092010897345138692159750264),(1407,9372026980360896454806),(1408,314470321470415540720478142508),(1409,8560329707621518287023),(1410,16712106215),(1411,767600205018230451037509443606),(1412,13577871053491706396720),(1413,9445602261084029599901),(1415,140754468577440),(1416,1148557009375387855),(1417,1153039715865460895),(1418,1153054010188095648),(1419,1153041915559805085),(1420,2687522940597810392166052726667888137140109344),(1421,1098981675319574661),(1422,1376343),(1423,2535563670948496279326200072478766),(1424,16712081639),(1425,96716463893624286150385689),(1426,100617259835415),(1427,9445872497404247711892),(1428,77380144655277889642840224),(1429,1040435979809603759),(1432,1148524020133937318),(1433,103366240837765),(1434,105014636109975),(1435,9445872508951536099516),(1436,1044962122310688903),(1437,73753035317191151377784965),(1438,124807187701924),(1439,1153054011731779760),(1441,140202162569366),(1443,14362288214),(1444,5152348602382944499075917903282326),(1445,14020088513050674954269),(1446,1031423832416747653),(1447,131403921899695),(1448,76473819180408546650243222),(1449,108203214782563847118823462),(1450,1044962121102721159),(1451,140202162667670),(1452,17181909173),(1453,14020097521899533074492),(1454,130870905739045294737457183),(1455,9408663735841026490518),(1456,126035128867289459990233148),(1457,1148524020133961878),(1458,14020097521898996146268),(1459,100063678767157),(1460,104465887043719),(1461,7748474768760792842387),(1462,1135011022027219100),(1463,118209782268051),(1464,77380661380303427791585442),(1465,9298194926832661831741),(1466,138003139313814),(1467,77380661294708645384437919),(1468,14093884496545103724606),(1469,77075699505508196780597405),(1470,968373436358566035),(1472,74961333785352945877303326),(1473,7220825055145248243908484553678899),(1474,7261716721353888740840251425882213),(1475,981897982156210240),(1476,127008492937426),(1477,139652608172158),(1478,7674638256169058181253),(1479,1148557008100139191),(1480,1031424932129874068),(1481,1139543212446761136),(1482,14093884494344268242975),(1483,1032478869355459468290238750770),(1484,767558489956262898957153460249),(1485,115758115495227372037423126),(1486,107599010140684363347304516),(1487,9003056068993060470917),(1488,14020097521898996146236),(1489,14020088509750529450013),(1490,9150553421901131186296),(1491,14093884496544902029359),(1492,1148524020133961863),(1493,15436030054),(1494,1044962122311065735),(1495,93091014645394101443600404),(1496,1148557009375445182),(1497,108203214755541699464142895),(1498,122060555919505),(1499,981902929958592674),(1500,2535593373953062383484314709131286),(1501,107598678076773038438522948),(1502,1085494517749563588),(1503,14094172729670303096935),(1504,16980426854),(1505,1071984270166999255),(1506,96718751605150747711701024),(1507,1116972981131706488),(1508,108312969494662),(1510,96718677547956825762471984),(1511,9408924972110560551080),(1512,122060220710935),(1513,7932955736241568268447),(1514,118207567093831),(1515,122060220555414),(1516,14093884494345342009403),(1517,140204713058511),(1518,77078356138419626764943519),(1519,14056991010046415265854),(1520,9445602263833748308143),(1521,15385156583353704218684),(1522,1148548762098712766),(1524,74961592138865116760277112),(1525,9150553435095270621214),(1526,314470925933374897526504087590),(1527,124826276771579287373799446),(1528,9408924967160811716770),(1529,38388007003778938716012600),(1530,2535581006341135292622127065735221),(1531,7261652348470038079608838326902822),(1532,1044962121573073032),(1533,2576175539735826751410799204818976),(1534,1085495613099917444),(1535,8191322758107861598354),(1536,2941239),(1537,108505446021268330798006310),(1538,77380661380303426583543967),(1539,115759000938956105846038547),(1541,114852565098911131373150237),(1542,15089945617330784911409),(1543,1148536114761842847),(1545,1085473625552068770),(1546,1080990362527146008),(1547,8818579599613347905704),(1548,1080983771162443888),(1549,2393485284176568275008928950255638),(1552,1044960471164190852),(1553,127557309087877),(1554,1044960471835836614),(1555,1080995317645164735),(1556,122059549311133),(1557,122060220588167),(1558,8523395679379461947524),(1559,8412652158497523302532),(1560,1148536114761867423),(1561,963836846482661433),(1562,59489443474633438990124932787111059488),(1563,881448370989392170525762625604),(1564,1153039716067057823),(1565,1148538315932745878),(1566,93695551342177711003418671),(1568,139104396026032),(1569,2576175539734830604710621661626397),(1570,14020088513050138124341),(1571,1144052860663316671),(1572,16711483516),(1573,1148554808942387357),(1574,140751381201055),(1575,1031423832416821381),(1576,17114800372),(1577,140754199838820),(1578,14362673273),(1579,9445872513900143747292),(1580,1080989266169765993),(1581,136902151045244),(1582,2040037),(1583,136905574113449),(1584,14093884491596093440062),(1585,1148554810285064352),(1586,824251101457080452),(1587,139104395968732),(1588,8486358058452854882472),(1589,16644374553),(1590,62871706577752443885592712),(1591,1376377),(1592,14362673177),(1593,1153054011597586608),(1594,1148545463832297679),(1595,17181909221),(1596,11437553313092724842521),(1597,8855419053362740609158),(1598,120960709157024),(1599,1153061708514320574),(1600,114852638899398225093468189),(1601,93091568025198314593337373),(1602,69218567184781239748165789),(1603,995415378242019352),(1604,122060220457095),(1605,122060220211335),(1606,131956026777806),(1607,14020088508101865996339),(1608,12544781373949824614420),(1610,108207678930658481849253958),(1611,9445881516150992003248),(1614,17114800309),(1617,8191322758108935348359),(1618,9335137996365948010660),(1619,279808000370424893023302664236),(1620,93698798207824914244902934),(1621,140752254009439),(1622,77380661420845722727334094),(1623,132506722009224),(1624,6936696433976968110220),(1625,93091900089111838659616788),(1626,138003609215111),(1627,96716463925156082222342169),(1628,14429708423),(1630,16712081637),(1631,118211594346655),(1632,127008022716563),(1633,1153061707105099984),(1634,2454463750953809441888038166110230),(1635,77380144857966262831538351),(1636,15503941847),(1637,8117288054694580748349),(1638,120960171901087),(1639,126034796609696959604080660),(1640,77380144830940267020861616),(1641,1071984270166909094),(1642,1071983719337091241),(1643,8560329682331811217544),(1644,999913480244158621),(1645,11437553318590417379350),(1646,108203030288100962167349295),(1647,1040432131183288470),(1649,1031424932129833108),(1650,1040424433796546693),(1651,1067480670338154694),(1652,1144046262788145329),(1654,119860593524760),(1655,14631444615),(1656,999920077515235473),(1657,14698602646),(1658,792726454291046533),(1659,126035128795205474451865645),(1660,131957436235919),(1661,136904701288617),(1662,119860794368133),(1663,8486529194685113376822),(1664,7121294493398921978018),(1665,20771641897890264323577387452530417693),(1666,6936791010669057196179),(1667,8560104494653659848837),(1668,130857387729111),(1671,14094316844858177626215),(1674,16711688361),(1675,19647332235247982129446937),(1676,96718751334932021088878623),(1677,76775645023141754001875113),(1678,16711983273),(1679,1121528813266370767),(1680,73751411787505796151033880),(1681,122060220588179),(1682,139653412757623),(1683,112713230516357),(1684,77078245444448234050519202),(1685,2393485283571957786742675004956694),(1686,11363487114170745634845),(1689,4259615217133407037068699517697311712884391967),(1690,309519165997544756919495245870),(1691,16711999681),(1692,2576175539735826751410799204630559),(1693,1044949475913965713),(1696,134702926586022),(1697,869295345343234198),(1698,13872496543862660833336),(1700,314474553079768622890031177759),(1701,1693419988264484920),(1702,14130777979743512600646),(1703,100617462005910),(1704,2576175539735826751408598570754077),(1705,12752183459),(1706,140752254066895),(1707,7121258459652959781012),(1709,855784545857036423),(1711,1035947774888738918),(1712,1040445876421034153),(1713,1135037413527691436),(1714,132504305868936),(1716,4649875534352929801884490989693627884810420230),(1717,1085493417432424617),(1718,815233455163146264),(1719,119860593524904),(1720,9150409306713055330424),(1721,100059182440469),(1722,14020088505352482988085),(1723,29233467219286267020100236437038176639956897906694),(1724,93091568025199964062130196),(1725,756690507694350397),(1726,9335137994714465509540),(1728,131953475846165),(1729,1153054011597127849),(1730,100063678832697),(1731,1085469776657326242),(1732,9445872496305608327192),(1733,1031427681043259561),(1734,1153054011731345577),(1735,869299743725289634),(1736,1040432131384615062),(1739,115457101795695841719599151),(1740,5131922579947303091869184766943368),(1741,549947482372259778042607226537179384807430),(1742,21104030014093996422269793254708199468),(1743,111225861386506744799698991),(1744,38388006967746293205090369),(1745,886420382720331310691951353880),(1746,76775645027646455489609894),(1747,5172482445580949881309593787973768),(1749,574473699359187614263772512390),(1750,1117014217448464504),(1751,1085463728806461576),(1752,1044960471768170628),(1753,9445732879218595061911),(1754,7748791630851748451635522859499567),(1755,111225344864161882049978405),(1756,121509860581523),(1757,115457101795695838296924199),(1758,1035953269896061033),(1759,16643981399),(1760,1153060607727231133),(1761,127557309071495),(1762,132506520756388),(1763,1117012568382750840),(1764,7342628397935618048132),(1765,1035927981732978822),(1766,37782916652441848634556445),(1768,309517049787010571166598676524),(1769,140754200354985),(1770,85770296336408),(1771,97020982920442816355557398),(1772,14631444613),(1773,132505782591621),(1774,2576138394884560044429112944885777),(1775,1139547059999326328),(1776,1040432130579267720),(1777,111225344864161882050142255),(1778,115457101755155197461012511),(1779,9445872497954875834528),(1781,70126110189806989656260740),(1782,1044961022799421573),(1783,9445872508950931792053),(1784,5192928283521582371481575832928444),(1785,2072663),(1786,11437661439067005837365),(1787,8523395679379462021252),(1789,21103847425351937794003856275733348372),(1790,136905372713120),(1791,140754602811552),(1792,1148554810285162711),(1793,1144014372185055295),(1794,1035953266741813272),(1795,127556503347336),(1797,14905446628856040898589),(1798,1116998264529788953),(1799,93696104744499372399779865),(1800,62870046294216368882516103),(1801,1076480171736342663),(1805,1148536115768598711),(1806,2576175538829538215067249373610015),(1808,107598678099293235598630980),(1810,314470925933374897526839713823),(1813,1085464278830751877),(1814,115460348697398782632910958),(1815,134705074331846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb621b2c41d0b89 0x184c2b68c1704da 0x1c44011839918e6 0xf3c61143cd88d2) (w 0x17c430a44238ada 0x355221cc4690112 0xfee1f983fb099e 0x1394225445d8be2)) (q (w 0x1f8453b444b8792 0x12c4205839108f7 0x112c00484df0a12 0x1174309859b0b6e) (w 0xd641aa8d25010e 0xcb40bb83951b1e 0x1c4461c80031652 0x287c0038a7d04ee))) (q (q (w 0x11a42118dbd0046 0x117430940878492 0x363c1aa838f0416 0x5de23487110046) (w 0x9de12583991011 0x184c1e681df08b9 0x1c441d084690046 0xd9400f89b0871f)) (q (w 0x8c50f87110416 0x5dc13b838e803f 0x305a13bca7d0e22 0x139c57a86e90c82) (w 0x84671438f86b2 0x7c16c81a710c6 0x8c19682770416 0x108c1c7800714fa)))) (q (q (q (w 0x7e388824908d2 0x304c21c8579010d 0x7c1a7835502ee 0x1c3888a7d071e) (w 0x7e23484230492 0xd42043c4a11045 0x292a0bbc6530602 0x88c6d541a784ae)) (q (w 0xfcc001858700c2 0x126c41b4223877a 0x11a41118c548493 0x2ccc2244223803e) (w 0x1444253851284ef 0x238c2e085c485b3 0x8c12d85871b06 0x7c1118c550e22))) (q (q (w 0x1284124401f824a 0x17c40de87b28447 0x360c2e281df0412 0x8c12d85871b1a) (w 0x2db42f8432d8e22 0x2a5c6c782df073a 0x2eda1c8c9f902fe 0x1c44612832d144e)) (q (w 0xe444d6808908d2 0x26b45858d8d0112 0xcb6388802304b6 0x39c30f83af07c9) (w 0xeb41f2439181de 0x33cc5db800f0026 0x22141cac0890722 0x2eda196c469065a))))) (q (q (q (q (w 0xe660738af119e6 0x3bc49a8997001d 0xe541cc8bfc879b 0x26c21e6c3cd08d2) (w 0x161c442443989be 0x49411183cd065a 0x15b4506432d803e 0x22142c389ac879b)) (q (w 0x69c1c8832a88bb 0x1c4401185871616 0xe3c2f844a788d2 0x292c2db856d0c26) (w 0x29f419581df04ae 0xfcc23487110046 0xfd212bc45d094e 0x117412b80ef01ce))) (q (q (w 0x49400f832d0446 0x95e4618740803f 0x2d6c196c1fb0505 0xd343a0438f85fe) (w 0xf841c6445d868e 0x129e17486cc87c3 0x2e614380b90a75 0x333a257c7010cb9)) (q (w 0x14ee547877f0c56 0x10f22c9c62b1889 0x1d8c62245958d26 0x170624e89028b6f) (w 0x11042f786db0d19 0x18dc6a089bf0aa2 0x15cc34581bd0ae6 0x1a9e3878dd28bdf)))) (q (q (q (w 0xf82330c66118bd 0x127447643e1847e 0x2b3c31b83cb079e 0x17bc2b285730d16) (w 0x22cc2f7c5ef105e 0x1c6e2f7882a8d53 0x2c123adc2fb0eb5 0x22d23c7c4490cca)) (q (w 0x16dc14347959a6e 0xbdc32c86310c52 0x1fdc2c982868b6f 0x19643d187a10e52) (w 0x3804638459385ee 0x1e8e17b8ba11196 0x308c57883b30795 0x127445d83cf1c02))) (q (q (w 0x1c84406846b1576 0x15c43d187f90f0a 0x1e5445e82f70352 0x1c6c2b285ef0d52) (w 0x13a46e043cb8f1e 0x1aa64d280bc8acb 0xf2e2f788c50796 0x2892041c1550105)) (q (w 0x20e04188ab0386 0x4a20e1c44d1845 0x130c00441118222 0x2c841e545ef8992) (w 0x12c42cd856a8797 0x1dfc3fc8a7b188a 0x1a4c2348a030e52 0x57c533456b85ee)))))) (q (q (q (q (q (w 0xb6464385128e37 0x1e8e56384488f2b 0x211a3d9c3911391 0x3da3f0c93d093a) (w 0x59c39c888101b6 0x1ea441087671982 0x16c03185d7018e 0xaec17b884700a2)) (q (w 0x244c4b98c2307da 0x332435389c11716 0x15c41e58cfb0892 0x1ea646587e1079e) (w 0x19543d78987154d 0xccc5dc47e18b3a 0x155470983ec8fef 0x171c25643eb87d6))) (q (q (w 0x1fb40d689910aa2 0x20263498a7b148e 0x202212bcac504ad 0x15ac31b82870906) (w 0x1c2c56e854d0f52 0x20c442082bb05ee 0x112413186570ae6 0x203e35383cb19f6)) (q (w 0x1bd431b88090f51 0x98c2b9868d18be 0x202617b83cb0576 0x253240fc33b1835) (w 0x1bd43d4833d0906 0x195c2b9868d1012 0xbdc1e582bb101e 0xcf44a645738892)))) (q (q (q (w 0x20c467d85728d1b 0x198405e45738d4e 0xec00045738ae6 0x613182a7054a) (w 0x43201dc5731055 0x2400780130aae 0x2ce45aa42a5898e 0x17bc6dc83ae8aaf)) (q (w 0x19866ec8c228ae7 0x1a9e22f8455170d 0xfaa404cd7b1191 0x22d21f5c0430096) (w 0x3c63d48099012 0x13246dc84c3101f 0x203e009880e9133 0x12b2233c46719e1))) (q (q (w 0x18c431482a714b2 0x34d2455c33d0cf2 0xba454148df8b9e 0x23b60b88b1285d3) (w 0x19f22e0c5c10075 0xbdc32c803b018e 0x1e3c4e080bd067a 0x1c2c2b5467d8796)) (q (w 0xaf433e89370bae 0x19642b8803b0796 0x270405e878f05ee 0x1ea42a680a88ad7) (w 0x1ea22a6c03b0ad6 0xf2c198833d146a 0x19f624e803a8ad7 0x15ac3bb894d0f51))))) (q (q (q (q (w 0x2ae43908873102a 0x31c2eb8a030efe 0x170417b854d0cfa 0xec1e5878f057a) (w 0xee4e080bd0ae2 0x294437988e90f8d 0x2c1431b8639038a 0xf2c14e803b079e)) (q (w 0x1a3201dcd370ae2 0x1d8c52b41c585ee 0x22621e5c6590d5e 0x153637a8c631bfe) (w 0x1e9c21b8db30889 0x2bea21bc4e7147a 0x32b437183f30876 0x12ec5b2444591aa))) (q (q (w 0x1ffc4c38b4a8ad7 0x17061808b4a8ae3 0x1a2c563864b0892 0x35d233ec5890d26) (w 0x2b1c2ce84490976 0x162433e89131296 0x1a3616387208cfb 0xfbc03188471042)) (q (w 0x14042248e21076a 0x2b1c17e86550b3a 0x255c489894b136a 0x1e3e68a85890076) (w 0x18c41d868d1031 0x11cc30e89c48d1b 0x1a341f783b50912 0x140422484bb0192)))) (q (q (q (w 0x2dcc32a89b5158e 0x1e3c46e893f120e 0x1ca44c8879f0f62 0x1fe43f687f30f0a) (w 0x146c68a85890cfa 0x2b3c26880bd1a3a 0x111c33044738076 0x3a407684e3030a)) (q (w 0xd0c155887b01c6 0x2b1c22489950662 0x24344b686750d16 0xec239895111ee) (w 0x34542c484d1159e 0x264c5d042ab817a 0x213c239c8dd088f 0x216c42c8865158e))) (q (q (w 0x3474155885f10a6 0x16242688acf0076 0x216a155c0bd1a2a 0xec051833d132a) (w 0x15c230ec4490cf2 0x241c42988dd0602 0xec22486590c3a 0x15c605e86931a2a)) (q (w 0x15c226bc2c109ad 0x15c615584d1156e 0x20844cf89c70e41 0x187617e8063108e) (w 0x1dfc27189751101 0x98c15d8dcc8cfb 0x244c2ce8ab70892 0x594445478f9a2a))))))) (q (q (q (q (q (q (w 0x1ea62358821047e 0x10fc4078ac30cf9 0x1ea41f783ed0776 0x112413182bb0c3a) (w 0xbf43c7894b156e 0x2b3c2b8891310ca 0xaac05e8d150b12 0x29ec08b8286887f)) (q (w 0x196413182bb0036 0xb0465b401b85fa 0x15c655b8448822f 0x1ffc39489870036) (w 0x25b442f89d7100a 0xaac21f8959121a 0x2f42688acf1a2a 0xaae17b85708037))) (q (q (w 0x1c6c43d84e90151 0x112417b82c7018e 0x21043458ac70c96 0x274486896d0b12) (w 0x10fe05e84d1159e 0x317443a84e9125d 0x261c1338ba1093a 0x10fc40287ff0f0a)) (q (w 0xf6a30ec2c7017a 0x357c40c83ed00b2 0x13b427187210d1a 0x1fe443b878509d2) (w 0x24fc2ce8ba1087a 0xb1c30e8ad31a3a 0x10fc00d84d10076 0x26d428285010b12)))) (q (q (q (w 0x16243d180bd0d26 0x20841da8d3a8037 0x1e143d887211c42 0x5f202cc7f90fe6) (w 0x17e40bec03f0426 0x288c3e8835b16a6 0xa1c653875f0eca 0x15f43158621096e)) (q (w 0x1644498a490f4a 0x31c163828b031a 0x192c224855b0b3a 0x34743458ac71296) (w 0x6c4ab892b12ca 0x10fc01d89b50a02 0x6e2c480bd159e 0x347441c8473108d))) (q (q (w 0x2b3c01d801b1076 0xaac21f80bd09a2 0x5f4197401b817a 0x2b1446180d516a6) (w 0x1ef4224859d0ab6 0x20045638905130e 0x172446e8d1d0ffe 0x242448986930cea)) (q (w 0x6c2c48d15120e 0x2f42688acf0076 0x10bc202401b887e 0x27bc1468e211186) (w 0xa74468859d01aa 0x20043de87af0b92 0x2b1432c88030fa2 0x23743ff89870d26))))) (q (q (q (q (w 0x84e68a883082fb 0xf941f7805b07b5 0x138c353880f0776 0x31e443684e909da) (w 0x162400d89050426 0x244c46e88050eea 0x345401d8907159e 0x84e21f84d1017a)) (q (w 0x84c0bec55b02f9 0x6c21f80bd09a2 0x244c484803b120e 0x16243d18acf1a2a) (w 0xaae22389d68427 0x2d8414384870af9 0x101632c8a03130e 0x3744653842f06b5))) (q (q (w 0x15f43d28a49096e 0x211a21ec55b0b3a 0x1fe439484878bae 0x1eec3e68c3d087a) (w 0xa7446884050eda 0x25942ce82630cb2 0xa140c6855b0cf6 0xaec17b803b12ae)) (q (w 0x17fc2038ca689db 0xaac27645ff8bf2 0x13a449e42ab85ee 0x98c521849d1102) (w 0x255c33d84870fae 0x198c4dc803b159e 0xaac17b867f1296 0x10fc00d82130ae2)))) (q (q (q (w 0xaae56784d1017a 0x2534243c0c71075 0xbdc15580a3067a 0xec10985710576) (w 0x1a3c00d843f017a 0x84e3498a8e8037 0x8940ef85c518e5 0x11a46128a8912fa)) (q (w 0x6e474801a83bf 0x17e43c681f1066d 0x1f444c7871509b2 0x1fd415489910f62) (w 0x2d944ce87ed0fe6 0x17241bd85170cea 0x7c6349855b0b3a 0xec41d80a30ae1))) (q (q (w 0x35044c88bbe8557 0x202c44981ad0fda 0x198c224883905ee 0xaac4f4882f0cca) (w 0x2f4349803b1076 0x34544188589149e 0xaac47488408557 0x145c2ad8bf48557)) (q (w 0x2b3c1558846887f 0x261c64784048557 0x6b435b44058b3a 0x76402c81d5046a) (w 0x1c84410846b00c6 0x62c0c684050efe 0xbdc06382c70516 0x11244b6855b0b3a)))))) (q (q (q (q (q (w 0x1a3c4a5864b009a 0x34743458ac711d2 0xec4ab892b1226 0xaac68a8589159e) (w 0x142c64883ee809b 0x20640b7846b00b3 0x13b632f868d10ee 0x156c71088ad0bed)) (q (w 0x1ec427685c91b42 0x1c842db85930fe6 0x197c063859d1126 0x1dfc13387cd0d26) (w 0x5bc02c44ed85ee 0x3da02cc46b00c6 0x59c0298387164a 0x1ca40bd80591036))) (q (q (w 0x164c35788f70ff2 0x31c2c483cb0b6e 0x247c31d82f70cbe 0x3b4054405992b2) (w 0xcc419e8a7f0566 0x21ec331863b070e 0x946d840a984ce 0x11ac0318c1907de)) (q (w 0x217c40d8c290212 0x2a40ab816302ce 0x21ec33a834100b2 0x18e431a869312a2) (w 0x99c3ff87350cc6 0x162427682f70efe 0x1e1413340258076 0x3b429f887b0f82)))) (q (q (q (w 0x24dc2488493078a 0x12cc25b8b01093a 0x1894317891f12a2 0x29ec35788f70a3e) (w 0x1b341438baf1742 0x280c4c385d70506 0x197c063803b004a 0x9631c82f70d26)) (q (w 0xd0c13389db0e29 0x30a4666880e80b3 0x2164258816d0212 0x197c4c38ac314f6) (w 0x11c42a40a985ee 0x142c07683db082e 0xacc6ad83ef07da 0xcc4235806302de))) (q (q (w 0x1ffc39086d3102e 0x16443a80a90efe 0x19d405185c911de 0x23a4012893f128a) (w 0x18d431c863b0cc6 0xbdc34985890076 0x3942494025817a 0x944f4404788f2)) (q (w 0x293c155804d0036 0x28fc4cf40258b12 0x2a632f84bb0602 0xd2c3ba88050e29) (w 0x9fc5cb434198f2 0x101426c8e2116ca 0xd6c3dd87af130e 0x12744818e2f078a))))) (q (q (q (q (w 0x241428b859d0ab6 0x24342e489e90cc6 0xec48386750cbe 0x345452780bd0d26) (w 0x6c01288e90b12 0x962b8804d0556 0x9fe131833d1505 0x13b64078cef1291)) (q (w 0x15c62c482c70f45 0x13642c9c2811125 0x3543dd87af130e 0x27a42248e2f078a) (w 0x167424e8903156e 0x243401d89070d26 0x2f432b88e91a2a 0x347448245b78d1e))) (q (q (w 0x13401285710b6e 0x6e00d8d150556 0x7cc4c38dd116c9 0x3543f8880b0f76) (w 0x38bc6a083c5035a 0x136c198834d068e 0x9646e871509a2 0x71a026c3330671)) (q (w 0x9d415982b506ce 0x692155cc650f22 0x137c6b741a58406 0x7ac289850d08be) (w 0xc5e18b84488667 0x22f456187bb01a9 0x2bb463b8449078a 0xec45f81a915c6)))) (q (q (q (w 0xce638688c50e1e 0xce41a6cb1d1175 0x213425486f71196 0x379c44c8d6f1192) (w 0x1c3428685110826 0xce63878171189a 0x12c44c38b6518a5 0x117c46e85130ffe)) (q (w 0x232c34f8d6f1192 0x134427784e909c6 0x231401d88bf0672 0x1c3c0b88c4d0e1a) (w 0xec27088d48673 0x1dec2738cac8953 0xd34270c6390c6a 0x1c34387803b18a2))) (q (q (w 0x5d444c833289c7 0x23743ff8ac3109a 0x1c3c01d88bf0352 0x231427188cb18b6) (w 0x13be57184490e1a 0x22f41e28d4d0049 0x22cc5708c5d1c5e 0x230445b882b0682)) (q (w 0x1c34462803b117e 0x138c465833910d2 0x96571844918b6 0x9426884e509dd) (w 0x156c5ce4025869a 0xee40c782888673 0x184c3488a5a831f 0x2c6c22442898dc6)))))))) (q (q (q (q (q (q (q (w 0x20ac0128c6a89c7 0x6bc0d880ba89df 0x108e21187b28177 0x21a22b8c56d19a5) (w 0x3324330446388c6 0x16846db85268bef 0x22fc01d88c68b43 0x18762b686228c27)) (q (w 0x1f743ba89910c59 0x188e33c833d0fce 0x6a442688091885 0x236a316c6ab116a) (w 0xcec0d488c50b3a 0x195445a815f01b6 0x172401d88be8c5f 0x18ee46588c50e26))) (q (q (w 0x23ea325cad906b5 0x331c372467d88ca 0x13e4602468b8bc2 0x1dfc2ad840489f3) (w 0x1a3e4c584488d1b 0x112234fc6590e49 0x18fc1b6429b8536 0x9c4224436d8ef6)) (q (w 0x1a9e0b08e1c84e3 0x22ec2d284530171 0xbdc32c8a8f1016 0x98432381ad009e) (w 0x2da415982b70892 0x230445b803501d2 0x28cc19885c90d26 0x1fac22440358352)))) (q (q (q (w 0x16744cd821305ce 0xd41558c5d117a 0x22fc35388691056 0x29c5ab40358352) (w 0xc84224404f815a 0x2e60ca8448815b 0x11220cac2930891 0x6842244213852e)) (q (w 0xa4e14a84488343 0x112214ac3150891 0xa4422442978532 0xa664bb84488523) (w 0x1122067c0cf0891 0x199422440cd819a 0xc5633484488557 0x1122190c66b0891))) (q (q (w 0x9b4224419b8336 0x9be137844884db 0x1122187c30f0891 0x68c224419d833a) (w 0x6ae13c81aa8347 0x1122147c28f0891 0xc8c2244325864a 0x114e4d084488647)) (q (w 0x1122332ca0b0891 0x28ac2244669953a 0x1a9e53a84488cd7 0x1122357caab0891) (w 0x298422446b796c6 0x1c3657e84488def 0x1122392cb5f0891 0x2d342244227844e))))) (q (q (q (q (w 0x1dee59e84488ecb 0x11223c7cb810891 0x24b4224479196fa 0x1f065ee84488f53) (w 0x11223f5cb490891 0x228422448159862 0x214e4fb8448909f 0x112242ac8a90891)) (q (w 0x2d6422448a1989e 0x22b668384489153 0x1122391c7230891 0x131422448db9722) (w 0x34e13c80d2898b 0x1122474cd210891 0x353c224491b96a2 0x1f0e3e18448925b))) (q (q (w 0x112248bc9170891 0x9e454a493f9a02 0x25ce6b684489293 0x11224bacd910891) (w 0x2dec22449779b32 0x262e6ab844892f7 0x11224cec2791b01 0x362c224499f9a0a)) (q (w 0x268e4f984489343 0x11224d4cb270891 0x37b422449ad94be 0x9e613c8328936b) (w 0x1122194c3a90891 0x37bc22443a98b5a 0x16d62da84488b5b 0x1122184c3090891)))) (q (q (q (w 0x2b8c224473f8e7e 0x26fe5d484489373 0x11224e0cc9d0891 0x70422444d389a6) (w 0x81610284488383 0x1122188c3110891 0x2cc22446038c06 0x24ee49d84488167)) (q (w 0x1122494c9290891 0xc4224415382a6 0x18e428284928063 0x271e1318c828893) (w 0x276e28b85c9131d 0x1b445248db504ad 0x1f7c4c386930b3a 0x1f943e887dd1322))) (q (q (w 0x136c26a845c84af 0x27ce21984dc88bb 0x25e634986d312f2 0x27aa4fbcd151175) (w 0x20fa4f5c1af0472 0x17e42cb82cf174e 0x1f7c4c383510da2 0x272c5f987e50fa2)) (q (w 0x1a144a787dd1322 0x165e349864d0cda 0x1552090c6530241 0x282431e86430f92) (w 0xf5427a85bf0bca 0x16fe00d882a89eb 0x377c2b147c99086 0x158e3d385e5079e)))))) (q (q (q (q (q (w 0x1bc44e982790ded 0x13b41f383c30a5e 0x139c3cd80031916 0x11541f984370cba) (w 0x13844d98a3d0882 0x1e9c11780f30dde 0x9142c542798d12 0x1bc1f3809b077e)) (q (w 0xd8c507817900be 0x9e40aa8b8f0112 0x7ac22089971366 0x10dc2708cf908aa) (w 0x1e9c1178563147a 0x3cc447868909ce 0x1be354896f0dde 0x1cd435588090d3d))) (q (q (w 0x14406b824581ee 0x894115809b0572 0x31c67c8c270bda 0x22d42ce8a8c844b) (w 0xcc44628809117a 0x6a432b82250dd2 0x1a4432088a90036 0xfcc258803b088a)) (q (w 0x117c2888157083e 0x1bd435584a9099e 0xae622a8c8c844b 0xf6c1f380510489) (w 0x2f4c1d580d701d2 0xdac37485ed0456 0x55c1f9841702f2 0x144425884cf044a)))) (q (q (q (w 0x1aac22286410a12 0xae400d81a90076 0x1bd445480c70952 0x8942738c70844b) (w 0x6c63842258036 0x1ddc40642458f92 0x18bc3c288690956 0x22cc540867b0ff2)) (q (w 0x231445e88b5109a 0x1a442588809117e 0x91427384450a12 0x6c0d4803b0d56) (w 0x89437a84a90572 0x22d2122c7c900de 0x1a3439043ab8036 0x22fc46288bd101a))) (q (q (w 0x5cc1d589c105ee 0x6c0d482450a9a 0x1be03787c90076 0x37443a083b70fc1) (w 0x9162ce89871492 0x6121d5c06f118d 0xac414c80af0096 0x3cc4d1826d0536)) (q (w 0xf6e55687408097 0x1c8220fcb4f0bd9 0xbdc0b3823f0a76 0xa1c3b1843c886f) (w 0xa140c6862b0c42 0x156c20287cd0f76 0xdc01c443d85ee 0x1d5401e874f01ee))))) (q (q (q (q (w 0xa1c366817b0c4a 0xf2c62287f90e52 0x16741c68239087a 0xa140c68517018e) (w 0x10143dd87350efe 0xa5a01bc2f70ab6 0x41201cc26f061e 0x8a404f403d8f22)) (q (w 0x4163578173043e 0x23520bdc17510c1 0x14444ef82b91992 0x371c289422989ce) (w 0xe360f58dad162e 0x1d6a21ec62112c5 0x2cd4375444185da 0x31d42f285750466))) (q (q (w 0x1244321863f092e 0x152c61144ed879e 0x322459a87030dd6 0x124423c863f092e) (w 0x634142452f879e 0x2b943da428585fe 0x1ac229dc6551776 0x29b22a5c2fd0cae)) (q (w 0x98c15d8a8d0a3e 0xbdc3498655067a 0x210c706871a8a3f 0x3c22a6c97110fa) (w 0x236424a4563814e 0xb42a380f119e6 0x18be16288ee8a8f 0x1a36342869f0fbd)))) (q (q (q (w 0x360a366c6931a65 0x2432378c71104b6 0x269c630474f824a 0x13042638bb68eb7) (w 0x11a43888c388eef 0x265c23c81f68f37 0x1c5a0fbcacb15d2 0x2d0c5ab83c5192a)) (q (w 0x1b8a38bc6f909ce 0x151a371c6a309e2 0x26222a3c64704e2 0x3b40b44647815e) (w 0x42c407416989d2 0x20c23dac1eb161e 0x17ac68447c98942 0x2026250890e8fc3))) (q (q (w 0x195c2e0483f8076 0x37e27380de8b83 0x9fa088c1110261 0x377c28941318576) (w 0x15e4298427f962a 0x772298c3bb0b5e 0x1dd41c38cdb05a2 0xb4619e86790f0a)) (q (w 0x19e460d862b09ad 0xfba2d7c2c1067a 0x3112454c5791bb6 0xadc136833117be) (w 0xdec5a981ad056a 0x167433a85c90d26 0x111e223871486f7 0x1dc455187bf0879))))))) (q (q (q (q (q (q (w 0x236619e8a6f0b92 0xf0a026c04d0325 0xbdc51d41938822 0xc260b883088823) (w 0x52a20ac4150b85 0x370a0a5c00f08ae 0x1ab20a5c14b08c2 0x283c37244578c9a)) (q (w 0x836106809a8dcb 0x178e35e85e30ded 0x142235ec6f918fd 0x317446348ef8572) (w 0x21a44758a5492c7 0x269e0d4816d02e6 0x189c33a8a231429 0x21a4076833115a6))) (q (q (w 0x172436b8e031bca 0x152a4d9c8bb0d9e 0x1bd4635454b8976 0x139c15c852e93a7) (w 0x31c000452f9992 0x143417387fc8003 0x232434887010d8e 0x19d40d487150da6)) (q (w 0x1e1401288b50b92 0x1b1e3e589910faa 0xcc41a184631c05 0x1b3c3e58a230d8e) (w 0x9445a85c90cea 0x135426d83f088c7 0x189c3c5898e8d8f 0x19d45ec86d30ea2)))) (q (q (q (w 0x1f5663789628f17 0x203411f81670069 0xec6fe8bb5118a 0x11c201ac025116a) (w 0x11c62e486291a1e 0x1ff641586ff18d5 0x77c38d84c91955 0x160c38580c705ee)) (q (w 0x1284463803b0e7e 0x1f5445e865b0352 0x11a427788b51056 0x1cfe46587fd1192) (w 0x13a40b68dfd18d5 0x1cfe415873f10d2 0x5ae5db85df02d5 0x142426484c31ade))) (q (q (w 0x11a439f84e70df2 0x19fc1d545df910a 0x2edc276859f0b16 0x221426484c31132) (w 0x139c27785df0faa 0xeac4e985088757 0x23521d5c4e71056 0xeac15c8cc913a6)) (q (w 0xeae2ef882b09ce 0x31aa39fc0b7052d 0x6cc3fec8bf0076 0x122c3ea88bd09a2) (w 0x156c30941b3918a 0x23143ea88bd18b2 0x22fc23185fe8c27 0x31ac45b803b0556))))) (q (q (q (q (w 0x12dc0d98bb511d6 0x2a445248c450f4a 0x22d4415865b16ca 0x22f42ce861309de) (w 0x1a4c2ef88c50faa 0xd20d9c3ab1196 0x22fc45988dd09a2 0x231c31d803b095a)) (q (w 0x26444d384a10666 0x6cc3fc87ed0f0a 0x22d42ef88c51056 0x232c464869309de) (w 0x7c43fe40358756 0x230446480350962 0x122c3ea88bd0cb6 0x232c2ef88c51056))) (q (q (w 0xd627788b50756 0x1df426889911365 0xccc15c89a70a12 0xec38084af117e) (w 0x232c462882b0916 0x184c27788b50756 0x31ac01a84cb0bbe 0x1b4412240359056)) (q (w 0x1a4c54887a51b3e 0x1f7c4c3865b0b3a 0xd320d9c7e50fa2 0x8944654035806a) (w 0x196c46084bb03e2 0xd442687d5117a 0x22d401d88bf163a 0x312441588c5004a)))) (q (q (q (w 0x33743c68e0a844b 0x35c0ed85af13b6 0x1ddc1528497084a 0x19ec0b185170a12) (w 0x10c456b43338b92 0x100c3a48aaf027a 0x201411e80db1c4a 0x1b644348d6f035e)) (q (w 0x13a42728bed18c2 0x12bc15c833309a2 0x172431688c90e02 0x221446088cb1c06) (w 0x22f432d88b70352 0x231401d88bf0faa 0x58c58e88bb0c26 0x22d401a884d1056))) (q (q (w 0x1bc11288b3004a 0xd6012867f0faa 0x18a469687630b81 0x1d843d084890c62) (w 0xc344f1803480df 0x1bbc4e688ee806b 0x1304152413d89ce 0xa962638a04844b)) (q (w 0x9e426385e5101d 0x25c2186c13d0f4e 0x1c0a199c6ff0942 0x4c200800f0012) (w 0xccc2738b1111f6 0xcce384865d08d2 0x25c4012c01b0049 0x1974199830d0942)))))) (q (q (q (q (q (w 0x24f2199c709053a 0x223a1a6c3331be6 0x2d1a1d5c8a318a2 0xd341d58401893e) (w 0x23ec67643338666 0x197418684691622 0x211c1e0870909ce 0x210a186c29d0666)) (q (w 0x7ac6c44333804a 0x2d9c16d434d8cba 0x200400d8a1b1086 0x19e414e86d7006a) (w 0x331216dc5c90a7a 0xccc14e8b67182a 0x14243bb849701ae 0x20a433c82db09a2))) (q (q (w 0xd2c1bb874f0a7a 0x197415c8c39104a 0xf0432f830d0e12 0xa9c3bb8bd085b7) (w 0x1b4c268862b0a12 0x1f743ba899118c2 0x172433c86850fce 0xeae3de835a8667)) (q (w 0x2dd436b83c50c95 0xca442984d11072 0x265c67684c70a12 0x52194c7090cba) (w 0x26a43208aef09c6 0x1c2427f8a17091e 0x52218c3150632 0x151c2718293014e)))) (q (q (q (w 0xca42188509098e 0x194460a83330352 0xc6418a89b91086 0x30e4412834b05b6) (w 0xa743a782b90b92 0xc3433c86cf06ee 0xf041a6865d1052 0x339a16dc53d0e12)) (q (w 0x161c378825b1592 0x1c1c23487090cba 0x18fc27f84908653 0xd2199c6c50d92) (w 0xf0441482db0652 0x2d9c51b89c685b7 0x16ec173831901ae 0xca6328829d0d92))) (q (q (w 0x1064231cd610069 0x33b422f84c70652 0xec1e781f71086 0x5c41a582db1076) (w 0xd340ba8823153e 0x1c2414e83c10cba 0x118a0b8c30d0cf2 0x7de20c845f079e)) (q (w 0x212a16dc9a50b15 0x35c19880f7130a 0xaf435d8b75073a 0x260c654839c8653) (w 0x3dc32487330d7e 0xaf423c80d70162 0x11e40638329092a 0x10c45ba88528163))))) (q (q (q (q (w 0x1840e680150162 0x339c1f3805105b6 0x142420c81710cf2 0x2c3c0ab845f098e) (w 0x16cc18686cf0e12 0x2c62dc81f70a36 0x3dc06d84a110f9 0x254c32d84d8839b)) (q (w 0x1ebc0e682c5128e 0x1b5440287ff0e76 0x6541ce818b0662 0x5405a80b701a6) (w 0x1b3c384805100c2 0x6c0b8830d0cf2 0x2e1456c86d4839b 0x19e44d589470696))) (q (q (w 0x2544c6887685b7 0x1f743ba8a231322 0xb1432886850fce 0x7341f7855905b6) (w 0x1a8435d810f13ca 0x19e431a86410d22 0x166c32e8171061a 0x55c20c85b911da)) (q (w 0x1d3c0798b0f02ea 0x7dc26883770b66 0x2c4246848f078a 0x1c2422f84c70a12) (w 0x25443b41cd8036 0x1dd4511899118f2 0x27ec34287e70fba 0x25615e86790ca2)))) (q (q (q (w 0x2e642ad8c011709 0x26ac4a389530696 0x215415e8263012a 0xc3433c801b039a) (w 0x16e458788ed02e2 0x13441bb85b30e9e 0x1c2422f84c70a12 0xd405883c503ee)) (q (w 0x1c2432e8066812b 0x2c61ba839c80cf 0xb20adc00502b5 0x56c00a81cd88f2) (w 0x19c22a89971872 0x1b3c384829d012a 0x1f5c5cc4015861a 0x19e44d585d70696))) (q (q (w 0x26942508263057a 0xccc04ac2e70632 0xf2427281eb1c5e 0x5c4186870906ee) (w 0x25436441f7802a 0x7dc03384c7161e 0x1b3c3848377002a 0x5c200ac171061a)) (q (w 0x223a033c0150802 0x5600a8067004a 0x1da2033c2430069 0x27dc49c409589be) (w 0x98c3298d7682e3 0x7de161829d11a2 0x29aa121c82701a9 0x19e44c189911b76))))))))) (q (q (q (q (q (q (q (q (w 0x2bc461942db8692 0x20ec443849b078a 0x6b40dd81bd0fb2 0x2e412988e303a2) (w 0x161c41c82c91b0a 0x20ec2e48da2861b 0x211c4208aff125a 0x1f6448d8aa48653)) (q (w 0x19a4271851b0172 0x20a418a86f71342 0x89c13689ed19be 0x2ac36f85988667) (w 0x146c32482e31a46 0xf7c57840ab88f2 0x7640f685b105c7 0x6742bd82d70c0e))) (q (q (w 0x20a410280ab1342 0x89c13682b319be 0x36140d482c90666 0x2f8c3dd40ab9062) (w 0x139c2a18205908e 0x12ec24a8d23078a 0x6b4337897305fa 0x19346c282c9125a)) (q (w 0x50c087434988f2 0x261c53d8847137a 0x208c25d830d0f76 0x2e414882e70d5e) (w 0xd2439182e103da 0xc8441c8e050a2e 0xb0c41484790156 0xacc4f68cdf1076)))) (q (q (q (w 0x2114326822704da 0x36140d482c90666 0x38ac0f640ab9062 0xc3641482d70c0e) (w 0xa4413b802f1ac9 0x1f640cd830d069b 0x27b415982270156 0x3614164826d0352)) (q (w 0xd32055c2491062 0x27b407387d90336 0x9b40d4849b1866 0x2ac4188d850592) (w 0x12ec37c8204861b 0x145c41182d90a86 0x1abc41683c502f2 0x11a40d6825d1076))) (q (q (w 0x335c6d78089122a 0x161c03081d503b2 0xb9c41486830d02 0x66c076864f061a) (w 0x39c13689ed0fb2 0xb240d480ab1b0a 0x8164188c331062 0x1ea40da824719e9)) (q (w 0x1f6410288450dee 0x126c61989ed01ce 0xb2413681a91052 0xc3405588311b0a) (w 0x39c3ec42059072 0x268c158434d93da 0x10c0ea437584da 0x2d7441243c18376))))) (q (q (q (q (w 0x21145ad80ed0ff2 0x35f442381651866 0x97437288070936 0x18f42cd8609046a) (w 0x35ac29b853503b2 0x25cc269802f0042 0x15ec05383c10fb2 0x81419088db033a)) (q (w 0x20a4055830d05ce 0x20c416481a91b0a 0x211c2738d288157 0x8d43e785c70b92) (w 0x18f428a859b0416 0x14dc29a81d9035a 0x21040178021115a 0x20ec0ce89a10642))) (q (q (w 0xbe414826d00fe 0xd240f685151161 0xacc113884505ae 0xbc068834d0666) (w 0x6744d083210622 0x126c619883b0cde 0x9b40d4807f182a 0x361405588290592)) (q (w 0xbe0d485811062 0x1bdc0da89770561 0xccc0aa84e30042 0x1fe1368829062a) (w 0x47408d81f915ad 0x5742e585cd040b 0x303c6d388251b46 0x7c426c83b7108e)))) (q (q (q (w 0x20cc6f0883b0a76 0x126c328883d1052 0x1fb451187f90e86 0x12ec2be87f30f62) (w 0xca2105c59d05fa 0x9b4068834d009e 0x86c2e5820485af 0x20942a1835b02ba)) (q (w 0x211c3798c0f078a 0x7c426c8639076e 0x20ec27185170a76 0x66c0108de10416) (w 0x1d0c51187b105ae 0x1a043fc87ed0fe6 0x167417e84bb0afa 0x126c619807f108a))) (q (q (w 0xc440178839140e 0x6a441e883312e6 0x20c46c282c904da 0x2dc32880ab1082) (w 0x30540598a06805f 0x5540cd8ce480ff 0xac2102c975037a 0x1ec419c42d78cee)) (q (w 0x82c2be84850fe6 0x6d435788230976 0xb9c2ce806105ae 0x66c3d48291108a) (w 0x236c41c826d1052 0x43c1fb83988417 0xdec42389bd1346 0x11e4391884505c2)))))) (q (q (q (q (q (w 0xd343ec83330566 0x20e4102883b0416 0x30cc4f6802f11b6 0xb0c0d488290936) (w 0x2ac03f884104da 0xbe4188d850592 0x25fa102c8db0069 0x17245118991087a)) (q (w 0xb8662e88428417 0x106c186ccf319d9 0x83c044853502aa 0x27940cc85810442) (w 0x16f418643299052 0x884194808902aa 0x208c18580350b02 0x210c3368829132a))) (q (q (w 0xd2185c84518ba 0x348c61587d90442 0x7a110c30b09a2 0x924110830b8be6) (w 0xd2110cc5d1086 0x8840e0430d8af6 0x363c1a783550662 0x8c1ac88471052)) (q (w 0x208c4c3856a8383 0x1d1438a81750ffe 0x8844f188408443 0x20e401d870f1076) (w 0x11ec25b82568443 0x167433686571a8a 0x20ec2e38cd484af 0xca634987150da6)))) (q (q (q (w 0x224c24082810a59 0x1ffc3d7898716ca 0x20cc01a82570652 0x20dc3368693107a) (w 0x264419442578936 0x25cc25d8a810fda 0x20a405c89ed1316 0xd4136866d0d26)) (q (w 0xc2c4208a0704ae 0x884421849b106e 0x8c42281c11072 0xd641aa8d8f108e) (w 0x108a0e0c3311052 0x15644e2864308d2 0x20dc29e829d1052 0x95e2b682ac8443))) (q (q (w 0x23d45f984d10b8e 0x126c41b82218442 0x70401783311082 0x5b43e984968617) (w 0x2c0441284a301da 0xbb44c888230d9a 0x1f742d385a905fa 0x11ec4c0883709a2)) (q (w 0x126c47a8d4517e6 0x20cc185883b1c0a 0xbc32683311052 0x147433681c11062) (w 0xe140b082408617 0x37443ae8441178a 0x28643a984dd07e2 0x1f7c2e985d50f0a))))) (q (q (q (q (w 0x23d46a28bf30fce 0x20cc41d8e050a2e 0xbc3268331107a 0x12dc28e866d1062) (w 0x20dc110849b0966 0xbc198830b0936 0x2dba110c8410382 0x52c65787d90396)) (q (w 0xe5467983bb1b8a 0x20ac23487db0722 0x193441486850ab2 0x52e24d88370cda) (w 0x30ac3ec87db0069 0x13442bc84691a46 0x52c3ee899116f2 0x20e4349849b106e))) (q (q (w 0xbc19882211082 0x346c415414b8382 0x20e2110ca07182a 0x85c41d80b30366) (w 0x8845f986850b92 0x1b3c336814b0be6 0x1934198883d1066 0x52e0e08831005e)) (q (w 0x57446986211519 0x10120d9c64d05fa 0x1b6c284421785ee 0x55427682330bde) (w 0x2d0c27382b9055e 0x126c41b83cf15da 0x20e42ce81b31046 0x704418802f0662)))) (q (q (q (w 0x52c423836b104a 0x14bc4e141b38be6 0x126c41b882902fe 0x52c42381b30be6) (w 0x14fc11c88e082ff 0xedc65385f90a82 0x167419c87a51492 0x20f441988390a2e)) (q (w 0x1f7c4c387af053a 0x1f943e887dd1446 0x1934017866f0d0a 0x139c5da41b39062) (w 0x1d0421288990443 0x17e411f8239100e 0x17cc41e8833194e 0xc2e4d080348467))) (q (q (w 0x12dc2be8d7505ce 0xca63d28a490466 0xd40cc85810a69 0x261c1da83290b36) (w 0x1a143f287d10fbe 0x20c4326802f0cde 0x20ec0d9849b106e 0x20a450781ef02fe)) (q (w 0xca60e0814b108e 0x14fa1a4c695115d 0x189c21e80e1007e 0x1de4358869f0eaa) (w 0x2ed201fc2f7130e 0x201c273803f0962 0x2f3411f82390bea 0x1e143ef883d1066))))))) (q (q (q (q (q (q (w 0x1a143ee8a230fce 0x7bc427864d0cde 0x126c41b8831005e 0x7bc0bf883b0366) (w 0x52c4238829141e 0x277201fc3310382 0x9b419081a30e7e 0x15f46ba862905ce)) (q (w 0x292411984b708ae 0x1e74194803f0f4a 0x1f943e887df130e 0x1934017866f0d0a) (w 0x6cc24d88371062 0x283c0f7817f1076 0x7040a588471052 0xfc6818822807f))) (q (q (w 0xcc40bf883b0cde 0x704418802f0c9a 0x52c423836b104a 0x146424d89c4807f) (w 0xfc2af8a07182a 0x187201fc29d0be6 0x386414882b1b0e 0x27b40ec82e30fb1)) (q (w 0x35ac2d88249077e 0x38144448d870332 0xda42ac80e11056 0x211c4148a0f06c6) (w 0x38601f88410296 0xa220bfc64d1a05 0x8c428784eb0962 0x2b040508041011a)))) (q (q (q (w 0x201c23786f900e2 0xe140ab8161046a 0x261c3f3878511a6 0x208c32686850fbe) (w 0x922020c82502fe 0x20a44d1897313da 0xbdc01a826d1046 0x20ec337817f0082)) (q (w 0x704418802f0662 0x20944148a0f06d2 0x21040a5884706d6 0x2a1a046c0e1007e) (w 0x30ec36e8ced08c2 0xf3c5e784f5166a 0x283c2b68cd50ae2 0xd2050c5d91052))) (q (q (w 0x2e40e84199837a 0x66401a856f1b0e 0x52c4238a0f06c6 0x23401f88411052) (w 0x139c0f280348347 0x19c405088368367 0x2340d182f70082 0x283c01f884101c2)) (q (w 0x52c423836b06d2 0x20c41988829005e 0xf3c379403f8382 0x6e00d80348083) (w 0x4fa037c0c900dd 0x2012046c4db00fa 0x2e6c36a40a18e92 0x4fe2b7803481c3))))) (q (q (q (q (w 0xd20a5c5870069 0x76401a41a38336 0x76605c8034837b 0xd20f2c57f0069) (w 0x67401a41bf837e 0x18dc3228292833b 0x1c4412583a283df 0xa2613782e48497)) (q (w 0xd20e7c1cf0069 0x26ec01a41b98372 0x18d4320829285c7 0xb964f480348527) (w 0x1702194c93f0069 0x162401a434d8d26 0x7560ea8034869f 0x2f621b1ca390069))) (q (q (w 0x17742b842cf859e 0xbdc15d8386870b 0xd5e21983568723 0xf063158ab5095a) (w 0xb5a1efc03b1261 0x138c01086f7036a 0x66c13683150f52 0xac40da86ae8337)) (q (w 0x25e216bc26d1aa6 0x270442144019322 0xa6c07688370936 0x32c4088441b86d6) (w 0x1c60f180ad00e2 0x7b43ec80af0511 0x6d403882990526 0x268c1ba829b05ae)))) (q (q (q (w 0x1a92056c82312e6 0xac450782510172 0xd405681bb00ae 0x20940ae8161100e) (w 0x20a40ab826d0836 0x21241b5829a80af 0x2b602b816302be 0x6ec0d080cd10e1)) (q (w 0x61c15a87251346 0x2b401a829b136e 0x2b602b815f04da 0x2e418d86350cd1) (w 0x6d40c2897b0df2 0xb5c6a982b10532 0x38c01a836b04da 0x21f2088c0ad01d2))) (q (q (w 0x78e43989c10936 0x21604285e90895 0x12c118825f0855 0x1abc54581290dd6) (w 0x17bc67e86bd010a 0x1c450782210986 0x3bc43880cf00da 0x219c0f184e701ce)) (q (w 0x57c056811107ba 0x12e1bb815700ae 0x2124076849d10ad 0x57c0b180ad0096) (w 0x574412404b80ae 0xb74411405782c6 0xaac3e1405780ae 0x2b64f68034810b)))))) (q (q (q (q (q (w 0xa64634825704bd 0x41410f82310092 0x17c2358b8d0132 0x39c07787d900da) (w 0xfc14d82b100e2 0x55c1368665108a 0x20dc0b088071052 0x57c09983770936)) (q (w 0x12405689728093 0x9b40af849b106e 0x9b405640498226 0x126024889a80bf) (w 0x1c61b080970069 0x1b413b81470251 0x1160228e1080db 0x372424c8a1d0069))) (q (q (w 0x61c14d83610342 0x88c07684e90f22 0x10aa024c26d0092 0x612040c08108d6) (w 0x2046b8809793c6 0xac407180e9043e 0x1b2040c26d06ce 0x311c634406d819e)) (q (w 0xaac2c28649021a 0xfd41fc83b30076 0x35c41ff81850762 0x3b413686af00da) (w 0x229a036c0e301d2 0x20403680f313c6 0x21f40af884280db 0x55c036801b0103)))) (q (q (q (w 0xd2036c0490096 0x38c4b987d91252 0xaac0b0882501d2 0x1240898843100e) (w 0x278c40d409980da 0xb9c15881ad1016 0x138c40b80bd06c2 0x33c3b286a70342)) (q (w 0xaac3f48819000e 0x208407480e30076 0x2640b383dd103a 0x124025826d00da) (w 0x2660dd803480db 0xad406780cd0fd2 0x9b40b3881d010a 0x2b603680490096))) (q (q (w 0x21415a809912e5 0x9b405680e39086 0x1b402481130096 0x12c13680e2815b) (w 0x38e03680490226 0x33406780990309 0x1fac103804481d3 0x1c2c2c28577038e)) (q (w 0x1abc33580e908de 0x2140c382b5044e 0xddc136803b0556 0x2b4036804b02ae) (w 0x6844cf8924808b 0x229c1b383610d5e 0x1c414d404b8536 0x11443e88a70096))))) (q (q (q (q (w 0x1b405680e302be 0x58c42140458092 0x26415a404990c2 0x1b60ec86688097) (w 0x1c60228163010d 0xfc42283331055 0x1c412480ed0536 0x122038c04500ae)) (q (w 0x11602280710036 0x2e428d8a6903d9 0x25d437b86691342 0x21c40738479044e) (w 0x21cc01a89ed0336 0x21fc43383151be6 0x1c14152407184da 0x2b634e8306810b))) (q (q (w 0x2e60c286ff0311 0x17c2071c7ab0759 0x160c517850909ce 0x38c453870b0dfe) (w 0x79c1e183f3082e 0x11a41d6848b079a 0x32f40c440e3830a 0xeb40c2882901c6)) (q (w 0x3a637c8cc281c7 0x1ee2079c1d30069 0x38e1d680e3157e 0x2e641480b90f31) (w 0x2e2082c4690571 0x1bd425440b98022 0x44627b83d6821b 0xe62094c6730689)))) (q (q (q (w 0x28c42b941478022 0x61e264846682c7 0x1d5a0c4c6570691 0x9b457c419b8caa) (w 0x71e37c82de8377 0x22a20e9c65f138d 0x277c3da41e3877e 0x81e0af8b2283cf)) (q (w 0x76a10fc5d513dd 0x16342d541db8cf2 0x97e336847a8443 0x5da144c2c3119d) (w 0x19b41a841778cda 0x63e065818e8533 0x2362090c15d0241 0x174446f429b8576))) (q (q (w 0xaae17b894c854b 0x20a15cc66d05e1 0xaec1c1408382aa 0xb7615d841085af) (w 0x1d6a16fc6c10bc5 0xb1c38d42f18cda 0x6a62db81a8860f 0xdea18dc2c7086d)) (q (w 0xc0403743338ab6 0xd1632c893280df 0x1a3a1a4c66d1631 0x93c01a43518caa) (w 0x9461288034849f 0xd2129c2530069 0x96401a4197832e 0x96e12d803484b3)))))))) (q (q (q (q (q (q (w 0xd21b5c5690069 0x15d401a43758b02 0x97612e803486f7 0xd2123c2470069) (w 0x17401a406380c6 0x16e02d803480bb 0xd20dac1b50069 0x67c01a41b7836e)) (q (w 0x1860308034833f 0xd20e5c1cb0069 0x75c01a41d183a2 0x75e33a86cc806b) (w 0x1ca1c1c3770a99 0x4141f240738b1a 0xc840ce85368733 0xece12d8034875b))) (q (q (w 0xe621e6c1990aa5 0xebc0c2814b07fe 0x25c49240e381c6 0x86c1e04097863e) (w 0x66c15382a304d2 0xa8e349833d095a 0x363a18fc46917f1 0xebe0ea82b1032e)) (q (w 0x18421e0c60b0829 0x30c07e43d7861a 0x91c0f640fd90c2 0xbdc65943dd84a6) (w 0x67c1df814c87cb 0x2562728094829b 0xa9a1fac1991661 0x14e21fcc33d0cf2)))) (q (q (q (w 0x742014c4210052 0x229424b43ff833e 0x1b4c06b84d10c4e 0x1dd41a5812905e2) (w 0x1f744c88a230fce 0x172433686530d0a 0x26407782b68253 0xbc6179890a81df)) (q (w 0x1b52208c023105d 0x46c31581390276 0x308c04b4139850e 0x14642f5843b0aae) (w 0x4ee1e78d090ace 0x1512083c10716d5 0x11e404b44158676 0x18402d80968837))) (q (q (w 0x125450084790843 0x1d7c4c18e0e8847 0x10ae329868c884b 0x32617a80c90976) (w 0x1552218c23501e5 0x6f21e9c3d3037e 0x11f419c443784ba 0x10ee28b87af0c66)) (q (w 0x1c546da834711c1 0x1f343ff853f0a82 0x1a4c33a85c90f76 0x10145c1843a8897) (w 0x19d4142844b0f5e 0x145c2ce86930cbe 0x9ec14544058ab6 0x11c4395427b84fa))))) (q (q (q (q (w 0x9f633a8a231322 0x38b426881ad17ed 0x1724511899112ce 0x7b413983ae8517) (w 0x75412780670356 0x6ae1bd8199006a 0xebe1dd85790a9d 0x26446308bd512bd)) (q (w 0x261c4c882a28877 0x1f9c3ef87dd0eea 0x115617e8c428547 0x1b4a230c0d707f1) (w 0x372c0ea44639422 0x7fc01a4467837a 0x7b201ac2b7056a 0x283c13982b7036a))) (q (q (w 0x94c0de41ff9172 0x11c61778d7888df 0x26402d803503a9 0xac430381d0806b) (w 0x10de02e843683ab 0xd6c4e582190859 0x19d428b8b010da6 0x634293435b8d26)) (q (w 0x16a457386590b52 0xe72216c65905fe 0x1a2a23dc35904b6 0x2b436186f70826) (w 0x2b618a869d0b66 0x2e6003800d0171 0x37aa209c19701e5 0x30ec5f880430b62)))) (q (q (q (w 0xc4f8800f09e2 0x2e30286010016 0x16c0a580990765 0x2660a581808087) (w 0x240078013012d 0x3e26384c10013 0x17c2009c4e51441 0x52c04c860d048e)) (q (w 0xb7c59b8ca48303 0x1aac05c830d033a 0x13942ed82568173 0x16c4129861685bf) (w 0x1a8c00443b3861a 0x22246c6bd0dce 0x96c493860f08b6 0x4fe2ec8a73027e))) (q (q (w 0x44003800d012d 0x3618081d2800f 0x22008cb150011 0x7ac16c8513083a) (w 0xf3c320841e83a7 0xd6470d8af50dd2 0x7240e842d989ce 0x2fc40d382090016)) (q (w 0x31cc003879309ce 0x96c30a85e1192e 0x6f2005c14b08d2 0xba101c2030412) (w 0xc8c03642098596 0xb34017406d862a 0xc8e60683f08597 0x1fbc19d81b103ed)))))) (q (q (q (q (w 0x250c06f41f78cde 0x37e3778a3d0d12 0x83a1f8c67d0011 0x11dc084407580ea) (w 0x1f141cf420f8d46 0x1044422439f849e 0xc5c1cf83a28823 0x1f8a1cfc6fd02ea)) (q (w 0x2dc1a2441f800e 0xdd4030814d077e 0x30ac691883901c6 0x21044178845042e) (w 0x2de4c382c9000e 0x3a1a2c10515a1 0x80c2e144919622 0x67c1f7853508be))) (q (q (w 0x1cb406f4495877e 0x206fc13d0996 0x120c0fb8cf7009a 0x227c53180bf0196) (w 0x2dc17b821704c6 0x1dd439480df108a 0x1a143f387df0f0a 0x20ec60a88410cde)) (q (w 0x139c2458653107a 0x2a12000c2c90942 0x252411a84c90986 0xb24329842b1026) (w 0x35a2026c2f70962 0xb7405f877f0362 0xcc413184150722 0x13e45b8882f104a)))) (q (q (w 0x38142ae83b3038e 0x211433782f7009a 0x12c424881571076 0x52c37c89b10a22) (w 0x1b3c164800108d2 0x20cc27380070ca6 0x88c25088310942 0x1361ba814c8003)) (q (w 0xac427181b50ded 0x1b445c8aa102aa 0x60a05bc31504da 0x146c00484f1122e) (w 0x2c4437683a9015a 0x5fc7c1062a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1148544361702563893),(3,163),(4,14631420108),(5,9445881516149851037878),(6,11363757330148522106909),(7,16980353230),(8,9445818453110684221600),(9,1153054010523705551),(10,16980123703),(13,249),(15,106115153993840),(17,16980123831),(18,2040001),(19,8117414157133615939717),(20,73752924623204367513788549),(21,23928558387878532827359213299402252312),(22,14430126287),(23,105561236906008),(24,59546533312454463620956212),(26,127555630973063),(27,1393954484703910892719129084686172580873502745),(28,9002853371271070253108),(29,2040039),(30,8855405516722181013556),(31,860288142531305496),(32,140203236450514),(33,132504104657031),(34,100609676443681),(35,122060220391571),(36,1116978477548445729),(37,100617260548231),(38,9298240002964197539973),(39,140202162167955),(43,86871888109601),(44,2576175538829538215069448933728281),(45,1122439),(46,9731907717),(47,118209782014004),(48,1122437),(49,1187977),(51,12953460911),(53,262466260059102798556430442500),(54,139100503253044),(55,309520072064621083045952659485),(56,824245601549320222),(57,34894767858756870447681648983888226573354873077804),(58,71334187369106840803901597),(59,130302598054029),(60,596749970605233053198351302801),(61,38365811920806453636391324482660539411576364630033),(63,8855261380639893913624),(64,1116979577060073505),(65,72544072541014339292790897),(66,139104395829436),(67,10469974044),(68,1044953324942975138),(69,549710363109187388973622886534),(70,708140088780875086135868735505),(74,1117015317564457080),(75,9798992004),(76,1153054011597365424),(78,16711688304),(80,3137823),(81,38388006967746290789048373),(84,37783433120741866386726937),(85,1085473071433195544),(86,77380661434357069687046196),(88,633902074024950218950148726942),(89,127008962437172),(91,631425893449040095410509520948),(92,633901773564567415396318699572),(93,2150190453584585946951140925186069),(94,16913473660),(95,631425893486001155146538827828),(97,136349911810069),(100,309521584181288422751903064093),(102,86321663205428),(103,86321663090740),(105,10470203445),(106,13208440776058035019846),(108,93696104730989123407650835),(110,28317776302989068642133190450579977017154502541316),(112,2576168112700127722386565512773654),(113,89070240841860),(116,1148550410896335056),(119,118210252169351),(121,1044931881714614408),(126,5760818392849094546946794960715807),(129,9445881515601102069975),(130,1786065),(131,7748474770410060284051),(132,1126020317460029597),(133,140754468716763),(134,140204444614875),(136,118211392823431),(138,708130115659372115451963482134),(139,96716463925156082155233305),(140,14093884491596093177907),(143,132505513427030),(144,314473343821745464454160834589),(146,16107708528),(147,38388006882151508784439321),(148,35725578552354923345286464728943992863),(149,314471831225602389870454898708),(150,38388006967746293205024816),(152,314471831225602389870454767636),(156,2341883685348349030214329657206035060815655965641058476052),(157,9372026980363983839378),(158,1148557009308319959),(159,1153061708514517185),(161,140202431144086),(163,118211191693459),(164,4612235524106072006685),(165,1974505),(166,76171182117838036155826309),(167,1080964527896445060),(168,67103315957858958371430554),(169,72543961761470703555387444),(170,1080982120351064196),(173,100066162565253),(177,995408780702490758),(180,118210453495967),(181,633902378027427679816402960546),(184,117660697165910),(187,314474553374948058761917800477),(189,1116998821265473564),(190,2576175538829649066693219569819701),(191,2535600817613114759186888637276189),(192,633902075796053849198806286541),(193,9335151503865624060082),(194,131951194325124),(195,122059549286545),(196,208915598630972),(199,31435797993666801236852741),(200,1315079681447600132),(201,5152328796552643907826530479620228),(202,1098981675118133300),(203,11611185285),(204,15503646887),(205,14020088513049668362285),(206,15369281588),(207,15369281669),(208,95118292983860),(209,11074052148),(210,8560320682279919001733),(211,9445818460806594437293),(212,75263823197392075475066905),(213,69823878667337790664015925),(217,1148550411634532514),(218,12282355879),(219,11745419399),(220,15503581351),(221,7121267465752837111860),(222,127555161325704),(223,15503515783),(224,106115691372568),(225,127556637466705),(226,314474553079606472410241867796),(227,9408924963311849930914),(228,1035927981531652230),(229,11208532105),(230,14430101651),(231,96768164659336),(232,127555161342116),(233,1153051811164848288),(234,70124671231164953828556962),(235,63473212974265539158703144723340951583),(236,11611185204),(237,108505778278839387553194006),(238,307041168527758110209454997532),(239,633902076201904737919541477580),(240,1720444884026351671),(241,1085493418908516485),(242,16712016101),(243,1153060607727689888),(245,140751918456992),(246,102266259734690),(247,124807187431476),(248,21104030021522241120936937458699518017),(254,111225344864159680141066285),(255,1148518521837469846),(257,130307698565256),(258,125906363514932),(259,11806208971389683359769),(260,105561236906037),(261,124826276857169123924754470),(262,586846449257846766231025156228),(263,1148538315932426397),(264,132506655170775),(265,1098976176620339252),(266,115463853326510728799461423),(268,108203214755541699262930991),(270,140204712583327),(271,38387896246749454301323311),(272,277331515718263861816842534956),(273,1753209),(274,1139532215584956481),(275,100617059221556),(276,140754602877088),(278,38387674912839417496821815),(280,131402243891334),(281,275393587579228190447528887960029727897761452057264152),(285,96718677547953526489161745),(289,38387896287281850947977286),(290,567611759503734256304188129306130849841196),(291,16174686383),(292,14362288152),(293,1085473625686270112),(294,123615100138413450204356614),(295,12953460909),(296,11879686289),(297,16174686381),(298,7932964725840985636894),(299,1085498367583961303),(300,12953460881),(301,16174817457),(302,16174686353),(303,314474553374984089761181564984),(307,96718751334932021088870425),(310,12282388532),(311,12550823988),(312,12013690932),(315,103363288014900),(316,9408979020254428192950),(317,309519165776233356085137137684),(318,68625756314934713543938613200231874610),(319,633901773822875872325245599864),(321,11363464596172608667668),(322,37783101291044110783127597),(324,299616552525263421529078882321),(325,8377167535838923441221850459078759),(326,314473646385435442613838397520),(327,103914923008052),(328,103365100077108),(329,138001326964788),(330,106115557072948),(331,9002857882567748780084),(332,314474553374984089761181302840),(333,314470925970277376929588224038),(337,513166913346801676601667948582424908587030),(338,314474553079813667132507963450),(340,108203214755541699263078479),(341,2576175538828136249006849035509780),(342,1071984270166966487),(348,7646782895130054720405976321114141),(357,105561236971577),(359,14093884494345342001211),(360,4828284219529459777915237605325971874923118614),(362,130870721258093759498174490),(363,2352920464969080453205648971374612),(364,77380661375795980947431607),(365,124826276897675129070723119),(367,132506655056079),(368,15368912920),(369,1099008066820260036),(370,2040052),(372,2352920464969228040671787516952596),(376,96718234826099056733233197),(385,14020088508101261893661),(386,262462633392378466706752110620),(387,2576153250165031459983562138394644),(388,1085473623941308468),(389,125906699345972),(390,16175145189),(391,103916399468596),(392,1080950232232017972),(394,16980549684),(395,106115556941876),(396,139101174472756),(397,2535588436701712204813492971274257),(398,1711436585126035507),(399,1085495069049020552),(400,16443547700),(401,2292174755704676234238833057022001),(402,139100905775156),(403,1139514621251829917),(404,869298644213579828),(405,633901469562017888138926719126),(406,93091309770781282659573780),(407,314474553079800153585719427120),(409,453131393782720736012098379841),(410,96718677547955176494858271),(411,14905541226988472623148),(412,13134644792563942072388),(415,11806208971939372064785),(416,314474553079777608646191734809),(418,990911779218653343),(420,328066765209693651387457369543396536287264),(422,1711437685778194461),(423,2040041),(424,4949348694679860699544089774489652),(425,1148524020670759074),(427,33854018585813373099032620),(429,34897343597550057887119129673395410492580658888748),(430,2535603293493525574025291447631910),(431,1148554257374634104),(432,860288145685758111),(433,132504104517768),(434,1135037413527888044),(437,15638257893),(438,1148536116372431007),(439,16980582629),(440,864791192133902361),(442,1908965),(445,1908967),(449,42208019294978109047797618029327982612),(450,1085494518219137190),(454,9445849976655117000824),(455,7708078258839841559098541828579348),(458,70125630574461072201498756),(460,127557980176580),(461,869299192425062449),(463,1148524018388639796),(466,36574359983910066288353336),(467,13208949690512576405571),(469,127243796441494256620445766),(470,1044961022799544372),(471,132506520756360),(472,950348591616016516),(473,1153054011127627949),(480,1135037412252459180),(481,125358017388676),(483,1416267481397000367316435525618113706220552248),(485,309521886043610281053641711636),(486,1044962122311188663),(489,130857454854279),(491,8892402629997059768496),(492,8560329705974398378119),(493,93546701936184834539695052946635202634976562529026080),(494,132503634845858),(495,136903559790678),(496,2292184664665230442980263334248465),(497,12214804534),(498,11363757335096324431892),(501,8560329701575210754183),(504,1139543211775836366),(506,1148544911525994674),(508,93696436785893249061896214),(509,1153060057502048412),(510,9408974517204690960591),(511,1044961019443855493),(512,562167574183416813526562373224940314279966),(514,21104030014092485154350833825174954015),(516,14020088513050675093573),(517,16912449657),(520,106111194021912),(521,8560081978854546145413),(522,287221736372633977464543240212),(525,118211661054084),(527,140202162528415),(528,1196169),(529,1044953324808880278),(530,93393873289595715106103321),(532,111225344864161882050388047),(534,37783433336941040000999469),(535,13577312604388730724423),(536,1044926384022028337),(539,1085495064552153221),(540,1153054010523738327),(541,1022603457747123634779745738814),(542,13208422760010325221414),(543,309519165776233375327597371445),(544,15089999660526313381934),(545,981902929958592655),(546,633902378433400178371527950492),(547,38388006967746293205024828),(548,1157559808838344854),(549,4638727885508245064030480805139944912011493407),(553,134698496884788),(554,314474553190286936852499005469),(555,14020088513051010891868),(556,7637744768021773295752),(558,314468810017930061362114166815),(560,93697322508836911886819378),(561,2576168112700718031724217452855328),(563,8560325178182092259462),(567,1085495065156288648),(568,93091900318794869966807060),(569,38388006967746293205286972),(573,9445881516148374601911),(579,126450682732565),(582,9445881516150320890046),(586,9298240004618900799621),(595,11363487115820214427673),(597,96718677764131257143500817),(598,14093884496544365289527),(607,307041169708493860410606764060),(610,1153060607525888052),(614,9445872508949925167261),(619,314473646274561299195126587417),(620,107598678099293235598630948),(622,262472003637517751443241058334),(624,9445881518350552318167),(625,1098981675117879348),(636,77380661380299578292846751),(637,314467903286622317148817997871),(641,17047683198),(653,15436906723),(655,314474552784620701765276704800),(657,911158025127196121707256872997),(658,7221260810945623479514783197593604),(660,14093884494345342033979),(661,1139543212446818480),(664,1099010815599329485),(666,1062977070777794724),(669,2535568626940816239306471794769940),(675,7933018786086662684724),(676,96718751551107551914565649),(677,1711436586065338397),(689,819742003734683782),(690,1153060607257469085),(702,1711436585126035516),(713,940872213290266482357230280741),(714,314474552895139031673011953689),(715,21104030033901641661387213545088237624),(719,1044960472708284614),(720,7464808182514804135206361469042733),(726,9445872508950931791924),(730,77380587593326032367927348),(733,77380587570808036982833302),(735,2039832),(737,1135039063399170220),(738,1135037413527748780),(747,1387141674270367769),(755,1139538264443338957),(757,9372026984762030350542),(758,1080995317645164718),(759,121509860581509),(760,1144045712428351662),(763,1044962121572991109),(769,8449455543861774262324),(771,105016045478050),(783,7932987261437885997188),(785,113945944467105218839371798),(791,8412535019270901800985),(803,61964717119177838510112915),(814,140754468692183),(816,127557980176517),(830,139104395968717),(835,7261652348470038079605539724869670),(836,140204712845502),(843,1022576255735541137062188507191),(845,9298240007367680368829),(847,126035128795207673676472340),(851,1139511321575858228),(852,2039932),(855,851275997957562420),(857,968374535534575763),(859,1148524020133707828),(860,122060220711091),(867,123315119551120690450546719),(869,1139535514053419196),(872,933445177517486532621052477519),(876,314470018906806646048475709472),(881,1153061708313092311),(891,1139514621251829812),(902,614092010897345122198344368180),(906,14093884498193834369086),(907,7261734060373046963051239668768866),(908,1787965337157812228),(910,1751958533056086060),(911,1823994134176776196),(912,96718234826097957221376017),(915,3514653),(916,3547445),(917,124826092412252981700476978),(919,3481873),(920,136353804714048),(923,3449113),(924,3514649),(926,3318043),(928,262470492037476332793191841836),(929,3547421),(931,11843381719552337100862),(932,3547423),(934,3252517),(935,16107044928),(936,1769972931565568044),(938,1783483730447679532),(940,1819512527466643500),(944,129359674799147903906914324),(945,3121461),(948,1117012568181407864),(949,2924855),(951,2576158208877581997968002529034272),(954,3547447),(955,1139532216189640866),(957,124807187562548),(962,3547457),(963,7933050311282644934790),(964,3991994022093203360272890240274414771796033580),(965,4259929638372505564529667108835480893705797676),(967,74961333785319406343454750),(968,968361341596360756),(970,9445669827722219855896),(971,120960708763793),(973,132505581133983),(974,3416405),(975,3449173),(976,3514709),(977,16712007732),(978,14020088509751603241019),(983,3416421),(984,3449189),(985,574474001627545014366379458692),(987,132506655056068),(990,3449191),(991,3481959),(992,77078356138419625489850420),(995,76775645027646455489872070),(996,12885893184),(1000,3481969),(1001,67103426737411388725264541),(1008,9372026980363983839438),(1016,38388006967746293204910118),(1019,309520675531366173035708284950),(1021,16712081640),(1028,136352327270425),(1031,131956026753228),(1034,1148536114761687092),(1039,2393485283571957786742675072081942),(1050,2576165636215955190224169480749087),(1055,127006478434329),(1070,7181353014),(1073,132506520191109),(1077,127244497174535090051661844),(1084,968378385771675807),(1089,96767560523909),(1091,13208413748962578186278),(1093,37781330191917463363649565),(1094,13208413752811003355174),(1096,38388007003780587916345400),(1098,38388006751547669480865821),(1099,11437274089914821238809),(1102,314474553374970576210902892599),(1103,4464580473187998277652),(1104,1031422181739896884),(1106,108206203191135883687157858),(1109,38387453430295199356477462),(1121,1711436585125765173),(1126,1035927981531652233),(1128,1491011),(1131,77077212323164327993647254),(1134,14093884498193834369118),(1136,32039153918684608174850087),(1138,869298643609600052),(1140,73751411710929758876762136),(1146,38388007003775639510040632),(1152,2576165636215955190226369040875551),(1163,633902378470167539337678536756),(1165,76473819180403598176731188),(1166,20106967047816328580607980009158869009),(1168,299616552193046385068060434461),(1174,100616455241780),(1178,14698602631),(1181,137999716352052),(1184,140202162176147),(1188,10469416981),(1191,933444573054567718107344601165),(1197,9445602264932655841437),(1199,124826276857169123924820030),(1205,115154464471884667940544548),(1209,671110015247155224),(1214,1144045712428294318),(1215,14093884496544566927422),(1216,38388007003775639375806520),(1217,3383607),(1219,3416445),(1220,7564052382712138514580),(1224,3383679),(1225,3137917),(1227,14430101654),(1228,84627205701971148200394760),(1229,38388006967746293205008432),(1230,131948911960085),(1234,2072825),(1238,139098758209588),(1239,96718234826099057001496593),(1240,140753663410396),(1242,1044961022799028276),(1247,1148524020133584948),(1250,1017869596650553368),(1252,127008023134358),(1255,138554371768461),(1256,14093884498194169970750),(1258,122060220391559),(1259,14093884498192558989367),(1260,140202162176135),(1263,140753663410336),(1264,93996380822013768234164253),(1265,2040049),(1267,13245271212161739063376),(1269,2576145825244878819315182056243225),(1272,968383332164452484),(1273,274854728760860953956114251806),(1274,136348636741648),(1277,1080990369707925609),(1278,104465886789779),(1279,9224471041622993944754),(1281,3416373),(1283,1080989263015518232),(1287,1148522920622260386),(1289,314474553190503135476223541328),(1297,3383655),(1302,8892402627796627103920),(1303,633901471333153050184327495877),(1310,9408979020254428192974),(1311,11400650854583918886972),(1312,2535603292888287675761057945911316),(1313,93696104744499372198453273),(1314,37783433354930696478933021),(1316,208915598770267),(1318,2576175539735826751411898984890400),(1319,16980582632),(1321,77380144830929270763659426),(1322,96718751334929821528743961),(1323,93091900066591091609247764),(1326,623995533130310267332200071364),(1330,1139531116677685405),(1339,14020097521899533074524),(1341,14020097521899197399100),(1343,8855464076159572877366),(1350,2535603292888877994092713793224736),(1352,114852565098911132782436397),(1353,9445881516150320652447),(1356,114852565098911132782657613),(1357,633901471333153050184327233708),(1359,106113676853272),(1361,2576168110282645202702860428959782),(1366,309520072839492420532810653728),(1368,11363446580124630417433),(1369,93696436745360301518741529),(1374,72543150154257864512987270),(1377,1878069767848763421),(1378,14020088513050473570349),(1382,160950945523586523114898718742),(1384,990910129481449631),(1385,14093884496544566927454),(1386,9003056068993060806820),(1389,136905574195432),(1396,127008023134415),(1397,96718751334929271772938265),(1398,14698602694),(1399,118210788761747),(1400,118210789040275),(1401,9150553435095270719608),(1403,9445602257236074447005),(1408,314470321470415540720478142508),(1409,8560329707621518287023),(1411,767600205018230451037509443606),(1412,13577871053491706396720),(1416,1148557009375387855),(1423,2535563670948496279326200072478766),(1429,1040435979809603759),(1437,73753035317191151377784965),(1439,1153054011731779760),(1441,140202162569366),(1443,14362288214),(1449,108203214782563847118823462),(1451,140202162667670),(1458,14020097521898996146268),(1459,100063678767157),(1463,118209782268051),(1464,77380661380303427791585442),(1467,77380661294708645384437919),(1474,7261716721353888740840251425882213),(1476,127008492937426),(1481,1139543212446761136),(1482,14093884494344268242975),(1487,9003056068993060470917),(1488,14020097521898996146236),(1489,14020088509750529450013),(1490,9150553421901131186296),(1491,14093884496544902029359),(1493,15436030054),(1494,1044962122311065735),(1495,93091014645394101443600404),(1496,1148557009375445182),(1497,108203214755541699464142895),(1498,122060555919505),(1499,981902929958592674),(1501,107598678076773038438522948),(1502,1085494517749563588),(1504,16980426854),(1505,1071984270166999255),(1506,96718751605150747711701024),(1507,1116972981131706488),(1508,108312969494662),(1513,7932955736241568268447),(1515,122060220555414),(1517,140204713058511),(1520,9445602263833748308143),(1522,1148548762098712766),(1524,74961592138865116760277112),(1525,9150553435095270621214),(1527,124826276771579287373799446),(1529,38388007003778938716012600),(1532,1044962121573073032),(1533,2576175539735826751410799204818976),(1535,8191322758107861598354),(1537,108505446021268330798006310),(1539,115759000938956105846038547),(1541,114852565098911131373150237),(1546,1080990362527146008),(1549,2393485284176568275008928950255638),(1552,1044960471164190852),(1553,127557309087877),(1554,1044960471835836614),(1556,122059549311133),(1557,122060220588167),(1558,8523395679379461947524),(1559,8412652158497523302532),(1562,59489443474633438990124932787111059488),(1563,881448370989392170525762625604),(1568,139104396026032),(1573,1148554808942387357),(1579,9445872513900143747292),(1582,2040037),(1584,14093884491596093440062),(1587,139104395968732),(1590,62871706577752443885592712),(1593,1153054011597586608),(1596,11437553313092724842521),(1598,120960709157024),(1600,114852638899398225093468189),(1602,69218567184781239748165789),(1605,122060220211335),(1617,8191322758108935348359),(1618,9335137996365948010660),(1619,279808000370424893023302664236),(1622,77380661420845722727334094),(1623,132506722009224),(1626,138003609215111),(1628,14429708423),(1630,16712081637),(1631,118211594346655),(1632,127008022716563),(1634,2454463750953809441888038166110230),(1636,15503941847),(1637,8117288054694580748349),(1640,77380144830940267020861616),(1644,999913480244158621),(1646,108203030288100962167349295),(1651,1067480670338154694),(1652,1144046262788145329),(1654,119860593524760),(1657,14698602646),(1663,8486529194685113376822),(1668,130857387729111),(1675,19647332235247982129446937),(1676,96718751334932021088878623),(1679,1121528813266370767),(1681,122060220588179),(1683,112713230516357),(1685,2393485283571957786742675004956694),(1692,2576175539735826751410799204630559),(1697,869295345343234198),(1698,13872496543862660833336),(1700,314474553079768622890031177759),(1701,1693419988264484920),(1704,2576175539735826751408598570754077),(1706,140752254066895),(1713,1135037413527691436),(1721,100059182440469),(1730,100063678832697),(1735,869299743725289634),(1739,115457101795695841719599151),(1741,549947482372259778042607226537179384807430),(1742,21104030014093996422269793254708199468),(1746,76775645027646455489609894),(1750,1117014217448464504),(1754,7748791630851748451635522859499567),(1759,16643981399),(1761,127557309071495),(1762,132506520756388),(1764,7342628397935618048132),(1768,309517049787010571166598676524),(1770,85770296336408),(1771,97020982920442816355557398),(1774,2576138394884560044429112944885777),(1775,1139547059999326328),(1777,111225344864161882050142255),(1778,115457101755155197461012511),(1784,5192928283521582371481575832928444),(1785,2072663),(1786,11437661439067005837365),(1787,8523395679379462021252),(1789,21103847425351937794003856275733348372),(1792,1148554810285162711),(1794,1035953266741813272),(1795,127556503347336),(1799,93696104744499372399779865),(1805,1148536115768598711),(1808,107598678099293235598630980),(1815,134705074331846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30da065c1d908dd 0x2dc13c40df876e 0x130c3e940b7800e 0x18c5da817307da) (w 0x5320fbc00708d6 0x32e401e831100c2 0x7dc4038289104a 0x2f920a6c3750be6)) (q (w 0xdd44da80890bda 0xac40da800709ce 0x10bc1ed421784da 0x221c52480df0902) (w 0x167428b8339186a 0xcd40d682171072 0x1ebc4c38a230fa2 0x25c41282b10f0a))) (q (q (w 0x1f9c3ef87dd0fca 0x2054022803f1a46 0x20ec342805f04da 0x194442e82cb105e) (w 0x20cc2f984e70936 0x22941f64217908a 0x168c2358063194e 0x6242be88070c4e)) (q (w 0x12ac2a58ba30606 0x53404384bb05fa 0x1e14422883306ea 0x288c3ef89870fce) (w 0x194416186850fba 0xbf41198086829b 0x37c240857d05f6 0x145c19c8a490f4a)))) (q (q (q (w 0x20ec0a688390b3a 0x1f943d789870fa2 0x85c16186850fbe 0x2dc42284e70ca2) (w 0x20ea06fc0010be6 0x37e25080df0cde 0x1f220a6c1ad0861 0x2fc05b40df81be)) (q (w 0x5e205fc0070002 0x167c6e48163086e 0xecc234814b07fa 0x20540e38d2303b2) (w 0x20bc114805f04da 0x210423486f91362 0x21a0c4c00709ce 0x20940bf82970246))) (q (q (w 0x13e42a3833114a6 0xc841d98dc516e2 0x11a40a58007033a 0x1be411484e71362) (w 0x21c5838c0a8247 0xf4438b816301ae 0x20e41fe859f0a2e 0x26c441d84b10246)) (q (w 0x21040a584690df2 0x1f743ba89871446 0xb0c34287e70fbe 0x19cc14e884509ce) (w 0x20c400080bf0312 0x130c0b58008810f 0x1be44d880070992 0x10dc071412389ce))))) (q (q (q (q (w 0x71c691817903b2 0x1c273805f102a 0x37c250808681c7 0x21e24d8b470ca2) (w 0x37e11a80510379 0xa5a0b5c4a11829 0x294c49a81430ac6 0x13e45b88547099e)) (q (w 0x67419083b31b8a 0x1be44d8812308d2 0x1284702414389ce 0x48c11480e30286) (w 0x1564000816b0df2 0x88c05f8007010e 0xabc30381ce8003 0x2fe2788008810f))) (q (q (w 0x1f7c4228ac31045 0xf8c33986850942 0x18f420b82e313f6 0x142422284cf083a) (w 0x8a4270810502ea 0x2d1c13c84e70206 0x45b386fd0936 0xf2416c40e38ca2)) (q (w 0x38c00086fd1c36 0x18c0de40e38446 0xd4441c414384b2 0x13c250840b1076) (w 0x107420b80f105c6 0x203c2848b570962 0x18fc3208cb505b2 0x13841fd81050c7a)))) (q (q (q (w 0x2dc20f8103088a 0x49437e839f09ce 0x2de111800101c6 0x5d41d0806712b5) (w 0x88c00f800a81c7 0x405b86fb0be6 0x178459f8a9a8003 0xa5418c86fb11ca)) (q (w 0x49641f8830816f 0x198423c83eb0761 0x33241e780411686 0x41bd8b470083) (w 0x22000c49b000e 0xdec020416b88ca 0x2b437180088083 0xfd20bfcb110dda))) (q (q (w 0x1c020418984da 0x6144f88ca2842f 0x8ce27388d6830b 0x96618b83110c05) (w 0x9ae13584750e55 0x2ec458880ad017d 0x42c1f840bf8dda 0x42e27386f917b6)) (q (w 0xa2627386f90919 0xb760ce830d01e5 0x6f2171c0e5012d 0xc0e0308375033e) (w 0xba0d9c0070365 0x164c293431986e2 0x25a19ac7af130e 0x2ef21a8c15513fa)))))) (q (q (q (q (q (w 0x29407f4371879e 0x3fe0768824814b 0xba21c8c19f0a69 0x2940a042e984ca) (w 0x36c30c8d2a814b 0x30417a8263082a 0x36c40f4141858e 0x7b413982b2873f)) (q (w 0x22139c00706c2 0x1c2c21c43a189e6 0x414285416b82d6 0x139c08285088753) (w 0x10ea086c6f5021a 0xec619e89831bea 0x366c3ba80d90e3d 0x31840d8875f100a))) (q (q (w 0xa6c1d8818f09f6 0x19d41638263067a 0x1d7a0c7c55b0a2e 0x1d1c1c3429b8802) (w 0x18944c8807287b7 0x412039c77d0b4a 0x13a428580ed19e6 0xcf414d85d687d7)) (q (w 0xbdc4ac884111ee 0x67c5cf429b91a2 0x18f453f866303ca 0x25c23b81090636) (w 0x2ed465c81051022 0xa6c051882f1ae6 0x278c32f848b0cea 0x13a428580470266)))) (q (q (q (w 0x7120f2c16d07d6 0x254447882c7018e 0x5b41f581e51076 0x75a0e2c9e30076) (w 0x1dfc4c88a03065a 0x165413382e90efa 0x21ec163815f0686 0x197c48f899d1082)) (q (w 0xdfc01b41e585ee 0x21bc43a84471336 0xbdc32f82c700b2 0x20e41a1844680b3) (w 0x217462e8059104a 0x16617b81e50146 0x345c174859d00e5 0x57c1a1859504ce))) (q (q (w 0x254443b82c7018e 0x71402c89191076 0x197c01d848b0d26 0x2082039c9e305ee) (w 0x280c3bf872108d6 0x142c16388fd0bae 0x5b44b6884707d6 0x278c17b8c4b09d2)) (q (w 0x255c01b894a838b 0x2594163815f18ba 0x25b449588471102 0x278c03981c5021a) (w 0x12cc25b865f0076 0x1ce25889a5017a 0x4342848d1f02d5 0x2162086c6f509ce))))) (q (q (q (q (w 0x21440768c5d0666 0x278c42f80590146 0x12ec25b885b10ca 0x12c4245810d0d52) (w 0x26202cc0730076 0x13342d9831307ba 0x1c1432e80130ed2 0x29941d44073800e)) (q (w 0x3ca04cc4e902da 0x25c581819f1676 0xdac28c83d91b4a 0x31b2079c1990cce) (w 0x8fc4fa881d02e6 0x25436c8105046a 0x17ea0b5c4d109be 0x1f4425f8407081e))) (q (q (w 0x1b643c184a509b6 0x2ed440e823f14aa 0x248c4ae84b102d6 0x1b2a0e2c3430226) (w 0x2f0c04a81b9064e 0xdec15685550732 0x17244a983cf1992 0x21f404081c50b8e)) (q (w 0x1aac42182c70132 0x164258807312d2 0x11a456841c5800e 0x12c414dc16d03cb) (w 0x2c0412b8952855b 0x274414185c703f6 0x1dfc31289911406 0xba468b84d10efa)))) (q (q (q (w 0xe0c1a1859504ce 0x248c156887d0102 0x210c063865f058e 0x12dc25982f70d9e) (w 0x7ee02c81c512de 0x7ec389816d0719 0x1b3c1bb8059038a 0x18944c889d084af)) (q (w 0xba468b877d054a 0x2041a1859504ce 0x7ec4b4825710fa 0x7144b782f70966) (w 0x31c32f82c71246 0xd120e2c0591086 0x25c4258820f02da 0x4f20fdc059038a))) (q (q (w 0x12c40e289710246 0xefc1c8425780b2 0x251c2cd8375054b 0x207404b80370636) (w 0x2ed461589531a46 0xbdc20a88f90082 0x48c4b4825712de 0x139c0fd887d0102)) (q (w 0x197c06381c512e2 0x25742588843058e 0xde00380591246 0xb1c18386190edd) (w 0x25c443e81c58686 0xbd426884e709d2 0x218442180c10092 0x95e25d886083f7))))))) (q (q (q (q (q (q (w 0x22156c059006e 0x1c1433e865d0026 0xc4e25d896e860f 0xdc0fd8861060e) (w 0x251a18dc4b100b2 0x18406a80330052 0x27c45db8953077a 0x280c141818b079e)) (q (w 0x1c843be877f1446 0x190c1a2816f103a 0x124c67983c50c72 0x23e40768d23092e) (w 0xbd4069865f0262 0x210c06082c70092 0xa600381fb10c2 0x254c5d780f3128d))) (q (q (w 0x18ac6cb897f0e82 0x12e468b84a70c4a 0x136c4c88a031a46 0x1df43bf88f9094a) (w 0xd0c1338141038a 0x248c4ae802910fa 0x304163804905ea 0xdc0fd88611086)) (q (w 0xc6c4b486cf0962 0xab44b740c180b2 0xc4a060c0590182 0xc6c0608971027a) (w 0x16401b88610962 0x16623480e8806f 0x295c23882ff0e81 0x2382060c659057a)))) (q (q (q (w 0x19c5f040d59766 0x3ce3e88b0881d3 0x6ac5b78061178d 0x23e2098c0070332) (w 0x25ba0a0c0150046 0xdc487814104ae 0x2e941df8a5c84af 0x42467986350c7a)) (q (w 0xdd4614834508ee 0x504258887d0213 0xa0e01b890f02ea 0x280c4028d970181) (w 0xd2c26d876d0eea 0x1a4c33c812718f2 0x14d412783c08183 0x25c0cf83bf0606))) (q (q (w 0xdd4615850b1a46 0xa0c06088f9055b 0x25a4491895d0962 0x12dc25980c702ea) (w 0x243c0a0896f12e2 0xa0e4218257006e 0xf5404b8ce907fd 0xf341ec8b6f0aa2)) (q (w 0xf2a189c5190332 0x2e9447c802705ce 0xd1455e8cf302a2 0x21f465c8c7d1852) (w 0x31c0ba86930962 0x5044b789470b3a 0x9e4b48037121e 0x546098840512a5))))) (q (q (q (q (w 0x251c01380c111f2 0x25a4491895d0506 0x95c25b84b3018e 0x5044b7884312e2) (w 0x3212013c037121e 0x363c1c983970396 0x1845e3835116de 0xa0e1dd8dc307de)) (q (w 0x5d41c68375020a 0x30447c809509be 0x12cc25b84e910fa 0x25bc4b48971018e) (w 0x243c4ae89230282 0x374218dc007006e 0xbbc21387bd1766 0x90c146832f1002))) (q (q (w 0x156c14288dd08e6 0x167409889530cea 0x30447c831b128e 0x9c26884e910fa) (w 0x95c06384b3096e 0x1a4c421892312ba 0x5044b7896912e2 0xc4a013c037121e)) (q (w 0x12c4156428586d6 0x243c0ba88f90282 0x279c5c2428d806e 0x113457685c90ab6) (w 0x4c4285876912a6 0x251c2ce8c7d1852 0x25a44b884b1051a 0x5d447c814112de)))) (q (q (q (w 0xa0a146c037121e 0x23e41c6837508be 0x25401b890f02ea 0x1362141c007051a) (w 0x2b4c14087ff0f5e 0x1674098895308e6 0xa342688283128e 0x9c15e88f904ae)) (q (w 0x196442189710d26 0xdc487814112de 0x5d4286402792d2 0x9c27386fd04ae) (w 0x9e01b890f0962 0x367212bc4db0e81 0x12ec0bd42818ba2 0x25bc25884690a26))) (q (q (w 0x243c01387110282 0x5ee0128027806e 0x10a2141c6a9004d 0x5f413e84dd0f96) (w 0x172424582630682 0x156c28b86930cb2 0x101412a417d8b3a 0x5f417286390926)) (q (w 0x12dc62e89050352 0x241c47f89090966 0x434489890d0076 0x230c06a417d8962) (w 0x16741218b53065e 0x2b1462e89050ab6 0x20041a089870f7a 0x13a446e886d0ffe)))))) (q (q (q (q (q (w 0xa0c349817d09a2 0x241c48686750b92 0x5ec48989091062 0x9c086803b006e) (w 0x9e01389e30962 0xde33d8cdd0f11 0x12e579804b012d 0x35632c8a3f14ad)) (q (w 0x2fea086c0610825 0x1da20bdc2f70cb2 0xfba0bec99719e6 0xdd408483bf0a0e) (w 0x5f45d28061071a 0x372084c4e91852 0x17da06ec51704d6 0x3744a983cf06f6))) (q (q (w 0x1fe43f6877505b6 0x5c084894716ca 0x13a4614817d174a 0x25a432c892312ba) (w 0x35417f82ef0cf2 0x2a44308027018e 0x25bc349884304c6 0x3044c38a9881bb)) (q (w 0x49c63c84d50eda 0x21840ba80dd10fa 0x257401382630152 0x31c4b486591246) (w 0x5044b786931086 0x144019804a8183 0x3e403280f70d66 0x46c08e8139076a)))) (q (q (q (w 0x1e840c587290912 0x98431286310e4e 0x290439a87ff0ff2 0xd3405481590ec2) (w 0x218406983011586 0x210c0638659004e 0x33cc004404b8d26 0x6942e14065932e)) (q (w 0x3761ba83030a6a 0x23e44ae8151128d 0x30ac06e83508213 0x1c5426883311852) (w 0x18c424483b511ba 0x62c3fc8729050e 0x290435887a10ffe 0x1a4c32c87610d3e))) (q (q (w 0xefc0cf80dc824f 0x30a46158d23012e 0x166c0e5807481bb 0x2dbc1cb80759b1e) (w 0x261c5e383510d5a 0xfbc6e187ff00c2 0x2542808ad30776 0x49c17380dd09a2)) (q (w 0x4241ba828512a6 0x21f40258175071a 0x1a4c06088f902d2 0x25bc32c802712e2) (w 0x31c4b4890f0282 0x23e2025c0071086 0xc0434882d901aa 0x5d4430844507f6))))) (q (q (q (q (w 0x139c37e80410452 0x31c0a0896f004e 0x132020c0071086 0x6341ad404d80c2) (w 0x388426c855b076e 0x251c098859d12a6 0x30632c892312ba 0x1345798035012d)) (q (w 0x3ec35980c106ea 0x1ec408d80fd01f2 0x1fcc3a18a231322 0xd340ac87f90fda) (w 0x9c43080d30602 0x31c4b4814112de 0x21f402089711086 0x9ec13e403582d2))) (q (q (w 0x254c3f6855b0a2e 0x9c4a3813116ca 0x1d2060c6930cb2 0x1ab45b783970726) (w 0x1844c38bc706a2 0xeec1f78dc30ffe 0x134404a850115a6 0xdd414280dd12a6)) (q (w 0xd40ba838d0182 0x12c34982bd11f2 0x1964013804112e2 0x25a4487814112de) (w 0xd60038843018e 0x7b2020c00706a5 0x1c193404b800e 0x25600386ae80eb)))) (q (q (q (w 0x1bda060c007141d 0x1c5bb40dd800e 0x49e00387c08213 0x30b2098c007176d) (w 0x1c57b4139800e 0x5f6003891a82a3 0x16d20c6c00706c1 0x1c04441a5800e)) (q (w 0x6a6003861e8113 0x294a0e5c0071bed 0x1c0dd41ed800e 0x90e00387d28377) (w 0xe52141c0070f65 0x1c195428d800e 0x71e00381c6855b 0xc2216cc00709f1))) (q (q (w 0x1c3bb42db800e 0xc2600389f085ff 0x38a056c0070159 0x1c05b40e3800e) (w 0x21e0038086816f 0xf720d5c0070355 0x1c1944313800e 0x75600381d48637)) (q (w 0x5fa0ffc00703fd 0x1c0c2417f800e 0x8ce0038232830b 0x2912003c007017d) (w 0x98c15e89710d26 0x25bc42188f90016 0x5d4430859b0282 0x96c0a58c7303a6)))))))) (q (q (q (q (q (q (q (w 0x243c01a84690e22 0x6f45e48cae8017 0x2fe0a5809700c2 0x51c07381a70559) (w 0x5d40058043017e 0x11a40a58c7303a6 0xd4388814104b6 0x5d41c6400b921e)) (q (w 0x210c19e8d16806b 0x2c43082f50092 0x11ac03b404384c6 0x67c01983ef0a6a) (w 0xce1ba8061077e 0x7ec2f3864317d1 0x1de0058af300ca 0x10c4b8821704f1))) (q (q (w 0xcc03b404391f2 0x1d0203bc0d306ea 0x365c5d78489076e 0x18c44c88a030f3a) (w 0x135426d86250c56 0xba468b877d0efe 0xb1c1a18267038a 0x377a0d3c0c70cbe)) (q (w 0x21f401480ed132e 0x248c4ae8027034e 0x218417a80491086 0x1dc4a389690016) (w 0xabc0e740298086 0x25c128819700c6 0x348c0608179132e 0x8a451e821d1856)))) (q (q (q (w 0x139c3778689042e 0xddc021802912e2 0xcf416b40298016 0x310403b823511f2) (w 0x218442180c70cbe 0x42c4b8800b0092 0x4c45c940438052 0x1de382865d0a56)) (q (w 0x319c060c2ff0b3d 0x1dc12e817909d2 0x11a40a5827f0086 0x2c1bb80290e0a) (w 0x64206806a8053 0xe1c08d811d05a6 0x8fc11c877f0e4e 0x222c0378ac30ec2))) (q (q (w 0x197c4ae8969155a 0xa3200cc96f05ea 0x290447c818b1b8a 0xb1c013869302f6) (w 0x210c063865f0016 0x19ec212404388d2 0xb6447c887d07ca 0x25c437c83b3038e)) (q (w 0x84401989530086 0x11a44b782f501a6 0x12401480190296 0x210c16380c710c2) (w 0x21e2021c0270016 0x23e4198887d04c2 0x5ec5268d390152 0x25bc17a865f0d26))))) (q (q (q (q (w 0xb1c43080490052 0x1ae013800b1086 0x11c054c253017d 0x21f454981090217) (w 0x19ec3af89831c1e 0x139c4b788f907ca 0xf440d989530df2 0x1ac4b880590b3e)) (q (w 0x64234814b0086 0x31c43080490052 0x9c0058843058e 0x71c69180a88213) (w 0x1642cf83d10212 0x10c035897109ce 0xa400c84690296 0xb1c01388610092))) (q (q (w 0x6642180c70016 0x3dc52a818b01bd 0x280c39c877d1562 0x36c3b687731306) (w 0x23e413186791c1e 0xa642180c7058e 0x14d43c1844d01e5 0xefc0cf838b07de)) (q (w 0x207404b823f00c2 0x5ac5da8c2b1a46 0x17ac68489530b92 0xb1c1ba80290112) (w 0x26443e83430102 0x4f44b8884312d2 0x10e00580190996 0x145c0c784db006d)))) (q (q (q (w 0x1dc44a987bf0b92 0x19e4707855906f6 0xba424588f90052 0x31c163865f0686) (w 0x248c42181a705e6 0xa6005802712ba 0x1f4455885230911 0x1dfc3c18a030f3a)) (q (w 0x118c1c5862b0c52 0x5ac5da881d047e 0xdec4a985c90cea 0x197c16380270ab2) (w 0x2c00c8843018e 0x17f45c281c280d7 0x17da054c5c90ab6 0x2a44a980df879e))) (q (q (w 0x1df43c18a230fa2 0x207404b823f0716 0x2a65da8c2b1a46 0x254c1e781990aa9) (w 0x2a40b585c70b92 0x10c4a3802900d6 0x26443e80810686 0xb1c265813d12e2)) (q (w 0x25a400c88430016 0xf9c1da843e8053 0x36b41ba83c9128e 0x85c5da81f712a6) (w 0x11ac1c6871309ce 0x1c8440e89f502e6 0x25bc17b869f0efe 0xddc01389690052)))))) (q (q (q (q (q (w 0x210c063800b058e 0x132c03940298032 0x21f2021c0290032 0x2241338dad0536) (w 0x3543fc88f90f0a 0x25bc17b869314f6 0x52c09189710086 0xb1c01380190052)) (q (w 0x210c063865f0016 0xd343b1800c8017 0x2d9413e87ec801b 0x66349855b0a2e) (w 0x98c00c8c5d1209 0x2f401d89070cb2 0xa6012834f149e 0x261c22582550515))) (q (q (w 0x2d942ce842d0fda 0x3174482855b0a2e 0x19d4349802911ce 0x9448989071212) (w 0xd3c01d8a4f017a 0x28c24382aa8053 0x381a021c2bb067a 0x20841da806b80c6)) (q (w 0x18a4390848900e7 0x280c06a87a10efe 0x211c2eb80c70ece 0xbdc32c82bb0086) (w 0x7c462e88168087 0x12241da806b1032 0x1c8406382870c62 0x1e1442e803b058e)))) (q (q (q (w 0x1fcc3cf87f90e52 0x2f417b865914f6 0x1ca051c34f149e 0x252c3bf843f0e42) (w 0x255c0638c5d0d3e 0x10c2df82c70146 0xa452780bd05ee 0xd3c01d80270916)) (q (w 0x18e465f40298016 0x23dc13382e510f6 0x267434f80d50efe 0x293c05e82f70d26) (w 0x21044b6874f058e 0x2c1a780270052 0x9e005834f1c02 0xa60e888cd0379))) (q (q (w 0x2e00589e3004d 0x19c5958303029d 0x14645d68da506aa 0x24e2013c19906f6) (w 0x210c0058043893a 0x1ce6df89388017 0x3772051c14b00d5 0x1c7c3aa83370baa)) (q (w 0x2a602980550e32 0x1ba063c24f0081 0x1252037c6590976 0x171c4e840d586ea) (w 0x25bc0a0890e81e7 0x2e00d800a8213 0x4f662b863d1949 0x241a0a7c1f303f9))))) (q (q (q (q (w 0x544844125824a 0x21744b28961095a 0xb520b5c5910b1e 0x9945ca8347026a) (w 0x1f744c887e705de 0x4d6349800b0cda 0x21120bdc1b50561 0x220c7c411002a)) (q (w 0x9d46a1419789be 0x145c216419f81ce 0x6ce5e08954834f 0xdec664810517f1) (w 0x716000894a8387 0x2f4a0e9c0011279 0x190c14141f1831a 0x128400541fb879a))) (q (q (w 0x72e33081ca83fb 0x2eea10eccc10275 0x5da11cc4090b4e 0x5de005859d0ac2) (w 0x241a128c25b1459 0x11745694255907e 0x288c4c88ac5074e 0x1f7c3ee894f130e)) (q (w 0x17242af88910d0a 0x2c33686530be6 0xf3c66842618d26 0x3b46e2806484c7) (w 0x1484417818b1072 0x3240a4806f1482 0x194c41189491baa 0x442386930cda)))) (q (q (q (w 0x7f43cd802f1062 0x308c171406f8016 0x7942618131092e 0x32e4037816d19b2) (w 0x34e2037c46909d2 0x7c418802f00ae 0x208c6ea8149105e 0x2094349800b0ca6)) (q (w 0x147c417413183fa 0x10844038af102c2 0xf1c1e7831f00c6 0xb2441e88331076) (w 0x52c03788250686 0x2c00088471082 0x4d4580414983fa 0x1a145f984b70966))) (q (q (w 0x157421689811202 0x20cc32981490a2e 0xd0c16486930cda 0x21040a5806f104a) (w 0x7f40058001108e 0x261c1c78220826b 0x12cc24184db1406 0x34e41ed877f081e)) (q (w 0x19b43298d19151a 0xd0c00582c90d26 0xebc27281968293 0x65e0a5806303ee) (w 0x65c40381610291 0x209441981351072 0x21040a5806f0262 0x7f40058001108e))))))) (q (q (q (q (q (q (w 0x5d40f58794826b 0x4d441881498e22 0x4423806f0262 0x2104234814b0016) (w 0x524411406f83fa 0x1bc17b83011062 0x20dc0fe884108d2 0x224417406f83fa)) (q (w 0x2524183812b001e 0x211c329856509d2 0x8d4382800b0002 0x79a095c1fd00ee) (w 0x25240bc8dfb09a2 0x20941a1802f0ca6 0x2c00088471062 0x214004413183fa))) (q (q (w 0x197426580750026 0x4ac09840138e0a 0x974009882305ea 0x1dc4188235048e) (w 0x21140a5818f0e0a 0x20dc420806f03fa 0xa1460a401383fa 0x340648839105e)) (q (w 0x4423866d02ee 0x1be0fe85f30016 0x1e5c60a81570055 0x131c22f83cf15a2) (w 0x19b40768065092e 0x17cc0058001108e 0x281a015c4e903fa 0x1d60008c15043a)))) (q (q (q (w 0x21140c7802b1061 0x227c3ef882f1586 0x194c4a480750d0a 0x2c00088470cda) (w 0x20dc0fe88230be6 0x20c2015c1fd0026 0xc0417a80c9831e 0xae0fe88230056)) (q (w 0xac104816916cd 0xae00581fd106e 0x20c441d8027105d 0x1bc130800d1072) (w 0x4423883d02ee 0x208c00985f30016 0x7f441b802b104a 0x105428c89c4801b))) (q (q (w 0x30542af8a0705ea 0x63c41880570242 0x44238653001a 0x208c00985f30016) (w 0x7f44a4802b104a 0x20ec13d8018801b 0x18401981ab1072 0x70425d80ef06a2)) (q (w 0x341048b67031e 0x211c329894901a6 0x17cc00588370002 0x360fe88230026) (w 0x72a00cc0ed00c9 0x13a41bd8cc9079e 0x404072808a804f 0xac15280968057))))) (q (q (q (q (w 0x167441c837503ee 0x20c40c785970b36 0x194c34287dd0762 0x32e4336883d1066) (w 0x6441785f300ea 0x13a4006816d1852 0x4c013883b0b92 0x2c41b8001108e)) (q (w 0x30a400c8b6703fa 0x20dc00584e902da 0x331200cc00d03fa 0x35c3f0834b140e) (w 0x2bc44e48ae9105e 0x4145fc842108f2 0x194c1bd8cc9079e 0x2c00088470cda))) (q (q (w 0x6441280130be6 0x201a015c1fd106e 0x13444708bb5067e 0xbc46f2895f0416) (w 0x1e144c883430a52 0x1f9c3ee84cb1062 0x4a43428845031e 0x20ec60a85c904c2)) (q (w 0x19b441e86530056 0x2c41b8001108e 0x209400680130be6 0x112a006c1fd0032) (w 0x20ec0d38517066a 0x20e450381ab0b3a 0x63c01180d50d26 0x4423883d0ca6)))) (q (q (q (w 0x18415f8019104a 0x3bc00985f306a2 0x2d9c41b82090382 0x360fe800d0016) (w 0x2e006849b0015 0x4ea006c001108d 0xdca009c7e1039a 0x2dbc08382b3036a)) (q (w 0x10ea00cc27508f2 0xcf43ee862301ae 0x19c02540238b92 0x1c14186813c8057) (w 0x23e2019c00b033a 0x1dec299404b8582 0x1be4f0889680cf 0x19a03ac30907d9))) (q (q (w 0x6f419082010406 0x6f4015800b033a 0x9640ca805b04de 0xdd40ce8321062e) (w 0x106c324402b8016 0x19e0058321136a 0x25c4ea81110741 0x2c1908531136a)) (q (w 0x3c22d80b88117 0xce00587050066 0x68205cc00b0425 0x2c14a40d38016) (w 0x3be005829681cb 0x9c2080c00b0521 0x2c0c841078016 0x48600583148223)))))) (q (q (q (q (q (w 0x9b2094c00b0641 0x2c187412b8016 0x4d6005828e8263 0x114a09dc00b0649) (w 0x2c353413d8016 0x25600580948293 0x1ada0b4c00b0f45 0x2c13b41778016)) (q (w 0x37600580dc8323 0x89a0cac00b0e19 0x2c3bd41a18016 0x6ae005878e834f) (w 0x49a0dec00b0f21 0x2c0ee41278016 0x73600584e28397 0x22820eec00b1029))) (q (q (w 0x2c26241e78016 0x7f600588e883d7 0x24b20bec00b02f9 0x2c48b42018016) (w 0x82600589728407 0x26b2105c00b0609 0x2c4da42138016 0x88600585ac843b)) (q (w 0x26fa0d2c00b0349 0x2c29242278016 0x2ce00580b284b3 0x24ea0ddc00b0375) (w 0x2c0a942618016 0xc6005803082a7 0xc5a066c00b0199 0x2c18842658016)))) (q (q (q (w 0x33e00580ce84db 0x151a137c00b05b5 0x2c01c42718016 0xf6005803c8073) (w 0x67213ac00b0759 0x2c03f419d8016 0x1c6005807080ff 0xa4a0f7c00b03dd)) (q (w 0x2c0d142778016 0x11600580448347 0x2b20ecc00b03b1 0x2c18540ad8016) (w 0x816005820484f7 0x1b205bc00b016d 0x2c065406d8016 0x17e005805e8197))) (q (q (w 0x1a13fc00b0635 0x2c0c440078016 0x5fe005817e8313 0x2102005c00b05b9) (w 0x232141c8450066 0x1b1c39e807d014a 0x58422087591ba2 0x12dc17d82ed067e)) (q (w 0x16c1f6407d8966 0x33c10480cd0612 0x22c138408d8226 0x78a045c645020e) (w 0x79421080970986 0x58441281bd1972 0x3bc173834902ae 0x23401c83130116))))) (q (q (q (q (w 0x65c2348dc5100e 0x36140008847033a 0xc340948adb1086 0x1e40e4800a811b) (w 0x15c4038cb900c6 0x2fec11a815702ca 0x208c6ea82fd112a 0x36142348dc5011a)) (q (w 0x67432b853d067a 0x2b6c4218001108e 0x2e141830d0252 0x744014822b167d) (w 0x2c418871104b6 0x2e186819d0a7a 0x20dc24d8cbd1085 0xd5a005c8410016))) (q (q (w 0x23d45f982ed05f6 0x5745fd4057878e 0x1e632b84bb05fa 0x20da046c21112a5) (w 0xec421849b0422 0x24da052c00b1076 0x25a4000849b0026 0x2c05289510076)) (q (w 0x25bc052c4a10017 0x1f20abccbd0066 0x8ec1c381d70142 0x93203ec4b702ce) (w 0x2acc36380f70362 0x260c5f7873701b2 0x1fdc03e877d0f02 0x142c0b6887d01b6)))) (q (q (q (w 0xb0425884b70906 0x44c4ae833d0cf6 0x2f1c03a40a182ce 0xf5a03ac0cf019a) (w 0x1df42cd899101e6 0xc4c1738387151a 0x59c03a803901de 0x37140cb808b103a)) (q (w 0xc340ce812908d2 0xb0465e86570d26 0x55c33d84a1067a 0x12422a40398016) (w 0x195c01c80f390c2 0x32f400582c10942 0x13c077403982ae 0x51449a81ed01e2))) (q (q (w 0x19426782890116 0x1642348dc513be 0xcc186819d0252 0x25c409184e70df2) (w 0x32f400580390942 0xcc250808c8067 0x25a019ccbd0016 0x195c0794039819e)) (q (w 0x2944f1804280cb 0x742019c00b0066 0x96c12880290456 0x14f4045c4690053) (w 0xc34052890f011a 0x23665e8033033a 0x22a078ccbd0e61 0x14f4078819d061a))))))))) (q (q (q (q (q (q (q (q (w 0x1cc2045c033011a 0x10a01dc9070076 0x22c250803b013a 0x2e0058033011a) (w 0x25a2019c4cb0131 0x2e00580a518ba 0x32f447c84a1105e 0x1a12005c00b11ee)) (q (w 0x20c441d8c150046 0x5433c800b0be6 0x17cc0098651108a 0x20c201dc6cf0016) (w 0x211400a803b0586 0xec1b788428077 0xcf444e403b908a 0xefc02381848117))) (q (q (w 0x14cc29a84e90c86 0x165c1a5859b104a 0x17cc468812917e6 0x14ca046c83d0016) (w 0x2662cd82e7034e 0x27609484570d62 0x9d4299869b03f9 0x20944ea851508ce)) (q (w 0xa7c1a584d10a82 0x288c4c8871511ba 0x3754046809d0fda 0x305404588310056) (w 0x67433c85f30252 0x195c1ba86930d56 0x2c41d85c90076 0x2c2f9801305c2)))) (q (q (q (w 0x22e250803b8d9e 0x1e2c3b887d1029d 0x136c521839f13d6 0x19e44bf8c610c56) (w 0x36c0ed815f067a 0x10ea046c2c10b92 0x27619e898308c2 0x1e5c0b784590449)) (q (w 0x2bac4fa881d046a 0x243c01980490a92 0x30c24440a5802a 0x7dc0e584b9076a) (w 0x207411e832300d6 0x1e743be8549040e 0xe7c4f5876d1306 0x1a6426884db1486))) (q (q (w 0x25fc630862b0c36 0xcf44ae867903c2 0xb0406d88ab02be 0x25bc00a890f0b92) (w 0x225c4fa814c81e3 0x1e143ba8549040e 0x5448780f1100a 0x10d404840f192de)) (q (w 0x11440494091889e 0x3d404884dd00d2 0x3c3cb881d047e 0x1a641fc80d7132e) (w 0x1cbc4bf8c610c56 0x1df43c189831322 0xcc05288610092 0xcf416080f110fa))))) (q (q (q (q (w 0x122c4b78015121e 0x152440e403392ba 0x20141c6878502e6 0xb044bf871300ca) (w 0x1b3c2f98377067a 0x1082034c6930d56 0x21f465c8467008e 0x1c5446e834b09a2)) (q (w 0x23440ce83750066 0x3174005803b12a6 0x26435640918116 0x2443ff89870d62) (w 0x243c01588610976 0xcc349865700d2 0x4a41ba808b12a6 0x67400585f311a2))) (q (q (w 0x17cc009803b18ba 0x25ba009c6cf0016 0x300c21e4033817a 0xee33c8aa30c56) (w 0x1a642180251061 0x22e483802512a5 0xb84048c0130445 0x317404880130086)) (q (w 0x2461ef89388027 0x24e41b82c51271 0x13204cc00d1085 0x21f2026c03d019e) (w 0x35c06d823302da 0x1c7c02a80f6817b 0x18ac54887590176 0x261c39b82a701b2)))) (q (q (q (w 0x1e040d781b11306 0xe2c566877d0efe 0x59c3fb823f0cae 0x13443e40cf8cf6) (w 0x207405e80cf0676 0xdd44ae88d103ee 0x9e4019895309ce 0x25c410b800b0be6)) (q (w 0x190c033404d8026 0x27645ab8bd70c7e 0x152a033c4e706ea 0x306c3bf862b130e) (w 0xf8206cc2fd022e 0x2074226859b0b8e 0x1ac1f7853517ca 0x2e9421083bf043a))) (q (q (w 0xcc419d887d008e 0x218402482fd01b2 0x139c1ba819d009a 0x2c2f982790066) (w 0x35c10b89530cf6 0x136009897100ce 0x98465a804f012d 0xac1af844502b6)) (q (w 0x19c026890f0dfa 0x25c410b84e704f2 0x67400585f30942 0x24e2026c0130132) (w 0x4c026806783a6 0x1ae24d8dbe809b 0x31c1d1404d809a 0x31e132817501c6)))))) (q (q (q (q (q (w 0x36600082c5108d 0x2b52071c0130131 0x40c222880f0c7a 0x85c1ba802b07f6) (w 0x139c0ce85f30252 0x1bf4063402b8dfa 0x243c00a802a818f 0x3644b880e30582)) (q (w 0x134009800b0126 0x2c24e80e28017 0x5741c5400b98ba 0x2c41740138676) (w 0x317425088f8802b 0x752005c0150016 0x25bc18680dd036a 0x9ec0ce812b12d2))) (q (q (w 0xa0c2508c5d0016 0xacc69c80fe802b 0x210c04c802f007e 0xddc13d82e70256) (w 0x5a4015c00b008a 0x2104104830d0976 0x195c005820500be 0x9241704015802a)) (q (w 0x1844314015802a 0xfe2348dc5051a 0xfa026c4a10029 0x2c62e89690af2) (w 0x24e201fc04d033a 0x25a049c49d18ba 0x81409581e7019a 0xfc04940d98016)))) (q (q (q (w 0x202200ac015009a 0x9ec13f883118ba 0x5600a803f8016 0x211407f81a101b9) (w 0xb2c03f88471202 0xb9c00086510942 0xddc00a85f304f6 0x21a026c00b008a)) (q (w 0xac4579807f8042 0x25bc06e81b50342 0x9ec0ce812b009a 0xaa026c00b040a) (w 0x2c02f80d91baa 0xd0c5f582b28057 0x264438a80938662 0x38e0958a7b0fda))) (q (q (w 0x13c068842101a9 0x36400a85f3040a 0x38c4b8800b00be 0x12844a988610976) (w 0x13435586570056 0x2cc02f80d918ba 0x2c00a827b05ce 0x2c03982230017)) (q (w 0x1fc0aa400b98ba 0x4ac0da81a10562 0x2e005803e802b 0xae336867911f1) (w 0x118a01fc6551901 0x632026c741046e 0x6f4159809701a6 0x13e02f812b01da))))) (q (q (q (q (w 0x1ce1098149012d 0x73a03fc12b0125 0x402049c24f03b2 0xd8a059c0970346) (w 0x2ca068c05b036e 0x67c04b40b384da 0x34e02f81d90346 0x35602d81bf06c5)) (q (w 0xe206cc1b90709 0x64c1f44039819a 0x16c1e880d501a2 0x2c0a5825b0006) (w 0x68c118820c80b7 0x50c30a805b0c2e 0x96c0a5806308da 0x3ac01c80ee819b))) (q (q (w 0xada068c4970d72 0x208a06ac1b506ce 0xfe0058839007e 0x38e00584a11071) (w 0x11a40a580c11361 0x882060c00b0e0a 0x30418984e5001e 0x6a42dd400f80ee)) (q (w 0x15b406f8ce70b3e 0x1c1423483cf06e2 0x2c41c40778016 0x30941e485ee81d7) (w 0x6f466c81e5012e 0x2c65c846902da 0x38c4f1894681e3 0x8e2079c00b128a)))) (q (q (q (w 0x2207ac55d0c9e 0x4ec0f584cd1aaa 0x42081c7050996 0x23c0bc87050cba) (w 0x2143a8875d0482 0x85417382f905d6 0xddc09980131242 0x26443f387750f0a)) (q (w 0x210408188230fba 0x2114336864f0d0a 0x13a4060401181e6 0x5ac4208011104a) (w 0x1b3c34287dd1322 0x2114079864f0cda 0x3642cf81a48023 0x38143828469079e))) (q (q (w 0x211400885591082 0x25a008c8370016 0x48404281cd028e 0x3fc0d040138256) (w 0xb9c06e8901010b 0x4e022864f0026 0x17c00980771c09 0x2c0798841105e)) (q (w 0x4642288370022 0x135402b80f50e81 0x2fcc47a8ba70866 0x26443d78343106a) (w 0x1f9c3c28bc50fba 0x1a143ef89870336 0x3cc349866d0c9e 0x3d413481d68027))))))) (q (q (q (q (q (q (w 0x4c09b82a3054e 0x66c3d787e70eea 0xcf434987df130e 0x1a143ee899113ae) (w 0x15e33680f30c9e 0x3c201fcdd5007d 0x134402b88250296 0x210441b883313ae)) (q (w 0xfc3ee8991107a 0x193c34287df130e 0x15e008866d01e6 0x11402780131049) (w 0x261c01f8057105e 0x19b441986850fbe 0x20dc00880f30c9e 0xb9c4c44013907a))) (q (q (w 0x134403c83db1046 0x27245c4882f015e 0x2bc4577834302c2 0x33b4412880708f2) (w 0xf3c01380630842 0xc7c16f87b71992 0x19b400985591c0a 0x210441b80110d26)) (q (w 0x278c42140118016 0x942008c0111082 0x2c2009c4690296 0x171c009403f81ca) (w 0x20941a5818f17e6 0x358c3db405784de 0x15c2ac8e0518e6 0x1b3c12d826f007e)))) (q (q (q (w 0xa740c786ab0e22 0x12dc12f40578016 0x20da03bc64f0b4e 0x44418884100ae) (w 0x15c00f882e80af 0x4403480111062 0x27fa00fc4a10023 0x39c5b7817d0332)) (q (w 0x1b40e6809708f2 0x2c090812b00be 0x7c40da80dc80af 0x4ac036807100ae) (w 0x3e382800e80d3 0xc4c0d181310201 0x1b601c80bf012e 0xe403680e70031))) (q (q (w 0x37c1e781fa80db 0x1b2038c4690ada 0x542036c05f0d9e 0x1c440ba82650496) (w 0x52c007407984b6 0x23e00f8033001f 0x23c057c01b1271 0x3e4097408f803e)) (q (w 0x134454680e105ce 0x6044d8859b139e 0x1b3c0ef83f30992 0x52c23486930d56) (w 0x25432340b18016 0x3645e38c250846 0x37c1e7831f0f6e 0x2c0a5846900ea))))) (q (q (q (q (w 0x1ab42d381d68183 0x1ccc4c3899101b3 0x39632a86930e6a 0xed413587ad04b1) (w 0x14c02a8caf0e3e 0x52c14e88d100a2 0x9643b58ab280a7 0x3dc24280c50176)) (q (w 0x1d543a680e500a6 0x28469c82fb0eb2 0x234432a81f7103a 0xcf4234895d053a) (w 0x254c10f85170296 0x1fdc34980650182 0x20433c887d01b6 0x38407c8cca80a7))) (q (q (w 0x134427e850507b6 0x36c058805300ab 0x19e432a887d0102 0x52c2348075067a) (w 0x14e34980650182 0x14c050c4e901e1 0x362029c0650296 0x1e1a062c987100a)) (q (w 0x3665c481391916 0x13444a983ab00f5 0x26c420183c5079e 0x20741b285c519ce) (w 0x33401f8c730b8e 0x1b3c12d814b0026 0xa7446886790d56 0x218425d846912ba)))) (q (q (q (w 0x21f41a58711006a 0x36c070c00b0f36 0xd43cd80c310fa 0x3cc029890f0e22) (w 0xd60478011003e 0x12d42d4821b04ad 0x1bc26b83db097a 0x278c01a4053951a)) (q (w 0x2bcc00c8096806b 0x1b200cc05f0072 0xd447c806f80f2 0x3a42f840e7803e) (w 0x52c044827f0026 0x22638880710d9e 0x195425d8d51121e 0x39c430815901d3))) (q (q (w 0x4407988f910fa 0x278c01a808f003e 0x3c602788f881cf 0x3d625d807f1499) (w 0x114078886105fa 0x195447c81ab121e 0xd407389e30266 0xd6079808f003e)) (q (w 0x26444c3819b03ad 0x207403e877d0efe 0x254c058805503ee 0x1a4c23480c100ea) (w 0x44c491895d0caa 0xac06d87f70696 0x156407984b711f2 0x204047887d006a)))))) (q (q (q (q (q (w 0x2a203ec011003e 0x3ba054c9d7180e 0xf0c0ad81a30892 0x132073c00b04e2) (w 0x135407384031602 0x58c28580a909b6 0xfbc1f683d10792 0x36c02a87f700a2)) (q (w 0x312026c6930696 0x2ec559876d0eea 0x7dc40e804d01ee 0x254c05880e500aa) (w 0x1a4c23480c100ea 0x1fdc1a5892312ba 0xb9c015887d01b6 0x19540408bfb05f6))) (q (q (w 0x1f4079855911f2 0x4400f8035011e 0x7c03c890f00de 0x13601a85590142) (w 0xbf46a887f700a5 0x36c0ac86550d26 0x21ac03d40538696 0x100c20c84d1195e)) (q (w 0x30c25d881d0a12 0x31cc06683650b8a 0x257435586cf08d2 0x218443e81591246) (w 0xfc005825b0e22 0x36c2ac86cf04b6 0x14c48787110696 0x218443e802b11f2)))) (q (q (q (w 0x564074895d1246 0x27ca029c86110fa 0x135c1ed84bd096a 0x12417e833d17f6) (w 0x2184491895d0d26 0xbf407a88f90056 0x4cc137890f0092 0x44026886100a6)) (q (w 0x3cc0478655003e 0xd42ac87fb006a 0x25a2008c01f023e 0x4400f80358036) (w 0x7e01788428023 0xb2c160806d11f1 0x7c4048079003e 0xddc017401f80f2))) (q (q (w 0x3c422404d9086 0x1b4c4c98a76801f 0x52c30b85c70b36 0xd2c6ea84690026) (w 0x2ac412871104b6 0x3e417800f0d26 0x1c4412d827f0739 0x19b400780ab0382)) (q (w 0x382007c01f1086 0x243c0a0896f0186 0x7c47c82c101b6 0x840e7401390fa) (w 0x68457981a30172 0x15c06e8247036a 0x14e0958033027a 0x254c0a3840306b5))))) (q (q (q (q (w 0x7d407d8071017e 0x3f408e811b046a 0x1d0c51189910712 0x1ac43fc87ed0f0a) (w 0x196c06182fd0976 0x248c4ae890f0686 0x1a4c02f886102b2 0x21f4009808900a6)) (q (w 0x3cc00f800f0942 0x1284017400f8022 0x1a1a009c01104de 0x1fb433a85171446) (w 0x6b40cc8a7b12a6 0x218432a84bb05fa 0x3b40278053056a 0x243c16088f90256))) (q (q (w 0x13a413780131086 0x3e00880f3001e 0x278c0078b471271 0x1c4412d8262801f) (w 0x15640558e0508d2 0x98c67f40138016 0x954044871104b6 0x4c16682c508d2)) (q (w 0x156400880f30aba 0x1b2009c00b001e 0x243c16088f9009e 0x4d405a401f80f2) (w 0x7a4117810f073a 0xf3c4be848f0052 0x171467389b107ee 0x31cc083847906ca)))) (q (q (q (w 0x2a6c234805b017e 0x96c3678711007e 0xb0448781410016 0xbe00f855911f2) (w 0x51c4a9840303ad 0x7d407d80bf00e2 0xe2408e811b046a 0x1fb43c287431322)) (q (w 0x30c25d8a7b0ff2 0x248c48782fd0686 0x195402f886102b2 0x21f4017808900a6) (w 0x42c139401f803e 0x23e402f80ed01aa 0x13a4137890f0582 0x3cc0098843003e))) (q (q (w 0x4e4f1800f0022 0x4c4f186831271 0x1d3a007c011001e 0x3c0088841059a) (w 0x126c007c00f006a 0x127400740119086 0x3c24e80108027 0xb34025400f93c6)) (q (w 0x4c00788408023 0x8c1bd81b2801f 0x158432786851842 0x210c417800307a2) (w 0x2cc21088371072 0x4ec015800f0be6 0x208c00588450426 0x157c0118d4a8007)))))))) (q (q (q (q (w 0x2c007892f128e 0x351401188368027 0x4c421800f0ab6 0x41403183ec8027) (w 0xf3c664837b100e 0x20ec2b0864f123a 0x3c07588371086 0x4c417401f8686)) (q (w 0xc0ae802b003e 0x9c41d4003904a 0x210c2b08d450046 0xac00788371072) (w 0xe417800b0006 0x174417682fb0489 0x165c14c87df0da2 0x193c2ce85611a96))) (q (q (w 0x3c41c883d1086 0xc349802b1066 0x346404240038016 0x11402b82e701ba) (w 0x19b434287e70f0a 0x20e4421864f0ac2 0x2c001800f106e 0x17442e78b1e8027)) (q (w 0x97c2cb82990966 0x193c2ce856100ee 0x4c42288391086 0x3c001829d10ba) (w 0x13400d800b1066 0x4b41c084468007 0x6c0014013801e 0x122200fc4a10007)))) (q (q (q (w 0x2ec1da84db022a 0xb443ce83e7006e 0x1ffc5c2822d0e92 0x8f40ed88ab100a) (w 0x36c133808d08d6 0x20440e89f5040e 0xc052854910fa 0x145c32d803312ba)) (q (w 0x172401d81af128e 0x8e005800f067a 0x1df44c881190139 0x8e19e800f0046) (w 0x27d42688dd70a91 0x3084017c0db01b2 0x9c1bd866110fa 0x8c4a983cf1992))) (q (q (w 0x23e44688003001e 0xfb2011c00b003e 0x414330887d005e 0x254c1e78cc9004e) (w 0x3c01185590ab6 0x7c47c89470006 0x5cc1c640238016 0x17cc355871300ca)) (q (w 0x20743678377001e 0xa02017c00f0a92 0x27445488b650f4a 0x1df43bf8991130e) (w 0x3c2ce86550d26 0x257447c833d005e 0xac011801f128e 0x8e005800311a2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089081),(1,69824760258584),(3,1148557009375387838),(4,14631420108),(5,229),(6,8456708120),(7,1040496),(8,1116992767508553753),(9,38388006922709195003772985),(10,72543482128110392221925525),(12,5152346122573857014555178165108856),(13,249),(15,69827109240897),(17,74961333735783660880666680),(18,2040001),(19,15503909023),(20,72846340956973885466001572),(21,136351656697975),(22,14430126287),(24,7268863929742976516230),(25,16912449656),(27,3991987216445864941503620972782266136431878188),(28,10537312390),(30,1080982118740500612),(32,140200686117036),(33,136353804124185),(34,12281454625),(35,122060220391571),(36,1116978477548445729),(39,118209782210717),(43,139102650859703),(44,140203907580119),(46,9731907717),(47,14429905031),(48,1122437),(49,1187977),(51,136353804173398),(52,1139528915506659358),(53,2031703),(57,139100503122054),(63,74961333740287262789738559),(65,72544072541014339292790897),(67,7047507517102942773384),(69,126451891093568),(72,117655798071382),(73,106114483273864),(74,12685000861),(75,9798992004),(76,16644030488),(81,16174842001),(86,1153061709319905485),(87,14362280022),(89,1080967275199217798),(91,9408924972658369994928),(92,134152365310100),(94,631424381369167130018378358807),(97,136349911810069),(99,17114341533),(100,8322023448),(101,132506721820808),(103,1393950400152372406298511793279622837090566161),(104,604181842487245953856395534493),(105,118210453495973),(108,69823657405487547927306372),(110,16980091054),(111,127558852731013),(113,991332),(126,5760818392849094546946794960715807),(128,12617810068),(132,136347764326464),(134,1044931882184392837),(136,160531650748420),(144,2072821),(145,140203907539101),(146,12885737536),(147,1148557009375387807),(149,1499315),(158,16442687608),(159,1153061708514517185),(160,139104865493112),(165,1974505),(169,8855464082210779242601),(170,1080982120351064196),(184,117660697165910),(187,140200686051478),(189,104465887019183),(191,1148557009375576279),(193,9335151503865624060082),(195,122059549286545),(196,140203236270263),(199,12953026584),(200,12617588869),(202,74962403673992324487102584),(204,15503646887),(208,12282355862),(209,1351813),(213,9150553440590747844638),(218,12282355879),(221,106115154411686),(222,118208171581587),(225,15503909000),(226,125352782274660),(227,1148550410560528556),(228,1035927981531652230),(230,134153036513413),(231,96768164659336),(236,1417381),(238,140202162446495),(240,1720444884026351671),(247,15235252372),(255,140200014872726),(256,12282282134),(257,77380661434346623454306462),(259,11806208971389683359769),(260,81922609086488),(261,32038895677780574146494492),(263,1148538315932426397),(267,17114652887),(268,108203214755541699262930991),(271,38387896246749454301323311),(275,140200686051463),(276,140754602877088),(278,38387674912839417496821815),(280,131402243891334),(289,8191336271656663646365),(297,16174686381),(301,16174817457),(302,16174686353),(306,12953559197),(307,96718751334932021088870425),(315,16845865108),(316,9408979020254428192950),(318,68625756314934713543938613200231874610),(319,12953559223),(332,314474553374984089761181302840),(340,108203214755541699263078479),(348,7646782895130054720405976321114141),(359,14093884494345342001211),(364,9445881516149850865823),(388,118210855846020),(396,105565331071033),(398,1711436585126035507),(412,13134644792563942072388),(430,2535603293493525574025291447631910),(438,1148536116372431007),(445,1908967),(460,127557980176580),(461,869299192425062449),(466,36574359983910066288353336),(489,130857454854279),(497,12214804534),(509,1153060057502048412),(527,140202162528415),(528,1196169),(545,981902929958592655),(573,9445881516148374601911),(620,107598678099293235598630948),(624,9445881518350552318167),(641,17047683198),(653,15436906723),(669,2535568626940816239306471794769940),(702,1711436585126035516),(715,21104030033901641661387213545088237624),(719,1044960472708284614),(720,7464808182514804135206361469042733),(791,8412535019270901800985),(843,1022576255735541137062188507191),(852,2039932),(906,14093884498193834369086),(910,1751958533056086060),(923,3449113),(929,3547421),(962,3547457),(983,3416421),(984,3449189),(991,3481959),(995,76775645027646455489872070),(996,12885893184),(1000,3481969),(1016,38388006967746293204910118),(1031,131956026753228),(1070,7181353014),(1089,96767560523909),(1094,13208413752811003355174),(1096,38388007003780587916345400),(1128,1491011),(1134,14093884498193834369118),(1184,140202162176147),(1205,115154464471884667940544548),(1217,3383607),(1219,3416445),(1224,3383679),(1228,84627205701971148200394760),(1229,38388006967746293205008432),(1234,2072825),(1239,96718234826099057001496593),(1255,138554371768461),(1258,122060220391559),(1274,136348636741648),(1289,314474553190503135476223541328),(1297,3383655),(1303,633901471333153050184327495877),(1313,93696104744499372198453273),(1350,2535603292888877994092713793224736),(1353,9445881516150320652447),(1359,106113676853272),(1366,309520072839492420532810653728),(1399,118210788761747),(1400,118210789040275),(1401,9150553435095270719608),(1416,1148557009375387855),(1443,14362288214),(1451,140202162667670),(1458,14020097521898996146268),(1463,118209782268051),(1488,14020097521898996146236),(1493,15436030054),(1498,122060555919505),(1535,8191322758107861598354),(1556,122059549311133),(1559,8412652158497523302532),(1619,279808000370424893023302664236),(1622,77380661420845722727334094),(1636,15503941847),(1646,108203030288100962167349295),(1683,112713230516357),(1700,314474553079768622890031177759),(1754,7748791630851748451635522859499567),(1759,16643981399),(1770,85770296336408),(1777,111225344864161882050142255),(1784,5192928283521582371481575832928444),(1785,2072663),(1815,134705074331846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x15c03482e704cd 0x7c01980230006 0x68c0288086805f 0xac406b8af31332) (w 0x37443081b50342 0x4ac02f805700e6 0xcc01787810e6e 0xbe0118003003e)) (q (w 0x13c00c80050165 0x2a3417382fd10c2 0x17cc367805f00fe 0x1954349804506ee) (w 0x2c00789470b3a 0x6c011802f003e 0x6c00f8938800b 0x5405c4005800a))) (q (q (w 0x3740d08af30346 0x2694008812b00ae 0x4f4019800f0be6 0x1416680af059a) (w 0x2cc43040158006 0x73a00cc2e705fa 0x26bc11a881d00ba 0x2e843fc87850712)) (q (w 0x2dbc57981a30032 0x4c4a981990402 0x1fc4a3804500be 0xb3400785f30022) (w 0xdf44cd40198016 0x6200fc00f0026 0xde400f40198036 0x6449780910026)))) (q (q (q (w 0xc00282cd002a 0x128406440038016 0x1d2c08840058006 0x1408440138e3a) (w 0x172444640058006 0x1aa40024015801e 0x349c016880e800b 0x20c0e681910c72)) (q (w 0x17cc66483cf15e2 0x9f200cc12b001e 0x542cb88f30542 0x288c071859d0a2e) (w 0x22442af86850fba 0x234400786930b92 0x7e002864d0cda 0x2ca011c0030f91))) (q (q (w 0xc2016c265037a 0xf3c1cc83d30412 0x5d4411837b1992 0x165c15c85c71046) (w 0xa64173883d1076 0x19b42b086850b3a 0x1f1a017c00f0c9a 0x36457784e503de)) (q (w 0xf3c0e180df0842 0x17cc367837b004e 0x12840174031801e 0x8c07188d1005f) (w 0x241200fc005003e 0xd60058947004a 0xc01dc01b121d 0x16840f08036807f))))) (q (q (q (q (w 0x21f44ea802c806f 0x1c5446e834b09a2 0xb6012800f0be6 0x2e8423f822d0415) (w 0x261c3e883390b42 0xb43ff88030f5e 0x257432a84bb10c2 0x156c10f85170b92)) (q (w 0x94349800f006a 0x1f441548036805b 0x1fd451189910f62 0x2d9450987ed0fe6) (w 0x944ae8655005a 0xd42ad85170b92 0x3522016c00f0006 0x36443084d10976))) (q (q (w 0xc406f887d04ca 0x3c1bd80270386 0x22c01288f9006a 0x9401588f9005a) (w 0xc00f802b807e 0xbc092401f800a 0x3c336859d074a 0x15841d285970b92)) (q (w 0xc33680e30b3a 0xa7442e800f000a 0x1684009402d803e 0x156c1a382190772) (w 0x136433a85c90a2e 0x1f444a987150672 0x6451189910f62 0x2d943f687f30fea)))) (q (q (q (w 0x40401c88610976 0x940d580d304fe 0xa7442e805f0076 0xc01a859d0caa) (w 0x7c0168019801e 0x5c45a38005800a 0x1600180051206 0x1200ec01d0025)) (q (w 0x68c043401f8632 0x2dbc15881550842 0x15c06e81b50342 0x3c2f9801f0256) (w 0x63a00fc0031222 0x55200fc01f0942 0x6ec10080930042 0xcc4d281088043))) (q (q (w 0x20e200fc003003e 0xe6a012c00b0c5e 0xd2c1ae87f1153e 0x17243498331053e) (w 0x120419c402d801e 0x1ffc4c38b650f5e 0x8c162802d0e2a 0x3c00f80050cda)) (q (w 0xb6002802507c6 0x375406c84d11a91 0x70c412826501be 0x3c013803106f6) (w 0x8c162883b003e 0xf8c0028025005a 0x36d4167801c800b 0x1f2c401833909b2)))))) (q (q (q (q (q (w 0x288c3df81f30f5e 0xd7400a87f10f76 0x193433686930b92 0x38c5d5800f0b3a) (w 0x40401081ad0332 0x34c13f815310ba 0x17cc0118005053a 0x16005800f003e)) (q (w 0x7c00280190055 0x5c45a380058006 0xe00180051206 0x36fc00140058936) (w 0x30ba001c01b000a 0x251a002c00b1852 0x3e001800b038a 0x60a006c0030019))) (q (q (w 0x2b437080090406 0x5fc00386ed1622 0xc04c40078242 0x9e200cc4a1002b) (w 0x14f428d8377000e 0xc49c896f12e2 0x49c13c40078016 0x25bc4b8853d000e)) (q (w 0x37cc00180191272 0x110a003c01912de 0x2ed404f80050986 0x220c0b9846b030e) (w 0x33c11a881d13ea 0x2574468833b040e 0x23e405e84e70022 0x25c40918969002a)))) (q (q (q (w 0xc00380191272 0xdb404a80d0800b 0x90c00481a31c5e 0x5b4107803d1852) (w 0xc72004c4e70246 0x261c5da8a430962 0x1df43bf881d1306 0x21f419d8005019e)) (q (w 0x2f44b4859d0012 0x2574468812309ce 0x23e433d893912e2 0x1c00a80110032) (w 0x26a002c003001e 0x28bc30b8231139e 0x5e403180a304ba 0x2600584690296))) (q (q (w 0xc2412981c90219 0x2402382d91526 0x1642cf822907a2 0x139c0a586f908d2) (w 0x4c26c40098016 0x288c3d8869719ba 0xee423e87ed0fe6 0x1674556853b0afa)) (q (w 0x12ec00489690ab6 0x218402480c305fa 0x145c29e8377000a 0x3c00386550d56) (w 0x25c44ae80150022 0x6447c867b1272 0x210c24d80058006 0x5ea002c005093a))))) (q (q (q (q (w 0x32003c12b06d2 0x37402b40098942 0x68c57981fe801b 0x3e001897103b2) (w 0x4601c80950201 0x17c5798941012d 0x14004897100ce 0x329c6f140158006)) (q (w 0x149c07d81f90026 0x1f4407e811b023a 0x1fd41db87430f62 0x15f429d87f90fe6) (w 0x1144b4855b0b3a 0x196c28b892312ba 0x30c0ee887d128e 0x4443084bb05fa))) (q (q (w 0x344b7805f001e 0x244b8800700ce 0xc00a8017000a 0x32c0e340078016) (w 0x25c403380610296 0x1c00a8009000a 0x25c2002c06b0006 0x24e40028953042e)) (q (w 0x6c03580030012 0xe0018502800b 0xa41ce81d90081 0x96c0a58469016e) (w 0x448786fd027e 0x1ad2003c003000a 0x2e4173818b12d6 0x2d5c5ff80a704ee)))) (q (q (w 0x254c31f86410d22 0xfec10b84e1195a 0x1bf432d84e7083e 0x31c43084bb0282) (w 0x1c4b4859d121e 0xc0008109128e 0x210c021800b000a 0x11ea003c0030002)) (q (w 0x13ac37340098df6 0x18d400486fd1be2 0xd640c4827f032a 0x243c0038177044e) (w 0x6c00280030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h42 h44 h64 h76 h92 h100 h106 h112 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2886⟩,⟨⟨Z334,Z3980,Z334,Z334⟩,Z1299,(R u44 (R u42 Z2128 42) 44),(R u44 Z3062 44)⟩,⟨⟨Z645,Z4066,Z645,Z645⟩,Z1519,(R u112 Z2469 112),(R u112 Z3302 112)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1617,(R u100 Z2689 100),Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3917,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,Z1352,(R u44 (R u42 Z2239 42) 44),(R u121 Z3138 121)⟩,⟨⟨Z700,Z4096,Z700,Z700⟩,Z1543,Z2557,Z3327⟩,⟨Z926,(R Z1657 u92 92),Z2766,Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3936 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1205 u20 20),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨⟨Z471,(R Z4028 u20 20),Z471,Z471⟩,Z1400,(R u112 Z2358 112),Z3204⟩,⟨⟨Z749,Z4142,Z749,Z749⟩,Z1562,Z2616,Z3456⟩,⟨Z980,Z1757,Z2802,Z3792⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3958,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1235,(R u100 Z2049 100),(R u121 Z2973 121)⟩,⟨⟨Z534,Z4047,Z534,Z534⟩,(R u85 Z1487 85),(R u112 Z2411 112),Z3257⟩,⟨⟨Z785,Z4158,Z785,Z785⟩,Z1591,Z2658,Z3564⟩,⟨(R u85 Z1061 85),(R u100 Z1851 100),Z2841,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2900⟩,⟨⟨(R Z348 u69 69),Z3984,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1312,(R u42 Z2142 42),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨Z651,Z4073,Z651,Z651⟩,Z1527,(R u112 (R Z2482 u108 108) 112),(R u112 Z3306 112)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1630 u64 64),(R u100 Z2693 100),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3921 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),Z4013,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1365,(R u101 Z2310 101),Z3155⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,Z1547,Z2565,Z3339⟩,⟨Z932,(R u37 (R u1 Z1677 1) 37),Z2771,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u101 Z2000 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u42 Z478 42),(R Z4032 u20 20),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1407,(R u112 Z2370 112),Z3208⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,Z1571,Z2626,Z3467⟩,⟨Z988,(R u100 Z1796 100),Z2811,Z3825⟩⟩,⟨⟨⟨Z262,(R Z3963 u20 20),Z262,Z262⟩,(R u57 Z1248 57),(R u112 (R u100 Z2054 100) 112),(R u121 Z2979 121)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,Z1501,(R u112 Z2415 112),(R Z3262 u123 123)⟩,⟨⟨Z805,Z4162,Z805,Z805⟩,Z1597,Z2677,Z3570⟩,⟨(R u85 Z1066 85),(R u100 Z1867 100),Z2852,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u101 Z1932 101),Z2908⟩,⟨⟨Z378,Z3991,Z378,Z378⟩,(R Z1335 u92 92),(R (R Z2217 u108 108) u123 123),Z3105⟩,⟨⟨(R Z670 u69 69),Z4077,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1533,(R u112 (R Z2486 u108 108) 112),(R u112 Z3310 112)⟩,⟨(R Z904 u20 20),Z1635,(R u37 (R u21 Z2720 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3925 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z446 65),(R Z4017 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1389 u92 92) u123 123),Z2329,(R Z3181 u64 64)⟩,⟨⟨Z723,Z4126,Z723,Z723⟩,Z1553,Z2588,Z3427⟩,⟨Z956,(R u101 (R u65 Z1703 65) 101),Z2792,Z3778⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1220,Z2027,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4036,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u21 Z1452 21),Z2382,(R Z3232 u64 64)⟩,⟨⟨Z773,Z4150,Z773,Z773⟩,Z1582,(R Z2642 u123 123),Z3517⟩,⟨(R Z1037 u92 92),(R u100 Z1800 100),Z2815,Z3829⟩⟩,⟨⟨⟨Z287,Z3968,Z287,Z287⟩,(R u121 Z1271 121),Z2064,(R u57 Z3002 57)⟩,⟨⟨(R Z559 u76 76),Z4058,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1510,Z2420,Z3294⟩,⟨⟨(R u112 Z813 112),Z4166,(R u112 Z813 112),(R u112 Z813 112)⟩,Z1601,(R u100 Z2681 100),Z3577⟩,⟨(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),Z2858,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3911,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u57 Z2914 57)⟩,⟨⟨Z401,Z4002,Z401,Z401⟩,Z1339,(R Z2222 u123 123),(R u57 Z3117 57)⟩,⟨⟨Z687,Z4089,Z687,Z687⟩,Z1539,(R u121 Z2516 121),Z3321⟩,⟨Z922,Z1646,(R u101 (R u85 Z2746 85) 101),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3932 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1191,(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨⟨Z462,(R Z4021 u20 20),Z462,Z462⟩,(R Z1393 u123 123),(R u42 Z2347 42),Z3192⟩,⟨⟨Z736,Z4130,Z736,Z736⟩,Z1558,Z2592,Z3437⟩,⟨Z969,(R u42 Z1732 42),Z2796,Z3784⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3953,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1225,(R u100 Z2044 100),(R u57 Z2953 57)⟩,⟨⟨Z515,Z4043,Z515,Z515⟩,(R u85 Z1478 85),Z2401,(R Z3236 u64 64)⟩,⟨⟨Z778,Z4154,Z778,Z778⟩,Z1586,Z2647,Z3524⟩,⟨(R Z1041 u92 92),Z1811,Z2837,Z3835⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3975,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1288,(R u121 Z2106 121),(R u57 Z3012 57)⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,Z1514,Z2427,(R u112 Z3298 112)⟩,⟨(R Z824 u76 76),Z1607,(R u100 Z2685 100),Z3598⟩,⟨(R u21 Z1082 21),(R u101 Z1894 101),(R Z2881 u64 64),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z1905,Z2887⟩,⟨⟨Z335,(R Z3981 u20 20),Z335,Z335⟩,Z1309,(R u44 (R u42 Z2130 42) 44),(R u44 Z3072 44)⟩,⟨⟨Z647,Z4069,Z647,Z647⟩,Z1520,(R u112 Z2470 112),Z3303⟩,⟨(R u85 (R u65 Z862 65) 85),Z1627,(R u100 Z2690 100),Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3918 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),Z1957,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z408 1),Z4010,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1362,Z2276,(R u121 Z3143 121)⟩,⟨⟨Z710,Z4097,Z710,Z710⟩,Z1544,Z2560,Z3328⟩,⟨Z927,(R Z1658 u92 92),Z2767,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3937 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨(R u42 Z472 42),(R Z4029 u20 20),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1401,(R u112 Z2359 112),Z3205⟩,⟨⟨Z751,Z4143,Z751,Z751⟩,Z1563,Z2618,Z3458⟩,⟨Z982,(R Z1763 u106 106),Z2803,Z3816⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3959,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1239 57),(R u100 Z2050 100),(R u121 Z2974 121)⟩,⟨⟨Z550,Z4048,Z550,Z550⟩,(R u85 Z1488 85),(R u112 Z2412 112),(R Z3258 u123 123)⟩,⟨⟨Z789,Z4159,Z789,Z789⟩,Z1592,Z2674,Z3566⟩,⟨(R u85 Z1062 85),(R u100 Z1854 100),Z2842,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2901⟩,⟨⟨(R Z349 u69 69),Z3986,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1313,Z2170,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R Z665 u69 69),Z4074,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1529,(R u112 (R Z2483 u108 108) 112),(R u112 Z3307 112)⟩,⟨Z883,(R Z1631 u64 64),Z2695,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3922 u20 20) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z440 65),Z4014,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1366,(R u101 Z2311 101),Z3158⟩,⟨⟨Z720,Z4101,Z720,Z720⟩,Z1549,Z2566,Z3341⟩,⟨Z934,(R u37 (R u1 Z1678 1) 37),Z2776,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1217,Z2009,Z2946⟩,⟨⟨(R u42 Z479 42),(R Z4033 u20 20),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1410,(R u112 Z2371 112),Z3209⟩,⟨⟨Z767,Z4147,Z767,Z767⟩,Z1572,Z2627,Z3488⟩,⟨Z1018,(R u100 Z1797 100),Z2812,Z3826⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1251 57),(R u112 (R u100 Z2055 100) 112),(R u121 Z2981 121)⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,Z1503,(R u112 Z2416 112),(R Z3263 u123 123)⟩,⟨⟨Z806,Z4163,Z806,Z806⟩,Z1598,Z2678,Z3572⟩,⟨(R u85 Z1069 85),(R (R u100 Z1868 100) u108 108),Z2853,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z2909⟩,⟨⟨Z379,Z3992,Z379,Z379⟩,(R Z1336 u92 92),(R (R Z2219 u108 108) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z671,Z4078,Z671,Z671⟩,Z1536,(R u112 (R Z2487 u108 108) 112),Z3312⟩,⟨(R Z906 u20 20),Z1636,(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩,⟨⟨⟨Z87,(R Z3926 u76 76),Z87,Z87⟩,Z1180,(R u37 Z1972 37),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z447 65),(R Z4018 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1390 u92 92) u123 123),(R u42 Z2335 42),(R Z3182 u64 64)⟩,⟨⟨Z724,Z4127,Z724,Z724⟩,Z1554,Z2589,Z3432⟩,⟨(R Z957 u20 20),(R u101 (R u65 Z1704 65) 101),Z2793,Z3780⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,Z1221,(R (R Z2033 u36 36) u48 48),(R u57 Z2950 57)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4037,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u21 Z1461 21),Z2394,(R Z3233 u64 64)⟩,⟨⟨Z774,Z4151,Z774,Z774⟩,Z1583,(R Z2644 u123 123),Z3519⟩,⟨Z1038,(R u100 Z1801 100),Z2823,Z3830⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,(R u121 Z1274 121),(R u57 (R u42 Z2067 42) 57),(R u57 Z3003 57)⟩,⟨⟨(R Z560 u76 76),Z4059,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1511,Z2421,Z3295⟩,⟨⟨(R u112 Z818 112),Z4167,(R u112 Z818 112),(R u112 Z818 112)⟩,Z1603,Z2682,Z3578⟩,⟨(R u21 Z1078 21),(R u101 Z1889 101),Z2859,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3914,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u57 Z2915 57)⟩,⟨⟨Z402,Z4004,Z402,Z402⟩,(R Z1340 u92 92),(R u44 (R u42 Z2226 42) 44),(R u57 Z3118 57)⟩,⟨⟨Z694,Z4090,Z694,Z694⟩,Z1540,Z2537,Z3322⟩,⟨Z923,(R Z1653 u92 92),Z2753,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3933 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨⟨(R u42 Z463 42),(R Z4024 u20 20),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1395,(R u42 Z2348 42),Z3193⟩,⟨⟨Z737,Z4131,Z737,Z737⟩,Z1559,Z2593,Z3439⟩,⟨Z970,(R u100 Z1750 100),Z2797,Z3786⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3954,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1226,(R u112 Z2045 112),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z518,Z4044,Z518,Z518⟩,(R u85 Z1481 85),Z2402,Z3246⟩,⟨⟨Z779,Z4155,Z779,Z779⟩,Z1587,Z2648,Z3525⟩,⟨(R u21 Z1044 21),Z1817,Z2838,Z3854⟩⟩,⟨⟨⟨Z308,Z3977,Z308,Z308⟩,Z1289,(R u121 Z2109 121),(R u57 Z3014 57)⟩,⟨⟨Z621,Z4063,Z621,Z621⟩,Z1515,Z2428,Z3299⟩,⟨(R u21 (R u1 Z836 1) 21),Z1608,Z2686,Z3602⟩,⟨(R u21 Z1083 21),(R u101 Z1895 101),(R Z2883 u64 64),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u37 Z1906 37),Z2888⟩,⟨⟨Z336,(R Z3982 u20 20),Z336,Z336⟩,Z1310,(R u44 (R u42 Z2132 42) 44),(R Z3074 u64 64)⟩,⟨⟨Z648,Z4071,Z648,Z648⟩,Z1521,(R u112 Z2471 112),(R u112 Z3304 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1628 u64 64),Z2691,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3919 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z1958,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z417 1),Z4011,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1363,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z715,Z4098,Z715,Z715⟩,Z1545,Z2562,Z3331⟩,⟨Z928,(R u37 (R u1 Z1666 1) 37),Z2768,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3938 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨(R u42 Z474 42),(R Z4030 u20 20),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1404,Z2365,Z3206⟩,⟨⟨Z756,Z4144,Z756,Z756⟩,Z1566,Z2619,Z3463⟩,⟨Z983,Z1765,Z2804,Z3820⟩⟩,⟨⟨⟨Z247,Z3960,Z247,Z247⟩,(R u57 Z1242 57),(R u112 Z2051 112),(R u121 Z2976 121)⟩,⟨⟨Z551,Z4049,Z551,Z551⟩,Z1496,(R u112 Z2413 112),(R Z3259 u123 123)⟩,⟨⟨Z791,Z4160,Z791,Z791⟩,Z1595,Z2675,Z3568⟩,⟨(R u85 Z1064 85),(R (R u100 Z1865 100) u108 108),Z2849,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3900 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u37 Z1912 37),Z2906⟩,⟨⟨(R Z352 u69 69),Z3987,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1314,Z2207,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R Z666 u69 69),Z4075,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1530,(R u112 (R Z2484 u108 108) 112),Z3308⟩,⟨Z901,(R Z1632 u64 64),(R u37 (R u21 Z2710 21) 37),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3923 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1379,(R u101 Z2316 101),(R Z3179 u64 64)⟩,⟨⟨Z721,Z4102,Z721,Z721⟩,Z1551,Z2567,Z3378⟩,⟨Z936,(R u101 (R u65 Z1692 65) 101),Z2790,Z3775⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3943 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,Z2011,(R u57 Z2947 57)⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,Z1413,Z2375,Z3210⟩,⟨⟨Z768,Z4148,Z768,Z768⟩,Z1573,Z2630,Z3491⟩,⟨Z1034,(R u100 Z1798 100),Z2813,Z3827⟩⟩,⟨⟨⟨Z284,Z3966,Z284,Z284⟩,(R u121 Z1265 121),(R u100 Z2056 100),(R u57 Z3000 57)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,Z1504,(R u112 Z2417 112),Z3292⟩,⟨⟨(R u112 Z807 112),Z4164,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1599,(R u100 Z2679 100),Z3574⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u100 Z1869 100) u108 108),Z2855,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z2910⟩,⟨⟨Z392,Z3998,Z392,Z392⟩,(R Z1337 u92 92),(R (R Z2220 u108 108) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z681,Z4084,Z681,Z681⟩,Z1537,Z2488,Z3317⟩,⟨Z920,Z1640,(R u101 (R u85 Z2742 85) 101),Z3666⟩⟩,⟨⟨⟨Z88,(R Z3927 u76 76),Z88,Z88⟩,Z1182,(R u37 Z1973 37),(R u121 Z2931 121)⟩,⟨⟨Z455,(R Z4019 u20 20),Z455,Z455⟩,(R (R Z1391 u92 92) u123 123),Z2339,Z3183⟩,⟨⟨Z728,Z4128,Z728,Z728⟩,Z1556,Z2590,Z3433⟩,⟨Z967,Z1712,Z2794,Z3782⟩⟩,⟨⟨⟨Z152,Z3948,Z152,Z152⟩,Z1222,(R u112 (R u100 Z2042 100) 112),(R u57 Z2951 57)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4040,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1470,Z2398,(R Z3234 u64 64)⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,Z1584,(R Z2645 u123 123),Z3521⟩,⟨(R Z1039 u92 92),Z1808,Z2824,Z3832⟩⟩,⟨⟨⟨Z293,Z3973,Z293,Z293⟩,(R u121 Z1277 121),(R u57 (R u42 Z2074 42) 57),(R u57 Z3010 57)⟩,⟨⟨(R u44 Z574 44),Z4060,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1512,Z2425,(R u112 Z3296 112)⟩,⟨(R u112 Z819 112),Z1605,(R u100 Z2683 100),Z3579⟩,⟨(R u21 Z1079 21),(R u101 Z1890 101),Z2863,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1939 101),(R u57 Z2917 57)⟩,⟨⟨Z403,Z4007,Z403,Z403⟩,Z1341,(R u44 (R u42 Z2227 42) 44),(R u121 Z3132 121)⟩,⟨⟨Z697,Z4093,Z697,Z697⟩,Z1541,Z2541,Z3323⟩,⟨Z924,(R Z1654 u92 92),Z2764,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3934 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨⟨Z465,(R Z4026 u20 20),Z465,Z465⟩,Z1397,Z2349,Z3200⟩,⟨⟨Z747,Z4132,Z747,Z747⟩,Z1560,Z2594,Z3447⟩,⟨Z971,(R u100 Z1751 100),Z2798,Z3787⟩⟩,⟨⟨⟨Z179,Z3955,Z179,Z179⟩,Z1227,(R u112 Z2046 112),(R u57 Z2955 57)⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,(R u85 Z1482 85),(R Z2404 u48 48),Z3247⟩,⟨⟨Z780,Z4156,Z780,Z780⟩,Z1588,Z2649,Z3546⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z1845 100),Z2839,Z3858⟩⟩,⟨⟨⟨Z309,Z3978,Z309,Z309⟩,Z1290,(R u44 (R u42 Z2119 42) 44),(R u57 Z3015 57)⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,Z1516,(R u112 Z2464 112),(R u112 Z3300 112)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1611,(R u100 Z2687 100),Z3614⟩,⟨(R u21 Z1085 21),(R u101 Z1896 101),(R Z2884 u64 64),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3895 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u37 Z1907 37),Z2889⟩,⟨⟨(R Z347 u69 69),Z3983,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1311,(R u42 Z2135 42),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z650,Z4072,Z650,Z650⟩,Z1525,(R u112 Z2475 112),Z3305⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1629 u64 64),(R u100 Z2692 100),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3920 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1364,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨Z717,Z4099,Z717,Z717⟩,Z1546,Z2563,Z3337⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),Z2770,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3939 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨⟨(R u42 Z475 42),(R Z4031 u20 20),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1406,(R u112 Z2369 112),Z3207⟩,⟨⟨Z761,Z4145,Z761,Z761⟩,Z1569,Z2623,Z3465⟩,⟨Z985,(R Z1787 u36 36),Z2806,Z3823⟩⟩,⟨⟨⟨Z261,Z3962,Z261,Z261⟩,(R u57 Z1245 57),(R u112 Z2052 112),(R u121 Z2977 121)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1500,(R u112 Z2414 112),(R Z3260 u123 123)⟩,⟨⟨Z794,Z4161,Z794,Z794⟩,Z1596,(R u100 Z2676 100),Z3569⟩,⟨(R u85 Z1065 85),(R (R u100 Z1866 100) u108 108),Z2850,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u37 Z1913 37),Z2907⟩,⟨⟨Z353,Z3988,Z353,Z353⟩,Z1331,Z2214,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R Z668 u69 69),Z4076,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1532,(R u112 Z2485 112),(R u112 Z3309 112)⟩,⟨Z903,Z1634,(R u37 (R u21 Z2716 21) 37),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3924 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),Z4016,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1384,Z2325,(R Z3180 u64 64)⟩,⟨⟨Z722,Z4125,Z722,Z722⟩,Z1552,Z2579,Z3395⟩,⟨Z954,(R u101 (R u65 Z1698 65) 101),Z2791,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1219,Z2021,(R u57 Z2948 57)⟩,⟨⟨Z502,Z4035,Z502,Z502⟩,(R u21 Z1449 21),(R Z2380 u106 106),Z3211⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,Z1580,(R Z2641 u123 123),Z3501⟩,⟨(R Z1036 u92 92),(R u100 Z1799 100),Z2814,Z3828⟩⟩,⟨⟨⟨Z285,Z3967,Z285,Z285⟩,(R u121 Z1268 121),(R u112 Z2057 112),(R u57 Z3001 57)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,Z1507,(R u112 Z2418 112),(R u112 Z3293 112)⟩,⟨⟨(R u112 Z812 112),Z4165,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1600,Z2680,Z3575⟩,⟨Z1076,(R (R u100 Z1870 100) u108 108),Z2856,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,(R u21 Z1133 21),(R u101 Z1936 101),Z2911⟩,⟨⟨Z400,Z4001,Z400,Z400⟩,(R Z1338 u92 92),(R (R Z2221 u108 108) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z684,Z4088,Z684,Z684⟩,Z1538,(R u57 Z2490 57),Z3318⟩,⟨Z921,Z1641,(R u101 (R u85 Z2745 85) 101),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3930 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨⟨Z459,(R Z4020 u20 20),Z459,Z459⟩,(R (R Z1392 u92 92) u123 123),(R u42 Z2346 42),(R Z3184 u64 64)⟩,⟨⟨Z731,Z4129,Z731,Z731⟩,Z1557,Z2591,Z3434⟩,⟨Z968,(R u42 Z1729 42),Z2795,Z3783⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,Z1223,(R u100 Z2043 100),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u85 Z1475 85),Z2399,(R Z3235 u64 64)⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1585,(R Z2646 u123 123),Z3522⟩,⟨(R Z1040 u92 92),Z1809,Z2829,Z3833⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3974,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u57 Z3011 57)⟩,⟨⟨Z586,Z4061,Z586,Z586⟩,Z1513,Z2426,Z3297⟩,⟨(R u112 Z823 112),Z1606,Z2684,Z3596⟩,⟨(R u21 Z1081 21),(R u101 Z1891 101),(R Z2880 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R u57 Z2918 57)⟩,⟨⟨Z404,Z4008,Z404,Z404⟩,Z1346,(R u44 Z2233 44),(R u121 Z3137 121)⟩,⟨⟨Z698,Z4095,Z698,Z698⟩,Z1542,Z2554,Z3325⟩,⟨Z925,(R Z1655 u92 92),Z2765,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3935 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨(R u42 Z469 42),(R Z4027 u20 20),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1398,(R Z2353 u48 48),Z3202⟩,⟨⟨Z748,Z4141,Z748,Z748⟩,Z1561,Z2615,Z3454⟩,⟨Z972,(R u100 Z1754 100),Z2799,Z3789⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3957,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1230,(R u112 (R u100 Z2048 100) 112),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,(R u85 Z1484 85),(R u112 Z2409 112),Z3253⟩,⟨⟨Z783,Z4157,Z783,Z783⟩,Z1589,Z2652,Z3563⟩,⟨(R u85 Z1060 85),(R u100 Z1848 100),Z2840,Z3859⟩⟩,⟨⟨⟨Z331,Z3979,Z331,Z331⟩,Z1293,(R u42 Z2122 42),Z3052⟩,⟨⟨(R Z643 u5 5),Z4065,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1518,(R u112 Z2465 112),Z3301⟩,⟨(R u21 (R u1 Z847 1) 21),Z1614,Z2688,Z3615⟩,⟨(R u85 Z1103 85),(R u101 Z1898 101),(R Z2885 u64 64),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
