import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2722804 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 125358687682646) (lf 99517413499013) (lf 99517413499013)) (lf 106115557105825) (lf 1080992019110461608)) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 100344827939109294114897932) (lf 9445818464107210014928)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (lf 93091568007182266614972436) (lf 999917328870719638) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 12080185396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 17248805085) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 15772467302) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 68727060930605)) (node (node (lf 1187857) (lf 15771762704) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 14027448519) (lf 811091)) (node (node (lf 118208171532423) (lf 12080021539) (lf 118208171532423) (lf 118208171532423)) (lf 93696104703966975552176150) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956091) (lf 8634112179769926238370) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 1044928033423917192) (lf 16913465468) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 118211393151111) (lf 69826572574823)) (node (node (lf 14161240211) (lf 117657945423896) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 16174948559) (lf 8389566517)) (node (node (lf 87971199090824) (lf 15435874339) (lf 87971199090824) (lf 87971199090824)) (lf 4228358203) (lf 16980353229) (lf 9445881521099733975230)) (node (node (lf 106113677910169) (lf 16644571200) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 1062977070777794724) (lf 3162411))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 1794253) (lf 131407143362735)) (node (node (lf 99516071190661) (lf 10469531676) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 14832787653) (lf 16577781975)) (node (node (lf 1286173) (lf 1376323) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 14967070935) (lf 141304224751809)) (node (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (lf 1581121) (lf 1908841) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 131955757547606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1153027620231151776) (lf 909419)) (node (node (lf 918828892453707908) (lf 9663963152) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 100615582834835) (lf 10603790366) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 9076798001593970114710) (lf 16846119099)) (node (node (lf 34636696870935) (lf 12080472116) (lf 34636696870935) (lf 34636696870935)) (lf 139101174472877) (lf 17248788689) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369609413) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 139647641436176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 14966972615) (lf 2056439)) (node (node (lf 7895918115861830975622) (lf 12885426211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 1567303803656044572) (lf 1153060608667254972)) (node (node (lf 18144022470673) (lf 16644489270) (lf 18144022470673) (lf 18144022470673)) (lf 35738356146207) (lf 107598678076773038304280612) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 1035941177349128326) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 15771828248) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 14027432081) (lf 8523800663)) (node (node (lf 50029859676187) (lf 1925283) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 14832738461) (lf 141304359002361)) (node (node (lf 106113677893785) (lf 1597512) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 108202919607636519910162470) (lf 3326251))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 10537312389) (lf 125354795368476) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 14765670548) (lf 140754200477928)) (node (node (lf 51131384602653) (lf 15302197348) (lf 51131384602653) (lf 51131384602653)) (lf 35738221912093) (lf 17114587351) (lf 17249018097)) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 35738222010417) (lf 62129454227529) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 126459138850916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 565315) (lf 1958123)) (node (node (lf 43432789811215) (lf 100065222246416) (lf 43432789811215) (lf 43432789811215)) (lf 11879702671) (lf 15906480269) (lf 958547)) (node (node (lf 118208171548823) (lf 10604077086) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 8255152219) (lf 14020088513050675347516)) (node (node (lf 86441664369572614550798350) (lf 138550545711156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971869) (lf 140752388325584) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 2031851) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 139104396091565)) (node (node (lf 82814444134824463330082835) (lf 10939990040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 14966972559) (lf 2056419)) (node (node (lf 84626873552489231146975240) (lf 1335363) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1107989974220161174) (lf 16980353243) (lf 14093884496544902398014)) (node (node (lf 35736342749201) (lf 13087801408) (lf 35736342749201) (lf 35736342749201)) (lf 69823216705567) (lf 130307766132933) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 5436416069) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 139648178307096) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 1728595) (lf 7986667575)) (node (node (lf 87421711769747) (lf 2031779) (lf 87421711769747) (lf 87421711769747)) (lf 16845889723) (lf 69825364451415) (lf 141304358969585)) (node (node (lf 106113677861009) (lf 15302418532) (lf 106113677861009) (lf 106113677861009)) (lf 105015642808479) (lf 128108608413863) (lf 3391797))) (node (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218149) (lf 1679437) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1761367) (lf 17181909224)) (node (node (lf 86322065875085) (lf 16107503728) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810909) (lf 17114587295) (lf 9482770506747171700928)) (node (node (lf 55528894275589) (lf 15301640264) (lf 55528894275589) (lf 55528894275589)) (lf 11806208975238779502624) (lf 136905372803303) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 16644866148) (lf 127005338443943) (lf 127005338443943)) (lf 1614019) (lf 68727060930661)) (node (node (lf 96217938927759) (lf 9664266256) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 6375989319) (lf 974899)) (node (node (lf 100615985488019) (lf 138549069316126) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 16846135515) (lf 14020088509751603462204)) (node (node (lf 105014031999119) (lf 13087719478) (lf 105014031999119) (lf 105014031999119)) (lf 9298010295745849426076) (lf 140752388227232) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 17047576702) (lf 128104984289417) (lf 128104984289417)) (lf 56630687948871) (lf 8855504637150434525356)) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 62127843434569) (lf 1859763)) (node (node (lf 720660063086346376) (lf 14362001443) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 139103053766813) (lf 141304358953151)) (node (node (lf 88521357631641) (lf 126456722931776) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405495) (lf 1062977070778040516) (lf 3522847))) (node (node (node (lf 40133315338245) (lf 3424627) (lf 40133315338245) (lf 40133315338245)) (lf 1925307) (lf 745539) (lf 140203907735727)) (node (node (lf 12147925139) (lf 11275567132) (lf 12147925139) (lf 12147925139)) (lf 1466419) (lf 1794259) (lf 16712130743)) (node (node (lf 981871590655615122) (lf 17046986878) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 52232641437727) (lf 141304358904001)) (node (node (lf 7084274890716363292816) (lf 1925187) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084410014100092207262) (lf 8781695141208057757862) (lf 3522869))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 6241755205) (lf 132507057856721)) (node (node (lf 47832447000599) (lf 10603487262) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286629) (lf 6376054807) (lf 8389615675)) (node (node (lf 121508719763613) (lf 100067638165556) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472891) (lf 140202699579599) (lf 3227907)) (node (node (lf 125905692598437) (lf 16107044936) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421857) (lf 132506789388457) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728433) (lf 1117024664621465768)) (node (node (lf 112710479126669) (lf 83572547584016) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 47832446984199) (lf 105563719991326) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025196665124454420) (lf 1108007568553951382) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 117659824472116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138589) (lf 17248805073) (lf 3350935))) (node (node (node (lf 78582687194285503361908741) (lf 3342685) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 127005338427527) (lf 131956831289446) (lf 127005338427527) (lf 127005338427527)) (lf 55530505183301) (lf 68726792429645)) (node (node (lf 6493974569610265067656) (lf 131951059927056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 14966989007) (lf 811059)) (node (node (lf 118209782210711) (lf 12080930868) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407757334) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 8191210140627843072142) (lf 12214689846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356211759) (lf 1876069) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881915957384) (lf 17047683198) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 127007486173319) (lf 62129856897103)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 14027448465) (lf 7852564533)) (node (node (lf 1269787) (lf 15436374118) (lf 1269787) (lf 1269787)) (lf 4228341787) (lf 14832738461) (lf 9445881521099197104318)) (node (node (lf 10805829785) (lf 138551351017536) (lf 10805829785) (lf 10805829785)) (lf 140200686117047) (lf 1892455) (lf 3244331))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 1925325) (lf 140203773255855)) (node (node (lf 10268876933) (lf 13087506460) (lf 10268876933) (lf 10268876933)) (lf 3691405331) (lf 14161584277) (lf 16577781943)) (node (node (lf 51129237069845) (lf 1597608) (lf 51129237069845) (lf 51129237069845)) (lf 35738221977645) (lf 17114587355) (lf 17249050865)) (node (node (lf 811043) (lf 2031683) (lf 811043) (lf 811043)) (lf 35738356260921) (lf 62129454243941) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16644751446) (lf 1368103) (lf 1368103)) (lf 1153027620231053472) (lf 876643)) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (lf 91277957943850287122137102) (lf 15906480325) (lf 974965)) (node (node (lf 118207768879251) (lf 117658348077086) (lf 118207768879251) (lf 118207768879251)) (lf 103366241173668) (lf 5839069209) (lf 9372081034554964132026)) (node (node (lf 52228882915351) (lf 15772057652) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472861) (lf 14832771233) (lf 3457285))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 16107044971) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13758931077) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 85772107743256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 16040714439) (lf 2023651)) (node (node (lf 7896026205551422750854) (lf 12886237248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 135802505322663) (lf 1567320846287716380) (lf 2089087)) (node (node (lf 35736342749213) (lf 138550679928886) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956079) (lf 107598678058756990325784612) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 1035945575395639430) (lf 69826438291535)) (node (node (lf 29139004465157) (lf 131951596797976) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607913) (lf 132505178579089) (lf 8523800631)) (node (node (lf 32437539397651) (lf 16107044899) (lf 32437539397651) (lf 32437539397651)) (lf 12685107355) (lf 16980353181) (lf 141304359002353)) (node (node (lf 10805813401) (lf 14362001475) (lf 10805813401) (lf 10805813401)) (lf 105015911309471) (lf 108203214755541699262988326) (lf 3440943))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 1794243) (lf 1974385)) (node (node (lf 12147990677) (lf 126454307012636) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 14094467220) (lf 140754200477928)) (node (node (lf 85837127663781805736280084) (lf 15436415078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311917) (lf 14967038111) (lf 141303956250817)) (node (node (lf 1859747) (lf 17046683715) (lf 1859747) (lf 1859747)) (lf 96716463925156082222497824) (lf 132506789404901) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 15301697636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 581699) (lf 1925347)) (node (node (lf 87420906365063) (lf 105562780467216) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 8707854109071898083468) (lf 958515)) (node (node (lf 100615582834823) (lf 15771877406) (lf 100615582834823) (lf 100615582834823)) (lf 103366241058964) (lf 8255135771) (lf 14020088513050675216444)) (node (node (lf 86441664369572614550765582) (lf 139650057355316) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905906333) (lf 122060556337312) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 16912449643) (lf 97318121808009) (lf 97318121808009)) (lf 47834058006599) (lf 132507057627309)) (node (node (lf 10134659219) (lf 11275534360) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 16040714383) (lf 2056403)) (node (node (lf 88520954929301) (lf 1597603) (lf 88520954929301) (lf 88520954929301)) (lf 1107986125593821334) (lf 14832853149) (lf 14093884496544365527102)) (node (node (lf 35736342732825) (lf 12885491776) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672815) (lf 130307766132901) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 4899512329) (lf 132507192058063)) (node (node (lf 10268876947) (lf 86871887822876) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320616) (lf 6107619411) (lf 17114800375)) (node (node (lf 102815008792731) (lf 16912449571) (lf 102815008792731) (lf 102815008792731)) (lf 12550824091) (lf 52232909938719) (lf 17249067257)) (node (node (lf 10805780625) (lf 15435874371) (lf 10805780625) (lf 10805780625)) (lf 140200551833775) (lf 131407143297191) (lf 3424565))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 5436448837) (lf 13577312605488242360368)) (node (node (lf 30238247673875) (lf 16644276252) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579237) (lf 6376054867) (lf 2056315)) (node (node (lf 103914386186389) (lf 2031784) (lf 103914386186389) (lf 103914386186389)) (lf 68723570745373) (lf 140202699612375) (lf 3162371)) (node (node (lf 10773348923200854310916) (lf 15435874376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11806208975238511067168) (lf 132506789404841) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3359067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707719) (lf 138553766936676) (lf 100616656707719) (lf 100616656707719)) (lf 1630403) (lf 62129722662989)) (node (node (lf 113810124972175) (lf 117657408552976) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 7449731143) (lf 1007715)) (node (node (lf 118208171532435) (lf 139648580960286) (lf 118208171532435) (lf 118208171532435)) (lf 93694038668630720082395158) (lf 14832853147) (lf 139105067180221)) (node (node (lf 122606218043535) (lf 12214403126) (lf 122606218043535) (lf 122606218043535)) (lf 1564735) (lf 140752254009504) (lf 3277079))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 16644964464) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687883271) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 10201096216) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 62127843418185) (lf 1728691)) (node (node (lf 87971199107220) (lf 14362632278) (lf 87971199107220) (lf 87971199107220)) (lf 35737953558553) (lf 1810637) (lf 141304358887615)) (node (node (lf 88521357631633) (lf 12885778496) (lf 88521357631633) (lf 88521357631633)) (lf 106115691405471) (lf 1062977070778040484) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3506547) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 132507191861423)) (node (node (lf 86321931657349) (lf 98966515908636) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 1728659) (lf 17114783975)) (node (node (lf 981886983952629915) (lf 12080971828) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026805) (lf 69825364418591) (lf 17249067201)) (node (node (lf 1335331) (lf 1597547) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 9076843046387410583718) (lf 3359031))) (node (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 7315497029) (lf 141303419347121)) (node (node (lf 47830836371475) (lf 10940039198) (lf 47830836371475) (lf 47830836371475)) (lf 93089501971846011145191444) (lf 52232641470535) (lf 8523833435)) (node (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (lf 103916399665309) (lf 122609976598687) (lf 3252619)) (node (node (lf 99517145063557) (lf 2031688) (lf 99517145063557) (lf 99517145063557)) (lf 106115691323553) (lf 136904835899561) (lf 3227975))))) (node (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 14362173526) (lf 125906229436549) (lf 125906229436549)) (lf 141300197728417) (lf 1925227)) (node (node (lf 112710479093893) (lf 85771570872336) (lf 112710479093893) (lf 112710479093893)) (lf 3154436111) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 84023517438318590189256710) (lf 10603749406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93091568025198314593222676) (lf 1108003719927611542) (lf 17114816731)) (node (node (lf 8117414157133615890572) (lf 125356405981236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472885) (lf 14966988961) (lf 3391749))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 16644882534) (lf 127005875298439) (lf 127005875298439)) (lf 55530236715013) (lf 68726792429613)) (node (node (lf 7674566190327676371080) (lf 16644177936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 16040730831) (lf 679987)) (node (node (lf 118209782145159) (lf 12214255651) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730988573316399126) (lf 68725718605853) (lf 1153060609606779068)) (node (node (lf 1318945) (lf 15772074038) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 59930162274341) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915941000) (lf 139654889193596) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 127008023044231) (lf 62129856897071)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 132505178595473) (lf 2023543)) (node (node (lf 17044376608787) (lf 1925155) (lf 17044376608787) (lf 17044376608787)) (lf 8254873627) (lf 16980353181) (lf 9445881518900173848766)) (node (node (lf 10805829777) (lf 139650862661696) (lf 10805829777) (lf 10805829777)) (lf 106115691307167) (lf 108203214782563847118798918) (lf 3260715))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (lf 7315234829) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 12147957909) (lf 10469572636) (lf 12147957909) (lf 12147957909)) (lf 12282405043) (lf 14832672917) (lf 16577650871)) (node (node (lf 51131384569883) (lf 1376328) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 14967070879) (lf 141304224686273)) (node (node (lf 1351843) (lf 2031811) (lf 1351843) (lf 1351843)) (lf 35738356260913) (lf 57731273498697) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 1153027620096835744) (lf 1007723)) (node (node (lf 17043571204103) (lf 11275468816) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 13758931085) (lf 1007733)) (node (node (lf 87421443301511) (lf 125354929586206) (lf 87421443301511) (lf 87421443301511)) (lf 103366241173652) (lf 1794139) (lf 2072701)) (node (node (lf 52231030431771) (lf 131953475846196) (lf 52231030431771) (lf 52231030431771)) (lf 103915996946589) (lf 17248788641) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 16108052592) (lf 92919941079177) (lf 92919941079177)) (lf 15369543813) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 86871619387416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 13893165199) (lf 2023635)) (node (node (lf 1253401) (lf 548899) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 1567320846287601692) (lf 14093884496544902529118)) (node (node (lf 18144022437905) (lf 139650191573046) (lf 18144022437905) (lf 18144022437905)) (lf 69823350956063) (lf 107598678076773038304034852) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 10182728842672787832836) (lf 16644243480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030800529) (lf 16174948497) (lf 7986798679)) (node (node (lf 10404369013426366930962) (lf 16107462768) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845873339) (lf 139103053652125) (lf 17249067261)) (node (node (lf 10805813393) (lf 14362894422) (lf 10805813393) (lf 10805813393)) (lf 140200551866551) (lf 108203214782563847118569510) (lf 3178801))) (node (node (node (lf 684626317392527492) (lf 3441021) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992677) (lf 1925339) (lf 62129856946225)) (node (node (lf 12147925125) (lf 10469859356) (lf 12147925125) (lf 12147925125)) (lf 12282388627) (lf 120960373522580) (lf 17181909238)) (node (node (lf 85837127663781805736230924) (lf 1376363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311901) (lf 17114587343) (lf 17249018049)) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (lf 11806208975238779568176) (lf 136904835916005) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 15772450916) (lf 100617059377319) (lf 100617059377319)) (lf 680003) (lf 2056427)) (node (node (lf 96216999387271) (lf 9664225296) (lf 96216999387271) (lf 96216999387271)) (lf 12819226791) (lf 1695823) (lf 1007735)) (node (node (lf 118207768879239) (lf 131951999451166) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (node (lf 105014166282391) (lf 105565330604086) (lf 105014166282391) (lf 105014166282391)) (lf 7084401006900703232156) (lf 140752388325536) (lf 3358995))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 16913358972) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 139104127590605)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 88520954929289) (lf 589859) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220062870) (lf 16980353243) (lf 14093884494345342271550)) (node (node (lf 35736342732817) (lf 117660629778496) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672799) (lf 128108474179749) (lf 3473695))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 99135754491495030974873608) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 10469269532) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 5839151123) (lf 16712130791)) (node (node (lf 120407194837147) (lf 16912769148) (lf 120407194837147) (lf 120407194837147)) (lf 16845856923) (lf 69825364451359) (lf 141304358969537)) (node (node (lf 12953329817) (lf 15436636262) (lf 12953329817) (lf 12953329817)) (lf 140200551833759) (lf 9076870068535266394310) (lf 3473717))) (node (node (node (lf 15944059559941) (lf 3359103) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 6241787981) (lf 13577312604388730732592)) (node (node (lf 30238650343447) (lf 138548935098396) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834789) (lf 5839151127) (lf 8523849851)) (node (node (lf 121508719730843) (lf 16912810108) (lf 121508719730843) (lf 121508719730843)) (lf 106115557187765) (lf 122610245099679) (lf 3187075)) (node (node (lf 99517413531813) (lf 876616) (lf 99517413531813) (lf 99517413531813)) (lf 11806208974138999439392) (lf 136904835915945) (lf 3522881)))) (node (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 139653278580836) (lf 127005875314855) (lf 127005875314855)) (lf 1728707) (lf 62129722662957)) (node (node (lf 113810124955783) (lf 125353990062096) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 7449862223) (lf 1007699)) (node (node (lf 118209782145171) (lf 1376291) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407855654) (lf 14967070875) (lf 141304224522429)) (node (node (lf 7010483411371519295630) (lf 117659958689846) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356244535) (lf 6913040483) (lf 3375385))) (node (node (node (lf 2617434119) (lf 3506535) (lf 2617434119) (lf 2617434119)) (node (lf 1044931881915957412) (lf 138554572243056) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 98530627489893313900199942) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 13087473688) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 62127843385361) (lf 1126035161941164210)) (node (node (lf 84122707067016) (lf 15301640227) (lf 84122707067016) (lf 84122707067016)) (lf 35737953542169) (lf 2072797) (lf 9445881521099734106334)) (node (node (lf 10805829789) (lf 15772155968) (lf 10805829789) (lf 10805829789)) (lf 140200686117051) (lf 1044961022799544484) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3539315) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 1695949) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14698602707) (lf 17114783959)) (node (node (lf 981886983818403986) (lf 12215189558) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311931) (lf 69825364353055) (lf 141304224751857)) (node (node (lf 303139) (lf 1925315) (lf 303139) (lf 303139)) (lf 9371810785588751483038) (lf 9076870068535266164902) (lf 3408183))) (node (node (node (lf 86321394720901) (lf 3473791) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 7315628109) (lf 132507057660081)) (node (node (lf 47832446984211) (lf 11275583518) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337380) (lf 103367511432038389123694614) (lf 8523833403)) (node (node (lf 6936696433977169445004) (lf 12080144436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 140202699579551) (lf 3260675)) (node (node (lf 125906229469349) (lf 16912449608) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744817) (lf 136905372803241) (lf 3424585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 15772336214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1153027620231151792) (lf 893035)) (node (node (lf 918828891648401540) (lf 86871082516496) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 87421443301523) (lf 13087522846) (lf 87421443301523) (lf 87421443301523)) (lf 99517816152213) (lf 1108007568553853078) (lf 17114816699)) (node (node (lf 1302559) (lf 126455917625396) (lf 1302559) (lf 1302559)) (lf 106115557073053) (lf 17248805025) (lf 3416479))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 138553901154406) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953832472922519257092) (lf 110016382146554406048989228)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688721) (lf 14027448463) (lf 111830139851395718072385586)) (node (node (lf 6715326495144419672198) (lf 12215148598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841255) (lf 68725718491165) (lf 1139548160517701820)) (node (node (lf 18144022470681) (lf 131953610063926) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956087) (lf 107598678076773038304280644) (lf 3293467))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 963883583311200390) (lf 69826572574799)) (node (node (lf 29139004465171) (lf 10201423896) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833297) (lf 16174948557) (lf 8523800679)) (node (node (lf 32437673631771) (lf 1335403) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665754) (lf 16980353229) (lf 9408965512754617893054)) (node (node (lf 12953329823) (lf 589891) (lf 12953329823) (lf 12953329823)) (lf 140200686117039) (lf 108203214782563847118798886) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (lf 11879686309) (lf 1794255) (lf 9372026984762365821102)) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 14765670596) (lf 141303956300009)) (node (node (lf 51129505521685) (lf 14362673238) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311925) (lf 14967038159) (lf 17249050817)) (node (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 35738356228145) (lf 62129454243913) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 56628540137479) (lf 139652339056726) (lf 56628540137479) (lf 56628540137479)) (lf 1597507) (lf 1941739)) (node (node (lf 25840603766799) (lf 98965710602256) (lf 25840603766799) (lf 25840603766799)) (lf 12819243183) (lf 15906611405) (lf 958563)) (node (node (lf 100615985504407) (lf 126454441230366) (lf 100615985504407) (lf 100615985504407)) (lf 99517749035156) (lf 6376104027) (lf 14020088513050675347548)) (node (node (lf 86441664369572614550798358) (lf 16644472884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 17248690337) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 2031723) (lf 128104984289447) (lf 128104984289447)) (lf 1026932878448541828) (lf 139104396091597)) (node (node (lf 1543675923) (lf 10200834072) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 16040845519) (lf 2023603)) (node (node (lf 18143619768341) (lf 1597475) (lf 18143619768341) (lf 18143619768341)) (lf 1107989974220161190) (lf 1810651) (lf 14093884496544902529086)) (node (node (lf 35736342749209) (lf 12885450816) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705591) (lf 128108474425541) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 4899528773) (lf 110621361574202983892762670)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 1080978823360118928) (lf 7986798647)) (node (node (lf 10404369013426501148690) (lf 2031651) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 1826911) (lf 141304359002305)) (node (node (lf 12953329821) (lf 15301640259) (lf 12953329821) (lf 12953329821)) (lf 140200551866527) (lf 131407277777095) (lf 3375413))) (node (node (node (lf 756683911430455428) (lf 3473789) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611185293) (lf 1053962173398220994) (lf 13577312605488510992464)) (node (node (lf 6641530511650192507012) (lf 15771861020) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6863008549520194945170) (lf 14765555860) (lf 16712122600)) (node (node (lf 88521223397525) (lf 1925288) (lf 88521223397525) (lf 88521223397525)) (lf 68723570810925) (lf 14966972575) (lf 17248952513)) (node (node (lf 55528894341157) (lf 14362001480) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779568160) (lf 128108608659625) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 131956697071716) (lf 96218610196615) (lf 96218610196615)) (lf 811075) (lf 1941613)) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 5436465223) (lf 974931)) (node (node (lf 118209782161559) (lf 16644292638) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930791) (lf 14967087323) (lf 114852565098911132447113276)) (node (node (lf 122606218076311) (lf 12214362166) (lf 122606218076311) (lf 122606218076311)) (lf 9298023808194401632412) (lf 1153043565163184288) (lf 3490067))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 17046683755) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 139104127590573)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 1712209) (lf 1859795)) (node (node (lf 720660063086346376) (lf 1335368) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558581) (lf 14832853149) (lf 115457101795695841518534718)) (node (node (lf 35736342700049) (lf 125357211287616) (lf 35736342700049) (lf 35736342700049)) (lf 69823216607263) (lf 130307497435301) (lf 3490079))) (node (node (node (lf 40133852209159) (lf 3391859) (lf 40133852209159) (lf 40133852209159)) (lf 1532067) (lf 745549) (lf 140203907735759)) (node (node (lf 10537312403) (lf 10940022812) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497320592) (lf 1761491) (lf 16712130775)) (node (node (lf 837756402579759250) (lf 17046683683) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150620029082) (lf 69825364418639) (lf 17249067249)) (node (node (lf 12953329809) (lf 876611) (lf 12953329809) (lf 12953329809)) (lf 140200551768223) (lf 9076870068535266394278) (lf 3506485))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 7315529805) (lf 132507192107217)) (node (node (lf 30238247673863) (lf 139648446742556) (lf 30238247673863) (lf 30238247673863)) (lf 29140480991253) (lf 6376054855) (lf 8389615707)) (node (node (lf 103914654638229) (lf 17047027838) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187741) (lf 140202699612319) (lf 3195139)) (node (node (lf 95119098552453) (lf 1925192) (lf 95119098552453) (lf 95119098552453)) (lf 106115691421873) (lf 136905372803301) (lf 3547567)))) (node (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (node (lf 127004935774343) (lf 15435915366) (lf 127004935774343) (lf 127004935774343)) (lf 1859779) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 126453501706256) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 100949364644900102929432590) (lf 1007667)) (node (node (lf 100615985488007) (lf 1376419) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407855638) (lf 14698569883) (lf 139104127525053)) (node (node (lf 8191075032088930599054) (lf 125356540198966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356244511) (lf 15504023779) (lf 3408153))) (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (node (lf 8560081976655523119240) (lf 139654083887216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 1957999)) (node (node (lf 12013756563) (lf 10201137176) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 12396576851988690042896) (lf 8389566565)) (node (node (lf 87971199107208) (lf 15302156388) (lf 87971199107208) (lf 87971199107208)) (lf 1531963) (lf 1810589) (lf 9445881521099734106302)) (node (node (lf 88521357598865) (lf 131954281152576) (lf 88521357598865) (lf 88521357598865)) (lf 106115691372719) (lf 1062975421309026468) (lf 3227943))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 1679555) (lf 140203773452463)) (node (node (lf 10537345173) (lf 105563585773596) (lf 10537345173) (lf 10537345173)) (lf 3557187603) (lf 14430134419) (lf 17114783927)) (node (node (lf 981886983952621714) (lf 12886278208) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860085) (lf 12913148743045081579550) (lf 17249050873)) (node (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (lf 9371806279240076607646) (lf 9076870067985174806694) (lf 3424567))) (node (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (lf 3288719375) (lf 7315496973) (lf 132506789224625)) (node (node (lf 47830836371463) (lf 98966650126366) (lf 47830836371463) (lf 47830836371463)) (lf 93091568025198314593337364) (lf 1108007568553951430) (lf 17114833147)) (node (node (lf 8117288054694580748428) (lf 13087703092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 9371950412022486253726) (lf 3293443)) (node (node (lf 125905424130181) (lf 17046683720) (lf 125905424130181) (lf 125905424130181)) (lf 141300197744801) (lf 1117024664621465828) (lf 3490121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291e0d583a507dd 0xd94393854b11e5 0x1abc19a4a4986b2 0xe34189432d865a) (w 0xcc2100c0e70402 0x7ec189433585ca 0x1bd43984a4b81ce 0x293e36583b5149b)) (q (w 0xef61de83c704b5 0x20b2528c75b0b35 0x294e425882d90d6 0x13fa52ac48d010d) (w 0x204252bc6dd0af2 0x21dc3ed481190ee 0x296643588688fb7 0x1dcc3ba87bb03e5))) (q (q (w 0x190439747bb800e 0x22404b80a694b7 0x1acc39e4a5d88de 0xd42174a5f8d5a) (w 0x1c8427384e90c52 0x55a530c4d90e02 0x57a531c16f016a 0x29960bf81850696)) (q (w 0x1cc4533c69f063d 0x1e3443d87e314d3 0x1e2640988170f12 0x13a2535c06312e5) (w 0xc7a536c7210d66 0x1c82537c10105b6 0x1b742814a718dfe 0x21d253ac11114e7)))) (q (q (q (w 0x29e64338a7790ee 0x1b242ad87130e62 0x43400d4a7b8dea 0x1ab42834a7d820e) (w 0x296442545018a02 0x29fe337870f0a0f 0x270a540c0c905fd 0x1c82541c75f0eda)) (q (w 0x1d7c3768a858d52 0x2a260e1813e950f 0xeee1dd83c504b5 0x17121e2c1c1027d) (w 0x21ac3d54a8b8b3a 0x2a3607284e88f57 0x2a3e48b81c71381 0x200a548c86b0fd9))) (q (q (w 0x1bfc392480390ca 0x1e4442a86a69527 0x21563ad85948f23 0x240a3e9c8610fa5) (w 0x2a5609f81d50386 0x205641d88511029 0x1cfa54bc7db0f9d 0xf541984a998ca2)) (q (w 0x17ec4db4a9b8dbe 0xfc254ec95f1382 0x2a443e84a9f8fda 0x144c1a2814e9543) (w 0xd163728330829f 0x140a289c6f50e59 0x1bd43974aa38ad6 0x2a9e37f8722954b))))) (q (q (q (q (w 0x7d40fe8a1504b5 0xe9c3984aa983ca 0x2ab643b87ea9557 0x219a549c74d1525) (w 0x1f6c3f54aaf90ee 0x2ace07288da9563 0x96a55ac6af0619 0x6e40cf4ab7857a)) (q (w 0xb6c19b82fa9573 0xc1434982fa9577 0x1b4c36b8a0e85f7 0x2af6072895a860b) (w 0x1bba55fc8771091 0x3944c74ac18db2 0x2b1631487289587 0x26423c6c78d0f5d))) (q (q (w 0x3944c947af81ca 0x2b265298674958f 0x116c3e38827100d 0x1b5c3764acb848e) (w 0x2b3e4fd89ef159b 0x1bb2568c21b0665 0xba41864ad38db2 0x101a56bc0d915ab)) (q (w 0x7d41894ad98596 0x2b761c2872495b7 0x1f2612387830f91 0xcc256fc4d709d1) (w 0x86c1964ae18dbe 0x2b961c8872495c7 0x96a573c6c91485 0x15f453a4ae98e06)))) (q (q (q (w 0x2ace06f8ab294eb 0x96a575c54b09d1 0x21ac3e84aed84ce 0x25444f2801a95df) (w 0x2bc61c8830c93cb 0x96a579c2150659 0x2ab443a4af5879a 0x25ea57bc3f3155b)) (q (w 0x7544da4af983aa 0x2bf60e5813895f7 0x20d257fc56b0a01 0x1bec3984b0190ee) (w 0x1ab435d83329607 0x2c1e2a08590960b 0x91a584c6df0665 0x1b4c37647c78f8e))) (q (q (w 0x2a4e29e8a929617 0x2c360e185710b31 0x1cbc55fcabf10e9 0x2b962a28ae4961f) (w 0x12a428b848908dd 0x102a588c5990b36 0x2ab452d4b138596 0x241c00d4b158d8e)) (q (w 0x454085890791f6 0x29f44854b178222 0x29f658b893b139a 0x249c58bc6e50665) (w 0x2bc258cc1e703d2 0x42400d4af185ca 0x2c6e4f689ad0226 0x21b258ecab107dd)))))) (q (q (q (q (q (w 0x21844364b1f8fa6 0x2c8e58f87129643 0x1b543774b2585f6 0x2ca62918712964f) (w 0xc6a595ca790e21 0x2cb61d28a471562 0x1c4c18e87db10cd 0x2cbe37a83a70d96)) (q (w 0xfba598c3a70639 0x2c7418e4b338fd6 0x21a259ac6cb074e 0x2cde1f78a919522) (w 0x206259cc48b0c75 0x2cee3f284fd0f1e 0x21ca384c7090d79 0x2cfe3898b3d8f1e))) (q (q (w 0x204a5a0c5d1164d 0x21843fe481390c2 0x1f9459e87108ffb 0x2d0e37f873c967b) (w 0x1f7e43d88610fbd 0x1de25a2c731063a 0x2d1e00387c310be 0x16e42de82710c75)) (q (w 0xdf41c7825a9693 0x1e1c43487129697 0x2d3e2168b48969b 0x1c425a8c2db05f9) (w 0x1a6c2d44b5390d2 0x2d5e172830e96ab 0x14e60aa85390a41 0xc725acc3590619)))) (q (q (q (w 0x2d7619b8b5b85b6 0xe4c12d4b5f8d96 0xd3c1ed437f86fe 0x1e021c9c1a3033e) (w 0x19ec59c43db8f06 0x16ec12285bd04d6 0x9b412d478183fa 0xcd4187830d0796)) (q (w 0x35400d478385ca 0x22ac172830d01ce 0xd641b3836d116a 0x205e41488169673) (w 0x96a56ac0d515a9 0x39c5784b6185d6 0x2d7e1d38b5e95e3 0x2d8e45b83351169))) (q (q (w 0x10225b2c6f50e25 0x219c3894b678772 0x267c30c89a696d3 0x2db659b871296d7) (w 0xbfc5b7caa107dd 0x1284319846e96e3 0x2dce20d86870d06 0x2dd6343826b0d01)) (q (w 0x18f2537c6d114dd 0x96a5bac68116ea 0x2a443884b778e0e 0xd9c36083f516f3) (w 0x2df6310871096f7 0x1ffa5a9c78716a5 0x19b438847ff9052 0x1e963c787a496ff))))) (q (q (q (q (w 0x1de63bd8779000d 0x1dee14a828d080d 0x1a0c34384870c79 0x2e0e0a981a09703) (w 0x2e164f8861913f1 0xc2a384c4dd0e11 0x1e3c3f24b8785ca 0x96a5c4c31d0fcb)) (q (w 0xe6c3974b8b8432 0x1f663c787d8971b 0x91a5a3cb47048d 0x1a8c18e47c38f86) (w 0x2e4634d85a6971f 0x96a402c80508b5 0xdec12d4b9386ea 0x2a4438c437b871a))) (q (q (w 0x213e428884e972b 0x15dc5cbc1550a41 0x1e3c42945778e0a 0xc323c7c7f50cea) (w 0x9b41864b998066 0xcf419d89789737 0x2fe05f82ee973b 0x1cc2177c6370b75)) (q (w 0x1dcc0034b9f8d3e 0x20443e747738eea 0x2dde30a8b768eeb 0x2e864ae833b12bd) (w 0x1cfa3d0c8610f41 0x1a6418d4ba38dfe 0x148c274431b8646 0x10b42de4323818a)))) (q (q (q (w 0x2cfe59f87f4974b 0x2cd41d3869316d9 0x1a7c3894b6d8dea 0x1f444348ba785fe) (w 0xb1c05447878f0e 0x1f4621684ee858f 0x21a626d82ed0d79 0x2e9a5d4c1510185)) (q (w 0x21c636088710fae 0x259a5d3c0650149 0x2dbc17e4bab80d2 0x2eb630c870e96df) (w 0x1af25d7c4d70a05 0x1c425d8c35506a6 0x20925d9c62106de 0xfc2401c45b1006))) (q (q (w 0xe045c94825855a 0x2ed613683969727 0x2ede3968abf0ce1 0xc6a54bca9705fd) (w 0x164a5dcc3f31562 0x142c5074bbb8ad6 0x16f424585ba977b 0x2f0621084ee977f)) (q (w 0x2f0e34d85230b4e 0x13aa5e2c4a10b25 0x6cc1fa4bc789ae 0x21dc4154bc986da) (w 0x2f360d283ee9797 0x2f3e2ad83ad0e61 0x1a0a5e8c10f0661 0x27a5e9c687090e))))))) (q (q (q (q (q (q (w 0x2c3c3384bd5852e 0x1bb435684e6961f 0x16cc1854bd78a7a 0x1bb435486af0e46) (w 0x190439645b38de2 0x51c0a48aca97b3 0x21d65e5887497b7 0x1cb45e5cabf0ce5)) (q (w 0x2f7e430887a97bb 0x1baa5f0c76d0dd9 0x1b542f88be38ed2 0x92412683dc97cb) (w 0x17b42cf85da97cf 0x240944be98daa 0x1db45664beb8016 0x2c86590882e97db))) (q (q (w 0xd241cb4bef8e22 0x2fce2b384fe97e3 0x2e661728b99170d 0x1b9408e84df0a09) (w 0x2fde08e89e497eb 0x1b941e185690e81 0x2fee37a8a4297f3 0xdde1bb838704b5)) (q (w 0x20d21c3c5710e81 0x18642e38711155e 0x103241ac6bf0b3a 0x14c1994aaf839e) (w 0x12ac3334bfd80a2 0x192c3268aca97ff 0x300e01b82069803 0x20e433888611099)))) (q (q (q (w 0x171435084fc909b 0x213642685c6980b 0x20d2603c047027d 0x2132604c6f50c82) (w 0x21362ce86410c32 0x3840a08029061d 0x30362ad8a4e9817 0xdda607ca530ce1)) (q (w 0x3046205840d077e 0xae412d837716cd 0x17125b3cc11058a 0x52428a4c138d36) (w 0x20be430882e8a2b 0x1ea260ac5b5061d 0x14540b5881b10ee 0x20e228ac4d30292))) (q (q (w 0x153c2cc47a997be 0x2f7637a8bdc9037 0x102420682c50775 0x20ee428883a97bf) (w 0x16620c6c18d02d5 0x15ac2cc4c178982 0x2c6608b8b189833 0x306e26085670b31)) (q (w 0x30762b085330b29 0x31c27e87750605 0x2f6a3bac4d505be 0x23c5a34c1f811e) (w 0x64c0a38145011a 0x1c42046c1a9031e 0x156c48c4c218c32 0xcca611ca0d148a))))) (q (q (q (q (w 0x20c2612c5050ba2 0x9c09d483190a2 0x17b43774c27827e 0xd245da4c298daa) (w 0x96a5dac30f061a 0x10341dc83bf058a 0x8841974c2b8812 0x1d9c29e8724985b)) (q (w 0x30c61dc825a985f 0xcba0a9c15306ad 0xc4a619c6df0786 0x2fe261ac0270052) (w 0x10dc4fc4bf98eb6 0xa3c5764c379412 0x30e602485da95db 0x19d261dc0e509d5))) (q (q (w 0x2caa61ec70f0a0e 0x1ae41874b2b86b2 0x310626b8c3a987f 0x222621c4870b35) (w 0xed453d4c458922 0xf6e1ed8006988f 0x5ac0b6807717b5 0x1bd461e4c498352)) (q (w 0x2f6c1b98c48987b 0x64c0c78091011e 0x1eb60d487ad0f66 0x1ece1ac839b0811) (w 0xcca625c2b91725 0xefc5c94c4d844a 0x2452627c40d0816 0x1732628c9a70202)))) (q (q (q (w 0x2640d14c53886e 0x315e3648bce98ab 0x29ea62cc34907b9 0xf4c57a4c5b875a) (w 0x3176129839695eb 0x166262fc205061d 0xa641974c61896e 0xcd414a833298c7)) (q (w 0x2ab439a4c6585ca 0x96a633c64107e2 0x31a6354870318ca 0xcd2635c59d0b8d) (w 0x319462c4c6d8dc6 0x2e6c1874c6f866a 0x29ce2b48a729737 0x31c600580090255))) (q (q (w 0x31ce43f881709f9 0x16cc13885410c71 0xc2c35487230e4a 0x319a2d9c6ed0d5e) (w 0xcb2633c55b075a 0x31de1058c758736 0x50263cc587027d 0x1fdc3fa4c7b8b1a)) (q (w 0x220463ec3f10feb 0x32061d683f098ff 0x19d2641c39b065d 0x2bd419a4c85897a) (w 0x10dc2ce85ca990f 0x322e13382d29913 0xc34632878318dd 0x1b7c643478385ca)))))) (q (q (q (q (q (w 0x32263668c88990f 0x32361e186df0669 0x1af2647c76d15a5 0x142c4fd40b98172) (w 0x71c1dd840a9923 0x3256027832e9927 0x19042e687a90e69 0x20e264bc6c9086e)) (q (w 0xc5458c483990c2 0x326e29e84e89933 0x96a64ec29316ed 0xe6264fc38906f2) (w 0x1cfa650c24904a6 0x167c2ea4ca38d6a 0x329e01584ea994b 0x32a635680e30282))) (q (q (w 0xeb437a8c7f179d 0x1fdc3dc4cab8d92 0x2f5c2d887208f73 0x1bd45e74cad8a7a) (w 0x26ac1b688dc979f 0x1d0432c8b76995f 0xdb447546598e8a 0xdb44724cb1944e)) (q (w 0x300c1874cb393fa 0x29b435d86310c52 0x39429e8a8d09de 0x2e6c2db86389807) (w 0x29b435d848b061e 0x39429e8a8d09de 0x2f3c1d68af6996b 0x32d43078a6c95ef)))) (q (q (q (w 0x300e60180e50a7a 0x32d6172810f1535 0x30ae6278c4b1855 0x312e1c082c50819) (w 0x1d0e3a186a90e89 0x1d1617282e90255 0xbe017826f040d 0x2f52137c03114a9)) (q (w 0x794017404b8096 0x1c2e30a870a805f 0x1992334c6110cd1 0x106c22446658c22) (w 0x168620f85a08893 0x10ba223c41b088d 0x79c113442f8832 0x8ae0f3822a844f))) (q (q (w 0x112a114c1e70451 0x1844333444b8836 0x18e630786388ccf 0x18f231dc60f0c75) (w 0x794103463d8c1e 0x8260f28208840f 0x2fa52ac6d90669 0x1b5c37740bf86a6)) (q (w 0x2bb60f28aec86a7 0x189a5eac61117fd 0x77c10846278c0e 0x84e0ef82128423) (w 0x109a21ec4130879 0x182432744278822 0x7ce0ee81f28c9f 0x2f4258dc9591635))))) (q (q (q (q (w 0x17946444bd18db2 0x313e3638a5a97ff 0x2cc2555c6cb1555 0x1d7c5eb4b318d96) (w 0x2f3e3648bce97af 0x2c423c4c6cb0f11 0x93c5b94b118832 0x21362f1884c96e7)) (q (w 0x32b2604c5e31811 0x11ac5304c898ebe 0x2d163658b4494c3 0x1452633c6cd18cd) (w 0x1b2457b45158aa6 0x325e2f38c9695ef 0x2ce2600c6091801 0x178c41a4b39917a))) (q (q (w 0x297600a8a5c906b 0x1a3ddc1dd0f75 0x1ddc003477f8efe 0x1e3be80068eef) (w 0x8a3bec7850045 0x1e5405840238f16 0x2c63cb80b08f0b 0x91a3c5c7c1048d)) (q (w 0x1f2c14542478f8a 0x1e563f383468517 0x116a1a3c7e9068d 0x201c22d47979002) (w 0x116e404845a8f83 0x127a240c80b0901 0x215c353449f901a 0x1f2e42c86a68f8b)))) (q (q (q (w 0x1a9a3f3c85d0d4d 0x21dc3c246a790b6 0x1e5643b87948f0b 0xd1a3bec86b0ef9) (w 0x21ac3e2434790d6 0x8e42880228f8b 0x1f2a240c8510901 0x20a43d147cb90c2)) (q (w 0x1ede41487b68f47 0x1ec2058c8290161 0x218c3c547b18fee 0x1e5e43187968f17) (w 0x1ef23bbc8650eed 0x217c3df47bd90be 0x1fa642f87fa8f7f 0x91a003c845000d))) (q (q (w 0x209c3c94247908a 0x1e9e41387a68f27 0x1dfa3fbc8271041 0x209c3e0477f904e) (w 0x1fee4ee801a8f83 0x6a232c4650035 0x106400d441d883a 0x2006497801a8833)) (q (w 0x6a403c9db0035 0x106c00d440f881e 0x107e20f801a8837 0x6a22fc45f0035) (w 0x258c00d446b88d6 0x202e4e8801a9013 0x6a406c9c90035 0x27a400d48219362)))))))) (q (q (q (q (q (q (q (w 0x20a64f6801a904f 0x6a422c9e10035 0x266400d4851939a 0x21664ea801a90af) (w 0x6a42dc8bd0035 0x225c00d485d92fe 0x6e471801a90bf 0x11ba00cc01908dd)) (q (w 0x3c23748619266 0x5600a846e801f 0x1fea237c94910c1 0x7ac2d047fb9292) (w 0x2fe0f480be8b43 0x201a400c1db1001 0x24c42074807928e 0x107e0f5841e881f))) (q (q (w 0x202a404c91f1011 0x24dc406480b927e 0x2086495882090c3 0x20a2413c955104d) (w 0x2534422482992b2 0x214649d8850908b 0x216242bc92710ad 0x22c442d48599286)) (q (w 0x2176491885c90b7 0x6a42fc88b10bd 0x1b1c426401b91ae 0x218e3638c08909b) (w 0x1e02432c46114c1 0x22c459c47818bf6 0x21de0048a5c90d7 0x222e08981091041)))) (q (q (q (w 0xe945378ab107d5 0xd941b388f487d7 0xb7c16e8b46912f 0x2e6c0148206917b) (w 0x644f248e3861e 0x249e518800f002a 0x24be08981090831 0x24ce089810913c9)) (q (w 0x25261d28101063d 0x176a4b1c6bf1841 0x266610e897f8dc6 0x524d8c7e5063d) (w 0x1c924e4c5630ada 0x274631c89cd84ea 0x13a4277848b0d66 0xb5a4eac53d14da))) (q (q (w 0x59438749db851e 0x1ee452c818f12c6 0xed4606888110f2 0x277630c86f50ab6) (w 0xc32133c2670411 0x1ad43838b9b072e 0x7f4174830e93c3 0x27b657a8ae093d3)) (q (w 0x297606980e31011 0x298615686191909 0x2b864c08437130d 0x2ce64c68641130d) (w 0x2d1e1d683a51359 0xb94604c1fb061d 0xd9c1b688da9843 0x2c1410d841c91b7))))) (q (q (q (q (w 0x27464e88720990b 0x15b4656c4c10b21 0x32e626d8418996f 0x274265dc4ef151a) (w 0x1bfc65ec4e70916 0x1e1265fc53d14e2 0x27723c2c2df028a 0x2f0c4b149dd8d7e)) (q (w 0x212c4168a590e32 0x2f0e35f8a610c32 0x2440c78c1f0325 0xcdc1f54c1f8326) (w 0x2a5c53743eb86ca 0xe9419b8a9785b6 0x44c08488089983 0x44c084885c9987))) (q (q (w 0x1d0c1348c9c998b 0xf2420584090e82 0x102a1e4c6dd0afa 0xb0c6184c9d878e) (w 0x30c62068409056e 0xadc663c3bf0815 0x28a664cc31193e 0xc2a665c28f0536)) (q (w 0x1fe42134ccd8066 0x1c941358ae8884f 0x1bfc3a047f98e52 0xcc138820695d3) (w 0x1c9435a830b061a 0xadc12d42718e52 0x3cc3bc4ccf8586 0x334e359850499a3)))) (q (q (q (w 0x29a20a9c2e702a5 0x14e2534c3b501ea 0x14e6380857509ba 0xba426f811b0185) (w 0xc7a66ac0d502a2 0x3ce0798cd785c6 0x22266cc6a5063d 0xdc2174cdb891a)) (q (w 0x364076840e99bb 0x338607584e899bf 0x13a2671c48f0e49 0x15d44934ce581da) (w 0x6441045758af6 0x19ba673c00f002a 0x19042e24ce98c2e 0x28a676c59d19d7))) (q (q (w 0x1cc2677c0930102 0x16a449e43b18762 0x3342678c1dd03c6 0x1ee40c740f781ee) (w 0x169a679c88119a3 0x273c4f38cf58c32 0x28ca67bc411082e 0x33e6303860d0e22)) (q (w 0x10ba67dc6f512c5 0x1c4a67ec48d0062 0x13fa67fc3610df2 0x4844f24d018dc2) (w 0x4945fb4d038236 0x9f4140872e97ef 0x341e3a78aa69a0b 0xc32684c1230a09)))))) (q (q (q (q (q (w 0x1d2c5a14d0b85ca 0x343e30585a89a1b 0x79c30882991695 0xfe01f85ca9a23) (w 0xa06140827b18d5 0x1a1a01fc03d007d 0x16742d34d138ca2 0x345e1c28b869a2b)) (q (w 0x9fe13e827f0325 0x343a68cc4d709d9 0x135c6704d0f8c0e 0x2e465c887109a37) (w 0xfba68ec0370831 0x202a68fc35d073e 0x34860078019002a 0x3472691c6e50669))) (q (q (w 0x153c2804d1d83ca 0x339e4de8ce69a4b 0x1cba692c4311a49 0x195c5a14d278dfa) (w 0x34ae04b80aa9a53 0x210e3e088430c4d 0x64007801510a1 0x2fdc2814d2d940e)) (q (w 0x1a543994d2f8dca 0xfcc55687338e6a 0x34c609189168e6b 0x1402699c7a90e65) (w 0x2aaa2bacd030aea 0x1f6c53b831f0d3e 0x1d641de86589a6b 0x34e653b87309a6f)))) (q (q (q (w 0x1c3c69dcb210b4d 0x11ce35f862308e6 0x10ba69ec4310a01 0x34fe27484eb0912) (w 0x2d926a0c00b01b2 0x350e1d38b37966e 0x81a6a2c7030e45 0x49a6a3cb871732)) (q (w 0x352628184ff00a2 0x29546378be71a8d 0x352e007842e98df 0x353627484eb0912) (w 0x353e18e87e5107d 0x1cba5bccb7907dd 0x1e8c0984d518d96 0x1d245534d538fc6))) (q (q (w 0x355668e84ea954f 0x6540524d5796ae 0x1e840984d598332 0xb1415c825a8f43) (w 0x7a40f2830a858b 0x357615d80a89ab7 0x357e3f587db063d 0x106a69ac6cb1a69)) (q (w 0x2e541fa4d6181b2 0x34d25cac36b0c42 0xa641134d35874e 0x168214cc5db0baa) (w 0x33341864d638c26 0x359614e8664999b 0xfca671cce3154d 0x1c2a58ac6f5162a))))) (q (q (q (q (w 0x137c20e45198a32 0x2dd632b8b749acf 0x35a6317854714e1 0xaee15d80990151) (w 0xc32616c3d11859 0x322a6b5c0eb06f6 0xbc05680a50132 0x35b63a886e89917)) (q (w 0x3d44854d6f8da6 0x35ce14083f29ae3 0x1afc21186230b4d 0x1f0c3df82128847) (w 0x3d41d2831e9aeb 0x35e6245842e9aef 0x64a21ec0410879 0xc726bdc0f5074a))) (q (q (w 0x35f636783a3041a 0x3dc6bfc20f0641 0x36063e387c30efe 0x9605580250151) (w 0xcba6c1c483124d 0x15cc27f4d85842a 0x3d41d2831a9b0f 0x36063678d809b13)) (q (w 0x2d062ea8b410bad 0x11226c5c3670e21 0x106a2e7c5cf0956 0x14ec29780b3001e) (w 0x363602884e709d6 0x1bc26c7c0e50619 0x247c6014d918ed6 0xc326c9c9730ebe)))) (q (q (q (w 0x38c0a04d9581ba 0x190437a8a7e9b2f 0x190437a8bb694ff 0x199439f4bb78d8e) (w 0x1d7c3764d998da6 0x21e452c89629b37 0x367e3a98b0a9b3b 0xf7a6d0c0d30275)) (q (w 0x4044ee4da39616 0x186437a8b0e93bb 0x369629e8728961f 0x369e083810d1011) (w 0x1c826d4c58d09dd 0x11c4044dab8ec6 0x36be6058cc29b5b 0x13ba6d8c6d91b35))) (q (q (w 0x18a43904db38a7a 0x36de6d889729b6b 0x19e424385b113a1 0x1bc45438bd70d52) (w 0x14f42cd89731b36 0x1d7c6014a878ece 0x257c19b897312b6 0x36dc4ae891f150e)) (q (w 0xcdc6c9895a950f 0x257454381d512be 0x14ec66e4a879b6e 0x2a3461d830f0bee) (w 0xab44ad8abd12e2 0x25dc4ae8cab066e 0x1abc36986d912ce 0x1bc43768acd0d5a))))))) (q (q (q (q (q (q (w 0x70c47e81a512e6 0x257c1b681d3111a 0x25d40e588d903aa 0x30a44b44d93950e) (w 0x313c4b1896b1b6f 0x1fac3f68a7714b2 0x1bd41d682ad07e2 0x1d4c3b4897712e2)) (q (w 0xdb46c989731b73 0x23f446c888d12be 0x70c0e581d303aa 0x364e5438975034a) (w 0x256c55e88e30281 0x31363718c4c9b77 0x1a4465d852314f5 0x21ec21b881309fa))) (q (q (w 0x156c6148c0d12d6 0x42c47e88e312ce 0x247c4048107017a 0x29ee365804501e2) (w 0x25a26d7c2e51b5d 0x36f630b86190b7e 0xac6dfc6bb1875 0x2af40a08c0b9816)) (q (w 0x2f45ac4dc192b6 0xe9c6e0880914f6 0x5040228daf12ba 0x367c4bb8abd0276) (w 0x11c52e4a7b92b6 0x2c3a5acccc30666 0x30a42ef89690c7e 0x313c3208bca9b5f)))) (q (q (q (w 0x259c3648daf12d6 0x14141cd84bd055a 0x17c024832d111a 0x1aec1768809008e) (w 0x1bd44b88b590d72 0x1bbc4bb87690bc2 0x330c36c8d9f0dda 0x2d66661813b027e)) (q (w 0x22340d88db90dd9 0x43c47e8d9700ca 0x257436c8b59184e 0x25cc53d833706ce) (w 0x364c543897512ca 0x2d663b686f094f7 0x1b543004bcb92e6 0x25cc3b68b590dda))) (q (q (w 0x30126d7ca7b12be 0x156c43d88131072 0x25dc21b8641181a 0x25cc6148d9f12d6) (w 0x257447e89670da2 0x3c4661810d022a 0x50409f80e314ba 0x364c543897512ca)) (q (w 0x2f2a602c9711b5e 0x257c6028bcb8bc2 0x2f2c4af4c0594f6 0x2c2c4b94bcb94f6) (w 0x29ec4af8c050ede 0x36e63b786ec9b5f 0x370653d895f180a 0x37c0868ca107bd))))) (q (q (q (q (w 0x1b641a480e514ba 0x25cc6e08141027e 0x364c543840b081a 0x29ec4af8c050ede) (w 0x7bc6004dc19b5e 0x20bc2e283030846 0x167436088390fa6 0x1eb431187168fa7)) (q (w 0x148c28a87d310da 0x25ac4b4859b086e 0x2d645f285f70cfe 0xb6c1da855b12e6) (w 0x259c1b881a90d96 0x45446c895d11fa 0x37c3608cc3021a 0x3c455e80e314ba))) (q (q (w 0x24740a0813f018a 0x364c4b2896d12c2 0x25dc37a8bcb0ede 0x223454389751b5e) (w 0x3704162833f059e 0x29ec4af891f12de 0xd2c0ae467f980a 0x159c02484489797)) (q (w 0x2a8a602c5030a0a 0x11c61c4aa38222 0x36ec60a8c3a9873 0x23f260ac95b157a) (w 0x23640838371188e 0x114291853f1012 0x36be360813b09d2 0x120c26785f7085d)))) (q (q (q (w 0x17c2cd85950946 0x1ab46d78a5d09ca 0x25dc56689671952 0x1bb436c895d0da6) (w 0x7b43ec83029b5f 0x29fc3898dbd10e6 0x36ee36086f5097a 0x1ee43e98147031d)) (q (w 0x36f61b8887310da 0x1eb4162833f0fa5 0x1c5c30b86230d0a 0x4040d485151b7a) (w 0x12bc2b788fd076a 0x13044b485990a9e 0x22346dd89710bee 0x5446c805f06e2))) (q (q (w 0x14ec29f80c514ba 0x139c27585230a5e 0x305436082db1b5e 0x25744b586f5086e) (w 0x1b6436a896712ee 0x1ab435786c50da6 0x1bb456685e10d56 0x19fc4b9876d16b2)) (q (w 0x25d46c98a7b12be 0x24744b78965150e 0x188e48f896d12c2 0x1c6233fc7551615) (w 0x1b0c1b386191a76 0x1bd45a688788e2f 0x1f4e03281408f5b 0x330a53dc7610dd9)))))) (q (q (q (q (q (w 0x1d743764a8780ca 0x45c5828504969b 0x309c6d6813e982b 0x34ee25484489987) (w 0x137c6c9c5050a06 0x43409f4dad8dae 0x17126d7c05f037e 0x1cca21ac643086a)) (q (w 0x45409f4dbb8c82 0x370637789729b7b 0x370e01b85b5040d 0x5026e2cb210e31) (w 0x81a6e3c13b008a 0x16ea103c30f1736 0x1baa6e4c62d0406 0x17c43754dcb8daa))) (q (q (w 0x373e1e88bd09b9b 0x16e26e8c5f70dd5 0x29326e9c5ed0b3e 0xa746314dd58d92) (w 0x46408f880898c7 0x376626b85049baf 0x376e46c80d51011 0x377607680d91011)) (q (w 0xb9436c8c9514a9 0x197c6518c32992b 0x13c1144ca38442 0x2cc02788089bbf) (w 0x2d026f0c331065e 0x378e36a85ed0b3e 0x379636a85ed0dd5 0x2f626f3c7611599)))) (q (q (q (w 0x1afc67a4bd98d8e 0x2afc3374cf58b3a 0x37a63208bd9157f 0x2e826f5c4d709cd) (w 0x370a6f6c97315a6 0x37846854def9736 0x37ce28589649be3 0x37de3118df59166)) (q (w 0x25cc3b68acd12ce 0x37ee14682289bf3 0x1cba6f9cdf312cd 0x2b4c4ae4dfd8f52) (w 0x33260eb8cc89bff 0x256c1728b991be1 0x257c4b986d9067a 0x188c4598df91742))) (q (q (w 0x22cc6fc8dec9be3 0x16242774ded8c46 0x2d5c4718c8b1a3a 0x23f46ee81c50232) (w 0x1bd43b482e518ae 0x1d7c4ba875312ee 0x325436c83351bda 0x25cc19e895b1742)) (q (w 0x188c4598df912be 0x377426b8d569917 0x257c19e895b1742 0x47431188b31bf2) (w 0x29844468c8b12ce 0x219c4378a77109e 0x25c42d185e912c6 0x1d4c4bb86f50ed2))))) (q (q (q (q (w 0xcd46f6875f12ea 0x32544b28df106b2 0xcf44ad8ba10db2 0x22cc6fc895f12e6) (w 0x32541148db70c46 0xcf44ad82e5065e 0x2e844af89730db2 0x322e31188b31bf2)) (q (w 0x325a6abc0e718bd 0x23f46dbc3ad0ab6 0x202408e811912ce 0x218c4b489651aae) (w 0x94c110839712d6 0x82c1ac8c8b0492 0xcd464a832f1be2 0x1b6419e895b05ca))) (q (q (w 0x25c43a989771742 0x37b43af89750ed2 0x22cc6fc895f12e6 0x142c4b342218c46) (w 0x3543c1811d1917 0x247c4b78d571012 0x25946f6875305ca 0xcf44ad8ba10db2)) (q (w 0x22cc6fc895f12e6 0x37745da4d578c46 0x256c5d082e51aae 0x25cc6f6875f067a) (w 0x188c4598df912be 0x4946ec4d578442 0x2ff46fb89671be3 0xcf44ad82e51aae)))) (q (q (q (w 0x257c4b98ba10db2 0x355e31188b31bf2 0x494280856b18dd 0x37de36c82e517fa) (w 0x25ac43183e91099 0x25dc5d0820b044a 0x25d43b489710ea6 0x257c4b98ded0ebe)) (q (w 0x25a431188b31bf2 0x2cac6a34e019aae 0x47c47e8be7179e 0x37dc4b38e010666) (w 0x1b6419e895b05ca 0x1d4c4bb86f51742 0x25a430c86bf0442 0x25d43b489711aae))) (q (q (w 0x257c4b98ded0ebe 0x2cae31188b31bf2 0x2e6401382690145 0x96c4048b9b00fe) (w 0x30b408c8199032a 0xb9448f896f0796 0x22345958ba10db2 0x17a4437884f14c2)) (q (w 0x29dc627896b12ca 0x8841cd86f510ce 0xcf44ad875312ee 0x1d7c4ba8d5712d2) (w 0x25cc6f6876912e2 0x188c4598df912be 0x1f44718cca8333 0xe5c40481cd01ce))))))))) (q (q (q (q (q (q (q (q (w 0x259c1a4811d07ba 0x23f45f38bcf1a8e 0x17a4530888d0332 0x21bc53b884f12ca) (w 0x256c5d082e510ce 0x25dc3b48971067a 0x37b43af89750ea6 0x22cc6fc895f12e6)) (q (w 0x355c4b482210c46 0x376c18641999656 0xb941ac836d1732 0x25d419e895b1742) (w 0x257c4b98ded0ebe 0x2cac31188b31bf2 0x6646ee87828443 0x186459582210e22))) (q (q (w 0x1bd46ab89690d7e 0x1d7c4bb897112ea 0x1b646f687530ed2 0x2e8419e895b12e6) (w 0x188c4598df912be 0x16a20ccc91f12de 0x3552110c59d0bc6 0x532311c11d09ae)) (q (w 0x1af20a6c7c70f4e 0xe9c4f54b2b8b3e 0x30b63b685949743 0x332e273803509d1) (w 0x11226aac1d51859 0xba468e4d578bea 0x13a26edc313061a 0x2e844d74cdf99be)))) (q (q (q (w 0x2e862ca8c2d0ea6 0xe946f6c33b07e5 0x37e605a840e9bef 0x146c28f8ccb09d2) (w 0x38062fe89608a3f 0x219c1f68b7f0e5d 0x1f143c887ed10f2 0x105416d833706ce)) (q (w 0x2dfe1d386f5082e 0x4045e7855b18e5 0x31ce36884150826 0x380e3af81c30b29) (w 0x37e2702c50b1175 0x3842074df981c6 0xe9c3c88b329c0f 0x6943ab89eb0dea))) (q (q (w 0x105c20a85930b22 0xc4a599c36705b6 0x194439e4e0983fa 0x334440c4e0b8db6) (w 0x38362168d4a99a3 0x2da253ac4d714e9 0x105416d83670f22 0x159c5e24b69882e)) (q (w 0x2160428a64978b 0x383e0e581c302b1 0x10542098cd109f9 0x38462b6874299a3) (w 0x3c2074e138cae 0x385e2608e158032 0x50270cc9d9090a 0x70409d4e1b8052))))) (q (q (q (q (w 0x387e37085049c3b 0x385a710c38b0e49 0x2d47034e17898e 0x388e2a587269c0f) (w 0x389605a80e9081d 0x383240cc9b11031 0x166c6d9856f090e 0x5740de8e250b2a)) (q (w 0x1c94390834b02be 0x1d7c29e8ccb0d66 0x63a4d8c40f13b2 0x147c4d84e0d8f6e) (w 0x130c2cc49b193c6 0x38a63ec88329c4f 0x1412715c6ad09d5 0x326a716c5030952))) (q (q (w 0xc7a05ac0b50182 0xb6c07a80c18672 0x2d605a89b09c5f 0x26c6274848909d5) (w 0xfba718c02b0281 0x276470b4e339abe 0x38d637a8aaa9c2f 0x277c2918e171665)) (q (w 0x1b0419b8b7f16d2 0x271a599c6f50d96 0x1b545b4c9d30bce 0x1bc43b486ef13be) (w 0x1d4c3784e378bc2 0x29bc3688b3a9c73 0x24144e583a50202 0x105420985710ad2)))) (q (q (q (w 0x367c4f14b3b8a9e 0x72c0ba85949c77 0xc345cd834b072e 0x17120bac6ed0d5e) (w 0x19046278e3d8f52 0x258271fc4170826 0x1b543778e418bea 0x38fc722c9d31c87)) (q (w 0x381c0ba876913be 0x1bd41d38b3312fa 0x38dc71d89eb0d96 0x278c05a89e707c2) (w 0x33da0bac9970a3e 0x30a4599c9cf0d7e 0x279c37a8e3f13a6 0x17845938b689c0f))) (q (q (w 0xe9c36589e31c0e 0x153c5558879105a 0x2d44f386f502ea 0x38043784175932e) (w 0x277c700c76916d3 0x27aa0bac9e302ea 0x278c0ba8e3b9b3e 0xa841cd840a82eb)) (q (w 0x212443e86730e5e 0x19042e28b011076 0x277c37686d513a6 0x35542cc84b71c32) (w 0x7543b684170826 0x1bd43658b590bc2 0x38f45ec4e1993ce 0x1bd420b84130c82)))))) (q (q (q (q (q (w 0x13ac654842e9c7b 0x17dc2cd8df90a76 0x274c71e89df1c2e 0x1db437686ad0daa) (w 0x153c5ac85e103aa 0x19fc4f586cb1c32 0x147c4cb8175135e 0x5d605a89e713c6)) (q (w 0x2b7a28fce4113a5 0x385e28589cb1c4a 0x381c1f787f51065 0x6cc19d83a706da) (w 0x334270cc9e70d96 0x241407c83b50ab6 0x2b340d281c71396 0x38644d7876d185a))) (q (q (w 0x1b2c0a18e1711c2 0x2b3428589ca985b 0x386429f88e099a3 0x30b4668876d135e) (w 0x22ec70089df138e 0x265c4f180b502ea 0x30b607c84fc82eb 0x38d443c882d1c0d)) (q (w 0x385e36589e7074e 0x1b5470b8be1135d 0x5d42a78e3d13a6 0x1b2c4f18e0113be) (w 0x2d605a89e7132e 0x5d620a84131859 0x2414616c3b51c5d 0x1f940ba89cb0ad6)))) (q (q (q (w 0x1b0435387e7102e 0x1b2c20b841505b6 0x13ba353c54f0dea 0x38dc05a47e78a76) (w 0x142c4e340b593c6 0x385e2fd89609c03 0x38ea70ccacd1395 0x166205ac9e3016a)) (q (w 0x1442814e25838a 0x15f40af4e2f89fe 0x135c7178bb10a3a 0x33b44f586d70022) (w 0x1afc67b882b1602 0x273c4e985a113be 0x25842fd85f50bfa 0x178405a89d90826))) (q (q (w 0x15ac0af457d93ce 0x147400885a11762 0x2d426b86d71c5e 0x18e22d0ce1713b2) (w 0x152c71184e70916 0x564126834b06aa 0x17b4282819702be 0x14742d084450be2)) (q (w 0x2d400884d71c5e 0x14020cbc57d0dae 0x135c71744418882 0x1edc3f1457d8dae) (w 0x1ede1d38e3e8b43 0x14220cbc19706a5 0x1b5c5f147e38242 0x38de02785049763))))) (q (q (q (q (w 0x1b3c4e98e4106a5 0x19ba0cbc997032e 0x2dfa529c5a714a6 0x6f42ca4b7f8d82) (w 0x1bd42f387b69c83 0x27ac4f389df135e 0x1d4c3af87690eda 0x1bb43548c888f6f)) (q (w 0x17dc3784c898de2 0x1b443db8c889c8f 0x36940758bca9913 0x5625e5c53d14da) (w 0x166c6d9856f02de 0x19e421780150b22 0x444328bcb0c5e 0x22ea0b7c53d0012))) (q (q (w 0x5bc4ea80e519a2 0x1edc4ec8c890de2 0x122c390416f8da2 0x1bb45eb86a9085e) (w 0x274c3db86798a7a 0x2f2e0048e170da2 0x55c077851d1c05 0x1c941a5817302ba)) (q (w 0x445e586e90d52 0x5bc36887b70012 0x1ba20b7c53d13a6 0x29b46d986ad0b62) (w 0x5bc64d89d51797 0x14f436889d30f6e 0x18a4317842e82df 0x14f45368db317af)))) (q (q (q (w 0xd2c0b9815c9913 0x21946448679158a 0x24008853d02de 0x5be4e986d10f6e) (w 0x147425184c70029 0x68a0b9c5950b36 0x38140088e0f021a 0x5742b7809d069e)) (q (w 0x14ec29f801502b2 0x56600889d90a36 0x277c4f585e71c79 0x16540b9854f0ae2) (w 0x276428588bb0386 0xd3c6cc4c898da2 0x57c2bf825306aa 0x166c0b9851d0946))) (q (q (w 0x19620b9c0110b2a 0x31cc26789eb0da6 0x26bc2c8824d069e 0x119c230851d02ae) (w 0x383c0e581d503a6 0x5cc70289051262 0x5bc4f381591912 0x1b4400889d90f6e)) (q (w 0x38f20abc9cb13a6 0x35943a041598ab6 0x5ce369816f8e7a 0x65c7218157138d) (w 0xbfa05ac997016a 0x55e16d86c1066e 0x2baa0cbc0c505fd 0x1acc392435581be))))))) (q (q (q (q (q (q (w 0x1aa43598e2e8a3b 0x63c2d0831e9913 0x310e62187288b43 0xdb46b2c1b307dd) (w 0x380e16d82fe9b33 0x37c702c53f09d1 0x2d605a89e29c1f 0xe94721c1af07dd)) (q (w 0x392e26b8a8c9c93 0x34417484df0185 0x15a42c84e4d8216 0x394626d84e89c9f) (w 0x102a70ac0151c29 0x3512729c23d052a 0x276470a4d458c52 0x159c08a84409c2b))) (q (q (w 0x395613b863a8883 0x395e2b085671c29 0x396625184a50e85 0x340272dce2f0835) (w 0x340621f84d70ace 0x1c8272ec10d1511 0x121c72fc4e70d66 0x17847034e618906)) (q (w 0x1b5c3f686ef105a 0xab41b689cb07e2 0x23841d386cb18e6 0x279c4ef8905112a) (w 0x74c0e589af13d6 0x1d7c3b481a50386 0x16442c98d550ea6 0x398e0ea859898e7)))) (q (q (q (w 0x15fa639c53b18e5 0x11742cd8acd0386 0x271a732cd9f08c2 0x178459389d30f6e) (w 0x38d443c882d1c0e 0x277c365854f13ce 0x1db44d783a70ed2 0x27ac639853b1cca)) (q (w 0x31cc732875f1b3e 0x1b2c5bf4c738a76 0x279c4ef89af16ff 0x1d7c3b4876d13d6) (w 0x3e440c4e078ea6 0x206619c82db02ea 0x27ac36583a71c32 0x381c45d83391676))) (q (q (w 0x2cee2a7899713c6 0x2062732ce071599 0x153c73289cb0da2 0x20641da8e3a9033) (w 0x2cec4d781c7120a 0x22ec2a085910b36 0x265c4f18e0718e6 0x15a470089ca9033)) (q (w 0x279c4cb86a713d6 0x381c40c853b0b22 0x265c4f18c731176 0x31cc70088ba8d4f) (w 0xa140a648199c32 0x35ec0c7836d06d6 0x6bc7248d1f1b12 0x272c2b5890501ea))))) (q (q (q (q (w 0x1f943dc881302ea 0xcec440887b0fea 0x26bc36583a71c6a 0x1d7c3b689eb13ce) (w 0x24b42a788190ea6 0x22ec22c800513ae 0x20c0c1400598e6 0x238444a8543039a)) (q (w 0xfcc1ac836d055a 0x1d7c4f380b51c92 0x27ac1d3876913be 0x6bc4cb833b0ea6) (w 0x2d64f1876d135e 0xc4eb892d1ae9 0x5361b58b7c8007 0x1a4c17082870006))) (q (q (w 0x35dc6c48c4f0e5e 0x1fb43ed8a7714b2 0x1da44ef80b50fd6 0x279c37a83a70d96) (w 0xcec3a989eb0ebe 0x265c4f1876d135e 0x150c0de85928007 0x15f426b8cde816b)) (q (w 0x3e44e541758a46 0x82c5b6831b02ea 0x1b542cf85ed0bae 0x258c4e9863f139e) (w 0x1f6c52c8c4f0e5e 0xfbc3f587ed14ee 0x2d4470836d0366 0x1bd419d8003120a)))) (q (q (q (w 0x277c4d786cb074e 0x1da43b689eb13ce 0x31cc45d87530ebe 0x278c353897d000a) (w 0x14ec2c84003932e 0x278c4cb80050006 0x1637689e28007 0x1b544f58ceb13a5)) (q (w 0x178400286c50da6 0x2c044f184170826 0x5d61d3831e816b 0x2d64f180b50de1) (w 0x38920c1c6f113c5 0x38ec4f142858ae2 0xab425e867288b3 0x75444a89af0d4f))) (q (q (w 0x15bc482481983a6 0x145c27e8e150202 0x20642cc859b0a9e 0x272c4e38cd11176) (w 0x171441e8817159a 0x104c36784590c82 0x278c4cb8417082a 0x178405a88490006)) (q (w 0x278c0c1851f0306 0x2d45b489de816b 0x9d431d40b593c6 0x1abc2dd830b0307) (w 0x273c0fe86ef0d56 0x38fc2f085e312c2 0x11664f386f513be 0x25f436583a71c8a)))))) (q (q (q (q (q (w 0x1db470389eb135e 0x2d43a9875f0ed2 0xe4f189970006 0x103a05ac4dd1c5d) (w 0x160c376440f81a6 0x22562fe86f08a3f 0x275e4f1892d8ed2 0x274c59dc5f50ddd)) (q (w 0x2e844be86cb08b2 0x16242c78e0713d6 0x275c00287530ebe 0xc4f189970a3e) (w 0x1b0c67b400592c2 0x39433c89cf12fa 0x1bc40a08ca90bf6 0x142c02a88bb1032))) (q (q (w 0x20b43ff884908aa 0x171441b883d1602 0x105c20884130bce 0x190436b89cb0d8a) (w 0x1b544e986d313d6 0xc25b89c70823 0x147e4f1800512c2 0x258428f889513bd)) (q (w 0x11644be451f93c6 0x16242c78e071742 0x265c28f875f0ed2 0x1b4c4f586c50006) (w 0x278c00286d513a6 0x271c20889de88b3 0x11642c186f10bfa 0x12dc4f18961000a)))) (q (q (q (w 0x104437640058006 0x277c4e384b713c6 0xe0018005098e 0x2582002cb3313cd) (w 0x1edc72240038006 0xc3a989eb0d96 0xe4f18997138e 0x4ea208c36705f9)) (q (w 0x103a22cc8e101ba 0x3c418f440f81c6 0x160e2fd86ee8a3f 0x37122c7c5e10ddd) (w 0x2b7a33cc6190d7e 0x196c34147b781be 0x1ffe22484fe8d07 0x4f240cc4dd0a05))) (q (q (w 0x14ec27348e181c6 0xc56089e2932f 0x2cce2c0857c93af 0x275a5b4c1cb0275) (w 0x2b124ebc9e31c2e 0x1d243764ac58ec6 0x2df63ae86ea96db 0x13ac2738b33081d)) (q (w 0x25f2599cacd09ae 0xdb408781c308b2 0x2f3c4b1890506ce 0x20ac4188a7710de) (w 0x277c4d786f5000a 0x1da43b685e113d6 0x273c37686ef1b3e 0x36c44f386d913ae))))) (q (q (q (q (w 0x278c59989cb0006 0x275e29e84e688b3 0x2cce29e874d14e1 0xc3a5d0c21d0665) (w 0xd409e4c7381ca 0x12460a40358056 0x103a668c6e5008e 0x161c4d8813f0092)) (q (w 0x135c28185051cae 0x45c4f186d90dda 0x21d4002440f8006 0x24bc482842d179e) (w 0x279c22c8931021e 0x178420789cb1b62 0x277c6cf89eb0dde 0x1bb43b689af0ed2))) (q (q (w 0x337e4f180030db2 0x8944be8ab31975 0xccc1b3836d0a46 0xb64388870f13a6) (w 0x2c043c8886f19da 0x1afc30c882b1062 0x24c420989cf000a 0x1bbc2f08417082a)) (q (w 0x1db44d7876913be 0x272c36486d90dda 0x367c4f586f5081e 0x337c01a8db113ce) (w 0x1622c800313c6 0xcb409d80471bf1 0xe6c0e18a890342 0x56471f854f120a)))) (q (q (q (w 0x1461489d31c7a 0x277c36486f519be 0x367c3b485e113d6 0x103c4e586ed0dde) (w 0x278c36c8db113ce 0x34418740058006 0x15b4694415983fa 0x104e0fe8b56881f)) (q (w 0x1d5c22e84c116e9 0x54e1e78152882b 0x140428184451acd 0xa4c33344178dc2) (w 0x11661588ab68527 0x1752333c6e3065d 0x1b8422349058db6 0x116a4d7c5d70bb2))) (q (q (w 0x2b2a4e7c47d0a1e 0x26624e9c3af0766 0x3ac1874ab38b3e 0x179c21a4ab785ca) (w 0x1a4c345831e886b 0x1d6c0e383c896eb 0x5400c885a8793 0x57265dc8c9001e)) (q (w 0xd2412d415d869e 0x1c94390827519bf 0x7c1ed89ce99d7 0xbf438982ff0e22) (w 0x22f645e82fe99ef 0x347e36e84dd1b0d 0x13aa694c15d033d 0x2aca6b3c6ad01a6)))))))) (q (q (q (q (q (q (q (w 0x7842084ab38bde 0x1b5c5d7441183ba 0x249452a89209aeb 0xfcc59883650736) (w 0x77c3fa87e507ea 0x1ac48e4d7783c2 0x24726bdc2ad1112 0x30a44a04d878bf6)) (q (w 0x22044b18c4f127a 0xdb46bb83ad10e6 0x72c0e188d511f2 0x4f409d8d7b034a) (w 0x252c4a989570dea 0x24a43b4875f0ea6 0x24d26bbc0c50eda 0x43c49c88f91b6e))) (q (q (w 0x313a6dbc1df022e 0x2cc41d387e51102 0x30a44a08db7124a 0x24726dbc1e103be) (w 0x21344a086d51676 0x252c3a9895703be 0x1bd46db893d0ed2 0x1da43a9894b12ae)) (q (w 0x24e408b89249b6f 0x36dc3af89529b8b 0x35ec3b4894a9b6f 0x35ee3b689291b6e) (w 0x502208c6c10821 0x37e66bd8db78386 0xab45968af71b89 0x255c46a888906da)))) (q (q (q (w 0x1d4c0e581d31296 0x7840ef81a50ed2 0x23e4078876d1252 0x5043af89531bf2) (w 0x22260628d771af6 0x2bde3f58a7718ad 0x24e4596c50b1269 0x44c09288af1aef)) (q (w 0x358c1a880b89af7 0x86c10e825b1002 0xb944a281db03ea 0x3b440040b98db2) (w 0x35ee0598d7b1b8b 0x188e6bb81250c45 0x2d5a6fcc5f51239 0x2502311cd7b0c46))) (q (q (w 0xefc6c24d7b9bf2 0xdec06c8bb49b0b 0x31944a28b9314aa 0xb943118db103b6) (w 0xccc10d8dc50db2 0x2e4c172837b176a 0x31940ed8a551b62 0x24744a286d90c46)) (q (w 0x24740fe80b89b8b 0x37145cc830d0616 0x188c52a8c650666 0x172a05cc6d905ca) (w 0x78c0ef86cd086e 0x23e41cd8bd08c47 0x20ec43e8bcf0e5e 0x78c0ef86410b8e))))) (q (q (q (q (w 0x29526e2c6c90dea 0x20ec08b887d171a 0x19046e285c71272 0x252c6fc89410d8e) (w 0x1bb42f089290ed2 0x78c0ef86ef191e 0x2e445786d905ca 0x254c6cf89570dea)) (q (w 0x108461d40b99b62 0x33c4590870e94ab 0x171a5c6c93d0c32 0x29542d54dc58c82) (w 0x302252ac1e303ba 0x4945684c0981da 0x2e605c894e95a3 0x2002700c2e518e5))) (q (q (w 0x3022400c0d101c2 0x6ac1f74e0785ca 0x13340e980aa9c2b 0x386629e8e4a9c2f) (w 0x1784712c6231269 0x76c2fe8c029c77 0x295449e4c038ebe 0x313c346891d0bf6)) (q (w 0x16cc1c28929074e 0x20b443e8c031296 0x250471d88371076 0x1ab436a89570bc2) (w 0x1d7c6cd8d9f0de2 0x249470c8939128a 0xc3a2d9c94f0172 0x2a2447c4a558d76)))) (q (q (q (w 0x4ea601c0f10202 0x23e403181c31002 0x249407881011806 0x1d7c4a748018172) (w 0x253c5668d7691f3 0x16ce2d988af11f2 0x23e62f88e251281 0x2e8a601c1c10811)) (q (w 0x171a6bbc6510db6 0x1b1459d4d339a66 0x2e449286cf1282 0x1f7c3974e25923a) (w 0x35b62fe8d6c9c7b 0x24722c7c6d70b1d 0x367c4ab4e3f8bfa 0x20ac58085c70c82))) (q (q (w 0x250435f86190b52 0x17ec2fa894b127a 0x247437785e10bfa 0x254c0f181dd03be) (w 0x391636b8e250b66 0x1bc472bce3b1281 0x399658086ed0daa 0x8842f08dcb1281)) (q (w 0x1864732882b0b52 0x39960f181dd0d7e 0x24f2733cd8716b1 0x16cc4a98e671cca) (w 0x39963b68e451272 0x2d62733c1d50815 0x38fe732894b1c7e 0xe9c19288011239)))))) (q (q (q (q (q (w 0x7840ef8d9f12ae 0x24e471280b9124a 0x200671f89291c8a 0x22bc07c833b0641) (w 0x24940f081df1002 0x391449c8e250172 0x395a400ce3f1252 0x1d4c3754e579bf2)) (q (w 0x190459389409ccb 0x1cbc37887691296 0x38e44ab86f5074e 0x1f9441d88811cae) (w 0x38fc49488010fc2 0x16cc4a980b9124a 0x2e672289391c4a 0x16ce37786af18e5))) (q (q (w 0x20060f181df1b89 0x105a05cc0b9129d 0x38960e18111184e 0x38fe49e861919e1) (w 0x26be2ec84a1135d 0x37c181837111a9 0x1b040ee81e1018a 0x13a2722c0b91242)) (q (w 0x2e449086c11652 0x13445778e4514b2 0x2e449086c10f8a 0x111a594c1e103c6) (w 0x39a62eb8e578956 0x2ca41b88e0511a9 0x1f142688aef1c8a 0x78c05c89210d82)))) (q (q (q (w 0x18644a54b2983c2 0x17ec2fe893d19e2 0x2e449086c10bc2 0x20b448e86ef1c0b) (w 0x248419e84109cd7 0x1b0471f44118172 0x266271fc0b91242 0x2cb44574e6d9cd2)) (q (w 0x381448e4b299652 0x255c3698e6a965b 0x2ca6594894f0dea 0x23e66b785e111f1) (w 0x1b544ab88011281 0x188c6bd48018da6 0x200437789350c47 0x35be4a78b29106e))) (q (q (w 0x1dac4928b5f1251 0x38ec37786f10db2 0x23e44ab8be51282 0x24840ef8d6f1296) (w 0x2ca441b87dd0172 0x2d6449448f9929e 0x1b4c492895716be 0x23e42f086ef0db2)) (q (w 0x77c59487dd129e 0xc0a47cc0b91242 0x9dc31c4b2986b2 0x1d7c3784d6f8922) (w 0x38ee47c89531af7 0x152c71186b309d9 0x36c44a94e6b91aa 0x10847354e6f91f2))))) (q (q (q (q (w 0x31406483590c2e 0xc0417e8cf10b56 0x20fc41b87d9105a 0x24f44a086c317fe) (w 0x77c2fd85f5126a 0x24840f181dd03c2 0x178447c89530172 0x3145944cf19c76)) (q (w 0x108430b84eb0e46 0x1f6441685ab0b52 0x2004361883f106e 0x24f44a586a90d5a) (w 0x1d842fd85fd0dda 0x78419b8929123a 0x2e449081e303ba 0x38ac37648018bc2))) (q (q (w 0x16ac06288890842 0x20dc3ec882d0602 0x22bc3618bff107e 0x33c449a893d1282) (w 0x7840ef85fb0bea 0x2e449081e303ba 0x39bc49288010bc2 0x247447c89531c76)) (q (w 0x147464d4801929e 0x128c2cd451d8a7a 0x341c6518c9e9113 0x25140ed874f0786) (w 0x9ac31c474f8dc6 0x1bac2038ce30bda 0x1bfc6bb8c9f0e9e 0xf0c651894503b6)))) (q (q (q (w 0x1b44492894f0eaa 0x1b344a086c912ae 0x188a0edc8010d8a 0x38fc49a882b1602) (w 0x1b1437585e10bda 0x253c3aa86cd1282 0x254c40086c912ae 0x37344a541db83b6)) (q (w 0x2504362875503b6 0x253c36489570d9a 0x1d446e641db9002 0x25046fc894e8c47) (w 0x24d23a7c8010d9a 0x21b44178e3f0bd2 0x252c34a893d12c6 0xd9c36689410c46))) (q (q (w 0x1d3c375874912a6 0x253c36489570d8a 0x24a405c89211002 0x14422341db83b6) (w 0x13c410e8ab3065a 0x1cec32e86d1124a 0x1b344a081db1bc6 0x1b144a7874f0dd6)) (q (w 0x247440086c912ae 0x24742fe835283b7 0x2252311c1db1272 0x314275473b8ed6) (w 0x163c49c474f8842 0xd4c49c458f83b6 0x38a4702475183b6 0x1d544a989290822))))))) (q (q (q (q (q (q (w 0x76c49c8acd0e92 0x275a208c91d0ea2 0x38142d589530842 0x1b1c2e38837105a) (w 0x1b0c20889570c82 0x17ec2fa893d1282 0x77c48e858f0ea2 0x2e449081e303ba)) (q (w 0x24e426b86231296 0x1d3c2d5441183b6 0x20dc3ec882d0606 0x1b1c1b285c7107e) (w 0x255c49486c30c82 0x1d243b0893d1282 0x77c56685fb0bea 0x24840f181dd03c2))) (q (q (w 0x1784311894b0172 0x24e426b835511aa 0x247420888af03b6 0x148c38b893c83bb) (w 0x13ac27485fb0842 0x24840f18e45123a 0x76c49c84d70172 0x252c2f08411115e)) (q (w 0x7860ee89530c46 0x7843ea88311659 0x37120f0c1dd12a6 0x38fc2f689410d8e) (w 0x1f3c3ea8b011062 0x188c4a581e303be 0x361c5c641df8bc2 0x77c72284e90a46)))) (q (q (q (w 0x24a433f89570dea 0x7744a986c103c2 0x252c05c89210bc2 0x76c49c84d70c46) (w 0x1b5c3778411115e 0x50205cc1db1272 0x131c34441db80d2 0x150462141dd8c5e)) (q (w 0x1b9408b8bae83bf 0x74c266859883c3 0xd5626b8c9a83c7 0x1ea45ec4411818a) (w 0x2e605c894e8b1f 0x3952002c0051175 0x1b4c5b646238922 0x1d463ab8cb68e93))) (q (q (w 0x3622400c6d51681 0x121473048af8676 0x235636a8b2a9177 0x2b4247cc6e51be1) (w 0x181c4e7491d8dca 0x219629a88649243 0x33b23c2c0c70f09 0x1b444a449258bc6)) (q (w 0xfae0d583ea9253 0x278249ac5e914c1 0x1b9460a49398dfe 0x25060088dac927b) (w 0x10524a2c33b1c91 0x1d3465f441588d2 0x11ce23a84729293 0x33224a5c2b11ca5))))) (q (q (q (q (w 0x1b8c612494f8ece 0x255e35f8b9092a7 0x17724e7c2ab1729 0x5622ecc5d90d56) (w 0x1b1c492415985d2 0x249626d8d408bbb 0x345a4f0c6d918dd 0x1b1c6994a6183ea)) (q (w 0x2ca66b7818495a3 0x1baa180c1f10601 0x17f45be4b2b8db2 0x1bc42fe895e965b) (w 0x358c35e4b6d8eba 0x2e462458728971b 0x1abc61d8def18e5 0x2e5607286ed0d5a))) (q (q (w 0x8f260ac5fd1655 0x2e3c2e34c258bf6 0xdc2da842e971f 0x31be3668a249887) (w 0x1674651c4370b89 0x32fe50a8d20996f 0x3326031821b0481 0x13a4671c0ed1ac1)) (q (w 0x1f4e07087d299db 0x282a678c1d50281 0x258a683c9a90da2 0x1aec69f4d2196aa) (w 0x3c00c885e9a67 0x1652450c8a1002a 0x357c1f648899112 0xe9c36582db1a83)))) (q (q (q (w 0xa6c1398cde9abf 0x68455c817f0302 0xc7401e81048303 0x27a44924105863e) (w 0x14c28041a181b2 0x124280429b809e 0x46c20b431d808a 0x27a600b800b0ad6)) (q (w 0x16a423d861d1595 0x1cb223dc0b90b56 0x67a55cc6fb0aa2 0x155c5654cdf838a) (w 0xfb26b0c0b90aa2 0x3a6b7c8730fea 0x1c826bbc4c90986 0x2df26c3c9d10c6e))) (q (q (w 0x2e40464b7d8dae 0x2f6e05c8bda811b 0x3002624c0b91891 0x2e43b94c018172) (w 0x1e05c80068ee7 0xf6a3bbc0b90eed 0x2e43bc43db8172 0x1dfe05c877e8ef3)) (q (w 0x307a3e3c0b90f8d 0x2e43e44c1f8172 0x1f0e05c87c28f93 0x91a3c5c0b90f15) (w 0x2e456542478172 0x3de05c80f69597 0x274a6c0c0b91b01 0x2e445e49d38172)))))) (q (q (q (q (q (w 0x2e605c8cf6917b 0x2e7a67bc3ad1c85 0x17ec5604b9f8d32 0x2d3636b8b4c9b13) (w 0x36b6031821b0485 0x37162fa85fb1421 0x3736323864b1445 0x1f1a6f1c75d1829)) (q (w 0x1d7444a4def8efe 0x8742f785d68ebb 0x1b5459d48958b3e 0x37c6035823a9677) (w 0x8426fcc06b027d 0x116a108c7c30f7e 0xddc5574e0587b6 0xecc71e8b5a955f))) (q (q (w 0x140a714c20d0c9a 0x38ae26f86e5023a 0x8f25c8c4891721 0x166a71dc2430052) (w 0x79c5c54e3f83aa 0x1ab408b83309717 0x20742944e438d76 0x1124280481d8f2e)) (q (w 0x7c3dd4e45882e 0x28a724c2fd05fe 0x394e0328ccf00fe 0x395612482530729) (w 0xcb4198821516c1 0x2ac45234b618db2 0x39ae1d2831f1cc3 0x25ba5d0c6e31741)))) (q (q (q (w 0x3e418f4e6f8bea 0x39c616d86d10672 0x39be1fe8e6f0de1 0x39ce51682cb12dd) (w 0x39d64d283c31471 0x1c8a73bc6e31129 0x28c273cc60f0c2a 0x376c6df4e6f9cde)) (q (w 0x36fe0728dc7061a 0x39ee2eb80530ba9 0xcca3f1c4450fc5 0x4246d04e7d822e) (w 0x4fc05981409cff 0x3a0e11c896e9d03 0x3a043fd810d1b45 0x95418a8e83027e))) (q (q (w 0x28c437883fb04b2 0x2b4c4d247fb87fa 0x1fee1fe8a310ff6 0x25bc6d1c0691b2d) (w 0x296a3fdc3fb0ff6 0x19045874a5b8dea 0x2c3c5858a38961f 0x28841fe839b0542)) (q (w 0x39d2741ca311cde 0x39ca73ac6cf0d8e 0x39bc5108e751d06 0xff41fb8e79146a) (w 0x3a0c2f18e729d07 0x39c2739ce6f1442 0x281c37a86411c7a 0x1b4c36b898b1472))))) (q (q (q (q (w 0x16ec37589a51552 0xb2c2fd8b2b145a 0x184c307825904aa 0x11b43fd8cbb0736) (w 0x288473a846308d2 0xfdc73c8a351cde 0x28c47398a1507fa 0x135c3ff43f792de)) (q (w 0x1bae36b857d07fb 0x2b2a3fdcd3d0b99 0x1b4c39f46218c42 0x42c09d47558eaa) (w 0x377c1984b2b81a6 0x38c6784d3d865e 0x18443aa8a309bbf 0x1c821fbc3f70c2a))) (q (q (w 0x1d5630786150a7a 0x38f651a8767146a 0x1f22737c7610ea9 0x10d422d82610682) (w 0x143c21185a912c6 0xa0c4168a591602 0x1864425884914fe 0x167435f884d161e)) (q (w 0x12f465f8bdd0ce6 0x1bc44fb85e10bf6 0x1814236846908c6 0x1bd432086c713b2) (w 0xb2445082a11462 0x38f4231846d08d2 0x28e44b782cb145a 0x17ec1a9426187ee)))) (q (q (q (w 0x9843b68a308683 0xfde0eb859a84c3 0x118e51a8e2311dd 0x2a8a234c1ed0b75) (w 0x2f82236c6e109ae 0x2884518884d8daa 0x13c603426184c2 0x18442fa8b409143)) (q (w 0x2d0651886d50c26 0x2d0416985f11001 0x954308824f1462 0x16ea2f8c2610c26) (w 0x96412a8a151552 0x118a308c6130c1e 0x275a231c36706ca 0x135c665480189ae))) (q (q (w 0x140a5a0c53d1553 0xd642314bdd960a 0xc2a231c60f0c2a 0x14fc68d461585d2) (w 0x32fe71c8a30980f 0xfb268dc1230659 0x178c5874aa19542 0x1d7c5168a35161f)) (q (w 0x5e41cb4e3d8ed2 0x8cc0a0830d0e3a 0x93c2d980e5151a 0x1ab4378826104b2) (w 0x2e20bcc6ef0d5e 0x1bd43608e350aae 0xb6c19b89d90c0a 0x173))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,548888),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(17,128450877253388956818538501),(18,7674638256168252850309),(23,125355601207437),(26,108312164221061),(31,108203214755541699262603271),(37,113260906135695),(66,4462669916623847844076646281920645),(70,389300641935207681905832873525591345864708),(88,129660319644891343849947155),(90,1108007568822427783),(92,34897589152129952685657767028335538475315952238598),(95,100067639189659),(96,767558489956258394258014412822),(121,93696104730989123407650835),(123,14647012062339038109700),(130,421996328048354498179238603032272612556818),(166,114852565098911132782436397),(167,1270082716897075218),(169,77078245219249011094184093),(171,93091900089111838659616788),(172,1031423831812808851),(174,981889732597473426),(183,633902378359595187678180262094),(185,633902378359608698477062373582),(186,767561212105432901075004178454),(188,75264303285659940846641305),(192,318541185977412686956187226029941211709588),(193,1135039063399170237),(198,5760439563852157033776580529463316),(203,93092785762510957781098546),(204,1376313),(208,12148088979),(237,761196308224704645),(238,9445872508951737245872),(239,1153060606586618016),(240,122060220588185),(241,1153054010657415313),(249,1315106069726666756),(256,99517413433477),(259,8412530547011919970436),(260,1026919682631049348),(264,32038674285319895036256262),(265,1324114368627269638),(272,107598678099293235598630948),(275,819750800968704134),(276,1035923583082487942),(277,1035927981531652230),(291,1806001728584532012),(304,15772164273),(307,1026919682966593668),(311,108313439240333),(312,77380587534779238151790760),(319,86441664311034065799340054),(320,108203214755541699464142895),(322,1153061706299334801),(325,126941269622481847775969294),(329,1144046262788145329),(332,609136625549358428175966994566),(333,122060220457095),(349,72845455265533977341075596),(354,8892384591956164354210),(355,72845455256526777146785932),(375,9335097462319832473764),(381,11363464596172608667668),(384,762606126775057607192802918405),(386,136905774579798),(397,11437260579666835849238),(398,122060220211335),(401,14093623317),(406,104465886920854),(410,1107989974220185750),(416,136904567349417),(418,968378385771675798),(419,126035017979635242799349786),(425,16712007895),(426,16980304020),(443,8633945525139679756445),(445,8633927506343123763357),(447,9335106447525364908189),(451,9445881521099733713055),(457,5152281742740121736583994464714894),(472,115457101795695840444506143),(477,8633945526239057166495),(478,9408893426020367302818),(482,869282149525799048),(484,1148536115432800415),(493,1842008532686258180),(501,26296534901074886576562205),(507,1153042464846127249),(510,9076834034239615385734),(519,9445881522749001572559),(520,16980303893),(521,1031424932129874068),(522,9408974517204690960591),(523,8523395679379461947524),(524,887298196832829572),(525,896305396087570564),(526,950348591616016516),(527,124804368744580),(529,107599010100150317097787465),(531,1747438441694011396),(535,125358017388676),(538,108203214796074095909396553),(542,12027664488512367419431),(544,118211392774279),(547,117661570228358),(548,126457663250566),(549,126458200121478),(556,8633945523490613698722),(557,15053020595190753755202),(559,923326993851793540),(561,129196978839605),(562,932334193106534532),(564,1062977070778040357),(565,986377388634980484),(566,127008022716569),(567,119860593524899),(569,37783433336941040001228877),(573,32519705027659348935003224510071125509804759826468),(576,128452353245149422426816524),(591,126941269766614630185615374),(640,122060220711062),(643,3121521),(649,14093884498194169970782),(650,2474681780119004701627357191184404),(652,1144052860663341242),(654,140754468438164),(655,93697322468302865973043250),(668,1139531116677685405),(698,9150553446643297149060),(699,9408830389920510238877),(702,136904097587335),(705,136905708314793),(711,13245334269153927553118),(720,19608019637851744244579809760379093014),(729,1121523862712123545),(743,131407277514886),(748,1071984270166769830),(750,13208440776058035019846),(760,15772475569),(776,1058473467928977508),(778,103366241058963),(784,20771479616327491572077834781940203566),(785,138554573168781),(787,13429734148748914294828),(796,1080994217999302828),(797,1135039063399170220),(798,1135037413527748780),(807,13503584176538181550126),(812,633902378211998707192077582498),(818,1080995317645164718),(819,1040435979809603750),(820,1144045712428351662),(828,13171538280711226884156),(831,17114800321),(833,77380144848956864486310063),(851,111225344864159680946511889),(885,1121522765952377038),(900,9076816018191838306482),(901,1144052860663316666),(907,2535581006341135292622127065735221),(921,1720444884026638398),(922,314470018906806646048475709472),(925,136905372475561),(929,1153061708313116862),(930,7896021713497137275014),(932,17114833145),(935,14093426709),(936,140203907580111),(938,17181941995),(942,139104932995241),(953,1751936540138848260),(954,160632552899383761503378287184471839129619),(955,1769950938648330244),(956,1787965337157812228),(957,1153027620096827559),(958,126033025614159698469126149),(959,1823994134176776196),(960,5213203265182545509298726564601992),(961,5152341176556097516216211867877524),(962,124824616379946375282081811),(963,1032479775975929095683020595220),(964,103670074928321627548999702),(965,1751958533056086060),(966,3514653),(967,11843318661460032880688),(968,124826092412252981700476978),(969,3318029),(970,124826092160020613624643610),(971,14352044320389790793794),(976,127241508693904909555367944),(977,3514649),(978,3547417),(979,3318043),(980,3137895),(981,3416349),(982,14130777986341454708796),(983,1134991228737126452),(984,3547421),(985,1153027618216861757),(987,120960708747417),(988,3547423),(989,30225580658762184805892100),(990,3252517),(991,3252519),(992,14942340130748496445506),(993,1783483730447679532),(994,126035018231867610875183154),(995,1819512527466643500),(996,1842030525603495980),(997,127243944051482240049889330),(1000,125908846542981),(1001,815239503753126021),(1004,3547445),(1005,3383607),(1007,3137847),(1009,74357461301979076927676551),(1010,3547447),(1011,13758922900),(1012,3252551),(1018,3547457),(1019,3318109),(1020,633901773306272447823716139170),(1021,7261652348470038079608838326902822),(1022,3449161),(1023,74357424408490929508958342),(1024,16980304068),(1025,12950091770787864870978),(1026,14610298737421724516418),(1027,80273342496875),(1028,92368775725188),(1029,1026900988382969956),(1030,729663412976517192),(1032,3383639),(1033,3449175),(1034,2941271),(1035,3514711),(1036,1108007568822427798),(1037,140751448309855),(1038,32039965719552235623956508),(1040,864771401797632064),(1042,96718234826099057001496593),(1043,1134987379439861884),(1044,1143994578694602878),(1046,3416421),(1047,3449189),(1048,3481957),(1050,2535603293493525574025291447631910),(1052,3449191),(1053,3481959),(1057,2271899778577775274351287710793772),(1058,1080944183911415920),(1062,16711999681),(1063,3481969),(1064,963850593599782998),(1066,1148539965535690912),(1067,819735405523927094),(1068,1035908187637710950),(1069,684627416702812184),(1070,810728206269186100),(1071,657604719426961424),(1072,80273342496840),(1073,38388006967746293205008422),(1074,140754468872411),(1076,1126035161940942995),(1077,55313964661118766353457176),(1080,129359674799147903906914324),(1082,3137893),(1083,38884340957047103400135936313234882695),(1092,140752254001312),(1093,7084373967159050666048),(1098,9076870067985376010409),(1099,1134992872366907445),(1104,91819959591047),(1111,11437274089914821238809),(1117,140754468610253),(1118,3434472669205577010997255577311419462680887300),(1130,9224493560170953719986),(1133,810733703222796349),(1136,84122706968709),(1137,8412530547011919970441),(1148,118210789040263),(1154,9408911461862038323398),(1155,711649014467035166),(1166,968374537145360519),(1168,15053034108739421585474),(1170,15302303891),(1171,136354073264332),(1172,93694961046367352297766943),(1174,16712081577),(1175,7268841412844082880644),(1177,1116993323170717828),(1178,111225787599526599590420497),(1180,9408969986663605567636),(1182,968382783818088601),(1184,1121522765482082451),(1186,11806208974138932191257),(1188,1148557009308385490),(1189,77379812613877415105822880),(1191,9335106449724992143505),(1193,70428452356703584127434902),(1195,940942028867007175288410374204),(1201,14020088513050473963580),(1215,8560329705973257527462),(1227,14094540996),(1228,8560329705973257527465),(1239,71939646596776409890603142),(1240,14094540948),(1252,1148546562806874247),(1254,9445872513899875238061),(1255,309520072839492420532810653728),(1256,77380587633869427754893516),(1257,2576128490155799620174094440783916),(1258,1153060608935755924),(1259,16980263108),(1261,8855301951524280041616),(1262,2576175538829464527169595507990557),(1264,5152348602382944499075917903282326),(1266,136349240836228),(1268,127008022716563),(1270,77077654900915705845399702),(1315,96716463916146683877253149),(1316,76473782579684604398510133),(1317,846776247090651269),(1318,14093884498194169839678),(1319,14093884498192558907423),(1320,1148538865218756768),(1321,2353039321721917269672125079879748),(1322,116010624778388),(1323,1148536116574019782),(1324,3416445),(1325,115457101809206640602046526),(1326,92369245610118),(1327,1153061708313116883),(1328,9334921796642577686697),(1329,837758051981418645),(1330,544759509646406076895413289100),(1331,93696289450634738238152726),(1332,7748648029807043665453314189025305),(1333,136349710622855),(1334,1153060608667254932),(1335,93694961032856553415680031),(1336,1153061709319864540),(1337,140202162667670),(1338,140202162249881),(1339,3383679),(1340,3137917),(1341,139104933036225),(1342,689133764974657566),(1343,2576175539736601708340871393149008),(1344,762606125262424593148619759641),(1345,141303955292224),(1346,1153060609405583580),(1347,6752265019837868286089),(1348,87421443293320),(1349,108203214782563847118823494),(1350,120960373399705),(1351,136350246895646),(1352,3121473),(1353,17114833084),(1354,689133215487098910),(1355,2352974934330993490893130210467860),(1356,77380661420849022000488638),(1357,1148518522240098454),(1358,128105990357056),(1359,15347983837391013412896),(1360,11400380605617169432624),(1361,1108003719927292057),(1362,14093884498194169970750),(1363,1148557009912430780),(1364,14765711493),(1365,14093884496543291547703),(1366,3137857),(1367,77379886400854260035371165),(1368,2629943),(1369,1040457421293019305),(1370,135802303979668),(1371,100617461989533),(1372,14093884494345342246999),(1373,93089686457302246463143956),(1374,92369245610036),(1375,14130714927699797540944),(1376,16712007863),(1377,136349710721076),(1378,1139543212245614780),(1379,1143998427991883828),(1380,13171484234767120597040),(1381,262470492037476332793191841836),(1382,17181909207),(1383,17180573768),(1384,314470019275912684102266372134),(1385,17181909175),(1386,103366241001619),(1387,12617949331),(1388,9445818439365111021737),(1389,846776247359185044),(1390,9445872513898734166197),(1391,14765711508),(1392,1035926876180766772),(1393,855784545856962695),(1394,1153060609606459549),(1395,139654620700759),(1396,9445881522749001416894),(1397,139102315061396),(1398,1053947328648847525),(1399,3416373),(1400,1139511323186667653),(1401,855784546259771542),(1402,9408893424920318804130),(1403,11843381719550256488479),(1404,810736453880905780),(1405,963858841211682880),(1406,707149264204234888),(1407,118210788843670),(1408,3383655),(1409,14093884494344268505150),(1410,116010759012502),(1411,1153060607727632589),(1412,1148518522240155798),(1413,17181958393),(1414,1153061706299334809),(1415,314474553264290111771061502000),(1416,9445786922414660690080),(1417,9445818439365110866080),(1418,2576175538829538215070548445495328),(1419,968374537145335958),(1420,968374536138596406),(1421,9371635123209427206198),(1422,11474167581912007639072),(1423,3121461),(1424,3121509),(1425,11400650854583918886972),(1426,2535603292888287675761057945911316),(1427,16712007911),(1428,594282856124500891624589729940),(1429,118208238657683),(1430,1139547611433148585),(1431,21104030021515892747557267085877198886),(1432,93696436785893249061896230),(1433,17114833132),(1434,314456417236916848212670988320),(1435,2576175539735826751411898984890400),(1436,8855473082259450224692),(1437,16711999657),(1438,11474437830878757224508),(1439,11843372712352948125756),(1440,16980304005),(1441,9445881522749001547998),(1442,314473645684251975838515740710),(1443,1144014365272825887),(1444,623994323983129723818510745796),(1445,9335106447525834768546),(1446,139104932995287),(1447,623994323983129723818510745733),(1448,93091568025198314727579684),(1449,15385147574505182167100),(1450,107598936367221066481573924),(1451,100617461989524),(1452,16712007873),(1453,93696104730989123407880230),(1454,93696104744503220824875046),(1455,11437553318590417379366),(1456,616564868735153834017265303702),(1457,74355948353677314230747160),(1458,14020097521899197399100),(1459,633898146528692003996467200157),(1460,86321931665556),(1461,8855464076159572877366),(1462,1139547611097202752),(1463,2352920464969264934159934936088608),(1464,2352920464969264934159934936055828),(1465,633898146676441616215547707565),(1466,11437508280944943357974),(1467,1148555905367113890),(1468,2535603292888877994092713793224736),(1469,309521886043632799601534566432),(1470,1139547611097530583),(1471,38388006967726499579748405),(1472,5192920853161189796119410466226348),(1473,67102393593621030745907350),(1474,1080989263283986504),(1475,103366375415972),(1476,130870573684138970530070566),(1477,8634116660276118233255),(1478,9224480048822248685746),(1479,59489240650539215899052608955766726694),(1480,1153060606586691772),(1481,8633945525140149616802),(1482,9445854490151758397593),(1483,75566055071195379098968221),(1484,103366375415941),(1485,99517749108884),(1486,819754092590473241),(1487,1720444882952634419),(1488,1040432131183288470),(1489,9445881522749001547966),(1490,1044961022799282309),(1491,62870046267194771252543621),(1492,63475173286816934754680979),(1493,963854442091814998),(1494,114852565098911132782731356),(1495,135254830145686),(1496,136905372795095),(1497,114852565098911132782338093),(1498,76169411045732989051043988),(1499,314474553079800153585719427120),(1500,160950945523586523114898718742),(1501,990910129481449631),(1502,1144031961552592921),(1503,1044961022799618212),(1504,14765162565),(1505,3002106140506260349597222644973585),(1506,990910129414660256),(1507,14430011540),(1508,96718677547953526690521113),(1509,77380587629359780276625556),(1510,11806641322452408827960),(1511,14093884498192089227295),(1512,9187334333253817720985),(1513,9445818464106941358256),(1514,1144046262788087982),(1515,1139543212782297220),(1516,14093884496544566927454),(1517,2150128559605231334346751075393563),(1518,9076798001592157913238),(1519,633898146528692006745246269599),(1520,16712122561),(1521,136905708413160),(1522,16712081639),(1523,1144019871287582878),(1524,1121523316177813670),(1525,963857191877664901),(1526,16711868609),(1527,13171538285660035973180),(1528,9298023809294114586780),(1529,1108003719927685318),(1530,118210789040275),(1531,1117010917370028164),(1532,1148555358362935479),(1533,139654620749947),(1534,1107994922022486151),(1535,13208332683068834390054),(1536,314470321470415540720478142508),(1537,9445602264933595340953),(1538,9076834030390988685449),(1539,14429888669),(1540,99517749076101),(1541,815239503753060485),(1542,14093884498192089145375),(1543,13171484235866900856880),(1544,633896029395829624506663829661),(1545,108203399286036679835312198),(1546,1153058409979240617),(1547,1153054010657857696),(1548,1153039716066787487),(1549,1153054010188095648),(1550,1153041915559805085),(1551,3189150858733424164177580376726053472253952017),(1552,824258248953725061),(1553,9372081014208897974367),(1554,9187509969790390550692),(1555,87971199107205),(1556,16711999717),(1557,633898146528692003997742284960),(1558,93696437024583479422345241),(1559,139104999710908),(1560,633896029395852146353091379345),(1561,1148524020133937318),(1562,103366240837765),(1563,1080981565830127687),(1564,9076843046387410083975),(1565,115461875736729),(1566,2576175539736601708340870654853168),(1567,124806717800596),(1568,118210654806169),(1569,128106796458149),(1570,1067447680156934276),(1571,314474553190408551085203972127),(1572,3166850113202627131669033295454382120826470417),(1573,9445818439364506919072),(1574,1040432131183132807),(1575,14093884496544566927422),(1576,8855256897381701705751),(1577,886400735498763035596462563366),(1578,67102393539577835217404049),(1579,14093884496542821785631),(1580,9371810785588952809630),(1581,314474553190408551085539557407),(1582,9298023808193663434908),(1583,1031423832416747653),(1584,140752387833937),(1585,1108016912255041711),(1586,1107986125795221654),(1587,2576145825245690521095919175467039),(1588,626473528607483721824894992534),(1589,108203214782563847118823462),(1590,1040435979809628310),(1591,136354877857879),(1592,963870386419851397),(1593,99517749035161),(1594,100616455241791),(1595,100615380787239),(1596,1157547710049599624),(1597,1157546610537955464),(1598,15975173135897138167840),(1599,14130498728526183006240),(1600,96718751334932020552007711),(1601,1107986125593821247),(1602,63777589254200074196631684),(1603,77077654900917355112841366),(1604,138003609215111),(1605,117659019059225),(1606,1148524020133961878),(1607,16711688375),(1608,16643711001),(1609,77379886400854259901153439),(1610,1121500773102297223),(1611,314470925933343368481358725158),(1612,118209782243481),(1613,16980263060),(1614,9445881489758954578080),(1615,9335106449725394895010),(1616,1135011022027219100),(1617,886400735498763035597200875593),(1618,9076870068535266418886),(1619,115458654150789),(1620,135800424702085),(1621,314474552120375782775898505247),(1622,1153054010657964239),(1623,9297978754048064987190),(1624,9298194926832661831741),(1625,1134992872836702269),(1626,1148518522441425049),(1627,886400735498763035597402202185),(1628,950367834143244420),(1629,981897982155882520),(1630,633901773896658357116427010258),(1631,17114685672),(1632,287228385649131817761157406740),(1633,6198858197875379323026),(1634,6752319063033396625460),(1635,9445602261084499468448),(1636,8560113501852780404871),(1637,14765670533),(1638,103366241173637),(1639,8633945523490613641361),(1640,968374535467376775),(1641,1130538760830238870),(1642,968373436358566035),(1643,93696104730989123407626259),(1644,93696104825568014184669206),(1645,887303695062114436),(1646,125358017388709),(1647,8191070525740255682702),(1648,120960373399709),(1649,896315842521899142),(1650,120960373399685),(1651,981897982156210240),(1652,13577871053491706593360),(1653,633901773896631326170330546338),(1654,8117513257767505510534),(1655,435807185773826451725500874887),(1656,106113140949128),(1657,115758115495227372037423126),(1658,107599010140684363347304516),(1659,96718751334932021088870425),(1660,1711506404651393084),(1661,14020097521898996146236),(1662,15302434957),(1663,14020088509750529450013),(1664,15503909071),(1665,1117010915759415428),(1666,14093884496544902029359),(1667,136353804632183),(1668,9076766473646994022559),(1669,103366375415956),(1670,9408979023553701462238),(1671,13134604256868827963428),(1672,1139542110049312935),(1673,77380661380308928101482672),(1674,107598678076773038438522948),(1675,1139516820879220900),(1676,120960709066900),(1677,968378385771577503),(1678,108312969494662),(1679,140202431144134),(1680,63145550647122476797166260155119534116),(1681,968378385771700374),(1682,118207567093831),(1683,14093884494345342009403),(1684,4503234731599910820776388678795406),(1685,62871780364728737918419079),(1686,981902380337037398),(1687,9150584977888808198276),(1688,1117010917370028062),(1689,125356339265668),(1690,124826276771579287373799446),(1691,631423777865834847792350462114),(1692,15237582629114894598206),(1693,126458804101254),(1694,74357424264358147099312296),(1695,125358419640452),(1696,2393485284176568275008928950386710),(1697,2576175539735826751410799204818976),(1698,9445872508951535780027),(1699,8412562074958963245224),(1700,609133602644441514852582883474),(1701,8634103167071704154309),(1702,8634103167071972606100),(1703,108505446021268330798006310),(1704,14093884496544365264951),(1705,93996048654502607250948104),(1706,1121518367771467929),(1707,9187528000683587739782),(1708,62871189992352237745176712),(1709,12617949347),(1710,72845455265533976401526924),(1711,314456417236916848212872396822),(1712,2576128491667288936085707345477676),(1713,15436906723),(1714,96716463925156082222342169),(1715,135802840621203),(1716,1153061709319905485),(1717,8633891475896837357725),(1718,1148554810687889577),(1719,14056711752231344865328),(1720,7895918079571503816727),(1721,487337520944197132207103449395312938311712),(1722,136904097587350),(1723,1053962173599064197),(1724,130307430326404),(1725,16980582632),(1726,93695551342177711003418671),(1727,767558491468895913001336619015),(1728,28317776302989068642133190450579977017154502541316),(1729,1117012568382750917),(1730,9076667379610442653865),(1731,77380587633869427217891501),(1732,136904567087273),(1733,114852565098911132446892085),(1734,70729909007817702531940503),(1735,103366241173657),(1736,136905372795073),(1737,9076834030390988685446),(1738,846776247694631065),(1739,87971198992517),(1740,96718677547956825762275353),(1741,16980582646),(1742,14130768977492731273276),(1743,2089209),(1744,87971199107219),(1745,92919471218821),(1746,140754468831420),(1747,756692158841544836),(1748,141300398825620),(1749,1139548160853377244),(1750,8560113505701406646407),(1751,87421443252359),(1752,16980582583),(1753,16980148372),(1754,9445872513900143747292),(1755,87421443276936),(1756,136905708413121),(1757,14093884491596093440062),(1758,968361891083649159),(1759,103366241026201),(1760,16510681256),(1761,1049447026616762533),(1762,1121524411662123108),(1763,87971199090823),(1764,8892375604550803300525),(1765,140754200363239),(1766,1080990362929848399),(1767,9187302805307445731481),(1768,1153058410315260133),(1769,1121526065091354820),(1770,14093884498192559169598),(1771,824251101457080452),(1772,135254360244374),(1773,887312492832915590),(1774,99517077823622),(1775,106113140850821),(1776,74355948493304303493226628),(1777,1139547611097129129),(1778,140754200355045),(1779,139104932782273),(1780,314473646385435442613838397520),(1781,14765711556),(1782,96716463925153332906426393),(1783,262463237744553761983627837444),(1784,6494015113553259995281),(1785,14362673177),(1786,11275534423),(1787,96716463893624286150385689),(1788,761196308224721041),(1789,1035925232349929606),(1790,13245334269154263154750),(1791,140754199838774),(1792,100617461989529),(1793,93091568025198314727579668),(1794,262470492037476332790507159556),(1795,100617462030469),(1796,1031427680908943508),(1797,9445881521099398504670),(1798,129660762420795607546544150),(1799,14094147737),(1800,1153061708312993982),(1801,1153061708514320574),(1802,96716463925156082222358557),(1803,8892123361184792559752),(1804,139102650802329),(1805,743181909715222661),(1806,869282149525799060),(1807,1040449725517054102),(1808,9445872513898734166173),(1809,1139548160517439645),(1810,8523395679379462021273),(1811,1153043564290375825),(1812,314473646569880338961296433199),(1813,122060220588179),(1814,1108003719927685270),(1815,1108007568553951367),(1816,887297097791078533),(1817,2393485284176568275008928950255638),(1818,14093884498192558989367),(1819,9076766473646993891463),(1820,17114800360),(1821,1044931881915957381),(1822,5213195833307121325166917241520176),(1823,1153042464846127257),(1824,1153043565162782877),(1825,968389931113570457),(1826,67103316016394208050987140),(1827,140754200436965),(1828,419247151880939454853340902423288399151110),(1829,120960708944025),(1830,968373436022988947),(1831,1153061707105099984),(1832,14765162643),(1833,38883833842328280688153713251624009861),(1834,864795044384989340),(1835,131406002446470),(1836,1153061706366836926),(1837,609133602644441524198700105860),(1838,87421443178631),(1839,1153060608667254980),(1840,93996380822013768234164253),(1841,1153043564357755033),(1842,140204444664040),(1843,1153027620231053465),(1844,609136625549358436973200851078),(1845,2393485283571957786742675004956694),(1846,4990047236500344315675665480597638),(1847,139104932946113),(1848,11437373172956055117849),(1851,1071983720276615337),(1853,9076870068535266394247),(1854,9076766458802244731033),(1855,100616052613267),(1856,87971199082632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722804,get4 s2722804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296405c875f1469 0x3f40818a7715de 0xfb46af87eb0fda 0x5e44c5833708c6) (w 0x2b0450389a5074e 0x9844de82a106a6 0x3741cb40b98de2 0x38f20bcc30b061e)) (q (w 0x1bc456089a5074e 0x9844de82a10c22 0x32fc51c86c71462 0x357a127c5f11442) (w 0xcdc15080f908c6 0x269212cc261137a 0x2e446444639582 0x1bbc36b8a0704b2))) (q (q (w 0x93c4c58ac1134a 0x25bc5188cbf1472 0x93e06e88ee8173 0x28c238ecb0b1461) (w 0x28d238ec71d0ea6 0x1b1c1508b0f1b36 0x17f451685fb142a 0x1c7451c80b912de)) (q (w 0x23be36b85f11442 0xe9c4898d1b1349 0x23bc489c39b075a 0x1c7451c8261137a) (w 0x32fe3af875491df 0x21243388619146a 0x17841508ca31602 0x28542ce89f70d8e)))) (q (q (q (w 0x17f451686410bf6 0x1c7451c80b912de 0x142205cc5f11442 0x281a284c123160a) (w 0xc2a05cc0b911de 0x2e4518471d8d5e 0x23be0298e368173 0x1122423c7c9108d)) (q (w 0x18444b74d1b80a6 0x39ce3228aca9c6f 0x17c412a8ac10455 0x39d605c822f1462) (w 0x2e411786f11461 0x38e451c83a71c7a 0x28c413089bd0542 0x2694367822f0c22))) (q (q (w 0x288405c8e750436 0x2a9c51c46118be2 0xd641b383a7146a 0xa8430783f507e6) (w 0x9844de83371462 0x2cc471c8a38954f 0x28c410587eb0fb6 0x26f419b80b9045e)) (q (w 0x18444c582db04c2 0x2a9c0d288a084c3 0x95418a822b04c2 0x18444c580b90be2) (w 0x28c405c822f08c6 0x28e412c8a0684ab 0x2b0436986d7134a 0x2e41178a310dde))))) (q (q (q (q (w 0x95446486111316 0x183c2dd40b992de 0x2c74738422f8c26 0x9660f6823c84ab) (w 0xc7c057c0af1c91 0x83c19b82db05fe 0xd9c5af814d12c6 0x1f643f286f50d82)) (q (w 0x296c43c8a591102 0x258c71b4261874e 0xdb4127830c88c7 0x9844c586af06b2) (w 0x1b5451086d9134a 0x28b43a98a390d8a 0x26f46bd8a350ed2 0x118c4ec86f116b2))) (q (q (w 0x21e452c82611316 0x28844d283a714b6 0x276436286d50db2 0x1da45168b59137a) (w 0x1bc43a98a390dea 0x93e3778d7b146a 0x178c4b782590b51 0x2e435f859d0c32)) (q (w 0x1bd46278879105a 0x25bc0fe822e8173 0x2e41308a151316 0x22043f2831b0416) (w 0x3e43b48a2d189e 0x2694503833b074e 0x1b5436c86d71442 0x28e437a86ef0d8a)))) (q (q (q (w 0x26f437889d91c72 0x23246bd8a3516b2 0x17ec4b740b9849e 0x17f44b7422f942a) (w 0x274a127c0b9145a 0x296c55c825f0972 0x108c110866f0ce2 0x20ec416884910fa)) (q (w 0x27dc65b88371602 0x167412786190c82 0x28e451089a5140e 0x1b4c36a86d90dae) (w 0x181435f8be10d8a 0x28d405c85e113b2 0x8be05c822f1cde 0x258c33883e5189d))) (q (q (w 0x20ec52c884910fa 0x190430c88371602 0x2b34503424f8dea 0x1b1c320824f196e) (w 0x1d5451a8b0b1472 0x27dc11789bd0bc2 0x17ec50a85fd145a 0x1d4c05c85f51442)) (q (w 0x1134337425992de 0x21f4416884f0b4e 0x82c4898a5b10f2 0x177465b8c6b140e) (w 0x28d435f8619049e 0x28e43638641197e 0x27dc516859d04b2 0x17ec2fe8a21142a)))))) (q (q (q (q (q (w 0x2e42f0896f0bea 0x2b2a05cc22f137a 0x19d2117c61d0c36 0x1b1c13042598976) (w 0xf966b7896284c3 0x2eea026c04d0891 0x1e2c42044638a7e 0x17c61d08d268973)) (q (w 0x181637c835f0e21 0xd1a307c6f517b1 0xa943e3434785ba 0x184e06284e88c23) (w 0x186e1d583a10f8d 0x1f423aacc13189d 0x1334342484181d2 0x2e605c8a309193))) (q (q (w 0x2f64489c69b0b8d 0x40c3bc496f8c82 0xa0c14485c68207 0x414003879a8513) (w 0x4161768ba8800f 0x1c423cdc76315c9 0x1d9c138498b8c4a 0x1be43884271870a)) (q (w 0x26f61568674934b 0xccc37186df1451 0xd8c0f782fa93b3 0x262e1b5898a93ef) (w 0x31a2503c35d1349 0x8942ed4a158172 0xefc0f3825a9443 0x2e419883330772)))) (q (q (q (w 0x125c24d866e945b 0xec637e83b08937 0x2bd2518c6490e65 0x24ae05c83c31256) (w 0xe7e1cf83a90f85 0xea60f481e7065d 0x2c251ac2df07b5 0x3ec0584a3981fa)) (q (w 0x1ac42dc40b1828a 0x2a9e07e8cd6828b 0x96a1dec0b90779 0x2e443b425b8172) (w 0x2b9605c8b1090ef 0x2d3a1ddc0b90775 0x2e43c04b0b8172 0x2c4605c8b808f03))) (q (q (w 0xdea1bfc0b906fd 0x2e45a4437b8172 0x2cc605c8b92963b 0x30421bbc0b906ed) (w 0x2e45ef4b498172 0x2d7e05c8c2a969f 0x2bd2576c0b915d9 0x2e46494af58172)) (q (w 0x2e4e05c8c9e9703 0x1e0a5a5c0b91695 0x2e464347838172 0x27b605c89ec9753) (w 0x30c2007c0b9001d 0x2e43fc4bdf8172 0x304605c8cce8ff3 0x6200ac0b90029))))) (q (q (q (q (w 0x2e44e440198172 0x30ae05c8d4c9393 0x352a618c0b91a6d 0x2e46b54c698172) (w 0xb1605c82c4990f 0x2d9a649c0b91b19 0x2e44a74b678172 0x327e05c8cea929f)) (q (w 0x35da22cc0b908b1 0x2e40c04cbf8172 0x2d8605c8b608303 0x394a557c0b9155d) (w 0x2e45c54ccf8172 0x7540e388ac8173 0x2d7e3b78b5e9717 0xcb266bc00f10b9))) (q (q (w 0xe8c3e34ceb823e 0x352e00c88269a6f 0x3c00c801510b1 0x35ae358873c9a9b) (w 0x335e00c801519ad 0x12026b7c0630455 0x64404448180f2 0xee422c4d77801e)) (q (w 0x331a6bdc40d0812 0x35ec1bc8b9308b2 0x36362ce85a8998f 0x68a1ebc3d704b5) (w 0x34a6086809d1a52 0xbf271bc3670e31 0x546a54e3d8d3e 0x97c1f64d4b801e)))) (q (q (q (w 0x1f1a724c2fd1c92 0x2362729c35b06c6 0x7941874e6f86da 0x16742d54e7183d2) (w 0x20404186388b57 0x50273ac1850e4e 0x18642d64e7980d6 0x2bd41bd8ada8b5b)) (q (w 0x86c5844adb87a6 0x2b8e0898ae29613 0x3a0e15a82c104b5 0x3a160ea81cb11bd) (w 0xf2e1e883cb04b5 0x39d43938491010d 0xc4c35a81f50f36 0x292c6ca8e09030a))) (q (q (w 0x1cf2043c39101ba 0x5400d44918956 0x6023cdc00f0032 0x39c42d418182a2) (w 0x2c226cac8ab01aa 0xbb45d04b0985ca 0x35de00a8d769c13 0x84a1dcc3b904b5)) (q (w 0x87433342138506 0x79468b89548507 0x33ae10d8cea9ceb 0x4de031810d026d) (w 0xeea0c0c1070301 0x300e601840d057a 0xe241bc84591701 0xefc1dc4c039806))))))) (q (q (q (q (q (q (w 0x85c031823a8773 0x192439743bf88b2 0x60600b81809d0f 0x2bca744c69b189d) (w 0x2f5444a4af387a2 0x2d9a44ac6e31566 0x2e0c12d4b678ede 0x34141f64b838796)) (q (w 0x3a3632486709d17 0x36d42fc86290289 0x8742e38a1e828b 0x3a3e30586090416) (w 0x35ec5a482b106ed 0x43c0e1813a9693 0x7945ab89229af7 0x47c08c89e49d23))) (q (q (w 0x205640a8bfe9d27 0x39a62fa8e690bb5 0x209a74ac5fb1c71 0x3a5e08981091b62) (w 0xb945cd8a2d0f05 0x73c3b68b489d33 0x36166c28b309d37 0x361274ec7691829)) (q (w 0x7e41774d8585ca 0x141e283896285df 0x3a7e083810d13c9 0x249a750c6550bad) (w 0x54a751c4c30992 0x249a0a9c25b16ee 0x121c2cb4b778ade 0x1d342b889d10e42)))) (q (q (q (w 0x196c34245978dfe 0x3a9603189e48cb7 0x33ba63ec2ad18f9 0x1d8c6da4cef80c2) (w 0x304e3208c129d4f 0x3aa631485f90b75 0x68a755c63704b5 0x41c42b4ead851e)) (q (w 0x39760318e5c9d5f 0x209a758c0631051 0x214a759c06900c6 0x17f45f14eb58fea) (w 0x34166828e8c97c7 0x19c275bc7dd063d 0x2f8c31d4eb984be 0x16ec35782750916))) (q (q (w 0x30fc18783130b7a 0x96a5f1c1fd0bf6 0xc3418982e703ea 0xafc6774ebb86f6) (w 0x191410685c699df 0x188630f86208c8b 0x3af629985430031 0x1cba75fc69b08f5)) (q (w 0x73c5a44ec1850e 0x3b0e63880349693 0x3b162b1856d124d 0x35b2763cd9f147d) (w 0xeac7454d6d8da6 0x3b2608388449d17 0x1772746c2a51d19 0x19742234ecb886e))))) (q (q (q (q (w 0x1fd43ec8e48888f 0x2d861e58b609c93 0x36c0678eb1027d 0x16f2766cb690396) (w 0x4347574ecf8d56 0x43408388289d5f 0x3b4e6fe8c6a9da3 0x106a76ac1ed0441)) (q (w 0xa341154ed797fa 0x189a76cc2450482 0x21d430744b98972 0x3b6e26089268c4f) (w 0x1bc276ec4c70b35 0x1b444d04edf8bea 0x15c47204ee18d9a 0x3b8e0aa817e9c83))) (q (q (w 0x3b962fe85f51445 0xdde0e483770819 0x3b9e0f281e70479 0x1bc2734c6d51cd1) (w 0x3bae4f88ee98bf6 0x39dc44a829d0659 0x18d44934895843a 0x3bb63c783ec9cef)) (q (w 0x3bbe15f82b304b5 0x3bc62988541124d 0x5d616d833702e9 0x300a69bc39d1a6d) (w 0xeb46dd4c038382 0x41c08688209de7 0xeac15582109deb 0x3aa44a64ef78742)))) (q (q (q (w 0xa3c3fc4ea983ca 0x12bc25983928ff3 0x12bc5744ef98cc2 0xa62574c6ff0e7e) (w 0x1b346514e579cae 0xb646418b9e9947 0x3bee0e388fc9907 0x1cc432486471d7d)) (q (w 0x28ea75fc3b10e66 0x176a77eca190bd2 0x197c2eb4eff809e 0x2c0453b896e8cbf) (w 0x5b403c8c489e03 0x298653083b89e07 0x64007801510c1 0x35166a282c49e0b))) (q (q (w 0x1b6c12d80b90cbd 0x18c6318825a8173 0x300232fcaad173d 0x1cb6398872d0742) (w 0x2aaa1e7c3cf07ad 0x19945d143d794ee 0x2e7e60782208ccb 0x2b4052829105a5)) (q (w 0x2e8e3818eaa8523 0x153631a854d0e41 0x1ca2607c48713a1 0xdfe1bf87251746) (w 0xe52332cae90cc9 0x303c39043958692 0x2e8e1528e5295d3 0x39ca607c54506fd)))))) (q (q (q (q (q (w 0x197c5b84e538c86 0x39ce32e8a5e8cbf 0xb6c1d38aa105fd 0x3aae22185da9543) (w 0x366a66dc03119b5 0x43c7574f078dae 0x103e3a6840e9d5f 0x77255cc6c91571)) (q (w 0x1b4455341dd8ec6 0x118e0de8462954f 0x3aa20bac6cb02e9 0x1b0c1804ea983d6) (w 0x32de3668cb68603 0x93a587c6c7161d 0x1b1c52d424f8bc6 0x1426372850894b7))) (q (q (w 0x2eca5eec6e517b9 0xb8c51c4bb38d82 0x2c626a80b085c7 0x54a2d6c6bf0b59) (w 0x73c5b3415386f6 0x21e0e580869473 0x38da5b3c6c11b15 0x1afc5d64d8b8d82)) (q (w 0x19163678644975b 0x357a71bce711d75 0x346674d5f866e 0x38a63658e28999f) (w 0x34a2712c56b1c49 0x197477c4d298022 0x188630386209d77 0x3c02117c607045d)))) (q (q (q (w 0x18247294ef98d8e 0x1e0e73887829ca7 0x25ba12ac33904a9 0x178c5cf496f8d8e) (w 0x2a8619b8aa0973f 0x1cb260fc1a9183d 0x343c23d472d8d8e 0x16c4665842e88f7)) (q (w 0x1ab4273848b0de2 0x1bb4354853d0e42 0x179465b4f018ebe 0xb8e26a82e2996f) (w 0x33ba043c545010d 0x74466744d58376 0x33be2338d28999f 0x2e220c0c0cf0301))) (q (q (w 0x36ec56888810d46 0x130c6bb4b898c82 0x1ca438186309a53 0x38e44bb46318e4a) (w 0x3c262ad8ef28e53 0x2712785ca6f0fbe 0x3c2a786ce3916b2 0x2dda785c3a7066e)) (q (w 0x31545c14b778aca 0x211c3274b838796 0x211e01d89e48c9f 0x4e232fc65f07dd) (w 0x192439a4c5580ca 0xe4e75683929e1f 0x2572756c22f0b4d 0x2dcc05c4f11874e))))) (q (q (q (q (w 0x3c40ba40b99d06 0x186c78787c696e7 0x22f21adc35b06c6 0x1b0c4fb82fb03e2) (w 0xd6e5d1835a85f7 0x164a1b1c75f0dd1 0x136c57549f78986 0xcc2774aeb81ae)) (q (w 0x3c4e2168ba51e1f 0x273637f89cd14e1 0x29c60f481e70665 0x2e8e1f78ba307e5) (w 0x3c5603e80e90309 0x3c5e2b7809b0345 0x1fe620487f90819 0x39b278cc28f04b5))) (q (q (w 0x2662736c21d0dc6 0x10ba4ccc41f0836 0xeb432f4f1b8906 0x3c7616e82fe8cbf) (w 0x3c7e3f288810e61 0x9561d281af04a9 0x10622bfc4d90afd 0x10a423780150032)) (q (w 0x10742764f21885a 0x540078c690032 0xcf44e04f2388de 0x1d9c0e787f89e4b) (w 0x1e6406647f98716 0x164a066c0050ee6 0x32fc7918ba70962 0x13bc2158031085a)))) (q (q (q (w 0x2232258c4e909b2 0x1e664b88773855a 0x276a5d3c1091c11 0x24c05249db97ce) (w 0x3a960348ea49c13 0x275a791c0950145 0x64237841d0832 0x21942638015001e)) (q (w 0x1d8c29e859b1112 0x3ca621789d69e4f 0x139a5cacb950de1 0x2112795c53509b2) (w 0x740f94f2d81a6 0x1ab435d832e803b 0x3cbe0fa830a83e7 0x176452805d13f5))) (q (q (w 0xf7e124824d07bd 0x3cc6124824d07b1 0x5420e80ef09d9 0x3c842378019001e) (w 0x152c71044ed8c6a 0x5143808f209c43 0x122c27741459b6a 0x3cce0ea8f269b6b)) (q (w 0x382a79ac6b309cd 0x2e4c3184f378ac6 0x3a0c341825a8c63 0x18a4358870305de) (w 0xf1c70842ef8bf2 0x1a0e604842e878f 0x3ca629e8ccb1e51 0x29420a2c2ef0289)))))))) (q (q (q (q (q (q (q (w 0x17c79142ef83aa 0x2222791c46b14a3 0x198c1e34f3983aa 0x88c22185de878f) (w 0x134c70242238cc2 0x7f435a830a89a7 0x3ba330c38515ba 0x18e46d246638166)) (q (w 0x274435a83851e5e 0x294420c49d18a7a 0x2e4c66d80d3056e 0x361c71084e91996) (w 0x1c0426c8f2b0e4a 0x166c45d84cf124e 0x254429e81d51e72 0x1cdc34e84fc856f))) (q (q (w 0x336e3598f2894a3 0x336a6c3c6b313ad 0x2ba629e8ae91176 0x326a1b1c6a906c5) (w 0x361a5e5c53d1796 0x14f46d287250b62 0x3c842768e5e9b0f 0x11bc20e44ed8a7a)) (q (w 0x1acc2a680151c0b 0x13b44eb8aeb1082 0xd8a276c53d1e42 0xd8e29e87251b0e) (w 0x25c44b285e712d5 0x26cc2f389b89b0f 0x20b476a4e21937e 0x166276ac23b1cbf)))) (q (q (q (w 0xb4a795c4c10ade 0x3cd43924f3b84d2 0x356e6ad89229e6b 0x3cf6072810f1d31) (w 0x152e2a58b291c45 0x190e32184391515 0x16fa594c0df11d5 0x190455c4e238d6e)) (q (w 0x3cb60718f2c9e7f 0x3d06277892f0279 0x7940f38df110bd 0x37c600b800d0026) (w 0x171207ec0fd0205 0x2b62081c6a109f6 0x13ee1c28a610eca 0x169a530c1fd1a2d))) (q (q (w 0x3bec4af4ad98042 0x3d0e07c81749df7 0x23422bbc4d90aed 0xd9470a4f45958e) (w 0x1dfc07e8d7e9c2b 0x35fe1ce8d370f86 0x3d1e2ad81011a69 0x3ac27a4c0ed10b5)) (q (w 0x5147534eb181a6 0x1d8c3358ea90a7a 0x29dc7448ca2828b 0x152a744c6411602) (w 0x16dc188454b8d66 0x3aa610f8eaa9d4f 0x2b2a755cf0112e5 0x2c0c75f4f4b8742))))) (q (q (q (q (w 0x30ec4d88cdc9607 0x394189830d0d76 0x3afe788897699bb 0x50409d80651d91) (w 0x3b260df8daf1e5a 0x1df2788cb910c71 0x1094065807500b2 0xd9c5bc407583e2)) (q (w 0x29ce26b8a728efb 0x28ba7a6c75315a5 0x317a7a7ca371b3e 0x135c27f4f5181da) (w 0x33c66888069ea7 0x3a1409d8c27027e 0x181c5b3837111da 0x1cca742c1170c1a))) (q (q (w 0xcb45ee839b0a9e 0x12a46ab896c9eab 0x2b04281850511de 0x45c37283310d76) (w 0x287c26b89528953 0x182430585e115a2 0xe6c105811706a6 0x1722193c4a9064e)) (q (w 0x174450f86c71bfa 0x14042188ac10bc2 0x182430683270a9e 0xe6c10581170c16) (w 0x3a1467c43278952 0x1b047aa887914b2 0xc9c19982e51312 0x1b943048db11466)))) (q (q (q (w 0xc9e4d18a2f022e 0x2814254cf07145d 0x17463298ca48b93 0xb9448e8e07100d) (w 0x2444218850895a3 0x2c0467b85c51d1e 0xd9c43988670fea 0x2b444c4833d16ce)) (q (w 0x1824306860712da 0x179c7158a330c16 0xd645cc89888a13 0x21e452c871116ce) (w 0x244440383ad0e5e 0x10fc2808123024a 0x18343038509143e 0x28cc4fa8e2b0c12))) (q (q (w 0x182e0918bae8a13 0x29dc39783ad1222 0x1644291870f10ce 0x142451584c10ed2) (w 0x1b94304860d0c0e 0x28bc5f689bb1466 0x287c21f8f528a13 0x142637285090d8e)) (q (w 0xb946718c5f100d 0x26245098f530afa 0x38ac28486c10d7e 0x251c2e48a33145e) (w 0x3d3c19388c70dca 0x31a2284c9a3140a 0x332c215842d0a5e 0x3d4c2be8c93100e)))))) (q (q (q (q (q (w 0x17264a384d7175e 0xd645cc83671311 0x1b9471585c89427 0x14244d18a05145e) (w 0x6bc1d6877c8a13 0x2b5448e88068b93 0x284c4c488ed05ca 0x33dc5b3835906da)) (q (w 0x21e44b687f514b2 0x26ec1d687331102 0x182430686070eda 0x231c2548a3315a6) (w 0xcf45f689ba8953 0x11245fa8ad08c0f 0x2624172891d1676 0x231c25481990c0e))) (q (q (w 0x15ac2b38911145e 0x3d3c19385090a9e 0x332193c9a3140a 0x143bc88050a4a) (w 0x12a63b48a3c819b 0x21cc397866d16cd 0x2a843e787d914ee 0x1bd436082db05fe)) (q (w 0x15bc4fb45098d96 0x1ee23f807a8c0f 0x1b2c1d9820d1da5 0x1754029822688ff) (w 0x1b2c61640538bae 0x2e041ba82c48efb 0x133a162cc4b169e 0x1644230846710ca)))) (q (q (q (w 0x201e2988595038a 0x23b6505892d12cd 0x326c290834b14c5 0x1c94298870109b2) (w 0x201c29885950e02 0x7a40f586bc8697 0x244671d8198900f 0x27de0db81af110d)) (q (w 0x27dc48181ad1125 0x224e2b0834a835b 0x2b4c5054a138ece 0x3242509c7671426) (w 0x3c044664a6395a6 0x298e3b38a6315a3 0x25ca509ca1303aa 0x1d9c6d88951198e))) (q (q (w 0x3ccc15b4a139426 0x30ba15bc767119a 0xb543bd832f0d52 0x80c1dc84071a8a) (w 0x345c17283850ece 0xb563868e75129e 0x9c616a853d04e1 0xe244008d791b49)) (q (w 0x1d9c372811d145a 0x298c4b382ed0016 0x2d040778c9a85ab 0x1fe44b3894f89ae) (w 0x9c453182d50a7a 0x2e44444846e85ab 0x253c29e838b039e 0x1d9c00b893b1002))))) (q (q (q (q (w 0x298c13882d50ff3 0x159c27642d59426 0x282c26b8b411a5e 0x3d4c7158e5a969f) (w 0x135c5a084ed0ace 0x1d9c50989670dca 0x284c13887f905aa 0x29845a7427194c6)) (q (w 0x9c45318a130ece 0x298c50542d59e02 0x2e444e84a619e02 0x1c3473a838509f6) (w 0x2e4400c44fb8ece 0x38ac198856707f2 0x331c4a782ed023a 0x200427d87f91692))) (q (q (w 0x1d9c16a8a610dca 0x9c61388a631426 0xada16ac4ab0d09 0x9c61388db1025a) (w 0xade25080150891 0x11bc1fcc4191001 0x132465f80150032 0x3c9c45d84ce89f7)) (q (w 0x1654444856109f6 0x7543b3853d1c7e 0x27462b38e268ff3 0x284e39086a919a5) (w 0x1c62530c009024d 0x15da38ac7150d1a 0x47420c45778a6e 0x2ac45ba4719824a)))) (q (q (q (w 0x298e1d38b3707de 0x2ac619b8d371a81 0x265a1a2c3c10689 0x1aec4d849979e42) (w 0x81461f8ba49693 0x1abc35d84fe840b 0x106c20e84fe969f 0xe9c37a83e4985b)) (q (w 0x16442918d8a87cb 0x3bb43f684b714b2 0x173c27f4c2f87da 0x1d043a186b30dd2) (w 0x15a43a98c2f0736 0x1b5c30c83e51052 0x30be1278eca87cb 0x1a3461fcd390fd5))) (q (q (w 0x1bdc3104ca587de 0xb2c7734cbf8df2 0x7a41258178998f 0xb5a0bcc25703ca) (w 0x92c11e8ed900d6 0x9440f381e50026 0x5c15683e485af 0xd9c19b8013001a)) (q (w 0x29f409f4cd38bd2 0xfb41fa83a5034a 0xa8433888530fea 0x334c42f8df100d6) (w 0xcdc27885e90c32 0x4c0068c9910ae 0x24fa669c367002e 0x202436b8cd30b06))))))) (q (q (q (q (q (q (w 0x255400b8013001a 0x35b44044cd38e92 0x34669884519f3 0x33e2669c0170026) (w 0x33e6009800d002e 0x4c006801707c9 0xf962f38367066e 0x345e15082ad1be1)) (q (w 0xf9416b85fb127d 0x253448f8d170b86 0x326442b895519f2 0x21843a4817910ba) (w 0x4c00680171042 0x250c2fa85d685af 0x334c31f891f05ae 0x79c3a4817910ba))) (q (q (w 0x218436b882103d6 0xb5e00b8013001a 0x3400b8b1910ad 0x17f440443e58026) (w 0x5c13088450e93 0x2c664988013001a 0x250c64cc5f51011 0x4c00680171632)) (q (w 0x2c640bc89229633 0x5c410870d06a6 0xb5c4ac8013001a 0x7a4639417987ca) (w 0x17ec40442d783ca 0x5e4783895487cb 0x2c66496891e82f3 0xea45388eaf07b9)))) (q (q (q (w 0x3400b88570db2 0xf7612b82510026 0x255258ccb1912a1 0x1cac1ee82611e02) (w 0xb5c42e89311042 0x5c006801312a2 0xfb21eecb19129a 0x1bdc7294b1986ce)) (q (w 0x33e63a986ec99a7 0xf7468bcd9f1051 0x5c006801312a2 0x4c73443dd9162) (w 0x250c40481eb03ce 0x22c44a8817907ba 0x5e6009800d002e 0x4c00680171011))) (q (q (w 0x157e401855e87bb 0x200e27785230e29 0x34de0f581e50b75 0x45c0f08d3b0a09) (w 0x200a69cc4d70dca 0x10ba2d2c4210b4a 0xb5c49148039362 0x79431485be85af)) (q (w 0x192c2af4d3b83d6 0x126624c8aca9a83 0x183a6a2c4a10891 0x20ec3e2887d09e6) (w 0x167437a8ecb106e 0x355e566885089e7 0xf742fd880b09e6 0x1b0416d86cf129a))))) (q (q (q (q (w 0x2d64780895510c2 0x4c00681790eda 0x5c5ac8749002e 0x25640bc8013001a) (w 0xf760bc89510cfe 0x3442b8c8f02f1 0xf744f280170026 0xf76009800d002e)) (q (w 0xf744918c731161 0x16621eec1e903ca 0x2efa3a4c75b0ad2 0x16ec31d81eb03ca) (w 0xf940f581e50496 0x201c233870a87cb 0x135c12b86d70dd6 0xebe1d78d26977f))) (q (q (w 0x10f62e3843d0b89 0x355a6b6c39b14b5 0x17d442c83dd0a16 0x4c00680170de2) (w 0x4c00688610eda 0x13ba6abc91f002e 0x15843854df18a7e 0x135c4038257177e)) (q (w 0x71c60c470b8dae 0x140c27f81271a8a 0x175c71c8bd4900f 0x2efe36a85ed17d2) (w 0x175c2ed8e6517a9 0x9440f581e70cd6 0x3400b8c990daa 0x3ac1cb41eb8026)))) (q (q (q (w 0x7a41258d5b061e 0x355c491825703ca 0x141c33841e985e2 0x18642f186410dea) (w 0x29dc1cd8d268497 0x219c36c83a90422 0x215c13d82ab0082 0x218c1258a8b12c6)) (q (w 0x190436386f504c2 0x178c4a38931049e 0x20841b381eb10b2 0x4c00680171aae) (w 0x7ac6cf895883d7 0x5c4aa81e910ba 0x24fa0f4c013001a 0x5c33581e907ca))) (q (q (w 0x3cd20f4c013001a 0x3c040f441eb9e22 0x95e297859483d3 0x15841fe43e58ac2) (w 0xab40db83f487fb 0x14ec297846e8a0f 0x12ac1e1874288df 0x15a436e8449100e)) (q (w 0x7a44f248078eb6 0x7a60098017001a 0x2bfa410c6d709fd 0x7a41fc49318222) (w 0x24fe2b48c2c87f3 0x107420d882113c9 0x1b5c4f2494783d2 0x504035880895ff)))))) (q (q (q (q (q (w 0x1f940ba885d01ba 0x45c42b8e351102 0x217c57f850501e2 0x6ac0d88cbb0f36) (w 0x15ac4148907035e 0x209c4a3854f0ad2 0x119420d846b07f2 0x6940f4841d08be)) (q (w 0x215c1d3882887f3 0x24fa4a3c6e50dba 0x49a49fc6dd03d2 0x38ca5eac50515a6) (w 0x2f525f4c2db06ce 0x106c20e86d70ebe 0x17d44cc4bd583d2 0x306622685a69333))) (q (q (w 0x1afc2ee859d1bd2 0x17ec430880b0c32 0x1bbc64cc6f50bc2 0x21e443d882d1072) (w 0x20244cc88591de6 0x20842a78bd5104e 0x7a420e841b120e 0x1b5c096893f1052)) (q (w 0x7a420e841b1a12 0x17d42ea49998dae 0x1ccc6dd863f10b2 0x1cce0f4841b083e) (w 0x4b4093856b09fd 0x106c4cc86d70a0a 0x26664f281e9083a 0xdb442e80dd0f35)))) (q (q (q (w 0x366c0a0882706ce 0x217c404806b03a6 0x1fac1f783f3055a 0x117c232846b1a6a) (w 0x326442c43f383d2 0x1bbc41688391676 0x1ccc413887910f6 0x249c1f981991b36)) (q (w 0x1414078811710ae 0x20a41fc841d0836 0x117c4cc8cbb127e 0x153c0f4846b08ca) (w 0x1b5c49343f395fe 0x119422f83f3185a 0x14121f9c1e908d6 0xfcc4a383ad14fa))) (q (q (w 0x24fc41489991976 0x117c232841b08d6 0xfce27881e9083a 0x10f21fcc1e91019) (w 0x2fb4673443d8fd2 0x117c235846507e6 0xb6c06043f383d2 0x1024576840c8183)) (q (w 0xfce1f989e48813 0x139a399c5691041 0x7bc71e479b8a7e 0x1fa63618bb306de) (w 0x216a406c5fb1639 0x106420e8c3b0a16 0x11941f98d2d07f2 0x24fe0f4846b08be))))) (q (q (q (q (w 0x1f1411082f50e21 0x3b2c41b882d14b2 0x1b3430c86c10dea 0x203442c880b0b3a) (w 0x275c59d8829104e 0x106420f866b1b3e 0x11941f98d2d083a 0xfe40f4846b08be)) (q (w 0x34b217ac93f10ba 0x117c23283f309e6 0x1a5c35281e908d6 0xbd468b83f90d22) (w 0x117c406880b104e 0x19ac20f81e90832 0xbd459d885885eb 0x7a420e841913ae))) (q (q (w 0x190465142f59012 0xbd617a89e487e7 0xfe62b781c319dd 0x38ba22fc5671c5d) (w 0x75442a446b8ac2 0x1c1c05c890489e7 0x19442f986b10e0a 0x8ea05cc7571c16)) (q (w 0x1d341a546918436 0x1dbc26683f6901b 0x32340278c3287ef 0x34143e4485585ca) (w 0x2c2242cc36106e6 0x44c42849058226 0x1a4428493f8212 0xa246b9494780c6)))) (q (q (q (w 0x20e414549998b3a 0x1d4c720428b8b8e 0x29f652c871493af 0x2bfe4d88c4309d5) (w 0x290a584cbcb13a9 0x200c61d4bcb9e02 0x2f5637786ad1007 0x271449a81d31151)) (q (w 0x200c35686ed080a 0x18642d4882d1096 0x28fc4ff8cdd0282 0x2f542f085fd046e) (w 0x287451486bf0b3a 0x25dc0fe81fb1676 0x7b45638bcb148a 0x135c5de44059326))) (q (q (w 0x28fa563c9ff1a7e 0x2cec51485e3125a 0x14942938aca9797 0x1c544d282ab17ab) (w 0x21bc4cc83f50c86 0x20ac41887f51602 0x6cc1b685a91066 0x28fc4e286190676)) (q (w 0x28dc35f87690eda 0xc14362859d13d6 0x29124ccc6d9135a 0x26664cc89a59e02) (w 0x310e4d6891d1779 0xd861b0837317a9 0x1af43798711175a 0x10d42858a0f09ae))))))))) (q (q (q (q (q (q (q (q (w 0x21bc62186cf0c8a 0x16a441588311602 0x27fc4d286bf0c32 0x266437785fd147e) (w 0x16740f689eb146e 0xdce5e58b3b1452 0x2b344cccbbd13fd 0x23dc41483731797)) (q (w 0x2b1c07580d9060e 0x28740fd8b3b1ac6 0x1014468899303fa 0x10fc2e843079486) (w 0xc1e183897686e7 0x28a202c0371e1d 0x2dba2e8c0ad094e 0x1012563c6c106ce))) (q (q (w 0x2dbe071802918f6 0x23dc3ed851f1d99 0x2b1c5a881ab0f9e 0x1b041b38337168e) (w 0x82228fc9ad05b6 0x1bb42068ca904da 0x1db40ea85fb046a 0x4ea5a8c9c51e1a)) (q (w 0x2f56768813f1d62 0x70c5ea80e31c35 0x2b345698c7097ab 0x38c0148b6f027a) (w 0x1b3c19b8e6a9887 0x3c458d88f705b6 0x2c6e0a0813d0396 0x2b0437786c50a3d)))) (q (q (q (w 0x26b228fcf01148a 0x20cc57187d91576 0x31406982211052 0x82458d861917ce) (w 0x147c2fd8237143a 0xd9c5ea891b1886 0x29143608b5107c2 0x7b44968f01147e)) (q (w 0x290c59d8a2905e2 0x2f2c468451f92ee 0x1b143b689c48d8b 0x266255dca430a3e) (w 0x2c6e2fd899986a6 0xbf45a8c69f12c5 0x20cc41887d910de 0x2f2e36086190442))) (q (q (w 0x28a45e58b1b1439 0x29141b3833d1676 0x7b43b4875f147e 0x147c55d88d10d8a) (w 0xc1e521830712ee 0x135c01b803309d5 0x28b4175825a8a3f 0x14bc29d82b68d8b)) (q (w 0xa6255dc5950b32 0x14dc00742999dfe 0x10fc5f945498a92 0x14bc0074b1b8dc2) (w 0x3b725eac4050a76 0x167c4bf4bf38a76 0x2cc05d817c92ff 0x57e28d815e9887))))) (q (q (q (q (w 0x2cfa0c0c1b90301 0x6d41fa41b98d3e 0x1da47234b3f86da 0x20662b08818991b) (w 0x326626087690b21 0x1f644378b510605 0x1b0411088331062 0x37c47b4b518c32)) (q (w 0x337629b84e89977 0x13a2673c0df1be1 0x106a682c4db01b2 0x2dc205bc033016e) (w 0xb6c19b81b30192 0x38d424e872e9a13 0x31c01e8a77019a 0x38cc29387eb003e))) (q (q (w 0x350c1f78ac716e2 0x1bd416d8337166a 0x1b041d38d090d96 0xcdc537401f86da) (w 0x367c4d240cd874a 0x2f8c7658a1a94df 0x21ec4c887af1072 0x24b451e8f091e16)) (q (w 0x2cec4ba4ac792ea 0x27f45638a27166b 0x16347184ac79e02 0x2cd268bcccb09d6) (w 0x17ec4ba4d279e02 0x20e47658a1b1a5b 0x349c5138dbb10f6 0x26ac5698ac10952)))) (q (q (q (w 0x156c1d689fd158e 0x31e2254cf0114de 0x25d2563cd7519a2 0x209c74b813f00c6) (w 0x31e678080e301a6 0x70c693c4a91231 0x2a0c5638a0d18f2 0x34c4138ad31d2e)) (q (w 0x270a63ccf0101c6 0x3c040ea81c31a4e 0x34c75989749a4f 0x3c04693813f0276) (w 0x205c43e8a509a4f 0x3b2c320883d1076 0x27f450d8a3d086e 0xed44ba8ee9125a))) (q (q (w 0x3c408689191846 0x283436a8d27144e 0x367c5418acd0dda 0x34c4138a6f0d96) (w 0x2462528cf0101c6 0xab40d588a71b5e 0xe9c16d8aa116e2 0x3c469348a7866e)) (q (w 0x1f941a98175141a 0x1cbc50d88810bf6 0x1904453868d0d86 0x2cec4968a27147a) (w 0x34c41380c50d96 0x29bc1d388f501c6 0x37c3d78a51112e 0x225e78089751e02)))))) (q (q (q (q (q (w 0x3c0451e892d12e9 0x371c0838464914f 0x14bc2c689191e42 0x13ac68b8d271e16) (w 0xd4c3568a0d09d2 0x25542fd86f10dde 0x289c53788a7112e 0x502528cf011676)) (q (w 0x246408381c31d66 0x229c44b8d271e16 0x3c0459d8a2714de 0x26c468b842e914f) (w 0x283456684d7178e 0x225c7808a51114e 0x13a40158cb8914f 0x14fc6738dc70282))) (q (q (w 0x229c4ba4a518396 0x3c044ba48a79e02 0x45c5638d3894df 0x29bc59d84a9141a) (w 0x2b4c63c8d7b1232 0x229e78088a71356 0x246456f84a91419 0x3acc0a081c30b1a)) (q (w 0x1ebc4c886ed0342 0x30ea254cf01114e 0x1ab435789b10d06 0x1ebc4c88be30952) (w 0x3c044ba8f01114e 0x2f457f8c728953 0x163409d8dc70832 0x36a205ec4e91876)))) (q (q (q (w 0x2e6c6398dc71b86 0x2f435d84db083a 0x2dbc52a8d16817b 0x34b469f40bd817a) (w 0x26ac65486ad112e 0x2b4c5ac81d50dda 0x3c0425489c31506 0x128c2428cd68953)) (q (w 0x142c4c144a38a2e 0x179c59389868d07 0x25ea3d7c9810bc2 0x10a43f3489797c2) (w 0x229e2978cd68fcf 0x1ece12587b3161d 0x1c444e1ca7914b5 0x103420583590736))) (q (q (w 0x1afc30c87b30542 0x1eb471a47b38dea 0x24b44ad47ad91b6 0x2c9e2fd895a958f) (w 0x335a53eca7d1095 0x256a5b7c4c90986 0x11dc6b04c239dd2 0x19cc338833f09fa)) (q (w 0x4fc1508eef01e2 0x74c035814d0486 0x1a3c350820b041a 0x1a9c1f985cd111e) (w 0x25f4491898115c2 0x1b1c2e186f51312 0x204c43c8a590c82 0x1b5c4c1887d109e))))) (q (q (q (q (w 0x20e44ad85fb0dde 0x26441d38a5b10f6 0x264c3b6897b0ebe 0x308c3b4898d0ea6) (w 0x11dc2f3898088ef 0x11de6118769131a 0x11dc4bc8b271581 0x11842a1808488ef)) (q (w 0x25f659d895a810b 0x11de23b8c29130d 0xcc4c4c1d30281 0xa841568245111e) (w 0x2b1c4c6403380d2 0xa7e14f809e964f 0xcc12081ed173d 0x31ac105895b00d2))) (q (q (w 0x2ce430c85e3049e 0x1b1c3788769131a 0x261435f8e391326 0x261c5ac897b08ee) (w 0x14f4665403392fa 0x26443af86e90d5a 0xb405640338066 0x74c6cb4b9f8282)) (q (w 0xab44ad888f00d2 0x264a611cac7131a 0x12f461e8c799b3e 0x1afc0a08065111e) (w 0x186407189811846 0x17842548523130a 0x24d2611c4770066 0x72c44788db14fa)))) (q (q (q (w 0x261430c8c2303a6 0x260429184a908ee 0x308e1d68b3694fb 0x225a53eca7d164d) (w 0x180261eca7d0daa 0x2be40198c3d1b46 0x29f6563847714fa 0x1bd45278a791759)) (q (w 0x32e63a98e72987b 0x3d4a68bc87514b5 0x10c44c18d278dae 0x25ec12785dd1d96) (w 0x26144c08a7d1aaa 0x17d44c384a908ee 0x256c6cf89930066 0x223c0e98b9e94fb))) (q (q (w 0x2edc25b84bd0542 0x1bd453e854f1bd2 0x1a44c38d9f1326 0x261430c895b0bea) (w 0x12a401985e108ee 0xdb461140339302 0xce0198b2694fb 0x236c5bc869f1c65)) (q (w 0x11225cfc6bf0c32 0x137c5fa82ed12a6 0x254e6628cd110ba 0x254c09f85870dd9) (w 0x159c0198cc50db2 0x2fd649a898092a7 0x33c42e806312b5 0x33140e58b69027e))))))) (q (q (q (q (q (q (w 0x37525b4c03312f2 0x217453b88a118ea 0x4ec4b180d310ce 0x254c2c388db1306) (w 0x2da456086ed112e 0xcc4bc86d9198a 0x11dc4c286f50a9e 0x236c6ce495398f2)) (q (w 0x261a5b4c6f51c6a 0x225c3b687b30daa 0x26145b4897b15f2 0x254c63c854f08ee) (w 0x254e06f8a50912f 0x12a459388971246 0x21bc4278bf4912f 0x72c44788db0e2a))) (q (q (w 0x261430c8af903a6 0x318453f4af988ee 0x186435f889715f2 0x263423b89850952) (w 0x367c4c986f10bc2 0x2be637686d5130e 0x1644593cf1b09cd 0x1bb43568af90a46)) (q (w 0x2be644b803308ee 0x2be242ec10b10b9 0x45442e4af9958e 0x2da612785dc90bb) (w 0x140420b8431130e 0x2a2a42ec92310ba 0x2ce42f1824f15c2 0x21744c186c9130e)))) (q (q (q (w 0x1db44bd875f1322 0xcc44b8769131a 0x1d4c4c98477130a 0x177a019c97d15f2) (w 0x142c4c044779ad6 0x225e14e825a90bb 0x1f0a491ceb50ce1 0x17f45be443d887a)) (q (w 0x48408d8c2c95c3 0x24077411b882e 0x2df63318d3e95f3 0x2e3e3f28839171d) (w 0x26043418f071321 0x2dba341c033116a 0x2dbe2ca859b0ac2 0x14cc4e8854319ad))) (q (q (w 0x22d25b7c1cd16de 0x260c42ec03310ba 0x9d444b4bf597da 0x225e1a486890d0e) (w 0x2a2a305c6e50c15 0x21b4580882f1832 0x23e260cc59d10ce 0x178c68a4c61888a)) (q (w 0x72464e837698eb 0xdde06281308393 0x1cbc4408b8f10f5 0x2fd44c74b8f8d96) (w 0x31e663f8a4c97eb 0xdca63fc99719ad 0x2d422443738dc2 0x12cc14f4c9d9a3e))))) (q (q (q (q (w 0x16c02b8778853f 0x295e52f8a568ef3 0x3d4a662c85d131d 0x128c36b88a70942) (w 0x260a251c98f090a 0x295a251c4a3198a 0x3542453c4a50942 0x15843754cc5874e)) (q (w 0x74c6fc4cd188ce 0x2c0453b875499af 0x299c66247558c82 0x3456020821094cf) (w 0x195c2bc86dd1a19 0xdce2f583729a1b 0x30f268fc2730111 0x128c2ca4d2d8ab6))) (q (q (w 0x1b7461844a38b32 0x34e62228e1e9863 0x1b94176811d0665 0xb3c3b788c89aa3) (w 0x23260718ca6859f 0x2bf2653cd791b55 0x178c5454afd81be 0x26126aac6c7049e)) (q (w 0x256c2188d550b06 0x25ec36b84d71042 0x2ce43418bf5131a 0x33d259cc97d130e) (w 0x1ebc4c28421105a 0x183c63f84e710f2 0x153c2b085670b02 0x26344be89871672)))) (q (q (q (w 0x1da4566868309ae 0x2cc20d47af959a 0x106e693857d1aea 0x2fca3d7c7af131d) (w 0x14dc5cb497d8ede 0x460088af89673 0x25ba29bc5371dc5 0x5ba4b7cdbb18ee)) (q (w 0x10b468c416f8e0a 0x2e5e3a58d6895f3 0x1d0464f829d1685 0x106c56f4c778dfe) (w 0x164a63fc4d71996 0x1d2c63b4d19839a 0x20b452c89568e97 0x35561d38dec92af))) (q (q (w 0x17726abc5e90d4d 0x1f023d4cef30f52 0x1c4c2ab861b08fa 0x2ae4289872f0e22) (w 0x1f3c3ec8a7710e6 0xfba55cc6f50d92 0x9a478c4d5b955a 0x115c2954d618692)) (q (w 0x9d418844578a5a 0x2112295c2030b76 0x1114510452d85ea 0x7a44a648458dc6) (w 0x5542b28cde83d3 0x28866488a0a929b 0x1cd266fcaff0621 0x6bc46947358ab6)))))) (q (q (q (q (q (w 0x2e6c4f687829ad3 0x39c296478385ca 0x130c0534d6b81aa 0x3c842dc4d738136) (w 0x34c07184649aeb 0x14bc29d8d769b3b 0x2bb61758aec9b47 0x3cf26d4c0d91e91)) (q (w 0x75c4e84dc3996a 0x37c677780aa9bdb 0x37e6297853b124d 0xf1a69dcd3b03d1) (w 0x99403d43c78eb6 0x331e66381e880f7 0x182a49fc117127d 0x158c406460b8ad6))) (q (q (w 0x2de0f280b6901b 0x333a6d4c0e51b51 0xe047974ccf849a 0x382e0e28f169bfb) (w 0xd8a09bc1c1026d 0x3b410243638ebe 0x1d260ea8748840b 0xd12302c6c10c09)) (q (w 0x137423543458246 0x2c263af8b0888d7 0xeba65cc56d1971 0x15e445343af8d96) (w 0x386e26c8b38914f 0x18c2130cb7f04c1 0x1b3432146318eca 0x40e34b81028c87)))) (q (q (q (w 0x21227dc4c309f5 0x1b8408d40858016 0xfce2f383f28237 0x295a34bcd61112d) (w 0x39c474c47658af2 0x6ee0dd8b82912f 0x2efa52bc5e71d11 0x1dbc1624b7f8b3e)) (q (w 0x200e0728802858b 0x1e0a3aac6c70ea9 0x179460c47839ce2 0x2e263678b889707) (w 0x3c0a2e4c6c10b91 0x201c2254bbf8352 0x201e6878b028897 0x3cda581c6cd1afd))) (q (q (w 0x196260cc7570e0a 0x14b232cc6df15ea 0x5540a88d0f801e 0x5561248c5c82a3) (w 0x31da62ec7571619 0x33da6bfc5690e9a 0xbfa70fcbcf155a 0x389e16d83390d82)) (q (w 0x2a02718c6f51759 0x275a540c6c106e2 0x13247824e3d8a7e 0x30244014e3f8986) (w 0x1bb435786ad1dd2 0x33141084c099302 0xaac0208a770be2 0x92c5b48867054a))))) (q (q (q (q (w 0x32cc4f88cfb106a 0x19040728a5117c6 0x24dc59d89f30d8e 0x27e43b689b313ea) (w 0x1d7c4fe86f50ed2 0x25944c08d9f13fe 0x20d46048964906b 0x1b742b48e2e906b)) (q (w 0x22fc41a89fa9303 0x1d8c6d24be38676 0xe9c6ad8cc49813 0x35c7284e478366) (w 0x2ec62fb8bb09ca3 0x26b44ca8b69133d 0x13346ae4e5b9356 0x117464487fe9abb))) (q (q (w 0x1cd2732c6b30d52 0x159412b4735875a 0x28342b5891884af 0x2f6a734cf430efa) (w 0x16740c78369086a 0x251407a8471041a 0x352c5c48a1b0356 0x17ec47a89fd1232)) (q (w 0x15ac2b085670bc2 0x279c5198353180e 0x1ee43fa86cb0676 0x39a4341887b1072) (w 0x289c6dd88810fca 0x24b451e83a71676 0xfcc4fe418f8a9e 0x283407c831f0d46)))) (q (q (q (w 0x21ec3f28839031e 0x28f45138dbb1102 0x1b2c19d892d1676 0x233a0c7c54f074e) (w 0x229c2cc43698952 0x25163a98acc919f 0x279e2ca84850b31 0x28344fe850b06d1)) (q (w 0x1f9443e8a6693fb 0x2a2c1d3883f1076 0x140c41080f10862 0x1b1c36b833b031e) (w 0x28f44a28a450c82 0x1faa0c7c4d7125a 0x23d42188e150eaa 0x160429f833d1042))) (q (q (w 0x135c7038ccb1322 0x29143058919075a 0x1412410ca83128a 0x1ea427384310e32) (w 0x34fc20d854f0b02 0x26ac30589191042 0x29144aa84d7031e 0x2a0c4968a3d128a)) (q (w 0x2cec51385e1159a 0x1b5c37785fb1436 0x39e20c7c97513fa 0xcdc5b8471983a6) (w 0x63c1b4482185b6 0x6dc1568d54831f 0x20fe2168bc686d3 0x1dea47ac2ed17a1)))))))) (q (q (q (q (q (q (q (w 0x35f4581477b9942 0x25160c78a409233 0x2a323acc7591a25 0xb424c8c4d90a5e) (w 0x16c431e42d1851e 0x13ac16886850d0e 0x78c3a18a5f1e62 0x13043ab856d0cae)) (q (w 0x23240148a5483c7 0xb9458b402981ca 0x26ae1568b3e85a3 0x108a213c797084d) (w 0x12ee30c84bb1592 0x1e5e1ae82e11c65 0x223a4fec42b09dd 0x2c545cf82ad16de))) (q (q (w 0x261c4c289930d8e 0x17ec1d280f51b3e 0x1ba44bc8b9d0bea 0x260c36b868315a6) (w 0x6bc563898d10ba 0xcc45a8bf512f6 0x261412589928067 0x17d42fd8d9f130e)) (q (w 0x236c44782ad0dd2 0x15ac25181bd038a 0x25ec341803311fe 0x21744c186d717ea) (w 0xce4ad8ac7131a 0xcc3a987af1325 0xb1a019c85d1306 0x36c62a41bd8102)))) (q (q (q (w 0xce019898e81b7 0x16e42df81ff0c05 0x128e13b8c44858f 0x34622dcc0470455) (w 0x119c0b746038a7e 0x1a0e150802482df 0x132374c0d31c39 0x15b460b404d895a)) (q (w 0x1ebe5898198895b 0xca42ec56309e5 0xe14019488f9662 0x11ac22f8014870b) (w 0x167c2f58dc888bf 0x1b6c38287408bd7 0x236e3b18b06916b 0x36b247fc6ad0f05))) (q (q (w 0x96a133ccc904ce 0x34e4296434d869a 0x25e66098bd892b7 0x2d044bdc0d30a59) (w 0x27f24c1c4d71936 0x45469c49858a76 0x24e649c8032930f 0x259209ac1351815)) (q (w 0x26363b586f10bfa 0x41c296498f93f2 0x3a406b852c9327 0x8ae14a822a81af) (w 0x2ce214ec29d0cd1 0x14fc2ca45658aca 0x1f7c5274a1b839e 0x1f9466c4a278efa))))) (q (q (q (q (w 0x387409b89929467 0x14b209bc31303f6 0x1b124c9c125023a 0x1b94691832d0ef6) (w 0x123c31e46c58772 0x28f661a80328ef7 0x299e02380450659 0x1ab426d8129112d)) (q (w 0x10b42478dd29507 0x17b42cf8f131616 0x2b1e34f8b66891f 0x1722564c5631169) (w 0x2c7c5b34b038dea 0xc5a38806960f 0x1fb441687eb14ee 0x197421f8764900f))) (q (q (w 0x2c2e264859a8ecb 0x2572589c1211a71 0x39405e4b159676 0x1b5437788b3017b) (w 0x2c5459d81e915a6 0x1bb43b6895e962f 0x4ec54381409663 0x297401d82fa950f)) (q (w 0x22340e98a87018a 0x1f6442789351d1a 0x25dc67d887310de 0x2b046cf85e112ca) (w 0x2cc41b3896d1166 0x2c5436a8b170066 0x18640028b3b0332 0x2a1e59d8c2912d2)))) (q (q (q (w 0x1a9434e8b0705fd 0xbfa352c3670d82 0x33dc4bb4ac7958e 0x182c63f88fd0ad2) (w 0x21cc3fa8df30332 0x2c1e29f836703d2 0x33ec58bcd9f12ed 0x2cc44b48367160e)) (q (w 0x2c5459d8c290daa 0x10141034b07950e 0xb9455b853f01d6 0x2c546148b070066) (w 0x2fc46a34ab79676 0x3254626811f17ce 0x1dcc5e44b0785ca 0x3cec54187f51ae6))) (q (q (w 0xbc28f8bd502aa 0xc3457f88e310e6 0x20241b6871116ae 0x2c1c4af86f51bba) (w 0x1bbc7a68c8f12ee 0x236430c86bf124a 0x30a436a82e512d2 0x1c3459d8199162a)) (q (w 0x147e55b8a87025a 0x172447e860b1915 0x1db44bb895f0dea 0x1b543768d9f12ca) (w 0x30a44b486190332 0xcc5438b3b162a 0x36c458a451f8a3e 0x245228fc51f031e)))))) (q (q (q (q (q (w 0x25c2541c8a31d92 0x256a28fcb3b0a3e 0x12bc2ec495b9326 0xbd41128b04895f) (w 0x29646904a8792b6 0x2ade30c86bf105a 0x5f2582c44f09f9 0x6bc32f415f82be)) (q (w 0x147e5f2851e82fb 0x3b7a32fc5491995 0x9d431e4b078eda 0x17e02f841c8c7b) (w 0x13a206dc13901b6 0x2cec4bb4b1594aa 0x3c2a489fc9663 0x1e5e1ce87968a93))) (q (q (w 0x38ca4fec3710e29 0xe9c2844b39874a 0x2dbe08a852c967f 0x193a5c4cb3b1165) (w 0x257a1d1c3a70746 0x193e28f8b31074e 0x24d25cec65d1c21 0x23f25cfc9ab1d6a)) (q (w 0x279c6bb4bd18ae2 0xe945e888fd0386 0x1d4c5648b9d12be 0x2cec327839b0a3e) (w 0x166a327cb89109a 0x366a564c53d15d2 0x128423b4ae98daa 0x2f944b844778cba)))) (q (q (q (w 0x2dbc20b4bd19676 0x1bbc05e86ec96df 0x2cec42681790daa 0x2dcc09d40bd9712) (w 0x2de443981a50fca 0x1b0437a861912c6 0x25a41b38509018a 0x66461480bd0066)) (q (w 0x2ba40c7851f17a2 0x2f659d8b890c9e 0x2f459886d519f1 0x2f659d884d12be) (w 0x193e5b7810b082d 0x349a426cb3b12cd 0x33722bdc43f0af6 0x169455b4b6f89b2))) (q (q (w 0x169652c861912ae 0x2362186c30d0065 0x2d545b34ab781be 0x3e46b84b558d7e) (w 0xe9c3cc8bb89713 0x2ee61b68e468f33 0x26fc4da8d2d136d 0x3c7024bd59206)) (q (w 0x2fc6737897497b7 0x2fd669f86bb040d 0x138e35d84e31d4d 0x1bd44738bb91369) (w 0x3e43cc895e9773 0x26ca43bc8771772 0x1e941bb4c0b8a16 0x1fd46cc88d886ef))))) (q (q (q (q (w 0x304e71a83a71102 0x3394076840514a9 0x18640d98b78982f 0x3afc4b888d90d7e) (w 0x257a61ac95f12d2 0xdb44734c4597e2 0x311461a4c4d936a 0x305c5fa80eb186b)) (q (w 0x63c598876d0dea 0x30a46cd8d9f0dda 0xc5436a819917ca 0xcc59d80bd0a3e) (w 0x147c18a8c3497eb 0x2f9459d8199017a 0x1d4c59886f50a7e 0x1462614c53d031e))) (q (q (w 0xba402988d504a6 0xc5436a852d1cae 0x14e2f6859f0a3e 0x22414881ad10ed) (w 0x30e405e851f05a6 0x17b42cf8e7b0c7e 0x303448140898daa 0x6b43f287991102)) (q (w 0x2945dc8b890642 0x14ac2dd82d904ee 0x82c75d80890406 0x2dfc31f84b30532) (w 0x88c73d8c390886 0x13947908b1b00a6 0x17b42478b1d09c2 0x2cc43658c290b3e)))) (q (q (q (w 0x1b543a985890b1a 0x66405e851f062a 0x14ec2978be51676 0x14e29e818f0a7e) (w 0x22659886f51869 0x2f428f83150cba 0x80e6f2818f0332 0x12d404b809d03b1)) (q (w 0x304c5ea409d8b32 0x147c18a808884ef 0x37940c78199017a 0x13c0cf83d88523) (w 0x162c23b84a70446 0x2741a8815d0d62 0xa444e48b9d0e7a 0x147c18a86d50886))) (q (q (w 0x27610180bd025a 0x296438986bf12d1 0x6944af83ef0fda 0x89c23b85df15ca) (w 0x1bcc188835902aa 0x2bfc1cd86b10d6a 0x32e45ce873d09d6 0x66428f83150daa)) (q (w 0x2cec1018dcb031e 0x3794492852d01da 0x147c18a808917ca 0x2f9459d8199017a) (w 0x2cc2044cde5031e 0x153c2b6856f04ee 0x2f428f809d0112 0x2f9459d81990a46))))))) (q (q (q (q (q (q (w 0x63c29f853b0a5e 0x14c6f289250a7a 0x27600a8d0e8113 0x249404e8d010111) (w 0x14bc5f280531bca 0x2fd436a8be10a76 0x1ad466f40538066 0x272044c73d14be)) (q (w 0x5762a18ebd0a66 0x2c2a04ec0190139 0x274404e419f839a 0x80e0e6819f183a) (w 0x133a111c9231aa9 0x240a8817f00fa 0x5fe3ef8cc482a3 0x89e32e85791685))) (q (q (w 0x1bd44b183611c61 0xa4600a8bda84ef 0x27214cc3651a11 0x166a169c5350a8e) (w 0xd460eb84fb0a7a 0x5d21b0c1b3003d 0x33ea0bfc6f502fe 0x3c8463443d994b2)) (q (w 0x31fc649852f0a76 0x7a436a8f53175e 0x11de26b8b1b17ca 0x24542148cfb1219) (w 0x2cc429d877d09ce 0x15ac2b08569013a 0x147c26b8b1b08ee 0x123e5f28053017a)))) (q (q (q (w 0x12ce71c85f512cd 0x37943b683611369 0x28245028cfb1402 0x1f6c3ec8873091e) (w 0xce416d8a810f9e 0x14c1b880bd0a3e 0x12cc598436197ca 0x1f6c1b8848f06c2)) (q (w 0x2a043ec88730f9e 0x147c029833905b6 0xd86574818f017a 0x197c716857b024d) (w 0xc5436a800b0012 0x135c05e812d0a3e 0x20c44398b54824f 0x1b0417e87d50fb2))) (q (q (w 0x1db46f242fd86ce 0x49c78d859a891f 0x73c26b853f0f36 0x289c59841278eda) (w 0x153c2b5856911a6 0x123c09384b388ee 0x63c02980bd0a3e 0x12cc28f412795d2)) (q (w 0x2cfa247c053017a 0x289c481891506ce 0x15ac2b480c51662 0x11dc5f28adf0a9e) (w 0x14c19c848f0a7e 0x2ba40c780bd0a3e 0x49e4268361024e 0x3a1a1b0c3a517d1))))) (q (q (q (q (w 0x1b2c1d98649157e 0x2f4285812688ef 0xd9c1d38e32891f 0x2c1c71c89b31662) (w 0x1b44029833905b6 0x147c05e812701f2 0x123c4b2848f0bea 0x5fc3368b3c8967)) (q (w 0x3e41b38d5f1e86 0x2cc20bfc6f50d82 0x158c04e44b59c7a 0x67e0cf85951112) (w 0x5fc48484b511c9 0x147c1b382550366 0x12cc0938053017a 0x2c1c4d94053891e))) (q (q (w 0x2cd4247896500a6 0x27e2029cbd115d2 0x8421340bd8a16 0x16a42928527024f) (w 0x1afc718864318ea 0x27c45c285e30b3a 0x20b44fa89c71b12 0x21ec41c887914b2)) (q (w 0x367c4ff86f517b2 0x153c02989f313f2 0x190c23f8276884f 0x9de37a86410bc6) (w 0x26cc23fc76d1dd1 0x27fc02989f304c2 0x2f8c723448f9b3e 0x1db438e89b306b2)))) (q (q (q (w 0x7f445f86f10dde 0x17ec2478033106a 0x109c4cd827713e2 0x296432089f5138e) (w 0x2f6443d883910f2 0x27e46cf89ff0dea 0x9de2a7805313e6 0x16a4292849b024d)) (q (w 0x1afc71885dd18ea 0x27c45c285e30b3a 0x160c4fc89f5138e 0x15842b38f0508e2) (w 0x213c13b89ef0dae 0x21f44168a591072 0x1bd45ec887910f6 0x27cc4fc89ff11ca))) (q (q (w 0x49e2a78d9f00a6 0x183c13bca7919f5 0x123e19d8e46884f 0x63a24dc33b1ac9) (w 0x15ac5004127824e 0x9ec10844b3921a 0xf644f844b58082 0x266c3078d8910f2)) (q (w 0x367c02989f313fe 0xf664fc818f0a9e 0x7b441686bf1b19 0x21e44f88b850bc2) (w 0x183c6c48ac1170e 0x14c4f989ff1336 0xcc1ac854f1b3e 0x27e40c783d906ce)))))) (q (q (w 0x266c74d89b287b3 0xf6609381e907b2 0x25437782371be1 0x295420e8e3f04a6) (w 0x2dbc60b8e370d5a 0x68429f80eb19c2 0xcc44c8253839a 0x49c0f4826106d2)) (w 0x183c44087f507b2 0x367c4ff805313e6 0x13864fc854f031e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,548888),(3,28317910084321058956377862563986749229162681122820),(7,119860593524869),(8,810733705035423879),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1315106069726666765),(15,314474552821352054828417941533),(17,128450877253388956818538501),(18,7674638256168252850309),(20,99516071092357),(23,125355601207437),(25,1474612),(26,108312164221061),(31,108203214755541699262603271),(37,113260906135695),(38,15436669071),(41,2040039),(46,136349105725449),(47,63776814418882587928895620),(58,126034243265919892595023877),(61,1207024624592855044),(66,7563885733033251340421),(67,1139510222869733529),(68,5192928282312582778410246459531412),(70,389300641935207681905832873525591345864708),(78,131956026753228),(87,3434472668208656014158568672651578566181560326),(88,129660504112334830194294803),(90,1108007568822427783),(91,896314743211597958),(92,9408924972110560174242),(94,131948912238617),(95,100067639189659),(96,93696104730988573517619222),(102,11437373174605322559519),(107,131951932645510),(109,4279989567306056674019465418129553),(121,93696104730989123407650835),(123,14647012062339038109700),(126,14647106643980540108804),(129,108202919607636519708975187),(130,63475357754257671850197139),(141,8523395679379462021252),(147,76171514195256862821285960),(154,815235655328145541),(155,594269556464569953976008777876),(162,139104396026025),(166,114852565098911132782436397),(167,1270082716897075218),(168,39881302521181483182598833949612605573),(169,77075699505508196780597405),(170,1135012671898640540),(171,93091900089111838659616788),(172,1031423831812808851),(174,131956228079773),(175,4482878044082744748514611005898892),(183,77380661402831324217852123),(185,633902378359608698477062373582),(186,11437553318590417379350),(188,12886237208),(190,21103847425351937720198863931641634836),(191,314474553079705556549846343705),(192,8191345248066774179987),(193,1135039063399170237),(198,5760439563852157033776580529463316),(199,16913473660),(203,93092785762510957781098546),(204,1376313),(207,77380661375798726639198353),(208,12148088979),(214,864777999537676313),(220,11843372709052802367539),(221,549700692145365843257385468049),(222,72845455256526777952116878),(228,77380661164105355031191705),(237,761196308224704645),(238,1139543212446818480),(239,1153060606586618016),(240,122060220588185),(241,347129889829797740901256458925792344350868),(244,1966243),(245,633901773527709959895014408364),(249,116011228913830),(256,99517413433477),(257,9445813950610568093841),(258,127558718234757),(259,8412530547011919970436),(260,1026919682631049348),(264,32038674285319895036256262),(265,1324114369768120326),(272,107598678099293235598630948),(273,21103786617750205598234630134027255833),(275,77380661434359820211380431),(276,1035923583082487942),(277,1035932929870848134),(279,279807395833728110513388732462),(291,1806001728584532012),(293,38388006967746293205008432),(295,108505778346419773397311553),(297,75262310753562756987887688),(298,26296534923593984560586777),(299,140752186507423),(300,111225344855152481960271920),(301,102266259734690),(304,38388006967746290789048373),(307,574473093752453553245775782020),(311,108313439240333),(312,16980123831),(315,14130777986341253455932),(319,86441664311034065799340054),(320,108203214755541699464142895),(321,1040435979809603753),(322,1153061706299334801),(324,108203214755541699262930991),(325,19608344260406572436133050232445648910),(328,981900731069595794),(329,1144046262788145329),(332,35061247124807245331931161),(333,122060220457095),(334,1144045712428351679),(335,131402243891334),(347,1035947775090065607),(349,72845455265533977341075596),(354,8892199937772761645215),(355,614090803742624650714901151877),(359,1085498367919267985),(360,968374537346662550),(361,139104328851662),(362,77380144848943670346965168),(363,10939998260),(369,15827698258648691277843),(375,1148538865218756761),(378,80273342496881),(381,419245490366227134823456305071734728589318),(382,2535568626940742290180798155210788),(384,93091014604860055328292869),(386,136905774579798),(387,17047003262),(390,103366039601204),(397,11437260579666835849238),(398,122060220211335),(401,14093623317),(403,7181353014),(406,104465886920854),(410,1107989974220185750),(416,136904567349417),(418,968380035039117471),(419,126035017979635242799374362),(421,140754468716763),(422,1130507421997170850),(424,9445872496306212577425),(425,16712007895),(426,16980304020),(429,67128589932964404224782481017440477216),(432,2535593373952841004539380874076182),(433,139104932896956),(436,96718751551107551914565649),(441,1085494519158989007),(443,130871717355236746605019144),(445,851279847053607069),(447,77380587539282836839481501),(450,139101174472756),(451,9445881521099733713055),(457,5152281742740121750094793346826382),(458,7084410015749225414812),(463,14610298723676822274079),(465,2251609940124150302693580440264748),(468,135252682399907),(471,1720444884026351671),(472,14093884494344268242975),(476,869299743725289634),(477,869299742987010207),(478,1148524020670759074),(479,477901076671890490673880834183),(482,869282149525799048),(483,140201625657519),(484,1148536115432800415),(485,860288145685758111),(487,1148522919883980959),(491,15237582629113283747895),(492,76171514195256862820597814),(493,1842008532686258180),(494,10939588632),(495,1144019320927789214),(498,140752186957984),(501,26296534901074886576562205),(505,108203546837467422681391177),(507,132505916678289),(508,932332544510337159),(510,9076834032590347944070),(514,14765301893),(516,9445602263833949544608),(519,1148557009711145167),(520,16980303893),(521,1031424932129874068),(522,9408974517204690960591),(523,8523395679379461947524),(524,887298196832829572),(525,9187478466033005797508),(526,950348591616016516),(527,124804368744580),(529,107599010100150317097787465),(531,38388006967746293205286972),(535,125358017388676),(538,108203214796074095909396553),(542,32702415028987521927355516848328005818250493804588),(544,118211392774279),(547,9408915964910768808070),(548,126457663250566),(549,631418941018700614773031190662),(555,191323345494044),(556,869296994543542434),(557,15053020595190753755202),(559,1108003719927660679),(561,118211459932317),(562,932334193106534532),(564,1062977070778040357),(565,135254628819079),(566,127008022716569),(567,14832746659),(569,37783433336941040001228877),(571,314473646385435442612294574127),(573,3969690555134157295794631275832246199942234148),(575,136904567169193),(576,1052281677784264068520481103889),(583,314473646274561299195126587417),(584,77380661420849020725223623),(588,2150170653798176453410861072367660),(589,96716463925156082155233305),(591,126941269766614630185615374),(593,130302598029444),(596,16711360636),(598,1153061708514320544),(599,8560329704324594188454),(600,8117288052495154815109),(601,1026943317298561054),(602,32039153918684608376176679),(604,277331515939669825596911108140),(605,309519165813126866774155403312),(617,2150150844642001512495151921020932),(618,6383334645262242160775),(624,623997044287544220226337382425),(625,8744788131264694026421),(630,77380587539281739475484824),(633,1148539965535690905),(637,1139530566922281105),(640,122060220711062),(643,96718234826097957221376017),(644,21104030014080092151882122247295901716),(649,14093884498194169970782),(650,2474681780119004701627357191184404),(654,140754468438164),(662,131951194325124),(667,8080394567646874599564),(668,1139531116677685405),(676,981897979001733253),(677,626470203840244957347201654932),(678,9445872513899338244253),(687,262472003637517751443241058334),(690,1126020317460029597),(698,9150553446643297149060),(699,140202430685341),(702,136904097587335),(703,9371950409823261671582),(705,136905708314793),(711,13245334269153927553118),(715,77078356133923176580382879),(720,19608019637851744244579809760379093014),(722,126035977494082992298827836),(725,107598678058758090038738980),(726,107599010140684363212816420),(729,1121523862712123545),(732,1035927981531652233),(740,2576175541549805776640902447751193),(743,131407277514886),(744,7637744768020833730696),(748,1071984270166769830),(750,13208440776058035019846),(757,1085494519158710445),(760,14093884494345342033979),(769,122059750613137),(770,1711436585125765173),(771,990905728213704849),(773,14429905055),(775,14093884498193834369118),(776,122105677222655503525879852),(777,14765670421),(778,103366241058963),(781,14905541226988472623148),(784,309519165997544756919495245870),(785,138554573168781),(787,13171547294508356788318),(792,9335137989766461898914),(796,1080994217999302828),(797,1135039063399170220),(798,1135037413527748797),(801,108203030288100962368938063),(802,108203030288100962167349295),(807,72544072572557129944342660),(812,77380661380303427321823394),(813,77380144848943670346776751),(816,77380587539282838114705577),(817,6641530511650326749316),(818,633902378470275652120437309614),(819,1040435979809603750),(820,1144045712428351662),(828,13171538280711226884156),(831,17114800321),(833,7674566190327676313649),(840,6752301057431852613767),(843,77380144830929270763659426),(850,37782916733511589930901524),(851,111225344864159680946511889),(866,5192920845301511531941116196913302),(884,869282149525799059),(885,1121522765952377038),(900,9076816018191838306482),(901,9372081033455184044195),(906,1711436585126035516),(907,2535581006341135292622127065735221),(908,92919001415825),(910,135802303979684),(916,136904768290942),(918,63473212966837899587181743815665393708),(921,1148554808607260870),(922,314470018648552225717470101535),(925,136905372475561),(929,1153061708313116862),(930,7896021713497137275014),(932,1148536116439687321),(933,77078356160951921304895650),(935,14093426709),(936,140203907580111),(938,124826276857169123924820030),(940,77077913376038258994585776),(942,139104932995241),(946,1153061707843297487),(953,756683909819277361),(954,160632552899383761503378287184471839129619),(955,1769950938648330244),(956,14647043593583743614985),(957,1135037413527888044),(958,11437553313092724842521),(959,1823994134176776196),(960,636377351706831180215142916232),(961,9076662876011016405140),(962,124824616379946375282081811),(963,1032479775975929095683020595220),(964,103670074928321627548999702),(965,1751958533056086060),(966,3514653),(967,11843318661460032880688),(968,124826092412252981700476978),(969,3318029),(970,124826092160020613624643610),(971,309520675531366173035708284950),(973,14094467229),(976,127241508693904909555367944),(977,3514649),(978,3547417),(979,3318043),(980,314470925933374897526839713823),(981,3416349),(982,3651220004337564696208417439096887),(983,9445818439365110792249),(984,3547421),(985,633883636688441236072824627301),(987,120960708747417),(988,3547423),(989,30225580658762184805892100),(990,3252517),(991,3252519),(992,14942340130748496445506),(993,1783483730447679532),(994,126035018231867610875183154),(995,1819512527466643500),(996,1842030525603495980),(997,127243944051482240049889330),(1000,125908846542981),(1001,815239503753126021),(1004,3547445),(1005,3383607),(1009,74357461301979076927676551),(1010,3547447),(1011,15369609364),(1012,940927521757194316084163289133),(1018,3547457),(1019,3318109),(1020,139102650900633),(1021,7261652348470038079608838326902822),(1022,3449161),(1023,74357424408490929508958342),(1024,16980304068),(1025,1026936175909347460),(1026,14610298737421724516418),(1027,29324209041338120192088258409413216616569408618527),(1028,92368775725188),(1029,1026900988382969956),(1030,17114833115),(1032,3383639),(1033,3449175),(1034,12654930360857547841574),(1035,3514711),(1036,135254628819094),(1037,140751448309855),(1038,32039965719552235623956508),(1040,287221736446443472858439221268),(1042,96718234826099057001496593),(1043,1134987379439861884),(1044,1143994578694602878),(1046,3416421),(1047,3449189),(1048,3481957),(1050,136899465904180),(1052,3449191),(1053,3481959),(1055,125908510998661),(1056,125908846616709),(1057,2271899778577775274351287710793772),(1058,8560329705974398378119),(1059,136349240819719),(1063,3481969),(1064,963850593599782998),(1066,1148524020133961863),(1067,819735405523927094),(1068,37363895547520873333259524109595395623388837290013),(1069,684627416702812184),(1070,1148538865956954265),(1071,657604719426961424),(1072,80273342496840),(1073,38388006967746293205008422),(1074,140754468872411),(1076,1126035161940942995),(1077,55313964661118766353457176),(1080,129359674799147903906914324),(1082,3137893),(1092,140752254001312),(1093,7084373967159050666048),(1095,869298643609600052),(1097,140754468692183),(1098,76775645023141753464889494),(1099,9372053975570247237780),(1104,91819959591047),(1107,1153061706769506511),(1111,11437274089914821238809),(1114,9445881510652762874046),(1117,140754468610253),(1118,3434472669205577010997255577311419462680887300),(1124,115458989695109),(1127,9445881505704490688672),(1133,1139543211775754445),(1136,84122706968709),(1137,8412530547011919970441),(1142,16174989398),(1143,1108003719927357575),(1146,9187334333252542603411),(1148,118210789040263),(1151,7785390790851347792020),(1154,9408663735840825090183),(1155,711649014467035166),(1160,1044931881714360377),(1161,108203399286036679835312166),(1164,28317776302992558027903688022739890441053253287940),(1166,968374537145360519),(1168,15053034108739421585474),(1170,15302303891),(1171,136354073264332),(1172,93694961046367352297766943),(1173,1148522920622260288),(1174,16712081577),(1175,7268841412844082880644),(1176,118210788843673),(1177,1116993323170717828),(1178,111225787599526599590420497),(1180,9408969986661927780404),(1182,968382783818088601),(1183,824242854582845526),(1184,1121522765482082451),(1186,2064508),(1187,7895967656007152246870),(1188,1148557009308385490),(1189,77379812613877415105822880),(1190,8080390062947265814670),(1191,9335020874183434502290),(1193,10872922265),(1195,126035128867289459990233148),(1197,72544072541029185182908548),(1201,14020088513050473963580),(1207,7748766888976957276835357435682910),(1212,7748766872050815147554488925798470),(1213,1080948033208762500),(1214,132504910045344),(1215,8560329707622524969126),(1216,140202162667655),(1217,1139542661549727878),(1218,13758529669),(1219,1040449725516685447),(1220,84122572824712),(1221,114852565098911131977130029),(1222,136905372475464),(1223,136902150586440),(1224,14698324121),(1225,1080982120351064196),(1227,1031444175529820365),(1228,1144051210120052761),(1234,139654687867004),(1237,96718677764131257143500817),(1239,71939646596776409890603142),(1240,14094540948),(1246,111225344855152482161532945),(1249,14056991010046415265854),(1254,1153061709319733421),(1255,309520072839492420532810653728),(1257,2576128490155799620174094440783916),(1258,1153060608935755924),(1259,1148554808942387357),(1260,6752310062980900307046),(1261,76775644847480476873769104),(1262,2576175538829464527169595507990557),(1264,5152348602382944499075917903282326),(1266,136349240836228),(1267,140752388202656),(1268,127008022716563),(1270,9408663734191759048854),(1275,711647910324084761),(1278,14020088505352482889757),(1283,14020088509751603241019),(1289,77380587570808036982833302),(1290,76473819180408546650243222),(1293,140752388104349),(1296,16644751385),(1299,38388006882151508784439321),(1302,9076667379610442629270),(1304,14093884491595489198127),(1305,130870573778717861306884118),(1306,15089733919010300411908),(1308,1085473625350619293),(1310,103363288014900),(1315,96716463916146683877253149),(1316,76473782579684604398510133),(1317,846776247090651269),(1318,14093884498194169839678),(1319,14093884498192558907423),(1320,89070979195028),(1321,2353039321721917269672125079879748),(1322,116010624778388),(1323,124826276857168573095288894),(1324,3416445),(1325,14093884498193834369086),(1326,92369245610118),(1327,1153061708313116883),(1328,6715326495144419672197),(1329,2576175532481275687022846613389334),(1330,544759509646406076895413289100),(1331,104465886683271),(1332,7748648029807043665453314189025305),(1333,136349710622855),(1334,1153060608667254932),(1335,16711483516),(1336,135252212474006),(1337,17114521750),(1338,140202162249881),(1339,3383679),(1340,3137917),(1341,139104933036225),(1342,2576175539735826751408598570754077),(1343,2576175539736601708340871393149008),(1344,93091900048575593386844185),(1345,1080948030724882448),(1346,1153060609405583580),(1347,594281042255989469686505963633),(1348,87421443293320),(1349,108203214782563847118823494),(1350,120960373399705),(1351,136350246895646),(1352,3121473),(1353,17114833084),(1354,689133215487098910),(1355,2352974934330993490893130210467860),(1356,77380661420849022000488638),(1357,1148518522240098454),(1358,128105990357056),(1359,15347983837391013412896),(1360,314471831225602389870454898708),(1361,1108003719927292057),(1362,14093884498194169970750),(1363,11437373172956122243091),(1364,14765711493),(1365,14093884496543291547703),(1366,3137857),(1367,9445602257236074447005),(1368,549915913207270752794039535923839021449238),(1369,1040457421293019305),(1370,135802303979668),(1371,92369245610012),(1372,420610109544301462175157514935315024281644),(1373,1153047963343839392),(1374,92369245610036),(1375,14130714927699797540944),(1376,16712007863),(1377,136349710721076),(1378,1139543212245614780),(1379,63144577091461501332324790973709590548),(1380,1153060608935755936),(1381,262470492037476332793191841836),(1382,17181909207),(1383,17180573768),(1384,16979787800),(1385,17181909175),(1386,103366241001619),(1387,12617949331),(1388,881448370804924729788666781701),(1389,631407152995754114171500994708),(1390,9445872513898734166197),(1391,14765711508),(1392,1139547611097391273),(1393,855784545856987271),(1394,1153035867172413600),(1395,139654620700759),(1397,16979828883),(1398,860288146155643045),(1399,3416373),(1400,1139511323186667653),(1401,824254950418931862),(1402,1148522920622260386),(1403,11843381719550256488479),(1404,1031445275376517253),(1405,963858841211682880),(1406,86321931665544),(1407,128107198849172),(1408,3383655),(1409,314474552895139031673011953689),(1410,846786653651258483701507989526),(1412,139104932987028),(1414,1153061706299334809),(1415,38388006967746293205024816),(1416,633901471333153050184327233708),(1417,1040449725516734599),(1418,120958427103380),(1419,16711483518),(1420,96718677547956825762471984),(1421,127008023134415),(1423,3121461),(1424,3121509),(1425,11400650854583918886972),(1426,2535603292888287675761057945911316),(1427,1026941675414102148),(1428,1035912036934795292),(1429,118208238657683),(1430,1139547611433148585),(1431,21104030021515892747557267085877198886),(1433,17114833132),(1435,2576175539735826751411898984890400),(1436,2393485283571957786742675072081942),(1440,16980304005),(1442,314473645684251975838515740710),(1443,1144014365272825887),(1444,13758783636),(1445,1139514621721690274),(1446,139104932995287),(1447,122060220711091),(1448,309519165776233357734404456468),(1449,15385147574505182167100),(1451,100617461989524),(1452,16712007873),(1453,93696104730989123407880230),(1454,93696104744503220824875046),(1455,8892199938873548357792),(1456,75262384554053699334561942),(1457,74355948353677314230747160),(1458,14020097521899197399100),(1459,14020088513050138124341),(1460,38388006967746293205090369),(1461,8855464076159572877366),(1462,1139547611097202752),(1463,14698127508),(1464,2352920464969264934159934936055828),(1465,11437661439067005837365),(1466,11437508280944943357974),(1467,136354408792223),(1468,2535603292888877994092713793224736),(1469,309521886043632799601534566432),(1470,68916520161278526005371012),(1472,9445602257235940229279),(1473,7727890247903465320234632484626505),(1474,1080989263283986504),(1475,103366375415972),(1477,106113676853272),(1478,9224480048822248685746),(1479,2576168110282645202702860428959782),(1480,1153060606586691772),(1481,1139516821281816738),(1482,1153058405952585881),(1483,140204713058509),(1484,103366375415941),(1485,99517749108884),(1487,309519165702320283398980214801),(1488,1040432131183288470),(1489,8194885795656482901275589967519776),(1490,1044961022799282309),(1491,1040432130579177619),(1492,9408663735841026490518),(1493,963854442091814998),(1494,14020088513050473963612),(1495,135254830145686),(1496,136905372770519),(1497,14020088513050473570349),(1498,76169411045732989051043988),(1499,314474553079800153585719427120),(1501,990910129481449631),(1502,1144031961552592921),(1503,386578382959305066761281567924922548912145),(1504,14765162565),(1505,3002106140506260349597222644973585),(1506,990910129414660256),(1507,14430011540),(1508,96718677547953526690521113),(1509,309519165776233357734605922340),(1510,11806641322452408827960),(1511,14093884498192089227295),(1513,9445818464106941358256),(1515,1139543212782297220),(1516,14093884496544566927454),(1518,999917327058518166),(1519,77378373745326065200660625),(1520,16712122561),(1523,1144019871287582878),(1524,2535593373953062369972965936988182),(1525,963857191877664901),(1526,16711868609),(1527,13171538285660035973180),(1528,1134999475543613501),(1529,140753663271072),(1531,1117010917370028164),(1532,1148555358362935479),(1533,139654620749947),(1534,1107994922022486151),(1535,13208332683068834390054),(1536,314470321470415540720478142508),(1537,77380587377125211902304409),(1538,9076834030390988685449),(1539,14429888669),(1540,139104396083388),(1541,105558955261977),(1542,14093884498192089145375),(1543,9445872502350774812829),(1544,869296994543485073),(1546,1153058409979240617),(1547,14765432965),(1548,140203907670235),(1549,1153054010188095648),(1551,389300641935232441916208542080267184160785),(1552,824258248953725061),(1553,2576175539735826751410799204630559),(1554,9187509969790390550692),(1555,87971199107205),(1557,1026940575902449812),(1558,74357129229031411410845828),(1559,314474553079777633937241219137),(1560,77077913330993465621053602),(1561,1148524020133937318),(1563,1080981565830127687),(1564,9076843046387410083975),(1565,115461875736729),(1566,314474553079768622890031177759),(1567,11843381719552337100862),(1568,118210654806169),(1569,6936696433976968110220),(1570,1135012670489198653),(1571,314474553190408551085203972127),(1572,3166850113202627131669033295454382120826470417),(1573,9445818439364506919072),(1574,7896071240446439505981),(1575,14093884496544566927422),(1576,8855256897381701705751),(1577,886400735498763035596462563366),(1579,14093884496542821785631),(1580,9371810785588952809630),(1581,314474553190408551085539557407),(1582,1148550410090569881),(1583,1031423832416747653),(1584,127008022913159),(1585,1108016912255041711),(1586,1107986125795221654),(1587,2576145825245690521095919175467039),(1589,108203214782563847118823462),(1590,1040435979809628310),(1591,136354877857879),(1592,963870386419851397),(1593,99517749035161),(1595,77380661434359819607441570),(1596,2576175540340363448195508410384416),(1597,1157546610537955464),(1598,130870389230212331186946065),(1599,1121518367771648162),(1600,96718751334932020552007711),(1601,115461492395531351081336883),(1602,63777589254200074196631684),(1603,815249400767201437),(1604,138003609215111),(1606,16712081637),(1607,16711688375),(1608,16643711001),(1610,1121500773102297223),(1611,314470925933343368481358725158),(1612,1121528813266370767),(1613,16980263060),(1614,77078097834466849771413710),(1615,77380587633858430155210914),(1617,108202919607636519910301769),(1618,2576158208877581997968002529034272),(1619,76473782548155019363393668),(1620,135800424702085),(1621,314474552120375782775898505247),(1622,1153054010657964239),(1623,9297978754048064987190),(1624,9298194926832661831741),(1625,1134992872836702269),(1626,1148518522441425049),(1627,13208364209366677250121),(1629,1143998427991883804),(1630,633901773896658357116427010258),(1631,37783470270965980770877486),(1632,287228385649131817761157406740),(1633,6198858197875379323026),(1634,14093884496544365289527),(1635,127556302217379),(1637,14765670533),(1638,103366241173637),(1639,7121222419309793493125),(1640,136904634491095),(1641,2535605767862373051751216791896108),(1642,968373436358566035),(1643,92919001432209),(1645,139105067106508),(1648,120960373399709),(1649,896315842521899142),(1651,13154623641),(1652,13577871053491706593360),(1653,855784545857036423),(1654,8117513257767505510534),(1655,67103020661321796974485639),(1656,106113140949128),(1657,115758115495227372037423126),(1658,107599010140684363347304516),(1659,96718751334932021088870425),(1660,17114800374),(1661,14020097521898996146236),(1662,15302434957),(1663,14020088509750529450013),(1665,1117010915759415428),(1666,14765432979),(1667,136353804632183),(1669,103366375415956),(1670,1148557009375387855),(1672,1139542110049312935),(1674,32039153918684608174850087),(1675,13171547294508356788286),(1677,126457663250599),(1678,108312969494662),(1679,918838238302544004),(1682,118207567093831),(1684,981899631423455377),(1685,62871780364728737918419079),(1686,314474553079768621790184005663),(1687,9150584977888808198276),(1688,1117010917370028062),(1689,125356339265668),(1690,124826276771579287373799446),(1691,129757943210147),(1692,1040449725516660871),(1693,139103590449315),(1694,74357424264358147099312296),(1695,125358419640452),(1696,21103746043025966491407435462085197854),(1697,2576175539735826751410799204818976),(1698,126457864577158),(1700,609133602644441514852582883474),(1702,1035947774888738918),(1703,108505446021268330798006310),(1704,118209782268051),(1705,93996048654502607250948104),(1706,96718751334929271772938265),(1707,111225344864158031679070225),(1708,62871189992352237745176712),(1709,14130498728526183071776),(1710,8892118861433455886476),(1712,105016045478050),(1713,15436906723),(1715,135802840621203),(1716,5829873724570430832665),(1717,1080963426908545158),(1718,14094172729670303096935),(1719,69519950026403262925840521),(1722,8707908163813708087502),(1723,119860593524904),(1724,130307430326404),(1725,100615985504404),(1726,93695551342177711003418671),(1727,9408979023552291987618),(1728,28317776302989068642133190450579977017154502541316),(1729,1117012568382750917),(1730,74356059200793093166407842),(1731,131956831748201),(1732,136904567087273),(1733,14020088505352482988085),(1735,103366241173657),(1736,136905372795073),(1737,9076834030390988685446),(1738,6678405983748827086872),(1739,87971198992517),(1741,16980582646),(1742,932334193576419462),(1743,2089209),(1744,87971199107219),(1745,14832746664),(1746,140754468831420),(1747,756692158841544836),(1748,99515802632216),(1749,1139548160853377244),(1751,87421443252359),(1752,16980582583),(1753,16980148372),(1754,130306893521044),(1755,87421443276936),(1756,136905708413121),(1757,14093884491596093440062),(1758,968361891083649159),(1759,103366241026201),(1760,16510681256),(1761,9076622342513583448217),(1762,1121524411662123108),(1763,87971199090823),(1766,1080990362929848399),(1767,9187302805307445731481),(1768,1153058410315260133),(1770,14093884498192559169598),(1771,824251101457080452),(1772,135254360244374),(1773,887312492832915590),(1775,106113140850821),(1776,74355948493304303493226628),(1777,1139547611097129129),(1779,139104932782273),(1780,314473646385435442613838397520),(1781,14765711556),(1782,1153039715999948945),(1783,262463237744553761983627837444),(1785,14362673177),(1786,11275534423),(1787,96716463893624286150385689),(1788,16644808910),(1789,1035925232349929606),(1790,869294245831614633),(1791,140754199838774),(1792,100617461989529),(1793,93091568025198314727579668),(1795,100617462030469),(1796,62870046294216368882516103),(1797,932349587141869713),(1798,129660762420795607546544150),(1799,14094147737),(1801,1153061708514320574),(1803,8892123361184792559752),(1804,139102650802329),(1805,1126021967331451037),(1806,869282149525799060),(1807,314474552120375782776435367961),(1808,1080990367291875392),(1809,1062975420302393508),(1810,1040449722295509145),(1811,93091900066591091609247764),(1812,38387896242220013063675951),(1813,122060220588179),(1814,1108003719927685270),(1815,1108007568553951367),(1816,14020097521898996146268),(1817,2393485284176568275008928950255638),(1818,14093884498192558989367),(1821,1044931881915957381),(1822,140204443951261),(1824,1153061707104641181),(1825,968389931113570457),(1826,67103316016394208050987140),(1828,4828269243116819972885765104556769432370823174),(1829,120960708944025),(1830,968373436022988947),(1831,1153061707105099984),(1832,14765236371),(1833,279808000370424893023302664236),(1834,864795044384989340),(1836,1153061706366836926),(1837,5152356030023180206816579912515638),(1838,92919404109959),(1839,126036604642849102045700197),(1840,93996380822013768234164253),(1841,1153043564357755033),(1842,1130529965207118029),(1843,1153027620231053465),(1845,2393485283571957786742675004956694),(1846,70126220951341721758015622),(1851,9335169524312118608078),(1853,9076870068535266394247),(1854,9076766458802244731033),(1855,100616052613267),(1856,87971199082632),(1857,1085469776657326242),(1861,7748672788607977055102741042888751),(1864,100616253898804),(1865,1116993323573371012),(1866,140204444524713),(1870,136905372393641),(1871,1116980129031184516),(1872,74357830281905344559308966),(1873,136354073288849),(1874,1116985626589282441),(1876,74357498236005668105822343),(1877,2072744),(1878,3969690555134157295794631275832247299990831150),(1879,716156463525953590),(1883,125732638950776796537569302),(1884,111225344864161882049978405),(1887,1144014372185055295),(1888,115457101795695838296924199),(1889,7896093772740442660997),(1890,140204377366732),(1891,136905304817776),(1893,108203546837467422882717769),(1895,1112516666678870180),(1896,9371662145907978174590),(1898,69289579402852891287114965495422181477),(1899,74356280534697629862477956),(1901,1117025213370474700),(1904,126456051982423),(1906,1121524411662205030),(1908,140754200338601),(1909,1153058405146722376),(1912,139104865722574),(1914,7084265880767993774144),(1915,2576145826151573220057150113767430),(1916,124826276857169123925016614),(1917,92369781784606),(1918,1117024664284897353),(1920,2072825),(1923,16980582615),(1930,8117414157133615865989),(1933,125358352932996),(1934,93091568025199964062130196),(1935,11474446838078146068542),(1936,125908712800453),(1937,36391186522030295863961056291794813060),(1938,1116998264529788953),(1939,16980517024),(1940,139103523455180),(1941,1153054009650839711),(1942,1080948033208762480),(1944,864796144030818462),(1945,139104395731097),(1946,1153060607593316540),(1948,1153042464779018393),(1951,14093884491596093415511),(1952,66497672316802844511502468),(1954,1143996227424518168),(1955,124826276740054089982205983),(1957,21103644591356310488466182758950354988),(1958,17114800311),(1960,125906229543045),(1961,135254830145734),(1962,115460348697398782632910958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c28cc7b31dd5 0x49c27089b30eda 0x367c4ff805313e6 0x1462270c9f9031e) (w 0x72c13089b30eda 0x27fc27088bf106a 0x49c4fc83d913e6 0x3c046cf8053031e)) (q (w 0xf6637a8b7a824f 0x63a093c92d024d 0x3c044fc89b304c2 0x27cc41a892d16b2) (w 0x17ec6cf89ff00a6 0x126a270cd891336 0x226412988e51966 0xe9c44087f506d2))) (q (q (w 0x27e43208937198a 0x1bd402989f3125a 0x367c4ff8f01031e 0x21e41508ed484a7) (w 0xccc52d8b0f008a 0x1afc64a821b0736 0xb944f88b8510c2 0x266c36c8d891c0e)) (q (w 0x14c4f981a104a6 0x24b44fc8d9f13fe 0x22f2129cf01031e 0xa943e587d905ee) (w 0x21cc43681f104be 0x2f2c125843b0206 0x93c5b4842712c6 0x2b044f885e10b3a)))) (q (q (q (w 0x271c0bf899b1b12 0x27cc32086c713ea 0xcf436086f500a6 0x2e142e4417f86ce) (w 0x266c3058d891212 0xcf40bf826113de 0x14c4f982530066 0x63c37a892d13f2)) (q (w 0x5fe6cf89ff1e02 0x6940e389dd1211 0x266c47289f10f66 0x323c50d8acf1dd2) (w 0x63c0bf89b30eda 0x49c4968f0113f2 0x367c4ff805313e6 0x1db40ea87b2824f))) (q (q (w 0x29dc2f8821082ff 0x10443382a50556 0x2da45b388630496 0x5fc4d9826106ce) (w 0x27c45c286f50c82 0x24b427084a913f2 0x1b1c09388bf106a 0x14c4fa89f313fe)) (q (w 0x29dc6b640419b3e 0x94e1568c80824f 0x97e2ce85e30e2d 0x296a17bc53f1ca1) (w 0x13861d68cf7155a 0xed43f2888114b5 0xe9c5f445198efa 0xb6c1d38b708a3f))))) (q (q (q (q (w 0x14ce21d8ef68a57 0x1c34566875f12e9 0xe0e1c180328a6b 0x35da2a1c6d31b71) (w 0x3bec12b897d1e56 0x2a5a2bcc3e111fa 0xcc69f8371018a 0x142c4598b951952)) (q (w 0x664444853f11b2 0x26341da86ed0d5a 0x2b344b3854312ee 0x1dac2bc8c8f12ba) (w 0x25d464689690d7e 0x332c59345439e02 0x1ab42a18da30b36 0x150e646876b0dda))) (q (q (w 0x150c0ea850b1165 0x26343b58acd12ce 0x1be0378e808a87 0x368c26183f905ea) (w 0x139a17ac5950b32 0xbd22bccda31e42 0x15e4444856f0a7e 0x180428588b31952)) (q (w 0x1bb412b86ad0de2 0x1db42a1897100a6 0x2b344b342f5838e 0x25943b682f50af7) (w 0x1b4c2b1816e85eb 0x28cc27e45c980a6 0x1b3c52d87891102 0x10dc080855b14de)))) (q (q (q (w 0xed4029896b0332 0x150c4b889770af6 0x257417a88fd0eda 0xbd66cf8965191e) (w 0xca2a1cb950065 0x178c67a457b9b7e 0x17d67908dea8bdb 0xca32ec1111c39)) (q (w 0x1d6c2cc465f999a 0x1ac63ad8a1a8cdb 0x16a236ac2f512e5 0x1c238bc61d1d72) (w 0x34a23b5c0ab004a 0x10a42c9878996de 0x22cc673853f01be 0x6ac0d7888d11b2))) (q (q (w 0x18023ccc1a50362 0x10b44bb872903c6 0x42c0d5880914c6 0x117c71688d901e2) (w 0x148c6d1853f17e2 0x13a4275895f1362 0x6644b982f50dae 0x23f438684d7062a)) (q (w 0x1ca60d5801e83c7 0x1ca436ac6d512bd 0x37c4c088d912ee 0x25b40f18abd14ba) (w 0x25ca0f1c8fd09ae 0x259c69a854f18fe 0x298c70f87eb0a46 0x3ac46c8c450936)))))) (q (q (q (q (q (w 0x66407a851f0066 0xed4365870d123e 0xd9c295451f87c2 0x147c4598abd0d82) (w 0x22ca28fc0c50332 0x147c0d781ab156e 0x1f7e60380328a3f 0x25cc58b851f0da9)) (q (w 0x3ae07580328a3f 0x257c3868c4506ce 0x20263608e028dab 0x1dc4320805312d5) (w 0x1e52426c97712e2 0x131c46d4877828e 0x147e28f8dfe9133 0xca3c3c6c10f0d))) (q (q (w 0x15cc64e40dd81ba 0xba4019446788ce 0x1bbc2da820685d3 0x13bc35686bb040f) (w 0xcc58a8c17151a 0x305c1038a548ae7 0x13a435d86ad09de 0x16d62fb8968840f)) (q (w 0x50409d80291b4d 0x330c19645f78066 0x22f60e1810f11ea 0x302246acb990065) (w 0x38c4c248db8c5e 0xb640cb8b4891eb 0x15ee1b8857a832f 0x248e3a4875b114d)))) (q (q (q (w 0xca112c2250bbd 0x7d4019438d871a 0xc2e185803283eb 0xca187c30f0065) (w 0xcd401942018402 0xdd61ba8032866b 0xca1c0c3810065 0xc4401940e581ca)) (q (w 0xc4e18980328623 0x3ba2efca4b0065 0x39c01940ef85e2 0x35606a803281cf) (w 0xca068c0d10065 0x38401940d981b2 0x3b6076803281c3 0xca0fdc1fb0065))) (q (q (w 0xbc41cc42e585ca 0xb9e17380328733 0xca1bec37d0065 0xbc410441fd83fa) (w 0xc2618480328413 0xca1c8c3910065 0x2a34019438f871e 0x25f65c38032926f)) (q (w 0xca3c0c7810065 0xdec019498d95e2 0x27265ab803286f7 0xca05fc2f1017d) (w 0x32d401949d19896 0x28ce61d80329437 0xca525cc410065 0x2ed40194a5d9736))))) (q (q (q (q (w 0x2a365a5803294df 0xca54bcba90065 0x317c0194aad98ca 0x2af666a8032956f) (w 0xca3a2c7450065 0x342c01948e391c6 0x2496492803295d3 0xca578cd110065)) (q (w 0x32540194b07990e 0x27864f080329617 0xca58acddb0065 0x39340194add95ba) (w 0x2cc670c8032963b 0xca59acc730065 0x392c01944138826 0x5660ac80329677))) (q (q (w 0xca2d9c5b30065 0x68401947d38fa6 0x2cf667180328343 0xca59fce070065) (w 0xbc472a471d8e3a 0x285650a80329687 0xca44bc8970065 0x36140194b4b98da)) (q (w 0x2d5e6ca803296ab 0xca0a9c1530065 0x2d7c0194ad595aa 0x21e043803296bf) (w 0xca56dcadb0065 0x363c0194ab5956a 0x1986330803296ff 0xca1cac2f10729)))) (q (q (q (w 0xbc42764b859bfa 0x816102803289db 0xca162c2c50065 0xbc43314b8799da) (w 0x253e178894e8cc7 0xca401c8030065 0xbc43d64b899a0a 0x241648280328f5b)) (q (w 0x2df256bcad70065 0x21540194b7d85e2 0x1e0e3c1803290ab 0xca5cacdc30065) (w 0x35ac0194b999b52 0x4617880109737 0xca5cecf510065 0xb4401949919322))) (q (q (w 0x295652a803285a3 0xca5d4cc210065 0x380401940298052 0x4de09b8032976b) (w 0xca47fc8ff0065 0x4d401946158c2a 0x17ae2f58032826b 0xca133c2f104cd)) (q (w 0x305c01942f189c6 0x226044803289c7 0xca5dccce10065 0x4041b04033840e) (w 0xd8624e855e840f 0x225455980511cd9 0x259a44ac5ef0b3e 0x2832559ca090e76))))))) (q (q (q (q (q (q (w 0x280478081c70f66 0x259c0298a031dd2 0x14c50185191216 0x2832559cab3060a) (w 0x2ace5598bd19e02 0xccc45082310451 0x222404e4231827e 0x1fb20efc76703be)) (q (w 0xb9c35e4bd58b4a 0x18645bc4bdb8e0e 0xa3414b80aa97c7 0x56a14bc37b039a) (w 0xab463c415b8a36 0x37e42fa451b875a 0x33ec50c846108ba 0x1186526887914b2))) (q (q (w 0xe427586231c45 0x244e34a891297cb 0x326c0598e2f1859 0x15a436e84d71682) (w 0x7bc5e540b394e6 0x354c3be4bcb86de 0x159c6fc4be98672 0x249c1ca8e5897e3)) (q (w 0x20342c889cd0c6a 0x27363a68a931666 0xfac4d486e30449 0x5841fc8443122e) (w 0x119426d8c9a844b 0x193a112c2251b3a 0x7a41128a0b0ace 0xfae07187d0844b)))) (q (q (q (w 0x65c4d489331741 0x1fb453b8aef1556 0x1c9a0cbc3f50fd6 0x1ad45448be7072a) (w 0x8745d08ea5065a 0xcdc4d48933174e 0x5842878511032e 0x290c291836507c2)) (q (w 0x2e9c42383da832f 0x2a8418189a903e2 0x1e5457781630296 0xb741f887eb0fda) (w 0x116c117861b0dfa 0x1b0c4f18a2f0f82 0x52e30e847d06ca 0x249c11286b71e51))) (q (q (w 0x185c0a5850d032e 0x290433586c30b46 0xa620a5ca430c32 0x29645634197874a) (w 0x2882112c6c115de 0x1e143bc42998ad2 0x29cc07889fb0262 0xaac1cf8c911416)) (q (w 0xfbc5e4879f0d4a 0x6cc06482250fda 0x290c4f187cf0c1a 0x1a7c1b28a810dea) (w 0x1d5c54c42dd867a 0xfbc1cd82dd1476 0x6cc06482250fda 0x1b7c1b2833d0de6))))) (q (q (q (q (w 0x290c36081971352 0xa643a042dd8dea 0x27ea14cc6f30eae 0x28ec1558acb086a) (w 0x1b7c16e8a250532 0x20dc36081971352 0xfbc5e4827d0736 0x6cc06482250fda)) (q (w 0x1bdc34d860d0d2a 0x290c4f185270df2 0x1f6443987150dea 0xcf434f83651502) (w 0x11242e98e3a832f 0x260427f8d030b9e 0x125451084d714e6 0x28ec4b982ab1596))) (q (q (w 0xe6c1c387470eae 0xfbc5e4827d0542 0x6cc06482250fda 0x1be437b860d0de6) (w 0x245c2b889e30a4e 0x1c5437a8a43032e 0x1a7c54087d910e6 0x28820cbc365067a)) (q (w 0x1bd452181970dba 0x2334792817c832f 0x17b214cca43122e 0x189c2d642dd9a2e) (w 0x157a1c3ca191482 0x35021cfc5270a1e 0xffc3a344438a4a 0x2f5c40043ff8e7a)))) (q (q (q (w 0x3c82288cc091682 0x135c4008e2d1032 0x18365a7830e8ba7 0x1f4a30dc7691599) (w 0x1abc187461d83a6 0x1a962b488ce8c4f 0x1daa0afc15f0309 0x35bc11e46fd899a)) (q (w 0x12142794747848a 0x14aa242c5690e92 0x3bc42cd452b866e 0xd94719476b9836) (w 0x1a7c247478585b6 0xcec1d386cb1c66 0x1f4657d8d968f2b 0x50409e81c30e89))) (q (q (w 0x2407081fb061e 0x2f0c44d47d38332 0x38c423c5e70e32 0x36245068a0106ce) (w 0x1f4c19b899d1b62 0x664020892d1412 0x1f4e3e880531406 0x233e2fd8ecf0ddd)) (q (w 0x36245068b9f1401 0x226c63888e71b62 0x4f438c81c30396 0x24b450480e30282) (w 0x259c3e987d10082 0x335c44d47d19756 0x314112884b126a 0x28341b38619108e)))))) (q (q (q (q (q (w 0x14c5018db1127e 0x24b450480410fa2 0x283c1828cf88fa7 0x280c4968a0904c2) (w 0x12a43e9899d00a6 0x1f4e5058a0112ce 0x12a40728a511899 0x211a49dc3e11276)) (q (w 0x282449d84a901ca 0x14c5018041125a 0x282c3e989671402 0xe6c4e18b668fa7) (w 0x82c199832d05ca 0x190437a824f18d6 0x283a423c6190d8e 0x1b6450688471e9a))) (q (q (w 0x17943e88db1127e 0x28240298a030082 0x9dc52d47d1925a 0xe9c49d84a904ef) (w 0x267419b8d9f141e 0x6644968a090fa2 0x282c0298a030fa6 0x5fc25447d19402)) (q (w 0x280c4b3892d1412 0x1f444da8a0100a6 0xc1437647d39416 0x1f444da876d0fa6) (w 0x251c3c047d19416 0x1aac506826102b2 0x1bbc4ce89b50ebe 0x28245078b590de2)))) (q (q (q (w 0x24b474a85fb1b12 0x14c50187d112ce 0x136c69f41599416 0x1f46174830c8f03) (w 0xb123e9c0dd0281 0x62409842c5838e 0x136c26c8290908f 0x19b6762866c8523)) (q (w 0x24ee19a8b9d1bad 0x24fe60d8bf31aed 0x15562aa855d1039 0x164a4a3c4d71c1d) (w 0x270e44684b7038a 0x15ea549c7571c25 0xa44274457b86b2 0x25ca54cc4ef0906))) (q (q (w 0x2c5c4b945358a6a 0x25c435f85b49543 0x23f41d684e1166e 0x6cc531895d0c16) (w 0x257c029896b0332 0x140c0788aa112ea 0x236429186d709ae 0x247c63f853f188a)) (q (w 0x16d629a897305ea 0x4440f081e312b9 0x14c28185b51166 0x14d44ba86d709ae) (w 0x2f3449f41e392e6 0x1b5444087690fea 0x15e46158a4d0c02 0x159c47e83ad0ac2))))) (q (q (q (q (w 0x6640f1854f0ad6 0x25d426b82f512be 0x25ac55086c70a6a 0x1b5c377897300a6) (w 0x21cc5d941e392e6 0x1b0437a87d91572 0x3ac29f80328a6b 0x2574247826111b2)) (q (w 0x257c4598dc10db2 0x25ac32086f505ea 0x17da2bcc97300a6 0x70c4ae826101ca) (w 0x257c029896b1582 0x15e62bc897305ea 0x22cc2b9c0e50ae5 0xc7c38980f90a46))) (q (q (w 0x25941f986a30d1e 0x21ec3f28a591072 0x984662888110f2 0x257c0cc895d1d7e) (w 0x78c4b386cd05ea 0x25ac32086f50e56 0x313a2dac97300a6 0x23641cd81b31ab6)) (q (w 0xcc27180eb1bc2 0x257c029896b0332 0xb944b986d905ea 0xe6c49d89688067) (w 0x1fd452c83ef175a 0x257c0cc888110f2 0xb944b986d905ea 0x375c0aa88d48bef)))) (q (q (q (w 0x1cbc1cd83351a7a 0x14fc46c81b30bee 0x2e5445980330a46 0xbd44af891f05ca) (w 0x1c340f189670d9a 0x14c4b586410dea 0x375a019c9730db2 0x130c70586710d06)) (q (w 0xe6c31081c50136 0x17c43978f3f111a 0x29dc42789ab1d16 0x21cc433886f0fea) (w 0x14fc389849511b2 0x25840cc85231b46 0x259c36682f512be 0x25ac32086f503c6))) (q (q (w 0xcc360897300a6 0x141c4e1866e8bef 0x21cc43787f5109e 0x188445e87111166) (w 0x3cfc2ab839b0756 0x6645ec85f10e5e 0x1b3417a895f12c2 0x190437a81e312ce)) (q (w 0x1b044b9805312d6 0x17842da85f70066 0x2a642c946838af2 0xbfc0e28607018a) (w 0xfcc35386a3111a 0x21f441c884f12ca 0x14d42fb868310f6 0x17842da80330d82)))))))) (q (q (q (q (q (q (q (w 0x6644b686410af2 0x257c029896b12c2 0x25cc0f1896705ea 0x16540e18df48067) (w 0x1da40f189670af3 0x78c6f945b592e6 0x70c341c8b30bef 0x16d46d184c10b32)) (q (w 0x25cc01989710ed2 0x14fc2b98df48067 0x257c0198c4506ce 0x25cc0f1896705ea) (w 0xce4b98b170e1a 0x63c3af853d0af1 0x25cc0f189670066 0xe9408087848067))) (q (q (w 0x25c42ad851a8af3 0x25d43a9876912ee 0x15e44ae8db115a6 0x72c44688d906ca) (w 0x17dc45981d30ae6 0xbd44af8199034a 0x25ac0f189670d9a 0xcc47e897300a6)) (q (w 0x311426487888b6b 0x1cd41f787730daa 0x22043fa83ad0332 0x25d40f18967179e) (w 0x1cd64b982f512be 0x1e644b48ecb12c9 0x2f3c43d88390e6a 0x21344ba897712e2)))) (q (q (q (w 0x16543af87530ed2 0x14c4b585b50b26 0x78c4b382f512be 0x16d601988fd12e6) (w 0x1cd65e783ad1ab5 0x6640f189671542 0x25cc17a895f0356 0x14fc46c8c4512ea)) (q (w 0xcc47e85b50a7a 0x5d2019c97305ea 0x21e43f287c509ea 0x3afc37a8dd51102) (w 0x78c4b386cd12ee 0x167435f80330a9e 0xbd44af805312d6 0xb6c755897512e6))) (q (q (w 0x2b4c2a18d9f12ba 0x13d6341896912e6 0x83c3f28aa71c91 0xb6c71a8b451102) (w 0x257475f86c106ce 0x17dc4598ad30a86 0x25840cc89770dea 0xbd44af805312d6)) (q (w 0x153c0f1896712e6 0x168c75589750066 0x147c277454389ea 0x158c47e8da31e42) (w 0x13d42a185710ada 0x25cc75589750066 0x17b436a8bc089eb 0x20b44b88581084e))))) (q (q (q (q (w 0xbd4426851310f2 0x13d43a989770ed2 0x3aac4ba80330a9e 0x25ac0f189670d9a) (w 0xbfa28fc97300a6 0x15cc01e8367015e 0x1a84459814d09fa 0x142c2e686a30d1e)) (q (w 0x25946c384371946 0x296440988390a3e 0x220443c887b0fb2 0x25dc4b885130dea) (w 0x1d4c3b4884d0b02 0x153c755897509ea 0x78c4b386cd0066 0x14c17a896b12be))) (q (q (w 0xce4b0819912e6 0xada01ec3ab1461 0x1acc27f85911cca 0x12e424e85f0815f) (w 0x14c668414d9086 0xbd61ef840683c7 0x288224ec00b14c1 0xac401944b99e02)) (q (w 0x13d62b384b88563 0x12e45a086630a01 0x3ce427a85910942 0x1d9c29e8889039e) (w 0x13a426b84b889eb 0x3ce4568853d09ea 0xca25cc7670a7a 0x1044b244f59dd2)))) (q (q (q (w 0x249c0298d4c8a3f 0x23045598b2c8a87 0xcc3b38a0b02b2 0x288428580408ac7) (w 0x3ccc56885630066 0x15ce2b089268ac7 0x77434285cf1425 0x4433188bb0c5e)) (q (w 0x326c1c582b9124e 0x135c28886311126 0x1d9c4a88ef11682 0x186c2b187f90972) (w 0x3c0450545638ac6 0x173664888cc8b6b 0x2fa22e7cf010b6a 0x245c466805d01ea))) (q (q (w 0x71c78080c51486 0x2b244ea8949034a 0x135c44984ed06a2 0x158c25c87670b9e) (w 0x1c9438081de86a3 0x14f42b181d50ece 0x34c79141df86a2 0x2741488c111936)) (q (w 0xfac45d84cf1a3e 0xe2c5c98ac90b36 0x75429e81df06f2 0x12e42b181e906a2) (w 0x2b1479441df8ece 0x1acc1c28da50c5e 0x1d9c0ef853d15ba 0x19845c281ea86a3)))))) (q (q (q (q (q (w 0x2b7435a83851b4a 0xd443b381df0a7a 0x7ec18941df8066 0x2dfc35d893683d7) (w 0xe167808a3a86a3 0x1c621c5cf0111e5 0x107225cc8a51586 0x138c48b8b891cba)) (q (w 0x13b629e8f01126e 0x36ca2b1c74d13a9 0x3940ee84e3085e 0x17842f483850a7a) (w 0x173c74183848b9f 0x295464d43858bd2 0x2e5c3a889268b9f 0x70c79345f78a7a))) (q (q (w 0x13a4793854a8c63 0x152e0e5854501be 0x3cd43928b9119b5 0x152c47946618a7a) (w 0xd644e088cd06ca 0xd64330875f1442 0x152c1a88ad08a97 0x14f4330875f1442)) (q (w 0x94a341c35903be 0x290c51d855b100e 0x1acc0f68b331b56 0x36cc0d584b91af2) (w 0x138c49b838b0b9e 0x21c07284ed1e02 0x3a946db45cf8a7a 0x326c26d8f01122e)))) (q (q (q (w 0x24a417f80c50d1f 0x1fac3f687db15de 0x3a7a36ac33705b6 0x1dce0e1813b0962) (w 0x2ac26482911e51 0x38c06989e50126 0x229403586070ee6 0xe9c1f682a1055a)) (q (w 0x18c42cb8a3b1486 0xcdc29e89170386 0xa4436186d48523 0xa467808a1909da) (w 0xbdc5b78cfd14c9 0x31447981a51b66 0x1b0c6608e6b1c66 0x14f436882db066e))) (q (q (w 0x4041d281871432 0x1a3457b825289db 0x36ac2e78a431476 0x1acc1c281b51666) (w 0x12e41c58db31af2 0x394271893706fa 0xa442768351010e 0x5e43688683062a)) (q (w 0x286429e81df0a16 0x3c044e085b51e02 0x16d42858ad103be 0x222473b40878066) (w 0x14f43a68b33101a 0x273435689368523 0x18d40e58ec518ee 0x14f43a68b330522))))) (q (q (q (q (w 0x29b42bc8ac28523 0x21c0a286290332 0x245c79989c10a7a 0x72c47981a50c62) (w 0x2b9c28588cd1e4e 0x13c43b188650bee 0x13bc49788fe86a3 0x2ed40728937080a)) (q (w 0x10dc40a84fc86fb 0x7cc51280f10416 0x3aac0158283027a 0x1aec2688c9f1432) (w 0x2d0c38d86291af2 0x147453684ef1936 0x156c5738f270396 0x1d8c43285f71486))) (q (q (w 0x26a41be8631122e 0x233429e8f3306a2 0x1982141c9510a16 0x2b8c0a28be7072a) (w 0x38c06989e50066 0xd444d4837d0506 0x3c9c43281cb0bee 0x254479986310ec6)) (q (w 0x51629e850b119a 0x1924323814b1891 0x11c433a8a430c7e 0x3bf44a48d570bfe) (w 0x278c50c82671e52 0xab425e80c5145e 0x1fc442787ed0f56 0x23cc1b28a3b104a)))) (q (q (q (w 0x254429e837d01be 0x34c4f28ae30736 0x52e13889c101c6 0x22545218a571449) (w 0x20943f5814b0522 0x245c0d281d3114a 0x32141cd8e5d027e 0x51451d8ae31d4a)) (q (w 0x38c06989e51266 0x270406f88f306ca 0x14f44d4827106fa 0x2544278850b119a) (w 0x17c09c414b8066 0x245c452810f0962 0xfd41d681a5036a 0x17e26d895107da))) (q (q (w 0x1a3c45281ab04a5 0x2292133c1990e32 0xa0e15680330e32 0x270429e826700bd) (w 0x23ca02fcc9b04e2 0x254402f826794a2 0x3bf424a8eac80bf 0x1a3434d86fb1432)) (q (w 0xfac47a800f007a 0x3d042ad8c570762 0x20b47558ea50d1e 0x278c3f587ed14ee) (w 0x14f4277842112a2 0x52c64d84d909b6 0x28ec4d482711382 0x1b2428588cd028a))))))) (q (q (q (q (q (q (w 0x24cc06d826e807b 0xfac31b81cb030a 0xd942a58a4911e6 0x142c466837d06b2) (w 0x26a413889c112a2 0x136c359853d09de 0x36e278814b1936 0x52c141803d00bd)) (q (w 0x28ec4d482711382 0x36c28588cd028a 0x1d3414889d4807b 0x9c40a5803d1486) (w 0x142c46689511352 0x17bc754403d828a 0x319c7a38a250332 0x70c1f889170fd6))) (q (q (w 0x28ec6e383a7034a 0xa4452189c1028a 0x107435b86ad03be 0x142c46683eb12a2) (w 0x1f9c49384db0a7a 0x326c26c803d010e 0xd94133405f89e2 0x27041ac872705e2)) (q (w 0x254435984ef03be 0x34aa06dcc9b0a7a 0x29ac45281d31d46 0x36c02f82a1055a) (w 0x136c26c841d124e 0x28ec4a88c9b0fce 0xfac0ef89c1028a 0x142c466803d010e)))) (q (q (q (w 0x1c9a02fc4f10a7a 0x3a8c68f84a30e02 0x36e05580a30992 0xcdc36881ab0af1) (w 0x1fac34683d6828b 0x38cc1f7852b09f2 0xcdc16d83a70da2 0x6d46d788a48297)) (q (w 0xd940a289170296 0x37c06988f313ca 0x290c02f80c51586 0x21c4e083eb0522) (w 0x233429e803d03be 0xf627889510a16 0x1bfc3328b430e49 0x52e2c785dc80bf))) (q (q (w 0x1f6c53b8ec116b5 0x288a0c2c3b30d96 0x14c77289b91b22 0x2b5432f89e484cf) (w 0xb944a88af306f6 0x39c5d4426f99d6 0x282a137c26f1d26 0x2b6c1974291807a)) (q (w 0x2f3a178c2e50dbe 0x2ba21a8ccfb14f2 0x104c019438581d6 0x7e60fc80328717) (w 0xca1cac027178d 0x24b401943b38bf2 0x3ac1bd8ae887af 0x107619187128827))))) (q (q (q (q (w 0x171c2e282a51a29 0x87610e80328947 0x2e62b480b90065 0x111e2eb84470bb5) (w 0x4ec0698ea50065 0x1a9c45244b1827e 0x12e60ea81d31382 0x12c2276c06b0065)) (q (w 0x1a8427e80f10972 0x204c41c884f07e6 0x2904307887b10fa 0x2b9c21b85e7007a) (w 0x290c4668a250c82 0x21c4f744b19416 0x77c138899c8973 0x14760fe8c2489f3))) (q (q (w 0x26f22a5cabf0e5d 0x2440c84579897a 0x33cc39841918aba 0x165e2f980328b1f) (w 0xe0c1ba815b1639 0x2cec16b8b150832 0x173e072865d1496 0x177607281d51b8d)) (q (w 0x17742e788c919e1 0x173e0ac80e509ae 0xca0fdc1fb0065 0x7ac0194245848a) (w 0x30c445a816e83d7 0x7d4019416f8dba 0x17de03180328bbb 0xca2fcc5fb0065)))) (q (q (q (w 0x7f4019421f843e 0x1dbc15c840c83fb 0xf761ee89428573 0x181e06882e9061d) (w 0x1f42314c0630a59 0x45c556463581a2 0x42c08a89e48c6f 0xd5e17383568cbb)) (q (w 0xca332c23b0065 0x3840f542198432 0x1a4c34f8b5283d7 0x1a0e1f78e330fda) (w 0xca347c6b50619 0x1d1418646a18b06 0x173c2788dc70276 0x4de019813703aa))) (q (q (w 0x1dbc20482e716fd 0x4de189813703aa 0x33c40d080290c51 0x4aa014c0330ede) (w 0x8cc5c0812b8342 0x6861c084f103ca 0x8ce663894b111d 0x4ae2e784f10255)) (q (w 0x102c09582d70775 0x4ec0d082330472 0xe042e78dc70282 0x4dc019802903aa) (w 0x4ae5aa80328053 0x44c296813519e1 0x75416b8b5f0212 0x156c21340298052)))))) (q (q (q (q (q (w 0x754014813a826f 0x68639d80328053 0x23a2014c0e50051 0x8ce47588f70f66) (w 0x28fa11cc3410065 0x129c04f42d78342 0x9241618ccf015a 0x250204fc06503a2)) (q (w 0x2452085c0530216 0x5fe029890f02fe 0x1c820e8cde7031d 0x3b0c21742c3997a) (w 0x18e415e82f48683 0x8241df43bb8e3e 0x1c8c1c483791726 0x13ac0718d9d0776))) (q (q (w 0xb0c16985470682 0xa43ae8c031dd2 0x744096805307ba 0x1ab4354876115a6) (w 0xcc0c78a7b0da6 0x148c593859a83a3 0x39741b8890d188e 0x34c06f880b0466)) (q (w 0x32a43568b6b1a7e 0x7543b686ed191e 0x19fc01486c100a6 0x18645f681590cd6) (w 0xc8c181423383a2 0x8ca161c6c10e26 0x1ab45f0423388fe 0x1db420642d389d2)))) (q (q (q (w 0x179c33882a103aa 0x148c16980df11ca 0x1c44387835906e2 0x74436088671092) (w 0x17ec48642d38052 0x2a54086817f16b2 0x34c071852d00c6 0x34fa0bfc1d107c2)) (q (w 0x371c29684db08fe 0x76e0968b8b03b6 0x5620bfc66b02fe 0x5fc2ad832397da) (w 0x8cc1698a770c1e 0x5fe32081d10dea 0x2bbc52c841d1011 0x5fc01942338d82))) (q (q (w 0x34fc1b88b2882ff 0x6646e285fb19f6 0x21e43f28a59063e 0xed40808c0d1102) (w 0x66636582db00a6 0x32a40ed8e5d12f5 0x76e0ea876d0dda 0x14b2169c9970a85)) (q (w 0x166467784c300de 0xb4c444856f0a7e 0x243c12b81db0c02 0x5643568ca90332) (w 0x7545ac876d0dda 0x5fc64789a117da 0x74402980290cd6 0xf84133803280df))))) (q (q (q (q (w 0x13d469f417f80de 0x75465486ad0eda 0x134c3c8419997c2 0x16ac3ba87cf084a) (w 0x14520edc59d0606 0xcfc0d48c010a4a 0x8ec16484591146 0x192c0ed81ed03de)) (q (w 0x20c441d8423196e 0x1b1c37a86c1000a 0x17844c78c371456 0x23c41b889a705b6) (w 0x4b402983dd12a6 0xec062802903a2 0x314403181d51142 0x397448a855b191e))) (q (q (w 0x2fb40ac81991e5a 0xcc2fd8a170b3a 0x5fc03781a116b2 0x23416488a282ff) (w 0x7b40f881ef0476 0x5fc3da87d50606 0x314450b855b076a 0x39742fd8063122a)) (q (w 0x31479688a10066 0x254c47883710332 0x323c0ac89a705b6 0x28ac5f681d516b2) (w 0xf74002806f0342 0x744360812d00a6 0x19fc16b806f8052 0x19fc64789ac811b)))) (q (q (q (w 0xaf43a3417f80de 0x10a42dd863b0492 0x17ec2c188cf0d56 0x14c0bf83150066) (w 0x1bc18381d10e1a 0x666046866b0cfe 0x37c29189fd11ed 0x21bc01484eb09ce)) (q (w 0x66450e81d10c32 0x1ab4046867f00de 0x3c6c272859a8343 0x1ab40ea8ca91a7e) (w 0x2d640cc86e70342 0x1bdc28a419997c2 0x22a419f81a91596 0x18c11d82c908b2))) (q (q (w 0x148c47b882906e2 0x139c06280df01c6 0x82c0f78d6709d6 0x108c32285a90842) (w 0x18642f68bff0c86 0x3ba43568a1d0b3a 0x4b41ee80050dda 0xc1c01481d10d82)) (q (w 0x66441d8831146e 0x28a404685e70066 0x1db433f805300de 0x27fc037867f1236) (w 0x3b42046c67f00de 0x19fc0a083c501c6 0x1ba20ccc1c100de 0x18c03488291da2))))))))) (q (q (q (q (q (q (q (q (w 0xcc0bf808d0332 0x18e191806f0cfe 0x4fa037c2410065 0x25f2046c11503aa) (w 0xd641b3817f83ea 0xd9c19b83ee8333 0x1b2c78f80c08343 0x7060298a028353)) (q (w 0xdea0e8c5e71449 0xb941d4832f042a 0x8ee59f803283b7 0x90608c811f10b6) (w 0xb9432f81551a79 0xf5412083348493 0x310c0af42418dbe 0x206126838d0102))) (q (q (w 0x96c42d80bb06ad 0x85404085df0d1e 0x2b6c178833503b6 0x20645586df16ae) (w 0x2bd415f81f50d21 0x20410d8061065e 0x6ac0d888830066 0x6941728241115a)) (q (w 0x2061f081790dbe 0x2ee17281f51669 0x1194166804b1c2d 0x42459f806b0a5a) (w 0x2ec57a8a97065e 0xf840bc86df05ca 0x1ae04089051436 0x2ee42f81b1120d)))) (q (q (q (w 0x2ec08480d10275 0x241450d81a5167e 0x1ae019808100d6 0x44c00d892f19cd) (w 0xcd2040c1350212 0x6bc36f88d307aa 0x241a05dc06b0366 0x2b6c10d820101aa)) (q (w 0x2a6c5388333152e 0xb9405d8033066a 0x2ee03581af0dbe 0xcbc10a817f02a5) (w 0x1b7c17281db0752 0xbc209ac03307aa 0xcc0758b07042a 0x6bc09a88fb05ca))) (q (q (w 0x8ec00d413580d6 0x4d4469811f0232 0x1ac0d781b30176 0x6cc0d588ac80d7) (w 0x2ec6b488aa8177 0x6d403288868177 0x221209ac8d3120e 0x6ac0d8801b00ca)) (q (w 0x371c0a08109026a 0x6e07281a50276 0x6e00d80e51af5 0x69400d80dd0275) (w 0xf8409681790102 0x3740a0801b02c2 0x225a00dc1a50036 0x247401940658db2))))) (q (q (q (q (w 0x1324704408185ca 0x382c0ce801502e2 0x1aa42b2832b008e 0xca09ac0930d5a) (w 0x38220a9c3cb09aa 0x76c019415f808e 0x13240ae815082e3 0x1f40128d5d0986)) (q (w 0x14b2012c09901ce 0x85414680250dfa 0x54604c8119023e 0x2adc03e88e30149) (w 0x3a4c751826f01ce 0x7cc35486d90aca 0xf4404c8151065e 0x1c46ac409985ca))) (q (q (w 0x25f40bd8c151a7a 0x13343b480530db2 0x7940f489511d22 0x47c04c8413001a) (w 0x6bc47d407185ca 0x6bc46640999162 0x147448640a5922e 0x243c74e891504ee)) (q (w 0xa54147803300a6 0x5c4035891b0736 0xd641bd8391031e 0x1b6404c81af070a) (w 0x6c0d28071014a 0x1ea46c488c28133 0x14c462855b086e 0x264c5ab8ba882a3)))) (q (q (q (w 0x232c0a888c1024a 0x234401980411d3a 0x1c40528099115a 0x58400d806b034a) (w 0x216c5d4803280e3 0x22b408f811916ae 0x58400d88830362 0x1da4376409980e2)) (q (w 0xcbc10588631146 0x22740c783cb06b2 0x2adc4c682010cbe 0x217c44f800d01ce) (w 0x47c08c80530db2 0x6dc4fb88a51152 0x1ac17280710132 0x26610d803280e3))) (q (q (w 0xccc07380d510be 0x6dc45286d900ca 0x546038806b05ca 0x194199809916ad) (w 0x5440aec8cd0db2 0x58400d806b05ca 0xb940ae415180e2 0x1c40b0801b00d6)) (q (w 0x39c04c852c82bb 0xbc0af40d581aa 0x3a746e8822913c2 0x25f406a84cd0ed2) (w 0x29c41998aad06f6 0xb9402986d900ca 0x1c403581a507c2 0x20c704402f82a2)))))) (q (q (q (q (q (w 0xf2c0dd8a6716ee 0x13344a88093037a 0xaec041892681ab 0x1aa435682290aca) (w 0x2d2c1968e0b04de 0x39e06a84cd066a 0xdec1008ad513c9 0x39c0afc3d10796)) (q (w 0x57a06ac95101aa 0x944f240e792a2 0x1ab41148dfb020a 0xcd45a5832d04de) (w 0x9606a8b9b01ce 0x299c09a82971569 0x3a8c0a98335065a 0x25440128093129a))) (q (q (w 0x5740d7802f122e 0x960d2807102a2 0xbe47981b31199 0xbc36c80990665) (w 0x9405d811f05ca 0x17744be40718036 0x1965cc806481ab 0x2e647808a6f0491)) (q (w 0x2cfc36c805305ca 0xf84032811910b6 0xbc03880bb00d6 0x8a2032c01b004a) (w 0x39e1728333155a 0x23c45b4858311d1 0xcc0208e9d086e 0x1b644738f01031e)))) (q (q (q (w 0x23c2082c05311d6 0x82c0cc88e910c6 0x2d840c78d89125a 0x48c78382d101ce) (w 0x235c47b88eb020a 0x14c36c80650366 0x9405d8071005e 0x28a200dc01b00d6)) (q (w 0x291451f8a1d0bda 0x217412b83de804b 0x1cca032c52f03aa 0x1c2c26b845d0892) (w 0x1ae0298bb1085e 0x2792038c7571c9d 0x14b420c870d00d6 0x25545a689e480d7))) (q (q (w 0x1ae20c852d00d6 0x19a401985fd0d01 0x94429680530ed2 0x120c22e89e50832) (w 0x5e205dc72b0916 0x2144073c8610a16 0x2142082c41900d6 0xbbc42d806b0a16)) (q (w 0x218405d8959020a 0x2ee20c84890906 0x1b4082c23f0065 0x19f44d783dd025a) (w 0x347420f8d370cee 0x2ec217841903ce 0x10bc1d9852d099a 0x14b208cc0bb0a5a))))) (q (q (q (q (w 0x142c43041358766 0x11ba0a8c06b10a2 0x166c2cc8ae5095e 0x54445883dd03aa) (w 0x1dbc20c81e7026a 0x2ec21781190a5a 0x1ac428841901ce 0x39e2fe80328177)) (q (w 0xf740bc85f3198d 0x2b844a841198066 0x4d601988270a5a 0x378c42b80870081) (w 0x14b4019813512a2 0x10641380bb1a76 0x10205dc12d0231 0x1d4c2e44041802e))) (q (q (w 0x4d602986ea8233 0x15220a8c02911fd 0x1dbc3d7415381d2 0x57e36d822682bb) (w 0x5ca0b8c6dd08cd 0x1afc4c5417380a6 0x5ee0f4864e82f3 0x27a0bfc1af1bed)) (q (w 0x1b746bf409f8012 0x6762f484ba8333 0xe8a0ddc6c10f59 0x7340cf41bd8c12) (w 0x76e1b38224833f 0xdf20f2c1b104a5 0x1b6c22341e78052 0x5be1de816e83e7)))) (q (q (q (w 0x2a1a0fac3670a11 0x1b1c4bc42019326 0x81e36882068437 0x1e12112c6cb14d1) (w 0x6c428d4227866e 0x5f619e817c8453 0x2ac2057c6a9015d 0xd34347423b85b6)) (q (w 0xca11fc6b514ba 0xafc0194241857a 0x94616080328493 0xca0fbc1f70065) (w 0xb2c01942538592 0x9be2f7803284cf 0xca146c2cd0065 0xacc019428f856a))) (q (q (w 0x8d611a8032852b 0xca034c0690065 0x184019406780ce 0x85610a803280c3) (w 0xca10bc2170065 0x8dc01941ff83fe 0x8b61168032846f 0xca11ec23d0065)) (q (w 0xf8414c40338486 0xa5e0fe85bc8487 0xa2a14cc21d0bb5 0xecc14b428b841a) (w 0xa6637182988567 0xad629683d713c9 0x3d4a15dc21d0659 0x135c36e85690896))))))) (q (q (q (q (q (q (w 0xafe07386f0857b 0x5760e383c102b9 0x2b2160c6e51cf9 0xb2603f824900ce) (w 0x14c46280631371 0x944147825a8597 0x21fc41e821a859b 0x55e1b381568437)) (q (w 0x1784512821d0065 0x1a8c17985a916a2 0x4c216bc6190d82 0x9f417d8057007e) (w 0x2de45bd879f106e 0x1a7c34c859d03b6 0xfe361836705fe 0x90e52083670485))) (q (q (w 0x30ca13ec5670ae5 0x1b2c18f42ef843a 0x10a42e042f1874e 0xecc34442f38c56) (w 0x131c31582670ede 0x2b402180a88647 0xabc30f82588087 0x1e2c41187cd0a52)) (q (w 0x1db451042598f92 0x9bc23482c2855f 0x1c4450c86170b3e 0xb0e36086f519f6) (w 0xb0c2bd8e0f11e5 0x1dbc51d87671482 0x7543b6875b1486 0x9bc50c432b8052)))) (q (q (q (w 0x10c41b885db19f6 0x1adc4a984fd11e6 0x82c19586ad09a2 0x1f6452c8813064a) (w 0x21e443d84b10fca 0xed42ad82db1102 0x290c0148c0d0202 0x26a45208a3b122e)) (q (w 0x1d9c50588cd13f6 0x341c3b781e90eb6 0x16ea157c2af0eda 0x1882195c59f04de) (w 0x1a40a043418a4a 0xd5e0348dde869b 0x3a0409f81130569 0xdee2fb82b486f3))) (q (q (w 0xd5c0ea83791cfe 0xe160ff823c86fb 0xcb472188ef1b25 0x23821c4c1170dca) (w 0x14bc04e438d80d2 0x2362fb808c8747 0xad21d4c4ed027d 0x62c39843bb81a6)) (q (w 0xbfc0b5869f0312 0x44c08482b48313 0x43408382b48317 0x4361d28820820f) (w 0x20143e080fd0475 0x1c4c38a86f70c3e 0x17b207ec3670d82 0x7fc5d2423b8cf2))))) (q (q (q (q (w 0x198a1dfc26f0b3e 0x114433743c59996 0x179441588490bda 0x17dc54a43cb8c32) (w 0x153c10587fa87a3 0x2c0453b896f1eaa 0x1340d143dd8c82 0xb32209c5010813)) (q (w 0xb06160803305d6 0x29dc6dd8d250ea9 0x10762168a4a8833 0xde220fc1fd061d) (w 0x17e456043799b2e 0x82c15080328847 0x3b5c47c82b4884b 0x112626b8d92888f))) (q (q (w 0xe52225c0491bb1 0x11422543958056 0x2494174841e8897 0xccc5768032883f) (w 0x85412d4459865a 0x27b457a82eb065a 0x119e320853485d7 0x3c7204fc07f013d)) (q (w 0x181c15a446986be 0x8de2fb8069046e 0x1262037c45900dd 0x1cbc54585130512) (w 0x1bd4363859d1802 0x18940f785a88513 0x18945f784598d82 0xb52237c6c106de)))) (q (q (q (w 0x4c02042d58942 0x7b43324041801a 0x96c2ee824488ff 0x1a1a023c217008e) (w 0x3a82244c657114e 0xad224cc5970432 0x3e00780150032 0x662a080158a62)) (q (w 0x31da250c5671959 0x10436e815f0032 0x1a12020c5690e1a 0xb5427f415f859a) (w 0x18b41288688894f 0x26043ff44af8766 0x5ba25dc6dd0ad2 0x5ec04e84cf013e))) (q (q (w 0x248c3a484851c4a 0x199204fc56903d2 0xffa0b7c06d03f2 0x2cf455d83c7047e) (w 0x3d4c25d89810956 0x7a62b486dd09ae 0x3d4c3a184ab0975 0x103211fc56909ae)) (q (w 0x26c41d143c783aa 0x3a1d1cb3d09d2 0xffe242892302e2 0xe6403284ad001d) (w 0xf1c7338bf30692 0xa40ea80bb0392 0x85c036406584ce 0x11e023823c8177)))))) (q (q (q (q (q (w 0x2f4c0e4c4c1001d 0x30642cb82670eb2 0x3bc5a444858ca2 0x11ac1fe40ef85da) (w 0xf945f9800e87fb 0x167c588446b9836 0x103444786550932 0x12b6133859713a2)) (q (w 0x26bc2ec80490065 0x1a5c35586550432 0x102c20684ad111e 0xad210cc2670b2e) (w 0xbb4206c5f700d2 0x3561c780d4895b 0x2ac04180970139 0x130c04e40978086))) (q (q (w 0x3a04ec0970992 0x4c15a438f9132 0xf24006c017001a 0x5e0e587d28027) (w 0xf261948d610cc9 0x2f72020c74d0081 0x131c00744d3822e 0x1d6c242809e89ab)) (q (w 0xbbc35a8bf8813f 0x12162b484d285df 0x7cc024805100dd 0x1b6c2cf826f12fe) (w 0x18740bd4049843a 0x7ce173870880a3 0x134e4ca8029116d 0xe3a19ac1170669)))) (q (q (q (w 0x1b743ab840f0696 0x1c14007434b8ad2 0x1b743ab8a930e82 0xa4461438f8ad2) (w 0x19c296440f936e 0x543a5406180c2 0x5636e8b971a1a 0x13fe0fe83b30209)) (q (w 0x7a6006875b03d1 0xe8a284c2090cc9 0x1b744c08f531636 0x2be21d1c00d09ae) (w 0x12745be451381d2 0x1dec13a8f31078e 0xb3424482d50766 0x65439e853f0e0e))) (q (q (w 0x12ec11f86570ea2 0x3d4c539801509ae 0x343ab846b0dba 0x2e600680b8802b) (w 0x2df403f8067014d 0x78416684af03b2 0xf3457a83d50786 0x8fc2358a73002a)) (q (w 0x26046a2804d0eae 0x1d4429f86dd1ea6 0x3426b80b90976 0x1fe00680b2802b) (w 0xe22059c0e30569 0x256a0cac1170576 0x332c15a42bb9aa2 0x26c216ac4d71aa2))))) (q (q (q (q (w 0x10321e6c4d701ca 0x165c10e82c11aa2 0x8261d982088913 0x127608b81231159) (w 0x6a2244c00d0911 0x179c4ff41a98a9e 0x179c45f44af9452 0x1a2c7354515918a)) (q (w 0xd9416d810d01ea 0x27ea28dc33d0192 0x261c15a451d83a2 0x14aa296c4d701a6) (w 0x14c61b2848f0d1a 0x14d633180110891 0x1b3c2a0c0f51671 0x23422a1c33d05b6))) (q (q (w 0x332c29a45479976 0x1b5c02984d715be 0x12cc0be88c28a6b 0x13560f184d48a93) (w 0x153c36083670a91 0x232c0be89148a93 0x23140be890e8adf 0xd9c2a4856f084e)) (q (w 0xfa2a4c54f0d82 0xcf40d788330fb2 0x27fc48d80250c32 0x28742a38a3713d6) (w 0x15245148a3f095e 0x15842b4856b1e42 0x2b7c21080c50ace 0x14c2788c7f1bd6)))) (q (q (q (w 0x96006818f02c2 0x164445380af02e5 0x2be3a981190ad2 0x3c1c3db861b0049) (w 0x2dcc20c40258a46 0xfba0b9c3a70fb6 0x132400744af987e 0x14c05744c38986)) (q (w 0x164464c84d4815f 0x2be3a98569015e 0x14d2264cf07031d 0x36f2012c0250a46) (w 0x34c15a8587081a 0x31fc56f8ccb0dda 0x135600686d709ae 0x11aa012c523004a))) (q (q (w 0xd54288876302ee 0x12bc23e85548a6b 0x245c05283ad1606 0x233419e89e3145e) (w 0x38ca2a3c6f506ce 0xb6c1d386cb06b6 0x26a405280f10a9e 0x1fdc5898d391c5e)) (q (w 0x115c15a8a3b12b6 0x1c345a08aeb0a6a 0x233419e8161145e 0xd6e370802509ae) (w 0x153c21887a91431 0x34bc47c89170ba6 0x135c372860b1326 0x28ec03f8a431682)))))))) (q (q (q (q (q (q (w 0x2eec29c84fa8a93 0x2e8c27dc1a5014a 0xe9c3f58369114a 0x28942a489a902e6) (w 0x28ec3fb835b03a2 0x14d422b8a4300d6 0x1fc5a0880115d6 0x58451785230e1a)) (q (w 0x944fd88cd067a 0xff43548e1a80d7 0x118c26384c1124e 0x170c36385470ad6) (w 0x940358a4102c2 0x1a643098b7086b7 0x245c0528547075a 0x233419e85230c16))) (q (q (w 0x9426b86c106ce 0x15ac665811a87fb 0xff44d486cb0a8e 0x584291835b144a) (w 0x940358a4109ae 0x1b9422f435b801a 0x8cc15a84291352 0x28644208e511bd6)) (q (w 0x141c1ec87ed0c32 0x80c45281b7055a 0x1bd41ad8a3b0ee2 0xcf41f085230e56) (w 0x29041b384d7119a 0x13a2035c02500d6 0x260400a81b781ae 0x135c0358a430ad2)))) (q (q (q (w 0xad2035c0250a46 0x7342e8809d00fa 0x20c007407d80c2 0x734751807d015a) (w 0x29dc552407d80c2 0x206435485648107 0x131c13e409d89ba 0x2b63b1876b0b2a)) (q (w 0x1ae29187b700d5 0x73652086c10485 0xcf40be868b1949 0x15ac5218917075a) (w 0xbc1b2854f0ad2 0x5f647988cd0192 0x7c1adc60b1351 0x9403588f3145e))) (q (q (w 0x224c250800e87b3 0x1e821fec7631132 0x33dc28187ef01e2 0xf644d489170dca) (w 0xbc1b28a2f003e 0x5f446680c9067a 0x9403588f309ae 0x2dc451a845a88af)) (q (w 0x245c0e683ad0aba 0x115c1ec805b00ae 0x149c00a89fb1486 0xff452086c10a4a) (w 0xbc1b289e3145e 0x23cc46680c9067a 0x148c012806b02fa 0xf161e284e8839b))))) (q (q (q (q (w 0x26a451286410a61 0xbc4a7860b13d2 0x137647988cd0192 0x146c4d48e2b129d) (w 0x233401784dd122e 0x28ec035817d11e6 0x1de20e6c025039a 0x27ec4028b7105be)) (q (w 0x90c48b855d075a 0x1494293845707b2 0x28bc0e68a410d82 0xcf4017836513c6) (w 0x1ac47988cd0192 0x29ca0e6c0250e56 0x290c121c4d7078a 0x940358523039a))) (q (q (w 0x1c0c334815e839b 0xd545a08dab0a5a 0x2b42c285670ec6 0x341fe827d0c5e) (w 0xff413e88db1686 0x26a216fc72b07c2 0x28642a486c30a56 0x20044c38f21144a)) (q (w 0xea21ecc4d71306 0xd941ec43a983a6 0x245c0d585610ace 0x36c45243d98ad6) (w 0xfb435381a50542 0x19043f5884907de 0xcdc1d38173009a 0x26a42808a250a3a)))) (q (q (q (w 0x27ec08a831d130e 0x135c4c181e11682 0x10441ec8a3b06ca 0x148c026c8f305be) (w 0x36e01281cd00d6 0x31e41d982a10a11 0x346c5f386c70582 0x12240ca8a25180a)) (q (w 0xeb426b872b07c2 0x19743728dd9122e 0x7c4d48195801a 0x9f448b88f50356) (w 0x28bc2a785670ad6 0x36c52081cd06ca 0xb06012806b11e6 0x6d42c984cd1149))) (q (q (w 0x7844d4801f034a 0x73451785230582 0x1ac47980db1482 0xa0c54f42c1804a) (w 0x14b450c8efd0b4a 0x11843638a2505a6 0x245c47a81ab075a 0x159c2b0856b04fa)) (q (w 0x27ec26b83650a9e 0x69400f42d39476 0xb4c0f085951352 0x36c52082c10ee2) (w 0x28bc1f085230e56 0x940e6806b11e6 0x3c60c817081b7 0x1c60388751098e)))))) (q (q (q (q (q (w 0x2f520ccc00d0331 0xe940d08a191dfa 0x26a407183eb0356 0x7844fd865d122e) (w 0x6645208a7314ea 0x290c2b480711476 0x23cc1b281cd01b6 0x96291802500d6)) (q (w 0x1ae36386410a95 0xbfa06dc2811a29 0x1f742d08aef02ca 0x1b2c3be80f5076a) (w 0x2892071c0c905b6 0x666105821d1df2 0x17941d8846f0511 0x2c0437a86c70b3a))) (q (q (w 0x1b843f141a194ee 0x77c13889a8839b 0x2f1428c8a8e84e3 0x14044d48e45144a) (w 0xf146978011082e 0x23342918ccb09d2 0x27041388a4109ae 0x17d2140c00d004a)) (q (w 0x2a02160c5610ace 0x1f6453b81991906 0x28644b1887310ce 0x38c4d486e50582) (w 0x153c2b58917034e 0xdc437a86c10a46 0x944e082711482 0x169c229813085a7)))) (q (q (q (w 0x2334169828085bf 0x198c27442d391e6 0x1b841df82c1175e 0x27ec169851d1dfa) (w 0xb4e51d852309ae 0x245c2ba8565056d 0x32243708a250a32 0x35c21489a91c5e)) (q (w 0x144c2748deb1a5e 0x91a1d8c4d71476 0x1f6452c87e90c0a 0x207c33788531096) (w 0x186440e85290c8e 0x2c6c0a9811a848f 0x14342878de9144a 0xada1ecc00d09ae))) (q (q (w 0x46c6818575013a 0xf6412384711552 0x28bc30589a908ee 0x12dc0b086f513c6) (w 0x18640e785230b26 0x944e082711482 0x34ba04ec00d1476 0x96215bc4d71996)) (q (w 0x133c3f486050142 0x2bbc52c884f08e2 0x1f743f082471636 0x14643be850f144a) (w 0xadc4d48477144e 0x3bf430c809d122e 0x164c25b83b11432 0x1bd44f18a2f0a46))))) (w 0x5841388a411476 0x135c01289c1039e 0x9d93f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,548888),(3,28317910084321058956377862563986749229162681122820),(6,163),(7,14631420108),(8,702645114753835061),(9,140202162528415),(10,1148550411030552629),(11,86321931550772),(12,16980353230),(13,100609676443681),(14,1315106069726666765),(15,314474552821352054828417941533),(17,128450877253388956818538501),(18,118203741642805),(20,12953264180),(23,1116978479695929377),(25,127555161342088),(26,108312164221061),(30,139104864624713),(31,1888128052317882384337945892440109527091109472056610332692),(32,140204712976599),(33,7674638256168252833927),(35,70124560519167617329586228),(36,1148544913942167735),(37,113260906135695),(38,5132063714482211047276967289692213),(40,72544072572557129340297268),(41,2040039),(46,136349105725449),(47,348491518001465399547181101263222794846261),(48,131951194415241),(49,16711688345),(50,77380661429853469254533273),(51,9731907717),(52,10268778629),(53,314473646385435442613838282814),(55,9076843019995104592008),(56,140203907580119),(58,126034243265919892595023877),(61,1207024624592855044),(62,74962256235143875743858833),(63,17114833111),(64,118209782014004),(65,15237582630764162170942),(66,7563885733033251340421),(67,1139536064412196919),(68,5192928282312582778410246459260980),(70,118210453250183),(75,4868318109604165922084120947654791),(76,12282290311),(78,41210936197347631459282542010875420697),(79,1148544913002471577),(82,1116979579207557153),(86,9335169526510537859232),(87,140204444451031),(88,129660504112334830194294803),(89,84122639941766),(90,1108007568822427783),(91,896314743211597958),(92,140203907670231),(93,6457112610508662448260),(94,131948912238617),(95,100067571884085),(96,93696104730988573517619222),(102,11437373174605322559519),(104,84122639949876),(106,139100503253044),(107,131951932645510),(108,10000425012),(109,3991994021428548795084739462750801518141997095),(110,86321931657268),(112,84122639835188),(113,172882718108552397237106361521176188264473),(114,10268876852),(115,16712081641),(117,10537312308),(118,10000310324),(119,61964200569810828307497013),(121,93696104730989123407650835),(123,14647012062339038109700),(126,2329486769000774954205589980249645365086154984430896513028),(129,108202919607636519708975187),(130,1044931881714614408),(131,87421443301508),(133,136903627317395),(134,287221736372633977464543240212),(140,140204444614875),(141,8523395679379462021252),(147,15237870862240295297127),(149,9076667382909312974900),(154,136904097587406),(155,314474553079777633937241112607),(162,3210026233041367851037),(165,38387896287281850947977286),(166,285857938220870061722431707456769164950692345787301932),(167,1270082716897075218),(168,7785350241959946649652),(169,119860593139845),(170,1135012671898640540),(171,11363757335096324431892),(172,14362550358),(173,995397782834741403),(174,1085473625350594617),(175,77380144857966262831497378),(183,567029737112088340201682813060),(184,140203169374423),(185,8377167518912596803964546518016053),(186,11437553318590417379350),(188,14020088513049668362285),(189,8855477608954727702660),(190,74961629032323575284506677),(191,11806208971389683359769),(192,8191345248066774179987),(193,1135039063399170237),(194,124826276897675129070723119),(196,2341883685348349030214329657206035060815655965641058476052),(197,100615582834820),(198,5760439563852157033776580529463316),(199,16913473660),(200,708140088780875086135868735505),(202,1520415933790220759766767800136809617115146694900681449504),(203,614056042955797040141665804313),(204,1022613432602800716017547673694),(206,37783101282035263670394928),(207,9445881515600430473361),(208,37726427281082836091453765606737865448115323445279),(212,552159645417337174483460628502),(214,864777999537676313),(219,1080984870942122118),(220,11843372709052802367539),(221,386275680263920817619081814069),(222,274853519207739438184538759212),(224,136903559790678),(228,132505782591692),(230,8523395679382683246727),(232,1117019159009239113),(237,126035128867268016493469716),(238,1139543212446818480),(239,16980123703),(240,122060220588185),(241,16711901399),(242,96718751551107552250159121),(243,990892534208340020),(244,1148544363246657588),(245,103364361756724),(249,9076816018191838306356),(250,2576175538828136249006849035509780),(251,11611185285),(252,15369347237),(253,11074052148),(254,15369281588),(255,15369281669),(256,72544072541014339292790897),(257,9445813950610568093841),(258,127558717841460),(259,309511306356250648310832168991),(260,8892380076810255237173),(264,32038674285319895036256262),(265,1324114369768120326),(266,12282355879),(267,11745419399),(268,633901471333121503542029582388),(269,129359748680723983330164806),(270,15503646887),(271,15503515783),(272,107598678099293235598630948),(273,21103786617750205598234630134027255833),(274,945879886450947027661186392089),(275,292173496603562474858977927190),(276,2576175540341064555076347834392593),(277,1035932929870848134),(278,11208532105),(279,279807395833728110513388732462),(280,4990049712076604849407683971981462),(281,1032505465981772407868576161845),(282,15637815461),(283,128103373414452),(284,16711983319),(285,37783101291044113199169596),(286,127555161342116),(287,9445881518899636920510),(288,12953460909),(289,9408830387717863047221),(290,127555161325704),(292,11879686289),(293,38388006967746293205008432),(295,108505778346419773397311553),(296,16174686381),(297,12953460881),(298,26296534923593984560586777),(299,140752186507423),(301,102266259734690),(303,309519165776233375327597371445),(304,38388006967746290789048373),(307,16174817457),(311,15638257893),(312,16980574401),(315,38388006967746293205024828),(318,136354408882380),(319,86441664311034065799340054),(320,5030587292068575847035258983391285),(321,9150274192674369577009),(322,1153061706299334801),(324,34897343597550057887119129673395410492580658888748),(325,19608344260406572436133054080803528718),(326,16174686353),(327,16174686383),(328,139104865665097),(329,1144046262788145329),(330,11879702673),(331,1044961022799544372),(332,1044962122311188663),(333,122060220457095),(334,1144045712428351679),(335,131402243891334),(343,1157542764931891358),(344,12953460911),(345,1085493419445878836),(346,9798992004),(347,1117014768144277687),(348,1085473625686270112),(349,72544072541029185183072388),(350,77077507471086549239742598),(351,17181909233),(352,125909048459479),(353,517280378028273757202491876468863942434866),(354,1085473623941308468),(355,614090803742624650714901151877),(356,936843840987472005),(357,136896043286552),(358,132503634845858),(359,1085498367919267985),(360,968374536339898420),(361,5030631857909990120725154009382965),(362,990910127803777158),(363,32521176972133146088052986623726641368583490658324),(366,38388006967746293205073982),(367,32521533692849349156151038228870915520002699477012),(369,15827698258648691277843),(370,12282388532),(371,12550823988),(372,12013690932),(373,1148518521837469846),(375,1148544913002471607),(376,93696436785893249061896214),(377,1085495068914720932),(378,633902074024950218950148726942),(379,1286291),(381,419245490366227134823456305071734728589318),(382,2535568626940742290180798155210788),(384,93091014604860055328292869),(386,136905774579798),(387,17047003262),(388,103914923008052),(389,103366039732276),(390,103366039601204),(391,97867541938228),(392,846774597487591476),(393,103365100077108),(397,11437260579666835849238),(398,122060220211335),(401,132506520756417),(403,7181353014),(405,129757876101284),(406,104465886920854),(410,9076766462650870865972),(416,2535581007851997329148947311476765),(418,968380035039117471),(419,126035017979635242799374362),(421,140204713058519),(422,87971199090821),(424,314474553079768619039928582175),(425,16712007895),(426,16980304020),(427,12953264261),(429,136353871552566),(432,274854728760860953956114251806),(433,139104932896956),(436,96718751551107551914565649),(441,1085494519158989007),(442,106115557187636),(443,130871717355236746605019144),(444,100616052613256),(445,84122438541444),(446,12953510041),(447,77380587539282836839481501),(448,106115557072948),(449,106115556941876),(450,1044961019443855493),(451,41875712469345601089073822798210170916),(452,1035946124547383449),(453,125906363514932),(454,10268885125),(455,1148550410560700606),(456,139100905775156),(457,5152281742740121750094793346826382),(458,14429528197),(460,9298010295745312423989),(463,2535563672460207001209291237736477),(465,9408920468510933180468),(468,10268885137),(471,1720444884026351671),(472,2765619113743695989509186197954889767757193241),(473,16175145189),(476,869299743725289634),(477,84122639843460),(478,1148524020670759074),(479,15504023685),(482,8117513234126059266101),(483,1153027620096835737),(484,57733181580107307937882248),(485,124523971615292470328074313),(486,118211258556468),(487,1148522919883980959),(488,689133215419990046),(491,2040049),(493,1842008532686258180),(494,8377167535838923441221850459078759),(495,1144019320927789214),(498,140752186957984),(501,125908846583941),(505,108203546837467422681391177),(507,132505916678289),(508,932332544510337159),(510,1139543211775852759),(511,1148544363246657689),(514,14765301893),(516,69521425878530694776610966),(518,10268852361),(519,1026875694917255192),(521,69521425950588288814538902),(522,9408974517204690960591),(524,1022603457747123634779745738814),(525,9187478466033005797508),(526,1031442522436575284),(527,9933316148),(529,16711983287),(530,127552476028967),(531,38388006967746293205286972),(535,125358017388676),(538,108203214796074095909396553),(542,32702415028987521927355516848328005818250493804588),(544,118211392774279),(545,1416267479735343670697308123708081345682194461),(547,74356870830507988568129668),(548,1108011966599970950),(549,135254359744647),(556,107599010100150317097590829),(557,15053020595190753755202),(559,1108003719927660679),(561,118211459932317),(562,932334193106534532),(563,420610109544294033325885302574594197520437),(564,93091900318794869966807060),(565,140753663352992),(566,127008022716569),(567,37783433336941040000999469),(569,37783433336941040001228877),(573,3969690555134157295794631275832246199942234148),(575,96768164429861),(576,1052281677784264068520481103889),(578,1148536114761744537),(580,1085494518219202713),(583,314473646274561299195126587417),(584,77380661420849020725223623),(588,1108018014988288175),(589,96716463925156082155233305),(590,968374535332282392),(591,126941269766614630185615374),(592,1153054010523705551),(593,32702415033071574984971967466806802440969645334572),(595,5192905997880644530527274253541552),(596,16711360636),(598,100617327681673),(599,2576168112700127735913859015704608),(600,628948501844255393012953718808),(601,1026943317298561054),(602,32039153918684608376176679),(604,1139536064412303415),(605,1148544363246797006),(609,14631444625),(612,16711868540),(617,819690320177823768),(618,136903963369625),(622,42041865936641947544960004883315433525),(624,2576175538829538215069448933728281),(625,14765039668),(630,10268844169),(633,1148539965535690905),(634,17181909221),(636,139102583791702),(637,5132063714482211051780018369208353),(639,8892362064610836152372),(640,122060220711062),(643,96718234826097957221376017),(648,139104395911356),(649,1031445275376590981),(650,1035911484763086872),(652,314474553079777608646191734809),(655,2039880),(661,314471831225602389870454767636),(665,172882219891467661308025227170367893020711),(666,139104395911325),(667,8080394567646874599564),(668,1139531116677685405),(672,2393485283571957786742675072081945),(673,255035295351214090317166010393),(676,626472622134624056022632554561),(678,9445872513899338244253),(687,262472003637517751443241058334),(689,1148557009308385428),(699,140202430685341),(700,111225344855152481691770897),(702,136904097587335),(703,9371950409823261671582),(711,2576168112700127722386565512773654),(715,16175145191),(722,126035977494082992298827836),(725,107598678058758090038738980),(726,107599010140684363212816420),(729,1121523861571182644),(730,16980295766),(732,1035927981531652233),(742,16644243543),(744,7637744768020833730696),(745,1139545961024643222),(750,11611185204),(757,1085494519158644788),(758,13134644792563942072388),(760,14093884494345342033979),(763,10268778631),(764,16712016101),(769,122059750613137),(770,1711436585125765173),(771,90170222338100),(773,14429905055),(774,8191322751509583790132),(775,14093884498193834369118),(776,122105677222655503525879852),(778,103365100068916),(781,16712081623),(784,309519165997544756919495245870),(785,138554573168781),(787,135800693096500),(792,139104395452569),(794,103364361871412),(795,9076766458802043297844),(797,1135039063399170220),(798,1135037413527748797),(802,108203030288100962167349295),(812,77380661380303427321823394),(813,77380144848943670346776751),(814,1117010915356762244),(815,103366039478324),(816,140754468765884),(817,5756068781163868618805),(818,96768164659336),(819,1040435979809603750),(820,1144045712428351662),(822,9408956484662360285344),(831,17114800321),(833,20771581025887237229109400102475399190),(843,77380144830929270763659426),(848,16712122597),(850,1153061706769490080),(856,140202632290461),(866,5192920845301511531941116196913302),(906,1711436585126035516),(907,7464808182514804135206361469042733),(910,135802303840308),(916,314474552821352054828417933341),(918,63473212966837899587181743815665393708),(922,314474552120375782776435376159),(935,14093426709),(946,1153061707843297487),(955,1769950938648330244),(957,1135037413527888044),(958,11437553313092724842521),(959,1823994134176776196),(960,125354258882692),(961,9076662876008936013876),(963,126035128795207673676472340),(966,3514653),(967,11843318661460032880688),(969,3318029),(970,2576138386119663353243921593606166),(971,309520675531366173035708284950),(973,14094467229),(977,3514649),(978,3547417),(979,3318043),(984,3547421),(985,633883636688441236072824627301),(988,3547423),(989,30225580658762184805892100),(990,3252517),(991,3252519),(993,1783483730447679532),(995,1819512527466643500),(997,127243944051482240049889330),(1004,3547445),(1005,3383607),(1007,14429691956),(1010,3547447),(1018,3547457),(1020,139102650900633),(1022,3449161),(1024,16980304068),(1025,1026936174030127156),(1032,3383639),(1033,3449175),(1035,3514711),(1037,140751448309855),(1038,32039965719552235623956508),(1042,96718234826099057001496593),(1046,3416421),(1047,3449189),(1050,136899465904180),(1052,3449191),(1053,3481959),(1055,125908510998661),(1056,125908846616709),(1058,8560329705974398378119),(1059,5679230686393559882471827040272392),(1063,3481969),(1066,1148524020133584948),(1068,37363895547520873333259524109595395623388837290013),(1070,1148538865956954265),(1073,38388006967746293205008422),(1074,140754468872411),(1076,1126035161940942995),(1077,55313964661118766353457176),(1080,129359674799147903906914324),(1082,3137893),(1083,1022575346974888866813080494109),(1092,140752254001312),(1093,7084373967159050666048),(1095,869298643609600052),(1097,140754468692183),(1099,9372053975568166846516),(1104,91819959591047),(1111,11437274089914821238809),(1117,140754468610253),(1133,139104395829436),(1142,16174989398),(1146,13758570629),(1160,1044931881714360377),(1161,13208422760010325221414),(1164,28317776302992558027903688022739890441053253287940),(1168,15053034108739421585474),(1170,15302025268),(1171,136354073264332),(1173,1148522920622260288),(1176,118210788843673),(1177,1116993323170717828),(1178,111225787599526599590420497),(1179,120960373170228),(1180,9408969986661927780404),(1182,968382783818088601),(1186,2064508),(1187,14429692057),(1193,10872922265),(1195,126035128867289459990233148),(1197,72544072541029185182908548),(1201,14020088513050473963580),(1214,103366375276596),(1216,140202162667655),(1217,1139542661549727878),(1218,13758529669),(1219,1040449725516685447),(1220,84122572824712),(1224,14698094644),(1225,1080982120351064196),(1228,1144051210120052761),(1234,139654687867004),(1237,96718677764131257143500817),(1252,100616321007668),(1255,309520072839492420532810653728),(1257,2576128490155799620174094440783916),(1259,1148554808942387357),(1260,6752310062980900307046),(1261,76775644847480476873769104),(1262,2576175538829464527169595507990557),(1266,136349240836228),(1267,140752388202656),(1283,14020088509751603241019),(1290,76473819180403598176731188),(1296,16644751385),(1299,38388006882151508784439321),(1302,9076667379610442629270),(1305,115461875507252),(1308,1085473625350619293),(1310,103363288014900),(1315,96716463916146683877253149),(1316,76473782579684604398510133),(1317,118210654576692),(1318,14093884498194169839678),(1319,14093884498192558907423),(1321,2353039321721917269672125079879748),(1322,116009483796532),(1324,3416445),(1325,14093884498193834369086),(1327,1153061708313116883),(1329,2576175532481275687022846613389334),(1334,1153060608667254932),(1335,76169411045731338307141684),(1337,17114521750),(1338,140202162249881),(1339,3383679),(1342,2576175539735826751408598570754077),(1343,2576175539736601708340871393149008),(1344,93091900048575593386844185),(1345,1080948030724882448),(1346,1153060609405583580),(1348,87421443293320),(1349,108203214782563847118823494),(1350,1139514621251829812),(1351,136350246895646),(1352,3121473),(1353,140203907473598),(1358,128105990357056),(1361,1108003719927292057),(1362,14093884498194169970750),(1363,11437373172956122243091),(1364,14765711493),(1366,1107986125392363572),(1367,9445602257236074447005),(1374,968361341596360756),(1376,16712007863),(1377,136349710721076),(1380,1153060608935755936),(1381,262470492037476332793191841836),(1382,17181909207),(1383,17180573768),(1385,17181909175),(1387,12617670708),(1388,881448370804924729788666781701),(1397,16979828883),(1399,3416373),(1400,1139542110049198132),(1402,1148522920622260386),(1406,86321931665544),(1407,128107198849172),(1408,3383655),(1409,314474552895139031673011953689),(1410,846786653651258483701507989526),(1411,801736402056486964),(1412,139104932987028),(1413,1121500773101920308),(1414,1153061706299334809),(1415,38388006967746293205024816),(1416,633901471333153050184327233708),(1420,96718677547956825762471984),(1421,127008023134415),(1422,968358592548855860),(1423,3121461),(1424,3121509),(1425,11400650854583918886972),(1426,2535603292888287675761057945911316),(1429,118208238657683),(1431,21104030021515892747557267085877198886),(1432,139102650572852),(1434,97867541979188),(1437,120960708714548),(1438,896305396288897076),(1440,16980304005),(1443,1144014365272825887),(1452,16712007873),(1454,93696104744503220824875046),(1455,8892199938872273272884),(1457,74355948353677314230747160),(1458,14020097521899197399100),(1460,38388006967746293205090369),(1462,1139547611097202752),(1463,14698127508),(1464,2352920464969264934159934936055828),(1466,11437508280944943357974),(1467,136354408792223),(1468,2535603292888877994092713793224736),(1469,309521886043632799601534566432),(1470,68916520053189935857958965),(1471,103366039642164),(1473,7727890247903465320234632484626505),(1475,8117513257766230212660),(1477,106113676853272),(1478,9224480048822248685746),(1479,2576168110282645202702860428959782),(1486,125906027847732),(1487,309519165702320283398980214801),(1495,135254830145686),(1497,14020088513050473570349),(1499,314474553079800153585719427120),(1500,120960373202996),(1501,990910129481449631),(1502,1144031961552592921),(1503,386578382959305066761281567924922548912145),(1505,3002106140506260349597222644973585),(1507,14430011540),(1508,96718677547953526690521113),(1509,37783101291044110783127597),(1511,14093884498192089227295),(1512,136903559970902),(1516,14093884496544566927454),(1517,9408947487359112798260),(1519,77378373745326065200660625),(1521,20771662175347201013061114886315507744),(1522,623994323798500117755466940549),(1523,1144019871287582878),(1525,963857191877664901),(1526,16711868609),(1528,136354408931543),(1529,140753663271072),(1531,1117010917370028164),(1533,139654620749947),(1534,1107994922022486151),(1535,13208332683068834390054),(1536,314470321470415540720478142508),(1538,9076834030390988685449),(1541,105558955261977),(1542,14093884498192089145375),(1543,9445872502350774812829),(1551,389300641935232441916208542080267184160785),(1553,2576175539735826751410799204630559),(1555,87971199107205),(1557,1026940575902449812),(1559,314474553079777633937241219137),(1563,1080981565830127687),(1564,9076843046387410083975),(1566,314474553079768622890031177759),(1571,314474553190408551085203972127),(1575,14093884496544566927422),(1576,8855256897381701705751),(1577,886400735498763035596462563366),(1580,9371810785588952809630),(1581,314474553190408551085539557407),(1582,1148550410090569881),(1584,127008022913159),(1585,1108016912255041711),(1589,108203214782563847118823462),(1591,136354877857879),(1596,2576175540340363448195508410384416),(1597,1157546610537955464),(1598,130870389230212331186946065),(1599,1121518367771648162),(1604,138003609215111),(1607,16711688375),(1608,16643711001),(1611,314470925933343368481358725158),(1613,16980263060),(1617,108202919607636519910301769),(1619,76473782548155019363393668),(1620,135800424702085),(1621,314474552120375782775898505247),(1623,9297978754048064987190),(1624,9298194926832661831741),(1625,1134992872836702269),(1631,37783470270965980770877486),(1634,14093884496544365289527),(1637,14765670533),(1641,2535605767862373051751216791896108),(1651,13154623641),(1652,13577871053491706593360),(1656,106113140949128),(1659,96718751334932021088870425),(1660,17114800374),(1661,14020097521898996146236),(1663,14020088509750529450013),(1665,1117010915759415428),(1667,136353804632183),(1674,32039153918684608174850087),(1686,314474553079768621790184005663),(1687,9150584977888808198276),(1688,1117010917370028062),(1689,125356339265668),(1695,125358419640452),(1697,2576175539735826751410799204818976),(1698,126457864577158),(1700,609133602644441514852582883474),(1703,108505446021268330798006310),(1704,118209782268051),(1706,96718751334929271772938265),(1713,15436906723),(1722,8707908163813708087502),(1724,130307430326404),(1725,100615985504404),(1726,93695551342177711003418671),(1728,28317776302989068642133190450579977017154502541316),(1729,1117012568382750917),(1733,14020088505352482988085),(1741,16980582646),(1742,932334193576419462),(1743,2089209),(1744,87971199107219),(1751,87421443252359),(1752,16980582583),(1753,16980148372),(1754,130306893521044),(1766,1080990362929848399),(1767,9187302805307445731481),(1772,135254360244374),(1780,314473646385435442613838397520),(1781,14765711556),(1782,1153039715999948945),(1783,262463237744553761983627837444),(1788,16644808910),(1798,129660762420795607546544150),(1803,8892123361184792559752),(1808,1080990367291875392),(1811,93091900066591091609247764),(1812,38387896242220013063675951),(1814,1108003719927685270),(1815,1108007568553951367),(1816,14020097521898996146268),(1818,14093884498192558989367),(1822,140204443951261),(1824,1153061707104641181),(1826,67103316016394208050987140),(1833,279808000370424893023302664236),(1836,1153061706366836926),(1837,5152356030023180206816579912515638),(1839,126036604642849102045700197),(1840,93996380822013768234164253),(1841,1153043564357755033),(1843,1153027620231053465),(1845,2393485283571957786742675004956694),(1853,9076870068535266394247),(1871,1116980129031184516),(1873,136354073288849),(1879,716156463525953590),(1883,125732638950776796537569302),(1890,140204377366732),(1891,136905304817776),(1893,108203546837467422882717769),(1895,1112516666678870180),(1901,1117025213370474700),(1904,126456051982423),(1914,7084265880767993774144),(1918,1117024664284897353),(1920,2072825),(1923,16980582615),(1930,8117414157133615865989),(1933,125358352932996),(1936,125908712800453),(1939,16980517024),(1940,139103523455180),(1951,14093884491596093415511),(1954,1143996227424518168),(1957,21103644591356310488466182758950354988),(1961,135254830145734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c512821d0575 0x1b945fb85050862 0x245c50c8a271352 0x15842b582c102a6) (w 0x135c04e854f0ace 0x290451d86f50a46 0x27601289c104e2 0x10fc15a82930709)) (q (w 0xa644228d510bae 0x286372859f043a 0x5866a8821d1809 0x290c466809d05a5) (w 0x148c1608280813b 0x289463082d4848f 0xa042a784270332 0x286477e896310ce))) (q (q (w 0x23cc1b889fb048e 0x28ec52186f50a46 0x944e082711482 0x233404e83391352) (w 0x26a429182b6848f 0x28613780a084b3 0xa0612c85230581 0x37a417c844d070d)) (q (w 0x186437a84270296 0x212149ca411432 0x354410081cf01d2 0x3bf41498a25043a) (w 0xce44d482711476 0x9f414089fb119a 0x91c12c854f0ad6 0x2334521809d0672)))) (q (q (q (w 0x90a042c0251382 0x73c2ca409d8a46 0x2142b4875b013a 0x21601289c10a46) (w 0x27626b85131a5d 0x164a074c55d1595 0x4472242018762 0x135c66584e9078a)) (q (w 0x1dbc29184a1001a 0x4604280251382 0x11aa121c00d1471 0x1dbc0088247839e) (w 0x4604280251382 0xb643428c630cd1 0x1f3c3888a810c2e 0x1bd436081a110ce))) (q (q (w 0x3bc5fe41a186e2 0x3be2248dd90012 0x38c4d486e50341 0x1dbc36089e3145e) (w 0x11c42b3854f04ce 0x245c0d38525098e 0x9c452088f30ad6 0x28645128a43119a)) (q (w 0x214008827d0646 0x3ba071c0251382 0x11bc60040ef8dca 0x127a0d0c59d0dea) (w 0x113c1db8acb0122 0x11642d3873708a2 0x20ec41c882d10fa 0xcfc0d08c6b106e))))) (q (q (q (q (w 0x18cc105821504b6 0x9c24986650c2e 0x10142158985005a 0xce44d480ef17ee) (w 0x1b1c2ce85e501c6 0x1b044f18a2f144a 0x153c52186f504ce 0xc8c50c84c708e2)) (q (w 0x15ac48b852504fa 0x23cc1fb88a50022 0x944e082711482 0x344668523010a) (w 0x1a242458dea805b 0x1dbc291802d0b2e 0x131c01289c104ce 0xb6042801104fa))) (q (q (w 0xb41218a271351 0x442a7856b122e 0x9c452088cd1486 0x1c401289c1010a) (w 0x464fd80850a46 0x1324008402d97da 0x342918c7e810b 0x2edc30280da8123)) (q (w 0x178c30c814b18d6 0x20e45d986a1136e 0x21e443d851914b2 0x153c2b5860f1206) (w 0x190404286f50122 0x22e44dc89bf0d8e 0x9401689c51376 0x4405786d700a6)))) (q (q (q (w 0x4600883d70a46 0x13a4665808d0775 0x13b4019402d89ae 0x21610582a1114a) (w 0xb2046c0690cb9 0x944e080110a46 0xb63b7846a804b 0x44012852309a9)) (q (w 0x1b3c322843c8023 0x1b045918e26804b 0xd7c1b787c2815f 0xd9c3608d4281b7) (w 0x296c0c68bd881c7 0x28448b8a25034e 0x26a43d88a770c16 0x1c4c057887310ce))) (q (q (w 0x1b040088a430dea 0xdc446680c91476 0x5ba050c2711482 0xf0c1de822b0016) (w 0x37b411f82bd07f6 0xf146fc87650d4a 0x1b743ad8a731302 0x3426b88f30142)) (q (w 0x1a8c0c482de8017 0x3243608a810d32 0x21cc3d887d90f4a 0x21b4417886714ee) (w 0x2860d383710e2a 0xf946fc8ea30b35 0x2efa0b7c1d71bda 0x12f433786490c8e)))))) (q (q (q (q (q (w 0x18408e8160831b 0x11fa0b0c6e509ae 0x28c2e883030096 0x75c129816105ae) (w 0x28bc050818d114a 0x20bc4fd86c113c6 0x1cc437884f10da 0x182c48b81a702da)) (q (w 0x3243ec8e271352 0x1c5443987b1119a 0x29041b88a3b0c32 0x8fa025c01104e2) (w 0x290c3ad82ef0786 0x389c4d486e50096 0x186438a88730fb2 0x440058a191dfa))) (q (q (w 0x233406489fb1476 0x9c452088f306e2 0x12e16082008017 0xc8453f803b0425) (w 0x3dc25b80d70182 0x36c5dd84e90f7e 0x2bc0c28301122e 0xb6c19c86cb0efa)) (q (w 0x135c36089e3145e 0x18644fd8efd0dea 0x21cc3ec87e510ce 0x23340258a191c62) (w 0x1ce0088a3b0a7e 0x54c6a8895b1449 0x159c2b081990c1e 0x9c452082b70a9e)))) (q (q (q (w 0x29dc29f84d71476 0x13bc5548f1a8143 0x1cc48b80c51776 0x1f9405089a90efa) (w 0x3bf4718887310ce 0x2334008804b1432 0x27ec51d82711482 0x12e005853f039e)) (q (w 0x12c52185690d61 0xef2005c9c10016 0x3412d404b801a 0x286006888e80e7) (w 0x2a32051c00d15e9 0x345ef40c1801a 0x3de006846481b7 0x2cf20a9c00d160d))) (q (q (w 0x345574161801a 0x6360068a14830b 0x2d7a0ccc00d0771 0x3460741a1801a) (w 0x84e006837e8403 0x46a115c00d170d 0x3434b411b801a 0x94e006841a847f)) (q (w 0x367212cc00d079d 0x3432c425b801a 0xa4e0068c7e8503 0xb1214cc00d0d89) (w 0x344a942b7801a 0x79e00681e68577 0x86215ec00d088d 0x341e44219801a))))) (q (q (q (q (w 0xb3600682cc858b 0x57a023c00d008d 0x34095415f801a 0x3600682ea8257) (w 0x5652185690029 0x3241b880af0dea 0x9c4520801111e6 0x91c466800b1382)) (q (w 0x91e4e0800b0ede 0x624098816f00b9 0x1a641a28917034e 0x2c3b782ff05b2) (w 0x1f643d288cd0192 0x219c53b88730f62 0xdc400886f50e26 0x27041388a410d82))) (q (q (w 0x7fc1ca82448313 0x87448842d38766 0x179414442d58b2e 0xb4c50c82d5144a) (w 0x1a22144c9e3145e 0x161407786330b2e 0x2fdc697829904fa 0x229403b80790512)) (q (w 0x1dbc26b846b02de 0x29dc58089fb04ce 0x5240a3816d10ce 0x21cc3d881a702d6) (w 0x1b041b886f50e26 0x233406482711482 0x6240ae89170022 0x91c4d4824311e6)))) (q (q (q (w 0xb3a03bc9c10016 0x9d402180a9053e 0x102c1e0819904e6 0x1dbc26681d701b6) (w 0x2c03b801480f3 0x150426e89168017 0xbc466833d0d96 0xb6c00588f306ca)) (q (w 0x2a603f8a4280ef 0x198c2e940db80ee 0x26a437283551682 0x53a06dca3b01b6) (w 0x1ec000805b108e 0x1ef400e8b25032e 0x1f1c3e187930f4e 0x2f241f782a50686))) (q (q (w 0x1fb40b5816d1356 0x1e1c4e787a30f1a 0x36c52086c110e2 0xcf451780110b46) (w 0x3240178a3b13f6 0x2c4798365119a 0x2df40be85028003 0x7600584d71682)) (q (w 0x2a403b89a90dca 0x245c02b884680b7 0x26a43ec860b05f6 0x2de443982a502d6) (w 0x2dec3d1878d015e 0x186443881971b16 0x2864361805b1482 0xbc06483650002))))))) (q (q (q (q (q (q (w 0x278c517801111e6 0x27ec466800b067a 0x33a452440019476 0x13ec30183ef096e) (w 0x1fac4248369114a 0x28940e8864102e6 0x32244d486e1074e 0x290c06b809d1c5e)) (q (w 0x135c03f83550582 0x28ec466800b067a 0x15e4fd80010a8a 0x292437981a91911) (w 0x314466852b01ea 0x16e00583ad06aa 0x26a44ad85491449 0x118c48b80a500b6))) (q (q (w 0x2bac06b8d791e36 0x135c1aa8b411002 0x40058a190d86 0x2ba02bc0a900ae) (w 0x35c4d4898117f6 0xb04274809d018a 0x2c1b388cd0022 0x6da02dc53f09ae)) (q (w 0x229410187711302 0x362c43987f50a0e 0x14fc02d8a190c32 0x15c520836709ae) (w 0xf840088a3b0002 0x6466800b067a 0x15e29e82c107f9 0x182c48b405b8002)))) (q (q (q (w 0x4400f8c231352 0xbc466833d145e 0x1b0400588f306ca 0x16c03bca41002a) (w 0x1aa4653405b8002 0x745a088010a7a 0x76000805b00ee 0x290c4d486f5015d)) (q (w 0x13a40388d2f018a 0x135c29f85130582 0x2c1b388cd0022 0x7400085351482) (w 0x5d409780e280b7 0x245c30589a902ae 0x1fd43f287d919ee 0x1c45218b6510e6))) (q (q (w 0x233419e80110a7e 0x14d4520800b06ce 0x7402d8a190d86 0x34c20640018002) (w 0x761ee88488017 0x245c49881110811 0x153c1c489a9076a 0x29dc52d860f0736)) (q (w 0x290c37a871310ce 0x7540088a2507fe 0x43fc8a410d82 0x153c1ab817a80b7) (w 0x29dc2368917149e 0x290c37a871310ce 0x1b041b88011013e 0x1c600087f91482))))) (q (q (q (q (w 0x16c038837d1351 0x1fe452083711476 0x13202dc0011382 0x28ec1308a410a7a) (w 0x39ac48b40718002 0x1de5398a7501e2 0xcdc16d83650002 0x290c51286cf00b6)) (q (w 0x2894479805b00e2 0x1b1c00e867280e3 0x29cc521401d8c82 0xab40e88a25003a) (w 0xea445284bd00b6 0x28ec4fd8001022e 0x7647980711352 0x245c52081ab01c5))) (q (q (w 0x135c4c38aa31306 0xcdc37080010022 0xe945f140719352 0x245c34a8a190356) (w 0x1b0453a8077077e 0x15a4020817b1482 0x451d80711486 0x26a419b82db06ca)) (q (w 0x2dc332404180b6 0x10344ed8445027a 0x35441968333127a 0x87423683a9090a) (w 0x743708041022e 0x23cc02d83e10002 0x2a2c22785aa803b 0x27040ea802c8083)))) (q (q (q (w 0x1a016c01d0002 0x1e16d80c70196 0xd2c29e804d1485 0x55a026c001003a) (w 0x83c3f287d9000e 0x2d9459781ab10e6 0xb6c1b283a7003e 0x5436086cf066e)) (q (w 0x44278804d1482 0x409689e3145e 0x2894016801d11e6 0x56026802c800f) (w 0x38b42a781951485 0x7843058a73071a 0x408b86e509ae 0x22940da80151482))) (q (q (w 0xb41b2801d0752 0x1c4d4811711e6 0x1ca448b40078002 0x135c0268aa31482) (w 0x1b8401688f3145e 0x290c00084891352 0x1e00e80070172 0x4fc09d80cf0819)) (q (w 0x44a38006802b 0x179c2f48a108003 0x767838000800f 0x2bc119812f1d6d) (w 0x1bd436580e3074e 0x362a016c36705b6 0x21cc6be8435197e 0x1f6434d87dd106e)))))) (q (q (q (q (q (w 0xb6c0ab80af0f0e 0x29fa026c6cf06ce 0x38c432086c71706 0x27144dc805b8c32) (w 0x97a038c007136e 0x28a450e804d0e9e 0xc5f68071005a 0x1b0402983150672)) (q (w 0x2c0c487404d89ae 0x28444d086190c16 0x243203bc33d1452 0x10c472d8b690c16) (w 0x29dc307854f1ea6 0x1ee5b284e110ce 0x6bc3ec80c5007d 0x108448d887309d6))) (q (q (w 0x186412f860b1b16 0x1ec4f58a1d135a 0x1c419e836700ee 0x1c026832717da) (w 0x1b5c02984f10472 0x1e26b818f0d82 0x29dc45683ad14b5 0x2d9445b88670c16)) (q (w 0x2fb445c836704c2 0x14c00388c511a2 0x2452003c18f0d82 0x21cc30587f519ee) (w 0xd9c0168b65134e 0x28fc5f689bf067a 0x63c36080071196 0x4400e8d9f09ae)))) (q (q (q (w 0x1e000851f0002 0x159c160853b001d 0x4d412d81408023 0x13542c0858d0afa) (w 0x42c20686d70dda 0x1e0038001003b 0xb607b81151c59 0xfe11e85b90489)) (q (w 0x6003861b0001 0xdc45408b1f19f5 0x23340008a20800f 0x11e423a8a52809b) (w 0x10e42ab814a80e3 0x11f403840778dea 0x1ee51088cc80e3 0xa84156807d1149))) (q (q (w 0x1e3c1fa407d9476 0x27e3828926813b 0x87419984ad00dd 0x2ca054c6e30b2e) (w 0x2de04980af81a6 0x27ec0e880491df9 0x2bc0a040cf9476 0x2a4407e40db9b5e)) (q (w 0x38e1b3833707ea 0x3a7c1e880af0275 0x27041ab81d5030e 0x22242bf82c281df) (w 0x148c3ec8a590b2a 0x311c258888110f2 0x282c521855b181a 0x75416d812d0002))))) (q (q (q (q (w 0x1341388a410d82 0x228433240f7922e 0x3f606980af081a 0x28940e88e530515) (w 0x1cf404782a70db6 0x1bcc34d861f0c42 0x278c67f87130e2a 0x178427b8454811f)) (q (w 0x1ff4192820b047a 0x23c439886d0fca 0x33c427580550842 0x9041e3826d01fa) (w 0x22941cd804b04ba 0x12947518e5914be 0x148c2978df9096e 0x154c2ac84f31cc6))) (q (q (w 0x75416d8d070a9e 0x282c48b81010d82 0x27ec00082af01ee 0x29041b8804d01de) (w 0x4564d489c104e2 0x1adc2df82351ae9 0x9b4025412f89ce 0x75473383c701fa)) (q (w 0x258c34e8b0481fb 0x212452c89571022 0x3bf430c86751096 0x3f4150812f1432) (w 0x3b14241848709de 0x165442e8889096e 0x7540008a0b0b36 0x9c452083711476)))) (q (q (q (w 0x23a097c04d1382 0x1202047c7130dee 0x21bc3dc8c1f0c3e 0x13ac210808f10e6) (w 0x12c12e824101fa 0x396452f88a50736 0x19b425b84a51d46 0x37e429d84950ada)) (q (w 0x45409785230a5e 0x278c4fd82af01ee 0x1b040ea8d07145e 0x9c452083711476) (w 0x3bc48b81011382 0x450589a9009a 0x12e02682bb11e6 0xd241cc80ef07bd))) (q (q (w 0x99c1e382711cce 0x2704026804b0ede 0x12c3b7827100ca 0x13415d89c1009a) (w 0x22ec75184ce8097 0x19629e859b1112 0x22940dd84c31035 0x7c0fa81b502ce)) (q (w 0x28bc12b80651482 0x245c0e18a3b066e 0x450588f3028a 0x1dc2047c04d074e) (w 0x282c4fd808f007a 0x12c521800107c2 0x32c071408f9352 0xab41cd8b71139e)))))))) (q (q (q (q (q (q (q (w 0x125472c86c1036a 0x249c2918a41114a 0x165458680651d46 0x28bc4f1825713ce) (w 0x70c1b28a3b05b6 0xcdc0a289170ae2 0x19602680011416 0x7e410585af0209)) (q (w 0x9645ae86bd0492 0x139c05f839b0e72 0x1c1426c85210346 0x26ac45284c30126) (w 0x1f3c57787db0fda 0x4e406280af02ae 0x12c19b80011a0e 0x164c3a68a411352))) (q (q (w 0xfac74f81c30ae2 0x1adc16340bf809a 0x7fc01c84eb0c46 0x4e474f83bf085a) (w 0x1dfc50386108073 0x212c17188730cea 0x76c01d87d70fb2 0xcdc06280af02ae)) (q (w 0x14840a184e90d82 0x12dc261870509b2 0x7bc2b881c30b26 0xb6c30c82fd03e2) (w 0x24640de40cb866e 0xfb433880c7073a 0x1f6442782a102ae 0x21bc05587f50fca)))) (q (q (q (w 0x362c24a809b10e6 0x32c2918df90b12 0x22940f781f109da 0x3bf430c8b9f05fa) (w 0xb6c51789e31432 0x245c0e183651476 0xcdc4fd804d028a 0x1943a68a411416)) (q (w 0x4683804b11e6 0x1032063c08f1352 0x2fc74f80cb9b42 0x2fe02681c307d6) (w 0xe409d80691d3d 0x2fc6fc83f9015e 0x341c032874d018e 0x51448b81c31476))) (q (q (w 0x12c50589a911e6 0x196047804d0002 0x95c2cd88891b05 0x103474f8afc811f) (w 0x1dc40438aeb1082 0xf844d48001011e 0x339c29f81cb0096 0x2902047c04d00ca)) (q (w 0x1f9401e88811c6a 0x23c48b80cd0ab6 0x12c4d48a0b1486 0x3bf45e1403d8002) (w 0xd9c01c88a51432 0x164c520840d1d46 0x39042b8874d0302 0x27ec0e58a3b0aee))))) (q (q (q (q (w 0xe602680df0a7e 0x16542cd84831d89 0xbdc5b7807c811f 0x23c3a68a411632) (w 0x3341d287db0fd6 0x37c01e8039122e 0xcdc505853f19ce 0x72c000804b1352)) (q (w 0xe64fd804d00ca 0x13b470b80b70275 0x3b6a01ec1c3051a 0x1d5c62e8bf304ae) (w 0x37e42c940658386 0x385c01e819b0136 0x2294266828d09da 0x194521801f036a))) (q (q (w 0x28bc0e186311482 0x13401c804b1352 0xf40a28916807b 0x26a402580011416) (w 0x14dc76d8592807b 0x72c47a803116ee 0xc606f8ce70a7e 0x3a7c57e82f70819)) (q (w 0x23a018c04d0062 0x22045e78a430eae 0xc448b80cd0fca 0x14fc6738f271482) (w 0x282c01e88f30396 0x12c4d4804d0002 0x2c1bc40318072 0xa42005c1c31af6)))) (q (q (q (w 0x1eea01cc9fb0002 0x2c4181845500b2 0x1fbc3f98aef0ffa 0x16fc41284210fda) (w 0x9ac16c86b90736 0x2643328333065a 0x2bc12e81f90076 0xd9409e800d018a)) (q (w 0x168c36f84bd0356 0x10b40ff8be4807b 0x10dc01e89330266 0x27ec4f18049144a) (w 0x32ac52180cf0d82 0x229415683651482 0x282c51d837903a6 0x270400589170356))) (q (q (w 0x4026803106fa 0xe6c04c832c807b 0x169441280af0266 0x24d4429884b0fea) (w 0x290c067803d1432 0xab401c8a411956 0x282c1bc81d3114a 0xd9400089fb1476)) (q (w 0x2c48b88f30356 0xc4026837d1382 0x9340ad84e8807b 0x32ac024ca43001a) (w 0xa0c64d80c31482 0x34c26d810905da 0xd940d5803d081a 0x28ec0008a0b11e6)))))) (q (q (q (q (q (w 0x2c48b837d1382 0x103201ec04d0062 0x72c00a83790212 0x560268031007a) (w 0xf6018837d0099 0xa8433282090065 0x282c5218be71956 0x245c4e080150002)) (q (w 0x84437c88768097 0x2c0465185cb050e 0x7b42ce83030f9e 0x17841d986651432) (w 0x1bc12e825105b2 0x12c36f800d0666 0x26421b832d0736 0x2bc5128c6f0076))) (q (q (w 0xe3409e80a9018a 0xc540008a0b145e 0x6940058917002a 0xde40e588f306ca) (w 0xf44e0804d0062 0x1ee460f400d8d82 0x32ac44085270552 0xeb45e7855b18b6)) (q (w 0x2a4c04f87408077 0x9440fb86650652 0x1d5c36f8ec50502 0x24cc47a803b1486) (w 0x2904360800d01e2 0x229447983650072 0xde40d281d30396 0x45058a2f13c6)))) (q (q (q (w 0x27ec01e89c1002a 0x134018800b122e 0x6441a38aca801b 0x149c15182a90f72) (w 0x32ac44088790a4a 0xeb45e78c5b0dea 0x561b386c10362 0x50c0e588f30092)) (q (w 0x326c061813b1482 0x136c08482ed114a 0x3420684ed01a6 0x28bc4f1800b122e) (w 0x13401880011416 0x1cd2006c03d1382 0x9c44e040318356 0x7a01eca410073))) (q (q (w 0x90431d401f836a 0x16ea024c2450b76 0x17e4025c6a10d56 0x36a026c617143a) (w 0x22a40df805989da 0x26ea032c8d11236 0x2342037c8c700c6 0x26da03ec9c500c6)) (q (w 0x2802047c8c300c6 0x1bc418285f9000e 0x47808a0d0dda 0x1db419c82db001a) (w 0x323c4ce409b801a 0x28244da809b013f 0x63a04dc00d0002 0x27c2054c00d1e02))))) (q (q (q (q (w 0xce416d89ff000e 0x19fc37885f90a16 0x266a003cc0b0eda 0x2f400380af8a16) (w 0x1e04d800d0152 0x26c6058c8f0019 0x2c626182848137 0x2302003c09b000d)) (q (w 0x11bc4e9409b82b2 0x1dc13b85510a4e 0x23c0a5805b0b3a 0x1bc403e85f90dea) (w 0x1b0403780051b3e 0x404d843706e2 0x14543b6800d0596 0x3403188bf00a6))) (q (q (w 0x2a40068063116e 0x155c310406f800e 0x183c79f83af0e22 0x1f3c3ec8a7710e6) (w 0xb6c3608e2905fe 0x296a05bc6f50c82 0x2c0453b8c53062e 0x12a05fc6410d9a)) (q (w 0x23c54e861703da 0x1f3c1e587110606 0x1405b80bf10ce 0xb6c36080010136) (w 0x1bd400682cb0c82 0x4ec0348ef48097 0x3832047c1c30282 0x40410d816702c6)))) (q (q (q (w 0x240c2ad83b5188e 0x1f402580c5011e 0x10dc1b886c11b3e 0x22e416580010136) (w 0x26cc0298e21001a 0x1bc4ca800d000e 0x18c465404b8152 0x4dc481406f937e)) (q (w 0x36c40c7800b153a 0x367c03e800d1582 0x1bc16580010136 0x22e46d8818f06e2) (w 0x1bc0258c8f001a 0x226a003c00d000e 0x46448585070162 0x283c08687ed0ea6))) (q (q (w 0x389c13086c115de 0x3c04501899d031e 0xd9400680530002 0x12e19e81b30192) (w 0xe9c4ff86d300bd 0x3e4113853d0736 0x63c3af850b1336 0x12c77081b307c2)) (q (w 0x17e0068053000e 0x27fa047c50b13e5 0x266c13080b19b3e 0x12c02f808f0a16) (w 0x12e003800d00a6 0x12c02fc0bd1411 0x9ec7a5404b8002 0x2f2c2928527086a))))))) (q (q (q (q (q (q (w 0x218c12782770496 0x179c1b2805b0b3a 0x280205bc6c70d82 0x28144e580b70846) (w 0x400680531406 0x1d4c569800c816f 0x27bc0c780b7141e 0xcf400680011e02)) (q (w 0x2da205fc50b016f 0x218c1258bcb096a 0x119c234842313e2 0xc5419e80c906ca) (w 0x27cc4fa89c70d82 0x33e44ff40c380a6 0x2fc05b86d90186 0x12c02f80a9001a))) (q (q (w 0x28a2025c0070002 0x1646cf889f003e 0x26840a2890f0386 0x1660298a1f118a) (w 0x32a475780cb1511 0x13b4212405f8386 0x6ac4488c9718f2 0x24042ad8229168e)) (q (w 0x22dc2fc86ef00be 0xf8439582611cb6 0x1c340298ee106ca 0x27202fc059086e) (w 0xab40da8b9f009a 0x367c0328307097a 0x1361b28337028a 0x17c0268d9f1359)))) (q (q (q (w 0x3405480590bce 0x4025809b000e 0x28a2026c00d0a3e 0x2c6cf890f06a2) (w 0x231402984231422 0x26c1b2800d00a6 0x13b41bc40598002 0x8a444e805f83a6)) (q (w 0x230c005890d0ab6 0x2a2a032c6cd16d2 0x11644b18a0719a6 0x21244168a591602) (w 0xab42bc819d1096 0x167430c805f1152 0x367c03288d1143a 0x1b3436080050846))) (q (q (w 0x164032c5e7086e 0x404d8365001a 0x134054800d0a3e 0x2a0a026c04b000e) (w 0xd94763801f0062 0x2a400683371456 0x12c04d804d1196 0x37ba00fc0070002)) (q (w 0x3fc0a380750546 0x11bc43c8c7901f6 0xeb40d5803b002a 0x228c37a855b179e) (w 0x2c02f8ec7122a 0x1b043668a2b06ca 0x108c50b859d0bca 0x7c4d380531446))))) (q (q (q (q (w 0x1344fc88cb0152 0x1c02580050136 0x2392002c00d0002 0x239c03188ab0a16) (w 0x23da003c00d0002 0x108c6cf88e916d2 0x23da005c05311d6 0x2c46e82611b3e)) (q (w 0x23ac00088e7086e 0x3400388df00a6 0x1447880a911ca 0x27e4285806e800b) (w 0x84c14a8104800f 0x5dc564400b8bf2 0x18400540158cc2 0x15343cd84cf0b6e))) (q (q (w 0x1ab454288890b36 0x1bb40bb82170d52 0x151400a83630402 0x2c2406b8aeb0ebe) (w 0x2e006818f000a 0x3c6a00ac11f0569 0x1bb4356879b1996 0x14fc0e7876d0b36)) (q (w 0x26d200fc76d09ea 0x7c4d980010a16 0x22e201dc00d000a 0x1400f803b0576) (w 0x6b42a1403b801a 0x1d4c71e819f1216 0x45018261141e 0x1429f800d00a6)))) (q (q (q (w 0x27fa025c00b06ce 0x27cc484826113ae 0x14c02582550a16 0x34002801f0a7e) (w 0x7e005803b06ce 0x218c1d583a11a29 0x12e5e58b6904ee 0x108c6cf8a01141e)) (q (w 0x45028a03133a 0x1361b3800d00a6 0x27fa02cc053011d 0x108c6cf89f10096) (w 0x142c1b389f51336 0xcf400f804d00b2 0x7e01d800d0016 0x22b444181b1040d))) (q (q (w 0x23443a98e3d033e 0x231429f833704c2 0x19445b404b80a6 0xaec46288bf0096) (w 0xec1b3801f0136 0x1400680530002 0x27c4da400b8016 0x240c03188ac803f)) (q (w 0xaec05e88ca8077 0x1400580011412 0x1da400682bf0003 0x3a000c001001a) (w 0x1e0415a40058996 0x43c6e782308017 0x3636c80530386 0x171a025c4f91369)))))) (q (q (q (q (q (w 0xcba026c5c51a2a 0x12c5064059842a 0x17e29e83fc8097 0x129a031c4c70391) (w 0x196007863d0ace 0x1b9408e82ed1459 0x462b0801080df 0x7f420f86270059)) (q (w 0x420e84d701ca 0x1d608b8896805b 0x7f452a853d126d 0x2764a2800101ca) (w 0x3c84039800103e5 0x17ac1b984990566 0x27e00086e10b3e 0x12456b8c390569))) (q (q (w 0xefc14b848b0306 0x1b842cf826f0656 0x1062024c00103fa 0x139418840a981e2) (w 0xad205bc0010e4e 0x2041c58b9d01b2 0x290205fc00105ca 0x8e446640c38472)) (q (w 0x3b441f40c7813a 0x41415082228193 0x40fe86170b62 0x1e5405487ea8197) (w 0x32c05b835907de 0x1b8451281d10c82 0x32240d983a70d5e 0x28ec4e08a4308be)))) (q (q (q (w 0x23cc18e829b0852 0x1fc06c89e50582 0x1f7c400805703be 0x26a41aa8b410a7a) (w 0x2fc063823913f6 0x406184d703fa 0x15c04e807a80af 0x15a03dc18f00af)) (q (w 0xe202bc07b1e02 0x15c05f89a90676 0x2884520809d119a 0x26a201cc09d119a) (w 0x63c01c40578676 0x1ec780803880f7 0xad428b80b48073 0x10743138607001e))) (q (q (w 0x7f4072802d1676 0xb600083cd0002 0xfc12281d70175 0x1dbc2358205047a) (w 0x7f404f83b304ce 0x4f2016c001005a 0xad42fb8665009e 0xb9c1cb842d04d2)) (q (w 0xc3c15d86071466 0x1c34072831314aa 0xa400081fd0072 0xac4050404f8002) (w 0xc7414d871d0cca 0x4403dc0011c5e 0x13e02788cc8023 0x27617480d9061d))))) (q (q (q (q (w 0x2ebc28081610c4d 0x406440a98002 0x2de73088ae816b 0x15402e828d09fd) (w 0xe7c38a40558002 0x2ebc35585bb0c2e 0xc01c80f101ea 0x99401140bb862a)) (q (w 0x15421080c504c6 0x37ac274814d07b6 0x149c490820b041e 0x1a0c18d85230a4a) (w 0x296407980bb14c6 0x1fb43f887db14ee 0x12bc325864d0fd6 0x1bd41d3848f07de))) (q (q (w 0x135c51780030b46 0x7f41d982f304fa 0xdb4027812d005e 0xe418a802d1382) (w 0x289436787df11e6 0x45058a3b013e 0x351411f86148047 0x1b744c08f5313ca)) (q (w 0x8c5218757071e 0xecc179809f04fa 0x2d426b81fd1476 0x8aa011c0011416) (w 0x2c6c73d85d51bf2 0x28942cf826f0dc2 0x1bd4247863f0c82 0xe41b684d7009e)))) (q (q (q (w 0xb600087df11e6 0x39ac52386930371 0x289448b85230d9e 0xe8c0788d030456) (w 0x15a453989811ea6 0xdb40168a430dba 0x23cc05a84d70072 0x8c3358a0b0fbe)) (q (w 0x1ec054402d8002 0x3c407a89170ad6 0x340c209405589ae 0xed448b8a8f0ad6) (w 0xd04388409f8736 0xc2c21a83590e26 0x2dd416c86a305c2 0x1f9452c8839063e))) (q (q (w 0x220443c887b041a 0x15404f8a5b171e 0x1b3c52186f50c82 0x1240e88a2503d2) (w 0x8c335802d1382 0x282c3ef80b511e6 0xc5400180390e1a 0x44fd81fd009e)) (q (w 0xb6000809c8047 0x8e0278c910045 0x447287df13dd 0x2d400889e48093) (w 0x7f4016833b1382 0x426b8023009e 0x1d2008c04f1442 0x8e00086e501ca))))))))) (q (q (q (q (q (q (q (q (w 0x444d480bf1441 0x19ec01f4011809e 0x3ac21481550306 0x1aac3138ecf0b76) (w 0x17e4350871d0de2 0x14c01c870d03fa 0x11a01cc0010022 0x1bc438e840306ea)) (q (w 0x2ee201fc0010dde 0xe2023c0010a7e 0x7f401682b5007e 0x400885f9040a) (w 0xe421180108073 0x230401489b48023 0x418540398002 0x13e000830e807f))) (q (q (w 0xe0202ac0010619 0x418940758002 0x2a600080ea813b 0x36205ac00101a1) (w 0x407040bb8002 0x30e00080ec817f 0xb9a063c00105c9 0x418440c98002)) (q (w 0x33600083908197 0x2b0a067c001126d 0x44be40d18002 0x3660008b6281a7) (w 0x28206dc0011391 0x451e40a18002 0x3860008a4a81bf 0x302071c00114dd)))) (q (q (q (w 0x455640c18002 0x3b60008abc81d7 0x2492077c0011271 0x457840f78002) (w 0x3f6000815281f7 0x197a07fc0011615 0x458e41058002 0x4360008b348213)) (q (w 0x16ca087c0011675 0x438e41158002 0x47e000818c8233 0x682097c001112d) (w 0x47a241358002 0x4e600087de826f 0x200a0a1c00116fd 0x456b41458002))) (q (q (w 0x52e00088548293 0x20d20a6c0010f05 0x4168414f8002 0x5560008a5482a7) (w 0x2cc20a8c00102a1 0x44c841578002 0x39600080e482b3 0x372044c0010111)) (q (w 0x427140dd8002 0x576000838282b7 0x2f6a0b0c001056d 0x430641638002) (w 0x5ae000862682cf 0x18d2014c0010051 0x40fd416d8002 0x6e000801a82e7))))) (q (q (q (q (w 0x17720bac00103cd 0x431b41778002 0x5f6000823682f7 0x5a0c0c00103d5) (w 0x406a40178002 0x60e000821881ab 0x4aa040c0010101 0x4207412b8002)) (q (w 0x63600084d28313 0x1420c8c0010745 0x41e640518002 0x60008334832b) (w 0x27ea049c0930725 0x244a0a7c8bf029e 0x1b2c5c7869f1a9e 0x23345f688b8832f))) (q (q (w 0x26e45f68a248333 0x6760e08a0a8337 0x72c00b808d0275 0x6d4412408d81ba) (w 0x484049809681bb 0x15142618f15056a 0x3b40308539019a 0xb12030c1c50ad6)) (q (w 0x34c41984027804e 0x264a049c39b075a 0x854075832f004e 0x12013c6e5018e) (w 0x26a2002c0a7098a 0xd469f40978d96 0x135c07280e10222 0x41415a40358022)))) (q (q (q (w 0x30c15a40a78292 0x5cc02740cd8176 0x4740a640ed8186 0x20407682b50176) (w 0x1ca05dc6e5018e 0x42404e834f02ee 0x2d60c082b5016a 0x24e37280c70125)) (q (w 0xad4084c1730139 0x20409580a68223 0x422053c0c70dca 0x442084c2b50186) (w 0x1bc15a40d781ae 0x1be040817702e6 0x10a084c1490211 0x242178f1b091a))) (q (q (w 0x26406640438022 0x45c09741118666 0x48607f80cc822f 0x4460638111025d) (w 0x8a097c54f0449 0x1a408341498e56 0x2862083c13b0282 0x4ee0088a1707ae)) (q (w 0x536485813911a5 0x5b400784410569 0x1d8c44988db0302 0x4fc613837a82db) (w 0x1c7c260865a827f 0x6606087630032 0x5cc065865d0279 0x1a140be80fb0cca)))))) (q (q (q (q (q (w 0x9f42c2862f03ba 0xa3c00c80ad07fa 0x28ec3b1816d0182 0x4cc28040199e0e) (w 0x644a240ad82ce 0x350c291810e8197 0x23cc07dc36d0356 0x4ce01a808d122e)) (q (w 0x5f400b80fb11e1 0x4cc30d8353122a 0x5e01a813b0d7e 0xf8407dc0bb1351) (w 0x204059811682cf 0x186c36b89a70216 0x32c395801702ce 0x232c30d88cc802f))) (q (q (w 0xbd200bc09b002e 0x3dc6a4407580ea 0x2702059c01109ae 0x66401489bf0c36) (w 0x2e3200bc0170072 0x4746a8811f043a 0x35408282b509be 0x4406386e50102)) (q (w 0x17e2b5805e8073 0x612065c0bb1329 0x1dbc0e7815d0572 0x14bc61540d584ce) (w 0x46c58d80cd1996 0x4426b856b039a 0x2a1422580048217 0x3340ec828f012a)))) (q (q (q (w 0x21940608d79091a 0xd5429e846b1e52 0x4e42888b411002 0x61c008876309ae) (w 0x164a281df025a 0x3c1c002805f122d 0x2702002c017128a 0x3c1c07d405f96da)) (q (w 0x9c204ac3e1128a 0x1404a805f17da 0x42c48b4005928a 0x251400285b480bf) (w 0x189414380e8800b 0x123c25785270a4a 0x350c04acb79016e 0x1e5c09c88f306da))) (q (q (w 0x4b448b80a501ea 0x4ec35f86f5002e 0x28bc18a80030d96 0x110a052c3a7000a) (w 0x123c2578a250a4e 0xbc1b6810b1a86 0x2940c3813911e6 0x1b2c35f86f5025a)) (q (w 0x5c51783150006 0x2961d380050276 0x1a143ce863f0105 0x3146bc8f1b0262) (w 0x135c6f584e902b6 0xddc44040838022 0x18fc0768aa51a7e 0x162c05986850d5e))))) (q (q (q (q (w 0x4b40418bf10ef6 0x3d436583150e1a 0x11ac26b8917076a 0x1d40b7805d0022) (w 0x1cac3b7831504ce 0x245c06a88f3034e 0x5c05289c102c2 0x289202ec61b000a)) (q (w 0x34bc630854f0e5a 0x135c2748ccb019a 0x149431287eb14ee 0x2de41f785230a4e) (w 0x1bd41d6836d14fa 0x192041c9e30d7e 0x56c4c284010a5e 0x3dc15e81050186))) (q (q (w 0x27043b7813509ae 0x4e447981a70106 0x26a448b80c70dca 0x1438680170276) (w 0x1630d801100ba 0x174002861b06b5 0x29f43cb8094800b 0x69c35f86f506da)) (q (w 0xd8202ec3b501ea 0x123c25785270a4a 0xbc1b683a71a86 0x278c51786f5025a) (w 0x20e4d4809711e6 0x2822002c00511d9 0x269a04ac0050272 0x23c402e80a58176)))) (q (q (q (w 0x4ec783818f012a 0x288c3638a2b13be 0x28ec5f689bf00a6 0x245400b80051412) (w 0x37342af40b7800a 0x123c25785270a4a 0x1bd40d983a71a86 0x182c4d340d586da)) (q (w 0x3c1c0c786bf01aa 0x28ac4ef80170276 0x1b1c5048bed137e 0x61c51d80531446) (w 0x1404a88f1016e 0x5e04688cc800b 0x57a00cc0191199 0x18f4064858d0956))) (q (q (w 0x6040768141015a 0x2fc401580370982 0x3840ca8c2b1a7e 0x34426b8159021e) (w 0x6600c88cd0022 0x40bd8c590169 0x1a12000c0810dca 0x128478d8d79053a)) (q (w 0xae008872b1bd6 0x21ec41688390081 0x112c019403790f2 0xce3708597043e) (w 0x2a92000c0290001 0x1a140f6863f006e 0x2fc43bd858b00f6 0xed404b85c30056))))))) (q (q (q (q (q (q (w 0x1afc3958075122e 0x101c23582711482 0xcec4e0876f04ce 0x135c08480091352) (w 0xcc0cd40098022 0x270413381090012 0x307a004c9a90676 0x21e43dc89570c4a)) (q (w 0x18fc2a7872f1102 0x3c6c6bc86850b22 0x149c6f5815b0842 0xae00886f50a46) (w 0x35240628aff02d5 0x18fc2a78bbf1622 0x29dc5528a4d0aba 0x1c4c43988670f62))) (q (q (w 0x135c35f86f50056 0x28413c801101ee 0x2b3c452800906b2 0x278c517812d02de) (w 0x3d404b813911e6 0x9c45208917076a 0x27043b7826700ea 0x2639589a90676)) (q (w 0x6400480a70175 0xd6a004c0050276 0x58446689c10676 0x282c0028009006a) (w 0x35e4344400987ae 0x37e407685851bd6 0x1cc06480110166 0x1b8432986550306)))) (q (q (q (w 0x2c444fd85e50336 0x9c43b7826700ea 0x1cac4d4833b1382 0xae008812d0bc2) (w 0x1e412280df00d9 0x2ec133806f0256 0x178401586e50102 0x17944fd402b825a)) (q (w 0x48c199821d144a 0xcec4d480c70dca 0x6401581611382 0x186c00480050276) (w 0x280c2f289ee8033 0x2400c8a0b00a6 0x31ec08740098276 0x282200cc17d01ca))) (q (q (w 0xae0048a3b003a 0xac465833b0149 0x282451d8bed137e 0x41a002c0050012) (w 0xc2004c1c301ca 0x56c6bc402b86da 0x1d8c29e8db314da 0x2512018c01101ca)) (q (w 0x23cc48b80310056 0xa44e082bb0012 0x146488005119a 0x22ac01488de8057) (w 0xae1eb802a8067 0x1344565843309f9 0x204c067827f02f2 0x149c0a387b914b2))))) (q (q (q (q (w 0x21e443d85230a4a 0x316c655858f1102 0x156c0808bcf0356 0x53c48b83a706da) (w 0x1afc51789a911e6 0xaec01889450dea 0xc364813b0012 0x140158057119a)) (q (w 0x44c0a8402b87ae 0x23340728d3f0016 0x324400880c701da 0x2e1eb802b000a) (w 0xa64e080291199 0xf5c002800b1922 0x13f2015ca3b0017 0x5d42688c51186e))) (q (q (w 0x21ec2918813019e 0xdb42ad8bcf18b6 0x2435f88f1122a 0x13c409d84a90576) (w 0x14c51180050d92 0x1201bc02b0016 0x2c01b88cb017a 0x2c0158005000e)) (q (w 0x1e00884b8800b 0x25144d488cd02ae 0x286435f81328017 0x2334005809b0022) (w 0x524466400b9352 0x26a005c00b0136 0x17b2015c00b003a 0x1ac43c844d105a)))) (q (q (q (w 0x1bd430c8b6914b6 0x178c78388bf031e 0x230c45b88c5074e 0x26c02980050056) (w 0x2015c0110016 0x2b04063872b001a 0x49443582768003 0x82c19783330736)) (q (w 0x1b1c320824f18d6 0x63c00088c3118a 0x31c5608d9b0bc2 0x14c04d86d70056) (w 0x600880050016 0x4fc32e80bf0699 0x55c4a2400b9656 0x22442a78050801b))) (q (q (w 0x29dc4d080dd149a 0x21cc43382770fea 0x32bc4808cfb075a 0x14335899f11ba) (w 0xae008870d006a 0x33ec4528c7d10e5 0x2c1b681ab03a6 0xe9c50c88f3122e)) (q (w 0x5c01a800d0056 0x8c0088097000a 0x3604d872b119a 0x1458783e904ed) (w 0x36424e88b6802f 0x5c1cd83a7075a 0x63c00e88c3118a 0x3436b8f0700a6)))))) (q (q (q (q (q (w 0x600880010136 0x10c39385871911 0x20040668d790cc2 0x441aa853d1682) (w 0x33dc006c2a106b2 0xda4452894502fe 0x355200ec0051352 0x23cc017849b001a)) (q (w 0x229400e891700c2 0xf84335872b06d2 0x141d38945025a 0x2b646c0400d9352) (w 0x1bec38b847b045e 0x313c2f8869f0d1a 0x20b442780f3086a 0x1fc43ed8b0114ee))) (q (q (w 0x83400687eb0fda 0x14320859d032e 0x28bc50c80970006 0x444fd89a9074e) (w 0x289400e805e801b 0x245a00ec001001a 0x4b408580b3025e 0x1f6c53b86e11352)) (q (w 0x34512801d0fd6 0x17a44fd400d8002 0x4450c8005001a 0x23cc02e8082801b) (w 0x28bc04b80030002 0x4450c86bf1352 0x2ea006c00d0272 0x36006801d87c2)))) (q (q (q (w 0x23a4508836d09c1 0x17b2011c011000a 0x32c471a802b90ea 0x1afc30c8b79195e) (w 0x16046f584210046 0x1409c80b30a9e 0x61c37a870d025a 0x132402983ad035e)) (q (w 0x3436b8acd0002 0xdb407887948047 0x23a45d786410366 0x144cf84b31422) (w 0xbe00881390002 0x23ac02d856b0121 0x14c0028049029a 0x13201ac6bf0272))) (q (q (w 0x1b1c320859d0e2e 0x2684580882f109e 0x219c436886f064e 0x33ec1d383ab0742) (w 0xd40d9836d16f2 0x1401786bf0c32 0x426486f500a6 0x3436b86ef0bc2)) (q (w 0x2832006c01d0046 0x282a003c00d000e 0x11342f6401d801a 0xd7424b882d004a) (w 0x9dc03582ab10f2 0x2da41278b0f14b6 0x280c32085e30b3a 0x1bd430c801d00a6))))) (q (q (q (q (w 0x28145008005000e 0x267400883a7001a 0x2f445054007801a 0x128a011c00d003b) (w 0x2de4587835d06d6 0x31ac105832f0736 0x19042f1859d049e 0x282c0ce86d90d8e)) (q (w 0x8c37a86bf0c32 0x345028a01000a 0x1c00d80c7062a 0x9c02740078022) (w 0x3040758bf702e6 0x15c06386e50072 0x2514002866b1e0e 0x360008007003a))) (q (q (w 0xd641b680d711e5 0x22940338664803b 0x1fd41f888250542 0x5cc00e8cfb10e6) (w 0x8740a98d5117ee 0x6c0408017144a 0x19ac02b80931432 0x92a00dc011000a)) (q (w 0x5c1f1801d87ce 0x44002899f1342 0x1400e80168047 0x14c05d8022803b) (w 0x6e19d83e10036 0x5e00b83e30039 0x3400d8a01033a 0x60088001000e)))) (q (q (q (w 0x402584c9007a 0x1bbc00c88b8800f 0xa45f686d7159a 0x2fb44db400d8002) (w 0x183a00cc0111432 0x37ac2a784210056 0x16c29180050526 0x14c0cd8e211366)) (q (w 0x6435f866b1382 0xb7200dc0050002 0x37ac0ad8421013e 0x1afc4fd805b0a46) (w 0x1400c85e30b86 0x255a00ecbed0002 0x163c210887902ca 0x3d46f58c3d149e))) (q (q (w 0x37e42a781a7076a 0x2c6c6a488f3122e 0x135c09c80f70216 0x25c09686190dea) (w 0x27ec77e86e11352 0x66c00880050cd6 0x6c5f689a9003a 0x1c0008019001a)) (q (w 0x29c18a80ca801b 0x7a006c00d0002 0x1bd425e806b076a 0x75c44d85e30c32) (w 0x1db43d981c71216 0x6740028a01000e 0x3400089b51416 0x600689ef0022)))))))) (q (q (q (q (w 0x144ee81691a59 0x8b409e40078002 0x222c08680e3065a 0x3b445c80e50576) (w 0x13b4055400d818e 0x227404581d30986 0x32ac0f281930542 0xdb42ad81ab0202)) (q (w 0x56400488e9121a 0x1ee43fa80010576 0x3c040c78a5b1102 0xe9c50c80531422) (w 0x27c200cc011000a 0x3e417886a307e6 0x20e400c88c30676 0x296c440887b0fca))) (q (q (w 0xe9c5088f01031e 0x1450c899f00a6 0x27ea00cc0110002 0x13c478089a9010e) (w 0x1dda00dc0110002 0x17b42d4880f0042 0x1f9441684bf154e 0x220443c82ad08e6)) (q (w 0xe9c6628b0f00d6 0x1dc30c86bf0dea 0x3b2c2ce80170c82 0x145b4843b049e) (w 0x3b2c0a740178002 0x640008005049e 0x243a00ec01b128a 0x2400fccb106a2)))) (q (q (w 0x1402988c50576 0x26a2010c9450002 0x245c47981ab13ba 0x1446680090576) (w 0x6c4a280190002 0x8c00e80208047 0x200ec01b0032 0x8e00e80219922)) (q (w 0xd642d68b2119f5 0x1bbc02a81ed0bc2 0x1ab435d81550842 0x14fc054804709de) (w 0x25800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040470),(1,1491011),(2,1040496),(3,38388006913680004845133853),(4,1302681),(5,136353871560857),(6,1135012671495077912),(7,14631420108),(8,229),(9,140202162528415),(10,824246153117843588),(11,314474552747736240609059938359),(12,100064081772609),(13,16980033663),(14,100064081485848),(15,343042844366191780559655522119383096418369),(16,16644038681),(17,136351656697921),(18,1121482627401883749),(20,16643522584),(22,1343635),(24,16980517017),(25,85766202163224),(29,1121483172929060888),(30,16644014144),(31,12617924772),(39,11946721428),(41,2040039),(44,1107989974220161199),(45,2576175539736601690325922993635401),(49,16175022289),(50,348491019398977729950554012355437293707440),(52,10268778629),(56,287236245327364463160044789837),(59,38388006967746293205229647),(62,1144051203006005272),(63,17114833111),(66,9150629979789415735312),(67,1139536064412196919),(68,633902378211985202442657038484),(70,136353871536281),(71,126450683011097),(76,12282290311),(78,12617810068),(81,140200551833772),(87,100061397041177),(88,16711139400),(89,9076798001592090738840),(92,140203907670231),(93,14429978807),(97,1220741),(99,1499315),(100,1532083),(102,1220742),(104,16644251797),(105,12617965732),(109,12282265748),(110,96718234826099057001472017),(114,1253525),(115,16712081641),(118,1458309),(119,1148555906574942356),(123,1867923),(126,11946803357),(127,136901949841543),(129,108202919607636519708975187),(132,1540230),(134,11946721433),(135,14765711513),(136,139654487007382),(138,136904768258201),(140,16577429668),(144,136901949841557),(147,15237870862240295297127),(149,135252883775671),(155,139647976980504),(156,1761437),(161,12617924761),(162,125358419681412),(165,140200686051463),(170,14161313940),(172,1794201),(175,9445818464107209818298),(177,1148553160078016699),(181,16577233044),(184,140203169374423),(186,14765449369),(187,1417381),(190,15637618825),(192,12617719941),(196,125351036977176),(197,100615582834820),(198,100059853537304),(200,1148549861878776023),(202,14430085273),(241,16711901399),(270,15503646887),(272,107598678099293235598630948),(282,15637815461),(285,37783101291044113199169596),(287,9445818460806795747517),(293,38388006967746293205008432),(297,1121518367435563140),(315,38388006967746293205024828),(346,9798992004),(349,1286297),(354,7047507517102942773384),(356,936843840987472005),(357,136896043286552),(358,16174760113),(387,17047003262),(522,9408974517204690960591),(531,38388006967746293205286972),(557,15053020595190753755202),(584,77380661420849020725223623),(605,1148544363246797006),(609,14631444625),(630,10268844169),(665,172882219891467661308025227170367893020711),(689,1148557009308385428),(715,16175145191),(722,126035977494082992298827836),(742,16644243543),(798,1135037413527748797),(819,1040435979809603750),(831,17114800321),(833,20771581025887237229109400102475399190),(957,1135037413527888044),(985,633883636688441236072824627301),(997,127243944051482240049889330),(1035,3514711),(1038,32039965719552235623956508),(1053,3481959),(1068,37363895547520873333259524109595395623388837290013),(1073,38388006967746293205008422),(1076,1126035161940942995),(1173,1148522920622260288),(1186,2064508),(1216,140202162667655),(1220,84122572824712),(1228,1144051210120052761),(1234,139654687867004),(1260,6752310062980900307046),(1296,16644751385),(1324,3416445),(1337,17114521750),(1382,17181909207),(1408,3383655),(1452,16712007873),(1460,38388006967746293205090369),(1477,106113676853272),(1487,309519165702320283398980214801),(1502,1144031961552592921),(1505,3002106140506260349597222644973585),(1507,14430011540),(1516,14093884496544566927454),(1525,963857191877664901),(1526,16711868609),(1535,13208332683068834390054),(1541,105558955261977),(1557,1026940575902449812),(1559,314474553079777633937241219137),(1591,136354877857879),(1607,16711688375),(1608,16643711001),(1617,108202919607636519910301769),(1623,9297978754048064987190),(1624,9298194926832661831741),(1625,1134992872836702269),(1637,14765670533),(1661,14020097521898996146236),(1665,1117010915759415428),(1689,125356339265668),(1695,125358419640452),(1713,15436906723),(1741,16980582646),(1743,2089209),(1754,130306893521044),(1788,16644808910),(1839,126036604642849102045700197),(1893,108203546837467422882717769),(1918,1117024664284897353),(1920,2072825),(1961,135254830145734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722804 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x23ac65881b30d05 0x178c00b40278676 0x1b241d380f9004e 0x144a286190002) (w 0x2da42998276802f 0x268c4d088630496 0x14c0128017195e 0x6c4a2801d0046)) (q (w 0x640018001000a 0x2514780803c8007 0x2c0408187ca802f 0x218c433886d0632) (w 0x6667d8277084e 0x6e00180210051 0x142ad8007084d 0x2e2c3d940078002))) (q (q (w 0xec00488b90eda 0xb2c0128033000e 0x4400b80050312 0x762858000800f) (w 0x1bd400086c90031 0x142f186bf0c82 0x744d940198b3a 0xc00d80070006)) (q (w 0x428589f0803b 0x49c41540218022 0x7b411a8221080e 0x186400c83590232) (w 0x2d6437680210d7e 0x5c002801d0eda 0x23c001801b000e 0x14c0018001000e)))) (q (q (q (w 0x2bc0c640078036 0xe0018001000e 0x251429e85cd02ea 0x397c06940078002) (w 0x109c5ec835910f2 0x186435f86f50006 0x4450c8005000e 0x660958108802f)) (q (w 0x116c40e885919f5 0x154452c884910fa 0x20dc580883b00e2 0x1674765805b002e) (w 0x4364864100ee 0x1afc37a89e3145e 0x3bf450c80070c32 0x1e00880050cd6))) (q (q (w 0x1b8c088818b0b99 0x3b44fd8007144a 0xc06380010e56 0x1b646cd8944800f) (w 0x230a00bc003000e 0x1445f88c5185e 0x62c00b80530002 0x1b6408880c701da)) (q (w 0x443958003000e 0x9dc21b8cb28037 0x1c34000800516d2 0x84012801f002e) (w 0x4a407f839b0036 0x3b408880f70316 0x427880050e56 0x1c36c8053018e))))) (q (q (q (q (w 0x4400b870d0006 0x323c605800c800b 0x1c3400180070002 0x52000c005002e) (w 0x1cac076811101ee 0xc00386d9018e 0x2862000c0110002 0xc451d40038022)) (q (w 0x290a002c945119a 0x19ac46680d10ac6 0x40088945000a 0x50c0c08d32800b) (w 0x1fc52040078022 0x32440008a431416 0x16342484005800a 0x43c7a980ef001e))) (q (q (w 0x15a436e80e5032a 0x282c046800b02e2 0x170c1f08a43119a 0xe94341400b8002) (w 0x10540328088801b 0x12ac22e8757059a 0x33436e85691ea6 0x3e00884d71302)) (q (w 0x1084007823b1475 0x3346658bc70a46 0x5c40598d0306da 0x58c47984bb1302) (w 0x358c09c84d714e6 0x1438680030b86 0x15a436e800b025a 0x440008a431416)))) (q (q (q (w 0x3e15d88cc8017 0x18f413a877b1b69 0x153c27e40158022 0x20f42c884d1102e) (w 0x195c6518df91856 0x1d5c2e18c6f0c7e 0x27ec21b80631486 0x43200bc0010022)) (q (w 0x1a140af82350192 0x1d5c03180170d02 0x446681591486 0x3740428bfe802f) (w 0x16943f6883707e2 0x6ac00b8a3b0bfe 0x245c00a8101074a 0x23cc004800706da))) (q (q (w 0x27ec2f2800f01a2 0x1c34001859d0b86 0x23344d4800b000a 0xe0058c910022) (w 0x1615a80ef10d1 0x1b7c06383d300b1 0x1b7c06680048013 0x5dc16280d2800b)) (q (w 0xccc19780450146 0x3b407e80050132 0x1600486df018e 0x170c6b180031486) (w 0xe008800107c2 0x289452180b91415 0x642004c0010006 0x290c50580090ad2)))))) (q (q (q (q (w 0x260008003144a 0x18c39f823f000d 0x1b6c2cb86510eae 0x2622005c15901ca) (w 0x2f0c520400f89da 0xd640078087114a 0x28ec4fd80071dfa 0xaec07280ef0016)) (q (w 0x290c50c83e1119a 0x13c40018a251352 0x324400080110012 0xb140c040078012) (w 0xb12004c18b00d2 0xb401f82b5008a 0x2ec5f5800b818e 0x28c1ea81770012))) (q (q (w 0x289410e89d90cce 0xc00380c71486 0x452001c00107c2 0x332a003c001060e) (w 0x5ac37681450b1a 0xc1c09b814102aa 0x400888d10006 0x240be80068013)) (q (w 0x1e000800311a2 0x1e0038d9f0005 0x2600089a50005 0x1c00180e71331) (w 0xb241cb400f8002 0x34fc27480c90b1a 0x441f0804f013a 0x246c07a800c802b)))) (q (q (q (w 0x5406182530ad6 0xdb45cf88a90986 0x2b340f188f70366 0x28a436784d70272) (w 0x1c3419d800300a6 0x44ff8a1d0c32 0x28fc4ff8bbd0022 0x26b41838009001e)) (q (w 0xc6cf8001000e 0x36c0058120800f 0x31c183811101da 0x400180070db2) (w 0x14c6b183e1000a 0xe00880070006 0x2ca003c0011485 0x28842b486dd0026))) (q (q (w 0xc01489c1025a 0x5dc0054009800e 0x87433383331256 0x31c07686df0006) (w 0x140a580188017 0x2436f800b1ac6 0x2712002c011000e 0x400280031b3e)) (q (w 0x40588004800f 0xc6cf807c8013 0x2ef2001c001000a 0x24001800717da) (w 0x1433f8001000a 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h44 h60 h64 h92 h100 h106 h112 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722804 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4125,Z926,Z926⟩,Z1646,(R Z2696 u100 100)⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,(R u21 Z1133 21),Z1931,Z2906⟩,⟨⟨Z531,Z3965,Z531,Z531⟩,Z1312,(R Z2218 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z720,(R Z4038 u100 100),Z720,Z720⟩,Z1537,(R u112 Z2464 112),Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z4149,Z980,Z980⟩,Z1712,Z2768⟩,⟨⟨Z353,Z3913,Z353,Z353⟩,Z1182,(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z556,Z3983,Z556,Z556⟩,Z1365,Z2325,(R Z3205 u122 122)⟩,⟨⟨Z773,Z4058,Z773,Z773⟩,Z1557,Z2537,Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1039 u92 92),(R Z4165 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1809,Z2811⟩,⟨⟨(R u65 Z450 65),Z3930,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,(R u112 Z2045 112),(R u57 Z2953 57)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4003,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u21 Z1449 21),(R u112 Z2369 112),Z3260⟩,⟨⟨Z809,(R Z4076 u60 60),Z809,Z809⟩,Z1585,(R Z2593 u122 122),Z3517⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2851⟩,⟨⟨Z499,Z3947,Z499,Z499⟩,(R u57 Z1248 57),(R u106 Z2148 106),(R u121 Z3039 121)⟩,⟨⟨Z671,(R Z4020 u20 20),Z671,Z671⟩,Z1510,(R u112 Z2409 112),Z3303⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4096,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1606,Z2647,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z4129,Z934,Z934⟩,(R Z1655 u92 92),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1936 101),Z2911⟩,⟨⟨Z541,(R Z3969 u100 100),Z541,Z541⟩,Z1331,Z2222,(R u121 Z3150 121)⟩,⟨⟨Z736,Z4044,Z736,Z736⟩,Z1541,(R u112 Z2475 112),Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z4153,Z985,Z985⟩,(R u106 Z1755 106),Z2790⟩,⟨⟨Z403,Z3917,Z403,Z403⟩,Z1196,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨Z560,Z3987,Z560,Z560⟩,Z1384,(R (R Z2351 u42 42) u48 48),(R Z3210 u122 122)⟩,⟨⟨Z779,(R Z4062 u60 60),Z779,Z779⟩,Z1561,Z2563,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R Z1814 u100 100),Z2815⟩,⟨⟨Z471,Z3935,Z471,Z471⟩,Z1225,(R u112 Z2052 112),(R u57 Z3011 57)⟩,⟨⟨Z622,Z4008,Z622,Z622⟩,(R u85 Z1475 85),(R u106 Z2373 106),Z3291⟩,⟨⟨Z815,(R Z4080 u100 100),Z815,Z815⟩,Z1589,Z2617,Z3525⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,(R u85 Z1104 85),(R u101 Z1896 101),Z2858⟩,⟨⟨(R u106 Z503 106),Z3953,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1271 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z687,(R Z4026 u20 20),Z687,Z687⟩,Z1514,(R u112 Z2414 112),(R u112 Z3307 112)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1617,Z2659,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z957 u20 20),Z4141,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,Z3902,Z309,Z309⟩,(R u85 Z1158 85),(R u101 Z1941 101),(R u57 Z2917 57)⟩,⟨⟨Z545,Z3975,Z545,Z545⟩,(R Z1339 u122 122),(R u37 Z2284 37),(R Z3180 u64 64)⟩,⟨⟨Z748,Z4048,Z748,Z748⟩,Z1545,(R u112 (R Z2482 u108 108) 112),Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R Z4157 u60 60),Z1025,Z1025⟩,Z1765,Z2794⟩,⟨⟨Z429,Z3921,Z429,Z429⟩,Z1213,(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z586,Z3991,Z586,Z586⟩,(R Z1390 u92 92),(R u112 Z2358 112),(R Z3234 u64 64)⟩,⟨⟨Z785,Z4066,Z785,Z785⟩,Z1569,Z2579,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u44 Z1829 44),Z2837⟩,⟨⟨Z488,Z3939,Z488,Z488⟩,Z1229,Z2064,(R u57 Z3015 57)⟩,⟨⟨Z645,(R Z4012 u60 60),Z645,Z645⟩,(R u85 Z1488 85),Z2394,Z3295⟩,⟨⟨Z820,Z4088,Z820,Z820⟩,Z1596,Z2630,Z3564⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3878,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1109 85),Z1905,(R Z2881 u64 64)⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,Z1288,Z2170,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z702,(R Z4030 u20 20),Z702,Z702⟩,Z1519,(R u112 Z2418 112),Z3312⟩,⟨⟨Z903,(R Z4106 u100 100),Z903,Z903⟩,(R Z1630 u64 64),Z2678,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z4145 u60 60),Z969,Z969⟩,(R u101 (R u65 Z1692 65) 101),Z2764⟩,⟨⟨Z334,(R Z3906 u100 100),Z334,Z334⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R u57 Z2922 57)⟩,⟨⟨Z550,Z3979,Z550,Z550⟩,Z1352,(R u101 Z2310 101),(R Z3184 u64 64)⟩,⟨⟨Z767,Z4052,Z767,Z767⟩,Z1551,(R u112 (R Z2486 u108 108) 112),Z3412⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,⟨Z1034,Z4161,Z1034,Z1034⟩,Z1782,Z2802⟩,⟨⟨(R u65 Z441 65),Z3925,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1217,Z2017,(R u121 Z2943 121)⟩,⟨⟨(R Z613 u108 108),Z3997,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1397,Z2365,Z3244⟩,⟨⟨Z804,Z4072,Z804,Z804⟩,Z1580,(R Z2588 u122 122),Z3467⟩⟩,⟨⟨⟨Z154,Z3837,Z154,Z154⟩,(R u85 Z1073 85),(R u37 Z1882 37),Z2841⟩,⟨⟨(R u106 Z495 106),(R Z3943 u20 20),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1235,(R u121 (R u106 Z2096 106) 121),(R u121 Z3029 121)⟩,⟨⟨(R Z666 u69 69),Z4016,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1500,Z2400,Z3299⟩,⟨⟨Z824,Z4092,Z824,Z824⟩,Z1600,Z2643,Z3570⟩⟩,⟨⟨⟨Z262,Z3882,Z262,Z262⟩,Z1129,(R u37 Z1910 37),Z2897⟩,⟨⟨Z522,Z3961,Z522,Z522⟩,Z1299,(R u44 Z2177 44),(R u57 Z3112 57)⟩,⟨⟨Z713,Z4034,Z713,Z713⟩,Z1530,Z2425,Z3321⟩,⟨⟨Z922,(R Z4110 u100 100),Z922,Z922⟩,Z1635,Z2686,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,Z4126,Z927,Z927⟩,Z1647,(R Z2698 u100 100)⟩,⟨⟨Z288,Z3895,Z288,Z288⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2907⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,Z1313,(R Z2219 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z721,Z4040,Z721,Z721⟩,Z1538,(R u112 Z2469 112),Z3328⟩⟩,⟨⟨⟨Z61,Z3749,Z61,Z61⟩,⟨Z981,Z4150,Z981,Z981⟩,Z1724,Z2770⟩,⟨⟨Z400,Z3914,Z400,Z400⟩,Z1190,(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨Z557,Z3984,Z557,Z557⟩,Z1366,Z2329,(R Z3206 u122 122)⟩,⟨⟨Z775,Z4059,Z775,Z775⟩,Z1558,Z2541,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u92 92),(R Z4166 u60 60),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1810,Z2812⟩,⟨⟨Z455,Z3932,Z455,Z455⟩,Z1222,(R u112 Z2046 112),(R u57 Z2955 57)⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,(R u21 Z1461 21),(R u112 Z2370 112),Z3261⟩,⟨⟨(R u112 Z810 112),Z4077,(R u112 Z810 112),(R u112 Z810 112)⟩,Z1586,Z2594,Z3521⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,(R u21 Z1083 21),(R u101 Z1892 101),Z2852⟩,⟨⟨(R u106 Z500 106),Z3948,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u57 Z1251 57),(R u106 Z2152 106),(R u121 Z3040 121)⟩,⟨⟨Z678,(R Z4021 u20 20),Z678,Z678⟩,Z1511,(R u112 Z2411 112),(R u112 Z3304 112)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4097 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1607,Z2648,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z4130 u60 60),Z936,Z936⟩,(R Z1657 u92 92),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z300,Z3899,Z300,Z300⟩,Z1154,(R u101 Z1937 101),(R u57 Z2914 57)⟩,⟨⟨Z542,Z3971,Z542,Z542⟩,(R (R Z1336 u92 92) u122 122),(R u44 Z2232 44),Z3155⟩,⟨⟨Z737,Z4045,Z737,Z737⟩,Z1542,(R u112 Z2476 112),Z3334⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z4154,Z988,Z988⟩,(R u106 Z1756 106),Z2791⟩,⟨⟨Z404,Z3918,Z404,Z404⟩,Z1197,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨Z564,Z3988,Z564,Z564⟩,Z1385,(R (R Z2352 u42 42) u48 48),Z3211⟩,⟨⟨Z780,Z4063,Z780,Z780⟩,Z1562,Z2565,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),(R Z1815 u100 100),Z2823⟩,⟨⟨Z476,Z3936,Z476,Z476⟩,Z1226,Z2053,(R u57 Z3012 57)⟩,⟨⟨Z624,Z4009,Z624,Z624⟩,(R u85 Z1481 85),(R u106 Z2374 106),Z3292⟩,⟨⟨(R u112 Z816 112),Z4083,(R u112 Z816 112),(R u112 Z816 112)⟩,Z1591,Z2618,Z3539⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z2859⟩,⟨⟨(R u106 Z504 106),Z3954,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1274 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z694,(R Z4027 u20 20),Z694,Z694⟩,Z1515,(R u112 Z2415 112),Z3308⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4101,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1627,Z2674,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u20 20),Z4142,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z331,Z3903,Z331,Z331⟩,(R u85 Z1159 85),Z1957,(R u57 Z2918 57)⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2296 37),(R Z3181 u64 64)⟩,⟨⟨Z749,Z4049,Z749,Z749⟩,Z1546,(R u112 (R Z2483 u108 108) 112),Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z4158,Z1027,Z1027⟩,Z1770,Z2795⟩,⟨⟨(R u65 Z434 65),(R Z3922 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z592,Z3992,Z592,Z592⟩,(R Z1391 u92 92),(R u112 Z2359 112),(R Z3235 u64 64)⟩,⟨⟨Z789,(R Z4067 u100 100),Z789,Z789⟩,Z1571,Z2580,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u44 Z1833 44),Z2838⟩,⟨⟨(R u106 Z489 106),Z3940,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1230,(R u57 Z2076 57),(R u121 Z3026 121)⟩,⟨⟨Z647,Z4013,Z647,Z647⟩,(R u85 Z1490 85),Z2395,(R u112 Z3296 112)⟩,⟨⟨(R u112 Z821 112),Z4089,(R u112 Z821 112),(R u112 Z821 112)⟩,Z1597,Z2639,Z3566⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R Z2884 u64 64)⟩,⟨⟨Z515,(R Z3958 u60 60),Z515,Z515⟩,Z1290,(R u44 Z2171 44),Z3105⟩,⟨⟨Z703,(R (R Z4031 u20 20) u60 60),Z703,Z703⟩,Z1520,Z2420,Z3317⟩,⟨⟨(R Z906 u20 20),(R Z4107 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1631 u64 64),Z2680,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3733,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z970,Z4146,Z970,Z970⟩,(R u101 (R u65 Z1698 65) 101),Z2765⟩,⟨⟨Z335,Z3908,Z335,Z335⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,Z1362,(R u101 Z2311 101),Z3193⟩,⟨⟨Z768,(R Z4053 u100 100),Z768,Z768⟩,Z1553,(R u112 (R Z2487 u108 108) 112),Z3427⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R Z1036 u92 92),(R Z4162 u60 60),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1785,Z2803⟩,⟨⟨(R u65 Z443 65),Z3926,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2023,(R u121 Z2944 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3998,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1400,(R u112 (R u106 Z2366 106) 112),Z3246⟩,⟨⟨Z805,Z4073,Z805,Z805⟩,Z1582,(R Z2589 u122 122),Z3488⟩⟩,⟨⟨⟨Z156,Z3840,Z156,Z156⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),Z2842⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,(R u57 Z1239 57),(R u121 (R u106 Z2100 106) 121),(R u121 Z3036 121)⟩,⟨⟨(R Z668 u69 69),(R Z4017 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1501,Z2401,(R u112 Z3300 112)⟩,⟨⟨Z830,Z4093,Z830,Z830⟩,Z1601,Z2644,Z3572⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3883,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u37 Z1911 37),Z2900⟩,⟨⟨Z525,Z3962,Z525,Z525⟩,Z1309,Z2181,(R u57 Z3117 57)⟩,⟨⟨Z714,Z4035,Z714,Z714⟩,Z1532,Z2426,Z3322⟩,⟨⟨Z923,(R (R Z4111 u60 60) u100 100),Z923,Z923⟩,Z1640,Z2688,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z4127,Z929,Z929⟩,Z1648,Z2700⟩,⟨⟨Z291,Z3896,Z291,Z291⟩,(R u21 Z1141 21),(R u101 Z1933 101),Z2909⟩,⟨⟨Z534,Z3967,Z534,Z534⟩,Z1314,(R Z2220 u108 108),(R u121 Z3143 121)⟩,⟨⟨Z723,Z4042,Z723,Z723⟩,Z1539,(R u112 Z2470 112),Z3330⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z4151 u60 60),Z982,Z982⟩,Z1728,Z2771⟩,⟨⟨Z401,(R Z3915 u60 60),Z401,Z401⟩,Z1191,(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z558,Z3985,Z558,Z558⟩,Z1367,Z2339,(R Z3207 u122 122)⟩,⟨⟨Z777,Z4060,Z777,Z777⟩,Z1559,Z2560,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u92 92),Z4167,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1811,Z2813⟩,⟨⟨Z459,Z3933,Z459,Z459⟩,Z1223,Z2047,Z2999⟩,⟨⟨Z619,Z4006,Z619,Z619⟩,(R u21 Z1467 21),(R u112 Z2371 112),Z3262⟩,⟨⟨(R u112 Z812 112),Z4078,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1587,Z2615,Z3522⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,(R u21 Z1086 21),(R u101 Z1894 101),Z2855⟩,⟨⟨(R u106 Z501 106),(R Z3949 u100 100),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1265 121),(R u106 Z2161 106),(R u121 Z3041 121)⟩,⟨⟨Z681,(R (R Z4022 u20 20) u100 100),Z681,Z681⟩,Z1512,(R u112 Z2412 112),Z3305⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4098 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1608,Z2650,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z4131,Z954,Z954⟩,(R Z1658 u92 92),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z305,(R Z3900 u20 20),Z305,Z305⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u57 Z2915 57)⟩,⟨⟨Z543,Z3973,Z543,Z543⟩,(R (R Z1337 u92 92) u122 122),Z2276,Z3158⟩,⟨⟨Z740,Z4046,Z740,Z740⟩,Z1543,(R u112 Z2477 112),Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z4155,Z1018,Z1018⟩,(R u106 Z1758 106),Z2792⟩,⟨⟨Z405,Z3919,Z405,Z405⟩,Z1202,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨Z565,Z3989,Z565,Z565⟩,(R Z1388 u92 92),(R (R Z2355 u42 42) u48 48),(R Z3232 u64 64)⟩,⟨⟨Z782,Z4064,Z782,Z782⟩,Z1563,Z2567,Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),Z1819,Z2824⟩,⟨⟨(R Z481 u42 42),(R Z3937 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1227,(R u112 Z2057 112),(R u57 Z3013 57)⟩,⟨⟨(R Z643 u5 5),Z4010,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1482 85),Z2375,(R u112 Z3293 112)⟩,⟨⟨(R u112 Z818 112),Z4084,(R u112 Z818 112),(R u112 Z818 112)⟩,Z1592,Z2619,Z3545⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3876,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1107 85),(R u101 Z1901 101),Z2863⟩,⟨⟨(R u106 Z505 106),Z3955,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1277 121),(R (R u106 Z2168 106) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z697,(R Z4028 u20 20),Z697,Z697⟩,Z1516,(R u112 Z2416 112),(R u112 Z3309 112)⟩,⟨⟨Z883,Z4102,Z883,Z883⟩,(R Z1628 u64 64),Z2675,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z4143,Z967,Z967⟩,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z332,Z3904,Z332,Z332⟩,(R u85 Z1166 85),Z1958,(R u57 Z2919 57)⟩,⟨⟨Z547,Z3977,Z547,Z547⟩,Z1341,Z2299,(R Z3182 u64 64)⟩,⟨⟨Z756,Z4050,Z756,Z756⟩,Z1547,(R u112 (R Z2484 u108 108) 112),Z3401⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4159,Z1028,Z1028⟩,Z1771,Z2796⟩,⟨⟨(R u65 Z437 65),Z3923,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2009,(R u121 Z2941 121)⟩,⟨⟨Z596,(R Z3993 u100 100),Z596,Z596⟩,(R Z1392 u92 92),(R u106 Z2361 106),(R Z3236 u64 64)⟩,⟨⟨Z791,Z4069,Z791,Z791⟩,Z1572,Z2583,Z3464⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,(R u85 Z1068 85),Z1841,Z2839⟩,⟨⟨Z491,Z3941,Z491,Z491⟩,Z1231,(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨⟨Z648,Z4014,Z648,Z648⟩,(R u85 Z1493 85),Z2398,Z3297⟩,⟨⟨(R u112 Z822 112),Z4090,(R u112 Z822 112),(R u112 Z822 112)⟩,Z1598,Z2641,Z3568⟩⟩,⟨⟨⟨Z258,Z3880,Z258,Z258⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R Z2885 u64 64)⟩,⟨⟨Z518,Z3959,Z518,Z518⟩,Z1293,(R u44 Z2174 44),(R u57 Z3106 57)⟩,⟨⟨Z707,(R Z4032 u20 20),Z707,Z707⟩,Z1527,Z2421,Z3318⟩,⟨⟨Z920,(R Z4108 u100 100),Z920,Z920⟩,(R Z1632 u64 64),Z2682,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z4147,Z971,Z971⟩,(R u101 (R u65 Z1703 65) 101),Z2766⟩,⟨⟨Z344,Z3910,Z344,Z344⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z554,(R Z3981 u20 20),Z554,Z554⟩,Z1363,(R u101 Z2317 101),Z3200⟩,⟨⟨Z771,Z4055,Z771,Z771⟩,Z1554,(R u57 Z2490 57),Z3432⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3791,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u92 92),Z4163,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1787,Z2804⟩,⟨⟨(R u65 Z446 65),Z3927,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1219,Z2030,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4001,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1406,(R u112 (R u106 Z2367 106) 112),Z3258⟩,⟨⟨(R u112 Z807 112),Z4074,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1583,(R Z2591 u122 122),Z3491⟩⟩,⟨⟨⟨Z159,Z3841,Z159,Z159⟩,Z1076,(R u101 Z1889 101),Z2849⟩,⟨⟨Z497,Z3945,Z497,Z497⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨⟨(R Z669 u69 69),(R Z4018 u20 20),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1504,Z2402,Z3301⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4094,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1603,Z2645,Z3574⟩⟩,⟨⟨⟨Z284,Z3884,Z284,Z284⟩,(R u21 Z1131 21),(R u37 Z1913 37),Z2901⟩,⟨⟨Z528,(R Z3963 u20 20),Z528,Z528⟩,Z1310,Z2196,(R u57 Z3118 57)⟩,⟨⟨Z718,Z4036,Z718,Z718⟩,Z1533,Z2427,Z3323⟩,⟨⟨Z924,(R Z4112 u100 100),Z924,Z924⟩,Z1641,Z2691,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z932,Z4128,Z932,Z932⟩,(R Z1654 u92 92),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3897,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),(R u101 Z1934 101),Z2910⟩,⟨⟨Z539,Z3968,Z539,Z539⟩,Z1322,(R Z2221 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z724,Z4043,Z724,Z724⟩,Z1540,(R u112 Z2471 112),Z3331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,Z4152,Z983,Z983⟩,(R Z1734 u42 42),Z2776⟩,⟨⟨Z402,Z3916,Z402,Z402⟩,Z1192,(R u101 Z1988 101),(R u57 Z2929 57)⟩,⟨⟨Z559,Z3986,Z559,Z559⟩,Z1378,Z2349,(R Z3209 u122 122)⟩,⟨⟨Z778,Z4061,Z778,Z778⟩,Z1560,Z2562,Z3447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1813 u100 100),Z2814⟩,⟨⟨Z465,Z3934,Z465,Z465⟩,Z1224,(R u112 Z2051 112),(R u57 Z3010 57)⟩,⟨⟨Z621,Z4007,Z621,Z621⟩,Z1470,(R u106 Z2372 106),Z3263⟩,⟨⟨(R u112 Z813 112),(R Z4079 u100 100),(R u112 Z813 112),(R u112 Z813 112)⟩,Z1588,Z2616,Z3524⟩⟩,⟨⟨⟨Z179,Z3873,Z179,Z179⟩,(R u85 Z1103 85),(R u101 Z1895 101),Z2856⟩,⟨⟨Z502,Z3951,Z502,Z502⟩,(R u121 Z1268 121),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3083⟩,⟨⟨Z684,(R Z4024 u20 20),Z684,Z684⟩,Z1513,(R u112 Z2413 112),(R u112 Z3306 112)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1611,Z2653,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,Z4132,Z956,Z956⟩,Z1659,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3901,Z308,Z308⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R u57 Z2916 57)⟩,⟨⟨Z544,Z3974,Z544,Z544⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2278 37),(R Z3179 u64 64)⟩,⟨⟨Z747,(R Z4047 u60 60),Z747,Z747⟩,Z1544,(R u112 Z2481 112),Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,(R Z4156 u60 60),Z1022,Z1022⟩,(R Z1761 u100 100),Z2793⟩,⟨⟨(R u1 Z408 1),Z3920,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1203 u20 20),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨Z566,Z3990,Z566,Z566⟩,(R Z1389 u92 92),(R u112 (R u106 Z2356 106) 112),(R Z3233 u64 64)⟩,⟨⟨Z783,Z4065,Z783,Z783⟩,Z1566,Z2570,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u44 Z1820 44),Z2832⟩,⟨⟨Z486,Z3938,Z486,Z486⟩,Z1228,(R Z2060 u100 100),(R u57 Z3014 57)⟩,⟨⟨(R Z644 u5 5),(R Z4011 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1487 85),Z2382,Z3294⟩,⟨⟨(R u112 Z819 112),Z4087,(R u112 Z819 112),(R u112 Z819 112)⟩,Z1595,Z2626,Z3563⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3877,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64)⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,Z1282,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z698,(R Z4029 u20 20),Z698,Z698⟩,Z1518,(R u112 Z2417 112),(R u112 Z3310 112)⟩,⟨⟨Z901,(R Z4104 u100 100),Z901,Z901⟩,(R Z1629 u64 64),Z2677,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z968,Z4144,Z968,Z968⟩,(R u37 (R u1 Z1678 1) 37),Z2753⟩,⟨⟨Z333,Z3905,Z333,Z333⟩,(R u85 Z1167 85),(R u37 Z1959 37),(R u57 Z2921 57)⟩,⟨⟨Z548,(R Z3978 u60 60),Z548,Z548⟩,Z1346,(R u101 Z2304 101),Z3183⟩,⟨⟨Z763,Z4051,Z763,Z763⟩,Z1550,(R u112 Z2485 112),Z3408⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z4160,Z1031,Z1031⟩,Z1773,Z2797⟩,⟨⟨(R u65 Z440 65),Z3924,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2011,(R u121 Z2942 121)⟩,⟨⟨(R Z612 u92 92),(R Z3994 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1395,(R u106 Z2362 106),Z3237⟩,⟨⟨Z794,Z4071,Z794,Z794⟩,Z1573,Z2586,Z3465⟩⟩,⟨⟨⟨Z150,Z3835,Z150,Z150⟩,(R u85 Z1069 85),(R u37 Z1875 37),Z2840⟩,⟨⟨(R u106 Z492 106),Z3942,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1232,(R u121 (R u106 Z2093 106) 121),(R u121 Z3028 121)⟩,⟨⟨(R Z665 u69 69),Z4015,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1496,Z2399,(R u112 Z3298 112)⟩,⟨⟨(R u112 Z823 112),Z4091,(R u112 Z823 112),(R u112 Z823 112)⟩,Z1599,Z2642,Z3569⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,(R u85 Z1112 85),(R u37 Z1908 37),Z2888⟩,⟨⟨Z520,Z3960,Z520,Z520⟩,Z1296,(R u44 Z2175 44),(R u57 Z3111 57)⟩,⟨⟨Z709,(R Z4033 u20 20),Z709,Z709⟩,Z1529,Z2424,Z3319⟩,⟨⟨Z921,(R Z4109 u100 100),Z921,Z921⟩,Z1634,Z2684,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,Z4148,Z972,Z972⟩,(R u101 (R u65 Z1704 65) 101),Z2767⟩,⟨⟨(R Z352 u69 69),Z3911,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),Z1983,(R u57 Z2925 57)⟩,⟨⟨Z555,(R Z3982 u20 20),Z555,Z555⟩,Z1364,(R u101 Z2320 101),Z3204⟩,⟨⟨Z772,Z4057,Z772,Z772⟩,Z1556,(R u121 Z2516 121),Z3433⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1038,Z4164,Z1038,Z1038⟩,Z1808,Z2806⟩,⟨⟨(R u65 Z449 65),(R Z3928 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R Z2033 u48 48),(R u57 Z2951 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4002,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1447,(R u112 (R u106 Z2368 106) 112),Z3259⟩,⟨⟨Z808,Z4075,Z808,Z808⟩,Z1584,(R Z2592 u122 122),Z3501⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2850⟩,⟨⟨(R u106 Z498 106),Z3946,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨⟨(R Z670 u69 69),(R Z4019 u20 20),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1507,(R Z2404 u48 48),(R u112 Z3302 112)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4095,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1605,Z2646,Z3575⟩⟩,⟨⟨⟨Z285,Z3885,Z285,Z285⟩,(R u21 Z1132 21),(R u37 Z1915 37),Z2904⟩,⟨⟨Z530,Z3964,Z530,Z530⟩,Z1311,(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z719,Z4037,Z719,Z719⟩,Z1536,Z2434,Z3325⟩,⟨⟨Z925,(R Z4113 u100 100),Z925,Z925⟩,Z1642,(R Z2694 u100 100),Z3658⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
