import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022437905) (lf 12885778496) (lf 18144022437905) (lf 18144022437905)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 483373) (lf 139654889193596) (lf 483373) (lf 483373)) (lf 1679437) (lf 2056427)) (node (node (lf 46732801122309) (lf 3539327) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 1744981) (lf 8523817079)) (node (node (lf 88520954929301) (lf 139648580960286) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026781) (lf 136903762026649) (lf 9408965512754617893054))) (node (node (node (lf 78582687194285503361908741) (lf 3424565) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677910169) (lf 16913031292) (lf 106113677910169) (lf 106113677910169)) (lf 1630279) (lf 6510321753)) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 15906611405) (lf 17114718415)) (node (node (lf 117110136348821) (lf 139647641436176) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025196665124454420) (lf 990910679573102740) (lf 17114783927)) (node (node (lf 10404369013426501156891) (lf 17046683683) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738356211743) (lf 14967087323) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3277119) (lf 4764852231) (lf 4764852231)) (node (lf 10773132750418740527108) (lf 138552693194836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 127008023044231) (lf 1062975421309026468)) (node (node (lf 82209907429036952849055752) (lf 3506535) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702695) (lf 13893165199) (lf 958515)) (node (node (lf 47832446984211) (lf 136349643374616) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407757334) (lf 9076770979996205891734) (lf 16980598971)) (node (node (lf 85837127537679366701088780) (lf 17047027838) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 140200686117023) (lf 53332555702301) (lf 3326221))) (node (node (node (lf 40133315338247) (lf 3539273) (lf 40133315338247) (lf 40133315338247)) (node (lf 10846928735012479320070) (lf 15772450916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13490495625) (lf 1876169)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 14027432081) (lf 2056371)) (node (node (lf 118208171532435) (lf 136349911810076) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 53332287332377) (lf 8523833455)) (node (node (lf 86441664369572614550798358) (lf 116560447045686) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115624206496) (lf 1826911) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 55531042086981) (lf 122609976598687)) (node (node (lf 24740957888517) (lf 3473751) (lf 24740957888517) (lf 24740957888517)) (lf 1532077) (lf 6241755205) (lf 13429788191944845393964)) (node (node (lf 117108257235091) (lf 3342721) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 102762974726248130400632852) (lf 8523800679)) (node (node (lf 88520954912905) (lf 12885426211) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977629) (lf 1117012018962432152) (lf 8523817025))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893777) (lf 117661166649416) (lf 106113677893777) (lf 106113677893777)) (lf 47833655336967) (lf 106993846205060452603936802)) (node (node (lf 113809185431687) (lf 3539297) (lf 113809185431687) (lf 113809185431687)) (lf 1062946280693858444) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 11275534360) (lf 1237015) (lf 1237015)) (lf 12148162708) (lf 103367511432038939215151174) (lf 9372063017957162926262)) (node (node (lf 120407060603027) (lf 1376323) (lf 120407060603027) (lf 120407060603027)) (lf 34638307647519) (lf 9224371956933029675162) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 3522881) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 99517145063557) (lf 15772336214) (lf 99517145063557) (lf 99517145063557)) (lf 1646665) (lf 13208400242012121219110)) (node (node (lf 7674638256168252850312) (lf 3211631) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 47832446984199) (lf 10469269532) (lf 47832446984199) (lf 47832446984199)) (lf 855784546461073558) (lf 53332287348821) (lf 2072701)) (node (node (lf 121506840682645) (lf 109963242962996) (lf 121506840682645) (lf 121506840682645)) (lf 105015642808479) (lf 68725718556701) (lf 3522833))) (node (node (node (lf 40133852209157) (lf 3260747) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005338443943) (lf 15435915366) (lf 127005338443943) (lf 127005338443943)) (lf 745551) (lf 2040009)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 6107603027) (lf 1126035161941164210)) (node (node (lf 118209782210711) (lf 11275583518) (lf 118209782210711) (lf 118209782210711)) (lf 11511056563710617616408) (lf 66526963769417) (lf 69826438225983)) (node (node (lf 122606352326807) (lf 126456051843126) (lf 122606352326807) (lf 122606352326807)) (lf 106115624206496) (lf 53332690001999) (lf 3440925)))) (node (node (node (node (lf 1089541) (lf 3440943) (lf 1089541) (lf 1089541)) (node (lf 53328528777233) (lf 786499) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 1144036915530088606)) (node (node (lf 112710479126669) (lf 3178845) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 7315496973) (lf 16980484269)) (node (node (lf 86321931657349) (lf 98965710602256) (lf 86321931657349) (lf 86321931657349)) (lf 29140480991253) (lf 119311307530389) (lf 7986798647)) (node (node (lf 972865490711134356) (lf 14227767331) (lf 972865490711134356) (lf 972865490711134356)) (lf 33538661785629) (lf 8255152219) (lf 8389402689))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 864779649745649808) (lf 136352864600136) (lf 864779649745649808) (lf 864779649745649808)) (lf 98530627489893313900199942) (lf 13134604257418382426180)) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719375) (lf 6375989319) (lf 1958065)) (node (node (lf 17044108140551) (lf 13087473688) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 103367511432038939215052822) (lf 2056315)) (node (node (lf 981886983818403986) (lf 14362673238) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405495) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 15301640288) (lf 125906229502117) (lf 125906229502117)) (lf 44535120453641) (lf 1892581)) (node (node (lf 5570224147) (lf 3342703) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715618958) (lf 53331750395977) (lf 811059)) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220062870) (lf 53332287348809) (lf 114852565098911132447113276)) (node (node (lf 990878240020267148) (lf 125356405981236) (lf 990878240020267148) (lf 990878240020267148)) (lf 7084410014100092207262) (lf 121510733455517) (lf 3277079))) (node (node (node (lf 92918464454791) (lf 3342673) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875364007) (lf 16643981419) (lf 127005875364007) (lf 127005875364007)) (lf 1794253) (lf 1117019166727536808)) (node (node (lf 29139004497941) (lf 3309947) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 102157552558725185994768402) (lf 8121131061)) (node (node (lf 7896026205551422750854) (lf 13087522846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228341787) (lf 119311441764553) (lf 140204578693311)) (node (node (lf 8191210140627843104918) (lf 12885450816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 680003) (lf 53332689936415) (lf 3440927)))) (node (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 1925187) (lf 88521357631641) (lf 88521357631641)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 918828892453732493) (lf 3211615) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315234853) (lf 15906513101) (lf 69826438291503)) (node (node (lf 117108257235077) (lf 125353990062096) (lf 117108257235077) (lf 117108257235077)) (lf 93089501971846011145191444) (lf 990910679573217476) (lf 16712130775)) (node (node (lf 1269787) (lf 15435874339) (lf 1269787) (lf 1269787)) (lf 95509714830349899919622172) (lf 6376087579) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (node (lf 811043) (lf 125358553464916) (lf 811043) (lf 811043)) (lf 118210990497927) (lf 15906676933)) (node (node (lf 44531361898505) (lf 3359079) (lf 44531361898505) (lf 44531361898505)) (lf 7449468967) (lf 14966989007) (lf 130857723101360)) (node (node (lf 47830433718279) (lf 10201333784) (lf 47830433718279) (lf 47830433718279)) (lf 93694038668630720082395158) (lf 122609976533143) (lf 8523833403)) (node (node (lf 51129237069845) (lf 1376363) (lf 51129237069845) (lf 51129237069845)) (lf 106115691372703) (lf 53332555767885) (lf 3227913))) (node (node (node (lf 13355901063) (lf 3408201) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682631049348) (lf 16643981408) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99135164195684672269221896) (lf 1892521)) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 12396576851988690042896) (lf 2023635)) (node (node (lf 100615582834823) (lf 10469769244) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136309) (lf 48934106505241) (lf 16980590812)) (node (node (lf 34636696870935) (lf 139650057355316) (lf 34636696870935) (lf 34636696870935)) (lf 35738356260897) (lf 139103053717661) (lf 3473689))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766245) (lf 17046683755) (lf 11342766245) (lf 11342766245)) (lf 1925327) (lf 1007723)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 14698602707) (lf 7852564565)) (node (node (lf 84628054252200188107210772) (lf 125354929586206) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16845889723) (lf 119311441666201) (lf 1148555360443678910)) (node (node (lf 18144022470681) (lf 117660629778496) (lf 18144022470681) (lf 18144022470681)) (lf 1728707) (lf 69825364418639) (lf 3195173))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 15772155968) (lf 35736342749209) (lf 35736342749209)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (lf 876603) (lf 5436448837) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 3178881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550840499) (lf 51132995510293) (lf 8121147495)) (node (node (lf 119307280507029) (lf 1376291) (lf 119307280507029) (lf 119307280507029)) (lf 33539064504349) (lf 136903761928345) (lf 8523849849))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910161) (lf 17046683715) (lf 106113677910161) (lf 106113677910161)) (lf 47834058006599) (lf 6510321697)) (node (node (lf 9961593105863934074886) (lf 3440993) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 14832738445) (lf 17114718383)) (node (node (lf 117110136283269) (lf 85772107743256) (lf 117110136283269) (lf 117110136283269)) (lf 93091568025198314593222676) (lf 1761367) (lf 16577781975)) (node (node (lf 10404369013426501148690) (lf 12080971828) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956087) (lf 14832853147) (lf 3260675))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 139652204838996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486466157489772093634) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 3539303) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 16040845519) (lf 974947)) (node (node (lf 30238650327047) (lf 138548666662936) (lf 30238650327047) (lf 30238650327047)) (lf 93696104730988573316399126) (lf 9076798002144061472918) (lf 17114816731)) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911309471) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 40133852209159) (lf 3162443) (lf 40133852209159) (lf 40133852209159)) (node (lf 10847144907794593103878) (lf 136354743648356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7969930299079227113608) (lf 1876137)) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 941365585509941392) (lf 1859795)) (node (node (lf 118209782145171) (lf 138548935098396) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 66526426865737) (lf 8523833439)) (node (node (lf 86441664369572614550798350) (lf 117659958689846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12953567408) (lf 53332690034775) (lf 3326235)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 13423370312) (lf 18143888220177) (lf 18143888220177)) (lf 46734412128261) (lf 140202699579551)) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 7315497029) (lf 16980484325)) (node (node (lf 99516339626131) (lf 85771570872336) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 102762974708232082422267924) (lf 8523800663)) (node (node (lf 119307817394325) (lf 548899) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311925) (lf 1117012018828214424) (lf 8523620417))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 106113677861009) (lf 13422559304) (lf 106113677861009) (lf 106113677861009)) (lf 56629748359175) (lf 1053968771944571074)) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (lf 1433647) (lf 6376005711) (lf 1958125)) (node (node (lf 17044108140563) (lf 98966247473176) (lf 17044108140563) (lf 17044108140563)) (lf 99517749035156) (lf 103366625961301253300994070) (lf 2039929)) (node (node (lf 837756402579759250) (lf 1597608) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216672815) (lf 1810525) (lf 3375365))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 136353804124246) (lf 125906229469349) (lf 125906229469349)) (lf 44535120453701) (lf 13208400238163494748198)) (node (node (lf 7674638256168252833928) (lf 3244399) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 1712209) (lf 1007699)) (node (node (lf 84023517546408279781031942) (lf 11275567132) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1107989974220161190) (lf 48934106603593) (lf 8389615725)) (node (node (lf 121506840682637) (lf 116560312827956) (lf 121506840682637) (lf 121506840682637)) (lf 140200551833775) (lf 68725718491165) (lf 3490067))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 136354877866086) (lf 100616656707719) (lf 100616656707719)) (lf 12175328519692063703106) (lf 2039977)) (node (node (lf 29139004465171) (lf 3195259) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 5704933395) (lf 8389599349)) (node (node (lf 118209782145159) (lf 98966650126366) (lf 118209782145159) (lf 118209782145159)) (lf 1531963) (lf 53332287234073) (lf 115457101795695841518534718)) (node (node (lf 105014031999119) (lf 136351656640566) (lf 105014031999119) (lf 105014031999119)) (lf 12953452704) (lf 69825498701911) (lf 3490077)))) (node (node (node (node (lf 872488965) (lf 3457327) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 1597536) (lf 53330676293661) (lf 53330676293661)) (lf 112713432342661) (lf 1144036915530023070)) (node (node (lf 112711552868493) (lf 3244381) (lf 112711552868493) (lf 112711552868493)) (lf 3288702989) (lf 100344827939109294114897932) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 100065222246416) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 121510599237781) (lf 7986667575)) (node (node (lf 972861642219094152) (lf 14362001443) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570810925) (lf 6241869851) (lf 8120967233))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (lf 98531217785703672605851654) (lf 13134604257418382426148)) (node (node (lf 927837191354318991) (lf 3457381) (lf 927837191354318991) (lf 927837191354318991)) (lf 7449485359) (lf 7449862223) (lf 16040730801)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 31339772698647) (lf 122610110882003) (lf 8523849851)) (node (node (lf 981886983952621714) (lf 1376352) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405471) (lf 68725718605909) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 15435874400) (lf 125905692565637) (lf 125905692565637)) (lf 48933166964745) (lf 15504023721)) (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (lf 35737416622097) (lf 44535388905489) (lf 679987)) (node (node (lf 87421443301511) (lf 13087506460) (lf 87421443301511) (lf 87421443301511)) (lf 9076653868811560468630) (lf 66526963769431) (lf 139105067180253)) (node (node (lf 990879889489035404) (lf 126455917625396) (lf 990879889489035404) (lf 990879889489035404)) (lf 9371810785588751483038) (lf 139103053766813) (lf 3375385))) (node (node (node (lf 92919001325703) (lf 3277139) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035927981531660455) (lf 16644923512) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1925325) (lf 893035)) (node (node (lf 46731190542357) (lf 3342715) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 14430150867) (lf 8389566565)) (node (node (lf 1253401) (lf 109961766567966) (lf 1253401) (lf 1253401)) (lf 8254873627) (lf 136903762043093) (lf 140204310257855)) (node (node (lf 8191210140627843072142) (lf 13087801408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 811075) (lf 69825498701855) (lf 3490079)))) (node (node (node (node (lf 2483134469) (lf 3277107) (lf 2483134469) (lf 2483134469)) (node (lf 88521357631633) (lf 16643981379) (lf 88521357631633) (lf 88521357631633)) (lf 117111747289221) (lf 6510338137)) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 14832738501) (lf 69826438094895)) (node (node (lf 117110136316053) (lf 126453501706256) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025198314593337380) (lf 990910679573217428) (lf 16712130743)) (node (node (lf 17044376608787) (lf 1925155) (lf 17044376608787) (lf 17044376608787)) (lf 1564735) (lf 6107586587) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3277117) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 15906676901)) (node (node (lf 44531361882121) (lf 3408231) (lf 44531361882121) (lf 44531361882121)) (lf 4228243471) (lf 16040730831) (lf 974965)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855654) (lf 9076798002144061571270) (lf 114248139091603012690067514)) (node (node (lf 51131384569883) (lf 1925288) (lf 51131384569883) (lf 51131384569883)) (lf 140200686117047) (lf 68725987057749) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 16912449632) (lf 1368103) (lf 1368103)) (lf 12101460469257547055112) (lf 16711999689)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 14027448521) (lf 2023603)) (node (node (lf 118207768879239) (lf 125354795368476) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 66526426882073) (lf 139105000063196)) (node (node (lf 52228882915351) (lf 105565330604086) (lf 52228882915351) (lf 52228882915351)) (lf 4362592317) (lf 139103053652125) (lf 3490073))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653543) (lf 17047576702) (lf 11879653543) (lf 11879653543)) (lf 1794243) (lf 1941739)) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 14430134419) (lf 7852564533)) (node (node (lf 84628054252196339615170568) (lf 126454441230366) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16845856923) (lf 136903762043033) (lf 1148555360443547838)) (node (node (lf 18144022470673) (lf 12885688384) (lf 18144022470673) (lf 18144022470673)) (lf 1859779) (lf 52232641437727) (lf 3227941))))) (node (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 136352327729216) (lf 53328528793625) (lf 53328528793625)) (lf 46734143692805) (lf 140202699612319)) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 6241787981) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 3211649) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 102762974726248130400632900) (lf 8121147479)) (node (node (lf 88520954929289) (lf 12080021539) (lf 88520954929289) (lf 88520954929289)) (lf 68723570860085) (lf 1117012018962530504) (lf 8523849825))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 17047249022) (lf 88521223381137) (lf 88521223381137)) (lf 56630151028807) (lf 106389051217826615441096736)) (node (node (lf 9961593105864873598982) (lf 3490145) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218149) (lf 15906480269) (lf 16040714415)) (node (node (lf 6641530511650192507012) (lf 86871619387416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517816152213) (lf 52232641470487) (lf 16577781943)) (node (node (lf 87421711769747) (lf 12215189558) (lf 87421711769747) (lf 87421711769747)) (lf 34638576148511) (lf 16846151899) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (node (lf 99517413531813) (lf 14362083414) (lf 99517413531813) (lf 99517413531813)) (lf 7896134315035445444742) (lf 56631493189671)) (node (node (lf 7674638247921714299016) (lf 3178861) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 14966972559) (lf 974931)) (node (node (lf 47830836371463) (lf 139648178307096) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 9076798001593970114710) (lf 17114816699)) (node (node (lf 85837127663781805736230924) (lf 105565196386356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866551) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059377319) (lf 138553766936676) (lf 100617059377319) (lf 100617059377319)) (lf 647245) (lf 16711983273)) (node (node (lf 15944596496403) (lf 3506553) (lf 15944596496403) (lf 15944596496403)) (lf 11879686313) (lf 1728595) (lf 1859763)) (node (node (lf 100615985488007) (lf 139648446742556) (lf 100615985488007) (lf 100615985488007)) (lf 66524279119897) (lf 48933972287513) (lf 8523735135)) (node (node (lf 86441664369572614550765582) (lf 12214599734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12953567392) (lf 69825498701915) (lf 3375389)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 14228676692) (lf 35736342732825) (lf 35736342732825)) (lf 55531042021381) (lf 140202699514015)) (node (node (lf 86321394720901) (lf 3539287) (lf 86321394720901) (lf 86321394720901)) (lf 128655344124076) (lf 5167947789) (lf 15906676909)) (node (node (lf 117108525670547) (lf 86871082516496) (lf 117108525670547) (lf 117108525670547)) (lf 837769598330101906) (lf 102762974726246480931749908) (lf 8523800631)) (node (node (lf 119307817394313) (lf 1597475) (lf 119307817394313) (lf 119307817394313)) (lf 35738221912093) (lf 1794139) (lf 8389599329))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 725166411895472272) (lf 126457259802696) (lf 725166411895472272) (lf 725166411895472272)) (lf 56630687948871) (lf 1876069)) (node (node (lf 113811198713999) (lf 3375461) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 7449747535) (lf 16040960177)) (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 103367511432038939215151126) (lf 13872496543863466033208)) (node (node (lf 981871590655615122) (lf 13423149128) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672799) (lf 53332555817045) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 125905424130181) (lf 138552827412566) (lf 125905424130181) (lf 125905424130181)) (lf 48933166964805) (lf 13208400242012120989734)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 53331750412361) (lf 1007667)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161174) (lf 66526426882133) (lf 8389501021)) (node (node (lf 720662262378037388) (lf 117659824472116) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200551833759) (lf 105181121531399715726917660) (lf 3522835))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875314855) (lf 138553901154406) (lf 127005875314855) (lf 127005875314855)) (lf 1695949) (lf 1646761)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 6107619411) (lf 8121131109)) (node (node (lf 6715326495144419672198) (lf 100066161770526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228358203) (lf 66526963769369) (lf 140204578824415)) (node (node (lf 122608365592719) (lf 138550679928886) (lf 122608365592719) (lf 122608365592719)) (lf 565315) (lf 53332690001951) (lf 3522845)))) (node (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 53328528744465) (lf 15302418532) (lf 53328528744465) (lf 53328528744465)) (lf 125908377215173) (lf 1144036915261587614)) (node (node (lf 95118293049477) (lf 3277149) (lf 95118293049477) (lf 95118293049477)) (lf 7315267629) (lf 14027432133) (lf 1957999)) (node (node (lf 117108525703317) (lf 105562780467216) (lf 117108525703317) (lf 117108525703317)) (lf 31339638464533) (lf 119311307415701) (lf 17114800375)) (node (node (lf 972865490711134344) (lf 786467) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723570810909) (lf 6376087635) (lf 1729451534465302592))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319523) (lf 139651399532616) (lf 319523) (lf 319523)) (lf 118211393167559) (lf 13134604253569890156580)) (node (node (lf 927837191354310790) (lf 3506533) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 7449731087) (lf 1941713)) (node (node (lf 47830836387863) (lf 116558433779736) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 122610110881943) (lf 8389615707)) (node (node (lf 1286173) (lf 15302197348) (lf 1286173) (lf 1286173)) (lf 140200686117051) (lf 51133398294557) (lf 3522823))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 876640) (lf 125906229436549) (lf 125906229436549)) (lf 44535120437257) (lf 2040039)) (node (node (lf 82814444134824463330082835) (lf 3359091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1369129474381430828) (lf 53331750395921) (lf 111830139851395718072385586)) (node (node (lf 100615985504407) (lf 109961632350236) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 53332287348761) (lf 139105000063196)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 9371806279240076607646) (lf 139103053717709) (lf 3408153))) (node (node (node (lf 84122371432581) (lf 3342675) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583082487942) (lf 16912449643) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1695939) (lf 909419)) (node (node (lf 29138736029701) (lf 3391869) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 14698586323) (lf 8389566549)) (node (node (lf 31337759285257) (lf 117658348077086) (lf 31337759285257) (lf 31337759285257)) (lf 94905178124558541550665754) (lf 119311441764505) (lf 140203773386943)) (node (node (lf 8191210140077751713934) (lf 109964048269376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1614019) (lf 69825364451415) (lf 3522847)))) (node (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 16644595832) (lf 106113677910173) (lf 106113677910173)) (lf 125908377182341) (lf 6510338129)) (node (node (lf 17043571204103) (lf 3342687) (lf 17043571204103) (lf 17043571204103)) (lf 7315234829) (lf 15906480325) (lf 13503584176538449985582)) (node (node (lf 99516339626117) (lf 136349106503696) (lf 99516339626117) (lf 99516339626117)) (lf 93091568025198314593337364) (lf 972894631594852500) (lf 17114783975)) (node (node (lf 32437673631771) (lf 16643981347) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244535) (lf 8255135771) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3162431) (lf 2617319431) (lf 2617319431)) (node (lf 55528894341157) (lf 15772319828) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151111) (lf 15369543845)) (node (node (lf 82209907356971112272592904) (lf 3424615) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449600047) (lf 14966972615) (lf 958563)) (node (node (lf 30238650327059) (lf 126454038577176) (lf 30238650327059) (lf 30238650327059)) (lf 93696104730989123407855638) (lf 8191327264458147414166) (lf 17114833147)) (node (node (lf 51131384602653) (lf 16644374648) (lf 51131384602653) (lf 51131384602653)) (lf 106115691307167) (lf 53332555767837) (lf 3178765))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 17046683744) (lf 56628540203047) (lf 56628540203047)) (lf 12101460473106039095304) (lf 15503794345)) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 14027448465) (lf 2056419)) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 53332287332425) (lf 16980476124)) (node (node (lf 52231030431767) (lf 13087719478) (lf 52231030431767) (lf 52231030431767)) (lf 96716463925156082222497824) (lf 995415378645057692) (lf 3522841))) (node (node (node (lf 92919001391241) (lf 3473749) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 138555109113976) (lf 11342749833) (lf 11342749833)) (lf 1925339) (lf 1958123)) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (lf 3691405331) (lf 14698569875) (lf 7852433461)) (node (node (lf 84628054252200188107210760) (lf 136350046027806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1126004372998078618) (lf 136903762026697) (lf 1148555359906676926)) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (lf 1613893) (lf 69825364418591) (lf 3309861))))) (node (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 53328528793617) (lf 138551351017536) (lf 53328528793617) (lf 53328528793617)) (lf 55530236715013) (lf 140202699579599)) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 5436448781) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 3309953) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 102762089264516544363790356) (lf 8121147447)) (node (node (lf 119307817394327) (lf 12214255651) (lf 119307817394327) (lf 119307817394327)) (lf 35738221977645) (lf 977398781112287384) (lf 8523817057))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 116561655005256) (lf 106113677893785) (lf 106113677893785)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 1695823) (lf 140203773452463)) (node (node (lf 7822122132367603810436) (lf 10200834072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148162724) (lf 52232641372183) (lf 16577650871)) (node (node (lf 102815008792731) (lf 12886278208) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 16846119067) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (node (lf 95119098552453) (lf 126458199326806) (lf 95119098552453) (lf 95119098552453)) (lf 8486430125394151096454) (lf 13208400242012121219142)) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 16040714383) (lf 974899)) (node (node (lf 47832447049751) (lf 86871887822876) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 1777753) (lf 16846119099)) (node (node (lf 121506840682651) (lf 13087703092) (lf 121506840682651) (lf 121506840682651)) (lf 140200551866527) (lf 51132995575837) (lf 3457297))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 40133315338245) (lf 40133315338245)) (node (lf 96218610196615) (lf 139653278580836) (lf 96218610196615) (lf 96218610196615)) (lf 745549) (lf 15369576617)) (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 5839167571) (lf 1728691)) (node (node (lf 118208171532423) (lf 10603487262) (lf 118208171532423) (lf 118208171532423)) (lf 66524816023577) (lf 66526426865689) (lf 8523604031)) (node (node (lf 88521357615255) (lf 125356540198966) (lf 88521357615255) (lf 88521357615255)) (lf 106115624206496) (lf 53332690034719) (lf 3391773)))) (node (node (node (node (lf 106662426886276) (lf 3326251) (lf 106662426886276) (lf 106662426886276)) (node (lf 53328528777241) (lf 14362894422) (lf 53328528777241) (lf 53328528777241)) (lf 97926681079912863791333380) (lf 1004422578034032798)) (node (node (lf 95118293082253) (lf 3391835) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 7315628109) (lf 16980484301)) (node (node (lf 117110136283283) (lf 11275468816) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 102762974726248130400518164) (lf 7986798679)) (node (node (lf 720660063086346376) (lf 13422362659) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311901) (lf 6376104027) (lf 8389599297))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (node (lf 864779649745649816) (lf 13422649416) (lf 864779649745649816) (lf 864779649745649816)) (lf 56630687883271) (lf 55531981545509)) (node (node (lf 113811198828687) (lf 3391845) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 5436465167) (lf 1958097)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 12148048020) (lf 103367511405016791359471638) (lf 16712122584)) (node (node (lf 981886983952629915) (lf 14228455508) (lf 981886983952629915) (lf 981886983952629915)) (lf 96114251527134608856825886) (lf 68725987057755) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 139652339056726) (lf 99517413499013) (lf 99517413499013)) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 16040452239) (lf 53331750412305) (lf 811091)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 48934106603545) (lf 8389500989)) (node (node (lf 990879889489084564) (lf 12080382004) (lf 990879889489084564) (lf 990879889489084564)) (lf 140200551768223) (lf 139103053766869) (lf 3178773))) (node (node (node (lf 84122371432583) (lf 3391821) (lf 84122371432583) (lf 84122371432583)) (node (lf 127004935774343) (lf 139653412798566) (lf 127004935774343) (lf 127004935774343)) (lf 1679555) (lf 16711753897)) (node (node (lf 15944596496389) (lf 3277179) (lf 15944596496389) (lf 15944596496389)) (lf 11879653521) (lf 5839151123) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 105563719991326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8254890043) (lf 66526426767385) (lf 140204578824383)) (node (node (lf 7010483411371519295630) (lf 139650191573046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 581699) (lf 69825498701903) (lf 3408159)))) (node (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 876611) (lf 53330676293657) (lf 53330676293657)) (lf 117111478853765) (lf 6510338141)) (node (node (lf 918828891648401540) (lf 3342685) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094009381) (lf 14832771277) (lf 69826438291535)) (node (node (lf 99516071190661) (lf 9664462864) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 121510330671253) (lf 16712130791)) (node (node (lf 972865490711117960) (lf 15301640227) (lf 972865490711117960) (lf 972865490711117960)) (lf 95507501207548606221221916) (lf 8255168603) (lf 1729451534465105984))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 14227865684) (lf 417827) (lf 417827)) (lf 127008023060679) (lf 13134604257418382180388)) (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (lf 3154436111) (lf 14027448519) (lf 1941681)) (node (node (lf 30238247673863) (lf 117657945423896) (lf 30238247673863) (lf 30238247673863)) (lf 34638307581975) (lf 135804653068487) (lf 8523833435)) (node (node (lf 33537051025429) (lf 15436415078) (lf 33537051025429) (lf 33537051025429)) (lf 106115691372719) (lf 68725718605853) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3375433) (lf 11208417415) (lf 11208417415)) (node (lf 1026915284316102788) (lf 1925216) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12101460473106039095364) (lf 1892553)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 1369121227842879504) (lf 53331750363153) (lf 2056439)) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (lf 31339772813337) (lf 66526426882121) (lf 16980590828)) (node (node (lf 52231030448159) (lf 138550545711156) (lf 52231030448159) (lf 52231030448159)) (lf 1581121) (lf 121510330736797) (lf 3424537))) (node (node (node (lf 92918464454789) (lf 3375445) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981531652230) (lf 16913358972) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1794255) (lf 876643)) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 14295916691) (lf 8389566517)) (node (node (lf 84628054144109948558278664) (lf 10603986974) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819325107) (lf 136903762043081) (lf 1148555360443678942)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 52232909938719) (lf 3178789)))) (node (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 88521357598865) (lf 16912449603) (lf 88521357598865) (lf 88521357598865)) (lf 8412634141899923931268) (lf 6510338081)) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (lf 11879686309) (lf 13758931085) (lf 17114718439)) (node (node (lf 117108525670533) (lf 138548129792016) (lf 117108525670533) (lf 117108525670533)) (lf 93091568007182266614972436) (lf 990909030104334484) (lf 17114783959)) (node (node (lf 50029859676187) (lf 16912449571) (lf 50029859676187) (lf 50029859676187)) (lf 35738356211759) (lf 104576584825608357357961242) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3211583) (lf 4764803079) (lf 4764803079)) (node (lf 55528894275589) (lf 136353669906516) (lf 55528894275589) (lf 55528894275589)) (lf 127007486173319) (lf 130307497435301)) (node (node (lf 82209907429036952849072136) (lf 3457383) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91277957943850287122137102) (lf 16040714439) (lf 958547)) (node (node (lf 47830836371475) (lf 15771828248) (lf 47830836371475) (lf 47830836371475)) (lf 93696104703966975552176150) (lf 9076798002144061571222) (lf 16980599003)) (node (node (lf 85835946946058649289785356) (lf 16912810108) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200686117039) (lf 68725987057741) (lf 3244301))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 56628540137479) (lf 15301697636) (lf 56628540137479) (lf 56628540137479)) (lf 12101460473106039078920) (lf 2040037)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 14027432137) (lf 2056403)) (node (node (lf 100615985488019) (lf 10469859356) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 66526963769429) (lf 2089087)) (node (node (lf 52231030431759) (lf 109963377180726) (lf 52231030431759) (lf 52231030431759)) (lf 106115691323553) (lf 1135028616763637916) (lf 3244315))) (node (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 792726454291169416) (lf 139654620758136) (lf 792726454291169416) (lf 792726454291169416)) (lf 1053962173398220994) (lf 1925347)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 8043744303020015894674) (lf 2023543)) (node (node (lf 84628054252200188107194376) (lf 138549069316126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026805) (lf 119311307448473) (lf 1148553160883421374)) (node (node (lf 53328528793629) (lf 126456722931776) (lf 53328528793629) (lf 53328528793629)) (lf 46734412161093) (lf 105785658228184424664121374) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x269239dc6790e75 0x157c5134a8386ba 0x15442944a858ad2 0x17a42944a87884e) (w 0x17644b04a89885a 0xd2436d83509517 0xd46180834c8693 0x474546c249065d)) (q (w 0x2a46273852c951f 0xa32549c2a30399 0x22ba54ac3b5077e 0x1b142954a9791ee) (w 0x1ecc441852b8a62 0x2a660be85318fa6 0x14aa24fc49f012d 0xc7254dc5ed0aaa))) (q (q (w 0x2a7617a86fd01f2 0x2a7e38f86070a75 0x215c550c8fd1105 0x2a9647e88289547) (w 0xbd40bc833d0fa6 0x23d2554c0f9154f 0x1fdc12148f591ee 0x2aae00087990f36)) (q (w 0x5e2167c2cf0161 0x312556c13b0a9e 0x2a623f809b0152 0x2abe36c86df0eed) (w 0x146c3458031083d 0x13d439f87550a32 0x2ace55087d29563 0x1b4c2964ab58a5a)))) (q (q (q (w 0x1b7c28d4ab78d8e 0xbd419e4ab98eaa 0x1d5255ec1471577 0x152c2844abf8e7a) (w 0x1c7c29f4ac189ce 0x23ea562c1571587 0x51c29748fb91fa 0x14f436c8542958f)) (q (w 0x150e078831c8a7b 0x1b4c35f83610712 0x2a6e09a8a9a9593 0x2b2e1d983bd0519) (w 0x191a566c2210329 0x160c5134acf8c4e 0x15fc51f4a278b02 0x24d2513ca271462))) (q (q (w 0x289c4a089330afa 0x1f9e47b87e68afb 0x21da49ac73d0eb1 0x1fa2568c88311fa) (w 0x2afa569c82111c2 0x8844bb4ad58d16 0x2b661e081ee95af 0x142a56dc8fd113d)) (q (w 0x15342948add95a2 0x1b5256fc4e70dde 0xa3246ac7b311aa 0x23844104ae1879e) (w 0x28ac2bc8a449043 0x26cc3378a5895c7 0x1dea573ca2b15cb 0x234c4444ae98782))))) (q (q (q (q (w 0x2a9440e4aeb917e 0xeec34f877895db 0x25fc4c087250e7a 0xd22577c96d12f6) (w 0x1b3c31a4af1879a 0x1c841e6834c95e7 0x2bde47b887895eb 0x18942838af99142)) (q (w 0x27f257dc4e70a92 0x2bf64d389f50cce 0x2bfe4fa857f13ed 0xc7a56dcadb1105) (w 0x2b4c1904b0186b2 0x229c4524b03838a 0x16741b981a2914b 0x2c16393834c8b3b))) (q (q (w 0x2c1e5048af513b5 0x21ea21bc4370a81 0x2c263f4887b91c2 0x2b62585c1c50a1a) (w 0x2be43124ad98442 0x1bbc2af850f15f3 0x2c3e2088518961b 0x14f2588c73d0ead)) (q (w 0x15fc4f04b138872 0x1c1456f49e193be 0x2c56113894695bf 0x1892422caa51089) (w 0xca258bc5990b26 0xb841464b198db6 0xaec15b833a9637 0x2c7e2088520963b)))) (q (q (q (w 0x2c02590c2ed07d5 0x1b0418c4b0185ea 0x46c4d143198646 0x46c51f4323935e) (w 0x1a2c3ae4b2393aa 0x2c9e3708756964b 0x290a3d7c7af0fd5 0x21aa3f5c9d90236)) (q (w 0xa14235880d1136 0x2cae38c872e9653 0x1cba596c26b069d 0xc141944b2f8e36) (w 0xf8a599c10f1663 0x10e40074b3585da 0x2ce6122832e966f 0x141e28386bf0a1d))) (q (q (w 0x884287c3c107d1 0xa143d4880e9677 0x89c08989c4901f 0x207c47b88de967b) (w 0x2d06279851a967f 0x2cf44b1893512c9 0x2d0e390834c967b 0xf8a5a2c26b0691)) (q (w 0xa325a3c245152a 0x1c2c53f4b498d22 0x2d363a0828c9697 0x146a562c60b1589) (w 0xa7c1464b4f8bb2 0x2d4e47b881e96a3 0x1d7250eca1d001d 0x2d5e2ed8b558d1e)))))) (q (q (q (q (q (w 0x21fc5acc8a71049 0xd54285831f16b7 0x292a5aec6fd05ea 0x28a25afc5790b06) (w 0x2d7e5af8a310af6 0x2d8645988d310f9 0xd225b1c6350a16 0xf141464b6584ca)) (q (w 0x21fe453887e878b 0x27ea59bc3f7166d 0x8644bb4b67844e 0x2dae341875c96d3) (w 0xa325b6caf711bd 0x2dbe1de83b30542 0x22b445cc8fd1171 0x1b64373834e96e3))) (q (q (w 0x2dd639f85a896e7 0xd3a5bbc721069d 0x1b4c2854b7985e6 0x2036406828496f7) (w 0x1aa25bec7150e5d 0x6a42d44b7f897e 0xbb41f441a989fa 0xcf43d6882a89fb)) (q (w 0x2c041ac82f5103e 0x3a5c0c7070de2 0x1c9c1a7497192e2 0x2e1618083289707) (w 0xfaa5c3c5530a55 0x238447c4b89844e 0x2c7e2eb8b1e9717 0x1ba25c6c111032d)))) (q (q (q (w 0x1b4c18e47478e8e 0x2e462d58518971f 0x1dda42dc8e110b5 0x23844164b938e7a) (w 0x2e5646d879e905b 0x219a5cbc0011012 0x2e562358001172a 0x219a5ccc2f50635)) (q (w 0x17ac2944b9b91b6 0x21625cfc70b173b 0xcea5d0c87911ee 0x1c341aa8ba385ea) (w 0x1e9e3d487a6974b 0x11ac3de88e910c5 0x141436786308f53 0x1eb63d68879115e))) (q (q (w 0x20c443cc8a71115 0x2e9e0858b30915f 0x2e125d4c3070519 0xe8c5d24bab823a) (w 0x2eb639f86e8974b 0x1bf42de80ff0a11 0x2ec61d883e4975f 0x2ece4fe840313e9)) (q (w 0x2ed627387130a51 0x14aa5dbc4e70a11 0x1c4c55e4bb9915e 0x2eee3a2828c957b) (w 0x14ac5dec8af067d 0x217a5dfc13b05ea 0x1e144e0485f914e 0x1f763d887dc9783))))) (q (q (q (q (w 0x14125e1c21d07d5 0x3cc4a64bc58806 0x23e643d88f8978f 0x25e4c21d07c9) (w 0x2e723cfc7a10f3e 0x139c385850915a2 0xb1c16083e28f43 0xc7c3698508973b)) (q (w 0x1d1e27c87469797 0x2f364f3840313bd 0x2f3e1388ba90699 0x268a5e8c301064d) (w 0x1ec44194bd381f2 0x2f4e5e985069067 0x3e41ab82f5063d 0x1ec63d8882697ab))) (q (q (w 0x115a413cb970509 0x9445e84b9790b2 0x2026404828497af 0x11aa5ecc6d10675) (w 0x23dc3ea486790ce 0xbc194481f903e 0x1bf407c831e97b7 0x4cc1d68aa897bb)) (q (w 0x234c42e4bdf8e1a 0x2f1a5f0c7d910bb 0x2f840bf4bc781f2 0x2f96035890e97c7) (w 0x25425f3c78b134d 0x1f525f4c217041e 0x1e640004beb95ee 0xbc45e147998f36)))) (q (q (q (w 0x2ab4559852e8f37 0x2fb627387130276 0x2eea5f7cbbd0a5d 0x2fac0bc4bbb8d02) (w 0x2fac2844bf18a12 0x8cc11b8bdc97e7 0x2fde11183e097eb 0x2fe64d2835b134d)) (q (w 0xdf23ebc8e10fad 0xe841a04bfb860e 0x1cf43bc4bfd8e26 0xd04363833897ff) (w 0x25b21a0c39b0673 0x1e2c4e04c01826a 0x2efe3898bbe9807 0x5fa602c6d30a5d))) (q (q (w 0x20a419f4c0781ea 0x23c06347b38f66 0x1f6c5ac831c9053 0x30265f0817c96b3) (w 0x302e4d885eb1381 0x303627b83090dd1 0x1e82607c3c70f01 0x304607f86fd0b7a)) (q (w 0x26c25f7c71317dd 0x13cc29f4c138af6 0x303e3a28c0e982b 0x14ba60bc39512a1) (w 0x22be3898343115e 0x2efa576caed0639 0x13cc28e4bbf86ae 0x306e47e88ac9833))))))) (q (q (q (q (q (q (w 0x2fb260ec6d10c65 0x17f42954bed8a9e 0x191a60fc559084e 0x2b02610c52f0d9e) (w 0x18ec1934ac18b92 0x1cbc36b86db0eae 0x309606b81269847 0x1d5c1f286931529)) (q (w 0xb9c54a4c278e7a 0xc9a614c3e507d6 0xa843ab86e1053e 0x30b62e485089857) (w 0x30be0ce819f1651 0xa32618c8e111fd 0x2e8422f4c338d4e 0x2e2e5c588b09743))) (q (q (w 0x2f6e1808bdb17a1 0x1c9c0b184fb0a81 0x30de0b18a1c986b 0x30e65488ad10a11) (w 0x142a5f9cbf302ed 0x27f45d98c3b8df2 0x30fe583896e987b 0x31063268aeb0a5d)) (q (w 0x30fe0948135187d 0xa241818257064d 0x11745f081769887 0x16402d834e97c3) (w 0x1a5c34c8b28988b 0x311e367864a8d2f 0x9d2624caa308b5 0xd3c1a68c45058e)))) (q (q (q (w 0xd0a625c15d0a82 0x23fc417876b0d9a 0x22f445f88e111a6 0x229c460864a8d9b) (w 0xa32445c88b0da2 0xfac17482df1762 0x14bc44588ae989b 0x1b34324488b8e1e)) (q (w 0x143447c87508d9b 0x22c647088b0915f 0x1d5a47ccb610c61 0x30c445e4c4f8d06) (w 0xba45654c318ed6 0x22fa628c3e507d6 0x27c41348bf91a6 0x7940ce819b013a))) (q (q (w 0xd3a629c1fb03c2 0x22ca62ac25b0252 0x16ac29048b391a6 0xfac1738aca98af) (w 0x1b841944c5987ca 0x38c62ec75918b7 0x317e282850b0b56 0x8ec3708c4f0c6d)) (q (w 0xd2a627c32f0652 0x311c297427184e2 0x318e55088dc98c3 0xec41464c658a56) (w 0x31a60d3837c98cf 0x31ae39083bb0695 0x31b60128027065d 0x1d5a5b6cb6d0a11))))) (q (q (q (q (w 0x1d5c53b4c6f8d16 0x18d460d888298e3 0x189c21384030a5e 0x31ce071832e9837) (w 0x2d4263acb27064d 0x30b44b04b518586 0x31de37a80e30226 0xcbc63cc30316a1)) (q (w 0x147263dc3eb0652 0xff422f4c7d8236 0x32062798c7c98ff 0x26a162c2c50ef1) (w 0x1e9c000409b894a 0x7140428c2e894b 0x1ae23d3c1fb0386 0xf2c1e24c83859a))) (q (q (w 0x14140dc81e0878b 0x238443b87f10a16 0x14b4441888711fa 0x1be4273854b0806) (w 0x220e164834a8373 0x1c8439e83cb0ef2 0xd44163834e8797 0x1b5c3a0828d0602)) (q (w 0x23f63138648910f 0x5c2138c72504e1 0x21220b8c0050006 0xf141a848499096) (w 0x321e313864a990b 0x1c846424c89884e 0x32263878c88990b 0x322e1dd872106a1)))) (q (q (q (w 0x28c2646cbbb0ef1 0xc0934c8f8ab2 0x15c1a54c918012 0x32562a58a909927) (w 0x30b245ec8e11179 0x30e2470c6fd01fe 0xa428e4c3989ce 0x1b6408c8197192f)) (q (w 0x326e21385289933 0x1fd264ec3b90691 0x1c145a547f59096 0x1dec3518bba9697) (w 0x2e6c4274c9f8efe 0x2bd2427c40f08d6 0x327a5cdc30102aa 0x1c7434f8c0f15c2))) (q (q (w 0x25fc0a389ec95c3 0x328617483ea981f 0x1dea651c6dd0c81 0x32965dd828d078e) (w 0x31ec370867b0ead 0x1dfa63dc3e50652 0x29923bec77d0dae 0x95a3bfca330806)) (q (w 0xb3a653c02b0546 0xb424f42cf898e 0x1aa633e86a8893f 0x111a221c3f70885) (w 0xfec315444787ee 0x11161fb84448c57 0x107a27fc3f909fd 0x19f45bf441f87ea)))))) (q (q (q (q (q (w 0x32a638d835096ff 0xca2640c5751901 0x19cc3444cab8226 0x98611a82608d13) (w 0xbfa131c23504c5 0xfc427842ff846e 0x103e1f6840e89e3 0x10ca218c3ef0861)) (q (w 0x8cc120443387de 0x1a7633a869c8483 0x90a314c6770c51 0xd5c54e42438466) (w 0x2c063788b00953b 0x2a1a5eac6fd17a9 0x1c3c5444a878e1e 0x307e09a8c1e9513))) (q (q (w 0x30b25fec14717f9 0x15243d04c2d8dea 0x2f7e1ab8bde8f43 0x30fa5e7c725179d) (w 0x88c62c4c3f8276 0x2ac623d8ab098b3 0x3102554c3571551 0x19d434b4c418e1e)) (q (w 0x1b3638886cc8d2f 0x306a054c00b0151 0x8cc5554c1b8e1e 0x1e963d280009557) (w 0x23cec79d0001 0x1eac01040018f46 0x1263da80488043 0x3523d1c7cb01a9)))) (q (q (q (w 0x201414240d58f9a 0x1ed640382848f57 0xafa142c80b0509 0x204415f47cb9026) (w 0xbfe40d82fe857f 0x11aa1bac83706e9 0x219423547cd90c6 0x201e434846a900b)) (q (w 0x11aa405c86b08d5 0x21bc249446b90da 0x204643984f08927 0x167a278c87509e1) (w 0x22ac314459f911e 0x204e46b86d48c53 0x1cea36ac8d90da9 0x23cc39d481b91de))) (q (q (w 0x218e475873a906f 0xdd239dc8f10e75 0x23dc249437591ee 0x167e47b859e8927) (w 0x1f1a409c8f71025 0x234c3e547c791a6 0x1f6e45387da8f97 0x1e8a3f9c8a70fe5)) (q (w 0x212c3f647a3914e 0x1f2642587c88fdb 0x352024c84b0091 0x23a441e40d59096) (w 0x1eae47487aa907b 0x1fe23e6c8e90f99 0x23b43ce47f991da 0x1ed647687b48f3b))))) (q (q (q (q (w 0x218a402c8ed1009 0x236c3dc484b91da 0x1fee46d87fa8f73 0x214a400c8db1001) (w 0x2334000485391b6 0xa1646682848003 0x1f0a403c8cd100d 0x226c3d247c39136)) (q (w 0x202e44d880a8f4b 0x1f8a3e2c8430f89 0x210c3dd47e39086 0x1f0642187c08f77) (w 0x3a23ac475001d 0xfd400743f987f2 0x210e4c6800e87eb 0x3a1fbc3f7001d))) (q (q (w 0x11bc00743fb87f6 0x11ee23d800e88df 0x3a431c9ab001d 0x282c0074865942a) (w 0x21ae506800e90d3 0x3a436c9f3001d 0x2894007486f9442 0x21d6507800e90e7)) (q (w 0x3a447c9dd001d 0x284c007489b9262 0x22ae4e3800e914f 0x11fa007c953001d) (w 0x1c23f400d801a 0x2e005847e800f 0xd2223fc2390c51 0x15246084629979e)))) (q (q (q (w 0x234e2388ab0919b 0x2a246bc7271895 0x53c43640a98006 0x21141ee48d982b2) (w 0x258a422c3a1157a 0x209a46dc3890716 0x2872474c2f905ee 0x29cc003800b001a)) (q (w 0x5640a783f491d7 0x5640a78a1c91db 0xe840a3833c91df 0x23ce419833c91e3) (w 0x2af247bc1710325 0xc72498c3ad06b2 0xf145a14953967e 0x26ae1fe851c931b))) (q (q (w 0x271e084811910c5 0x277637786ed1471 0x19cc14a848b1651 0x270a14ac6330c6a) (w 0xf424f9c35d06c6 0x1cf45c9877b059a 0x21c269849287a3 0x124e34285cb0802)) (q (w 0x134e53384031469 0xc042e5c2490655 0x28363c48a809417 0x283e382854d1521) (w 0x284e5b9826b07f1 0x285637586ed14c9 0x21161c483551089 0xd5417a8aed1579)))))))) (q (q (q (q (q (q (q (w 0x53c4314a218742 0xb9c6334a2582b2 0x2ac61f583e505ba 0xcf2576c561147d) (w 0xbc1934bcf85e6 0x310e62183031823 0xf9461582c3051a 0x2e52625cc7b07d6)) (q (w 0x141a633c4eb09d2 0x2fac2834cad81e6 0x16f4079817f17d7 0xcbc11d8634995f) (w 0x141c28280e30d9e 0x32c657b8a970df2 0x1d743ac82a11699 0x1c642b9872e8543))) (q (q (w 0x32ce39e877a969b 0x95a5e7c133179d 0xc9c194802f054a 0x32d63ae87590dc2) (w 0x310e1818c430651 0xb7617382dd0519 0x1502173c12d0f3d 0xc0c6344cb78dbe)) (q (w 0x32e625085dc98d3 0x32ee34a85e10eed 0x2472413c2fb104d 0x1f4216eca7305ba) (w 0xcf20a5c14b0002 0x32f609687d185fa 0x32ca65fc5ad0a09 0x18bc4094cc18e3e)))) (q (q (q (w 0x27bc1e0896c9987 0xee41dd8980998b 0x4ac0bc4cc5998a 0x18044754cc781d2) (w 0x2ffc66084c31993 0x1b1419e4ccb8e3e 0x2bdc55285090da6 0x4cc0bc87d50fa6)) (q (w 0x333e369833c999b 0x3302668c7410eb1 0x2a7a669c60b0782 0x173c4754cd5886a) (w 0x1cf458887590942 0x2c3e2ea8b0e99af 0x3366304860311d5 0x21b266dc0e50f49))) (q (q (w 0x3376003800b001a 0x29ec003800b10e5 0x338604780c299bf 0xee41f040a7814e) (w 0xb9e09b82e699c7 0x2102672c16b10e5 0x21061b683af050a 0x146a673c39b07cd)) (q (w 0x59c50e4ce98ae2 0x5ac61b4ceb82c2 0xfc41f68504986f 0x33be3488b1099db) (w 0x8742874cf1952a 0x1f34462868899e7 0x2b2c1f348c58ce6 0x33de3d5881499eb))))) (q (q (q (q (w 0xf8a67cc3cd1965 0x10243d64cfb8776 0x88c2874cfd8d0a 0x3406022864a99ff) (w 0xab615982ad11f9 0x18cc681c8b311c5 0x1bb438186270e5a 0x141c2048c669a0b)) (q (w 0x191a683cced0a12 0x10c6804d098966 0x342e3ee88e69a03 0x4cc686c72d02fa) (w 0x1c7c305877a9a1f 0x2062688c73d079a 0x182c4bf48198f3e 0x88c67a4d139502))) (q (q (w 0x345653d89211302 0x18da68bc6270c61 0x33a268cc489091e 0x1b843ac4ce989e6) (w 0x79268ec32d1a37 0x18c2158c2af0562 0x1a7c3be4d1f891e 0x1c0c3138d009a43)) (q (w 0x3496279851e9a47 0x1d52643c703190d 0xcc1fa4d278d06 0x34ae26b845e9a53) (w 0x23f2696c69104ad 0x1c9c1a84d2f8e06 0x34ce091886e9a63 0x337269ac21d0365)))) (q (q (q (w 0x1e345034a039406 0x344c5744cdd8f26 0x21c2574ca8112fe 0x121c04584d90f82) (w 0x19cc33b863089b3 0x19de099833e8ce7 0x1f0628e849b0bbd 0xfda438c2f30651)) (q (w 0xba41f34d37801a 0x34e61e0821d193e 0x327a432c00710c9 0x1c841dd8cfb05d2) (w 0x1c005887499f7 0xf8a524ca49001a 0xee41f14d3b876e 0x10e40b585409a7b))) (q (q (w 0x10442314d3f8e4e 0x180402588eb09be 0x1c7c66a853b0a82 0x1dea6a0c43909e6) (w 0x350e39e8cef078a 0x14126a2c4f30a89 0x1fcc0f24d4789d2 0x33ac66c853c9a93)) (q (w 0x352e54a8c9e99d7 0x135c3ec885d08bd 0x2a546464d4d82fa 0x1df2646c2e905be) (w 0x101c22d4d4f8782 0x354e0908b849aa3 0x23aa6aac2f117ed 0x107a6abc4db09be)))))) (q (q (q (q (q (w 0x356628d851d0936 0x32926adc7410ead 0x33bc6608b93059a 0x2f445ed82569abb) (w 0x357e348875697b7 0x1dc43744d61851a 0x35960058d289ac7 0x230a5aac5d516a9)) (q (w 0xf3c64f4d679066 0x17bc2f288669ad3 0x32fe2748cbe8bcb 0x337e53d800d19bd) (w 0x2196530800b10c9 0x29862dc84d10c49 0x35ae17482df0519 0x22843124d6d87c6))) (q (q (w 0x18c26b8ccb11adf 0xbc41f54d73952e 0x10d421c8d369aeb 0x35de24186309a6f) (w 0x18aa6bcc10f07ed 0x3044194462b8cfe 0x304627d83f88cff 0x1de26bdc09103a5)) (q (w 0x175455f4d7d8d46 0xf3c3bc4d7f8d1e 0x4841944d818d46 0x1d5c1528bd09b07) (w 0xcb25edc73d17b6 0x43c0b74d858a2e 0x310c6b64d87970a 0x362e33485869b13)))) (q (q (q (w 0x1d5c33f8d2d064d 0x34aa696c6d70db6 0x3cc6164d2b80d6 0x363e2128d089b1b) (w 0x1bcc20086850c61 0x15b42b58a309b23 0x4cc1d0833c9b27 0x365e24e841e9b2b)) (q (w 0xcea67bccf705ad 0x3666388839f04ba 0xb9c6cdc25f067d 0x367640688090f4a) (w 0x12b625684a90c8d 0x31a6cfc8c90d39 0x14ea063c0c90046 0xa641204da18c02))) (q (q (w 0x103407b85069b47 0x36763888d9c9b4b 0x1cba6d3c6ef1871 0x26d26d4c7190af6) (w 0x14142018dab8cbe 0x139c548888515ee 0x26c438f89c09b5b 0x23926d7c5ed0be6)) (q (w 0x31bc6964db1914a 0x1a2c1bc87569b67 0xfac1618c2b051a 0x1c845ff4c2b9376) (w 0x36de34587549b6b 0x271a6dcc3bb07c9 0x6440ca8541009e 0x36ee393815d09e6))))) (q (q (q (q (w 0x22ba615cc2b07c9 0x1432364c6c90d9e 0x18c436588b510fe 0x143637986c90ea2) (w 0x192a364c65f083d 0x14a429586cf0666 0x1a5a457caa11172 0x1adc3ab4dbd89a2)) (q (w 0x1b5c6e0c3eb1b7f 0x27043c289bf0e5e 0xd644d389bd16fa 0x27026e1c9b306aa) (w 0x371e4de8dc58f0e 0x1341a7871b0e42 0x271c08c8a25032a 0x372e39789bc9b93))) (q (q (w 0xd8c6e54dcd8f0e 0x37344e083bb134e 0x65436d804d0692 0x370c4d28a251b92) (w 0x271e4e381191366 0x14726e1c78d137d 0x227c550852d09ca 0x135c10385ab0c4a)) (q (w 0x26b448785210bda 0xa44b487050aa6 0x5544d8807b00ea 0xd644d28dbb144a) (w 0x64409481971366 0x32643974075938e 0x118424d86c8944b 0x218c27b851d0a36)))) (q (q (q (w 0x12c03a89bd144a 0x1d64e381970322 0x2702230cb7d1815 0x25a42f986c996fa) (w 0x13cc38c853f02ae 0x26cc23085e11366 0x271e5a689b088c3 0x115c31283fd1721)) (q (w 0x135c4578857113e 0x243c4d68551084e 0xd544d3822b0cd2 0x1c6c38b89a5136e) (w 0x1cbc4d886d90dfe 0x7dc4d98461169a 0x1c846e2407580ea 0x28960ae853e88c3))) (q (q (w 0x2ffc1f186ad1621 0x118464cc3bb1723 0x1e1c3c689c1137e 0xd644d389a508c3) (w 0x1d44de8dbb86c6 0x1c845c840759366 0x1e1c3c689c1137e 0x2cbc4de4dc59366)) (q (w 0x26f26e2cdc51b93 0x27045978dcb8f0e 0x37164d98dc50776 0x2dce0ae8b730a81) (w 0x37144d383631b91 0xf945b787569b8b 0x19a44d64b6f9786 0x252c46684271787))))))) (q (q (q (q (q (q (w 0x1b5c38b89b716de 0x27043c289bf0e5e 0x269c4dd822116fa 0x26cc1ac89bd06aa) (w 0x26944d88075135e 0x1b5c6df48cd9b8a 0x2f0a5b7c72f1712 0x2dbc4df85bb1b5a)) (q (w 0x221457b8baf1296 0x25a40a385ed0a5a 0x139c2a48713119a 0x26bc37e89b31362) (w 0x26f41aa89a700ea 0x1d66e289a506b2 0xf941f583b51ad5 0x26f45958074919b))) (q (q (w 0x1d66e289a506b2 0x2702595c78d1379 0x1e2c3644b6f8e2a 0x37163c989bc9b7f) (w 0x111a6dfcdbf1379 0x373629f8dc9897a 0x36fa362c6c50a11 0x34b26dfc9b30f26)) (q (w 0x27043c289bf0cbe 0x36226e7c72f16fa 0x26fc6788b110d16 0x1e1c3c68dd19382) (w 0x373e4dd8dcf137a 0x269a6e9c147141d 0x1d44d18dbf1b9e 0x37444d340759366)))) (q (q (q (w 0x26ec3c987870f1a 0x1e64426840e9b7f 0xb3e1678780881f 0x302c2f68b9b12d1) (w 0x36fc4d9484d9362 0x1d42c189bd1ba3 0x375e57b8bae9bab 0x268a6ecc7211931)) (q (w 0x160c4de8dd51b76 0xf926ddc0751366 0x11844de4dd5844e 0xb3e37082ce88c3) (w 0x352c4b482e91675 0x26ec2f08c0b0bda 0x100c57d4ddb9362 0x16f407f84d7136a))) (q (q (w 0x252c487865f1346 0x62c113822b170a 0x26bc6ed8c4d03ee 0x15ec38d85811362) (w 0x311c5434afb9376 0x26b457d8460988f 0x11864d980751b76 0x26f41ac8dbf1345)) (q (w 0x269403a89b30af6 0x8846284afb88c2 0x26c42f68ddb92d2 0x2bee4d989bb15f6) (w 0x30e25e0cbc11365 0x51c37e85bd01fe 0x15ec2c089b1135e 0x151c4d98359137a))))) (q (q (q (q (w 0x2bec23089a500ea 0x8844b482271296 0x1c4c60989bc9bbb 0xf041f24c138e0e) (w 0x25a46f0c2211bbf 0x26bc37a8dad028e 0x26f42bd85811362 0x36b660985471b7e)) (q (w 0xf04487820712d1 0x7dc4dd83e51852 0x18ec0c5832e9bc7 0x18ee39e8757184e) (w 0x62c2828b61189d 0x26d462586f90806 0x26c44d784e70c76 0x37444de857b0b02))) (q (q (w 0x26cc4dd8dad137e 0x36ec4d680750a8e 0x18ee57d8461134a 0x2a8464a81471bb5) (w 0x1be4201850510ee 0x2f02613c4e71376 0x8ac6ba4bc18c76 0x374626b890f1b5b)) (q (w 0x227c0a38aa11929 0x7dc110862512d2 0x26d45e089bf1856 0x16044d889af184e) (w 0x304c57d85470af6 0x374403a8461134a 0x372c4d98dbb135a 0x18ee31d89c11366)))) (q (q (q (w 0x147c019863f1b2d 0xca437086e70eb6 0xc3c4d78323065e 0x16f4655894a8c7f) (w 0x16ac3ac863f0dc2 0xf9463c83ea8c7f 0xc8c113832f0652 0x26fc2e185bb1296)) (q (w 0x26ec187863b0c7e 0x2702191cdbb1366 0x26cc4dd8785119a 0xc8c4d18c131bba) (w 0x18ee03a8461134a 0x26d231fc9bb1ad5 0x2bdc28284030d16 0x1d5c0a3852d110a))) (q (q (w 0x18fc1d9837912d2 0xfac16182a10b56 0x1bf431d89bf07ca 0x16044d889af09ce) (w 0xd646ee89bd0af6 0x2bec60983231346 0x151c4dd8461134a 0xc8e6dd89ad00ea)) (q (w 0x2a1a1bcc73d1805 0x100c3d689b7110a 0x1a2c4da86550df2 0x1d5c3ac86830b56) (w 0x26c44d784e706f2 0x151c4d9857b0b02 0x269c6dd89ad00ea 0x269c4d98dc50646)))))) (q (q (q (q (q (w 0x1e4c4d943798646 0x2a0c5c289a28767 0x1aac3bb446186c6 0x1cf438a8b110c77) (w 0x18fe2f0857b1816 0x13e43ab8cb90eb1 0x1c9c62285450dbe 0x45c180884d10c6)) (q (w 0x60c08981070236 0xd8c54184611346 0xde42f0863f137a 0xc8c4d380751366) (w 0x142c18a863480eb 0x60e37c8af7152e 0x2b4418ac6f91789 0x22cc31a4379950e))) (q (q (w 0x1e444df446190fa 0xc8c4d380750c7f 0xb3444140759366 0x1aae27985408647) (w 0x2a423adc10b10c5 0x43c431484d8e1e 0x324c65448838246 0x2f6a541c3010e36)) (q (w 0x1e444e089bf0cbe 0x2fe44d189bd0f16 0xf5c57dc36106ce 0x161a5e0c0751252) (w 0x19a40f485351b0e 0x26f45418c4d19f6 0x26ec6df83511b9e 0x7a639083bb00ea)))) (q (q (q (w 0xd3402b8b9d04e9 0x1c841dd8c6b1507 0x304e1838d6c978b 0x269c1dd89bb178a) (w 0xd944de86551782 0x2f044d381e91346 0x2e420f4c0751252 0x11842844c2799e2)) (q (w 0x14444d785bb0806 0x38c379854709ca 0x16ec2018d7088c3 0x1374270800a8a23) (w 0x26bc0908883045a 0x1d0c35c84cb0a22 0xa9423086e90ede 0xca46f183270476))) (q (q (w 0xed454a8d6b1942 0x18ac6e785470782 0x26dc3138669135a 0x26fc32f89b50caa) (w 0xd7c4de8715184e 0x7a44d283571346 0x2f044d380751252 0x100c65643b59376)) (q (w 0x197c4dd8d8888c3 0xd5c4d18bc1134e 0x7a44d2835f137a 0x30ba3b7c0751252) (w 0x220e1a181e104ba 0x364441987f5099a 0x227c456888d0c4a 0x1c4421388af1536))))) (q (q (q (q (w 0x220a615c1330c4e 0x1344266882b0fde 0x26bc20185111962 0x260c61589b1169a) (w 0xd7c4de89b91352 0x4cc38883571346 0x14aa441c0751252 0x2a844d88c2b884e)) (q (w 0x18944d7889f169a 0x8a448784d70a22 0x2f044d388831296 0xd5c4d1835f137a) (w 0x144603a89290266 0x109c31988af1159 0x2d3419789b10476 0x1d344d7894b0242))) (q (q (w 0x378c28885bb0b86 0x25a41478ca105e6 0xe6c1e08a95076a 0x309c4df86f30ede) (w 0x26d44d687110c4e 0x195432f8669136e 0x268c38a8dcf0a8e 0x26941af8357137a)) (q (w 0x1d449489bb03d2 0x9d20f4cbc1134e 0x176449a427580ae 0x14460f48dc6876b) (w 0xa341ab83b71349 0x1a443a089a307c6 0x1d743ac8cb50d6e 0xedc5a4875c8edf)))) (q (q (q (w 0xa6446248838762 0x14ac57586469693 0x9043fd8866988b 0x24a44dd876e8483) (w 0x1b843aa476f80ea 0x269c2d5876e8ff7 0x1e144df865f1782 0x31e60f489c10a22)) (q (w 0x14ac649caeb0c95 0xd341a5812904b6 0x2f043b789a69953 0x27043c289bf0cbe) (w 0x32a23b7c51103d2 0x36f2609c4271826 0x191c312819d033e 0x1fd445f889f03c2))) (q (q (w 0x4d444688891542 0xa344b4828f183e 0xe6c1d883b70772 0x26a44c189bb1826) (w 0x189c5e089a71252 0x31e4384865f136a 0x19544db89b1084e 0x1dbc2ec894b135a)) (q (w 0x144439786690b0e 0x27043c289bf00ea 0x31b40624c1383d2 0x1a44654c2cb04ae) (w 0x135c3ab8d61121e 0x2d4465386e10996 0x362462183290c4a 0x22bc4d1889f065e))))))))) (q (q (q (q (q (q (q (q (w 0x144c60989a506ae 0x26c42c384270ede 0x269c03a89291376 0x26b432f872f1782) (w 0x19544db87090cd2 0x27042888785137e 0x2e523b7cc7903d2 0x66c0cf803900d2)) (q (w 0x4cc0f081e502ee 0x31644a5896901e6 0x298448784cd0452 0x21644508d2b0c4a) (w 0x32c41cd87d50fde 0xd5c4d18c4b1b12 0x26e44d489831376 0x2f044d380751252))) (q (q (w 0x2d344d7840318f2 0x26d433489ad0ede 0x27043c289bf0cbe 0x1772530c51103d2) (w 0x243c354822908da 0x2d4626584d70d72 0x228457b8cb117a5 0x1d5c39f8b510c4a)) (q (w 0xedc441828d0d22 0x1d449483b107be 0x26bc2018c790caa 0x19a44d6876f169a) (w 0x3134288865f136a 0x1e144df8a61134a 0x2f044d381e91382 0x5d422f48839376)))) (q (q (q (w 0x228c57b885b0a0e 0xf8a0bac6251142 0x135c4878a6185e2 0x26bc201888302ea) (w 0x26b463c876f169a 0x24a432f8669136a 0x14445e089a700ea 0x1dbe6d989a282eb)) (q (w 0x1b5c38d89a506ae 0x24a43c289bf02ea 0x14440f489c100ea 0x26c45a689ae82eb) (w 0x1d449485550ac2 0x1c2c61c41e98a22 0x243c3cd894a8a23 0x81410a820f12d2))) (q (q (w 0x2f044d381e902ea 0x377a0bac0751252 0x87462841e9843a 0x26ec466479b9376) (w 0x2d4665888589107 0x26d4201806b08be 0x26bc2bb865f135a 0x26f44d18b4d1b9e)) (q (w 0xeec4d2835f06ae 0x243c6a582e907c6 0x26c44e088830452 0x25a42f68daf0be6) (w 0x1d449489bb0f36 0x186c30e86170bc2 0x1a4120479b82ea 0x22cc0bb86351b22))))) (q (q (q (q (w 0x1184658887d0faa 0x26b44da84030c4e 0x197c4df86f501e6 0x33c44db89af0aee) (w 0x268c32a8b4d1b9e 0xd7c1ab8133137a 0x26e44d483bb134a 0x187c30b80751252)) (q (w 0x179c3cd894b0c36 0xa3c2f689b10be2 0x17844dd8daf1a96 0x352c17483e302ea) (w 0x5d42f089bb1b5e 0x1dec3708bc48483 0xf043be869f0e42 0x5d42f0824112d2))) (q (q (w 0x268c32f8d888bcf 0x26941af8357137a 0x9044b483c10bce 0x90603a89291376) (w 0x243a2f3c7151965 0x21f442e8d2b18b2 0x15dc4d6840308c2 0x197c39789af136a)) (q (w 0x25a44de8719169a 0x270460585f30f0e 0x26ec3cd894b0482 0x186c30b80751252) (w 0x2bec4d3417582ea 0x1d603a892902ea 0x5d6313840316c5 0x1d44d942418df2)))) (q (q (q (w 0x2a8445c8c2080eb 0x186e47c850a8be3 0x11823cdc655136d 0x100c28344618aca) (w 0x4743ad48838aba 0x32f412e88268eb7 0x1422413c339067a 0xcea47cc58f0b2a)) (q (w 0x14ba57dc235046e 0x2a9446e4b638276 0x1464018851a9783 0x2f4e1078cae978b) (w 0x16f42b08beb02f1 0x2e325f5c0f3041e 0xc146944b8d80f2 0x5e2609c32f0652))) (q (q (w 0x31e61078c2181e2 0x32ae1ad821702f1 0x32b607985bd0a0d 0xc72657c66b1351) (w 0x1a8c3be4cb996b6 0x47c20b85209adb 0xfc41f78ac6882f 0x35c6125832e958f)) (q (w 0x361e38e869f0eed 0x2b1627985751589 0x15345638ad119d9 0xc72563c6ef0e0e) (w 0x340c31a4daf81fe 0x1c7c5c84d038e5a 0x36ce3458b109723 0x36ee11382210359)))))) (q (q (q (q (q (w 0x2e226dec7230a81 0xbb459d4dbf85da 0x371e11081909b8b 0x10da6e5c0810325) (w 0x15d45a044378e46 0x1a84306877c9683 0x136605d84d89b9f 0x22326e8c6931621)) (q (w 0x26401a48f391e6 0x26639e8d80806b 0x15026edc7b1116d 0x14fa6eec53f097a) (w 0x2fb26f1c7190ae6 0x12f43094de581e6 0xcf26f3c53f0a82 0xbd40998de986ae))) (q (q (w 0x37b62c0872e9bd7 0x87e10f807d031d 0x1472656c5611959 0x146a6f7c51b0936) (w 0xeb46f547c18f82 0x14ec02c853e9be3 0x37ce21e853c80b3 0x1c64279857300b1)) (q (w 0x37de3f988309beb 0x5f26fcc0570a81 0x15c45874dfb80d6 0x4545a74b0f89e6) (w 0x37fe039818e9bfb 0x1626aec71f1ab9 0xcf2700c6d70dbe 0xc726fbc1e11bee)))) (q (q (q (w 0x1a2c6ad4e0385ea 0x37ce0ad8df29ab7 0x3816377854d0e59 0x235265cccb90a15) (w 0x13e402c47338e66 0x1c642bb872e9c0f 0x24604880ca8aef 0x262e50b898b19ed)) (q (w 0x1cb250bc4470a75 0x33c41f14cf786b2 0x27c450c89a905da 0x287c3c38a230f26) (w 0x32bc50d8a110f1a 0x2d0608d8b409433 0x1a72657c4f90a7d 0x96c3254e098572))) (q (q (w 0x18c42d58d269c17 0x383618888129a4f 0xd3a707c3bb0691 0x13c5b94e1184da) (w 0x184a5b9c727009a 0x1c9c60a4e1388e2 0x385608d8b84982b 0x385e39083cd06a5)) (q (w 0x21aa70ccab7067d 0x28f40058007001a 0x28f61e38c6890d7 0x14f429f84411821) (w 0xc0c1934c118e46 0x2c6e16c8b1a98d3 0x98270dc7250695 0x3876323864b0572))))) (q (q (q (q (w 0x1aee36086bb0679 0x387e07681010949 0x1c005800d1135 0xf146da489b927e) (w 0xd94378872c9b6b 0x2ade55b833c9c43 0x2a84552813b0e26 0x30860fc8c209c47)) (q (w 0x8e015802304fd 0x3896017802504fd 0x3682474c8e90639 0x14ba6d0c71f09f2) (w 0x20cc550833f008e 0x389e0a488e711ba 0x51c41888791929 0x1cb264ac713157a))) (q (q (w 0x306a714c1791a16 0x2bac2954c1b89ce 0x260a715c4271912 0x5742a04e2d8cd6) (w 0x172e09185ca9c5f 0x18d2718c16b1659 0x8e41198e338806 0x38d63c989888473)) (q (w 0x2652505c1171415 0x342c0bf4e378f0e 0x38e61db8b649a17 0x38ee13580df02dd) (w 0x2c4271ec78d1329 0x22fc3244e3f8d1e 0x344214e41905e 0xf92421c0070016)))) (q (q (q (w 0x1afc2964e438442 0x1a7c38e8bfe9c8b 0x31bc1768d889c8f 0x266c678899b07c6) (w 0x26544d08e350e7a 0x26543c38e2d133a 0x1df26c4ce2d133a 0x2eda71ac6950bc2)) (q (w 0x1c743bd4bb78b76 0x362471e899e9c93 0x33d26c4ce2d133a 0x82c0bf4cf58442) (w 0x38f671e899c9c97 0x147a6ffc1591bfd 0x2dc411c4415882a 0x263c4cb89991912))) (q (q (w 0x8d4334865f0caa 0x263e7168e3c8473 0x2fd45a988df0e59 0x36244c286fd06ca) (w 0x37544c449978a9a 0x2c6a5b8c39b07b6 0x266c5c482271762 0x26243c989949763)) (q (w 0x2bec4c38bb11bab 0x36fc4a44b7196e2 0x26546c48985175e 0x139c2a689831baa) (w 0x16124cbc997124e 0x2060c8818f0102 0x260a4cbc9971339 0x249c07f894916e2))))))) (q (q (q (q (q (q (w 0x8dc5fa831f0636 0x36244c286fd0466 0x2ec61dd8b3496e3 0x26244ca87871342) (w 0xd641b18983130e 0x1ec46c4898516e2 0x26744cb88811066 0x261437e82389307)) (q (w 0x252211cc9831b12 0x147a4c1c7590bb2 0x154c4ca49978dbe 0x2d4c46f8b718e5a) (w 0x2614716899d0de2 0xed44a44bf59b12 0x26245d283891342 0x8cc5fa831b1c86))) (q (q (w 0x263c4cf82391322 0x2614716899d0de2 0x259c57d839b1b12 0x8dc11a833f028e) (w 0x23745b84235924e 0x26743788235154a 0x8d66c489851c5a 0x26243c38dd91341)) (q (w 0x263c4cf89278f26 0x38b44ce8235130e 0x38dc4ce4235932a 0x3c44c149499c5a) (w 0x268439e8bf5063e 0x8cc11b82351292 0x263c4cf82391322 0x2614716899d0de2)))) (q (q (q (w 0xeec5ff42339b12 0x249c4ca42358e42 0x26741198359130e 0x26144c7899f1c5a) (w 0x19544ce42339b12 0x8cc38789990e0a 0x8de07189aa8467 0x180471f899b1085)) (q (w 0x264c5ff8cc10d42 0x268438f8cf10466 0x266c3c987871312 0x38b44ce82331326) (w 0x8e6348875c8467 0x8ce4ca8233133d 0x8ca421c1190f81 0xfcc23f4233931e))) (q (q (w 0x11fe2798de287e7 0x3812493c2f119fd 0x1c9c71849498e0a 0x234e2e788d292cf) (w 0x23c24c1c56117a5 0x7f442248f18e26 0x26161ad8d94908b 0x2d8a4c3c56b1a55)) (q (w 0x152c60d49898e26 0x26463908d42931f 0x33f23d6c6f90f59 0x15c46a049938dea) (w 0x26663828da6932b 0x36e22f8c70f0be1 0x1c4c713499b844e 0x22be38888ae933b))))) (q (q (q (q (w 0x18524cfc7131c31 0x263a308c61108ee 0x17144c946158df2 0x264e2a68998931f) (w 0x30d43938a130a81 0x26861228bd09333 0x26ae2d685b908d5 0x3be11980ef19b5)) (q (w 0x3172509c00d1ac9 0x142a57dc5d90242 0xd944a94b639c1a 0xc7a4a9c6f11c42) (w 0x2e842824b71847e 0x2e86273854b0806 0x1d62207c233081d 0x269a5d2c73f0ba6))) (q (q (w 0x12743ae4bd38cd6 0x46c58c872e97eb 0x2a844cf4c1b8b02 0x4bc297499f954a) (w 0x1c3c213855909de 0xc7c6ed863499b7 0x1c8467c4cfd8df6 0x5e45598a9099f3)) (q (w 0xb5c4c588189567 0x2f6432442d78466 0x107a157c2b3055e 0xace6f780330c7a) (w 0x29aa31ec11b18fa 0x191a40cc7050e1e 0x5ea4c5c627084e 0x299a5ecc35f0276)))) (q (q (q (w 0x392263eca510f0e 0x1c843744cff8e7a 0x2a045cd897e9a57 0x35064eb894313da) (w 0x2e5a6a1cb211895 0x28d426984d71962 0x29fc21084390abe 0x2e5e5338da90a7a)) (q (w 0x28d431e81b91485 0x7dc53382570cda 0x29742f6822712ca 0x23da6b2c2211302) (w 0x293c0a38d65004e 0x9e4f782211302 0x23de19782491381 0x35960ad815110e5))) (q (q (w 0x362614f83d507c5 0x1cc12b82870512 0x2cc44394d9596e6 0x23dc6b281931b2a) (w 0x2a0247bc32f0442 0xa1c6c44b318f1a 0x21cc03982571b13 0xca418283010606)) (q (w 0x9a6cac32f0442 0x95c58d83e30736 0x1cbc0b88b4b1b12 0x1b6c37383010606) (w 0x23dc527832f14f6 0x9e19481930442 0x9e0138c6d1b29 0x94424b8c830519)))))) (q (q (q (q (q (w 0x35ac19385dd07c6 0x1a2c6ad86e10e7e 0x293a0b8cb2518de 0x62c2f085ed172e) (w 0x134c6a18b0d0302 0x46c3f5887302e2 0x29ec0718107022e 0x28243c68a81061e)) (q (w 0x134c52141718f26 0x108452784570aea 0x21cc312805d0bda 0x22d4124885f114a) (w 0x61c16586331382 0x2e741f18627031a 0x35ac3418a67004e 0xc0c3ab8c6f1ac2))) (q (q (w 0xca411d86e1060a 0x29ec0b8832f18f6 0x2a043c98a090892 0xd7c68740278f1a) (w 0x8b40358c4d13de 0x282453d8027128a 0x135c05b81d50f26 0x89c32c892114de)) (q (w 0x9e0fb85690456 0x4cc3968bc10679 0x2604013894506be 0xf8c1f5839b1596) (w 0xc0c1228b1b05e6 0xc044f7870714f6 0x10b45ca40278ad2 0x8cc4268529025e)))) (q (q (q (w 0x201444c85fe82e3 0x1c3c213852e909b 0x23de0918d789133 0x29ee38f84f90a89) (w 0x2e560a082fd067d 0x8cc3cc87cf0205 0x1f3e63189488207 0x46c5464a0f941e)) (q (w 0x177e2ef851e951b 0x2e5e237847b07ea 0x318e2f985ed149d 0x318c4ba85eb1301) (w 0x1c0438389ee92eb 0x31b63c28a7e98c7 0x2334641c7871501 0x1e346414d0f94ee))) (q (q (w 0x177e20f85de9907 0x278e382870713c5 0x278c4f587131495 0x19ec3c68c7093c7) (w 0x46c19486e114e6 0x11dc2ef4c718b02 0x2e5c02e844308da 0x28d437680268887)) (q (w 0x14aa013c78718fa 0x109c2efc62515b6 0x29ac48e84d7028e 0x25f451389eb1496) (w 0x110c3ac85ab004e 0x2a54165865912ea 0x89c1158187031a 0x2c841f18b9d03ee))))) (q (q (q (q (w 0xbb4638828d19ea 0x1b9c1828303048a 0xca45c2832f0dc2 0x2a3408d85011ae2) (w 0x16042ba857f0a8e 0x110e3138a52804f 0x1a0c54b86590c66 0x296c2958757110a)) (q (w 0x1742fe87830842 0x295c54a82cb14ba 0x61c1338a510dda 0x25dc0a383e307d6) (w 0x2c6c146807319ea 0x279411d8245114e 0xcbc37083050606 0x46c6b88329170a))) (q (q (w 0x291452b8547151a 0x16040138a590aea 0x2a363c18a5c804f 0xedc13281870691) (w 0x1b9c336863c95b7 0x9c08d8329065e 0x18f63c18a5a804f 0x8464868211128d)) (q (w 0x8440ff82071215 0x193c33e8c32840f 0x16c29e42118e3a 0x17dc296467d80ae) (w 0x2154219490b826a 0xfc07b84a5172f 0x8cc663817d02f2 0x3dc205850a9867)))) (q (q (q (w 0x10cc42888050f3a 0x75c19c8cbd008e 0x2bdc55089891866 0x23742fb88330fba) (w 0x252450788e711be 0xd7c09a86ef09ce 0x80c0be440b8466 0x8cc6294c33826a)) (q (w 0x30be1198c2e98a7 0x1a5a3d3c2330f4d 0x8cc14a46978466 0x1e661198798852b) (w 0x1e72000c2330001 0x8cc633479d8466 0x129611984a498cf 0x1e923cfc2330f3d))) (q (q (w 0x8cc40647a58466 0x203e119880e901b 0x1eaa404c2331011 0x8cc3da47ab8466) (w 0xa1611982848f6b 0x52a638c2331a0d 0x8cc594414b8466 0x210611988409653)) (q (w 0x3672173c23305cd 0x8cc4134cf58466 0x23a611988e8904f 0x292a119c2331c3d) (w 0x24da683c9410aea 0x24de68385730b02 0x341e59484010c61 0x350e3d2880304c5)))))))) (q (q (q (q (q (q (q (w 0x20326bcc5a10c25 0x1e7c4654d898f4a 0x28cc26b891e9b2b 0xd3c132828c9b3b) (w 0x369e36b86e10e82 0x1ede03687990f6d 0x986404880104c1 0x6526eac7151725)) (q (w 0x2e344778a1d00e6 0x1c5438b8a6e9bb7 0x1c4c09d8ab29bc7 0x1c00588a69bdf) (w 0x11aa52bca57001a 0x108c22b4e05894a 0x2cd44944e0d899a 0xf9a49fc93f19e2))) (q (q (w 0x1b443244e198452 0x237441988b9067e 0x58c29f4e1f91ce 0x24e2713c4fb0e4e) (w 0x126c5fa4e2d8f0e 0x1d7439f85dc8937 0x1c1c67b4bf58eae 0x1c043818a6e99ef)) (q (w 0x30560ae8c149c63 0x14f271bc54f1521 0x2aca608cc11088e 0x219a71ec203026a) (w 0x2ea2724c5e90bc6 0x2ea61a4898d04ca 0x36be37e83891b5d 0x3842726c3ff1c09)))) (q (q (q (w 0x4ec19e4e118e4a 0x393e17a871306ae 0x237c3d88af71795 0x1a043ab4bcb91ce) (w 0x1e3452b467b8cf6 0x29cc23e847908e6 0x219c429843288e7 0x11f633d8a7688f3)) (q (w 0x5ea33dc13302f1 0x13cc50b468181f2 0x1de250bc7191bea 0x9d41a64a738e2a) (w 0x1f6c61042758696 0x267a728c82514ef 0x4ec2954e538276 0x2e5e2528b969cab))) (q (q (w 0x395e19f86d31311 0x64a72cc1410a59 0x65272dc1510212 0x3641fb4e5d82ba) (w 0x171c43340318062 0x40e3cf81030b6a 0x20cc09d8ccf1311 0x333e46e8aa111ce)) (q (w 0x2ca272fc1291c51 0xa6c3194e61873e 0x109c623429b852e 0x10bc0a48c60988f) (w 0x398e0ae834898c3 0x37e2732c6db064d 0x22e46234df980b6 0x16c2234c479542))))) (q (q (q (q (w 0x26ee33589ba9ccf 0x652734c1150321 0xff462b406f80de 0x1542234c5781c6) (w 0x11f44dd84729cd7 0x11f62f58e5488e7 0x26ee31a8da30c61 0x351e20185b31a8d)) (q (w 0x368e09781390949 0x4ec01f803d1cad 0x395e02384a49cab 0x1ffa736c3710341) (w 0x2023ffc2630f6a 0x16140ca4e6f8226 0x318612f8c609ce3 0x39ce15a82bd0c91))) (q (q (w 0x372a73ac1190325 0x89c7344dcb8af2 0x2bce2018af29cd3 0x38a273bc6e70a89) (w 0x39e63828203026a 0x368c252842f0a5d 0x102468f85049cf7 0xa0c17f88d49a3f)) (q (w 0x10b468442838cf2 0x1e7c141886702e2 0x22e455084e70002 0x201c44a85cc8507) (w 0x23e444b85cc85ff 0x2a8429785291b46 0x142c24483ed11ba 0x237c57b84e70a12)))) (q (q (q (w 0x1a7c38e8b928cf3 0x342623485cc912b 0x21542358d470865 0x10242824855894a) (w 0x322c4a84d4788d6 0x49a73ec965129e 0x39fe5c28bd1005e 0x19e444884b10f99)) (q (w 0x142c24488f90b9a 0x237c57b84e70a12 0x38a46d189aa8b9b 0x142438286190bd2) (w 0x2bdc273854d0dde 0x26fa33cc94911be 0xa0c2d987cd8eb2 0x142428585ab081a))) (q (q (w 0x4bc4d4830f09ce 0x26dc31386d70272 0x25a41dc83510e4a 0xa0e4d28129026a) (w 0x347c14180e31709 0xd4439289b70c4e 0x4a409a89690772 0x139c38286ef141e)) (q (w 0x2bdc1d989a70a9a 0x252446e88df152e 0x302a141c9a500ea 0xa0c2f089b319f6) (w 0xecc4d38523134a 0x80473687a28507 0x1b465e82fd0416 0x11ac3f187bb094a)))))) (q (q (q (q (q (w 0x1224201840d1caa 0x142c5568bd911f2 0x262425886ef0a12 0x4ec71b854d09ce) (w 0x178c4d942fd8e0a 0x189c73d8d1f08d6 0x262425889b91352 0x2a8409d8e3709ce)) (q (w 0x22461e08cfe8e4b 0x26cc2f68c0b12d2 0x34e25ecc5e10a46 0x25a43c189c10e3a) (w 0x12c442a84290816 0x26fc2f084e71312 0x3a439289b717b2 0x1bbc2a68a9701ee))) (q (q (w 0x2bdc17e80f31296 0x239c41987dd11be 0x38dc4d489b911ca 0x252446e8aa10276) (w 0x26fc4c7870500ea 0x3a439289b717b2 0x4ec71b82fd01ee 0x2bdc54b8aa10506)) (q (w 0x237447288330fba 0x269c4a488e711be 0xecc4d489b900ea 0xa0e2a687050dde) (w 0x2352392c21d12ed 0x113c207498f8e76 0x85c4d94bd98032 0x4bc09c8bd902fe)))) (q (q (q (w 0xa0c3828a0f0a52 0x2a8447387dd1352 0x1424285848911ba 0x2bdc273854d0dde) (w 0x33fe03a894911be 0x12c400c844f109d 0x5fa427c52f02f6 0x1f7433c86190032)) (q (w 0x139c285850911ce 0x15344a488df15ee 0x33fc4d986198dde 0x19e603a89b91352) (w 0x14c14681a703dd 0xd245eb875b0582 0x25a45c283b919c6 0x4a409d8135134a))) (q (q (w 0x23e442742c188e6 0x142428584891c6e 0x874160475b89ce 0x1f32160c13512d2) (w 0x252c1a88c2d0dae 0x26944b482c10772 0x1d6c094813b026a 0x14242d58679134e)) (q (w 0x153427387050dde 0xa0c4da89b91352 0x237c57b88e70fba 0x1d44a488dd1542) (w 0xb041d989a686a3 0x3cc4a58283136a 0x36cc6e142c186a2 0xb0471b89b31816))))) (q (q (q (q (w 0x26d44a488dd1542 0x1c14291828300ea 0xe64142883a8507 0x6f60de83188583) (w 0x368c207842308d5 0xd461f78139025e 0xe661c3823d0631 0xbe431387330b99)) (q (w 0x1b425284330416 0x14bc0bd8e29007e 0x219c3dd8da310a6 0x1f7438285f908d6) (w 0x122446e8aa111ce 0x100c20688f90a12 0x2bdc27380f90a16 0x1bbc2a6894911be))) (q (q (w 0x1e1c72389c08767 0x26dc3c989a70772 0x142c244840d02e2 0x237455087050b5a) (w 0x1bbc28485bb137e 0x237c57b84e70a9a 0x4ec4d281391292 0x1864507813512d2)) (q (w 0x26e44d180f91366 0x10ce14180751352 0x10cc5ec862302fd 0x283c294812f0272) (w 0x142c24489b30c32 0x26a44dc80f90a12 0x1f7457b8aa11346 0x252447388df11ba)))) (q (q (q (w 0x1c14377828300ea 0x2822141c54d09ce 0x23f2219ca07126a 0x44c5c245cd857a) (w 0x10142118e048cf3 0x254433c89da8e67 0x1eee1b788d48cf3 0x250c3e6c93f1289)) (q (w 0x213e1dd834c9077 0x27b233cc679125d 0x221a429ca811916 0xedc146488788e6) (w 0x23e6239834d0762 0x27925ebc30116ed 0x19e44e24bd9970a 0x33fe390884e8cf3))) (q (q (w 0x108c213880b07e5 0xfcc405898e87e7 0x11cc6da498f8846 0xf1623983c49b6b) (w 0x16ce2e285b310cd 0x2f5e4e28bd713b5 0x78a684c4651a11 0x103a15bc2b5056e)) (q (w 0x3a06284850b0912 0xdbe2c8836f106d 0x296a052c2bb0149 0x164652e82bb926a) (w 0x20de5038ad513f9 0xbe44c787bb0639 0x142c27383f30e66 0x16b42dc89ab0466))))))) (q (q (q (q (q (q (w 0x21921f9c42309ce 0x7c418585d30c1a 0x35ac0d3837d039e 0x25e44fe873d07ce) (w 0xc2e2398a6712b6 0x27ba211ce7d1299 0x31323ddc9d9170a 0x25144b289ef044e)) (q (w 0x10a4399486588e6 0x33e44bb473387fe 0x2b54528498f93ca 0x3a0e2f6897e9cfb) (w 0x32ca4c7c98f14b9 0x27f4742c7210776 0x33e44b74e8793ce 0x5043d14e8993b6))) (q (q (w 0x1c841dd877a8f47 0x3a360ac88a69d17 0x17e42fd898f14b5 0x2712747c5e10bd2) (w 0x3a464ec89c31d0a 0x24bc5048b9b12dd 0x1f460a087d09737 0x1cce00e8733172d)) (q (w 0xa3254ac4731529 0x11cc054428d88e6 0x2b2e2398aca8153 0x18a25a3c473168d) (w 0x11cc628462988e6 0x2b862398ae098a3 0x3162626c4731899 0x11cc6524c5988e6)))) (q (q (q (w 0x32162398c84994b 0x1a4c6c4731319 0x11cc625400788e6 0x2ac62398ab09897) (w 0xa82614c4731851 0x11cc00542a188e6 0x36239800c8017 0x35724c8c4731321)) (q (w 0x11cc6464d5d88e6 0x35862398d60991b 0x309a6a5c4731a95 0x11cc6b54c2788e6) (w 0x233623988cc9ad7 0x34da678c47319e1 0x11cc58d4d3788e6 0x284e2398a129637))) (q (q (w 0x369a5d4c4731751 0x22444e9447388e6 0x22464b589c513b2 0x2c1e4b78301160d) (w 0x276a6d3c14f1d19 0x2b5c49c4b9b9736 0x3a4e67d89e49d1b 0x22aa74ac22712b1)) (q (w 0x5941a448ab800e 0x27ec7498a5c9d2f 0xe5e14d83969d27 0x21b274cce9113ad) (w 0x344474e9b820e 0x1a7c4e94e9d800e 0x3a86006886e9d3f 0x250a141c2831251))))) (q (q (q (q (w 0x39ec2354ea38f1a 0x141467680e90812 0x1bbc2738da50a12 0x27b2676c54d0e0a) (w 0x33ee3c68cdd19f6 0x33ea30fc61f02f9 0x187a73dcb310bc2 0x26242048479007e)) (q (w 0x2a8418a850519da 0x237c46e87dd15ee 0xd7c09d894911ce 0x178c73d8a191d46) (w 0x153437784e70bd2 0x11e42f08e9288f3 0x24947468dde8c3f 0x17326efc92f128a))) (q (q (w 0x1a1c413880d066a 0xbec41c83970ea2 0x10bc40987990f4a 0x2a5c09d8a190c4e) (w 0xe6c1f2439791ea 0x11c0be833903ee 0x296c1cb88551caa 0x4ec50c830f0e0a)) (q (w 0x22e447387dd1066 0x237455089891b4a 0x102428480e901e6 0x252446f8af70a0a) (w 0x153437784e706be 0x12c4426859713f6 0x2a8428289890812 0x252446f88dd15ee)))) (q (q (q (w 0x187c50c8ddf06be 0x153437784e708f2 0x17360cd80d488f3 0x2a8418a8ced0815) (w 0x252446f88dd15ee 0x1c142738ac706be 0x24e4749840b8a9a 0x17dc2fd85ed0bc2)) (q (w 0xd9430c447988f2 0x187e3c68a1f13ae 0x1a1e07c878d13ad 0x187e23c8ea30c3e) (w 0xfa4413c7451635 0x20e64968e8d1d16 0x21565e381e912d5 0x38844e74ac781f2))) (q (q (w 0x2b1c2848af711be 0x1bbc2738cc51072 0x20e6141854d0e0a 0x165c3be83971d3d) (w 0x275c4b5884d0782 0x3cc07484090962 0x1424282898901f2 0x2bdc55088b91b4a)) (q (w 0x239c46f88dd1066 0x286449c835f1292 0x1c1437784e71072 0x187c23c85e10a9a) (w 0x3e45b68e20872f 0x1bbc4e2892f0c3f 0x276430f89449073 0x3e44e74ac78dde)))))) (q (q (q (q (q (w 0x274c12d88fc96db 0x1b8434f869518d6 0x270c1dd8e8b0efa 0x2bdc45c88df1c42) (w 0x102c5b6850910ee 0x17b42fd85f71272 0x11e441c8ac7072e 0x153438286ef09ce)) (q (w 0x37144bf43978bc2 0xe5c6e184798f1a 0x5cc74688cc93a7 0xe5e1cb89d31cf7) (w 0x274e17a83591339 0x3a7e1768b3b12ed 0x115a752cdc512d5 0x27ea753c4b10956))) (q (q (w 0xe5e1cb8ea999ba 0x2972755c9d30465 0x3abe5408ead8f1a 0x19b45154397872e) (w 0x2bdc759c3151d63 0x226432c8a529d6b 0x3ad4442866d1456 0x26cc2738e93028e)) (q (w 0x2a541f24eb58a9a 0xfa275bc3eb05c2 0x2b4444c4eb98776 0x17b42f08eb49d77) (w 0x9ac5eb4397872e 0x2f5e4ed815913b6 0x38c3c68d7114c9 0xd7c67d4eb58506)))) (q (q (q (w 0x1e3450f89430c32 0xe5c59885e11d6a 0x3ad6392895899f7 0x38c75ecd7114a1) (w 0x35c45334ebf8506 0x3afa761c0e31d83 0x3a4a75fccfb072e 0x237c4a4893906be)) (q (w 0x33ec75f850915ee 0x17842a686ef09ce 0x3afe1768cf299f7 0x24e4343c6871d45) (w 0x2c4554ec599f6 0x2db476248ab801a 0x24ea343ccfb0d0e 0x2742762c2830cc6))) (q (q (w 0x237c7628e210cc6 0x33ec343850915ee 0x1c1437784e70506 0x26ca343c3970a9a) (w 0x1ac42874cfb8f1a 0x26ca762c3c10efa 0x178476289690bda 0x268c07f894b044e)) (q (w 0x33ee67d89be9d8b 0x3b1e4e780ff1d29 0x294223cc5ed08f1 0x198c4f34ec98cc6) (w 0x3abc23c8ec89d97 0x3aa41cb868719f6 0x1c841e28c9e872f 0x87c16781f288f3))))) (q (q (q (q (w 0x37fc0aa83cd15ea 0x119c2ff41f38e42 0x2f244b6421f88ca 0x2672167c94f198a) (w 0x33b4399889110e2 0x2bdc55085050a5e 0xd7c4a488df11ba 0x1bbc27382cf0276)) (q (w 0x3a2c50c854d0e0a 0x3a407980e30e7a 0x351a167c7491076 0x274c46f823315ee) (w 0xb3c07c892d19ee 0x28642a686ef09ce 0x2cd2167c73d1d16 0x1d2441d835f198a))) (q (q (w 0x142457b88df1292 0x17a42f182cf08cb 0x153437784e70bda 0xb3e2f083970506) (w 0x1a1e39e8e8b13c9 0x38c75a8c7b10a9 0x17dc205473381e6 0x20ec34387330bf6)) (q (w 0x24e2205c7490bc2 0x102e205868781f2 0x1d2441d835f13c9 0x237c4a4873d1d16) (w 0x1534377850915ee 0x1784167840b09ce 0x2c6c1f042cf872e 0x874399cacb0817)))) (q (q (q (w 0xca44b282450606 0x215607180f3065e 0xd7c4f782ed1a79 0x148c4ba88550c32) (w 0x25145638a5d1446 0x153438284e7059e 0x7a44ad42cf8506 0x27420f4cd7112f2)) (q (w 0x3cc07c81e918de 0x1cf414180e30f9a 0x139c2f684650bda 0xb3c141854d0dde) (w 0x3af45b641e9872e 0x32ca232c0e31272 0x37441258a951cca 0x38841af8e9913ce))) (q (q (w 0x2bdc46f89491076 0x3a2c0f484650a12 0x1c1437784e70e7a 0xe5c3a485e10a9a) (w 0x25220f4c2cf0506 0x27bc57b835f11be 0x92c7618bd10a12 0x7a44a28a67158e)) (q (w 0x1bbc2738283059e 0x2c6a0f4c54d0e0a 0xcbc1948b470606 0x11966788b34859f) (w 0x1f36003800d10c5 0x3b1242ac4651365 0x2bdc28480e318f6 0x25a44a4822111be)))))))))) (q (q (q (w 0x153437784e700ea 0x88458a48718bda 0x7a423288709123 0x21561cb8855072e) (w 0x21c61108b211381 0x2c6a4b6c52312ea 0x25e61f583e50762 0x7a442a896d14b9)) (q (w 0x32c42048e4883d3 0x25244ce88df0f3e 0xbcc125835f13fa 0x2e14194832f13b6) (w 0x27c407180f701d2 0x153441c892f134e 0x3a2242ac4e70e0a 0x27c42f0861906be))) (q (w 0x27ec49788550bda 0x18661cb81e91412 0x35b242acd811949 0x2c6442a496d879e) (w 0x282439e8cef133b 0x13a3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(16,124521868339641412000743429),(17,792726454290980997),(19,959372835650085017),(24,896324638145159302),(26,4138096883630202113681146359382149),(36,130868802688602808906743815),(44,9076798002144061571207),(55,7969714099905612619911),(58,1376313),(64,614082944839078682571887001748),(72,62871706577752443885592712),(76,1148557009710604447),(77,1067447680156934276),(82,9961593115210722435078),(83,435807185773826451725500874887),(84,4422080338314117699579800034803847),(99,7674638256168252850309),(106,130869245464505973024653331),(119,14942159953224739758086),(129,144295177574126863061208438789530416365572),(165,212945636025492529259076435972),(184,2096542207671053905721006649448592403062715895584928088068),(186,2353014560200310512591923113656340),(193,8458014898232611803967973937848373),(212,9224371956933029240979),(220,160630060596891669320068071977207424327702),(222,762599173791374336295316987924),(244,3914817050968589488629801011552320),(249,631416522170802079404072837268),(259,711654512695975969),(264,77077544414117043620905126),(271,12913288357932668919838),(281,15089819494550180372486),(282,1148557009173881015),(283,972894631593811989),(284,16980345005),(288,255046176716743414041964478484),(289,1315106069726666756),(304,32038674285319895036256262),(305,1324114368627269638),(312,1040435979809603759),(314,74357424264358147099312296),(321,756688308402839637),(322,1806001728584532012),(326,12483674284),(330,484581366350121286672230124211884259655716),(333,13134604253569890099245),(336,139102986313902),(342,13208400238163695902767),(343,7261870196598766907686117230108710),(344,86441664311034065799340054),(345,65289853518031261835501716),(347,86441664302022468498087962),(349,140202497507424),(351,126941269622481847775969294),(352,307041168638452088749129302044),(354,9408965512751396298927),(359,1148524019999645844),(363,143615855595693014157250052100),(366,9150454357554480742416),(371,14647012062339038109700),(382,2630018293968935261291329570106953346507667368187053416468),(383,2515281263158786803703400460992540),(389,2821354639031923669809148285920616430732296220),(394,102762421323925919114084425),(396,11363464596172608667668),(401,1108016912255041711),(412,11437260579666835849238),(416,11437841544018766643222),(420,104465886920854),(424,17614299407966004495187798652459606020),(439,15053110685878018875453),(442,126035017979635242799349786),(444,17115859209289541455071325853751853129),(459,5111479217584038043642688837427264),(460,93091014645394101443600404),(473,1416262034386604008937141259436601457500397593),(474,140204712829085),(482,140200551833772),(485,1148557005482770607),(488,631425893670432554441829171358),(505,93411990645485930672305946642319128694682316070740588823141585301981364658182),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(517,869299194170777760),(519,247610980104290664207699984388),(522,8449599694789079015572),(523,8117540287063193264261),(527,1026932878649892996),(529,47153641555681391724101660),(536,12027664488512367419398),(537,990897479594508352),(539,8523368657784919367830),(545,126450616000608),(546,963883583378350214),(547,1035941177416278150),(560,102762421323924269040902169),(562,140204712665257),(565,15053020595190753755202),(567,112709740839044),(569,9335183005420361162902),(570,113809252466820),(572,140202632208556),(573,120406322233476),(574,846789373845037587407613386777),(575,1121518367436087446),(585,126035128835749417312296977),(589,16980222149),(591,108313439240333),(594,1842008532686258180),(598,13208400238163494838351),(617,9371972920119111884869),(620,24483625863555102776827908),(632,15052948535398095282194),(638,106115624149152),(639,981902380739747986),(643,12544200349672429617172),(646,7707625167042179892444456842395668),(647,1148524019664027807),(648,2576153250166027710283027342082068),(661,12617996333166656798742),(664,10367493556174091501590),(670,999917878962077846),(673,762606125262424593148619759641),(699,16711868617),(702,977347095474798616),(712,120954735788128),(718,1270082716897075218),(719,126035018123768025208995866),(729,119688268305299409180672066),(741,959366238378991749),(742,1072080858845255452864521863187),(751,1967626492090138552565161053650966),(754,119688342092277903713206338),(755,1148557009912316094),(760,124825649622825824359596054),(776,139652943757470),(778,31133566489239492302766102),(780,3083238257218871001247963708825664),(781,2353026939601072314788595049725972),(783,2454463750953366837139804179046425),(788,1040435979809554582),(789,15436906723),(797,1148555360443670750),(798,138546988916832),(799,138549740183617),(825,1603345246199783492),(827,767558489734897463723427094553),(828,7083837984370923372568),(829,693273020434127527614594883604),(830,999917878961823879),(831,12148162693),(832,693273021504043199033845661704),(835,684599925623136277),(836,1639378441399271468),(843,314470321470415540720478142508),(846,1648386740299874350),(852,1144045712428351662),(853,9076770979996407218326),(861,11437508280944943357974),(866,102763085514801162939441172),(868,136903694549118),(870,2576138397605860767789380566040598),(874,130568490055422470280331314),(914,869283249305419806),(921,7121280976551920533663),(925,14905536733288342437946),(931,9076816018191838306482),(941,2096708343687157076980366556645598685327418915267044098068),(951,1139548161255473204),(958,140203706269886),(959,9298185943824139460677),(972,1751936540138848260),(973,16711483494),(974,1769950938648330244),(975,1787965337157812228),(976,314471832406338143370275766292),(977,1062178850868946647605405974547),(978,1823994134176776196),(979,3166850113202627131669033295454382120826470417),(980,9924825742699498405954),(981,1751958533056086060),(982,126034501646459158531842116),(983,3514653),(984,3547445),(985,124825944559043676800860182),(986,1769972931565568044),(987,21763099804354644795244548),(988,3252489),(989,1143995677668720692),(992,76170370389032406965518484),(993,3318031),(994,3350799),(995,3481873),(996,3547409),(997,128452426897000134244352014),(998,981897982156013702),(999,1544801198480728120),(1000,93696104843582412694151187),(1003,3449113),(1005,3514649),(1006,3547417),(1009,3350811),(1011,3416349),(1013,9371635122109512581172),(1014,3547421),(1017,3514655),(1018,3547423),(1020,3219749),(1021,139104060407987),(1023,32040297616812779986280454),(1024,3252519),(1026,14499618272979467206722),(1027,14794766178158820032578),(1028,1783483730447679532),(1029,14942340130748496445506),(1030,1819512527466643500),(1031,1842030525603495980),(1032,14757800630218742456338),(1033,126035018231867610875183154),(1036,136354877857879),(1037,14757962780698666025018),(1039,2531609),(1040,3449141),(1043,1148555906642223273),(1044,62870636653085369849487502),(1046,3449143),(1049,3547447),(1051,9408830375071331418176),(1052,31905123108936984553012606999217193024),(1053,869278299422949400),(1054,3187007),(1056,311992928795602618697247981598),(1057,623987674226953477861527462021),(1058,26296534901074886576562205),(1060,3547457),(1061,14499708363666732302394),(1062,2555846082366163931527589801771038),(1063,9408947469215358926998),(1065,76169447894168094276288566),(1066,9408965512753543741599),(1069,3449161),(1070,3481929),(1071,3514697),(1073,92368775725188),(1074,9371815253445391384600),(1075,14610298737421724516418),(1076,900800198816596040),(1077,981901280825409620),(1078,864771401797632064),(1079,1134987379439861884),(1080,1144020418895749246),(1081,1143994578694602878),(1082,963850593599782998),(1084,3514711),(1085,3449173),(1087,3514709),(1089,102762421346446116274118676),(1091,9335183005420965167254),(1093,2089306092920198438527284512342038),(1095,819735405523927094),(1096,869283249036443676),(1098,140204712976606),(1100,103366958002694580072947734),(1101,981897982155882520),(1106,3514721),(1107,80273342496864),(1109,981897982156111924),(1111,1022569605757963434225983496247),(1112,3449189),(1113,3481957),(1116,3383655),(1118,3449191),(1119,3481959),(1122,37480722203628425615786028),(1126,17114341536),(1129,1139531116745236680),(1130,124826092412252981700476978),(1131,569517707998579924663146971289),(1132,7084373967159050666048),(1133,1134992872366907445),(1136,102763306749625409194074141),(1140,3434472669205577010997255577311419462680887300),(1141,1117012568181407864),(1142,887309742174822532),(1143,9150409303414520447096),(1144,93694961046367352297766943),(1145,103669742742809814099181590),(1146,3416445),(1147,959376134184804486),(1148,9076667379610442629270),(1149,3383679),(1150,13208400242012121243686),(1157,846786653540582525608260788249),(1171,140200685854865),(1176,93696437038111870624899103),(1178,17114833116),(1179,977398225181523992),(1183,1148557006153646104),(1188,1693419986183954488),(1193,299617156065637860177178992660),(1203,968374537145360519),(1206,140202632143007),(1208,711649014467035166),(1210,1144031963700273247),(1212,106115154387104),(1217,29319587378422851043532808),(1218,93696104744499372198453273),(1219,12101501001654058819601),(1220,103366404595866019574505497),(1221,108203214782563297228677193),(1222,1148518522240204950),(1223,9335052369689984811038),(1224,140204712902839),(1225,36573474445607390108893204),(1226,77078171553884201188122744),(1227,1130524467044843668),(1228,65289927250955013417255044),(1229,1148524020133765273),(1230,77078245372368099285917844),(1231,1022566885453503851782761398294),(1232,100617462063273),(1237,123314344747336099095494722),(1245,881501563836122166201543983108),(1251,136903493222486),(1256,626464762345755994276282482752),(1257,933443362874238885030605004807),(1262,125358553636981),(1264,8006706667240404090934),(1265,136353804632183),(1273,819754096348635193),(1281,981897982156210240),(1285,824258248953766021),(1286,1144052852139696193),(1287,4464535452037144838166),(1289,981897982156251301),(1290,138553766912117),(1291,616563660990074482535658275016),(1292,67),(1294,1116972980930379896),(1296,287228385649131817761157406740),(1298,74357129233564152391721113),(1299,977365239832674376),(1310,9408965480315199152285),(1316,981902380337037398),(1323,119860593524832),(1328,12953567377),(1337,1148555360645005502),(1339,1062179152141161841785389129750),(1341,9408839397120100843670),(1345,609136019684333933426262737063),(1346,954873080286290009),(1347,103366958043230825345597513),(1348,103366958043227526810714191),(1349,9335169515514951041052),(1350,139646366326880),(1351,99517144998021),(1352,103367511432038939215175702),(1353,6383316631413488566420),(1354,140200686117036),(1355,3416421),(1356,1906764406486890619787100750528520),(1357,12618009843414641926169),(1358,11363577188362450542617),(1359,9408812373322977894598),(1360,3383639),(1361,2810185),(1362,3383607),(1363,19607897943394122334570776875350802452),(1364,2393542236369772647757286555721750),(1365,30225580658762184805892100),(1366,693272719272588296476533399572),(1367,140203706269907),(1368,106115154313361),(1369,19608019702233996569353263451172159508),(1370,84931392682915844300881942),(1371,56830784658964547859598668365763633174),(1372,9335115471769868869780),(1373,93696104730989123407880214),(1374,93694961032856553415680031),(1375,140204713017564),(1376,841837009925958029095454613524),(1377,9408839395470833500310),(1378,1148536116774953113),(1379,42206640076271593836089190234651795538),(1380,11363568183911840456729),(1381,106115691282591),(1382,7969862721992052097160),(1383,13208400242012121243718),(1384,2810197),(1385,2531613),(1386,140204712960220),(1387,869283249036984350),(1388,77076142159802075190575246),(1389,65591346981561035033682073),(1390,103669669072943054303297556),(1391,36573474423088291454156820),(1392,1148544913472061599),(1393,977365238222078024),(1394,13489864800),(1395,8053850184),(1396,623997346740324037168890609694),(1397,2941271),(1398,9150539889658148102169),(1399,58336500535054879513034782),(1400,1148518521434792086),(1401,107598678045237394344058916),(1402,1148518522240098454),(1403,3416405),(1404,103064505213886385210654752),(1405,139102516584605),(1406,105559827742784),(1407,8006751703236677795904),(1408,11363739315200122454036),(1409,19275672069133640936976286897315938316),(1410,968378385771675798),(1411,475424290120230358746497728542),(1412,2793757),(1413,19275672131039408277628379748389519372),(1414,2454411750822624829774249354067988),(1415,1139528917520589001),(1416,17114833132),(1417,8191327264457543041159),(1419,106389051204313616998465563),(1420,16577372308),(1421,106115355779241),(1422,93696104703966975552249871),(1423,7969952819276588228756),(1424,12953395360),(1425,9150274193224595308596),(1426,16980418780),(1427,16980476083),(1428,262470492037476332793191841836),(1429,136350717157473),(1430,9076622340864785694855),(1431,16711876791),(1432,1144052852273913953),(1433,14295670931),(1434,12953567401),(1435,968384434159108228),(1436,99517413531796),(1437,1148524019664019609),(1438,4462528775742927683232171244814364),(1439,3088693),(1440,990910129817165977),(1441,1148522370866495638),(1442,855784545856962695),(1444,37480722203628425615786021),(1445,139654620700759),(1446,16711868629),(1447,9335025395928627650708),(1448,99440826839572078282842180),(1449,3416373),(1450,16980287693),(1451,16980222109),(1452,84931318742799567664070676),(1453,2793781),(1454,1785062519713513864012229450694676),(1455,977365239832690760),(1456,2924885),(1457,4650168178185767948605416452004964240816775205),(1458,855784546259771542),(1459,725165861937872960),(1460,725165861937872926),(1461,16980344941),(1462,810700715189280789),(1463,136905774923902),(1464,762606126775057607192802918405),(1465,7969961814377993674887),(1466,9335052421375286984858),(1467,1148518522240155798),(1468,1107986124788383795),(1469,102762974708232081482604564),(1470,17114800344),(1471,1144045712428294318),(1472,36572293687334791498874900),(1473,968374537145335958),(1474,12282405012),(1475,103367622126017478889357334),(1476,106114684526745),(1477,3121509),(1478,7969754636151019479173),(1479,93091568128783305247465492),(1480,1148557007630377150),(1481,1148557009711120606),(1482,93696104843579114092019731),(1483,252563344724350999821138575364),(1484,93091568025198314727579684),(1485,58035117630345624288477208),(1486,12953444519),(1487,103367843486943064869191750),(1488,287232617885746262628010369032),(1489,93696104730989123407880230),(1490,16980336797),(1491,12147990675),(1492,9408695262137929769110),(1493,100617461932165),(1494,9335160511064878760114),(1495,102762273731957281459183645),(1496,140200686051497),(1497,8412616123095850721344),(1498,103366625961301253502320695),(1499,841837009926003066741935742996),(1500,11474298200596664598550),(1501,140204578291884),(1502,103669742715787666243502102),(1503,232759326963731764562383650841),(1504,3088695),(1505,16711483464),(1506,990910679573217413),(1507,810733700538114069),(1509,7646755650474334818982092440109076),(1510,8412616117598292582454),(1511,767576928141074380455393091609),(1512,12282405028),(1513,16711680064),(1514,11363577185613537116185),(1515,631407454710574064277085667380),(1516,99515735212086),(1517,9408979013654204031144),(1518,93090424309049696622772249),(1519,314463369482712331315556114457),(1520,1785050137593111554417577196421128),(1521,99437395542479395497345032),(1522,756683907134595081),(1523,105564391596129),(1524,864776896871931929),(1525,29319587378422851043532822),(1526,215427259092119380839597547540),(1527,1785067471473744751977227037753366),(1528,19275672138467955724196192034754838548),(1529,19275672138467955724088101795205906440),(1530,1139540462325563548),(1531,869299193499607185),(1532,864791195288018969),(1533,1126004372998119578),(1534,93694961046367352297668639),(1535,1148557009711120574),(1536,6715326459403781218327),(1537,139649251811393),(1538,103367511405016790554009622),(1539,693273020434118520414937350149),(1540,99437395542479395497361416),(1541,1144031964371361887),(1542,9224480046622218576019),(1543,9297978755151536250903),(1544,549710667369995835210221011076),(1545,108314043252870),(1546,8191327264458348617881),(1547,7084252354570109820981),(1548,972895731307806868),(1549,136903493329049),(1550,13134604257418382041124),(1551,103367843513964111937658905),(1552,693273020434118519865450110998),(1553,1139547610292093109),(1554,7822122132367738052740),(1555,140204713099457),(1556,140200685863057),(1557,103366958029716727928528918),(1558,102763306749625409193877524),(1559,2150128559605231334346751075393563),(1560,108505778332911723763974206),(1561,693273021577870709375000322056),(1562,972895730301067411),(1563,9150553435095270719608),(1564,2393611563733162676467502080507924),(1565,102762421305909871135719444),(1566,6896583826352857004366684597256212),(1567,58035006949893827085934615),(1568,272377941729657552404193001494),(1569,125356876406952),(1570,2393596711172995733988151103373334),(1571,1022574139561868918658238586918),(1572,12654862791468833603592),(1573,9335079428127093751968),(1574,12953510048),(1575,107603732813436197781938244),(1576,12953321631),(1577,389300641935207681905832873525591345864708),(1578,1107986125592780823),(1579,972894623742074901),(1580,12953313425),(1581,16845807764),(1582,139102986346644),(1583,841875697950393032850553847876),(1584,886468435639804848163634208775),(1585,139650191532151),(1586,13909268418326325411862),(1587,262468981064678267941168398340),(1588,12550840484),(1589,1148524020133937318),(1590,1144050653183541345),(1591,16980590821),(1592,462803294968600701273900144005811613515780),(1593,12148047893),(1594,139104060088484),(1595,56497220306621171344277607955120693330),(1596,693275741697817796392014520342),(1597,1139516820744831124),(1598,139653278539876),(1599,12101951369863938777096),(1600,968391031027835033),(1601,139654889152609),(1602,1148518522441531542),(1603,13208413748962578186278),(1604,13208332683068834390054),(1605,1148524020133961878),(1606,1148553160883183793),(1607,9150485846462082768921),(1608,954848893111279751),(1609,12654997915952208199718),(1610,1906761930002459846718472539512863),(1611,7969952822021810364549),(1612,1148557009710751927),(1613,846786653983331405525146026057),(1614,869295344537821334),(1615,1148553159809417388),(1616,12953428128),(1617,1130533264211607716),(1618,9408947485157673500831),(1619,125355601207437),(1620,310372082434174708282176697775766365151372),(1621,693275741697858329887904022548),(1622,12544222866020157857817),(1623,9076798003793396162710),(1624,126037194871093920126378052),(1625,1148557009710989502),(1626,1139536064815734952),(1627,9261373529272213880982),(1628,19275591001400993670946697155134767124),(1629,1148555360442638431),(1630,93696104730989123407650835),(1631,102762974748767778006278212),(1632,1148557008100319422),(1633,8458066897759923977738387414466597),(1634,869299739899117598),(1635,693273021504043187489376247827),(1636,77078171589914098054824056),(1637,77078356169944825700270200),(1638,157906306158329487247986210662206088093716),(1639,7646760601025529179849719768604697),(1640,16980345019),(1641,1148557007630377119),(1642,9408812373322977894601),(1643,9408979024651333779576),(1644,9150589481488032718968),(1645,12618036865012607426579),(1646,138551350992993),(1647,1144034165945630846),(1648,53199119357155448965939336),(1649,869295345208918175),(1650,76774722469722402436710526),(1651,106114684551231),(1652,990910129817329812),(1653,614083549412826601206813065336),(1655,17114833069),(1656,140204712665279),(1657,1148524019664019613),(1658,28317776302989068642133190450579977017154502541316),(1659,13872496542762075086901),(1660,1148557008100057247),(1662,250093509127236798688449036308),(1663,1148524020133937302),(1664,13208400238163494363143),(1665,2454463750953698923570775552622628),(1666,36573991003988746660413476),(1667,32519705020853701535729796371318526202652731490348),(1668,12839492374438441771036),(1669,113944505377854945593819144),(1670,2454463750953219119042885543182344),(1671,9298028295846949232737),(1672,1148557007630295199),(1673,9298163434072474353694),(1674,76773910781469505353924624),(1675,13134604257418516668484),(1676,13134604253569554685988),(1677,16980345011),(1678,1139531664151838868),(1679,7221379653189284182040435957055565),(1680,140203236507838),(1681,13208413748962577801223),(1682,990910129817288852),(1683,881489781753175890966942031940),(1684,108312969494662),(1685,9408965501757622247602),(1686,1139546510713069736),(1687,13208413752811003355174),(1688,968378385771700374),(1689,76170185763930494244798588),(1690,65893578449967793822720146),(1691,8043748802220925706372),(1692,9408947485158948462749),(1693,106115154444463),(1694,106115154444447),(1695,7969961829224622252167),(1696,76166975773704256911294488),(1697,30830043577577798159613956),(1698,9076798001594171441302),(1700,129660762420795607546511374),(1701,1148553159809441964),(1702,16118674481697025846734401984172007432),(1703,1148548761762930847),(1704,99135643847059385736036357),(1705,117110270763165),(1706,106115624067217),(1707,1117012568382709880),(1708,68916741670855888258367620),(1709,16980418747),(1710,1148557008100319391),(1711,16980590765),(1712,139104999653550),(1713,77078097816453000413569202),(1714,9371914347487110922366),(1715,2941239),(1716,9408947485157740609695),(1717,12953534641),(1719,125731864331660682236395552),(1720,125906229469332),(1721,15385107034410947723332),(1722,12953321617),(1723,107598678076771388835373133),(1724,1144036915731349662),(1725,8117490718327281189009),(1726,1148555360443285679),(1727,140204712829133),(1729,117110136520861),(1730,8154420255614295228580),(1731,140204511650014),(1732,262463237744553761983627837444),(1733,1121515618589900952),(1734,102763306749625409193877529),(1735,108203214751035350655295561),(1736,13134644785966536564809),(1737,1117002665260949529),(1738,1652857348336697348),(1739,1067478469435760772),(1740,93695551342177711003418671),(1741,767558491468895913001336619015),(1742,9298059812248247607377),(1743,1765480330611507246),(1744,1148538315999994054),(1745,15089828501747556081668),(1746,102762421323925919113617413),(1747,824242854582845536),(1748,16711868569),(1749,16711483492),(1750,12953264273),(1751,93090424349583742737989661),(1752,3088737),(1753,17114833125),(1754,1148557009173799084),(1755,139105000005852),(1756,140200686051488),(1757,8043649699386536173714),(1758,8523368657784919343254),(1759,106114214764697),(1760,139104999710880),(1761,138549740380257),(1762,1148524019194257561),(1763,7969862721992052097172),(1764,1035950523265114246),(1765,7933005268139210096788),(1766,4990042280206309504225034221305990),(1767,140201625632927),(1768,140204712960173),(1769,103367622112502831582208031),(1770,1148557009912447198),(1771,126034095759538893072277533),(1772,140204712665271),(1773,5030572427117177516946135622762616),(1774,9076770979996205965462),(1775,5608377704741605720088),(1776,140200685854873),(1777,136905774579814),(1778,215427259092119380839597580313),(1779,628947896938632791211470209174),(1780,767558489956258394258014412822),(1781,93696104730988573517668377),(1782,136905708183705),(1783,1906764406487444022121956890583060),(1784,93696437024583479422345241),(1785,8191327264457945718919),(1786,1121518367436087431),(1787,19608019637851744244579809760379093014),(1788,9076770979996205637767),(1789,693273021061321329719944331281),(1790,9335025395928627650713),(1792,1130525566757953671),(1793,93091568025198314727579668),(1794,262470492037476332790507159556),(1795,9076798003793396162695),(1796,1648386740299874343),(1797,13208620922791908884550),(1798,99135496273114493245530180),(1799,1148524020133838998),(1800,1040432131183288470),(1801,1144036914724708510),(1802,117110270763161),(1803,9408663734191356371094),(1804,869299193499590801),(1805,1040435979809603750),(1806,886453928529969478109955014662),(1807,933442456991602956602330890262),(1808,13872496543861586698265),(1809,1022566885453503855081363529753),(1810,792726454291046533),(1811,999917878961954963),(1812,2454463750953219119042885543182356),(1813,255046176938117856474140295190),(1814,83571407527960),(1815,74356907868128918665355417),(1816,139653412757623),(1817,107598678045244541303857188),(1818,140200484135007),(1819,103367511432038389324652566),(1820,869295345141883030),(1821,529893651406141811864989008023),(1822,19608019702233996569393809042360705044),(1823,17114833101),(1824,11474406299083423367206),(1825,106115624067225),(1826,103367511535625029246705686),(1827,140204712976574),(1828,119687567288493311217205314),(1829,693273020434010430175254290440),(1830,17614096571487847391846150224063021060),(1831,11437373172956055117849),(1832,765073542712670575809599315990),(1833,1022566885453503851782761398297),(1834,56830784658962734433836142835762536455),(1835,15089756444154457636868),(1836,846786653651262990050518294547),(1837,7969961830870668173448),(1838,7969961814378463568008),(1839,3062943467308501015646777483927572),(1840,17614096554156082120668585983862038572),(1841,968378385771577497),(1842,16577372324),(1843,1035941177416278183),(1844,7969952812676565639318),(1845,1035941177416278159),(1846,10404369016175280226331),(1847,5030567484122175330022912754393238),(1848,614082944839218294160335487112),(1849,13208400238163494690863),(1850,7969952790685863182469),(1851,9076798001593164652694),(1852,2454458790730544387276825493184532),(1853,1148524018119999518),(1854,1148557007965159520),(1855,7822243745500931227794),(1856,3791284591385592259339281184908107224923029508),(1857,9297870650066969813079),(1858,1148557008100139191),(1859,77078356079876674463203382),(1860,77078356052838581608562718),(1861,1148555358832697527),(1862,869283245211238424),(1863,558498586435379254),(1864,76472749255711228795732020),(1865,999868392951775286),(1866,869283249036984348),(1867,855784545655709831),(1869,58035117751989548841205824),(1870,8043708269823003770934),(1871,9408708765238954819614),(1872,76170370343991457789018236),(1873,1134990677102043160),(1874,77076142254385913701761054),(1875,12101492002701879877700),(1877,556764594606346156172630690334260349804565),(1878,139646433468537),(1879,139654889193593),(1880,11342184520),(1881,841850307556612004051033956434),(1882,869283245211238428),(1883,140200685936800),(1884,1148524020133920928),(1885,103064726547790922779271190),(1886,815244451219538016),(1887,1148524019194257565),(1888,9371761233895671971940),(1891,58337312349436052207476757),(1893,100066900344886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac20483ff15f9 0x274c57b82330a0a 0x7cc4ed8cf711be 0x271407f89510432) (w 0x1bbc27380e313a2 0x28244d389f10a9a 0x27f4313863283e7 0x399463786830476)) (q (w 0x21544ff873d1622 0x33dc4e28cef15c2 0x2bdc45988df1d12 0x139c0f9850910fa) (w 0x282439e854d0dde 0x17a42f181f392de 0x7a41cb85e10bda 0xc0c1e843978c32))) (q (q (w 0x26465243ff8db6 0xcbc36d83ff048a 0x27ea30ccb850652 0x38ea0f4c1e9072e) (w 0xc1c1be834b03ce 0xe5e3908ba9051a 0x279e2a684e71d55 0x14ba4f8cd011c39)) (q (w 0x7a257ec4a5007e 0x2bf46194b158f26 0x139c1b380e9026a 0x14ba57ec54d0e0a) (w 0x51c5fe87d11cae 0x2d1e426846b0742 0x2f26003800b1d41 0x7a45fec78f14b5)))) (q (q (q (w 0xf1c1464c33962a 0x2db65b6893899db 0x5940af8a8f10dd 0x25da67dc30115ea) (w 0x2676677873d133a 0x29726a3c4290a5d 0x17842fd8d6d933a 0x2d1c2fb8d6c9b03)) (q (w 0x23744198aa11b02 0x2f641ae894911ce 0x153438284e701c6 0x286461981e90bc2) (w 0x2d1e204840d162a 0x237c4a4835d13c9 0x2d1c2848d6d95ee 0x7a42a686ef09ce))) (q (q (w 0x189c31a4b47962a 0x2d1c6b685049b03 0x7a42a686ef09ce 0x3b2c4d24b47962a) (w 0x27046d989b49adb 0x2bdc28480e31d7a 0x35b41ae894911be 0x1bbc2738b15168e)) (q (w 0x2d1e61981e90a9a 0x2d1c3c9899114b9 0x2d1e61981e90bc2 0x2f1c49180ff1255) (w 0x35b658a89e4978f 0x2b3c44ac89514a5 0x37fe2f084b10966 0x165c40986271129))))) (q (q (q (q (w 0x23c42f08dff109a 0x237445c8c330e0a 0x28644f3889d043e 0x1bbc46f8af70a12) (w 0xbd447884e70a9a 0x252447388331ada 0x2c540f48b4713e6 0x2c545a389cf14a2)) (q (w 0x165e34a877c843f 0x256244ac1491a8d 0x198c4d949f396d2 0x297210fcb15043e) (w 0x295a10fc21f162a 0x1a445ab875d0ba6 0x3fc4ac83c50d42 0x252446f8af70a12))) (q (q (w 0x2e4c65989cf06c6 0x1c842a686ef09ce 0x30cc5a3821f0f26 0x20258ac5e103d2) (w 0x29744ba81550432 0x142407180ff12ca 0xd8c4a488df15ee 0x2c544e08ac713b2)) (q (w 0x14040f48b47043e 0x1bbc39584e70a46 0x185c0f4c54d0e0a 0x25fc67d8962843f) (w 0x26241af87ce962b 0x27943e7c54d09ce 0x2134258878f1bbe 0x7a42e28a190b1e)))) (q (q (q (w 0x3dc72a84a4968f 0x1c14556817d198e 0x2ab61af81470a9a 0x1e7c07b82fd0eb5) (w 0x75c3e88339008e 0x1f7457b8aa1155a 0x237c46e88e51066 0x1f3c1af894911ce)) (q (w 0x51c2a687050dde 0x219c4f289390673 0x171450c85fb08d6 0x296c5a381e90b1e) (w 0x2ab60f485ab126a 0x2ab25a3c5ab0eb1 0x1ec4314aad843e 0x2d9c3c782ba90c7))) (q (q (w 0x1e3c4fd4b698b56 0x24d452d8b211867 0x26cc2d5895916d2 0x2da42e4859096d3) (w 0x2ab410f81e90b56 0x9b46208a52955b 0x12cc1a5812904b6 0x21341e68af50962)) (q (w 0x2da6508872112ee 0x2bf2620c3311d25 0x239c46e87dd1542 0xd9c73c894901ee) (w 0x2da42fd846b1882 0x153437784e70b8a 0xc040f4858f0bc2 0x24e44d98a11155a)))))) (q (q (q (q (q (w 0x7a42d58591043e 0x369c6424591843e 0x2f4457ec2450492 0x87c4d9859116d3) (w 0x9ac4364591955a 0x32141e280df0696 0x74c0e7832f0546 0x2ab654787210602)) (q (w 0x21325bbc26b16ed 0x17142d9846b0672 0x12c40f4858f0b76 0x185c4e743398f9e) (w 0x30ca2c8c59103d2 0x7dc71481351d6a 0x1b23e7c70506ca 0x804201840d007e))) (q (q (w 0x5e43ad852f02f6 0x16cc42687b9026a 0x142c2e285bb0b1e 0x9b4529406d89ce) (w 0xbcc3688e170c8e 0x2c844fd838b063a 0x17ec29789770252 0x1f3c03684b10966)) (q (w 0x1ec457b8aa11172 0x237c46e89e50fba 0x388419c836511ce 0x1bbc273893916da) (w 0x1644187854d0e0a 0x16ec2e489b31422 0x1e3c5b3406d83d2 0xe2e0ac8b448673)))) (q (q (q (w 0x4160828111114d 0x1b419c8b211365 0x7a42dd85c912b2 0x1b60f485bb1866) (w 0x44616d82e50519 0x1e7c3e88e6d0f45 0x279c18f850b003e 0x139c1ac89d305ea)) (q (w 0x23942a687050dde 0x2bdc47387b11066 0x1d6a19cc7e311be 0x1c1437782fd0276) (w 0x3a3c17f42fd8a9a 0x139c28584890b1e 0x237455082fd0dde 0x20cc3ee88df15ee))) (q (q (w 0x1c1471088e511ce 0x171650883650a9a 0x1ee652d85e1131d 0x1ee43e7c1351841) (w 0x2bdc55082fd0b8a 0x237447288330fba 0x38841b288e711be 0x87c508893916da)) (q (w 0xc3c0f4854d0e0a 0x25ba17ec06d0b22 0x36e22e2c8910432 0x110a3dcc9fb16ce) (w 0x1cf473e8d1f1b0e 0x252446f8a9715ee 0x256417f87b906c6 0x16ac2a686ef09ce))))) (q (q (q (q (w 0x28642c881e90b1e 0x296c4c785fb13ca 0x178417e821f00da 0xbdc1568b288887) (w 0x36bc1cc8a5307ba 0x22e4528869f0736 0x2e4c65988490f62 0x252447388dd15aa)) (q (w 0x27ec1b1838903fa 0x110c07f85c71d0a 0x2794390898f0bf6 0x163c2d585e10e0a) (w 0x296c50c859103d2 0x142a0fec06d043e 0x17fc244889d0466 0x224a17bc58f109a))) (q (q (w 0xbdc68488970672 0x15344e9858f0dde 0xbde46f8af709ce 0x23c44fd8b671d6d) (w 0xd6450c895905ee 0xbde473883305ea 0x2b5c3cf85fb10cd 0x7c0dd8eb70f46)) (q (w 0x2c0418e850b13f6 0xbdc07f85c71b5e 0x237c47287b115ee 0xd644e982f511ce) (w 0x87c4d981fd19ee 0x139c03682fd1432 0x7a42c7854d0dde 0x7e4714406d8b22)))) (q (q (q (w 0x1c141b281e9826a 0xbde1708bba83fb 0x2f4217eceb713b5 0xf0c14643398496) (w 0x189c70e43c38792 0x1b410f8a5c8793 0x87e58a89ec80db 0xb3c221cb8513b5)) (q (w 0x1d640e484228b1f 0x163c07189930252 0x264a10fc21f0e7a 0x281c42980f30252) (w 0x20ec49744239d46 0x119458389da8b23 0x108c07989930252 0x1e342c88283043e))) (q (q (w 0x20e46ec89d6843f 0x1c14273821f1386 0x20e210fc78d0a9a 0x38c2c789c31762) (w 0x164410f81351326 0xa0c2a6870509ce 0x264a10fc7930f1a 0x163c0718eb7187e)) (q (w 0x17ee4668a068847 0x108e17e83010845 0x16442118eb71071 0xa0c2a6870509ce) (w 0x87e3c9878d043e 0x9ac0b780d70b1d 0xc04645821d18d6 0x24d44f68a0712c6))))))) (q (q (q (q (q (q (w 0x16ec2d582830a46 0x2ec44e2416f8b7a 0x87c141816f1386 0x16ac49a85fa82df) (w 0x1e4c10f816f0b76 0xb841cb416f80da 0x87e1dd83e305b2 0x148c49689430e7a)) (q (w 0x108e377861e872f 0x1e3421183971d6d 0x153438284e71072 0x36e21cbc30f0506) (w 0x17fe39e85fb843e 0x187e496892f1286 0x2bbc10e865912b9 0x1e8c32c89fe8f47))) (q (q (w 0x7dc0bf801902e2 0x1c142a68139026a 0xc1c20547a389ce 0x5c2205ccc51686) (w 0x9b45ee89ff003e 0x25bc61f8af105e6 0x142c3d182fd0816 0x4a409a81391432)) (q (w 0x1f743d88af71542 0x239c46f88dd141e 0x187c07c8e2106ca 0x1c1437784e70a46) (w 0x16ec2d682830a9a 0x5bc1cb85b90b7a 0x16420b7c79300da 0xd7c50741718f1a)))) (q (q (q (w 0x1e4c0b883978276 0x322a0b7c06d02de 0x26944d38a0f0252 0x25320b8c0751346) (w 0x5cc33c858f1b7e 0x5cc2328b9a8817 0x163c75289c48b1f 0x36722c7c1731a82)) (q (w 0x2ec44e1461f8cda 0x2e144e247a3859e 0x38c3d187e393b6 0x20e60b889930f47) (w 0x275a3d1c7a302e1 0x1f8a426c46510a6 0x21345eb89c51d36 0xda441a879d0022))) (q (q (w 0x142457b88df1292 0x163c0a2813f0f46 0x139c3c688390252 0x5cc50c854d0dde) (w 0x2cf475b414582e2 0x16f40b986790816 0x5c40a285ab0b76 0xda65d8894e828b)) (q (w 0x89c17ecc4d05f9 0x19b44fa436986d2 0x189448a84d70817 0x163e4a881f7044a) (w 0x19e60c88b8d11b1 0x19e43d1c66d0b09 0xda44ed89510b1e 0x2a8407180ff113e))))) (q (q (q (q (w 0x283c548899300ea 0x1c1439585230a02 0x218c2c2458f8a9a 0x89c0c78191009a) (w 0x14245d780e31296 0x237c1a4830915ee 0x252439083bb109e 0x140403a89a5134e)) (q (w 0x1bbc39584e70a46 0x1e3430f404d8a9a 0x135c33689de831f 0x18940c78dd91226) (w 0x228417e81f70456 0x139c1b48baf15ee 0x130c307418f8a9a 0x2ea217eccb317fe))) (q (q (w 0xde44fa4585878a 0x139c331866d13fa 0x19e62e98a028c3f 0x63c32c861f13fd) (w 0x15342c78129009a 0x269c4cd894a809b 0xda61b4818f934a 0x2eca2c7c691157d)) (q (w 0x189c0c1861f8cda 0x18b4273865913fe 0x1f8e2c785848307 0x283c54881831109) (w 0x1f8c094854d0e0a 0xda450389db106e 0x16ac2dd85bd031e 0x2c2026c145009a)))) (q (q (q (w 0x7c42c684c50016 0x10240d3886715b2 0x31bc18582df1ad6 0x252c5ab892707ce) (w 0x268c4db8baf1512 0x26fc39e8c7b1c8e 0x38c00e879f0f1a 0x1bbc27385090a0a)) (q (w 0xf045508a190a9a 0x764d389690442 0x16ac2dd8935137d 0x5040a48af7003a) (w 0x237c46e8129028e 0x13403a8949141e 0x272200ec06d02de 0x189448884d70cda))) (q (q (w 0xb3c75b81f70456 0xd6455080e3113e 0x1c145078a911326 0x371460740b18a9a) (w 0xcc405884650f1a 0x18bc1b788d48163 0x89c75b4145894a 0x16f449a89630307)) (q (w 0x13405885ab0b76 0x2c600e806d02de 0x2bdc28286630c3d 0x1bbc2738a91110a) (w 0x39ba0c7c54d0e0a 0x280a185c9510b8a 0x2a221b4c6050c1a 0x163443b81f31542)))))) (q (q (q (q (q (w 0x38c2ee89ff0a12 0xda44e8893515c2 0x25bc2a686ef09ce 0xc2c0da8cdd19de) (w 0x1340c78129028e 0x5bc00e80b100da 0x38fc28085230e56 0x2020f9c0b119ba)) (q (w 0x2ebc07189510b8a 0x33dc46f8af70a12 0x148c28081f3138a 0x1534377872b09ce) (w 0x2c40c781470252 0x1b40b7804d003a 0xc745b88144803b 0x281a026c50b063e))) (q (q (w 0x742d585bb126a 0x2c007401d8162 0x72007c007001a 0x209c1f1401d8f26) (w 0x27ec1dd8979043e 0x2c614189e50a46 0x3adc10f82f707c5 0xc041dd8c6b04ca)) (q (w 0x2c600e80b0828b 0x2c40b7c3971271 0xcba058c01d00da 0x264c071818f95fa) (w 0x27ea0f9c17113ca 0x27940f981291916 0x63c0c08eb683e7 0x44c556418f9916)))) (q (q (q (w 0x1724219421f96ce 0x27940c7821f12a2 0x5c44e781f30b56 0x29442018a2a82e3) (w 0x2bdc28286630cda 0x1bbc2738a91110a 0x27ea0c7c54d0e0a 0x63e0c781471d3e)) (q (w 0x296c75b85c91d29 0x63c4fd85ab126a 0x7405881711366 0x2bd44bb40b180da) (w 0x24e44f281350602 0xd9c50741718252 0x74036893902e2 0x5c600e89cf0162))) (q (q (w 0x5c20c7c7350b3d 0x5c600e806d02de 0xd740f9c0e317b1 0x295a10fca0f1326) (w 0x38fc141c6050c1a 0x38c17bc977133a 0x252446f8af70a12 0x2da44f2835d028e)) (q (w 0x139c4d98a5b043e 0x5c43c7854d0dde 0x273c036801d0162 0x16ac15d4171803a) (w 0x5c400e80b10f1e 0x1e7c2d98a5a8163 0xc7c216801f126a 0x2bd413682f314a6))))) (q (q (q (q (w 0x26cc50889fb193a 0x1ec421185ab06ca 0x237c57b850b11ce 0x153427387051c42) (w 0x3a020b8c9770dde 0x134213821f803e 0x9b41798a53063e 0x28443828af115ea)) (q (w 0x1bbc2a684e70a16 0x14a44bb81710f1e 0x4a409a8139025e 0x27943d88af71542) (w 0x239c46f88dd141e 0x38841b28423072e 0x1c14273893916da 0x2c4187806d0a9a))) (q (q (w 0x2c8209cc01d1366 0x17320b8c8e11d2a 0x93401a42bb85f2 0x28ac2018a511ba2) (w 0x11c428583fd0cda 0xbf4763822b0302 0x5c452d8db90f72 0xe2c0a788a700f2)) (q (w 0x2bdc39081550776 0x2a441ac888513ca 0x139c2918129141e 0xc3c2a687050dde) (w 0xf8a01ac9b313f6 0x5561dd858505c2 0x27ec507835913ca 0x27ea0b8c0351366)))) (q (q (q (w 0xd601a89b302aa 0xd44f281471d3d 0xd64d989fb02e2 0x163c52885ab1d65) (w 0x2bdc2a684e718de 0x1cf41b1894911be 0x26cc4f281290b0a 0xc7c026821e82ab)) (q (w 0x296a0b8c50b0a12 0xd8c507878f02aa 0x2c409c806d006a 0x11247384155803a) (w 0x38c082817100e6 0x139c29185010102 0x153438286ef0e56 0x8f418d41059422))) (q (q (w 0x27cc082421f870e 0x51c0a08daf12b2 0x1143c7815505ea 0x1ec457b8aa10a52) (w 0x239c46f88dd0252 0xd41b18949141e 0x1c1427389b30272 0x2c400e806d0a9a)) (q (w 0xd61848e10803b 0x3a72022c00b0f99 0xec414640b18016 0x4e61f18d3b020b) (w 0x27bc0aac9a105da 0xbe64e08397049b 0x327410e827b07c1 0x4a409a8981198a)))))))) (q (q (q (q (q (q (q (w 0x16f41b28965141e 0x297417c8ac713b2 0x27bc2a6870509ce 0x27040368945072e) (w 0x9ee00e8a09003a 0x66c07e84d51c09 0x1894050809d033e 0x16f40f281e11326)) (q (w 0x259449089810736 0x89c115822107c6 0x227c59082ed03ee 0x2a444468aa10fea) (w 0x288c036854d0e0a 0x7450489c104f6 0x276412689c081fb 0x51c438898085f3))) (q (q (w 0x9ec52e80fd05f2 0x219207ec01d1412 0x2a441ac88851bae 0x153438284e7141e) (w 0xc2e3368a3485f3 0x2284312843389ae 0x24842de8baf15ee 0x7dc113822b12ca)) (q (w 0x2704504854d09ce 0x167e2068e048b1b 0x3f452e858d1899 0x9ec00e8a0900da) (w 0x14a402683f28b67 0x2bdc550850902e2 0x239c46f88dd0f62 0xbd467b89d30282)))) (q (q (q (w 0x38c2d989ef06b2 0xbe4094858d0102 0x148c2808a5d0f1a 0x1c14377872b09ce) (w 0x5cc511806d0a9a 0x7450489c104f6 0x1e4c52e404d81fa 0x384200ec04d003a)) (q (w 0xd4439404d8602 0x1b63c389b2806b 0x1a0c31940fd803a 0x9ee3c3801c82e3) (w 0x1cca17cc26d1c35 0x73e0e781a7834e 0x25a1f9c7830039 0x7341f084a305d6))) (q (q (w 0x25e0d38acb039e 0x31ec4b141a792ee 0xcbc1228249034e 0x3a3463d41a79d6a) (w 0x38c0d380f31286 0xd7c71441a793f6 0x2e140e7c9e50276 0x2c8438281f71d1a)) (q (w 0xa321f0c54d0dde 0x2b2c64e837d04ca 0x35c06c847312ee 0x140418089a11cfe) (w 0x3a3452d81cf0e4a 0x153438286ef03ee 0x69c0e7c3e11642 0x9ec00e85fd07e6))))) (q (q (q (q (w 0x9ac74b41a781fa 0x9ec0d389fa87c3 0x7ca0d3c27b139e 0x7ce0d3827b02de) (w 0xfcc07e827b039d 0x19b45e641cf83e6 0x34ea2c6c9ed164a 0x1d643a0828d1636)) (q (w 0x142c2c68a5b1342 0x144444285ab15ee 0x73c49c81351522 0x153438286ef09ce) (w 0xfcc13d80fd003a 0x9ec0b781a703e6 0x38c221416f834e 0x35c23941cf872e))) (q (q (w 0xc0433f875910da 0x16ac11c83c307c2 0x2e142a686ef0a22 0x3641be828c83e7) (w 0xf841a4886d04ca 0x19fc12283c308e6 0x4a45c2830117a2 0x19b461e40d983e6)) (q (w 0x2a444428af70672 0x281c06c896f026a 0xe5c4ed81cf07e6 0x1c14273816f125e) (w 0x69c07e801d0a9a 0x25da06cc27b139e 0x5be2fe8ad718a2 0x27ec06c801d0bd6)))) (q (q (q (w 0x2b2a0d3c01d0bd6 0x73e72183eb05c2 0x35c452881b91d61 0x2b5c5ec8147075a) (w 0x7dc38287871d2a 0x4161db810483e7 0x167a1c5c9a10716 0x78452880a10336)) (q (w 0x2bdc62f8b2503ca 0x16ac2e385b50fea 0xeb44c9888d110a 0xe2c4f281471ba6) (w 0x245c4538a5b006e 0xfcc3c38e9515ae 0x7cc0718107022e 0x1bbc27381f70456))) (q (q (w 0x286407e801d0a9a 0x3f459081a701b2 0x99c039827e81b3 0x3643c389fa81fb) (w 0x1e1c4e740d9803a 0x9fc3318258834f 0x7406c81a683e7 0x142c00a845a81b3)) (q (w 0x101472641a7880a 0x3a407b84a48787 0x237c57b81a687c3 0x347a0d3c8e510be) (w 0x110e54b8af70c4e 0x36600e878901b1 0x1e244fd8ad71899 0x11ce00e85fd0bd6)))))) (q (q (q (q (q (w 0x2bdc46f8e211271 0x139c343858d8a16 0x3642a687050dde 0x27922cfc01d0bd6) (w 0x17ac2cf847388e6 0x2db42c6459f803a 0x11ca2c6c30f0dde 0x301a239c01d0bd6)) (q (w 0x368c00c801f037a 0x1bbc1b283b30eb6 0x17ac06c854d0e0a 0x17d4244846b0a06) (w 0x1f741f6801d0bf2 0x237c57b88e70f62 0x1c1471088dd1542 0xbfc49c80d90a9a))) (q (q (w 0x17e42fa85eb0912 0x11cc2cf83ed003a 0x17ac49c41bd87e6 0x3640de8423003a) (w 0x11cc27387050a9a 0x109c6248528837b 0x294c2138eb085ff 0x31347638adf0cb2)) (q (w 0x743c4878713f6 0x6f60de80d9061e 0x6f41d9c78713c9 0x9ec2c641bd803a) (w 0x153438284e7037a 0x100c75841bd81b2 0x1d7c3c3866318fa 0x38b20dec1bd003a)))) (q (q (q (w 0xa5c121427b9c42 0x740de806c87e7 0x24e44f98080837b 0x11aa211c0e30a02) (w 0x69c22b84a5090a 0x69e472885f0786 0x122400f862f081d 0x26ca239c50b063e)) (q (w 0x11cc211c0ff0846 0x274c3958523034e 0x24c457b87b11432 0x204c2fc85f50f0e) (w 0x1f4446f84e70ec6 0xcf429381291c9e 0xbd41ac801d0ece 0x33dc47388330e0a))) (q (q (w 0x364377854d037a 0x69c2118508834f 0x1d9c19e8e4f0252 0xd64382872b0a46) (w 0x237c57b84e705ea 0x33dc47388331262 0x6f406c86ef0a9a 0x2c820d3c01d0f0e)) (q (w 0x24c44d989fb1d1a 0x1e1c3c488e71066 0x1bbc67b8397003a 0x6f406c81a70a9a) (w 0x743c38a54803b 0x743c68a5481b3 0x743c98a54834f 0x6f42328a00837b))))) (q (q (q (q (w 0x29e44dc81a714ea 0x25e200ec01d01b2 0x3cc4a040d9844e 0x3cc4a241a792c2) (w 0x2ddc50e41bd92ca 0xc0408b810711de 0x2a3c59c8096872f 0xa345dd8a3c812f)) (q (w 0x11ce175891c8847 0x5e2242cc931311 0x1a3c47544898276 0x2872281c75d0e7e) (w 0x1814475454d80e6 0x12d625a8c2e8b1b 0x167e2738ebb0629 0xf0a053c071014d))) (q (q (w 0x1cc43943c38282 0x11ac63084a48b67 0x21ba2dac7131512 0xf0a2e2c07900e6) (w 0x2a2444c84570bc6 0x1c4c44a8427150e 0x2d8462f43c389ce 0x40a2e3c6f9189e)) (q (w 0x116c18a8ea7002a 0x2a8442f887f176a 0x5040a488ad116a 0x109c0ba86150c6a) (w 0x100c37c84e70c4e 0x5d637c861a8207 0x2e5a2e4caeb1315 0x20ac19e45cd808e)))) (q (q (q (w 0x10bc12f888a8beb 0x186e155828c8bf3 0xcbc18182450519 0xb8c053461f8652) (w 0xc5470689aa814f 0x22242528af710ba 0x2a1c17f8017110a 0x40e38984e70206)) (q (w 0xb8e37c8d270a09 0x139c18a8ad11129 0x22542148c4885ff 0x217422e46878e26) (w 0x1cd66b48ca48e67 0x29621cbc3971709 0x5c23adc01d0cd6 0x29ac3ab88b30c4e))) (q (q (w 0x1424026888710fa 0x91409386f901ae 0x2f4433f8a630476 0xc042808339170a) (w 0x7452c404d834e 0xe2c0838a1c82e3 0x29fc3c58a05170a 0x29fa19cca0b072e)) (q (w 0x1e443c28a05028a 0x108c17e41458672 0x1d6402685a1078a 0x1cf44c88cef168e) (w 0x1e2c53f87210796 0xce4180854909ce 0x74291814514fa 0x1340aa8a04809b))))))) (q (q (q (q (q (q (w 0x1d6c335801d13d6 0x5166c38a6a809b 0x19b451843398bc2 0xe5e31284d70717) (w 0x17b45488aa1113e 0x8ac4be891d028e 0x7dc2a487130442 0x1964535475b9d6e)) (q (w 0x1524531859f0f73 0x4ec331838b003a 0x281453f875b1282 0x743c887850b76) (w 0x167c19c8a908eb7 0x139c18a88771542 0x1636306858c8673 0x29ac081861d0785))) (q (q (w 0x5044be858d15c2 0x2a8442e8339028e 0xc5417f887710fa 0x286438984e70806) (w 0x298c1c58549003a 0x33bc71f81730cc6 0x1e2c53f873d168e 0x1340b8875b14fa)) (q (w 0xce41c54103803a 0x250409d866314c6 0x29fc39e8b470206 0x29f42a487130f16) (w 0x7402681710eb6 0x51c0dc838a8207 0x298c4b0839b12fa 0x2e241f181f70442)))) (q (q (q (w 0x17ac1768b210cc6 0x16842ee41b98e26 0x167e2328a7e85ff 0x100c62f41b98372) (w 0x198c53147cd8df2 0x19b451887cd0fc7 0x17ac71b888515ee 0x167c4a0854909ce)) (q (w 0x28140dc89410276 0x5c43ad8a7d0206 0x19ac0268713003a 0x13433589d4809b) (w 0x1a4c565404d803a 0x2d8a081c75707ca 0x226430a888515ee 0x100c2a586fd09ce))) (q (q (w 0xc4431a41b98c4e 0x2bdc54b88130a16 0x8fc5ae43118dfa 0x54c0a688728b3f) (w 0xcfc25885cc829b 0xbd4273852f1522 0x1724543415386aa 0xde627383788963)) (q (w 0x10a4343803d17dd 0x38345518a908b93 0x8cc3cf89ab1c92 0x17362dc80ed0202) (w 0xcf4706839d1cc1 0x21f411e883310ba 0x17342858b5d1102 0x172437e85b90b5a))))) (q (q (q (q (w 0x139c1aa82f50806 0x2ebc5ad8dae8b93 0x2a1a30ac2f506aa 0x1a1e273840315ba) (w 0x57e0af816510dd 0x5962f683a11929 0x21f4550885d0785 0xd540b243c390ee)) (q (w 0x18be317850a82cb 0x32e23adc2b51081 0x1e440b847cd8dfa 0x209e00e8a7d140a) (w 0x24745d784d715f1 0x7dc113822b12c2 0x25f42f683eb106b 0x16ec3c28a7f1676))) (q (q (w 0x744a084e714b2 0x13400e838b05da 0x20de413801d14fa 0x1172287c2ed0a1d) (w 0x2c5c0bb8ba106a2 0x135c4c380870106 0xe540e281c300d6 0x8741118961123a)) (q (w 0x1fb43ee850f03ee 0x29fc43e885d1102 0x142457b88a10f0a 0x29642dd84e701f2) (w 0xd4600e804d0dfa 0x2a6c5f984510c49 0x25f409a85ed040a 0x2bdc55088a106a2)))) (q (q (q (w 0x29642dd850910ee 0x3e437e801d09ce 0x7453e838b009a 0x29621a8c837104e) (w 0x741a8850f8a92 0x80e101817886a3 0x209e387871313d1 0x38f21a8c66b06a1)) (q (w 0x200472448378bda 0x10bc2168e049073 0x213612f8d889083 0xdfc2fc82330639) (w 0x11ac403881b073a 0x139c5a984431026 0xbd41a887490dfa 0x17d4313804d06aa))) (q (q (w 0xdfe026835505ea 0x8cc252840d0b3d 0x167e4798a908887 0x17d612f842f17dd) (w 0x26ac11985f9828a 0xbd439e8a1b09ce 0x3622427ccf913d6 0x54c630839d073e)) (q (w 0x2a8445c833d043e 0x220443b88330f62 0x286c37e884f0a0a 0xd5417a852313c6) (w 0x139c1a88cf913d6 0x13408080ed003a 0x1342e4833882a7 0x278c4f5873d1436)))))) (q (q (q (q (q (w 0xd442f58a7f19f2 0x178400e85ed12fa 0x17e43cf43398a46 0xce40a984091c92) (w 0x17a450d80ed0202 0x27ac1aa82f50e7a 0xd442f58a7f19f2 0x1342f085ed12fa)) (q (w 0xcf20a9c01d09ce 0x1f34440883307b6 0xbd437e84e70a16 0x27ac29189e306aa) (w 0x17842f6897d19f2 0x1342f58a7f06a2 0x35436a4339803a 0xe743cf873b0342))) (q (q (w 0x139c313837f0bea 0xbd41a887490dfa 0x1f840a2804d06aa 0x1034724880b100e) (w 0x18540a983390812 0x178c2f48a1b09ce 0x27ac29189e30e7a 0xd442f58a7f19f2)) (q (w 0x742f085ed12fa 0x371450240d5809a 0x366434e41459282 0x29fc6c38a6b159e) (w 0x21dc41988b902a7 0x11ac20485051102 0x286c37e88d11356 0x504221835505ea)))) (q (q (q (w 0x51406a85270292 0x1cf467c89eb13c6 0x17a42f1897d14fe 0x17840b885ed0bd6) (w 0xd4402684e70a46 0x5d206ac01d1436 0x2a8454886c316d6 0x139c201850b10ee)) (q (w 0x6866df89608283 0x29fa19cc6910519 0x376a1bfc01d0f16 0x1404040814f0f46) (w 0x3fc4b080e30a46 0x115a1edc01d009a 0x135c2e6845f007e 0xe2c2738403062a))) (q (q (w 0x22144448af710ba 0x89448e8a1b1522 0x7402680ff12c2 0x8cc4d5422587b6) (w 0xc5632c88188467 0x5041c54225844a 0x7437e8c390b56 0x8941a8804d062a)) (q (w 0x17d47238a6a8283 0x139c07681010f4a 0x330a076c2f51436 0xc7418f850b06de) (w 0x203440780ed1872 0xe7c3d88af7043e 0x2234442839b073a 0xbd41aa8a910b3e))))) (q (q (q (q (w 0x1d7c0a089eb13c6 0x74273852306fe 0xd443a4804d0dfa 0x2bdc5d781a081db) (w 0x139c5a58a91110a 0x28c432e88188283 0x3fc2de88351872 0x5040c18eb712c2)) (q (w 0x1bf427380ed140a 0x35400e8941009a 0xf3c5ff40ed82e2 0x2020a0c71d0d4e) (w 0x38c09485230a02 0x27ac67785848103 0x20410c897d028e 0xd4402680ff12c2))) (q (q (w 0x2061bf8129003a 0x196453586870715 0x20402686fd003a 0x16f441a838a8103) (w 0x27ac06c897912c2 0x73a06cc01d09ce 0x51c4be81a18442 0x3b40408a0501b2)) (q (w 0x250402680d502e2 0xb641504081803a 0x2043f140d59712 0x1e2c0b84081803a) (w 0x176c3478abe81b3 0x36453f8cf90b1a 0x36600e89eb06a2 0x1894254845109b1)))) (q (q (q (w 0x178400986c70a52 0x5fc1cc8daf038a 0x1fb455088a119f2 0x2bdc53f87dd0f62) (w 0x16f43c5888110ee 0x3644b08389175e 0xd8407c835109ce 0x27ac0b88217009a)) (q (w 0x20da06cc081003a 0x5c406c897d062a 0x134040836101f2 0x33e453f40d9803a) (w 0x1f8a076c5e10bd6 0x2a7206cc01d01b2 0x167c1ec888d0f62 0xd8407c8def1c6e))) (q (q (w 0x73e09d82f50e26 0x2d4c40783871539 0x1f544d5839d073e 0x32ac2f48aa917e2) (w 0x4ec0e78a59042e 0x139c1b080d90e26 0x3e400e8a1b0dfa 0xb0206cc04d0102)) (q (w 0x3b44be41cf852e 0x22841cb40ed8bda 0x25845d785bd15ee 0x139c111821d123a) (w 0x866076897903ee 0x89617686910271 0x2d2c61c85ab0eba 0x3b40b985230bfe))))))))) (q (q (q (q (q (q (q (q (w 0x1bf410c897d026a 0x83c5f840ed81f2 0x3afc53f42198b7a 0xa5e2f685eb12fa) (w 0x8541cd847307cd 0xa5c6f7859f03ee 0x4ec1ab821912c2 0x3b44f589e305ea)) (q (w 0x3e406c8a0502e2 0x7427385230102 0x2061a8804d0dfa 0x202076c4d708b9) (w 0x2a5c17142198cd6 0x6e4442873115ee 0x100c38784e71132 0x1cc417141b98c4e))) (q (q (w 0xa5e57b8a970622 0x2592101c1350405 0x1a545c942a181fe 0x22ec5da898b0bc2) (w 0x189c2018297110a 0x109c38a871309ce 0x189c20182968623 0x27c42688838852f)) (q (w 0x221445d8457150e 0x19e218ac29710b2 0x2ef429643518bb6 0xdfe3358bc286df) (w 0x2e7c44282971b55 0x26cc213870b09ce 0x1e6a1c3c66b06fe 0x11121c3c3870cd6)))) (q (q (q (w 0x160c4d6438b80aa 0x2a521ccc72f072f 0x19ac49443d99ba2 0x110e3588c8c87b7) (w 0x18ea222c6b71711 0x38fc49a85dd0b42 0x2c44222873d1622 0x2dbc33585011382)) (q (w 0xe1e1c3866b07b6 0x1cf43bc84c31965 0x19ac1c389a687b7 0x111636b876e870f) (w 0xe1c33589290732 0x26d420185c68733 0x197c27389a308bf 0x197c62589a288e7))) (q (q (w 0x24a4222872f0316 0xe1c335839908e6 0x14421c3c66b134e 0x17ac09d8def0c46) (w 0x2aca1ccc0f90dfa 0xe62222c135040a 0x19ac4d2439986ae 0x1cba1ccc3870732)) (q (w 0x5cc29185011b16 0x88c5584473870e 0x11cc38d83988953 0x7dc08189688733) (w 0x34b40718ab3088a 0x1d44d283290276 0x19ac2f583991346 0x1b6c36b870b070e))))) (q (q (q (q (w 0x26ca081c4730e36 0x40e08183878cd6 0x161a1ccca830695 0x2dbc23944458cb6) (w 0x2a4a081c1030cd6 0x374465241a5834a 0x269a239ccb3079e 0x5d2081c66b0206)) (q (w 0x1a4454a41758806 0xe5e1cb892889b3 0x1d5c1f186911595 0x14466788e468a17) (w 0x2582293c5a111d5 0x2044de45298b7a 0x29c22c1c103003a 0x40e2c18103003a))) (q (q (w 0x21e0e280870f4d 0x160e53586571461 0x1b0435e8e41067d 0x171e4d081048b0f) (w 0x34003800b10d1 0x17360fb8ce68b93 0xfce5ea83f31539 0x26f22edcd5b1ad5)) (q (w 0xd6470145f588ca 0x17fe3488cec8bf3 0x5065888e470282 0xf1435085270ef5) (w 0x1d64348868f1b6a 0x149e390873d1622 0x26f230ac58d19f1 0x189c18a463b9786)))) (q (q (q (w 0x26dc38784270372 0x26a44dc84e70caa 0x6e64d983310806 0x5944b481411805) (w 0x5060dc89a50206 0xc444428b9f1381 0x1c4c2738427052e 0x5940a089b682cb)) (q (w 0x268c4d981b9134a 0x5064de863b1b56 0x37ba0b2c28319f1 0x1c3c64d41b9842e) (w 0xa5e17a8dae8507 0x172a188c60114f5 0x15d460a43158602 0x18ee3898b948b97))) (q (q (w 0x396a32bc6f119ed 0x1c4c3e8465b8aea 0x17e637885f88cf3 0x35721f8c3f118cd) (w 0x13b448546b18c16 0x1b1e37d8b708d6f 0x103a36ac70f1315 0x15cc50b43ed87da)) (q (w 0x11f62aa847c881f 0xaea10fc6fb043d 0x1bf45e542bb81d6 0x1cee3878c468e17) (w 0x31823b7c713199d 0xc041ff47a38e26 0xde62a4837887ff 0x161a1f7c3ef1081)))))) (q (q (q (q (q (w 0x1c3c62245878e22 0xabe12e82ae8f4f 0x347a3e6c7131ca9 0x3c40fe47d18df2) (w 0xdbe389836e83fb 0x31c22cfc7130b3d 0x86c05348078df2 0x25e10e8096814f)) (q (w 0x7f210dc711055d 0x1c0413d41fd8ab6 0xabe167861884f7 0xf12167c4031875) (w 0xf2c13a8bdb1ba2 0x27041e5c3010e36 0xd0230cc6550282 0x17843e98cb3154a))) (q (q (w 0x4ec08181b91956 0x1834302889a8683 0x19e420685b4906b 0xe6c4da82e30fa2) (w 0x2a5c5528aa11172 0x1f4c659847315ee 0x2fb44b486450faa 0xd0465585e10bc6)) (q (w 0x139c0dc8217106e 0x1d44dc873d0206 0x269449489b30276 0x1c544138a19136e) (w 0x6e632a86191382 0x6e40b9839716f9 0x134446241b99382 0x5d414c85e90bc6)))) (q (q (q (w 0x189c12086870786 0x36ac27386f9059e 0x26e44db89a51366 0x195430c8a190372) (w 0x111439741758e92 0x1e2c4d941b98e36 0x1d5a0bac1750206 0x28bc10c4241854a)) (q (w 0x1d0419c42998cde 0x5d2171c7590eba 0x19cc10c42998532 0x86652f82188673) (w 0xb3c43e88b30671 0x5d427384030df2 0x199410c42998532 0x2f0a0bac1750532))) (q (q (w 0x5d633581750a96 0x26f210ccd670c95 0x40c0ba8a7101b2 0xa66106817881b3) (w 0x36219cc7b30fa5 0x252a06cc1750a1e 0x1b445f7417581e6 0xd0609d8713090a)) (q (w 0x28aa081cc030205 0x40c1e1c5490a96 0x40e4de86691366 0x340058ca512e1) (w 0x2e4c35086a3000e 0x26421144458e2a 0x111204cccef0e2a 0x13fa211c5e10bda))))) (q (q (q (q (w 0xcb43748257000a 0xe6c211859f05e6 0x2e945ab809905fa 0x152439e85010a46) (w 0xf2a04cccef0e2a 0x1b9419441b98372 0x197c4d280750132 0x2694079813b1296)) (q (w 0x140429181b91252 0x15240a080d901c6 0x139c22f40998206 0x2df41cb865f0a92) (w 0x364071809902e6 0x26f408185490282 0x5d449440999366 0x40e335809881b3))) (q (q (w 0x40c53880810131 0x26600e81030a1e 0x1d62081ccd10519 0x4d455a41418dba) (w 0x2644d741758406 0x4bc55a81788373 0x14c40bc412f89de 0x173c2ea804484af)) (q (w 0xf2e1dd83da872f 0x7e448b84a912ed 0x17643ae44238416 0xb8c16f83e688bf) (w 0x173c2ea88ea88e7 0x13fe39987d8890b 0x143e2e785d5001d 0x2032298c49d0a31)))) (q (q (q (w 0x20321c0c381071a 0x350a1c6c3830722 0x43450e459f89de 0x14b41d5859e8b6b) (w 0x1c4c5508e23133e 0x2e1a2cfc13b1432 0x1c4c0a4833f008e 0x18662ec87588293)) (q (w 0xfd2332c55b191d 0x107420c800b001a 0xd941b08a048833 0x18c2148a9886c3) (w 0x19ce272852c8cdf 0x11f233cc48308b5 0x2a844cf859f008e 0x3223ec5eb0276))) (q (q (w 0x4ec600459f8352 0x1cce3068dd48d0f 0x1ece23684710c1d 0x1f462e785d51155) (w 0x11ce17183bd08e5 0x172413c4ef1cb1 0x10fe21f864f098e 0x131e0848119114d)) (q (w 0x18a22a6c0790a99 0x3ec3d24629820a 0x1d6241bc38d01d6 0x1df241cc3891516) (w 0x19b44de48418b1a 0x1544429ca31109f 0x1b6417e48638aa6 0xf2e39083ca90cb))))))) (q (q (q (q (q (q (w 0x26b2434c66910c5 0x154443188690cd6 0x21a607d86c690c7 0x21c62e784f50a31) (w 0x16ac43888650a31 0x227c22b862507fa 0x21964448aa110ba 0x393c19f83910eb5)) (q (w 0x1f4c5a98aa50bf2 0x4ec17a81790faa 0x1d6e07883650e0a 0x16ac2c78a9510c9) (w 0x135c550889f0c4a 0x8ac213891d0a56 0x148c4278eb71462 0x25844be81ff0bda))) (q (q (w 0x29ac0a389bd076a 0x5144de486592fa 0x5cc6ec89eb10ca 0xe4418e414587ae) (w 0xea41d286bf101e 0x2d4c5508e230a5a 0xd5c3e787d50fa6 0x17b409a80f105ea)) (q (w 0x1bec00d8242901f 0xdc418e8319037e 0x203c1d7828106da 0x2a94727833f056a) (w 0x1f543e987e716a6 0x4ec17a835702f2 0x3c4107852713d6 0x1fe441e81451282)))) (q (q (q (w 0x258448289031212 0x1d241eb83b50f2a 0x2064538875f10c6 0x25842728b4e828b) (w 0x1f3c0dfc52d01c6 0x20c43e988790406 0x17b41d089851c46 0x1f8a121c2f50276)) (q (w 0x26f45a9831d0df6 0x4ec07882990faa 0x1a3c420429985ea 0xb8c55f86a3079e) (w 0x25f414c89610bb2 0x90e39e88390486 0x5d43ea8b531591 0x5120bac0f10f9e))) (q (q (w 0x149c4f541458a22 0x206450283610486 0x14ac21388528487 0x51c478883110f2) (w 0xa661aa82f50bda 0x216c18e823708ad 0x1bec45488a30f62 0x198c2658a630c4a)) (q (w 0xa342d586910d72 0xf3c1e387590222 0x109c350877d155e 0x19b44698a3111d6) (w 0xd5417a873d1072 0x35fc14c897d0b1a 0x12142d488ea846f 0x32cc3be86d90d42))))) (q (q (q (q (w 0x206a1b8cd7f0e7a 0xa4c46a8373050a 0xe6c19e83dd0a4a 0x7140e1819906e2) (w 0x2a943d788471b32 0xc7440e882516a6 0x20e4538875f0e92 0xbd440c8a6b0e7a)) (q (w 0x121428d429386aa 0x32cc3be86d90d42 0x1e8c6ca815286e3 0x215c4198aa11172) (w 0xff4213845710c2 0x2abc6ab851d1462 0x121434886a10d72 0x1d64088828d0b9e))) (q (q (w 0x3ec1b883cf078e 0x189c14980e301d6 0x185c3318a630df6 0x8dc30e85e90bc6) (w 0xbd450d873d0ebe 0xa644be858d06aa 0x35fc4318a6b1032 0x26f40a28a050426)) (q (w 0xb8c3518aae8223 0x4444b085d91bfa 0x35fc14c897d0b1a 0x90c4a08a6b140a) (w 0x1ae2088c863028a 0x2e4c17286910972 0x23ac17e86a1078a 0x1854390866d11a6)))) (q (q (q (w 0x4444f589bd1afe 0x19644de41118a46 0x38a2088c111028b 0x1bc438280f1041e) (w 0xcc4343815386b2 0x341418b8e28846f 0x31bc588895b0d06 0x17e2121c6f10e7a)) (q (w 0xa4e1ac8179103e 0x39cc1d2823d19e9 0x1ec445c8e230636 0x388447388dd1066) (w 0x39c331895b0c4e 0x814121829301ea 0x8dc4af89470bda 0xd6417a86f10e0a))) (q (q (w 0xcc434383b51432 0x5241d487fe8487 0x388c4cf83910706 0x1f4c1498aa51542) (w 0x17b40ff87cf01e2 0xbd4534897b12ba 0x526198868706b2 0x52411b82431295)) (q (w 0x112c4994149876a 0x19b4318852b0c4a 0x239454b8aa1114a 0x1cb431388df11ba) (w 0x2c442d5893b0d06 0x1c1439e893518de 0x237c32b4237927a 0x1bc411b424396a6)))))) (q (q (q (q (q (w 0x7fc0a3892906b2 0x52449189250bda 0x4ec0a94149876a 0x1b54253869c82a7) (w 0x19b44698955001e 0x3d407387a5119e 0x1bc46bf875f1c52 0x39cc55087a31432)) (q (w 0x189c72788dd1172 0x256c71088e71066 0x4ec38283b50cc6 0x7dc1f3400f86b2) (w 0xf04176800f046f 0xed40a9895d1296 0xa662e78934801f 0x1df218bc6a11136))) (q (q (w 0xf040078317106a 0xf8a007cd7f0292 0x239c4198abd0736 0x13641f1414985da) (w 0x52432b43179622 0x35dc594414986b2 0x191427689b9136a 0x14b412e8625085a)) (q (w 0x2a844cf88a50a56 0x237c46e88e5152e 0x2c442d586830e5a 0xe441c1893518de) (w 0xd6437887050e7a 0x19844da43719432 0x26e440689ad047a 0x9741d287a5084e)))) (q (q (q (w 0x267c55e87a30a56 0x23744198aa11172 0x1bc4382872d11ce 0x3ec0a38a1906b2) (w 0xdc42fc831b01d6 0x7fc0a382430292 0xd6417a86f10bda 0x90c23289688487)) (q (w 0x25ec0a489b68487 0x5244a542438486 0x5261da8243128e 0x90e6e783971269) (w 0x5240d083718782 0x19cc5a7400f801e 0x23744a880e31542 0x1c1471081fd1c52))) (q (q (w 0x102a0a4c2050de2 0x2374550852b084e 0x51c2f687050e5a 0xdce1ac86f1134e) (w 0x373c50185cf0eb1 0xa321e7c73d1afe 0x25b41e783c719de 0xdcc4b7840b86d2)) (q (w 0x3e6bf800f13fe 0x3c6ec84651349 0xd9409a814886e7 0x23b42c241498bda) (w 0x13d4438858f178a 0xf1226cc9a70b9e 0x136417e852599de 0x148c4b78149125e))))) (q (q (q (q (w 0x3c1b989db0e42 0x5241e683ce8293 0x3e007837313b6 0x52655288dd0cad) (w 0xe6c1b9c359157a 0x35fc1b4896f1c8e 0x3c39e8d870a22 0xf3c29289da879f)) (q (w 0x1e4c0078e470a22 0x5e2007c8630222 0x1f4c43c87cf037e 0x8147278e231062) (w 0x7ca088c14706ae 0x4240c48a1d04ce 0x1d6436f8bc50a36 0x2a8444f86250b56))) (q (q (w 0x28c421384d70a56 0x8ac48e82870cda 0x204a0dfc2ed07d6 0x14b425888850ec2) (w 0x1ba442784e51462 0x298c31586fb0c4e 0xf543a083771ab6 0x25840ff8b35037e)) (q (w 0x25044de82ed1712 0x25f41d681470222 0x17ac5a5830f10c6 0x1ca417a8a6b14fe) (w 0x44600785230662 0x2d4c5508e450639 0x3c40bc87d50fa6 0xbd409d8357041e)))) (q (q (q (w 0xf3e0d089bc837f 0x20c26a80a50179 0x33d459487c300ca 0x97c21684ed071a) (w 0x1f1c295852d0756 0x2a945508e23133e 0x4bc0bc87d30fb2 0x6fc07883910706)) (q (w 0x8741118961123a 0x17ac5388a1b03ee 0xd5c09d81d505ea 0x25843e98c7880cb) (w 0x11cc1cd85d91c46 0x4ec1ab806507ce 0x17ac0d082ed1282 0x2d2c4318111137a))) (q (q (w 0x196535800f14fe 0x298c47f88bd0da9 0x19b4331876b1462 0x14aa052c6b90d2a) (w 0x109c550873b18aa 0x136c3128a31113e 0x1cc41cd80a50996 0x16ac24286d70dc2)) (q (w 0x1d743ab81f707c6 0x17ac176822512f2 0x29fc5a589bd014b 0x218c03289eb14d6) (w 0x8742394065801e 0x51403240bd8bb2 0x1b64373834a80cb 0x1ed46cf86488223)))))))) (q (q (q (q (q (w 0x27c0ce86cf04c2 0x7845c3852d0082 0xc2a020c1ff03ca 0x4a41a7825b0e76) (w 0x1fd455088b90082 0x10cc31288a9113e 0x1b5c3708cdf094e 0xa3c2d585cf0baa)) (q (w 0x894082875d0eae 0x8ac490837313de 0x251459a839b07d6 0x29e437881ff03fa) (w 0xbb44c0852312ea 0x38a40718b4e8083 0x1b7c3438365040a 0x3543ac8225128a))) (q (q (w 0x1044b285d90eba 0x29bc4e089810de2 0x270206ac78710c6 0x35606a87870cb2) (w 0xf8a130ce5f16c9 0x2594107875b198a 0x6841768945017a 0x27040ea8a7907ae)) (q (w 0x1943c380d50617 0x1960078b4b10c6 0x35653f878b1409 0x3543c987871411) (w 0x3e007806501ab 0x393c1ab8a771061 0x19b42c44065828e 0xf94178822c885b)))) (q (q (q (w 0x2c443488a95062e 0x8ac1f443e5876a 0x14ac21389ac8867 0x28b2239caa1028e) (w 0x25ca258c91b09ae 0x278226cc90d09ae 0x1364239891309ae 0x1df42f086250962)) (q (w 0xc5c17886ad040e 0x2c442d58691152a 0xed404c8dd9126a 0x1cb447288a511ba) (w 0x1bc438280750afe 0x81e288846507ca 0x143c05881531135 0x68449a85fb0b9e))) (q (q (w 0x35fc1da873d0a46 0x81c1b883c11b9e 0x2c600788630bea 0x54e0a38c650cad) (w 0xbb45c4804112c9 0x2d2c29189c1085a 0x3c431830b14de 0x2702020c0b10f0e)) (q (w 0x10432c87870162 0x51c5dc8abc8083 0x2b6c4bc4207875a 0x101c03380208617) (w 0x22411e80a301f6 0x11ac61787c5094a 0x2c94531819f0336 0x97c05085ab0b82))))) (q (q (q (q (w 0x7840f2862504ba 0x20cc3fa889f0686 0x14ac26b888d1542 0x8ac17a8147123a) (w 0x2941f5839b13d6 0x109c4b081ff166a 0x286c04c8a271712 0x26f417685eb14e2)) (q (w 0x25f429189bd085a 0x19e0a28a6a8043 0xf3c5a58a7f0042 0x8442785888043) (w 0x218c29180b10082 0x391c4ff4021801e 0xdcc0a9839b084e 0x2bfc0fe892e8083))) (q (q (w 0x1a846da89db0082 0x17642e789511406 0x17b458887590d22 0x1bc439e809912de) (w 0x1e4c6bf840b1afe 0x8406a800f10c6 0x51c5dc88f08083 0xb5a044c2f506aa)) (q (w 0x3ec10f8c530852 0x2d4c3f9857d0562 0x21140cd819d1442 0x1bec415883102ea) (w 0x22455e8df712c2 0xbd41aa81470742 0x278c4f585d914c6 0x824293875918de)))) (q (q (w 0x264291897d0bda 0x281441c8a711436 0x17fc6e740a18e7a 0x16344b68cd71622) (w 0x1046bf80a10147 0x218c007802101aa 0x8623289a2801f 0xbf401084651a59)) (q (w 0x173c39e8c6f152a 0x148c5888691126a 0x1bb47604021801e 0x23740bc872d01c6) (w 0xe6c1af8e230fa6 0x27040138b35128a 0x25940ff81470e0a 0x20c9d915f6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,9335169511109119631413),(14,8120885333),(16,631425893744178998887897112663),(17,792726454290980997),(19,959372835650085017),(24,896324638145159302),(26,628943362175325446270681645182),(32,23204159826848344748232003823498498181058003370015),(34,119860593524904),(36,130868802688602808906743815),(38,761166616981053492),(44,9076798002144061571207),(50,217903743338447538825424248857),(51,16643981414),(54,11275329657),(55,7969714099905612619911),(58,1376313),(64,9150346227176985780309),(67,3166850113202627106908418604445470220431294481),(68,232759326963731770060076130335),(72,62871706577752443885592712),(75,7121258456903845126292),(76,16979255381),(77,1067447680156934276),(81,77078356169943726188388472),(83,6383334645262242160775),(84,4422080338314117699579800034803847),(94,1139527816666407069),(99,7674638256168252850309),(106,139654621298785),(108,756690509506453525),(118,99135496273106796059697160),(119,14942159953224739758086),(126,6494042136800291659911),(129,139102986289324),(130,106115691372716),(136,116011228913830),(151,2393557092557860778727296989298707),(156,106115154444460),(160,16980402396),(164,1400686010471735349),(165,212945636025492529259076435972),(166,9371662145907978174590),(169,299609902510841778938254368799),(170,106115154485417),(175,9297983259302731743356),(178,9408979000460064317536),(183,7121132333020306202711),(184,136345885007957),(193,1148524019194241177),(199,126035128804232467466305562),(208,106114214781081),(210,52292129844540398049067155),(211,9150287705672744869909),(212,9224371956933029240979),(220,139102449369175),(222,9371648634557662142485),(223,19608080564318390301049005588619698201),(231,307041168638452088749129244700),(244,20106967047808772167005540629803638804),(249,54408155911284314405404804),(254,36574286079809939870818329),(257,693273021577870709375000322068),(259,2576098778990725875606413187129375),(264,77077544414117043620905126),(268,11474406295234796896294),(269,108210298300736562694332463),(274,1139541010806137001),(281,2150175606465360032561456377667590),(282,1148557009173881015),(283,106115624206369),(284,16980345005),(288,139104999547045),(289,9408979005408336478367),(294,9371815283689679470646),(299,1906764406486890619787100750528532),(304,2118819909633285760036357376968291669038538772),(305,1324114368627269638),(312,1040435979809603759),(314,74357424264358147099312296),(317,13872636160400052387893),(321,103366958029716727928602697),(322,1806001728584532012),(326,12483674284),(329,2454389457624683023001919437324308),(330,484581366350121286672230124211884259655716),(331,93090424349583742872231965),(332,140204712878293),(333,13134604253569890099245),(336,9371648620261259255829),(342,13208400238163695902767),(343,9408979010355534831764),(345,65289853518031261835501716),(347,86441664302022468498087962),(349,130869245478019521155612691),(351,126941269622481847775969294),(352,307041168638452088749129302044),(354,9408965512751396298927),(359,102762421305909871135760404),(366,9150454357554480742416),(369,16980345006),(371,14647012062339038109700),(379,9408978987813331271710),(380,1040435979809603753),(382,77078356160939276384059550),(383,1004424227167240348),(389,8006756223335087284377),(392,1148538315932745878),(394,959367338091946117),(395,140204712665264),(396,11363464596172608667668),(401,1108016912255041711),(412,84931392511760914035556374),(416,2089306092920198438523985977458713),(420,104465886920854),(424,9335047910077265846336),(432,1116998264529788953),(436,9408843892471847182400),(439,1906764406487333341657515841339414),(440,9408979005408537804959),(441,36573253062146761549062175),(442,126035017979635242799349786),(444,255046177048825345263880806473),(447,2039880),(448,14905446628856040898589),(451,2039904),(453,963883583378350223),(454,14905446626656480772125),(459,1139532216055480488),(460,74357424277872794607698088),(473,100064081944630),(474,140204712829085),(481,109957136179285),(482,140200551833772),(484,886453928529969479759222456326),(485,1148557007093506231),(488,631425893670432554441829171358),(492,1148557008569901247),(493,1148557009710866622),(496,15089819494548301324294),(502,30225949719762040749342724),(503,262474421489161483201370275844),(504,32039670540121858879045636),(505,762659319474357768217977626628),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(511,77078356052838589461323934),(519,75264118773201901591314632),(522,8449599694789079015572),(523,8117540287063193264261),(524,1031444175731146949),(527,1026932878649892996),(529,7121267423962468687897),(534,1117012018962178200),(536,12027664488512367419398),(537,869299193499558033),(539,8523368657784919367830),(543,609136323133350497794323972231),(545,140204242903217),(546,631425893781113033178945519646),(547,1035941177416278150),(559,139104060350621),(560,102762421323924269040902169),(562,140204712665257),(565,15053020595190753755202),(567,112709740839044),(570,113809252466820),(572,140202632208556),(573,120406322233476),(574,68623971400985033413164912555273166852),(575,1121518367436087446),(578,9335169515514951745656),(580,693273021577830176428665282580),(585,126035128835749417312296977),(589,16980222149),(591,108313439240333),(594,1842008532686258180),(596,106115154305169),(598,13208400238163494838351),(602,18445188565120529758305334745335291919),(611,959350843269759072),(617,9371972920119111884869),(632,15052948535398095282194),(638,106115624149152),(639,10367466530177341243400),(641,9335183041157710594168),(643,12544200349672429617172),(645,1139548157631660191),(646,7707625167042179892444456842395668),(647,9335047913926496059420),(659,1148557009844887672),(660,9150287688079015387221),(661,12617996333166656798742),(664,8744747601617900683469),(670,999917878962077846),(673,762606125262424593148619759641),(678,9150346253019401756792),(699,16711868617),(705,136347495743560),(707,35365138971325671097548822),(712,684616420914888728),(715,140202632265839),(718,1270082716897075218),(719,75566055071188231870718099),(729,76773025234156882953797758),(730,74961259836229473207877752),(738,9297920205609078169724),(739,869299743725363369),(740,981897982156275784),(741,999917329071923353),(742,106114683756577),(749,139103590424753),(751,1967626492090138552565161053650966),(754,119688342092277903713206338),(755,1148557009912316094),(760,124825649622825824359596054),(762,1148557009844969592),(764,11363739317949035880468),(776,139652943757470),(780,139104999874717),(781,12483657775),(783,99517480640660),(788,1040437629076996246),(789,15436906723),(791,6896306497859711949325325142630420),(797,11437373169657520111635),(798,138546988916832),(799,138549740183617),(811,1693419986250817589),(813,968391028141875336),(818,1117002664724062233),(823,1906764406487001300251543007838215),(827,767558489734897463723427094553),(828,99135164200190471121190920),(829,693273020434127527614594883604),(830,999917878961823879),(831,12148162693),(832,693273021504043199033845661704),(836,1639378441399271468),(843,314470321470415540720478142508),(846,1648386740299874350),(852,1144045712428351662),(853,9076770979996407218326),(856,140204712845471),(859,103367511418528140332621849),(861,11437508280944943357974),(866,102763085514801162939441172),(867,93091014604860055328292869),(868,136903694549118),(870,2576138397605860767789380566040598),(874,13208364209366677250121),(901,933434598162037657476048125972),(914,869283249305419806),(921,9408979025202767323295),(922,1148553159809269919),(925,124825391341390493196558374),(931,9076816018191838306482),(951,933433389199257004003780124697),(958,140203706269886),(959,9298185943824139460677),(972,1751936540138848260),(973,16711483494),(974,1769950938648330244),(975,1787965337157812228),(976,314471832406338143370275766292),(978,1823994134176776196),(979,272377942098623962375451623446),(980,9924825742699498405954),(981,1751958533056086060),(982,126034501646459158531842116),(983,3514653),(984,3547445),(985,122609909473438),(987,21763099804354644795244548),(988,136350784225382),(989,1143995677668720692),(992,76170370389032406965518484),(995,3481873),(996,3547409),(997,128452426897000134244352014),(998,6937351633872806237982882082660359),(1000,9335047913926496256052),(1003,3449113),(1005,3514649),(1006,3547417),(1011,3416349),(1013,9371635122109512581172),(1014,3547421),(1017,3514655),(1018,3547423),(1021,139104060407987),(1024,3252519),(1026,14499618272979467206722),(1027,56494340006368608151984496294695583748),(1028,1783483730447679532),(1029,14942340130748496445506),(1030,1819512527466643500),(1032,14757800630218742456338),(1033,126035018231867610875183154),(1039,2531609),(1040,3449141),(1043,103367511432038939214929939),(1044,62870636653085369849487502),(1046,3449143),(1049,3547447),(1051,262463237855265752723526688774),(1053,869278299422949400),(1057,623987674226953477861527462021),(1060,3547457),(1061,14499708363666732302394),(1062,17614360195764928077432756408097587204),(1065,16643981384),(1066,9408965512753543741599),(1070,3481929),(1071,3514697),(1073,6510288983),(1075,14610298737421724516418),(1076,93091014604860055328366597),(1077,981901280825409620),(1078,864771401797632064),(1079,1134987379439861884),(1080,1139531116745236676),(1081,1143994578694602878),(1082,963850593599782998),(1084,3514711),(1085,3449173),(1087,3514709),(1089,102762421346446116274118676),(1095,819735405523927094),(1100,103366958002694580072947734),(1101,981897982155882520),(1106,3514721),(1107,80273342496864),(1109,981897982156111924),(1111,1022569605757963434225983496247),(1112,3449189),(1113,3481957),(1116,3383655),(1118,3449191),(1119,3481959),(1122,37480722203628425615786028),(1126,17114341536),(1129,1139531116745236680),(1130,124826092412252981700476978),(1131,569517707998579924663146971289),(1133,1134992872366907445),(1140,3434472669205577010997255577311419462680887300),(1141,1117012568181407864),(1144,93694961046367352297766943),(1146,3416445),(1147,959376134184804486),(1148,9076667379610442629270),(1149,3383679),(1150,13208400242012121243686),(1176,93696437038111870624899103),(1178,17114833116),(1179,977398225181523992),(1183,1148557006153646104),(1193,299617156065637860177178992660),(1203,968374537145360519),(1206,140202632143007),(1210,1144031963700273247),(1217,29319587378422851043532808),(1218,93696104744499372198453273),(1219,12101501001654058819601),(1222,1148518522240204950),(1226,77078171553884201188122744),(1227,1130524467044843668),(1228,65289927250955013417255044),(1231,1022566885453503851782761398294),(1237,123314344747336099095494722),(1245,881501563836122166201543983108),(1251,136903493222486),(1262,125358553636981),(1281,981897982156210240),(1286,1144052852139696193),(1289,981897982156251301),(1290,138553766912117),(1292,67),(1294,1116972980930379896),(1298,74357129233564152391721113),(1316,981902380337037398),(1323,119860593524832),(1328,12953567377),(1337,1148555360645005502),(1346,954873080286290009),(1350,139646366326880),(1354,140200686117036),(1355,3416421),(1356,1906764406486890619787100750528520),(1357,12618009843414641926169),(1358,11363577188362450542617),(1359,9408812373322977894598),(1360,3383639),(1362,3383607),(1363,19607897943394122334570776875350802452),(1365,30225580658762184805892100),(1368,106115154313361),(1371,56830784658964547859598668365763633174),(1372,9335115471769868869780),(1373,93696104730989123407880214),(1374,93694961032856553415680031),(1375,140204713017564),(1376,841837009925958029095454613524),(1377,9408839395470833500310),(1378,1148536116774953113),(1381,106115691282591),(1382,7969862721992052097160),(1383,13208400242012121243718),(1385,2531613),(1387,869283249036984350),(1393,977365238222078024),(1394,13489864800),(1395,8053850184),(1396,623997346740324037168890609694),(1398,9150539889658148102169),(1401,107598678045237394344058916),(1403,3416405),(1405,139102516584605),(1408,11363739315200122454036),(1409,19275672069133640936976286897315938316),(1410,968378385771675798),(1412,2793757),(1413,19275672131039408277628379748389519372),(1414,2454411750822624829774249354067988),(1415,1139528917520589001),(1416,17114833132),(1417,8191327264457543041159),(1419,106389051204313616998465563),(1420,16577372308),(1421,106115355779241),(1422,93696104703966975552249871),(1423,7969952819276588228756),(1424,12953395360),(1425,9150274193224595308596),(1426,16980418780),(1427,16980476083),(1428,262470492037476332793191841836),(1429,136350717157473),(1430,9076622340864785694855),(1431,16711876791),(1432,1144052852273913953),(1433,14295670931),(1434,12953567401),(1435,968384434159108228),(1437,1148524019664019609),(1439,3088693),(1440,990910129817165977),(1444,37480722203628425615786021),(1446,16711868629),(1448,99440826839572078282842180),(1449,3416373),(1450,16980287693),(1451,16980222109),(1452,84931318742799567664070676),(1453,2793781),(1455,977365239832690760),(1458,855784546259771542),(1459,725165861937872960),(1460,9408663735840825090144),(1461,16980344941),(1465,7969961814377993674887),(1466,9335052421375286984858),(1468,1107986124788383795),(1469,102762974708232081482604564),(1470,17114800344),(1471,1144045712428294318),(1472,36572293687334791498874900),(1473,968374537145335958),(1474,12282405012),(1475,103367622126017478889357334),(1476,106114684526745),(1477,3121509),(1479,93091568128783305247465492),(1480,1148557007630377150),(1481,1148557009711120606),(1484,93091568025198314727579684),(1486,12953444519),(1489,93696104730989123407880230),(1490,16980336797),(1491,12147990675),(1493,100617461932165),(1494,9335160511064878760114),(1495,102762273731957281459183645),(1496,140200686051497),(1497,8412616123095850721344),(1499,841837009926003066741935742996),(1501,140204578291884),(1503,232759326963731764562383650841),(1504,3088695),(1506,990910679573217413),(1507,810733705034899477),(1508,1135026966690889852),(1511,767576928141074380455393091609),(1512,12282405028),(1513,16711680064),(1514,11363577185613537116185),(1516,99515735212086),(1517,9408979013654204031144),(1518,93090424309049696622772249),(1519,314463369482712331315556114457),(1520,1785050137593111554417577196421128),(1521,99437395542479395497345032),(1522,756683907134595081),(1523,105564391596129),(1524,864776896871931929),(1525,29319587378422851043532822),(1527,1785067471473744751977227037753366),(1528,19275672138467955724196192034754838548),(1530,1139540462325563548),(1531,869299193499607185),(1532,864791195288018969),(1533,1126004372998119578),(1534,138546586058817),(1535,1148557009711120574),(1538,103367511405016790554009622),(1539,693273020434118520414937350149),(1540,99437395542479395497361416),(1541,1144031964371361887),(1542,9224480046622218576019),(1544,549710667369995835210221011076),(1545,108314043252870),(1547,7084252354570109820981),(1548,972895731307806868),(1549,136903493329049),(1550,13134604257418382041124),(1551,103367843513964111937658905),(1552,693273020434118519865450110998),(1553,1139547610292093109),(1554,7822122132367738052740),(1555,140204713099457),(1556,140200685863057),(1557,103366958029716727928528918),(1558,102763306749625409193877524),(1559,2150128559605231334346751075393563),(1560,108505778332911723763974206),(1561,105561505865824),(1562,972895730301067411),(1563,9150553435095270719608),(1569,125356876406952),(1573,9335079428127093751968),(1574,12953510048),(1576,12953321631),(1577,389300641935207681905832873525591345864708),(1578,1107986125592780823),(1579,972894623742074901),(1580,12953313425),(1581,16845807764),(1582,139102986346644),(1583,841875697950393032850553847876),(1585,139650191532151),(1588,12550840484),(1589,1148524020133937318),(1590,1144050653183541345),(1591,16980590821),(1593,12148047893),(1594,139104060088484),(1595,56497220306621171344277607955120693330),(1598,139653278539876),(1599,12101951369863938777096),(1600,968391031027835033),(1601,139654889152609),(1603,13208413748962578186278),(1604,13208332683068834390054),(1605,1148524020133961878),(1608,954848893111279751),(1611,7969952822021810364549),(1612,1148557009710751927),(1614,869295344537821334),(1615,1148553159809417388),(1616,12953428128),(1617,1130533264211607716),(1619,125355601207437),(1620,310372082434174708282176697775766365151372),(1622,12544222866020157857817),(1623,9076798003793396162710),(1624,126037194871093920126378052),(1625,1148557009710989502),(1626,1139536064815734952),(1627,9261373529272213880982),(1629,1148555360442638431),(1630,93696104730989123407650835),(1631,102762974748767778006278212),(1632,1148557008100319422),(1635,693273021504043187489376247827),(1636,77078171589914098054824056),(1637,77078356169944825700270200),(1638,157906306158329487247986210662206088093716),(1641,1148557007630377119),(1642,9408812373322977894601),(1643,9408979024651333779576),(1644,9150589481488032718968),(1645,12618036865012607426579),(1646,138551350992993),(1647,1144034165945630846),(1648,53199119357155448965939336),(1649,869295345208918175),(1650,76774722469722402436710526),(1652,990910129817329812),(1653,614083549412826601206813065336),(1655,17114833069),(1656,140204712665279),(1657,1148524019664019613),(1658,28317776302989068642133190450579977017154502541316),(1662,250093509127236798688449036308),(1663,1148524020133937302),(1664,13208400238163494363143),(1665,2454463750953698923570775552622628),(1666,36573991003988746660413476),(1667,32519705020853701535729796371318526202652731490348),(1669,113944505377854945593819144),(1670,2454463750953219119042885543182344),(1671,9298028295846949232737),(1672,1148557007630295199),(1673,9298163434072474353694),(1674,76773910781469505353924624),(1675,13134604257418516668484),(1676,13134604253569554685988),(1677,16980345011),(1678,1139531664151838868),(1680,140203236507838),(1681,13208413748962577801223),(1682,990910129817288852),(1684,108312969494662),(1685,9408965501757622247602),(1686,1139546510713069736),(1687,13208413752811003355174),(1688,968378385771700374),(1689,76170185763930494244798588),(1690,65893578449967793822720146),(1691,8043748802220925706372),(1692,9408947485158948462749),(1693,106115154444463),(1694,106115154444447),(1695,7969961829224622252167),(1697,30830043577577798159613956),(1698,9076798001594171441302),(1700,129660762420795607546511374),(1701,1148553159809441964),(1702,16118674481697025846734401984172007432),(1703,1148548761762930847),(1704,99135643847059385736036357),(1705,117110270763165),(1706,106115624067217),(1707,1117012568382709880),(1708,68916741670855888258367620),(1711,16980590765),(1712,139104999653550),(1713,77078097816453000413569202),(1714,9371914347487110922366),(1717,12953534641),(1719,125731864331660682236395552),(1720,125906229469332),(1721,15385107034410947723332),(1722,12953321617),(1724,1144036915731349662),(1725,8117490718327281189009),(1726,1148555360443285679),(1727,140204712829133),(1728,13134604254669603110948),(1729,117110136520861),(1730,8154420255614295228580),(1731,140204511650014),(1732,262463237744553761983627837444),(1734,102763306749625409193877529),(1735,108203214751035350655295561),(1736,13134644785966536564809),(1737,1117002665260949529),(1739,1067478469435760772),(1741,767558491468895913001336619015),(1742,9298059812248247607377),(1743,1765480330611507246),(1744,1148538315999994054),(1746,102762421323925919113617413),(1748,16711868569),(1749,16711483492),(1750,12953264273),(1751,93090424349583742737989661),(1752,3088737),(1753,17114833125),(1754,1148557009173799084),(1755,139105000005852),(1757,8043649699386536173714),(1758,8523368657784919343254),(1760,139104999710880),(1761,138549740380257),(1763,7969862721992052097172),(1764,1035950523265114246),(1765,7933005268139210096788),(1766,4990042280206309504225034221305990),(1767,140201625632927),(1770,1148557009912447198),(1772,140204712665271),(1774,9076770979996205965462),(1776,140200685854873),(1777,136905774579814),(1778,215427259092119380839597580313),(1779,628947896938632791211470209174),(1780,767558489956258394258014412822),(1781,93696104730988573517668377),(1782,136905708183705),(1784,93696437024583479422345241),(1785,8191327264457945718919),(1786,1121518367436087431),(1787,19608019637851744244579809760379093014),(1788,9076770979996205637767),(1789,693273021061321329719944331281),(1792,1130525566757953671),(1794,262470492037476332790507159556),(1795,9076798003793396162695),(1796,1648386740299874343),(1797,13208620922791908884550),(1799,1148524020133838998),(1800,1040432131183288470),(1801,1144036914724708510),(1802,117110270763161),(1804,869299193499590801),(1805,1040435979809603750),(1807,933442456991602956602330890262),(1808,13872496543861586698265),(1809,1022566885453503855081363529753),(1810,792726454291046533),(1811,999917878961954963),(1812,2454463750953219119042885543182356),(1813,255046176938117856474140295190),(1815,74356907868128918665355417),(1816,139653412757623),(1817,107598678045244541303857188),(1818,140200484135007),(1820,869295345141883030),(1823,17114833101),(1827,140204712976574),(1829,693273020434010430175254290440),(1831,11437373172956055117849),(1832,765073542712670575809599315990),(1833,1022566885453503851782761398297),(1838,7969961814378463568008),(1841,968378385771577497),(1842,16577372324),(1843,1035941177416278183),(1844,7969952812676565639318),(1845,1035941177416278159),(1849,13208400238163494690863),(1850,7969952790685863182469),(1851,9076798001593164652694),(1853,1148524018119999518),(1857,9297870650066969813079),(1858,1148557008100139191),(1859,77078356079876674463203382),(1861,1148555358832697527),(1862,869283245211238424),(1864,76472749255711228795732020),(1866,869283249036984348),(1878,139646433468537),(1879,139654889193593),(1880,11342184520),(1884,1148524020133920928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc41f185c71381 0x27bc6268e15045a 0x25d44c08afb0082 0x218c291802113b2) (w 0x2ada010c787001e 0x239c46e88331542 0x269a020c7050e5a 0x3992050c9ff0cb2)) (q (w 0x1642052cd050476 0x2941af8b190236 0x27d421388ae814b 0x8ec319866d115a) (w 0xd7c2c8811b065e 0x2945ff839b0082 0x51c3a48627134e 0x27f43768b110d06))) (q (q (w 0x280c350873d18de 0x35fc4e289350b9e 0x2964b785ed0142 0xbf435185cf0205) (w 0x1c84058c3c51b6a 0x35467780a513b6 0x3c43185230042 0xdc2010c7870f26)) (q (w 0x387c39640a588ca 0x91419341038b0e 0x5d66c28640828b 0x142c56586e10289) (w 0x2704104c2ed166a 0x1e1c00780a513b2 0xf1c6e740a58042 0x25b42e78d611406)))) (q (q (q (w 0x1cf46bf8369126a 0x1e4c01080a501aa 0x296216851a8043 0x87e48e806b1461) (w 0x247421384d70bbd 0x1cc33680a91462 0x92425c8305143a 0xcbc157832905b6)) (q (w 0x7fc2f6811b0c3e 0x33bc6bf8afb12c2 0x11dc29389eb028e 0x275449a85ab19ae) (w 0x3bc467869c8563 0x38ac33787a704ba 0x286c3368a31084e 0x388c3e982030c4e))) (q (q (w 0x17b4158894106b6 0x1d7c57d896103fe 0x149c4f583a1028e 0x298c4ea8cd7094e) (w 0x26f43dc873d18de 0x25f443185f5140a 0x1d62101c021001e 0x2a2158c4850a06)) (q (w 0x13c05442d780e2 0xc1412484c9143a 0xcbc14382cd0596 0x11dc236861f0652) (w 0xa1c14483d485b7 0x287403880a906d3 0x137416d810f0246 0x171c158846d08ee))))) (q (q (q (q (w 0xbb45908b35045a 0x35430889bd004e 0x275457d85230406 0x28a101c00f0042) (w 0x28e10180211afe 0x28c06a82091379 0x3c01089d50406 0x8627a86e8801f)) (q (w 0x173c54a860f193d 0x1c5458889350d22 0x28c67883da8147 0x28e00787150a46) (w 0x25a44d684270111 0x160433586c88113 0x146cb42038ebe 0x1114032888e8563))) (q (q (w 0x2c44d839b078a 0xbf4307800d000e 0x1a442ec85cf0a1e 0x1cf42918b110eb2) (w 0x1961018d7f0e2a 0x19ac4db8089134d 0x19ac4d286690caa 0x1943508dd50bc2)) (q (w 0xf140518863001e 0x1a44032871507b6 0x196431800f1622 0x194044c66b1345) (w 0x6fc4944065801e 0x1a8439940a39296 0xf1c1e6830c837f 0x80c33582428407)))) (q (q (q (w 0xfec38a83f90dd2 0x3439e80070016 0x35fc49a85cf037e 0x81a032c065001e) (w 0x27044b489ad084e 0x25d44db81bf80ea 0x2cbc32a89a50a46 0x3702101c5810cd2)) (q (w 0x37b436b82030442 0x26dc33481be8407 0x1c5c2918975037f 0x6fa121c71b134a) (w 0x6fe29189750caa 0x2a844db8c1f1359 0x30843e986550cd2 0x1d44a58929026a))) (q (q (w 0x38aa16dc9c112d2 0xd2c1a6825b0252 0x2694082839885fb 0x1d743ac86910dc2) (w 0x6fc16d85d90caa 0x11f20dfc2030486 0x388c36382b519ea 0x1f4c5a98aa5133e)) (q (w 0x4ec09781790faa 0x3c410783910706 0x252c4da89290146 0x148c4e08c0b1372) (w 0x286403a82f50e26 0x13fc0bf40a3817a 0x26dc03584d7084e 0x19a432a890f135a)))))) (q (q (q (q (q (w 0x24a4078820f0952 0x28c03a894b134a 0x197c10181bf017a 0x19400788631346) (w 0x28c5f389c08147 0x302422e406580ca 0x3c33580648147 0xcfc367821880cb)) (q (w 0x37b4494412f97de 0x6fe60d89450e2a 0x112101c715184d 0xcf425382f30042) (w 0x2ffc467839b0d3a 0x1a5415c80ef1066 0x1e9c12b8e2b111a 0x1c4c39e866f0a56))) (q (q (w 0x18ac2138a190276 0x864da86270c86 0x17842f6885512d1 0x86432f80208433) (w 0x35fc38a873d1296 0x2fe457d8be919de 0x26b419881bf0406 0x2692010c79b0cd2)) (q (w 0x8632f802117b6 0x4be1a086d3025d 0x19443180211381 0x308c6964021801e) (w 0x32a411641bf8e5e 0x142c6b086910d6a 0xcbc3708ca70eae 0x35ac28983e30652)))) (q (q (q (w 0x2bec6258c43196a 0x2f4c32f81bf1836 0x19400780210f16 0x28aa007c00f0cd6) (w 0x3c4d940218aae 0x6fe26186b880cb 0x35fc39081650161 0x245c5658d548163)) (q (w 0x5960fc820b12ee 0x102101c60d12d9 0x8660a385fd075a 0xdca0f4c55b03d1) (w 0x25dc18589e5075a 0x4141a942438342 0x14b44f2812904ca 0x22b44198aa11262))) (q (q (w 0x294c3138631116e 0x139434183fd0cb2 0x2ae429086d90dce 0x1bb438282430a36) (w 0x17f414389cf14a2 0x6844bb846514ba 0xb6e2ab8eb08487 0x96407e42438486)) (q (w 0xbb412184c70232 0x1d6207ec2e3050e 0x3f429180a50dbe 0x59471440a594b2) (w 0xa1c37687050276 0x5961b2855b05c6 0x2794082842304c1 0xa1c52886ed02ca))))) (q (q (q (q (w 0x273c2ad836505c6 0x8644f241658e0a 0x1d7405e822512ee 0x24d452e816512b2) (w 0x156c1b280a501c6 0x1bb44e780fd1272 0x229a052ca5914a2 0x48c52b84dd05ae)) (q (w 0x1cfc116868f021e 0x1d64590875d18ba 0x29457d80270412 0x29617682e3050e) (w 0x322207ec3590431 0x2a8445c852b18aa 0x13b41414165884e 0x2304252887908d6))) (q (q (w 0x96c7158c87027e 0x18428e8187069e 0x11741fe84070802 0x59442b842708ae) (w 0x1a5461886d4827f 0x1c1409f84cb0d72 0x604596413f8bfa 0x19b4515813f098e)) (q (w 0x1b5c36f86e10e62 0x89432c875714a6 0x295450880fd13ca 0x6844bb84a70dda) (w 0xc5c52e8b350736 0xbb41f5822b122e 0x173c52b8a5105b6 0x373a07ec9cf0baa)))) (q (q (q (w 0x1734714413f8782 0x20cc1b2813b1c9e 0x1c142ad8e2111ce 0x59469e89e482cb) (w 0x24e407881fd12ee 0x294437689cf01fa 0x3c17685d912b2 0x27941af821881fb)) (q (w 0x24e44bb85c70ab6 0x9c1048a5d166a 0x19405280fd08ca 0x3c52c8a510dda) (w 0x1a7436a8a2a814b 0x9743ce88c90cda 0x361c5d18a5304be 0x25dc6e7860d0736))) (q (q (w 0x17e447880fb01d6 0x1cf43828a1105ea 0xe241b18a5d094e 0x22e447387b11066) (w 0x33bc05840eb91ba 0x3ac16d872c8163 0x273c1b180b113ca 0x27ec37687050a46)) (q (w 0x178415740eb94ba 0xe840a386ed0082 0xbdc4f282db06ba 0x295c075811b16d2) (w 0x24d42ec85cf12b2 0x29746bf89fb14a2 0x279409d829281d7 0x273c058838901e2))))))) (q (q (q (q (q (q (w 0x27ec106855b0a46 0xa54148880c8163 0x1adc1ee86d105f6 0xe044bb83a1130a) (w 0x295450882ab0406 0x3bc30f84a7041a 0x2a5c550817d0f9a 0x38c42488330fba)) (q (w 0x38a447388df11ba 0x1bb43828a110e5a 0x4ec10683670ab6 0x1a846778db513ca) (w 0x173c4ac8a570162 0x3ac49c89350bb2 0x27ec3c48a5d1afe 0x29640328a51014a))) (q (q (w 0x175452b40a5801e 0x198c05240b18b9e 0x82c6fd406580ca 0x156c2ab8932814b) (w 0x3ee2fe820681d7 0x4ba07ec2fb1b11 0xe6c2cb412f8276 0x4ec46e876f0be2)) (q (w 0x3c1c3806482cb 0x19669a81d0801f 0x11940d0c00f0371 0x1e1c521879313ee) (w 0x6820dcc00f0132 0x28dc0dc8a3f0cd6 0x14aa007c00f0132 0x23740b28aa10bc2)))) (q (q (q (w 0x154c01041658276 0x68610784888043 0x29a20dcc38d0639 0x367a0fec6750daa) (w 0x1b5464488050572 0x109c0b241fd83fa 0x3d407384a482cb 0x25e09080968407)) (q (w 0x2604504896513b2 0x8663f58944840f 0x5e2121c24d13b1 0x9362ad813b06be) (w 0x9861b280f11c51 0x1a149c1090b65 0x354214ac4db09be 0xcdc32642af80d2))) (q (q (w 0x2fea16bc8b90be2 0xbac5fb42db8762 0x95420e864085ef 0x29642a88a3084ab) (w 0xcde685872c8617 0x75e0eb81dd02f1 0x5e20eecb8f0a11 0x35aa1a0c56101f2)) (q (w 0xdd21a6c3e306fa 0x12440454353833a 0xdd63868df086e3 0x276a1c0c1331c51) (w 0x345a1c3c36706be 0x1ac19b43b18806 0xf3e25f86b8878f 0xf964d780991361))))) (q (q (q (q (w 0x21aa1fdc7271c5d 0x2e8a205ca490132 0x1c7c5c944239782 0x1bbc37889ca8853) (w 0x11162b38e28885b 0x1d54239c6d7196d 0x12263c28a7c88fb 0x58c1fa44b1801e)) (q (w 0x540bc43f582d6 0x10bc09744c382fa 0x2ca217c71304be 0xf4a0f6c1ed098a) (w 0xd3c16183071636 0x15b457642c38692 0x5fc01d880687a7 0x2c12264cda502f2))) (q (q (w 0x641f844cb8772 0x5fc28385090076 0xfc32544d982f2 0xfe691817d007a) (w 0x13ec184816301c1 0x137e1838d6a89b7 0x14aa27ac73b113d 0x13fe55085f11976)) (q (w 0x364444c859503f9 0x12ac54b8aa11172 0x5f405187d50fa6 0x189c32185591532) (w 0x171c69844ab884e 0x142e176827e8a07 0x143e30386011155 0x1502288c00f1399)))) (q (q (q (w 0x1c9c0ae85cb1b92 0x115a290c57509e6 0x12b62568525884a 0x1512293c4eb0a11) (w 0x1df436f86a1088e 0x111a2a8c71f0ef6 0xd6455d4557896e 0x15fe0b685448afb)) (q (w 0x2d4c54b8c1d0d8d 0x18c22c0c23f0df6 0x161636785ab16d6 0x32f419e806301f9) (w 0x1f5c416817d0986 0x3a407b87a48b0f 0x3de17a8de881d3 0xbda2c6c2050681))) (q (q (w 0xc04695458f8782 0x16560078a7c8b23 0xc04645805718d5 0x16ce073879c8b2f) (w 0xafe32488bd057d 0x171e4f782f519f9 0x2bdc54b8af30a09 0x83c10345cd8df2)) (q (w 0x29fa103c217040a 0xacc28e45df8cd6 0x177e2ef89c08567 0x5340ca82930321) (w 0xc841ca8964829b 0x5f208ac0e3022a 0x646031825f0672 0x29c439810d0349)))))) (q (q (q (q (q (w 0x6862aa81a0814f 0x6960b0816710e5 0xa32149c66b1381 0x3942190c8f9060e) (w 0x3c41b28b010266 0x1b8413c834e8673 0xe5454082250eae 0x17ee75685de8beb)) (q (w 0x33922fec6631381 0x174400345ff82c6 0x15bc710460d8bae 0x15b41af872c8c23) (w 0x1c9c4f78dcb128a 0x299c37684350a82 0x21ca30ac4371c62 0x14fc21c86db01c2))) (q (q (w 0x146c2d085a30a7a 0x2a5c46f86151426 0x104453786270c6a 0x1bb4279823b086e) (w 0x297401983fd14ce 0x38601984f31ab2 0x2972208c0331ab1 0x237c39684378ada)) (q (w 0x29bc3138635152e 0x197453386ed0476 0x318c4a2835f0822 0x3841fa8d6513de) (w 0x38601983fd09e6 0x18d4313865914dd 0xd7c39688df152e 0xfd44f78c630823)))) (q (q (q (w 0x18562a383fd0dda 0x1bb411d87070821 0x340a208c94507fa 0x1bb45378e310c4e) (w 0x9b464e80d48c2f 0x299c395823b0c2e 0x2e144ec461d87fa 0x110401a464186ca)) (q (w 0x185c30e86130a8a 0x10444f787270c82 0x297423684710c2a 0x15d42b88945083e) (w 0x13cc11d80e10a8e 0xd601983fd14ce 0x259419c8e1113dd 0x43406d89d9128a))) (q (q (w 0x110443988f70212 0x13cc11d87230a82 0x260401a85150066 0x299c11d861701c3) (w 0x2de467e410d87fa 0x192c12d84370432 0x13cc39385410842 0x270401a851501c6)) (q (w 0x22b445c8e311486 0x8ec53786270c6a 0x17f453386ed07fa 0x10dc10c43398bbe) (w 0x177c2fe89c1006a 0x189c2e344119486 0x299c11d8a6f0672 0x270401a80e307fa))))) (q (q (q (q (w 0x104452185df0bfa 0x21cc08489448673 0x1c8c2a08441086e 0xce42e3c51509e6) (w 0xd4019810d0673 0x290c2ef85fd1382 0x107c24a86b8821b 0x4245bf88731a7e)) (q (w 0xa1c14f82a51332 0xd9412c89ef128a 0x10442e3830f06b2 0xd428a803309e6) (w 0x290c2ef85fd1382 0xbcc08a8a808823 0x27bc15289670eba 0x4241ac825910e6))) (q (q (w 0x8ec4a282191682 0x145c0198a670dda 0x177c2fe89c1006a 0x140c4ec41159486) (w 0xd9c1b289ef1412 0x1ec408a851786be 0x29bc3138635116e 0x8ec086841101c2)) (q (w 0x27041fe8a670dda 0x38652185df0bfa 0x5341b182211411 0x290c28b89450432) (w 0x45630b8a66821b 0xce20a6c3fd0cb2 0xd428a80e1021a 0x27040198a430bfa)))) (q (q (q (w 0x384086814d0bbe 0xd428a80330476 0x290c2ef85fd1382 0x98c3138cfc81c3) (w 0x202455288010cee 0xe941d4881d051e 0x2e0458082f504b2 0x4361af823b061e)) (q (w 0x299c37684371c51 0x25940fc803501c6 0xdc08689d90242 0x25144c0887306be) (w 0x69406b89ef18c6 0x38409483f51aca 0xff4019803501c6 0x299c2ef8a4314f2))) (q (q (w 0x270201ac9c10bfa 0x4cc4c040e18cda 0x86412182091c52 0x17d2086c0e313b2) (w 0x2c044f787270bfe 0x2c840fb810d0632 0x1ec401780e30476 0x299c376872d11ce)) (q (w 0x3542ef85fd1382 0x29742ec856912ca 0x17ec540851d0a32 0x38451a84f30e56) (w 0x43652185df006a 0x17542ff8ddd19bd 0x21c428e8519005e 0x1964718414d89e6)))))))) (q (q (q (q (q (q (q (w 0x177c4e0810d03f3 0x25942ec8b30821b 0xc7c07180f11a4a 0x1ec4179830113b2) (w 0x866376872d11ce 0x178431285af0d11 0x1e7c2a28867118e 0x108422584250f4a)) (q (w 0x21cc147864b019a 0xd3c4b388f904b6 0x288c53c803f0432 0x22e447387dd09e6) (w 0x1cb447288a511ba 0x341431387270dda 0x96201fc4070802 0xc3c4908981014e))) (q (q (w 0x81c10a820512ca 0x8ec01f81f7041e 0x2d94146403f94ce 0x91c47c8105060e) (w 0x382a01fc727007e 0x864686834b089e 0x91c4c08105040a 0xfc09485ff02d2)) (q (w 0x196453781150c4e 0x28d42ba89450476 0x237445c8a5d0ae2 0x1bb42a381f90e5a) (w 0x1cac06a872714ce 0x270401a810d14ba 0xfe52185df0bfa 0x81c1f3839b01ed)))) (q (q (q (w 0x2a443940a783ee 0x276412282491666 0x259466f80f109ba 0x147c2ec85cf0baa) (w 0x17c03580e31242 0x20cc0538d0d02f2 0x1cb447382ed0fba 0x27640788b00814f)) (q (w 0x260405e820912ca 0x35454080a70266 0x1ec401f89ef0f1a 0x29740fc872d11ce) (w 0x15d42b88945146a 0x1cac11d810d0a8e 0xd453386ed09e6 0x290c2ef85fd1382))) (q (q (w 0x251464089d8807f 0x3aba053c35f06b2 0x27bc3938575029a 0x17fc28140cd814e) (w 0xd9450489d90492 0x27bc066894506ce 0x270401a803f014e 0x73201ac5df1486)) (q (w 0x6ca01fc0d701be 0x3c75740a78b46 0xd62ef8035149e 0x15a4066c0e11469) (w 0x26fa070c29314fe 0x10d4003410d8cd6 0x125c45541159a6e 0x35d20a6c5a10972))))) (q (q (q (q (w 0xeec53041b38452 0x81e1df8d7c83f3 0xf8a10cc60b1a71 0x874628424389be) (w 0x98e210831084b3 0x36c29f85a50dd1 0x381c223429381ae 0x18c3cf43199b42)) (q (w 0x10a44eb433980d2 0xfd63c3878d13b2 0x104627985750a75 0x53428884bb07e9) (w 0x1a445fa4435939e 0x8ac33684e2886f 0x271435989a307d6 0x14440a6879307ea))) (q (q (w 0xfd621a89cf092e 0x25aa225c7271449 0x334c1af839b199a 0x3a444e2871f1966) (w 0x14443c3879313b2 0x24ac5e3820f0abe 0x10b44e7894d07ea 0x22ac3e885d31396)) (q (w 0x125c0a685ab086a 0xfd62bc844a829b 0x5344eb878d139d 0x15cc279853a829b) (w 0x34046cd442d8e32 0x1c7c1ec83da886b 0x112e2368e1287b3 0x273c044878713a9)))) (q (q (q (w 0x140e1788e1889bf 0x10a635086070851 0x145626f893513b1 0xbb428bc7750d71) (w 0x1e4c4e289a3166a 0x2764288850f0d1e 0x53604489d5029a 0x143e2a281870a75)) (q (w 0x1c7c4e28cef1a95 0x5343c989d90a22 0x275426f89cf0a2a 0x1c7c6a5414d8112) (w 0x36f2288ccef09bf 0x58c1a745158882 0x325a2e3c7270612 0x1c8c29f45df8232))) (q (q (w 0x11fc06b83f68beb 0x16a206bc42d1bea 0x37ea018c5190062 0xb2c05a442d842a) (w 0x16a65c78bae816b 0x2bdc45487b101fe 0x24dc28d45fb9142 0x16ce07a85b28bfb)) (q (w 0x7f230ac1571599 0x4c43cf41fd8c86 0x1e1452c46178256 0x18d627c8bac8c3b) (w 0x292c075856f1451 0x1d1410840eb8cca 0x236c60b8a068423 0x292a18dc6f10636)))))) (q (q (q (q (q (w 0x11d2320ca3f0132 0x392a324c1090232 0x3824567464d81e2 0x1a02332c703190e) (w 0xb2c0f6466f86ca 0xc2e010830a83db 0x3aa1b8c29d06e1 0x1c4c41340eb82e6)) (q (w 0x5a60b484ca8ce7 0x38ca1d8c6f90761 0x15ac21644cb8df2 0x84636e8210885b) (w 0x1732337c5670cdd 0x1c140f445cd8806 0x40e388810283d3 0x982097c70f025d))) (q (q (w 0x1c4416b42618de2 0x1116377844485af 0x64221ac7110869 0x7ec0434191826e) (w 0x250c07c89d6810f 0xbe608282f883f7 0xfdc1fc83fb111d 0xd5c37b831c87f7)) (q (w 0x158c515467585ea 0x1bdc1ca85428cef 0x5440ad88a68a87 0x1a1e6518c6e8d03) (w 0x158c39646a18d16 0x3c4df46a38dde 0x25fc6a78cdc8d5b 0x17842f585ed1502)))) (q (q (q (w 0x1b04081836f0d2a 0x85448f436f8d7e 0x1fe02f807f02fa 0x25c4eb85b31601) (w 0x1e74261820f12c6 0xebc41f835f143e 0x204a10ac3d712fe 0x20fc297884b0c8a)) (q (w 0xcd410a83af09de 0x9742aa813b0e1e 0xf0459a433587ae 0x4ec02085eb1502) (w 0x17b419a43af86be 0x105453243358bc6 0x135431285ab1a32 0x130c07187b707de))) (q (q (w 0x8145198e291a1a 0x85427284ed084e 0xcd4339852d170e 0x745208a1f14ea) (w 0x9744df842f0276 0x237c54b88e70f62 0x239445288dd1542 0x1e1c1af87070e5a)) (q (w 0xfbe3318a14866b 0x18cc6c0848b0d11 0x9fc1258a650c4e 0x3434077805f118e) (w 0x25c4b1820f0342 0x2c6c4bf8b9913ae 0xe941b687b1152e 0x239c46f836b0502))))) (q (q (q (q (w 0x96c1f7872d066a 0x745208707143e 0x26fc1af842f0276 0x17b417d82148343) (w 0x394c19f863b0bd6 0x239c46e88330f62 0x40c1b782bd0e5a 0x7452087070342)) (q (w 0x26fc1af842f0276 0xebc74180408207 0x4ec1af810307de 0x83c1304103937e) (w 0x85617583e28343 0x2b416884bb0189 0x147c2e885d71792 0x91c0118033051a))) (q (q (w 0x1abc062402384fe 0x7cc54082a30ef2 0x12c028878904fe 0x2902151c34910de) (w 0x1ec418d8bdd0046 0x8ec381861111ce 0x1dc32c827f14da 0x19b451982a31c4a)) (q (w 0xc04184830713ae 0x1b6c17986e10dce 0x2832011ca0706ce 0x281c011834b0e42) (w 0x1c6c53e821505de 0x7453e40238696 0x1d0c302877a842b 0x43608682148547)))) (q (q (q (w 0x1bc45cc88371601 0x544437421586b2 0x9c66e42eb82b6 0x29f217dca5b137e) (w 0xbee4df82fb0cd6 0x2cd218dcd0f19b9 0x1e1c5408335952a 0x296c197824519ba)) (q (w 0x17842e68d6e86db 0x91412584df14ca 0xdbe0868a4d0476 0x29341b68da914f9) (w 0xdb617d8a41021a 0x29040868da91499 0x178458643af85f6 0x9fc331867d0efe))) (q (q (w 0xbb45408d9d06de 0x16f466e87870456 0x258c071810d149a 0x41c43785c50226) (w 0x158c1b6818b022e 0x28cc0fb83af14fa 0x296c17d8a410cda 0x296c18d8a7c86df)) (q (w 0x17141b781950af6 0xdb408b810705d6 0xbec520810d149a 0xc6e1808b8285f7) (w 0xfc21b6c2fb137d 0x100c28382cf091e 0xce433c845c86df 0x1a7446488cb100a))))))) (q (q (q (q (q (q (w 0x2a84602833c875f 0x9d220ac713154a 0x140b642758646 0x13cc06b8d588647) (w 0x2e605c81e481af 0x275a245c1350a55 0x2244ea878d029a 0xa9c04d4089939e)) (q (w 0x1ac1008d0c8137 0x8062608e6a829b 0xbb42ed8c431ad5 0x12ee5928cb4854f) (w 0x292a26ac78d1489 0x1e4c52244ef8cd6 0xe542fc452d93f2 0x195a2e2c0ff0af7))) (q (q (w 0x265c30c44238846 0x2a5459a89b08bf3 0x1e1c5888a4e8c0b 0x1a44302463b948a) (w 0x29143c38a4f0c76 0x181426a8a4c8c0b 0x1e3452044d58a5a 0x2ccc699452d801e)) (q (w 0x2c6a322c61f0c77 0x1fc11d827f18d2 0x1cb447387dd0206 0x1c1409d835f14b6) (w 0x3c17d89430ab6 0xbb411683e880ff 0xbec4a180231aa6 0x514082834902be)))) (q (q (q (w 0x1fc4f683150602 0x2852011c00f14da 0x8e00780230cce 0xeba03fc00f07dd) (w 0x336c259876909da 0x17c442f852b0a5e 0x2374472876f1542 0xd7c097872d04ba)) (q (w 0x1fc0aa89ed0276 0x29b40118a33084e 0x156c50f8a750e0a 0x8e00782fb1286) (w 0x3c54085eb14b5 0x40e50a872c80ff 0x9343ed88e50cc6 0x163c071891f0416))) (q (q (w 0xd7c2ad87050c3e 0x25c4b1836d1286 0x194c0114097801e 0x9bc134864482bf) (w 0x394c04b807e849b 0x40c0f488dd12fe 0x250c2ad870506be 0x258c0718a1506da)) (q (w 0x9a6007861f0242 0xbe6180814505f1 0xbdc03f839b0081 0x82c4bf891f012e) (w 0x4844b18e2903d2 0x156c382861f01c6 0x4ec126815f142a 0x250c17c89ed06be))))) (q (q (q (q (w 0x130a04bc00f06da 0xe6c0238d43046e 0x1042958e530ce6 0x4ec321855b143e) (w 0x2a841b6894306be 0x130432e838a8083 0x1a9c3c082d10422 0x178403f871d077e)) (q (w 0xa1c15582d90082 0x239c46e87dd012e 0xbe44f6835f0206 0x148c126815f142a) (w 0xdb44a1855b0e0a 0xb1c59a4041801e 0x9a2023c0410046 0x8c12d80470cc6))) (q (q (w 0x9ac32240478082 0x8c02389ed04ca 0x2902011c00f0082 0x181c66440418b7a) (w 0x1fe0ad8514808f 0xf8a04bcc5b0111 0xb24146810385d2 0xeec3218275060e)) (q (w 0x7e448c415f8e42 0x189c3e9842d0cbe 0xd2409487a709fe 0xeec3cd842702be) (w 0x15643b686950bc2 0x1e14086415f8e42 0x43452041e98132 0xa9c1f541f9949a)))) (q (q (q (w 0x8de2dd85088423 0x1f2a126c2c704ed 0x2c7434c825d0436 0x6a459b421b8756) (w 0x21320d4c7430c02 0x1c1c2be833f056a 0x32ba134c2f506b2 0x306213ac71f0c02)) (q (w 0x2eec1be42b59826 0xe62164c28d152a 0x3e438542438486 0xbde3c38a2a85a3) (w 0xbdc51a8bb11359 0x5560aa84ba85ef 0xdec28f82b100c9 0x7460e886df0b4e))) (q (q (w 0x29340fc8023137d 0xac61b689428047 0xbe62dd85c312ad 0x1812036c06d1381) (w 0x19b403642fb801e 0x3c522406d85ee 0x37e06f81ac85ef 0x155437b80f9176d)) (q (w 0x9c61db8270862b 0x28e2053c0a70399 0x8da0e6c6f50de6 0x43437a84e70a92) (w 0x43c19642378132 0xddc2f3432d860a 0x341a1bdc6010c6a 0xad4044437d8536)))))) (q (q (q (q (q (w 0x19603281d2856b 0x26ba194c3290111 0x2f7a1c5c9ad0806 0x207c3634399840a) (w 0xebe07a8069180e 0x19d21f7c357154d 0x12ce1ab8179103e 0x139c2a485bb0a09)) (q (w 0x264560810c8977 0x173c018851a8983 0x2f9407640318e7e 0xe5c3ac40ed921e) (w 0x252c5f589b2872f 0x103c69c89af0716 0x195403a860b027e 0x197c4da86690e32))) (q (q (w 0x243c5f28d4c827f 0x8144a581b300ea 0xdfc2b2807517d6 0xdfc20189b3081f) (w 0x4fc4b4865f136a 0x35c6fa83228987 0x130c4d7857308fe 0x19a432f81730662)) (q (w 0x232c34e40d7827e 0x183c0728339094e 0x88c12b8a991296 0xfa43a181f70452) (w 0x1d7c03a89a914e6 0x26c421385590bc2 0x1a5432a89b706fe 0xcf414780fc81cb)))) (q (q (q (w 0x3941cd8a95197a 0x217415789b301da 0x14ac44688891066 0x109c3d3842f04ba) (w 0x2d344d885591c56 0x26e403a89a90e22 0x197c4da862706fe 0x1c542218655136e)) (q (w 0x1b8453940e58bc2 0x15cc4d882fd02be 0x2cbc1dd89b30a8e 0x1d42f080e5134a) (w 0x26d41bf8655136e 0x90a072c7150cbe 0x3b638a86550776 0x3f638a844307c5))) (q (q (w 0x3944d7838b081d 0x3b44da89a50266 0x11246d489290cbe 0x182c4b489b306fe) (w 0x25a42f08d38827f 0x140a0afca9b0a56 0x8a461442578736 0x22343ee842d121e)) (q (w 0x109c38a807502be 0xdfc2ac8655136e 0x57e4d989b10276 0x36440f284b50f4d) (w 0x22b43f885ed03c2 0xf0420a858712d2 0x189c14783e30736 0x26d46a589bf04ba))))) (q (q (q (q (w 0x110c0728c27025e 0x1c544dc89a90cbe 0x26bc09d85590e1e 0x109c03a820f1bca) (w 0x252c32a89b706fe 0x3964d889b302be 0x39607280ed1349 0x17a42f18d9103f9)) (q (w 0x21f41bc88b91166 0x26cc25d85bb10ee 0x26d40e686270716 0x37b432f89bf135e) (w 0x26c40728929184e 0x112432a89b71352 0x39638a875f06fe 0x4cc4b483c101f9))) (q (q (w 0x24a407689a501ae 0x35e0728da9027e 0x252c4c18c5917c9 0x3961bf807504b2) (w 0x200c31284510791 0x1a43d288b91142 0x4ac098887715ee 0x2fac2de84611306)) (q (w 0x2f8c4c340ed840a 0x3134114890f17ca 0x17cc4d280ed1296 0x3944b48399040a) (w 0x270438480751352 0xdfc32a89b701ae 0x31d404440e581f2 0x8ec1bf856b01ca)))) (q (q (q (w 0x22cc1d884cb0d06 0xe2c2de846110fa 0x26dc3138449135e 0x3b6494837f0caa) (w 0x3f64df800f138d 0x32d44c385ab16a1 0x3940d98089121e 0x36a449480ed1296)) (q (w 0x26bc1f2838b0aba 0xdfc224862d01fa 0x1e146d589bf1366 0x35e06b89c11366) (w 0x33f2072c6970ed5 0x2e4a076c40d047e 0x1c7c3038a9f097e 0x26c4279839701fb))) (q (q (w 0x26f46e1873d001e 0x370a095c9c101ae 0x4be06b89bd0132 0x2caa098c1571b8d) (w 0xbfc288413f81ae 0x26fc58889350942 0x26bc09789b1027e 0x4ae0da89c10256)) (q (w 0x1bbc2a380750e59 0x19ea097c0d7137a 0x25a449480d903fe 0x6d403a860b0af2) (w 0xf946e140758a8e 0x1cf4637867081b3 0x26c403a878d137e 0x4bc47387dd003a))))))))) (q (q (q (q (q (q (q (q (w 0x1d606b89bd0e0e 0x26f43c68c27137d 0x1d603a871d01ae 0x140406b80d91379) (w 0x1e3467789be81b3 0x36406b89bd09be 0x10a41cb407580ea 0x26f43c689bf0e7a)) (q (w 0x1e3435640d981ae 0x35c4de80d91362 0x27040958075135e 0x1d7434884de80eb) (w 0x2d5c02285d30c02 0x3661da83e50852 0x24611482f10121 0x1d44a580d91b85))) (q (q (w 0x1d606b89bd1382 0x1e344df8e470485 0xeec39080d7137a 0x19fc04440d9934a) (w 0x270403a80d88257 0x1a407a817a80eb 0x4be383838081b3 0x4fe38381330299)) (q (w 0x26ca0abcc730111 0x18bc5ee407580ea 0x239c3d886d10d9e 0x57e07c88df15ee) (w 0x20a4061804f0aad 0x1362061c201011e 0x48404441cd81f2 0x1e1c03a89a68243)))) (q (q (q (w 0x270203ac9b30f26 0x35c4d3878b1c7e 0xabe03a89bd1366 0x33bc315837b0519) (w 0x179c5c982cd0cbe 0x1c6432a80450c02 0x269c3c589c10852 0x1d44de89b301ae)) (q (w 0x18fc157800f1362 0x1d44de80d7134e 0x182c39a40459366 0x35e089808880eb) (w 0x44e23b86010631 0xa8a157c3050111 0x93c04442cd879a 0x9161228088849f))) (q (q (w 0x22217ec30f0619 0xcac0444305864e 0x46e08d8088861b 0x49218cc32f0111) (w 0x4740444125861e 0x42e0858088823b 0x222083c1070111 0x45c044410f821e)) (q (w 0x48e0918088822f 0x222124c2490111 0xc9404443018602 0xc0e18180888647) (w 0x222125c24b0111 0x2f44044425184a2 0xc9e5d58088864b 0x222195cc5f0111))))) (q (q (q (q (w 0x32c4044432f98ee 0xde65c280888673 0x2221bdcd1d0111 0x35c404443819b06) (w 0x9e01380888717 0x2221cbcafb0111 0x2f6404443c99cca 0xf961ff8088879b)) (q (w 0x2220f9c30f03e5 0x2c6404443ff98ba 0x10565d38088881f 0x222104c2090111) (w 0x514044417582ea 0x95612a8088828b 0x222217c5910111 0x165c04444519666))) (q (q (w 0x7ee18781fa88ff 0x222187c31b0111 0xac4044431b86da 0x84610880888563) (w 0x222011c0230111 0x18ec044432d865a 0xa9e153808886db 0x1b1a044c1550111)) (q (w 0x32a0aac40d16f6 0x195451d40cb89c2 0x7ac05a440d947e 0x7ae035864c816b) (w 0x10362068099148d 0x12863a283030dd1 0x12d62a784e71b19 0x35120d7c5a3035d)))) (q (q (q (w 0x105c2da44bb8e3e 0x345c5c5850c897f 0x15c466a44c38de6 0x8ac46644cb89e6) (w 0x1d0c300877689ff 0xd6419f45058e3e 0x264086450d85ea 0x4362588a7e8133)) (q (w 0x26f4538854b0101 0x157452c4081803a 0x1c9c65088f88a2b 0x14be0ae8a1d0612) (w 0x198c328818b11ad 0x220c0d78a6309b6 0x29f44508af70472 0x3fc3c285bd0c4a))) (q (q (w 0x89c48e896109ae 0x17cc29781f70456 0x33fc1448a7f14b2 0x287427d830911f2) (w 0x5740ea85150e4e 0xa943ab8a7c835f 0xb0c53f827f0f0a 0x153470786e10642)) (q (w 0x26f44b38e3904d6 0x5740ea872714b2 0xb7467042c38012 0x6ba16ec289123a) (w 0x29c0e941af8586 0x38e44de40a78512 0x1a4c34342c38642 0x220c1fe8a6304a6)))))) (q (q (q (q (q (w 0x29f44508af70a0e 0x7dc2f987850c4a 0x40a129c5bd01fe 0x25841298a7f0776) (w 0x8ac48e84d7044e 0x6bc62682c314b2 0x40e28a872702ba 0x7720d7cb5902f1)) (q (w 0x77637e8b5315ee 0x2044f581031495 0xcfc0ec8ba28103 0xb7c1f1410385ea) (w 0x94e4598d8083b3 0xb0e26a84ef1361 0x1c1c15c82bd0845 0xabc19442bd86b2))) (q (q (w 0xcfe59a824285bf 0x296a277cc6d14b1 0x2fa228acc83151a 0x12ca297c1f707d6) (w 0x8c50345498276 0x15360078a4a8a97 0x35ea127c24f0619 0x2b2c0f7454f8bae)) (q (w 0x377430980550442 0x7be0ad80590a82 0x10e5d180430af9 0x120e283848309b1) (w 0x2c020aac10102a9 0x11226cc657167e 0x30ac52542d985b2 0x57c31845579462)))) (q (q (q (w 0x1b0c6b945738806 0x163e07182ce8b0f 0xcaa2c8c23b0d41 0x2bdc20183390b0a) (w 0x1374063432b952e 0xe9455e40ab8156 0x100c129887c818f 0x2c4a129c6f91106)) (q (w 0x56c2918a3116be 0x4cc1d683ee8b0b 0x30622cbc70d040a 0x19ac0224025804a) (w 0x169e33180448b47 0x1e62136c26d0089 0x258a2dac12d026e 0x112020c2f90082))) (q (q (w 0x1b4c5f8407d80fa 0x11dc2ee45e78d82 0x3e40d745eb88da 0x196402245f18dfa) (w 0x183e33680448c0b 0x1aaa30fc0270089 0x56c0c9804f081e 0x2962316c5750236)) (q (w 0xc62317cda90f06 0x924022463b822e 0x118a31dc63b0c7f 0x18fc18c4295852a) (w 0xb7e08382de8c8b 0x11231dc63b114e 0x1cc0224651848a 0x9be13780448ca7))))) (q (q (q (q (w 0x2c946378d791c01 0x1d9419980b88cb3 0x2e622d84570d46 0x22ec46f86470c96) (w 0x189c20187ef10b2 0x10f432c8a510656 0x1c043af86ef0842 0xbfc3ac43338ac6)) (q (w 0x116e29e84730896 0x2794220833314a5 0xe6c22d805b061e 0x7dc51b82a707c6) (w 0x183c52c8a2b0ebe 0x36a40ad862f0636 0x2b5c11083d716ce 0x118a187c22b122e))) (q (q (w 0x112199c49d0932 0x1b9c1a68a95028a 0x36ec38f84730a82 0x56c1878a5d04ea) (w 0xb6416441458012 0xa7e3708305053e 0xa7c1a683031ad5 0x91413f429f87c6)) (q (w 0xa7c54a83df008a 0x36ec0a2804f00b6 0x241878a5d04ea 0x187c161863b02b6) (w 0x321c05c8ace828b 0x1fd445c885f11be 0x22dc45688b5152e 0x2a542018d8114ba)))) (q (q (q (w 0x1141c5824514a2 0x1c1c11d839b0dde 0x17ac6bc850e8173 0x145419483ff0dce) (w 0xf5c5b38245152a 0x11418c840f0442 0x7dc51b80b90842 0xc64115891715ae)) (q (w 0x2cc371843e8173 0x1740f682cb0a1e 0x294c137844102b6 0x103c11582210172) (w 0x187c1e68da914b2 0x2b8c16185470c76 0x2ce0a2818d0316 0x11205ccb350089))) (q (q (w 0x1b9419441458496 0x2ce05980b883db 0x2ce0598b210089 0x2332122c6e70651) (w 0x18b415a424b844e 0x6b2137c11b0aea 0xc6a14fc60b0c02 0x2cc02284650f1a)) (q (w 0xb263c680b2856b 0x62c194840f1ced 0x115c2f0842108b6 0x135c42c88a10c4a) (w 0x359426989210656 0x1e1c63e8a43146a 0xbb45c4866d150a 0x9c33189dd0412))))))) (q (q (q (q (q (q (w 0xc6c108822b03ee 0x1cfc6f342498492 0x62c0c086d70dbe 0x35820c0c3ff0eb2) (w 0xc1416386e10606 0x6042d5824904fe 0xc6c104821107c6 0xad405982c30592)) (q (w 0x116a124c04505da 0x63428a82df07ee 0x9c1138221030a 0x320a039c07900e6) (w 0x1cc10880b3056a 0x92415a80450586 0x8240c0821080e7 0x189419588a08303))) (q (q (w 0x1be448e85f309ae 0x16ac0fb822b12fa 0x8441048a630aba 0xc6c3318a310302) (w 0x28fc53f87850cda 0x2cc16180271b52 0x2cdc2a0402780e6 0x28740ad8a3116be)) (q (w 0x5440ad8a1c8303 0x9e01380448413 0x298a113c27f0089 0x76414642498b4e) (w 0x298c12884a1152a 0x14cc31288a10b9a 0x7b40fb85470bc2 0x16ec18c823b09ae)))) (q (q (q (w 0x247438f8c270636 0x28fc466818b09fe 0x137a0f6cda904de 0x62c18c81ed0ca2) (w 0x1cc0138b5f119a 0xc6a0f6c2c30166 0xad62d585bb126a 0xb1e38f8c270635)) (q (w 0xcba037c22b00dd 0x2872164c8a115ee 0xb7e3228da905be 0xb7c08b81071439) (w 0x110c28b41079b52 0x1b7c023834d0666 0x6042c28b371aae 0xc004871f1462))) (q (q (w 0x189208bc15b04ea 0x15042f084e50592 0x2eec1a642c98a7a 0x298c1288a9503b2) (w 0xb242208a6b04a6 0xc8c08b855d09ae 0x7dc163871f0476 0x9d40d684ff123a)) (q (w 0x41c004824b02b6 0x9bc51f82b503da 0x62407182210166 0xb0c0138da9119a) (w 0x142c022425180e6 0x135c164805b05bf 0x45a164c15b0aba 0x94416481810dce))))) (q (q (q (q (w 0x7dc163871f0312 0x6b400184ff123a 0x24125815b04ea 0x28fc15a81ed020e) (w 0x233411080b304de 0x1cc16180271b52 0x13c12285408167 0x41c0ad80b30326)) (q (w 0x1cc013871f03da 0xb141f140278586 0x1944039ca95051a 0xc0c18c8097081e) (w 0x12e427140b38652 0x41e3bb86b90f66 0x9a08bc6511529 0x1e0c01a4181801e))) (q (q (w 0x3c18d4189803a 0x9c059818883db 0x7b405984ef0632 0x132059c5a3004e) (w 0x28da026c01d14e2 0x2cc08d8b230a5a 0x1e1418d4189804e 0x46c51b818103db)) (q (w 0x62c46641818166 0x290c128cb7d048b 0x2cc08d81890302 0x1bd417c87a08303) (w 0x5bc141426f8132 0x256426088771542 0x46c06b80e304de 0x26437a84e70166)))) (q (q (q (w 0x109c30781810786 0x297206bc02706fe 0x25d20b7c0b304a2 0x148c110818b16fa) (w 0x23340c5c0b3004e 0x8dc43b8aa10506 0x139c1bf80b301c6 0x9c30781810786)) (q (w 0x2602128c0d702de 0x17b40c5825118a2 0x8dc43b8aa10506 0x2cc07180d702de) (w 0x183c0c083c309ce 0x29fa06bc37f004e 0x74518416f803a 0x35c0c0860f004e))) (q (q (w 0x746f0897c8317 0x7a40b782830bda 0x38c11b88771542 0x6041e184e70166) (w 0x62c06b80270c1e 0x9c0c080d702e2 0x9c026804481af 0x10340f6404d8312)) (q (w 0x2cc39585230236 0x195406b8a53004e 0x9143974027809a 0x19540138de314de) (w 0x9e05980d7009a 0x2a02026c4fd0089 0x35e43c681050472 0x172c6fc8ddd0692)))))) (q (q (q (q (q (w 0x29fc4f78a5d0e4e 0x27b2059c15b0b46 0x27ac4f2878d1afe 0x37e46ee800b1c1e) (w 0x56c2d1871f04ea 0x234c4f640d787f6 0x1ae208dc9e50f1a 0xedc1ef8b7f0d1a)) (q (w 0x65408d8349020a 0x1e143ac8a7c8237 0x146420f811b14b2 0x184c6bc84e30b4a) (w 0x1aac6ee844b166e 0x2cc2d180591bf2 0xfec0ad806f01ae 0x27aa02cc6150cb6))) (q (q (w 0x2cc02c87270766 0x196c2d183fb01ae 0x196c1fd807f0c2a 0x136411d82de80b3) (w 0x9c3c68a330ad2 0x12940cf84f08167 0x1d2c09e81c311aa 0x18cc5c084070e9a)) (q (w 0x1de411d839b1b02 0x2b3c176869504fe 0x22e445987af008a 0x297440e8823104a) (w 0x1e0c2bd83950c4e 0x28ac7468e9514a2 0x1c1c0598a5b14a6 0x9c17a81731432)))) (q (q (q (w 0x358c59a40d783ee 0xbb40f9828905fa 0xcc4013862b008a 0x196c3c28a7f0b4e) (w 0x168c52c805900fe 0x2afa08dc05b0a6e 0x234c309800b093a 0x46c53e84850a32)) (q (w 0x46e2d18615097a 0x13140b7c8d30c25 0x1e1453e861500ba 0x2964355871f14fe) (w 0x107a0b8c5a302b6 0x3020c0c5191b6e 0x1894229879f0106 0x22941a1864b01a2))) (q (q (w 0x20cc3e488b911aa 0x1c4445b88ad116a 0x4f46fb40c189ae 0x7c189819f0f4a) (w 0x304318863306fa 0x20243d5881505aa 0x1c4417a8391071a 0x1892060c6270df6)) (q (w 0x22843258631089a 0x1fa43f388b91162 0x302068c6270fca 0xeb40438b290e6e) (w 0x100438884d701a2 0x1bec319823d0c62 0x67c43341898c4e 0x4f43fa879f03c6))))) (q (q (q (q (w 0x27c47e86cd1186 0x7c20081890d32 0xeb438886310c66 0x21a0c4c6270df6) (w 0x23f434c87610182 0x3440c488ad1172 0x298c1ea86fb06d6 0x2e741398663166a)) (q (w 0xcc450c83d70d06 0xeb4535871114e2 0x28c426b8a7f12fa 0x16ac12d85a3004e) (w 0x5bc25381810eae 0x29fc3c28a7d02e2 0x1aac239871f0896 0xdc02c85e10236))) (q (q (w 0x25840c980e303ee 0x296430a807f1cd2 0x1bc2d1891d032a 0x18e46cb408782b6) (w 0x121428c80c18eaa 0x37cc53f878514fa 0x29640438ac31c02 0x1452043c15b0b46)) (q (w 0x56c5618e010182 0x7ba060c519010e 0x234c6db81ad0dae 0x112c28a841f0472) (w 0x127455f80b281a3 0x34413a86070016 0x39a402c86150cb6 0x21c0ad819301c6)))) (q (q (q (w 0x342059c0c10a32 0x196c0598df90e3e 0x21c0ad8e690c2a 0x1ae2059c0c10a32) (w 0x1d143b680451636 0x106424a849d01ae 0x295c28a86f10a02 0x9746c440d1804e)) (q (w 0x66c0818083010a 0x16ac0e181c5033a 0x1ebc21080d10a32 0x20946fc86ab154a) (w 0x1c7c13a8607103a 0x296c28a83950af6 0x7dc01b85231432 0xd64383819301c6))) (q (q (w 0x3a540b98e8d004e 0x294c52a806f122e 0x20e03f815b032a 0x295c0588531157d) (w 0x345a068c2750c0e 0x2a5c45f864b089a 0x2944415882f0c4e 0x1a0c3458ba30846)) (q (w 0x1b5c02e875704b6 0x184c6ee843d098a 0x34452e83ad11a6 0x294c5158e8d0106) (w 0x65403f861502e6 0xd64378870702b6 0x1e1c070407f804e 0x1c1c1a6839b0846)))))))) (q (q (q (q (q (q (w 0x1b6c02e825b06b2 0x377421e84c50dae 0x6b403f80271af2 0x56c73486150b42) (w 0x36c4312405d8cb6 0x367451985690e5a 0x181c00585d50f1a 0x2cc2d585a100ba)) (q (w 0x7dc03785e100fe 0x1bc4383815b032a 0x9c02c808706b2 0x17542e7800a80b3) (w 0x37cc060851500bb 0x56c04380591586 0xeb452e40598c1e 0xa6a037c1731d1a))) (q (q (w 0x73c160831f0da2 0x18243018a5680ff 0x2c3c01881148107 0x295a018c43909e6) (w 0x18041ed80878d1e 0x1b6c52e8cb31622 0x51c6a488308167 0xaa2060c5ed157a)) (q (w 0x9c412140d185d2 0x8e41718225020a 0xd340f380de81af 0x1d4c34888f9020a) (w 0x259c02240df989a 0x1e2452e41038602 0x46e1358044822b 0x56e4b0820d1281)))) (q (q (q (w 0xc920b7c11b069d 0xdbc1d841718ca2 0x6262ec85f88303 0x2a540078b9110e9) (w 0x62e437873d1abe 0x21cc0cac787114d 0x3c43a418b8316 0x11d40c588eb169a)) (q (w 0x62e437846f08f6 0x21ba0f1c7931439 0x2d340f141e7801e 0x21d40c5886d114e) (w 0x183c2e4418b83ce 0x78e23a846f08f6 0x334c2a08dd902d9 0x1e1c43688730e3e))) (q (q (w 0x102c1fc83f70f26 0x11d4237886f08f6 0x11240c581730b16 0x8e20f1c72b03c6) (w 0x1140c183350bba 0x1e4c3c3886d10e6 0x11ec0c581e31136 0x229c23a846f10de)) (q (w 0x60c2d188ea8307 0x60e23a846f08f6 0x24fa028c0510169 0x9c41d40b5804e) (w 0x78e3c384b08317 0xb320f3c4b50131 0x1c1c2be41e98e42 0x7be18a809883db))))) (q (q (q (q (w 0x242089c71f0225 0xd5414b409189c2 0x836383850c83e7 0x2ac20ecc3bf03b1) (w 0x15841cc42258452 0x1d638f8074846f 0xa4a021c7070085 0x1bf42fd40dd81ba)) (q (w 0x6862b681a08487 0x552122c7070845 0x1af40af41558dfa 0x3b608080ec82bf) (w 0x4ba080c7110321 0x15bc09f412f86be 0x646384821a827f 0x74a0a6c56f0299))) (q (q (w 0xb8402241d183a2 0x86e172804483a7 0x112123c2470089 0xbbc022425185da) (w 0x1e603c804484d7 0x11203bc0770089 0x994022407180e2 0x99e133804484cb)) (q (w 0x112137c27d0089 0x1be4195404584f2 0x73637e81cc84e3 0x60e453878d0305) (w 0x7b2139c3bb067d 0x10c43324279875a 0x9fe2d18a1c84fb 0x34842a841838306)))) (q (q (q (w 0x1bbc29342838782 0xd941b3854a8527 0x5ec00b831e852f 0x171c0c1417b81ea) (w 0xf4337429b80f2 0x10940c0403d9a46 0x32e13580ca8303 0x3a607485270f49)) (q (w 0x2c5c403845507d9 0x43f081a308d2 0x35215ac0cf0076 0x25f428086410d62) (w 0x1894267808a8583 0xfc415a85e50502 0x21fc6568baf091a 0x1e7c54e87bd104a))) (q (q (w 0x5fc01d814b0f32 0x3e412181dd0faa 0x2b4c54e4281819e 0xec140814b038a) (w 0x3e40ee87d502fe 0x1b4c58540cf819e 0x5c00c80131606 0x20842d440138dfa)) (q (w 0x33c0e187e910f6 0x7743ea817f0026 0x1daa00bc0f90dfa 0xfcc15c84c90bde) (w 0x23ec43d88211746 0x3e43f287e9154a 0x11842c140198756 0x20b45d18aab04ba)))))) (q (q (q (q (q (w 0xe341d5839110f6 0x1a6c3b540cf8f4a 0x32b424681cd0bca 0x2e8c12e80668297) (w 0x23fc0a588811066 0xe341d5879f019e 0x21fc0a540cf8f4a 0xa0640e882511f6)) (q (w 0xeac14080cf063d 0x3e43cf87a5071a 0x24040a540cf8dfa 0x52e415883315ee) (w 0x15dc48d806b1459 0x27fc4bd8a4718b2 0x2e8c12e80cf0caa 0xe5404c83890296))) (q (q (w 0xeac3c382f50e1a 0x5fc1c183911012 0xae43b5409981f2 0x21dc41988fb1746) (w 0x119c2cc81cd1102 0x2640e081a308d2 0x1f7c38680f90032 0xe0c1c888090756)) (q (w 0x22c05d86248033 0x1892045c7bf0bca 0x70404584870ec6 0x220457b87ed1142) (w 0x64365859d0a12 0xe4407c86fd02fe 0x17943b540198fbe 0x2aac20486cb0572)))) (q (q (q (w 0xc7c6568baf1746 0x2d4c57b8aa511f6 0xeac00c87d50fa6 0xb9c2da88090fee) (w 0x4b409b870d05ea 0xe441c180f90dfa 0x22e2cd81a28033 0xd5c4348b5b1b49)) (q (w 0x6400b409985ea 0x5e0998357041e 0x292c07584270915 0x47c28f40199462) (w 0xcf2067c4f30836 0xcf209bc6bb0d8a 0xa120a5c3a30e1a 0x22c3a887e1053a))) (q (q (w 0x70c0e286cb09d6 0x29f41c786f5185a 0xe841ce897d0d62 0x52c53f8137073e) (w 0x23d43f38a710bce 0x79c52587d3154a 0xd6c0bc87d515ee 0x25840b981a702b6)) (q (w 0x4de09083188117 0x28da0a5c247044d 0x57403c81930232 0x56e32980588233) (w 0x46627985210232 0x5ae08d816b0691 0x27920d1c1090305 0x706094815d04f2))))) (q (w 0x28aa0e6c60d082d 0x9e62b781e78c1e 0x7346d085d10351 0x168c52c41a98996) (w 0x3f46bf8a56839b 0x3f6279878f14b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(9,1866192151478474986872263139205125),(11,95042365995863329248124081023341820041273075795419140),(12,6937198167393267421107041014636569),(14,8120885333),(16,109959283679319),(17,9298122889581065871412),(18,7969961830873553772677),(19,12953264180),(24,76472749417889753648931015),(26,139649050722388),(30,59488632185676630853706312402073755655),(31,720662262176702604),(32,1135023664799686749),(33,93696215411453565665189895),(34,1368229),(35,9408956492909435781240),(36,130868802688602808906743815),(38,12953567392),(40,113262516691087),(44,4381532852988701921359624315920516),(46,1139532216055480455),(50,544759510864017286549810069644),(51,16643981414),(54,1144020420506099784),(55,76773910713905063569907767),(56,9731907719),(57,9408965512751597699244),(58,140202162356383),(59,9731907717),(60,10268778629),(62,10268844169),(63,266418961728901067529467038979021087769505039678406676),(64,5030515472806618623608389731000351),(65,1004420928095117408),(67,1139541012484046944),(68,1139531664957300788),(69,41209232222363979689956355765726027798),(72,923344037020311688),(75,16845537332),(76,2048751177535551448530744795930629),(77,130302598029444),(80,12885737536),(81,1785050137593111662507816745353224),(82,693273021061321328070676889617),(83,52291945368091361583186060),(84,4422080338314117699579800034803847),(85,7637744768021773295749),(88,1139532216055480416),(89,9335020879682535932000),(90,1148557006152826904),(92,1581246),(94,1139527816666407069),(96,1967609151861464174380842211336206),(97,569512871704852527901645709457),(99,93694961019345754533568543),(101,923325894273106056),(102,17046683720),(103,8117535783463834329221),(104,1062955626542694540),(106,139654621298785),(107,76473634956183631318933682),(108,693273021061321341264816422917),(110,74357276821028091041325203),(111,5132058767860210279292097088864412),(112,139646433239129),(114,4259615216634865371870020713575019373090258988),(116,67299063593106505288768533966513815556),(117,1117010368754556953),(118,30528992889944591942696965),(119,14942159953224739758086),(123,93696104730988573517619222),(125,314463369556566863255616004127),(126,631415314462674768357095112769),(128,2089306088687998771623656480251911),(129,118209782014004),(130,106115691372716),(131,42374213577183545488916085619662504080),(133,86321663205428),(134,1144050652847808599),(135,117107988783156),(136,116011228913830),(137,9408875425917187055816),(138,139646097686593),(139,1148524020670701620),(140,38219686411669319678970947626999742548),(141,12282290311),(142,86321663090740),(144,117108525670452),(145,117107988668468),(146,5756068780064155664437),(149,11946467380),(151,299616551602705523318307627028),(152,7969961819875954598036),(155,117108995498036),(156,106115154444460),(159,299616551049307717351032168465),(160,16980402396),(162,15369281588),(164,1400686010471735349),(165,792728653314195589),(166,2454463750952665716720124500819985),(169,299609902510841778938254368799),(170,841892317728807579767397588997),(171,11006279701),(173,534855084593347402509719756932),(175,933437318650973686755303530521),(178,7647099801129802167655289932144665),(180,968380035039117471),(181,118210252169351),(183,1107986125593690247),(184,12282339380),(186,584376917884796161216939851828),(189,51180957199636971123029077194782720005),(192,3969995446971823677933466919980257377322582020),(193,9798992004),(196,1139527816867717268),(197,869264005636980760),(199,126035128804232467466305562),(200,8620910540316525219484444471476271),(202,657599221734563961),(208,36574359911822230848479254),(209,959350843269759108),(210,9371914350785645805694),(211,9150287705672744869909),(212,77077101647232625978974365),(215,19275590939496133135402816916963901460),(217,12953297041),(220,67132261056530304010834898273878384660),(222,9371648634557662142485),(223,1062972121566273712),(224,6288079337595894633935360311599135),(230,983136),(231,307041168638452088749129244700),(232,41709335863394957651673433412612554892),(233,12953460909),(235,693275137234939515924220420116),(236,17114341551),(238,1032469801304868081667202785300),(241,136347965464663),(243,786504),(244,140202430881951),(245,693273021061321341265084882961),(246,11437526295343385714710),(247,12544222867120810532889),(249,11363577191111229612061),(252,138552828133500),(253,9297843628468399939605),(254,59485508650031222213458178638443257922),(256,126457260597391),(257,15089733919008555704326),(259,1148555360443310255),(260,9150553418602596302968),(262,11437526291494960676886),(264,139101174235188),(266,51177732271744540592822693277680771078),(268,9408947481310657765533),(269,1450157),(271,9150485859658302169097),(274,106115154288785),(275,96768164659336),(281,2150175606465360032561456377667590),(282,1148557009173881015),(283,38386973823950984403214361),(284,16980345005),(288,139104999547045),(289,874014987433613924766583267357),(290,36573252949553472329916454),(291,11611185285),(292,16643981412),(293,140200685838489),(294,1035932929870848134),(295,801735851360952372),(296,1581233),(297,255046177048816334215395442708),(298,8707894651364685422644),(299,106113409359935),(300,12953313437),(304,299617156065606323433506021398),(305,1148538315932352583),(306,12282355879),(307,11745419399),(308,3456780220052196516919280683034774613589639172),(309,1450129),(310,15503646887),(311,1351817),(312,126039851202238335077130292),(313,1148553160346312887),(314,1148538315999994006),(316,66526896660505),(317,13872636160400052387893),(318,498232874737442813749843872214698007527430),(319,80273342496888),(321,631416523351533329851874459782),(326,12483674284),(329,102763159193688867495641107),(330,65894427067769522454855813),(331,9298122851647712862233),(332,140204712878293),(333,7932924201696649879686),(335,9408843898516745183378),(336,9371648620261259255829),(337,1148553159608090783),(339,139101174374452),(342,13208400238163695902767),(343,12013690932),(344,138546787024920),(345,7969952822025300254868),(347,86441664302022468498087962),(349,130869245478019521155612691),(350,4464612013778552660015),(351,2393596711172995589850970110345230),(352,76473708540442960900825118),(353,1753174),(359,102762421305909871135760404),(360,933434598162037657476048125977),(363,1022571721710189153153811210295),(364,12953460911),(365,1126006022265561242),(366,5030515478852723785504544193970192),(369,16980345006),(371,14647012062339038109700),(373,9298127371192272715900),(379,16980295776),(381,139102583791737),(383,1004424227167240348),(384,12282388532),(385,12550823988),(386,11946721332),(389,136352864346199),(390,97867541938228),(392,1148538315932745878),(395,140204712665264),(396,11007066164),(397,138548733771828),(400,9076667379610174193814),(402,12282265652),(403,100615851122740),(404,11946590260),(406,117108995416116),(411,2454463750953219119042885543165960),(412,126034243351507530727063604),(415,1108011965123903671),(416,693275741587137331949958537238),(420,104465886920854),(422,1126006022466846874),(424,9335047910077265846336),(425,1032478867289171909012273487901),(432,1116998264529788953),(436,1144019320927789214),(438,9298118361792853803060),(440,1207024624592855044),(441,36573253062146761549062175),(442,11437553313092724842521),(444,12282134580),(445,1139531663010857012),(447,2039880),(448,117109935022132),(451,864791192133902361),(454,14905446626656480772125),(459,139102516387892),(471,2048741269480695421768562722938885),(472,13134568225872584286281),(474,140204712829085),(482,140200551833772),(483,20106967047808771650496707115423531025),(484,16577232948),(485,1148557007093506231),(487,1062963875161890992),(488,631425893670432554441829171358),(489,1117009262330716185),(492,9408979014206107541697),(493,1148557009710866622),(496,15089819494548301324294),(498,77078356052838589326934068),(503,2393542229418190921537392270819348),(506,8191322758109136871577),(520,9076798001594171441305),(522,10537295924),(527,1026932878649892996),(532,140204712845519),(534,84628386370167902683971601),(535,9408965501757622247476),(537,869299193499558033),(538,886458763679823073326479589383),(539,1139527267648905372),(546,299617155954939369789862363156),(547,1035941177416278150),(552,14295392308),(559,139104060350621),(560,102762421323924269040902169),(565,15053020595190753755202),(572,140202632208556),(574,76473265944738765915865238),(575,1148524020133584948),(577,31060032055518113687527301553631274824088250687508),(578,9335169515514951745656),(580,1135043454063018081),(585,126035128835749417312296977),(589,16980222149),(591,108313439240333),(592,9408947487359112798260),(594,1842008532686258180),(596,106115154305169),(597,1405117105806748911672874787916468950015328264),(598,7261914762440181370545341903478852),(601,2535519096039289704697708442468372),(605,9408839394920943370390),(607,5030582340612753309935096401281144),(609,2535568626638510956890274725855252),(611,959350843269759072),(613,1148536116775346377),(618,14362288214),(620,4464508412845046923284),(621,968374535534575763),(623,1148539965200146604),(634,106691504047171055575965734),(639,140200685805713),(641,106115624050833),(642,140203706245335),(643,12544200349672429617172),(648,1148557008100319425),(650,17047715961),(656,69521167687169556727668870),(658,99135717634039529469452356),(660,9150287688079015387221),(661,12617996333166656798742),(663,792719302834003993),(673,93091900048575593386844185),(676,2535519104199723463555937063870484),(678,139104865665144),(679,7859236301295347466385),(683,6937198167393267421107041015103510),(697,513204962315614571259816493811012100071449),(703,40878264097695866566599864824485789830),(704,126034501646439364973199365),(707,15385120549608346132548),(710,693275741587137331949891428374),(711,102764192251889391877374025),(712,139103590449189),(714,136347764326487),(715,314466089676486928673389355028),(719,75566055071188231870718099),(721,249),(723,229),(729,14499438108649850052614),(738,93091900341327161687711773),(739,118209782268051),(741,999917329071923353),(742,126034243351507530727104548),(749,139103590424753),(751,7969952822022145908869),(757,121510263644316),(760,1785062513063979080228054243680278),(762,8523395679932775022742),(766,66498779337617298539855896),(767,9371914363979785339006),(770,231),(775,201),(776,13872496543860580065305),(779,14647012049144898576388),(780,139104999874717),(781,12483657775),(782,136347965694072),(788,1040437629076996246),(789,15436906723),(794,9335160511064878801074),(798,138546988916832),(799,11074052148),(804,959380530352267398),(806,693273020434118518765669982216),(808,11611185204),(809,10268778631),(811,1693419986250817589),(813,968391028141875336),(818,906280312266878369298641436742),(827,900786452370759765),(832,968358042658701408),(848,139103590449316),(849,13872496543861385535544),(852,1144045712428351662),(853,9076770979996407218326),(856,140204712845471),(901,933434598162037657476048125972),(914,869283249305419806),(931,9076816018191838306482),(959,9298185943824139460677),(974,1769950938648330244),(975,1787965337157812228),(978,1823994134176776196),(980,9924825742699498405954),(981,1751958533056086060),(982,126034501646459158531842116),(983,3514653),(984,3547445),(987,21763099804354644795244548),(989,1143995677668720692),(992,76170370389032406965518484),(995,3481873),(1005,3514649),(1006,3547417),(1014,3547421),(1017,3514655),(1018,3547423),(1021,139104060407987),(1028,1783483730447679532),(1029,14942340130748496445506),(1032,14757800630218742456338),(1033,126035018231867610875183154),(1040,3449141),(1049,3547447),(1057,623987674226953477861527462021),(1065,16643981384),(1070,3481929),(1071,3514697),(1076,93091014604860055328366597),(1087,3514709),(1089,102762421346446116274118676),(1106,3514721),(1107,80273342496864),(1111,1022569605757963434225983496247),(1113,3481957),(1116,3383655),(1119,3481959),(1122,37480722203628425615786028),(1126,17114341536),(1129,1139531116745236680),(1140,3434472669205577010997255577311419462680887300),(1141,1117012568181407864),(1148,9076667379610442629270),(1149,3383679),(1150,13208400242012121243686),(1178,17114833116),(1179,977398225181523992),(1193,299617156065637860177178992660),(1217,29319587378422851043532808),(1219,12101501001654058819601),(1222,1148518522240204950),(1226,77078171553884201188122744),(1237,123314344747336099095494722),(1245,881501563836122166201543983108),(1281,981897982156210240),(1290,138553766912117),(1292,67),(1323,119860593524832),(1346,954873080286290009),(1350,139646366326880),(1354,140200686117036),(1355,3416421),(1357,12618009843414641926169),(1360,3383639),(1362,3383607),(1365,30225580658762184805892100),(1374,93694961032856553415680031),(1377,9408839395470833500310),(1378,1148536116774953113),(1381,106115691282591),(1383,13208400242012121243718),(1394,13489864800),(1395,8053850184),(1396,623997346740324037168890609694),(1403,3416405),(1408,11363739315200122454036),(1412,2793757),(1415,1139528917520589001),(1416,17114833132),(1422,93696104703966975552249871),(1423,7969952819276588228756),(1426,16980418780),(1427,16980476083),(1428,262470492037476332793191841836),(1437,1148524019664019609),(1444,37480722203628425615786021),(1446,16711868629),(1449,3416373),(1450,16980287693),(1451,16980222109),(1459,725165861937872960),(1465,7969961814377993674887),(1466,9335052421375286984858),(1476,106114684526745),(1481,1148557009711120606),(1484,93091568025198314727579684),(1486,12953444519),(1490,16980336797),(1495,102762273731957281459183645),(1497,8412616123095850721344),(1503,232759326963731764562383650841),(1506,990910679573217413),(1511,767576928141074380455393091609),(1514,11363577185613537116185),(1520,1785050137593111554417577196421128),(1524,864776896871931929),(1525,29319587378422851043532822),(1528,19275672138467955724196192034754838548),(1530,1139540462325563548),(1534,138546586058817),(1535,1148557009711120574),(1542,9224480046622218576019),(1544,549710667369995835210221011076),(1548,972895731307806868),(1552,693273020434118519865450110998),(1554,7822122132367738052740),(1559,2150128559605231334346751075393563),(1561,105561505865824),(1562,972895730301067411),(1563,9150553435095270719608),(1574,12953510048),(1576,12953321631),(1577,389300641935207681905832873525591345864708),(1579,972894623742074901),(1580,12953313425),(1585,139650191532151),(1591,16980590821),(1598,139653278539876),(1599,12101951369863938777096),(1604,13208332683068834390054),(1608,954848893111279751),(1612,1148557009710751927),(1631,102762974748767778006278212),(1632,1148557008100319422),(1635,693273021504043187489376247827),(1637,77078356169944825700270200),(1638,157906306158329487247986210662206088093716),(1641,1148557007630377119),(1642,9408812373322977894601),(1643,9408979024651333779576),(1644,9150589481488032718968),(1646,138551350992993),(1647,1144034165945630846),(1649,869295345208918175),(1652,990910129817329812),(1653,614083549412826601206813065336),(1655,17114833069),(1656,140204712665279),(1657,1148524019664019613),(1658,28317776302989068642133190450579977017154502541316),(1663,1148524020133937302),(1670,2454463750953219119042885543182344),(1672,1148557007630295199),(1673,9298163434072474353694),(1674,76773910781469505353924624),(1675,13134604257418516668484),(1677,16980345011),(1684,108312969494662),(1687,13208413752811003355174),(1693,106115154444463),(1694,106115154444447),(1706,106115624067217),(1708,68916741670855888258367620),(1712,139104999653550),(1717,12953534641),(1724,1144036915731349662),(1727,140204712829133),(1728,13134604254669603110948),(1731,140204511650014),(1735,108203214751035350655295561),(1736,13134644785966536564809),(1737,1117002665260949529),(1739,1067478469435760772),(1744,1148538315999994054),(1748,16711868569),(1750,12953264273),(1751,93090424349583742737989661),(1753,17114833125),(1766,4990042280206309504225034221305990),(1774,9076770979996205965462),(1781,93696104730988573517668377),(1782,136905708183705),(1787,19608019637851744244579809760379093014),(1788,9076770979996205637767),(1794,262470492037476332790507159556),(1799,1148524020133838998),(1805,1040435979809603750),(1808,13872496543861586698265),(1811,999917878961954963),(1812,2454463750953219119042885543182356),(1816,139653412757623),(1818,140200484135007),(1823,17114833101),(1838,7969961814378463568008),(1841,968378385771577497),(1843,1035941177416278183),(1844,7969952812676565639318),(1849,13208400238163494690863),(1850,7969952790685863182469),(1853,1148524018119999518),(1858,1148557008100139191),(1859,77078356079876674463203382),(1861,1148555358832697527),(1862,869283245211238424),(1866,869283249036984348),(1884,1148524020133920928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5438f830b1489 0x183c33b8a588503 0xbdc5fe42858b46 0x18040188a5a853b) (w 0xa7407e878f1b42 0x37b452c429d95ca 0xae603c8e74856b 0x296a162c4e10189)) (q (w 0x151c3c780fd11a6 0xa0415a8021148a 0x28da010c547053a 0x383a010c021050a) (w 0xc2a07ec1590236 0x5662d18a450c1e 0x27ea13bcdf904ed 0x229a140c0210172))) (q (q (w 0x9dc113824700b2 0x196c1408a95077e 0x46427982510e3e 0x183c5158563146e) (w 0x151c0ac85a314b2 0x8601089fb0c0a 0x1a0408ccdcd0d55 0x13cc01080790ca6)) (q (w 0x183c5158563146e 0x168c52c85470c0a 0x2962010c1590e3e 0x8449c8b4d04f2) (w 0x156c2ac8ae682b3 0x8449c8159148a 0x159c2b28ae682b3 0x24e40ac8a3704ef)))) (q (q (q (w 0x13ac67a40218042 0x2d342ac8a4482b3 0x2964010806c84f3 0x2a32140c44906fe) (w 0x9e452c42858042 0x28dc3078a2b0ade 0xa044fd427784ee 0xc5b9805884f3)) (q (w 0x35e428d405989e6 0x16426381310503 0x28dc27985cb1bba 0x57413c8a2b0ac6) (w 0x296401085470e4e 0x27ec13b89390b46 0x1a041408c1084f3 0x131c27980210a8e))) (q (q (w 0x28ac2b18a3700f2 0x9dc49c85a314b2 0x9dc03c89388503 0x1f046378d58853b) (w 0x1a047348ddd0dae 0x13cc1408477053a 0x158c51b84c70262 0x24e42d18a591456)) (q (w 0xa062a389fb04ee 0x96c62987651a5d 0x36041288227047a 0x1bc452a8a1114a6) (w 0x8f410a429d94a2 0x794629809f013a 0x1c8c21d84110bc2 0x10746948a51053a))))) (q (q (q (q (w 0x9c52a8a1107fa 0x441d685a314b2 0x279428e865b0306 0x7dc09484f304f2) (w 0x65c11589171d2a 0x22fc4158a9716a6 0x70441887f3105e 0x4c44bb80270326)) (q (w 0x29642b18a37098e 0x27ec13b89390b46 0x4c60108a5d0a8e 0x4c428d80b10a29) (w 0x13cc01085470502 0x28ac2b18a37098e 0x9dc49c85a314b2 0x64e0e089768263))) (q (q (w 0x56e00184f302b5 0x28ac2b18a370262 0x24e42d18a590a8e 0x4c630789fb04ee) (w 0x4c417b828514b5 0x452098c5a314b2 0x860e681310042 0x46208ac4bd1ccd)) (q (w 0x13c355411989e6 0x960148024809f 0xa32014c04b009d 0xf14183834904ca) (w 0x9c4fd404b931a 0x18f2027c35d06b2 0x168c52c852305ee 0xeec390833e8263)))) (q (q (q (w 0xc2467f427793ca 0x944159822684f3 0x229c03c804d030e 0x44430784c7029e) (w 0x29741dd80fd1c1e 0x296400e8a370262 0x38d4295401d8b46 0x1c1419e839b05ae)) (q (w 0xbd4027813114ba 0x237455088e71066 0x842d18a590cae 0x18145298427004e) (w 0x1340a38e7a809b 0x744f2860f1456 0x7612d813114ba 0x22e446e865704ed))) (q (q (w 0x842d38a511912 0x181452981e7003a 0x2964013813114ba 0x53c13c401d8b46) (w 0x296c00e8c32809b 0x148c2d18a5905ee 0x3f63028a52803b 0xc12088c0b11269)) (q (w 0x1cb44738833179e 0x279415286ed06be 0xf2c1cd8a9514a2 0x38fc52b83db07b2) (w 0x1c7c01080b51622 0x1c0c17b8cd312ee 0x16cc03f8952816b 0x308421a83a50752)))))) (q (q (q (q (q (w 0x189c09982f501ee 0x239c3d887dd1066 0x237445c88df152e 0xd7c38386ed0e5a) (w 0x2d4059874680ff 0x18ac03f8cf11ac2 0x81c4828c6f14a2 0x1c7c07e879712ee)) (q (w 0x1d7c302873d19a6 0xf5c0108a551422 0x4ba03fc2f70e92 0x84419481f701c6) (w 0x239c419833d05e6 0x4cc1af87070e5a 0x1b840a281748167 0x1a2c5928c6f0dba))) (q (q (w 0x1bbc3768a3714a2 0x2d601083ad0166 0x7d2098cd6b07c5 0x173c05881b1015e) (w 0xc0c15787591ac2 0x38c19483970dc2 0x29410583370252 0x2b2c6aa891700d6)) (q (w 0x1f741cb89590d22 0x84383872d11ce 0x1d0409840a586be 0x12dc1e740af8eae) (w 0x144c12788a68263 0x151429d816702c2 0x35ac0578acb0262 0x1b5c37087410162)))) (q (q (q (w 0x13cc05287570eba 0x5840ca40a585ee 0x1b742a2825502ce 0x31bc05881310dae) (w 0x29443458b250bb6 0x2d44bb80a50dda 0xbdc279860f1456 0x2945aa8082814b)) (q (w 0x29605a897705ee 0x16ac23085a714a1 0x1a3c5ab875d12b2 0x295c6b58130815f) (w 0x1b7c39f87410a76 0xdea0a2c7570dae 0x16ac11d86cf0b1e 0x100c3d686370c62))) (q (q (w 0x514341868b14a2 0x2bdc54b80af0106 0x162c37786a311be 0x183c51580a5146e) (w 0x8439580b512ee 0xd7c383817305ee 0x2be20181e6814b 0x1a2c528815f0c62)) (q (w 0x2a5c378835f0d06 0x5cc010827b11be 0x2bc52840b5814a 0x16ac28383fd0d42) (w 0x2f5411d80b50eba 0x237c57b87b101f2 0x5cc010827b11ce 0x88c05540af814a))))) (q (q (q (q (w 0x59c0b08917114e 0x4c4515854503d6 0x20c0a28d6b0ae2 0x175405886d70e82) (w 0x13cc010875d0eae 0x79a055c0bd12b2 0x2b2c6aa891703d6 0x2f44ac80ab0d22)) (q (w 0xdd44bb80af146e 0x9ec47388330fba 0xd7c03f8a5d014a 0x1fe0b982f70042) (w 0x1f740f584a9122d 0x1b44ac827b11ce 0x8466980bd14ba 0x2961b2817305ee))) (q (q (w 0x1374055c1bf0a89 0x1a4405880af8262 0x9441f181050472 0x7ac61089170252) (w 0xbdc27983650e4e 0x239c3ee80a512ee 0x2960b9802104f6 0x176430c86e101ad)) (q (w 0x1c9c052895908be 0x442052c9e505ee 0x29403640b58852 0x279417b80b514ba) (w 0x100c3508a50814b 0xb44283823b07fa 0x237c57b80f90042 0x294434185728223)))) (q (q (q (w 0x4442d58b250eba 0x9ec03688df152e 0x1bc40b980210ebe 0x16ac074411186ca) (w 0x1d740aa88fd007a 0x1f743d88af71172 0x239c46f88dd0d1e 0x1a545288e2114ae)) (q (w 0x36cc38189070c02 0x1e5c2148e85046a 0x28440888a5d01fa 0xbdc3a483d70042) (w 0x28dc1b286f113ca 0x41201ec07f014a 0xc9415383e30ca2 0xf603f89e5007a))) (q (q (w 0x1a445938045069d 0x1c9c12883e3020a 0x2fd203fc2f702ba 0xd3c08d826d0a42) (w 0x1a440688b270946 0x9441f181050472 0x1fc052c15d0e4e 0x1b422483d716ce)) (q (w 0x164203fcc4d05ee 0x2fd407f870b0936 0x16ac3458021146e 0x64a068c959164a) (w 0x2c40a28ddd0106 0x9c17b85750baa 0x1b7c36b8b250d16 0x2e24068408398de))))))) (q (q (q (q (q (q (w 0x13c01385db0106 0x20cc3af807f13ca 0x9445c4408391ce 0x34601e89390163) (w 0x13cc2ba85e10be9 0x64451b82b714a6 0x2e6410a80ff036e 0x1bc452a8a1109b2)) (q (w 0x1fd447182f5009e 0x70446e88b90f62 0x8432b88e71066 0x202439c835281d3) (w 0x18145298191071a 0x1e7c3d280e9047a 0x91402181ed027a 0xfac0fb8e8d00de))) (q (q (w 0x3444ac886904a2 0x1ec445c808314a2 0x237c46e88e31066 0x13c17a865711ce) (w 0x28443af807f13ca 0x9c17b802114aa 0x2562021c03d1272 0x2c409e84eb0576)) (q (w 0x20cc45c84350f3a 0x195c07688e711ba 0x9cc4f2804f05ea 0x25dc5288a370c4e) (w 0x1c7c6d980b5120a 0x3f43cb860519a6 0x84508804314ba 0x9c17b874907ae)))) (q (q (q (w 0x46201ec03d1272 0x79a021c60f02b6 0xf9c48b8725029a 0x3dc1cd82510a06) (w 0x256441987030dd6 0x195c47387b10a86 0x13e17a83590042 0x13c099821912ed)) (q (w 0x1814529854312b2 0x1ec41ac82f50e3e 0x1be010865711ce 0x24e203fc71f0431) (w 0x15d402140838496 0x20c4ac85c5146e 0x1ec438f86050252 0x24e4010865711ce))) (q (q (w 0x7b41cd80b88087 0x239c419806f0086 0x4ba021c0210cae 0x7dc4bb865102ae) (w 0xf8c46683c1152a 0x9c49c802104a2 0x10e375804300df 0x2794041c3bb0171)) (q (w 0x1ba021ca5b0086 0x20c4f2813b009e 0x24e43028a530dd6 0x296c0218a45003a) (w 0x24d200ec03d0a2a 0x2d5c52b403d8ba6 0xbdc2148959007a 0x21c3aa404394b6))))) (q (q (q (q (w 0xbcc0ee85ab0c6a 0x10c1c48daf01fe 0x1c7c214873d0c56 0x239c3d880b5146e) (w 0x294c381872d11be 0x1bc452d82f70c0a 0x169c4fd83630042 0x1ba46d9862a8087)) (q (w 0x295c27c860107ca 0x181402186b11c7e 0xbdc39e84290e3e 0x1e3c3c48a5b14ba) (w 0xc4200ec01d13f6 0x44c223858b02a2 0x58c1c384448087 0x10bc1c3404f8252))) (q (q (w 0x22e446e872d1c42 0x13c18884210c8e 0x13ec39e8be901e6 0x2b0a027c55f0e06) (w 0x13c497857902a2 0x173c34a89f70086 0x13ec39586010a0a 0x13e321835112a2)) (q (w 0x18ac0278e3f1405 0x27f437686430c4e 0x60c05084290b4e 0x12b4462404f926a) (w 0x22e442f8cbf047a 0x239457b85cd0f5a 0x100c31388df11ba 0x173c307804280df)))) (q (q (q (w 0x18046c384df0472 0x60c0278e3f001a 0x10e214873d0e56 0x33041cd814903d9) (w 0x1ec14a404f8252 0x1c0b6807b8826 0x180430585390a6a 0x13e0028429009e)) (q (w 0x2d5c593829f0699 0x21e3478cc10e7a 0x1bc25682330301 0x2ecc3138acf04be) (w 0x27f44ff89f713ea 0x12046bf80871402 0x2ffc3008695000e 0xcf4106839b1982))) (q (q (w 0x2bdc54b88b910be 0x237c46e88e51066 0x1c7c027872d11ce 0x1bc400880050852) (w 0xd6417a87071432 0x1ec542404f8252 0x180429c80071afe 0x2a12037c5470852)) (q (w 0x10a40038d7f0c1e 0x28ec5678a3880f7 0x44c6d084210062 0x7b441788bf00f6) (w 0x33045c9839b0d2a 0x157c2a387070e3e 0x182c037816c80f7 0x1e4c094804f00f6)))))) (q (q (q (q (q (w 0x1400784d50f1a 0x1be71f8006809f 0x183c21484470622 0x36042568b4880f7) (w 0x1ea043c6270762 0x135402185a7009e 0x13e00e8793001e 0x1c03dc6010a21)) (q (w 0x10a402789db1c7e 0x1e4c00784d50086 0x98c567404f803a 0x237471488b90252) (w 0x38841b0820501f2 0x157c38186f10e56 0x57422383108143 0x2d630084f907ea))) (q (q (w 0x24bc050829913ed 0x1a544ff896f016a 0x14140f48e8b1d0e 0xcc4214873d0c02) (w 0x169c214804f00de 0x1e4c00784d50086 0x137c1f2404f803a 0x38fc00386010c6a)) (q (w 0x18ac02786b119de 0x10c2d384290e3e 0x743c9800f09aa 0x1ec00540438c0a) (w 0x135402184291c7e 0xddc1e8404f801e 0xbfc31a8cc108f2 0x1a4434780750016)))) (q (q (q (w 0xafa037c4290e3e 0xaf4156825d1ce6 0xe0c3cf8809163a 0x2bdc0ee88b90526) (w 0x237c46e823d1066 0x195c26c80ed11ce 0x189c38182f506b2 0x17449a407581fe)) (q (w 0xd44037405d8852 0x13c02e89351622 0x169c02186050c56 0x1e4c00784d50852) (w 0x2d4c5804043803a 0xe941d481cf0faa 0x4cc66681af0682 0x2e244a181fb040a))) (q (q (w 0x20c12889ed05ea 0x6d4377855f14ea 0x14040fc807f12fe 0x17604189ec809f) (w 0x172027c04f06b2 0x250c0fd806f825e 0x1fc4bf86ef0abe 0x188c5c4850103f2)) (q (w 0x1e3466e8793009e 0x27b41af813e809f 0x1bbc02782b108fe 0x14040fc807f12fe) (w 0x13e3c68a3319ba 0x337402781b3123d 0x74021860f0f1a 0x10c00e8cdd04a2))))) (q (q (q (q (w 0x1ee1dd816a809f 0x324404b812f15d1 0xac418d852f01e6 0x14040fc86ef0abe) (w 0x101455540a192c6 0x141c1498391016b 0x136446f8af703ba 0x3fc03a865706b2)) (q (w 0x29d450f8a6d0142 0x10438f855f006e 0x27b41288a3312c6 0x181428081f900f6) (w 0x1e343c3804f0c1e 0x13e00e804319ba 0x154c4a1815b09a9 0x33743c685470ada))) (q (q (w 0x37ac12b891e80eb 0x258c679897f027e 0x239c41984d901e2 0x28637887030e5a) (w 0x12ec0d8805503e9 0x1fc15181670e8a 0x25fc5748d130782 0x9a2004c71f0012)) (q (w 0x28407383a5047a 0x1c0c53a8a1f1bd6 0x1892068c13306be 0x147c33285ab1b1e) (w 0x26ec1fe8455089e 0x258c07787fd119e 0x229406888cd0452 0x23944198a971172)))) (q (q (q (w 0x247c47388df11ba 0x1cb468680e3002a 0x814099812f027e 0x9445208a1f06be) (w 0x56a00ac6270e06 0x27b400a89430aea 0x290401b84f300f6 0x17b40a9805c802b)) (q (w 0x541618023084e 0x2854532860f1466 0x3c41e3891e802b 0x258c0fb8223052e) (w 0x96401183e91286 0x25fc00483c11676 0x1c0c2d38a15002a 0x1d43078a3304a2))) (q (q (w 0x1e343c38cdd1482 0x243028a6c8013 0x74021804f0f1a 0x25fc68982828013) (w 0x1cb41af805c802b 0x1bbc2b6885f11ca 0x1ba011ca6d0e06 0x8a44bf896301e6)) (q (w 0x8c4c3891f18b2 0x1bbc2b688cd03ee 0x169c307877f1466 0x34409740238c0a) (w 0x239c41986f1040a 0x28411f87030c22 0x258a027c56d06ca 0x5403f81290342)))))))) (q (q (q (q (q (q (q (w 0x59426a804f12fe 0xd942b68cdd0f0e 0x1c0c3c68a330c22 0x183c5328a6d00ba) (w 0x9443c685a70c0a 0x74021800919ba 0xf8c08b8318802b 0x8c520801506da)) (q (w 0x337412880090f1a 0x41a00ac01d0086 0x1dd4307826f0cb6 0xf8c59d87730ee2) (w 0x8e12883eb0456 0x13e2ba82eb1585 0x27c04e8b530429 0xb0c55e80c11056))) (q (q (w 0x60c27b8023009e 0x287c11d82a5048e 0x2cec4bf81ff14ea 0x2a541cd8b8912c6) (w 0xd641f5822b123e 0x9441f183bb13da 0x25fc2a983728047 0x1814126405d93da)) (q (w 0x13cc0278079044e 0x94459d805d09aa 0x33741dd839b0f1a 0xdcc08c84d4809f) (w 0x89c2b4818d030a 0x1814307824d1466 0x27b4011804f0ee6 0xfac1f1839b0776)))) (q (q (q (w 0x25fc3c3818b0012 0x94400a89431676 0x10c00e878d19ba 0x89c11d84d88047) (w 0xf8c1dd824d13da 0x2e244b180ff0abe 0x220c532404f84a2 0x195c46f8af70b4e)) (q (w 0x1e40c1804d13da 0x258c07f855f009e 0x9445c4860f1466 0x8c52080410c0a) (w 0x540c589431712 0x10c66e800904a2 0x2600e878d0f0e 0x60c61a81151c4d))) (q (q (w 0x194c03c818d0536 0x2c402280a4802b 0x1b8412081048047 0x8c1a78e63044e) (w 0x5743938449002a 0x56128806d189a 0x141c53383fd0d41 0x8ec46f8af71106)) (q (w 0x38451a84d90cae 0x9c15085bd0c1e 0x832011c0b112ca 0x60c12d82b90252) (w 0x1062ba865b044e 0x42426b8c7f1831 0x1e403e81831242 0x20cc42f804100be))))) (q (q (q (q (w 0x28d432b88e711ca 0x290c2ba815b0c1e 0x544f78023006a 0x9c07082510c0a) (w 0x1e1c3c98a0905f6 0x560048515003a 0x1a2c6cb802d03a1 0x186422f85d90312)) (q (w 0x8e07180f112ca 0x8144b280bd1301 0xa4113402d841e 0x1d646b082670a26) (w 0x48c37083030306 0xcb41e48319060a 0x8344f7404184a2 0x2a94113825b068a))) (q (q (w 0x377409481790fa6 0x36c0928513004a 0x2594078836509e6 0x982012c6db128a) (w 0xff40bc87d50b0e 0x13cc6ee8c190252 0x10e07883650de2 0x4a413086051c61)) (q (w 0x318c3148e30808b 0x202416d861a809b 0x4bc30b81ad13de 0xe0c1c88d1503aa) (w 0x68419b895300d6 0x15c451a8045009a 0x38400280110086 0x1bc41288a791446)))) (q (q (q (w 0x10e4b280f106ca 0x2a44f78c0d0305 0x248468a84dd025e 0x13419b805f00d6) (w 0x9442b88a35008a 0x259407883650de2 0x4bc4c0404599be 0x37742ff81a513de)) (q (w 0x1b940128043008a 0x13cc07086db05e6 0x259407886f104a2 0x318a012ccdf128a) (w 0x9f2021c6ff01be 0x1e7446581eb10a2 0x4bc09682e71a2a 0x1c8c3938a6f13de))) (q (q (w 0x3c41b286f11446 0x1ba4302862a808b 0x1f742c088b9008a 0xec47388df11ba) (w 0x10c19b82610e5a 0x173c66f84a7004a 0x31f434186910d1e 0x38463787570eb2)) (q (w 0x94401684f3001e 0x259407883650de2 0x10400a89450c32 0x145417d80351486) (w 0x1e1c3c980091412 0x4c40554025803a 0x185c46586648087 0x1a4468b8d15089e)))))) (q (q (q (q (q (w 0x129c26e80430d06 0x4a403486d71446 0x337a021c06b1242 0x2a5c45c804316aa) (w 0xcdc71488df11ba 0x38c451a80230e5a 0x18143078c7d14de 0xd94012873f0b4e)) (q (w 0xb412880410de2 0x38401a8a4309e6 0x14543c98a0905f6 0x1e1c0048015128a) (w 0x2b2c1f14023803a 0x1cac2c5853f0c26 0x944238846d0a02 0x27ba012c6d70dbe))) (q (q (w 0x38c47148d3b06be 0x9414681290c0a 0x6f437780e10e82 0x25145ab8965041e) (w 0xbec3ab82510c1e 0x1454011868f002a 0x1e1c00487931412 0x18143544025803a)) (q (w 0xa1c11c84970d72 0x1e4c5048251004a 0x1a3c236801d0f0e 0x21a012c0090a2a) (w 0x220c1d884e9091e 0x217c06682cf0806 0x239457b8a971172 0x3e471088df11ba)))) (q (q (q (w 0xb63778a2301c2 0x37c01780dd024d 0x22418083250e4e 0x6cc4f787bb17ea) (w 0x261c396892106be 0x100c2c5885911be 0x384395844904e2 0xbe3778501128a)) (q (w 0x260412c84371595 0xbc03689ef0166 0x18ac01683e30736 0x29bc71885a718fa) (w 0x145417d80e10f1a 0x1bbc2808015128a 0x282412880250046 0x743c387930012))) (q (q (w 0x1ea41b840098c0a 0x70c0e2819f0036 0x2c0038182802b 0x167c2bf4007801a) (w 0x11c43a184f9088e 0x1a005c71f08ee 0x4cc2c6400d8c02 0x38fc28280068037)) (q (w 0xeec219401d8852 0x10a471f800c8047 0x173c003400d9982 0x60c29a8bc4804b) (w 0xb627985c70692 0x23aa017c22118a1 0xd6214803d16ae 0xf5c2d5893501a9))))) (q (q (q (q (w 0xf5c06a403d8b46 0x33640188cea8083 0xc62b88b0f178a 0x6a425f8b1f11d5) (w 0x13cc2b8899519aa 0x1163c88a7c8087 0xf60e685a3007a 0xf9a026c2d91a75)) (q (w 0x117a027c21d077a 0x186437086d701ae 0x204401c800080bb 0x34c0bd81e502fa) (w 0x1f6c3f985930c42 0x20c46fb881316a6 0x4cc1d686271056 0x29ac2f9820506ea))) (q (q (w 0x286c05e860512fa 0x1bec30c87310a02 0x1744f5870d05ea 0x16ac2918b2514c6) (w 0x27aa000c03d140a 0x1b84000835701ae 0x16ac22f86190dae 0x652c803d140a)) (q (w 0xc201ccd1b02d1 0x6ec18e403189e6 0xeb44158df716a6 0xbd438683750266) (w 0x2d4c0dc405d81e2 0x193425387d51016 0x1a3c48e821f11d6 0x1d643ae8d550e7e)))) (q (q (q (w 0xaac0788a1b14e2 0x364c11c8acb05c6 0x17cc02e40318062 0x16ac17a803112fa) (w 0x83c2d885c1140a 0x1344f54031807a 0x44b08a590062 0x25042d38a630df6)) (q (w 0x168c50285ab05c6 0x2b40624031807a 0x89c47586b50056 0x1fec5ba80770d1e) (w 0xd2c01681ab04fe 0x994116816b0b8e 0x1c9c6268039020a 0xa2c018835713d6))) (q (q (w 0x411c82e304a2 0x250401e8a050b56 0x29fa000c4f30b46 0x168c2d58001126a) (w 0xae02782e28003 0x25f411b813913d5 0x16ac11c82510056 0x28fc2de89611282)) (q (w 0x168c5028a590002 0x11c26f402b807a 0xac53f823916ae 0x451f85bd12c2) (w 0xf45028a590b56 0x296424480018b46 0x187453e402b8b46 0x20c0058064805b))))))) (q (q (q (q (q (q (w 0x1fc26f8289012a 0x1600180050c0a 0x47c00280cf008d 0x28fc2e189610086) (w 0x29640008a7d0b76 0x28140158a7f0b56 0x2ca2002c5a3007a 0x12cc1f783850752)) (q (w 0x2e099846b0406 0xb7447580510621 0x8a404880c30a06 0x28c02f806b043e) (w 0x2c25384cd084a 0xbd409987110202 0x29c4147808313d6 0x364c51882511436))) (q (q (w 0x25f4102860514d6 0xe4c259403180fe 0x4cc235800b0406 0x17c048821e8017) (w 0x109426680a28073 0x4cc38881010016 0x12a005c20505ea 0xe400589eb186e)) (q (w 0x1401884df008e 0x16bc2df8a1b14e2 0x1fc4be89411b26 0x170c4b080431462) (w 0x453e85bb147e 0x181453585ab14b2 0xf4502802b14fe 0x20c4f540018b46)))) (q (q (q (w 0xf4502800106ae 0x168c0158a7f1282 0x2f140ad81a28003 0x28fc27989370bfa) (w 0x14a4002c1730a46 0x281400085ab0162 0x46d48a59007a 0x33d400f8bd48003)) (q (w 0x13ac1c88b53154a 0x7e6aa891c8017 0x1d9c454862509ae 0x83c0bc83ef0fba) (w 0x3c42cb897d06ae 0x22e40c881b88057 0x1f4c3ec8b53154a 0x7a018c2f50faa))) (q (q (w 0x4b43d2803103d6 0x286c53880010056 0x3c42cb897d0e22 0xbd410783570202) (w 0x4c436b8544803f 0x1754242875719b2 0xfbc17186910252 0x13cc1cd83bd1596)) (q (w 0x28c41d7801e8063 0x298c37d835705ea 0x165c4be80310b4e 0x258410780f10e22) (w 0x260a00fc60f04a2 0xaa018c40500d2 0xc400b83ef0736 0x286c53880010a46))))) (q (q (q (q (w 0xae1ab80f1041e 0x1f4c1d383ab0015 0xfbc0d78bf10faa 0x3c41078beb02f2) (w 0x1bf4388835705ea 0x2643308a628017 0xac518800b002e 0x4291801f147e)) (q (w 0x1c444b08a1b14e2 0x2a940ac8bf08017 0x2641d483a50722 0xfbc2f887d30df6) (w 0x4cc6108a63147e 0x10a44be8c6f19ae 0x2c53f8cd30e7a 0x83c50d8a710002))) (q (q (w 0xd5c17a896101e2 0x183c10f400b8e22 0xf040cc81f10446 0x25f40bf81c30c16) (w 0x4a409987db0f5e 0x150c0d78a7f104a 0x29f437b83950f0a 0x3c410780010016)) (q (w 0x2e1ab82f512c2 0x2c00bc60f1b25 0x1a4405784848017 0x9441f181050472) (w 0x52a00fc4f30e4e 0x1dc1f18105068e 0x7e128801f186e 0x1aa435c84e117e9)))) (q (q (q (w 0xedc11c86910bd6 0x8b400f83e3020a 0x326462682511a7a 0x20c53f401f8e4e) (w 0x7c53e802b8f0a 0x2964535800b13d6 0x964005c6051282 0x29fc1cd8cca803f)) (q (w 0x4cc102859707de 0x107c046849e8063 0x62411c8ce903a2 0x176430c845f0b4e) (w 0x2d5c07180f9147e 0xc438880668073 0xe45ab801f12fa 0x250452c800b002e))) (q (q (w 0x30dc0b781828063 0x2c9c15484db048e 0x1a440e481cb038e 0x31341f181050472) (w 0x94401889eb0e4e 0xe4c40440318016 0x77c3124039870a 0x28c410f84d7017e)) (q (w 0x1a01ec91d040a 0x10c26581a90bae 0x183c01e40438ae2 0x140c3d5881505aa) (w 0xe6c1d487c71152 0xe141c987d90fba 0x4259817907de 0x8141ab83d714e2)))))) (q (q (q (q (q (w 0x181453587110266 0xa4401c8b98809b 0x37ac01e83a905aa 0x2d4c55287c71152) (w 0x1f543e987d90fba 0x1bdc538891d085a 0xe6518813306ae 0x29c023803f0975)) (q (w 0x2a5404780c30a9e 0x205c01c82290a06 0x28c408085b30f3e 0x3d40738a3f0086) (w 0x402680e301f2 0xbd412883d71436 0x29ac388820506ae 0x25f43c28a7f0c0a))) (q (q (w 0x364c02183d28073 0x7c3c28a7f0072 0x29f40058a591282 0xac4f5400b8062) (w 0x29640188a7d0016 0x7e2148cd68017 0xae3c880d514fa 0x4cc1604031940a)) (q (w 0x28fc3c8808b14fa 0x250450280010062 0x128c100847c8073 0x138406586050192) (w 0x9d411788eb0d1e 0x9ac06a8d110852 0x5fc48e812900be 0x29f43ea81eb0682)))) (q (q (q (w 0x28fc2c5879103ba 0x3c401c89eb0062 0xd8400089610712 0x25040058a05042e) (w 0x29f2018ca3114b2 0x1e4406a8035806a 0xc452c8a050073 0x6c16040318016)) (q (w 0x2084474401b86c2 0x70c14782d30fd2 0x75c0ed847907ba 0x5fc01d83890bc2) (w 0x2c240e2403d81e2 0x189426780bb0906 0x25f466387b7007a 0x4c00d89eb1a22))) (q (q (w 0x1f541a0817f0076 0x1bf412181dd108e 0x35453e801f147e 0x41c480f10f22) (w 0x85c1b08a1b14e2 0x2582009c449140a 0x250401880130072 0x4e0058a0514b2)) (q (w 0x2814009802b07a5 0x2e52c89410016 0xc82009c25912c1 0x88467181d305b2) (w 0x1c9c0ae808112fa 0x82200dc00b0662 0x13cc08c81131086 0x1c7c2918173126e))))) (q (q (q (q (w 0x360411e8c528057 0x20ac4188a970fe6 0x8ac12d891d0686 0xcc0cb8129044e) (w 0x442ef82b907fa 0x192437d8d591832 0x121453185f3075a 0xbc00285a712fa)) (q (w 0x286c538825102b6 0x1c4417a8a0512c2 0x5cc51f893709e6 0x27ac52c85230016) (w 0x1652c848914d6 0x123404286cb01c9 0x141c5d7819f033a 0x2bdc47d81c3038a))) (q (q (w 0x22a4450889f0fda 0x157407f84d70c4a 0x922008c5f303fe 0x3fc52c831304a6) (w 0x4f405a403192c2 0xc7c283888304be 0x1ec457b833b067a 0xc445488a11066)) (q (w 0x135c00886250722 0x17cc1d68dad123a 0x4017897d03fe 0x1c4417a8a051436) (w 0x15744b080ff0dfa 0x28c4002800b14b2 0xaa002ca6b13d6 0x5cc49b8a0502b6)))) (q (q (q (w 0x29fc005801f0a46 0x94418b4011800a 0x10ac03080488057 0x129404f825d0286) (w 0x66c2358c2f002a 0x1a140e184ad033e 0x130c3f688b910ba 0x8f4440887710fa)) (q (w 0x189c4418403047e 0xe542d38a6304a6 0x25f40ff802b14fa 0x29c400082511676) (w 0x29ac388800b1436 0x258407f8a0513d6 0x29fc0088a3f0aba 0x181452c8a31000a))) (q (q (w 0x24dc02c8520800b 0x28fa008c1730a46 0x2c51880110036 0x1650280050c0a) (w 0x461eb801f01a9 0x92200dc79114fa 0x7cc412887f1106 0x28fc07f80011462)) (q (w 0x29644b080050036 0x122400880048037 0x86c04982c48023 0x57472e804b0462) (w 0x4453f8ac5008e 0x172c355802900aa 0x5cc29189370a42 0x574393800507ae))))))))) (q (q (q (q (q (q (w 0x2964005801b13d6 0x231426685248023 0x71468b819f0922 0x1fb442e88b30386) (w 0x220c201888110fa 0x34444be85a714c6 0x28c42ae8a1b0e92 0x574025828f14b2)) (q (w 0x84c5358389008a 0x10451f80ff0dfa 0x6c4f58a590022 0x40058961000a) (w 0x2c4000c60f0c0a 0x104002ca050016 0x43c880348017 0x168c52c800b000a))) (q (q (w 0x40868a4a8003 0x2e2ca8a4a800b 0x42a640118002 0x29fc0f18a588037) (w 0x296200fc0011496 0x3c41ca8549041e 0x250400080eb1496 0xa467989608053)) (q (w 0x135c5f0402984a2 0x109c075891d043e 0xbe1078a311496 0xbc17882231d71) (w 0x4c4a080f10002 0x7c01489eb14b2 0x2814535801b14fa 0xee405c40138c0a)))) (q (q (q (w 0x2504009813b13d6 0x183c0008a4b140a 0x121c2668e048027 0x714312819f0336) (w 0x29f41ca85c30386 0x5dc0318069001e 0x4d45388a1b01e2 0x17b44a082050aaa)) (q (w 0x4525801312fa 0x2e6411e82488037 0x33d453e83930dee 0x29fc12e80e7076a) (w 0x31c5df817901b2 0x286c17a835701f6 0x8142aa813514e2 0x4c4be85ed1282))) (q (q (w 0x7e0008a4b084e 0x5dc3128c5708b1 0x28c448e821f09ae 0x7c11289ea8053) (w 0x28fc502801b12c2 0x227c0f78a3f0052 0x1ec43f68af710ba 0x222455088330fba)) (q (w 0x109c00c888d110a 0x8142aa813514d6 0x4c4be85ed1282 0x42c48a311496) (w 0x4e52c860f0c0a 0x4c52c87910015 0x1e442ca400b8002 0x40f18a4a8027))))) (q (q (q (q (w 0x94459d80048033 0x13fc48e401b8016 0x2a8444f862509ae 0x28c43028a6b0aae) (w 0x7fc0028a4b0616 0x25f42f6800b0b86 0x160008a4b0036 0x144b0824b0219)) (q (w 0x183c00580011496 0x2812002c011140a 0x13d4312401b8036 0x96c48e85c309ae) (w 0x383c011896103ee 0x6453f824b1d72 0x17b4094800b14d6 0x4525814713d6))) (q (q (w 0x6c4be860504a2 0x292c518830b0022 0x183c0028a050002 0x60008a4b0026) (w 0x162fb819f031d 0x62d1800114b1 0x7f2005c4e1000d 0x2008c5e30bd2)) (q (w 0x175401240018012 0x13b42db80048033 0x6e0008136800b 0xc1200fc009147d) (w 0x418640238002 0xa60008318804b 0x43a017c0010241 0x409140318002)))) (q (q (q (w 0xd600083008067 0xce201cc001064d 0x404b403b8002 0xfe0008378807b) (w 0x4aa020c0010701 0x41cb40438002 0x12e00083e48093 0x1142026c0010829)) (q (w 0x4108404f8002 0x156000810a80a3 0x128202cc0010239 0x4013405d8002) (w 0x17e000863e804f 0x5c2030c0010ca1 0x408140658002 0x1ae0048a588003))) (q (q (w 0x8202cc0590305 0x137400540218ac2 0x1c344f5400b818a 0x1d7c06a406d8e02) (w 0x10c0c1406f80d6 0xcc0c14075809e 0x17c01240318062 0xe40c140258066)) (q (w 0x1841134039809a 0x17c014407783a6 0x1d203cc1830053 0xa203ac0350002) (w 0x3092014c1830066 0x19402188f90072 0xd43938001007e 0x13c0144001804e)))))) (q (q (q (q (q (w 0x1a4459380228053 0x8e05c8acb00c2 0xb2019c05500b1 0x5c4a0402d8012) (w 0x1bc0048a59004e 0x22e442e8086802f 0x1f4c3ec8a6b152e 0x1b5c0bb864f0faa)) (q (w 0x5041f08b9d0d4a 0x16b44d582e30eb2 0x29c450d85ab0b72 0x1be43a480271282) (w 0x1c253805103ee 0x298c2018ba516ae 0xec45040398b4e 0xdc21e80390c4a))) (q (q (w 0x2d5c003805103ee 0x6cc48e84d7174a 0x12451f8a630806 0x1e201bc5a71496) (w 0x17cc09980370066 0x183c4be821f1462 0x1b44f582590366 0x2964024804d0002)) (q (w 0x9c00489411496 0xce0378017005a 0x17542e784dd0151 0x26c00540198032) (w 0x1d643ae82cb0e7e 0xc038801905c6 0x94403a802906d2 0x3812001c0230172)))) (q (q (q (w 0x12bc0cf819b09a2 0x784312806300d2 0x1fd4450817703ca 0x11844408af70fba) (w 0x27ac099860f1462 0x28fc00085bd034e 0x25f411685f30006 0x2e401180510736)) (q (w 0x1d7c0198961041e 0x29645318a711436 0x9c00489411496 0x169c00b802d00de) (w 0x3562000c1e30b46 0xbc020805f0dce 0x2001c5a70036 0x62d1806b0b46))) (q (q (w 0x250200ac74f0029 0x18d200bca05004e 0x38fc3ba80070096 0x1c7c00e800d0852) (w 0x29fc321862b07ae 0x169c0008a4b14fa 0x292c53e8a7f0d62 0x29f400780010012)) (q (w 0x1e03587910012 0xc40c1803d1819 0x1941e2400d8e42 0x3408d834b001f) (w 0x363908035004a 0x1a7c035801d0089 0x292c53f800714d6 0x2400980010012))))) (q (q (q (q (w 0x1e2d1800914b2 0x4e000800914fd 0x9c30785890005 0x6600488528007) (w 0x6c370806100e5 0xf041f1401b8082 0x24c023401d84a2 0x14c18884bb0016)) (q (w 0xa3403b805b00ae 0x94401481d900e2 0x2814302862b00ba 0x13cc009871f000e) (w 0x6c00e822d0b4e 0x181438f862b00ba 0x233400b817309e6 0x169c0038a050026))) (q (q (w 0x22e400888ae8017 0x117442c88570926 0x247410f84d70956 0x298c09d856b0892) (w 0x462d38001084e 0x364431284cd03f9 0x2a5c00288bf113e 0x2a6c44288891542)) (q (w 0x44111897d0bda 0x15ac5318627084e 0x169c00085c303ee 0x25840158a7d00ce) (w 0x23340058a4b0006 0x2400b8a0513d6 0x6450c8013000e 0x386a000c06b003e)))) (q (q (q (w 0xe01a826d001e 0x4001862b0019 0x62d38013003e 0xec48e8859130d) (w 0x100c0108a590366 0x52001c5a714c6 0x22cc2568d171b22 0x21f43f688b910ba)) (q (w 0x94c05b888110ee 0x69c4b0822d1106 0x16ec31387110006 0x29f40fb8a6b12fa) (w 0xac4668605003a 0x5cc37c8a1b14e2 0x5c0108a59140a 0x245318403000e))) (q (w 0x28c42d380010026 0x20c00489eb0c1e 0x1c0098009140a 0xb46) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h64 h81 h92 h94 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z782,Z4073,Z782,Z782⟩,Z1724,Z2420⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨(R u21 Z1046 21),Z4167,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1905,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z479,Z3886,Z479,Z479⟩,(R u121 Z1265 121),Z2117,(R u57 Z3000 57)⟩,⟨⟨Z592,Z3980,Z592,Z592⟩,Z1503,Z2265,Z3263⟩⟩,⟨⟨⟨Z61,Z3566,Z61,Z61⟩,⟨Z809,Z4100,Z809,Z809⟩,Z1765,(R u64 Z2447 64)⟩,⟨⟨Z309,Z3759,Z309,Z309⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R u120 Z2840 120)⟩,⟨⟨Z504,Z3917,Z504,Z504⟩,Z1313,(R Z2169 u122 122),(R u121 Z3038 121)⟩,⟨⟨(R Z642 u5 5),Z4015,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1559,(R u101 Z2304 101),Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3610,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z904 u20 20),Z4122,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1811,(R Z2592 u122 122)⟩,⟨⟨Z379,Z3791,Z379,Z379⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u57 Z2918 57)⟩,⟨⟨Z528,Z3937,Z528,Z528⟩,Z1366,Z2220,(R u121 Z3138 121)⟩,⟨⟨Z693,(R Z4033 u20 20),Z693,Z693⟩,Z1589,Z2344,Z3380⟩⟩,⟨⟨⟨Z148,Z3660,Z148,Z148⟩,⟨(R Z957 u20 20),Z4143,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u116 Z1860 116),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,Z1219,(R u120 Z2053 120),(R u121 Z2941 121)⟩,⟨⟨Z551,Z3958,Z551,Z551⟩,Z1406,Z2236,(R u64 Z3213 64)⟩,⟨⟨Z747,Z4054,Z747,Z747⟩,(R (R Z1653 u92 92) u94 94),Z2382,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z4078,Z787,Z787⟩,Z1729,Z2426⟩,⟨⟨Z264,Z3721,Z264,Z264⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R Z2777 u56 56)⟩,⟨⟨Z489,Z3892,Z489,Z489⟩,(R u121 Z1277 121),Z2140,(R u57 Z3010 57)⟩,⟨⟨Z602,Z3987,Z602,Z602⟩,Z1512,(R Z2274 u112 112),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z817,Z4104,Z817,Z817⟩,Z1774,Z2511⟩,⟨⟨Z333,Z3764,Z333,Z333⟩,(R Z1128 u94 94),(R u37 Z1959 37),Z2858⟩,⟨⟨Z512,(R Z3922 u20 20),Z512,Z512⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2191,Z3050⟩,⟨⟨Z651,(R Z4020 u20 20),Z651,Z651⟩,Z1570,Z2325,Z3328⟩⟩,⟨⟨⟨Z113,Z3619,Z113,Z113⟩,⟨Z923,Z4128,Z923,Z923⟩,Z1818,(R Z2616 u52 52)⟩,⟨⟨Z404,Z3820,Z404,Z404⟩,(R u85 Z1168 85),Z2009,(R u57 Z2923 57)⟩,⟨⟨Z532,Z3941,Z532,Z532⟩,(R Z1388 u92 92),Z2224,Z3158⟩,⟨⟨Z710,Z4038,Z710,Z710⟩,Z1596,Z2348,Z3399⟩⟩,⟨⟨⟨Z156,Z3666,Z156,Z156⟩,⟨Z969,Z4148,Z969,Z969⟩,(R u37 Z1879 37),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,(R u120 Z1223 120),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z557,(R Z3963 u20 20),Z557,Z557⟩,(R Z1415 u20 20),Z2240,Z3231⟩,⟨⟨Z757,Z4058,Z757,Z757⟩,(R (R Z1657 u92 92) u128 128),Z2387,Z3454⟩⟩⟩,⟨⟨⟨⟨Z35,Z3539,Z35,Z35⟩,⟨Z792,(R Z4085 u112 112),Z792,Z792⟩,Z1749,(R Z2431 u112 112)⟩,⟨⟨Z288,Z3742,Z288,Z288⟩,(R u21 Z1077 21),(R u37 Z1915 37),(R u120 Z2794 120)⟩,⟨⟨Z496,Z3901,Z496,Z496⟩,Z1296,Z2147,(R u57 Z3014 57)⟩,⟨⟨(R Z614 u92 92),Z3995,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1517,(R u37 Z2284 37),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z827 u112 112),Z4111,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1787,(R Z2562 u52 52)⟩,⟨⟨(R Z349 u69 69),Z3778,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1132 21),(R u37 Z1969 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z517,Z3927,Z517,Z517⟩,Z1341,Z2195,Z3105⟩,⟨⟨(R Z669 u69 69),(R Z4024 u20 20),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1580,Z2333,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R Z4133 u112 112),Z927,Z927⟩,Z1825,(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R u1 Z421 1),Z3825,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1180,Z2022,(R u57 Z2927 57)⟩,⟨⟨Z542,Z3946,Z542,Z542⟩,(R Z1392 u92 92),Z2228,Z3183⟩,⟨⟨(R Z722 u94 94),Z4042,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1600,Z2362,Z3427⟩⟩,⟨⟨⟨Z173,Z3696,Z173,Z173⟩,⟨Z980,Z4156,Z980,Z980⟩,(R u101 Z1891 101),(R u116 Z2697 116)⟩,⟨⟨Z471,Z3871,Z471,Z471⟩,(R u120 Z1228 120),Z2086,(R u57 Z2950 57)⟩,⟨⟨Z564,Z3968,Z564,Z564⟩,(R u21 Z1461 21),Z2251,Z3253⟩,⟨⟨Z773,Z4065,Z773,Z773⟩,(R u37 (R u1 Z1677 1) 37),Z2391,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4092,Z804,Z804⟩,Z1755,Z2439⟩,⟨⟨(R Z297 u69 69),Z3752,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z2824⟩,⟨⟨Z500,Z3910,Z500,Z500⟩,Z1309,(R Z2164 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z618,Z4003,Z618,Z618⟩,Z1524,(R u37 Z2291 37),Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4116,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1800,(R u116 Z2579 116)⟩,⟨⟨Z360,Z3784,Z360,Z360⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z521,(R Z3931 u112 112),Z521,Z521⟩,Z1362,Z2214,(R u57 Z3118 57)⟩,⟨⟨Z678,(R Z4028 u20 20),Z678,Z678⟩,Z1585,Z2340,Z3353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z934 u81 81),(R Z4138 u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1840,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨⟨Z546,(R Z3952 u112 112),Z546,Z546⟩,Z1398,Z2232,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z736,Z4049,Z736,Z736⟩,Z1609,Z2374,Z3436⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,⟨(R u116 Z1019 116),Z4160,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z475,Z3876,Z475,Z475⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨⟨Z588,Z3973,Z588,Z588⟩,(R u85 Z1488 85),Z2258,(R Z3259 u128 128)⟩,⟨⟨Z778,Z4069,Z778,Z778⟩,(R u101 (R u65 Z1703 65) 101),Z2399,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4074,Z783,Z783⟩,Z1726,Z2421⟩,⟨⟨Z258,Z3716,Z258,Z258⟩,(R u21 Z1057 21),(R u37 Z1906 37),Z2753⟩,⟨⟨Z480,Z3887,Z480,Z480⟩,(R u121 Z1268 121),Z2135,(R u57 Z3001 57)⟩,⟨⟨Z595,(R Z3981 u20 20),Z595,Z595⟩,Z1506,Z2269,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z4101,Z811,Z811⟩,Z1770,(R u64 Z2451 64)⟩,⟨⟨(R Z323 u5 5),Z3760,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R u120 Z2841 120)⟩,⟨⟨Z505,Z3918,Z505,Z505⟩,Z1314,Z2170,(R u121 Z3039 121)⟩,⟨⟨(R Z644 u5 5),(R Z4017 u20 20),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1560,(R u101 Z2311 101),Z3323⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4123,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1812,Z2594⟩,⟨⟨Z400,Z3792,Z400,Z400⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u57 Z2920 57)⟩,⟨⟨Z529,Z3938,Z529,Z529⟩,Z1367,Z2221,(R u121 Z3143 121)⟩,⟨⟨Z694,Z4034,Z694,Z694⟩,Z1591,Z2345,Z3388⟩⟩,⟨⟨⟨Z150,Z3661,Z150,Z150⟩,⟨(R Z959 u20 20),Z4145,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1866,(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,Z1220,(R Z2059 u112 112),(R u121 Z2942 121)⟩,⟨⟨Z554,Z3959,Z554,Z554⟩,Z1407,Z2237,(R u64 Z3214 64)⟩,⟨⟨Z748,Z4055,Z748,Z748⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2383,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4080,Z788,Z788⟩,Z1730,Z2427⟩,⟨⟨(R Z270 u5 5),Z3722,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u120 Z2790 120)⟩,⟨⟨Z491,Z3896,Z491,Z491⟩,(R u121 Z1280 121),Z2141,(R u57 Z3011 57)⟩,⟨⟨Z604,Z3989,Z604,Z604⟩,Z1513,(R Z2275 u112 112),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z820,(R Z4105 u112 112),Z820,Z820⟩,Z1775,(R Z2537 u81 81)⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,Z1129,(R u37 Z1960 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z513,Z3923,Z513,Z513⟩,(R (R Z1338 u92 92) u122 122),Z2192,Z3052⟩,⟨⟨(R Z665 u69 69),(R Z4021 u20 20),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1571,Z2329,Z3329⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,Z4130,Z924,Z924⟩,Z1819,(R Z2618 u52 52)⟩,⟨⟨Z405,Z3821,Z405,Z405⟩,(R u85 Z1169 85),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z538,(R Z3943 u20 20),Z538,Z538⟩,(R Z1389 u92 92),Z2225,(R u64 Z3160 64)⟩,⟨⟨Z712,Z4039,Z712,Z712⟩,Z1597,Z2349,Z3408⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,⟨Z970,Z4151,Z970,Z970⟩,(R u37 (R Z1888 u5 5) 37),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z465,Z3867,Z465,Z465⟩,Z1225,(R u57 Z2074 57),(R u57 Z2947 57)⟩,⟨⟨Z558,Z3964,Z558,Z558⟩,Z1447,Z2241,Z3237⟩,⟨⟨Z767,Z4062,Z767,Z767⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2388,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z793,(R Z4086 u112 112),Z793,Z793⟩,Z1751,(R Z2432 u112 112)⟩,⟨⟨Z289,Z3745,Z289,Z289⟩,(R u21 Z1079 21),Z1931,Z2797⟩,⟨⟨Z497,Z3902,Z497,Z497⟩,Z1299,Z2156,(R u57 Z3015 57)⟩,⟨⟨(R Z615 u92 92),Z3997,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1518,(R u37 Z2285 37),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4112,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1788,(R Z2563 u52 52)⟩,⟨⟨(R Z350 u69 69),Z3780,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u120 Z2895 120)⟩,⟨⟨Z518,Z3928,Z518,Z518⟩,Z1349,Z2197,(R u57 Z3106 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4025 u20 20) u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1582,Z2335,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,(R Z4134 u112 112),Z928,Z928⟩,Z1827,(R u116 Z2677 116)⟩,⟨⟨(R u1 Z424 1),Z3830,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1190,Z2024,(R u57 Z2928 57)⟩,⟨⟨Z543,Z3948,Z543,Z543⟩,Z1393,Z2229,Z3192⟩,⟨⟨(R Z723 u94 94),Z4043,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1603,Z2365,Z3432⟩⟩,⟨⟨⟨Z175,Z3703,Z175,Z175⟩,⟨(R Z984 u81 81),Z4157,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z472,Z3872,Z472,Z472⟩,Z1235,(R u121 Z2093 121),(R u57 Z2951 57)⟩,⟨⟨Z565,Z3969,Z565,Z565⟩,(R u21 Z1467 21),Z2252,Z3256⟩,⟨⟨Z775,Z4066,Z775,Z775⟩,(R u37 (R u1 Z1678 1) 37),Z2392,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3559,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,Z4097,Z805,Z805⟩,Z1756,(R u64 Z2441 64)⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2826⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,Z1310,(R Z2166 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z619,Z4006,Z619,Z619⟩,Z1553,(R u37 Z2294 37),Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,Z4117,Z883,Z883⟩,Z1808,(R u116 Z2580 116)⟩,⟨⟨Z366,Z3786,Z366,Z366⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u57 Z2914 57)⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,Z1363,Z2217,Z3129⟩,⟨⟨Z681,(R Z4029 u20 20),Z681,Z681⟩,Z1586,Z2341,Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R Z4139 u112 112),Z936,Z936⟩,(R Z1842 u52 52),(R u116 Z2681 116)⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1215 120),(R u120 Z2043 120),(R u121 Z2938 121)⟩,⟨⟨Z547,Z3953,Z547,Z547⟩,Z1400,Z2233,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z737,Z4050,Z737,Z737⟩,(R u64 Z1610 64),Z2375,Z3437⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,⟨(R u116 Z1022 116),Z4161,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨⟨Z589,Z3974,Z589,Z589⟩,(R u85 Z1493 85),Z2259,(R Z3260 u128 128)⟩,⟨⟨Z779,(R Z4070 u112 112),Z779,Z779⟩,(R u101 (R u65 Z1704 65) 101),Z2400,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z4076,Z784,Z784⟩,Z1727,Z2424⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),Z2770⟩,⟨⟨Z486,Z3888,Z486,Z486⟩,(R u121 Z1271 121),Z2138,(R u57 Z3002 57)⟩,⟨⟨Z596,Z3983,Z596,Z596⟩,Z1507,(R Z2270 u112 112),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z814,Z4102,Z814,Z814⟩,Z1771,Z2457⟩,⟨⟨(R Z326 u5 5),Z3762,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨⟨Z506,Z3919,Z506,Z506⟩,Z1322,Z2183,(R u121 Z3040 121)⟩,⟨⟨Z645,(R Z4018 u20 20),Z645,Z645⟩,Z1565,(R u101 Z2316 101),Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z920,(R Z4124 u112 112),Z920,Z920⟩,Z1813,Z2610⟩,⟨⟨Z402,Z3810,Z402,Z402⟩,(R u85 Z1159 85),(R u101 Z1999 101),(R u57 Z2921 57)⟩,⟨⟨Z530,Z3939,Z530,Z530⟩,Z1381,Z2222,(R u121 Z3144 121)⟩,⟨⟨Z697,Z4035,Z697,Z697⟩,Z1592,Z2346,Z3390⟩⟩,⟨⟨⟨Z152,Z3663,Z152,Z152⟩,⟨Z967,Z4146,Z967,Z967⟩,(R u37 Z1873 37),(R u116 Z2688 116)⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,(R u120 Z1221 120),Z2064,(R u121 Z2943 121)⟩,⟨⟨Z555,Z3960,Z555,Z555⟩,Z1410,Z2238,(R u64 Z3219 64)⟩,⟨⟨Z749,(R Z4056 u112 112),Z749,Z749⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2385,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z789,Z4082,Z789,Z789⟩,Z1732,Z2428⟩,⟨⟨Z284,Z3724,Z284,Z284⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1912 37),(R u120 Z2792 120)⟩,⟨⟨Z492,Z3897,Z492,Z492⟩,(R Z1282 u81 81),Z2142,(R u57 Z3012 57)⟩,⟨⟨Z609,Z3990,Z609,Z609⟩,Z1514,Z2276,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z825 u112 112),Z4107,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1782,Z2541⟩,⟨⟨Z336,Z3775,Z336,Z336⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u120 Z2889 120)⟩,⟨⟨Z515,Z3924,Z515,Z515⟩,(R (R Z1339 u94 94) u122 122),Z2193,(R Z3076 u52 52)⟩,⟨⟨(R Z666 u69 69),(R Z4022 u20 20),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1572,Z2330,Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z925,Z4131,Z925,Z925⟩,Z1820,(R Z2619 u52 52)⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,(R u85 Z1170 85),Z2016,(R u57 Z2925 57)⟩,⟨⟨Z539,Z3944,Z539,Z539⟩,(R Z1390 u92 92),Z2226,(R u64 Z3172 64)⟩,⟨⟨(R Z718 u94 94),Z4040,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1598,Z2353,Z3410⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3670,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z971,Z4152,Z971,Z971⟩,(R u101 Z1889 101),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,(R u120 Z1226 120),(R u57 Z2076 57),(R u57 Z2948 57)⟩,⟨⟨Z559,Z3965,Z559,Z559⟩,(R u21 Z1449 21),Z2242,Z3251⟩,⟨⟨Z770,Z4063,Z770,Z770⟩,(R u37 (R u1 Z1666 1) 37),Z2389,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,Z4088,Z795,Z795⟩,Z1752,(R Z2433 u112 112)⟩,⟨⟨Z290,Z3746,Z290,Z290⟩,(R u21 Z1080 21),(R u101 Z1932 101),Z2806⟩,⟨⟨Z498,Z3903,Z498,Z498⟩,Z1302,Z2158,(R u121 Z3026 121)⟩,⟨⟨(R Z616 u92 92),(R Z3999 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1519,(R u37 Z2287 37),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨⟨Z87,Z3582,Z87,Z87⟩,⟨(R u21 (R u1 Z842 1) 21),Z4113,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1796,(R Z2565 u52 52)⟩,⟨⟨(R Z352 u69 69),Z3782,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z519,Z3929,Z519,Z519⟩,Z1352,Z2203,(R u57 Z3111 57)⟩,⟨⟨Z671,(R Z4026 u20 20),Z671,Z671⟩,Z1583,Z2336,Z3349⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,(R Z4135 u112 112),Z929,Z929⟩,Z1831,(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z429,Z3833,Z429,Z429⟩,(R (R Z1204 u20 20) u56 56),Z2026,(R u57 Z2929 57)⟩,⟨⟨Z544,Z3949,Z544,Z544⟩,Z1395,Z2230,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z724,Z4047,Z724,Z724⟩,Z1605,Z2372,Z3433⟩⟩,⟨⟨⟨Z178,Z3706,Z178,Z178⟩,⟨(R Z985 u81 81),Z4158,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z473,Z3874,Z473,Z473⟩,(R u57 Z1239 57),(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨⟨Z579,Z3971,Z579,Z579⟩,Z1470,Z2253,Z3257⟩,⟨⟨Z776,Z4067,Z776,Z776⟩,(R u101 (R u65 Z1692 65) 101),Z2394,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z806,Z4098,Z806,Z806⟩,Z1758,(R u64 Z2443 64)⟩,⟨⟨Z305,Z3757,Z305,Z305⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R Z2830 u56 56)⟩,⟨⟨Z502,Z3915,Z502,Z502⟩,Z1311,(R Z2167 u122 122),(R u121 Z3036 121)⟩,⟨⟨Z621,Z4011,Z621,Z621⟩,Z1554,(R u37 Z2296 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3606,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z901,Z4119,Z901,Z901⟩,Z1809,(R u116 Z2583 116)⟩,⟨⟨Z375,Z3787,Z375,Z375⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z2916 57)⟩,⟨⟨Z524,Z3933,Z524,Z524⟩,Z1364,Z2218,(R u121 Z3132 121)⟩,⟨⟨Z687,(R Z4031 u20 20),Z687,Z687⟩,Z1587,Z2342,Z3372⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨Z954,(R Z4140 u112 112),Z954,Z954⟩,(R Z1843 u52 52),(R u116 Z2683 116)⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u120 Z2047 120),(R u121 Z2939 121)⟩,⟨⟨Z548,Z3954,Z548,Z548⟩,Z1401,Z2234,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z743,Z4052,Z743,Z743⟩,Z1627,(R Z2377 u112 112),Z3439⟩⟩,⟨⟨⟨Z184,Z3712,Z184,Z184⟩,⟨(R u116 Z1031 116),Z4165,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,(R u57 Z1251 57),(R u121 Z2109 121),(R u57 Z2956 57)⟩,⟨⟨Z590,Z3978,Z590,Z590⟩,(R Z1496 u94 94),Z2263,(R Z3261 u128 128)⟩,⟨⟨Z780,Z4071,Z780,Z780⟩,Z1712,Z2401,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z786,Z4077,Z786,Z786⟩,Z1728,Z2425⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,(R u85 Z1060 85),(R u37 Z1909 37),Z2771⟩,⟨⟨Z488,Z3891,Z488,Z488⟩,(R u121 Z1274 121),Z2139,(R u57 Z3003 57)⟩,⟨⟨Z598,Z3985,Z598,Z598⟩,Z1511,(R Z2271 u112 112),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z815,Z4103,Z815,Z815⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,(R u85 Z1112 85),Z1958,Z2850⟩,⟨⟨Z507,Z3920,Z507,Z507⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2188,(R u121 Z3041 121)⟩,⟨⟨Z647,(R Z4019 u20 20),Z647,Z647⟩,Z1566,(R u101 Z2322 101),Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z921,Z4126,Z921,Z921⟩,Z1814,(R Z2615 u52 52)⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R u57 Z2922 57)⟩,⟨⟨Z531,Z3940,Z531,Z531⟩,Z1384,Z2223,(R u121 Z3150 121)⟩,⟨⟨Z701,Z4037,Z701,Z701⟩,Z1595,Z2347,Z3395⟩⟩,⟨⟨⟨Z154,Z3665,Z154,Z154⟩,⟨Z968,Z4147,Z968,Z968⟩,(R u37 Z1875 37),(R u116 Z2689 116)⟩,⟨⟨Z462,Z3864,Z462,Z462⟩,Z1222,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z556,Z3961,Z556,Z556⟩,Z1413,Z2239,(R u64 Z3221 64)⟩,⟨⟨Z751,Z4057,Z751,Z751⟩,(R (R Z1656 u94 94) u128 128),Z2386,Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3525,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z790,Z4084,Z790,Z790⟩,Z1735,(R Z2430 u112 112)⟩,⟨⟨Z287,Z3735,Z287,Z287⟩,Z1076,(R u37 Z1913 37),(R u120 Z2793 120)⟩,⟨⟨Z495,(R Z3900 u20 20),Z495,Z495⟩,Z1288,Z2143,(R u57 Z3013 57)⟩,⟨⟨(R Z612 u92 92),Z3993,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1516,(R u37 Z2278 37),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z826 u112 112),Z4108,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1785,Z2551⟩,⟨⟨Z346,Z3776,Z346,Z346⟩,(R u21 Z1131 21),(R u37 Z1962 37),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z516,Z3925,Z516,Z516⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2194,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z668 u69 69),(R Z4023 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1577,Z2332,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z4132,Z926,Z926⟩,Z1822,Z2646⟩,⟨⟨(R u1 Z417 1),Z3824,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1171 85),Z2020,(R u57 Z2926 57)⟩,⟨⟨Z541,Z3945,Z541,Z541⟩,(R Z1391 u92 92),Z2227,(R u64 Z3173 64)⟩,⟨⟨(R Z720 u94 94),(R Z4041 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,Z1599,Z2361,Z3412⟩⟩,⟨⟨⟨Z172,Z3672,Z172,Z172⟩,⟨Z972,Z4153,Z972,Z972⟩,(R u101 Z1890 101),(R u116 Z2693 116)⟩,⟨⟨Z470,Z3870,Z470,Z470⟩,(R u120 Z1227 120),(R u57 Z2080 57),(R u57 Z2949 57)⟩,⟨⟨Z560,Z3966,Z560,Z560⟩,(R u21 Z1456 21),Z2243,Z3252⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,(R u37 (R u1 Z1672 1) 37),Z2390,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,Z4091,Z796,Z796⟩,Z1753,(R u64 Z2438 64)⟩,⟨⟨(R Z296 u69 69),Z3749,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1933 101),Z2823⟩,⟨⟨Z499,(R Z3909 u112 112),Z499,Z499⟩,Z1305,Z2161,(R u121 Z3027 121)⟩,⟨⟨(R Z617 u92 92),Z4001,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1521,(R u37 Z2290 37),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4115 u112 112),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1799,(R Z2567 u52 52)⟩,⟨⟨Z353,Z3783,Z353,Z353⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,Z1358,Z2213,(R u57 Z3117 57)⟩,⟨⟨Z677,(R Z4027 u20 20),Z677,Z677⟩,Z1584,Z2339,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z932 u81 81),(R Z4136 u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1839 u52 52),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨(R u65 Z434 65),Z3835,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1205 u20 20) u56 56),Z2029,(R u121 Z2935 121)⟩,⟨⟨Z545,Z3950,Z545,Z545⟩,Z1397,Z2231,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z734,Z4048,Z734,Z734⟩,Z1606,Z2373,Z3434⟩⟩,⟨⟨⟨Z179,Z3707,Z179,Z179⟩,⟨(R Z988 u81 81),Z4159,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨⟨Z587,(R Z3972 u112 112),Z587,Z587⟩,(R u85 Z1484 85),Z2257,(R Z3258 u128 128)⟩,⟨⟨Z777,Z4068,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),Z2395,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z808,Z4099,Z808,Z808⟩,Z1761,(R u64 Z2445 64)⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u120 Z2837 120)⟩,⟨⟨Z503,Z3916,Z503,Z503⟩,Z1312,(R Z2168 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z622,Z4013,Z622,Z622⟩,Z1558,Z2299,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3608,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z903,Z4121,Z903,Z903⟩,Z1810,Z2586⟩,⟨⟨Z378,Z3789,Z378,Z378⟩,Z1154,(R u101 Z1996 101),(R u57 Z2917 57)⟩,⟨⟨Z525,Z3935,Z525,Z525⟩,Z1365,Z2219,(R u121 Z3137 121)⟩,⟨⟨Z692,(R Z4032 u20 20),Z692,Z692⟩,Z1588,Z2343,Z3375⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨Z956,Z4142,Z956,Z956⟩,(R Z1844 u52 52),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨Z550,Z3955,Z550,Z550⟩,Z1404,Z2235,Z3211⟩,⟨⟨Z744,Z4053,Z744,Z744⟩,Z1640,(R Z2379 u112 112),Z3445⟩⟩,⟨⟨⟨Z186,Z3713,Z186,Z186⟩,⟨(R Z1036 u92 92),Z4166,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,Z1256,Z2112,Z2999⟩,⟨⟨Z591,Z3979,Z591,Z591⟩,Z1501,Z2264,(R Z3262 u128 128)⟩,⟨⟨Z781,Z4072,Z781,Z781⟩,Z1723,Z2406,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
