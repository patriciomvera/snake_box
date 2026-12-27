import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2582557 : Store4 := (node (node (node (node (node (lf 155655) (lf 516119) (lf 1908841) (lf 3252619)) (node (lf 1543675923) (lf 35738356260897) (lf 9445818464107210014896) (lf 12080021539)) (node (lf 8191210140627843072142) (lf 14027432077) (lf 1153060609606910140) (lf 16107724912)) (node (lf 11611185293) (lf 1810525) (lf 3522871) (lf 11611185293))) (node (node (lf 13221666949) (lf 9224227824150620029082) (lf 876643) (lf 3506559)) (node (lf 10537312403) (lf 565315) (lf 111830139851395718072385586) (lf 11274879016)) (node (lf 106113677910161) (lf 14966989007) (lf 141304358756543) (lf 15435874388)) (node (lf 12819226767) (lf 138553297830044) (lf 3195211) (lf 12819226767))) (node (node (lf 1122313) (lf 139100906021045) (lf 15906480301) (lf 139647641436176)) (node (lf 1319063) (lf 47833655336967) (lf 974951) (lf 12080382004)) (node (lf 810742502202318980) (lf 62128917192721) (lf 1157564759124345024) (lf 16912449632)) (node (lf 132504104607919) (lf 122610177917086) (lf 3539287) (lf 132504104607919))) (node (node (lf 1171471) (lf 8523358271) (lf 131407143362735) (lf 139648446742556)) (node (lf 1286173) (lf 12175328519692063703106) (lf 16980598971) (lf 131954281152576)) (node (lf 1044931881915957384) (lf 12544308438262509764628) (lf 3522835) (lf 1044931881915957384)) (node (lf 3557187603) (lf 129757942939812) (lf 3408231) (lf 3557187603)))) (node (node (node (lf 1597573) (lf 11437512784544167936022) (lf 62129453998121) (lf 3375485)) (node (lf 10403111059) (lf 106115691421873) (lf 9445818463007429755056) (lf 688163)) (node (lf 53328528793629) (lf 15906611405) (lf 2089087) (lf 17047249022)) (node (lf 1433647) (lf 51133398294557) (lf 3506497) (lf 1433647))) (node (node (lf 4764917767) (lf 68723570860061) (lf 1925347) (lf 9663963152)) (node (lf 12147990677) (lf 1614019) (lf 2056419) (lf 126455112319016)) (node (lf 319523) (lf 13893165199) (lf 9445881521099197104318) (lf 17046683732)) (node (lf 1450033) (lf 53332690001999) (lf 3359055) (lf 1450033))) (node (node (lf 40134926016521) (lf 139101174472885) (lf 62129856897103) (lf 98966515908636)) (node (lf 87970997764232) (lf 98531217785703672605851654) (lf 17114783975) (lf 131953475846196)) (node (lf 96218610196615) (lf 131955422757008) (lf 3252619) (lf 131956831289446)) (node (lf 132503030833321) (lf 12986944728738600452128) (lf 3211615) (lf 132503030833321))) (node (node (lf 96217938911367) (lf 8523341855) (lf 1974385) (lf 105563719991326)) (node (lf 121506840682651) (lf 1925325) (lf 2072701) (lf 1597512)) (node (lf 1532077) (lf 12618104422856248672278) (lf 3293467) (lf 1532077)) (node (lf 102266662445202) (lf 108203214782563847118798918) (lf 3178861) (lf 102266662445202)))) (node (node (node (lf 106662426886276) (lf 4228358203) (lf 132506789404841) (lf 3473789)) (node (lf 14161240211) (lf 141300197728433) (lf 958547) (lf 1925155)) (node (lf 53330676293661) (lf 1695823) (lf 14093884496544365527102) (lf 15435874376)) (node (lf 7449600047) (lf 68725987057693) (lf 3342661) (lf 7449600047))) (node (node (lf 13355786375) (lf 68723570810925) (lf 68727060930605) (lf 9664225296)) (node (lf 5838659603) (lf 1613893) (lf 8389566549) (lf 138549740404776)) (node (lf 99517413531813) (lf 53331750412361) (lf 141304359002305) (lf 1925206)) (node (lf 62126769446957) (lf 69825498701855) (lf 3473749) (lf 62126769446957))) (node (node (lf 11342520455) (lf 103915996946589) (lf 69826438291535) (lf 10469572636)) (node (lf 87421711769747) (lf 57729796874309) (lf 17181884648) (lf 13087801408)) (node (lf 95668787273862) (lf 6107619411) (lf 3416479) (lf 16108052592)) (node (lf 106114751733905) (lf 13060772241828601151522) (lf 3440993) (lf 106114751733905))) (node (node (lf 1187857) (lf 106115691307167) (lf 13577312605488510992464) (lf 10603888670)) (node (lf 8117414155484147122316) (lf 1794243) (lf 14020088513050675347548) (lf 1597526)) (node (lf 4094042157) (lf 6376104027) (lf 3162411) (lf 4094042157)) (node (lf 93091568025196665124454420) (lf 108203214782563297027211302) (lf 3375473) (lf 93091568025196665124454420)))) (node (node (node (lf 13221568645) (lf 12819325083) (lf 1908905) (lf 3383707)) (node (lf 46731190509573) (lf 1153027620231151776) (lf 1007699) (lf 98967321215016)) (node (lf 88521357631633) (lf 7449862223) (lf 141304358985919) (lf 16912449608)) (node (lf 16040468655) (lf 139103053652125) (lf 3424585) (lf 16040468655))) (node (node (lf 11208417415) (lf 106115557187765) (lf 16175177901) (lf 9664462864)) (node (lf 10671546515) (lf 112163408068740) (lf 8523800679) (lf 13087703092)) (node (lf 12148088997) (lf 62128917192781) (lf 17249050865) (lf 15435874400)) (node (lf 62126769446929) (lf 105785658228184424664121374) (lf 3408215) (lf 62126769446929))) (node (node (lf 756683911430455428) (lf 9298023808194401632412) (lf 140203907735727) (lf 126454307012636)) (node (lf 981871590655615122) (lf 12101424440460528091144) (lf 8389615675) (lf 12885688384)) (node (lf 3288670217) (lf 12544308438262509879364) (lf 3457287) (lf 17047576702)) (node (lf 8855234388183685070992) (lf 129757943185604) (lf 3539297) (lf 8855234388183685070992))) (node (node (lf 7674638247921714299016) (lf 140200551768223) (lf 13577312604388730732592) (lf 131951999451166)) (node (lf 7010483411371519295630) (lf 7315529805) (lf 114852565098911132447113276) (lf 15436636262)) (node (lf 12685025453) (lf 14832853147) (lf 3326251) (lf 12685025453)) (node (lf 99517749035156) (lf 9076870068535266394310) (lf 3506545) (lf 99517749035156))))) (node (node (node (node (lf 9518817198302440767492) (lf 319511) (lf 62129454243913) (lf 3449251)) (node (lf 1812111379) (lf 4362592289) (lf 8892402629997261095088) (lf 12885426211)) (node (lf 8191210140077751713934) (lf 14832738501) (lf 1153060609606779068) (lf 16912449603)) (node (lf 15906218149) (lf 53332555817045) (lf 3178813) (lf 15906218149))) (node (node (lf 13221798021) (lf 1548349) (lf 1007723) (lf 3539327)) (node (lf 12147925139) (lf 581699) (lf 2056439) (lf 11274977320)) (node (lf 10805813393) (lf 16040730831) (lf 9445881521099734106334) (lf 1925204)) (node (lf 16040583343) (lf 1826911) (lf 3244363) (lf 16040583343))) (node (node (lf 40134925950983) (lf 139100906021021) (lf 9298240007368015970476) (lf 86871887822876)) (node (lf 1237129) (lf 56629748359175) (lf 974935) (lf 126455917625396)) (node (lf 1368103) (lf 131955422773452) (lf 3162371) (lf 17046683744)) (node (lf 132503030849681) (lf 1585320401457348688) (lf 3391835) (lf 132503030849681))) (node (node (lf 87420906365063) (lf 69823350956063) (lf 8855513644349823500462) (lf 10603487262)) (node (lf 33537051025429) (lf 1695949) (lf 17114816731) (lf 138551351017536)) (node (lf 1044931881915941000) (lf 52232641372183) (lf 3178773) (lf 1044931881915941000)) (node (lf 417811) (lf 1892455) (lf 3424615) (lf 417811)))) (node (node (node (lf 1204359) (lf 532533) (lf 1908967) (lf 3391869)) (node (lf 12013723795) (lf 141300197744829) (lf 974965) (lf 704547)) (node (lf 53328528793617) (lf 14832738445) (lf 14093884496544902529118) (lf 688200)) (node (lf 4228259887) (lf 53332555767885) (lf 3522881) (lf 4228259887))) (node (node (lf 79187223900077411688054791) (lf 68723839311925) (lf 2056427) (lf 92368640737296)) (node (lf 12147925125) (lf 1630403) (lf 2056371) (lf 11275165736)) (node (lf 417827) (lf 16040845519) (lf 9445881518900173848766) (lf 786518)) (node (lf 62125695688745) (lf 69825498701911) (lf 3375445) (lf 62125695688745))) (node (node (lf 9740061023700435124228) (lf 106115557073053) (lf 62129856897071) (lf 105563585773596)) (node (lf 1269787) (lf 113263053914246) (lf 2105591) (lf 138550545711156)) (node (lf 127005338443943) (lf 5839167571) (lf 3293443) (lf 138553901154406)) (node (lf 106114751766673) (lf 1585320401457250336) (lf 3318163) (lf 106114751766673))) (node (node (lf 113810124955783) (lf 96114251527134608856825886) (lf 62129856946281) (lf 10603749406)) (node (lf 86322065875085) (lf 1695939) (lf 68727732019261) (lf 688195)) (node (lf 1532079) (lf 12618104419007622332438) (lf 3522847) (lf 1532079)) (node (lf 1482805) (lf 108203214782563847118798886) (lf 3309933) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 12819341499) (lf 15638257833) (lf 3506557)) (node (lf 1220629) (lf 141300197728417) (lf 1007735) (lf 16107044899)) (node (lf 53330676293649) (lf 6376005711) (lf 14093884494345342271550) (lf 876616)) (node (lf 11879702695) (lf 68725718556749) (lf 3342663) (lf 11879702695))) (node (node (lf 10134610055) (lf 68723570810909) (lf 13429734148749316948012) (lf 9664266256)) (node (lf 47830836371463) (lf 46734412161093) (lf 8389566517) (lf 139649252048936)) (node (lf 95119098552453) (lf 62127843434569) (lf 17249067249) (lf 16107044950)) (node (lf 35737416572945) (lf 69825364451415) (lf 3490133) (lf 35737416572945))) (node (node (lf 9731907717) (lf 139100905971885) (lf 69826438291503) (lf 10469670940)) (node (lf 102815008792731) (lf 44535120437257) (lf 2056315) (lf 12885491776)) (node (lf 126455515512999) (lf 5839151123) (lf 3449251) (lf 16912449643)) (node (lf 132504104607913) (lf 1892579) (lf 3473761) (lf 132504104607913))) (node (node (lf 82209907429036952849055752) (lf 140200686117039) (lf 13577312605488510992432) (lf 10603905054)) (node (lf 8117414157133615890572) (lf 1925339) (lf 14020088513050675347516) (lf 786499)) (node (lf 7315267629) (lf 6376087635) (lf 3244331) (lf 7315267629)) (node (lf 103915996995749) (lf 128108608413863) (lf 3408241) (lf 103915996995749)))) (node (node (node (lf 11074117765) (lf 16845889723) (lf 16175145129) (lf 3408255)) (node (lf 46732801187861) (lf 1153027620231053472) (lf 1007667) (lf 105564391079976)) (node (lf 106113677910173) (lf 7449731087) (lf 141304358953199) (lf 17046683720)) (node (lf 12819226791) (lf 138553297944780) (lf 3457353) (lf 12819226791))) (node (node (lf 13355901063) (lf 106115557187741) (lf 139104396091565) (lf 126453501706256)) (node (lf 10671546503) (lf 1630279) (lf 8523800663) (lf 12080185396)) (node (lf 11342749829) (lf 62128917192777) (lf 17249050817) (lf 876640)) (node (lf 106114751783081) (lf 140202699612319) (lf 3424599) (lf 106114751783081))) (node (node (lf 86321394720901) (lf 9298010295745849426076) (lf 132507191861423) (lf 10469859356)) (node (lf 981886983952629915) (lf 12101532526851584983048) (lf 8523833435) (lf 126456722931776)) (node (lf 89464347790445215167578120) (lf 12544200348022960848916) (lf 3227913) (lf 138554572243056)) (node (lf 8855301943827497320592) (lf 129757943185572) (lf 3228003) (lf 8855301943827497320592))) (node (node (lf 7674638256168252850316) (lf 1144019871287689390) (lf 132507192107241) (lf 138549069316126)) (node (lf 8191075032088930599054) (lf 7315497029) (lf 14020088509751603462204) (lf 1925187)) (node (lf 11879686285) (lf 14967070875) (lf 3375413) (lf 11879686285)) (node (lf 846776247694688404) (lf 9076870068535266394278) (lf 3359091) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 4228276247) (lf 62129454243881) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 4362575905) (lf 9445818464107209818288) (lf 1597475)) (node (lf 1318945) (lf 15906480325) (lf 1139548160517701820) (lf 16913031292)) (node (lf 15906349229) (lf 68725987057755) (lf 3277119) (lf 15906349229))) (node (node (lf 1105927) (lf 68723839311931) (lf 1941739) (lf 85771570872336)) (node (lf 99516339626131) (lf 680003) (lf 2023651) (lf 11274993704)) (node (lf 12953329821) (lf 14966972615) (lf 9445881521099734106302) (lf 16107044948)) (node (lf 16040452239) (lf 53332690034775) (lf 3293515) (lf 16040452239))) (node (node (lf 40133315338245) (lf 106115557138605) (lf 1957999) (lf 10469269532)) (node (lf 1319061) (lf 56630687948871) (lf 2089207) (lf 12080472116)) (node (lf 6912548903) (lf 114912791199888) (lf 3187075) (lf 15435915366)) (node (lf 106114751766697) (lf 12986944728738600452128) (lf 3440987) (lf 106114751766697))) (node (node (lf 96217938927759) (lf 8523341883) (lf 9372026984762365821102) (lf 92369580261406)) (node (lf 33537319477269) (lf 1679555) (lf 17114816699) (lf 139650862661696)) (node (lf 10994736881380318609442) (lf 12618104422856248672326) (lf 3227925) (lf 10994736881380318609442)) (node (lf 12550840499) (lf 57731273482279) (lf 3457383) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 434217) (lf 15638257833) (lf 3416479)) (node (lf 14161207443) (lf 141300197744817) (lf 1007733) (lf 786467)) (node (lf 53330676293663) (lf 15906480269) (lf 14093884496544902529086) (lf 704584)) (node (lf 7449485359) (lf 68725987057749) (lf 3547567) (lf 7449485359))) (node (node (lf 9597689991) (lf 68723839311917) (lf 1941613) (lf 98965710602256)) (node (lf 99516339626117) (lf 1728707) (lf 1859763) (lf 15771959336)) (node (lf 811043) (lf 16040714383) (lf 9408965512754617893054) (lf 15435874390)) (node (lf 62126769446959) (lf 53332690001951) (lf 3391829) (lf 62126769446959))) (node (node (lf 9731907719) (lf 139101174472877) (lf 69826572574799) (lf 10469531676)) (node (lf 17044376608787) (lf 57729259987013) (lf 2023657) (lf 139650057355316)) (node (lf 127004935774343) (lf 6107603027) (lf 3326211) (lf 139653412798566)) (node (lf 132504104607917) (lf 1585320401323032608) (lf 3375457) (lf 132504104607917))) (node (node (lf 113811198828687) (lf 106115691405471) (lf 62129856946257) (lf 13087522846)) (node (lf 6936696433977169445004) (lf 1794255) (lf 68727329366077) (lf 1597524)) (node (lf 1925295) (lf 12618104422856248573974) (lf 3326241) (lf 1925295)) (node (lf 33538661834773) (lf 108203214755541699262988326) (lf 3285391) (lf 33538661834773)))) (node (node (node (lf 9463472261) (lf 12685107355) (lf 1974505) (lf 3539325)) (node (lf 46731190509587) (lf 869299194305052832) (lf 974931) (lf 16912449571)) (node (lf 10625612834976808796176) (lf 7449747535) (lf 115457101795695841518534718) (lf 1925192)) (node (lf 12819243183) (lf 68725718556701) (lf 3375433) (lf 12819243183))) (node (node (lf 11208351879) (lf 68723570745373) (lf 13429788191944845393964) (lf 9664364560)) (node (lf 5838725143) (lf 46734143692805) (lf 7852433461) (lf 105565196386356)) (node (lf 11611218085) (lf 62128917192783) (lf 17249067201) (lf 16912449622)) (node (lf 62126769446953) (lf 69825364418639) (lf 3539285) (lf 62126769446953))) (node (node (lf 11342520453) (lf 139100905971869) (lf 110620845065368920025317422) (lf 10469687324)) (node (lf 120407194837147) (lf 57729796874249) (lf 8523849851) (lf 12885590080)) (node (lf 126455515504774) (lf 119860928987282) (lf 3547567) (lf 16913358972)) (node (lf 132503030800529) (lf 15906709669) (lf 3490145) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 140200686117023) (lf 111225344864161882050265136) (lf 10603986974)) (node (lf 1302559) (lf 1053962173398220994) (lf 14020088513050675216444) (lf 1597536)) (node (lf 7315365933) (lf 104576584825608357357961242) (lf 3260715) (lf 7315365933)) (node (lf 103366241173668) (lf 127008828350631) (lf 3457393) (lf 103366241173668)))) (node (node (node (lf 13221601413) (lf 12550824091) (lf 893035) (lf 3441023)) (node (lf 46732801122309) (lf 1153027620096835744) (lf 811091) (lf 11274838056)) (node (lf 10805829777) (lf 100949364644900102929432590) (lf 141304358887647) (lf 704596)) (node (lf 11745419407) (lf 121510666272924) (lf 3490121) (lf 11745419407))) (node (node (lf 13356032135) (lf 139101174472891) (lf 16980484301) (lf 131951059927056)) (node (lf 86871553228934) (lf 47834058006599) (lf 1040503) (lf 12080283700)) (node (lf 12148121765) (lf 53331750363153) (lf 141304224686273) (lf 1925216)) (node (lf 132503030849705) (lf 140202699514015) (lf 3473751) (lf 132503030849705))) (node (node (lf 774704907479523460) (lf 1564735) (lf 140203773452495) (lf 131951865233436)) (node (lf 981886983818403986) (lf 12101532530700077023240) (lf 8523833403) (lf 12885778496)) (node (lf 1044931881915957412) (lf 12544308438262509879316) (lf 3326217) (lf 139654083887216)) (node (lf 1466419) (lf 127558517031076) (lf 3342691) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 1581121) (lf 132507192107185) (lf 139648580960286)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 141304224653501) (lf 1597547)) (node (lf 15906250925) (lf 14698569883) (lf 3522869) (lf 15906250925)) (node (lf 103366241058964) (lf 9076843046387410583718) (lf 3391859) (lf 103366241058964))))) (node (node (node (node (lf 1204357) (lf 4228177943) (lf 57731273269289) (lf 3219847)) (node (lf 10403094675) (lf 11806208975238779502624) (lf 9445818464106941382832) (lf 589859)) (node (lf 18144022470673) (lf 13758931085) (lf 1153060608667254972) (lf 17046683715)) (node (lf 15906218125) (lf 68725718605909) (lf 3350935) (lf 15906218125))) (node (node (lf 4764803079) (lf 68723570860085) (lf 1958123) (lf 86871082516496)) (node (lf 10537312389) (lf 811075) (lf 2023603) (lf 11275075624)) (node (lf 12953329809) (lf 16040714439) (lf 9445881521099733975230) (lf 16912449620)) (node (lf 8781505959783715618958) (lf 69825498701915) (lf 3342667) (lf 8781505959783715618958))) (node (node (lf 40134925950981) (lf 106115557138589) (lf 69826572574823) (lf 92369446043676)) (node (lf 1220745) (lf 56630687883271) (lf 2023655) (lf 15772057652)) (node (lf 6912532487) (lf 131955422773392) (lf 3227907) (lf 15772467302)) (node (lf 97318390276241) (lf 1585320401457348640) (lf 3490139) (lf 97318390276241))) (node (node (lf 113810124972175) (lf 8523341871) (lf 9372022478413690945710) (lf 98966650126366)) (node (lf 33537050976269) (lf 1794253) (lf 9372081034554964132026) (lf 589891)) (node (lf 1433773) (lf 12617996332616565440534) (lf 3326229) (lf 1433773)) (node (lf 12148170899) (lf 61029808365607) (lf 3506535) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 532521) (lf 16175145191) (lf 3441021)) (node (lf 12013756563) (lf 106115557105825) (lf 958563) (lf 15435874339)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 14093884496544902398014) (lf 786504)) (node (lf 4228243495) (lf 53332555767837) (lf 3178821) (lf 4228243495))) (node (node (lf 11208302727) (lf 68723839311901) (lf 68727060930637) (lf 105562780467216)) (node (lf 1237015) (lf 1859779) (lf 1126035161941164210) (lf 131952670539816)) (node (lf 1351717) (lf 1712209) (lf 17249067261) (lf 876630)) (node (lf 62125695672361) (lf 69825498701903) (lf 3424597) (lf 62125695672361))) (node (node (lf 92918464454791) (lf 139101174472861) (lf 69826572574767) (lf 13087506460)) (node (lf 10404224882845128286226) (lf 57729796874311) (lf 2105577) (lf 12885450816)) (node (lf 127005338427527) (lf 5704933395) (lf 3350935) (lf 16107044971)) (node (lf 132503030833297) (lf 1859683) (lf 3408225) (lf 132503030833297))) (node (node (lf 927837190414786694) (lf 140200686117051) (lf 62129722695761) (lf 10603790366)) (node (lf 8117414157133615939732) (lf 1925327) (lf 68726792364093) (lf 704579)) (node (lf 128655344124076) (lf 103367511432038389123694614) (lf 3375401) (lf 128655344124076)) (node (lf 4094074901) (lf 108203214782563847118569510) (lf 3342703) (lf 4094074901)))) (node (node (node (lf 11074084997) (lf 12819325107) (lf 16175145129) (lf 3359103)) (node (lf 46732801122323) (lf 1153027620231151792) (lf 1007715) (lf 17046683683)) (node (lf 10805829789) (lf 5302181903) (lf 141304358985967) (lf 16107044936)) (node (lf 11879702671) (lf 139103053766813) (lf 3408201) (lf 11879702671))) (node (node (lf 13355835527) (lf 95507501207548606221221916) (lf 16980517101) (lf 9664380944)) (node (lf 5838659591) (lf 11953832472922519257092) (lf 2023543) (lf 12080144436)) (node (lf 99517145063557) (lf 62127843418185) (lf 141304358904001) (lf 17046683734)) (node (lf 62125695639569) (lf 69825364418591) (lf 3359063) (lf 62125695639569))) (node (node (lf 11342585993) (lf 139100905906333) (lf 140203907735783) (lf 10469769244)) (node (lf 102814874558611) (lf 12101532530700077023300) (lf 8389615707) (lf 12885606464)) (node (lf 1384489) (lf 51132995510293) (lf 3383707) (lf 17046683755)) (node (lf 132504104607889) (lf 15637979301) (lf 3514795) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 140200551866527) (lf 13577312605488242360368) (lf 126454441230366)) (node (lf 86441664369572614550798358) (lf 1679437) (lf 14020088513050138345532) (lf 15435874371)) (node (lf 11879686309) (lf 14967087323) (lf 3309867) (lf 11879686309)) (node (lf 103366241173652) (lf 131407143297191) (lf 3482023) (lf 103366241173652)))) (node (node (node (lf 11074183301) (lf 16845856923) (lf 909419) (lf 3473791)) (node (lf 10182836931262867980292) (lf 1597507) (lf 811059) (lf 13087604776)) (node (lf 12953329823) (lf 14027448519) (lf 141304358887615) (lf 786516)) (node (lf 16040452263) (lf 138553297944732) (lf 3162443) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 103916399665309) (lf 16980484269) (lf 138548129792016)) (node (lf 1237141) (lf 56630687899719) (lf 7986798679) (lf 12080300084)) (node (lf 12148056197) (lf 62127843385361) (lf 17248952513) (lf 16107044960)) (node (lf 106114751783057) (lf 139652943790286) (lf 3490135) (lf 106114751783057))) (node (node (lf 918828892453707908) (lf 4362592287) (lf 140203773452463) (lf 138548935098396)) (node (lf 981886983952621714) (lf 12101532530700077006856) (lf 17114833147) (lf 15772155968)) (node (lf 1044928033423917192) (lf 12544308434414017740820) (lf 3522833) (lf 139654889193596)) (node (lf 434227) (lf 129757540286628) (lf 3359079) (lf 434227))) (node (node (lf 1204243) (lf 4362592317) (lf 141303419347121) (lf 11274616867)) (node (lf 8191210140627843104910) (lf 15906513101) (lf 1153060609606910172) (lf 16107044931)) (node (lf 12684992677) (lf 16846119067) (lf 3506487) (lf 12684992677)) (node (lf 516147) (lf 9076870067985174806694) (lf 3506547) (lf 516147))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd923b0c2bf06c9 0x7f23b1c2c50752 0x143a3b2c0ad026e 0x12f4134876789aa) (w 0x1dae1a583688ed3 0x1db6278849906b1 0x9be137827302dd 0x1dbe24a84990a1d)) (q (w 0xd9e1b6849506cd 0x16da1b6c24703ed 0x1dc62ca84958c32 0x182a3b9c3b10ed1) (w 0x1dde2e787758c1a 0x1dee1e3877989e2 0x14323bec1a500dd 0x10dc27f477f888e))) (q (q (w 0x1e0e1a5835c8f03 0x1e1605180ab0021 0x18243c3c6190c2d 0xedc27a850f0f13) (w 0x423c5c4d50976 0xdaa3c6c0b90176 0xd2c261878f816a 0x13c43ba85f28f23)) (q (w 0x10dc365479388e2 0x14ec36c47958d92 0x13fa3ccc7410f2f 0x9c40b7479b8946) (w 0x4e40af479d84da 0x137c29885028f3f 0x16dc30c85aa8f43 0x14d429786e28f47)))) (q (q (q (w 0x1d7c29d86e48f4b 0x47c33a47a78f4a 0x1eae30c85cc8f53 0x1ebe1e587ad8c2e) (w 0x17ee2ab85fb0941 0x16f23d8c27902dd 0x16b23d9c5e50bee 0x1ede2e787b58c1a)) (q (w 0xf123dcc4190d35 0x1eac2db47bb8b9a 0xd923dec3c50f57 0x175c2ea47bf8f56) (w 0x1f0e30185ae8f83 0x1f161b284990a15 0x1402100c2010a1d 0x98428747c789be))) (q (q (w 0x1f2e09286428f93 0x7da3e6c11701f1 0x7140b747cf894e 0x1f4e08b80fa8fa3) (w 0x17c23eac4c50e6d 0x10dc28347d78c32 0x1f6e09c81628fb3 0xb842bb85cb0b49)) (q (w 0x79c0fb47dd82ca 0xc5c18d87c48fbf 0xc6e1248502862f 0xd6e1ad849106c1) (w 0xd8608f82750535 0x15e60b2854f0af1 0x1da23e2c4e102dd 0x1af23f0c3c90f5a))))) (q (q (q (q (w 0x5ba3f1c6530152 0x17dc2d847e582ee 0x1fa63db83cc8fcf 0x13422d9c5d70b65) (w 0x10fc0b747eb8a5e 0x1fbe09286d88fdb 0x5ba3f8c1170ce9 0x9c413687f382fa)) (q (w 0x1fde30c85de8feb 0x5923fcc4db0a1d 0x1f5c30b45778aee 0x1f5e0a681608c2f) (w 0x5823fdc1d30535 0x19b400847fd8376 0x1bc43c686728cdb 0x1bb43c686708fff))) (q (q (w 0x494127829c9003 0x20161c884f49007 0xf62403c10f0791 0xbfe1a182fd05fe) (w 0x20260cd81930529 0x202e05380a10021 0x203636a85350e51 0xefa407c3050885)) (q (w 0x3e4192881186f6 0x180c2dd48138202 0xd9440bc61d102b 0x166630185989033) (w 0x151a40dc2dd0ba2 0xac41ec481d8c02 0x110a410c42d103f 0x208e1ec83dd0306)))) (q (q (q (w 0x110c0be818302c5 0x3c606b80f0904b 0x5ba413c4e7095d 0x168a120c24104a6) (w 0x20761708003103a 0x13d23bcc7790785 0x13d2414c5510c16 0x20b61e6882b8eee)) (q (w 0x12ec417c3ab06c9 0x208641084f09063 0x18342cb483386b2 0x20de16b88358b5a) (w 0x5ba21ec43d07b5 0x143a12bc24304ae 0xec41e588398f5a 0x86413d483b84c6))) (q (q (w 0x153213dc10101f6 0x11fc407454d8a9e 0xf6c0b183dd02fa 0xf40a8447f8272) (w 0x18843e083c28a9f 0x20f63b983b1101f 0x142a40fc81f06b1 0x18741e184f108da)) (q (w 0x155c2a985cd0c12 0x20fe1b285b70b76 0x15fc420c5d70b7d 0x211626183649087) (w 0x163e2a2858f056d 0x1d9a052c0a50fbd 0x18741e384f50502 0x155c2a985cd0c12)))))) (q (q (q (q (q (w 0x12ec1b285b70b76 0xe3425884d50696 0x211e26a84f08503 0x12d41c7809b06b9) (w 0x212e26384d09093 0x135427a484d87e6 0x1dde3bb83cc909f 0x13c2428c7bf078d)) (q (w 0xd742d785530c1e 0x214e03e862e8aa7 0xf1a422c34b1089 0x1eac1e348559056) (w 0x216610586d490af 0x167242dc4e502dd 0x92c3ce459d8bae 0x217608d829d0536))) (q (q (w 0xf3242fc3410795 0x183a430c5cf065e 0x13c41ad88638f86 0xf6c1ee842d0562) (w 0x12641ae48658962 0x151c001486789ea 0x1e8c41745478a92 0x15261a584bb06ba)) (q (w 0x13c2417c5790bdd 0x17a421942fb85f6 0x167e170859f0a8a 0x1602434c21b095d) (w 0x79c008486b8aaa 0x21be0fb876510db 0xb72438c14b02dd 0x15f2439c33b0812)))) (q (q (q (w 0x4fc43645558aaa 0xae22bec1fd03ee 0xf6c1ee8019060a 0x3c243ac13908fe) (w 0x13ec0b780110446 0x60c09d8309061a 0xf641ee8823085a 0x15cc0b240f189d2)) (q (w 0x21de2d182e08ae7 0x5ba43cc23902dd 0x21bc43dc251047e 0x7dc09b886c90df) (w 0x126427a486d83fa 0x16b4305835910fb 0x17dc2fa487f8aa2 0x11e4440c5d30beb))) (q (q (w 0x66c2964883879a 0xf6a442c1510956 0x5fc0fb44418882 0x222629c84d0910f) (w 0x166a445c53b09a1 0x23c0f4488d8bee 0xcec1a08632911f 0x224e21f83da9123)) (q (w 0x54244ac38b06b1 0x150c001489790ea 0x21d435845458a8a 0x197c1c7835c9133) (w 0x15ee24a857a9137 0x150e001858f0a85 0xa022c7c38f078d 0x10ac42d42818756))))) (q (q (q (q (w 0xd64249882090b7 0x16dc2d6860b06ca 0x17342e785570aa2 0xd2c1c684b1078e) (w 0x16b430588328aa3 0x21bc0a845578962 0x10b424c881e9043 0x16b425884fb09ea)) (q (w 0x48414a481f8c16 0xeac42b883090df 0x227626f852490af 0x1cca44fc34b1061) (w 0x90443648a18676 0x4fc00848a38296 0x1e2e134878a914b 0xf2a450c8a10e19))) (q (q (w 0x22a61b388a78f56 0xeac35948ab8756 0x9dc29648ad8d4a 0x22c61588822915f) (w 0x104024810510a5 0x16542e688730796 0xeac19d85b70c32 0x214e36986e1113e)) (q (w 0x197c0a882471011 0xf2c1c7810510ea 0x16dc30c85cd0786 0x1e9c37183ab113e) (w 0x22ce38c833b0e4e 0x1a64057814b04f5 0x1ad40a1820f0412 0x22de0488354916b)))) (q (q (q (w 0x199c287849b1169 0xf2c082810d0506 0x175c2e6861d0afe 0x16ec2df86190c06) (w 0xeac25d889f0b6e 0x1b2435a86cd0676 0x1afc29c853b0a5e 0xaec35d86bd0d96)) (q (w 0xb2c194832509a2 0xf41f984c70556 0x22d610786648937 0x22e6082810d1026) (w 0x1abc45dc33b1151 0x22f610780b50d42 0xeac15d8813116a 0xe3c32348bf9172))) (q (q (w 0x19941a5811710ae 0x22fc10788bd0d46 0x22e61d582bb1172 0xe041e382830411) (w 0x7dc00d81dd01e6 0x2e406e825503fa 0x2bc0a180ff0f1a 0x22d408688bc917f)) (q (w 0x175c2e6857f117e 0xd9c2db85bf0c32 0x12ec45c80af0182 0xc9417682bb0756) (w 0x5440cd816b0652 0xf415587850596 0x22e610786b2916b 0x214c34d48b5916a))))))) (q (q (q (q (q (q (w 0xaec45a86d50f4e 0x14ec29c8329063e 0xb2c0a881930a5e 0x1b5a429c03d0556) (w 0x22f635288b5841e 0x134429d88a310a6 0xfcc26382cb05de 0xaac01e849b0f0a)) (q (w 0xfd4107889890a7 0xaac16582ef09a2 0x131c429849b007a 0x14fc3ad489987e6) (w 0xaec44c86e31166 0xb2c17784d107ea 0x1cd424d803d0556 0x126e1f984c710a6))) (q (q (w 0x214e25a838f0a91 0x1da44cc38f0cbd 0xd5425748a380a6 0x214e04d88529167) (w 0x1f22b7c6190add 0x82c24d48bf80ae 0x230e05a86689183 0x5bc10e80d71165)) (q (w 0x12842698505087e 0x168c30085db07a2 0x95c40580ef05c2 0xe041c1838b020a) (w 0x21241e183cb0c96 0x175c2d585cd0bfe 0x227c2db85bf0c32 0xcec0ef84b50696)))) (q (q (q (w 0x1b541d584bb0296 0x1a0c36786dd0dc2 0x14ec36b869b0da6 0x230410684d10a72) (w 0xfcc15d84c707c6 0xbb4177849b07ea 0xf415582cb0622 0x168e10587a68a0b)) (q (w 0x131c28284d10936 0x614221450587e6 0x8c00e83db01e6 0x414411880b0572) (w 0x173442483cb0cbe 0xe6c2db86190b56 0xeac1a5889f0676 0x1cd438c82e305da))) (q (q (w 0x14fc3ad87270596 0xe6e3aa82ab0576 0xe6c459c20b0dc5 0x1fa4424439b807a) (w 0x168a3f4c34b071e 0x126c1fa83f30736 0xfcc26384d10a0a 0x1b9429f875c8737)) (q (w 0x141602082dc8937 0x12cc115810d10a9 0x8cc08488549183 0x22dc25748c58966) (w 0x3ec10c888f09ce 0x1b5a45bc2ab1026 0xca445b811f0416 0xaac39882cb05da))))) (q (q (q (q (w 0x231e0f584e9007a 0x131c1d183ab0ce6 0xb2a464c39b07ea 0x19cc46388cb864a) (w 0x20ba463c03d0556 0x6442508455025a 0x11b411381ed062a 0x142c3b3841d02ea)) (q (w 0x17fc27884f50786 0x175c30485cd0c3a 0x16ec2df86190c06 0xd2c44f85490b6e) (w 0xe3426a84b30976 0xf8c46488c7044f 0xe6c1fa82bb098e 0x22dc08f8858862b))) (q (q (w 0x19c416582ed0652 0x7ac01e82ab0e46 0x216615582ca905f 0x20bc463c325007a) (w 0xe6c27483f5098e 0x7a44134315862a 0x3fc32980d3104f 0xbb4194839106aa)) (q (w 0x1c2c19d82cb0786 0x97429f811f0e4a 0x18743e487670daa 0x16ec30c86030b9a) (w 0x12f41d583670b6e 0xaec33880b90e3a 0x7ac274803d0556 0x12ba2ddc0af09aa)))) (q (q (q (w 0x21a2417c21f043a 0x209c41780ff042e 0x89a10bc0b906aa 0x85c33942278756) (w 0xb2c1768329044e 0x131c1f185bb0182 0xfd401e82ab0576 0xc540f5839b09d2)) (q (w 0x89c17782ca844f 0x89e01e82ab118e 0xe3429f88a11079 0x82405a871d0dae) (w 0x188c105858d0b02 0x77c25e876904d2 0x89c1d8839b0286 0x10c411884f2844f))) (q (q (w 0xaac10b88b68463 0xc563d583c2842f 0x85a279c3ad0f22 0xcec279867d023e) (w 0x82c372853f0eba 0x1d640f584e90576 0x85e39b8729071a 0x23041e384930f7d)) (q (w 0x85a2c0c3ad021a 0xb2c17683250652 0xaac26382270e36 0x85e1cd83f5007a) (w 0x1b84369833b09e5 0x14cc15d834b0b02 0xe6c1c682170a6a 0xf3419d870c844f)))))) (q (q (q (q (q (w 0x207c30685cf0b03 0x1ccc36b822b021a 0x14cc1fa83f3044e 0xe6c1c682170a6a) (w 0x16061c68580844f 0xae42ddc05b1145 0xb8c18f83291046 0x44c32a86370596)) (q (w 0x173c2c081050222 0x1b5c115881f0c1a 0xf415587310e66 0x22ba2c0c38d09d2) (w 0x15400847bf89ca 0x209e06480d1103f 0x3ea037c19d00dd 0x443c6886981a2))) (q (q (w 0xc9418f83290b76 0xac407848a38556 0x202c30985ad06b2 0x173c32585d70c1a) (w 0x12cc1e687e90baa 0x3c636f834b071a 0x3c42d6c33b0da5 0xf4155819b02a2)) (q (w 0x1b841cd83f507e6 0x173c2d683cc81e3 0x14b426985570c1a 0xfd41f984c701e2) (w 0xd2c1cd838d07ee 0x83434d40f18dc2 0xdaa45bc14b115f 0x155c30684c30b72)))) (q (q (q (w 0x14b408084d3015e 0x210c1b548c18696 0x209a421c4c30412 0x244257480b9016) (w 0x3ec447880b01ba 0x5440ef8843015e 0x22dc460825d0a32 0x41416582ed0652)) (q (w 0xaec0a187bf01e2 0x7ac1fb803d0556 0xe6c2c0834b071a 0x19a426383f307ea) (w 0x14cc29a820b044e 0xf415588cb042e 0x85c29a86d481e3 0xca416540f181e2))) (q (q (w 0x3c210bc03d0556 0x47403e40f18416 0x14b42698556844f 0x15442e783a30c1a) (w 0xe341a08113079a 0x2d445445198696 0x52c10786988aaf 0x228c165458181e2)) (q (w 0x199c324862d104f 0x41408681110226 0x209a451c03d0556 0x372413c03d0556) (w 0x22a608080ff0172 0xbb419283290f7e 0xf415588270596 0x14643164827823a))))) (q (q (q (q (w 0x199c14086cd104e 0x1af44518551075a 0x202a28cc6bf0576 0x2bc32487d3022e) (w 0x16dc143836b045e 0x17342eb86190b12 0x6e41a083cd0baa 0x58c0c080748b13)) (q (w 0x18b408e81c700ae 0x54410b84c30b12 0x14643df825d02de 0x15441d183ad0cce) (w 0x14cc36485811146 0xaac15d82810d9a 0x1b1c1fb83f5007a 0x1af41a5839b071a))) (q (q (w 0x3c435f84c707e6 0xeac25d883e8303 0x14fc36686c909aa 0xd2c0c086b50a6a) (w 0x1afc35e838d0962 0x3c6078839b0576 0x13a42d588b106b1 0x60623484b1071a)) (q (w 0x60430c85b71089 0x21b40a841818696 0xf4155819b0516 0x91c4048820842f) (w 0x2e41aa882f01ba 0x47c10b80ff0202 0xeac1d6867d042f 0xaec23485410302)))) (q (q (q (w 0xb8c177878509d2 0xb2c194832505da 0x20ca0c0c03d0556 0x16dc30c86090b56) (w 0x60424d84d51062 0x12c41c682bb0696 0x20f410b86728303 0x85e155803d0f0a)) (q (w 0x85a24dc24510f1 0x1cdc36b853f1142 0xbb417783f50302 0x3c41658329064a) (w 0xf415584c707e6 0x7e20c0c39b071a 0x404255878d027e 0x9640cd81170a5a))) (q (q (w 0x85e3df84e902de 0x7e40b181e7103d 0x59c0bf817902a2 0x7da10bc785042e) (w 0x19a410b886d110a 0x1b84369833b09e6 0x60429985350dae 0xe6c1fb82bb071a)) (q (w 0xca419282ef0f0a 0x131c1f980f10596 0x19c20c0c03d0556 0x41408f88ab016a) (w 0xaec43681511012 0x85e155803d0f0a 0xe4441e88a90ce1 0x8e4149828b0ca6)))))))) (q (q (q (q (q (q (q (w 0x1c9419d8217048e 0x203436a870b0a7e 0xbb41cd81810e3a 0x3c41658329064a) (w 0x1a8a0c0c03d0556 0x225a10bc14b041e 0xe6c274821707ea 0xf415582cb05de)) (q (w 0x85e0c083f301e2 0xd2c279c20f0d49 0xac430185af06b2 0x10b427d83dd0c1e) (w 0x7cc29685410906 0x88c13e84e90956 0x22940fc41f38962 0x1e4433e44838f0a))) (q (q (w 0x1dcc33945198502 0x16e430d85190e6e 0x244046860d0206 0x139c27d84af0c16) (w 0x208c1ec8533085a 0x7cc24180070572 0x5ac0c9819b0296 0xca417683f50576)) (q (w 0x85c258838d0446 0xc9418f81810afa 0x1e1416582ef05c6 0xfcc1fb84e901e2) (w 0xe6c26382ab007a 0x6060ea88be811b 0xb2c177808d112d 0xfcc01e82ab01e2)))) (q (q (q (w 0x21341cd84e907ea 0x23610586cc807b 0x1b02078c03d0e85 0xfcc155820b10ea) (w 0x1b64297873d07ea 0x2134078803d0a6a 0x7cc10786a683e7 0x3c401e85350db2)) (q (w 0x98c28740f1909a 0x218c27a41f3876e 0x26c1ca8783042f 0x210a165c4b30466) (w 0x145218fc269016a 0xfa2192c3e9092e 0xe6e1b58329893a 0xa6c14c81bf0935))) (q (q (w 0xfd61ca878287e7 0xfde28083d503e9 0x140414c843f04dd 0x9ba241c4df0492) (w 0x146614c829d0396 0x1404255817703e9 0xcfc16e455182fa 0xe5410b835c8afb)) (q (w 0x160625884d5042f 0xd722c4c4470a15 0x185c23b45af872a 0x182e09e816e8bab) (w 0xff230bc6030c39 0x1e16263840b07a6 0xa640cc817903b1 0x20d416f478d8536))))) (q (q (q (q (w 0x56c2b785b68f7f 0x1dac3d1835c82b7 0x9243aa849a8adf 0x202620584d08b6f) (w 0x202e11d824b02dd 0xfbc40fc7b306d5 0x202626388089043 0x1f72413c32708c9)) (q (w 0xfb2229c45108a6 0x1dc416d4833893a 0x99c1d987dc907f 0xc4c17c843104ca) (w 0x11dc239850d0a16 0x186430185f10c3a 0x5141f785df0bc6 0xbe622384b909aa))) (q (q (w 0xafc3c187a306d5 0x1da22efc34b097e 0x70414d47a3876e 0x175c2f383ec909b) (w 0xdac42185bf093e 0x218c27c449f897e 0x16fe30b85e289f3 0xa6414e81cd0f39)) (q (w 0x17962fb85e48c2f 0x7f22bdc57b03e1 0x64c14d48438152 0x91424d879d10c7) (w 0xa740e5879c90db 0x1940d348758532 0x126c436879d037e 0xa720d3c875048a)))) (q (q (q (w 0x9cc137849b0396 0x34c110486d87e6 0x221640b876a90f3 0x140244bc44507f1) (w 0x86e10d88a1886e 0x228e39284470e41 0x229639982bf0e2d 0x1f92455c13d03f9)) (q (w 0x22143d147e5832a 0x221626180b5076e 0x1f92458c03107f9 0xa740fb81fd03ca) (w 0x22fe0348100916f 0xb7a460c4ad03e9 0x12b40fc48c7867e 0x232e0cc85249193))) (q (q (w 0xf7a2a6c54d0005 0x1f9c1ac48cd82fa 0xafc24f459b8b36 0x1cdc38d834b0fcf) (w 0x2d433c48cf8e52 0x221e44381f891a3 0x2f600380050179 0xda22c5c58d0b15)) (q (w 0xedc0f988d3902e 0x20820f9c4bb09aa 0x235625d8447057e 0x178a46bc41509a1) (w 0x66442d45e38c06 0x93411e816e8c07 0x225e15d889691b3 0x236e25a809b0b5d)))))) (q (q (q (q (q (w 0x96e0b3816b04b5 0x237646c81991139 0x15f22b7c34b0add 0x6dc37048df8092) (w 0x15ae2c6856a91c3 0x14ac293845910b5 0x1c64117865091c7 0x1ec63d888e291cb)) (q (w 0xa72471c0b50cf5 0x1402473c245039a 0x7dc45b84ab084a 0x14aa45bc2490532) (w 0x19da294c5290946 0xcb43be452b816a 0x1be01a806e8efb 0x119a273c42b09cd))) (q (q (w 0x109c2314467884e 0xab6156835488c7 0x119215cc2a90571 0x10942214355884e) (w 0x119610e888e8887 0xdb2413c427104d 0x107421a436d8152 0x10ce20e8432886b)) (q (w 0xb2215bc2a1056d 0x107c22a42c98546 0xf4621083d088ab 0x1d822ddc1230b75) (w 0x12e43bf4761897e 0x1d8e25f8762911f 0x16ba3e4c4bd0f91 0x94c2a845af8962)))) (q (q (q (w 0x209621288248aa3 0xc5a43ac12110e9 0xe444624317876a 0x208625f8820918b) (w 0xc922a9c4b10aa5 0xa4446e43258972 0x235620188d491bb 0x69a229c41f08a5)) (q (w 0x101417c41a78242 0xe2a5800285f3 0x212015c5590055 0x15c40b240858ac2) (w 0x5962ba81648a97 0xb822acc5a105c1 0x169c17045618b4a 0xc762d4831c85c3))) (q (q (w 0xdd22b8c5c306e9 0x17141ba45758b8e 0x16862ed83d086eb 0x12821e8c5dd07a1) (w 0x17fc25045a58bfa 0xc7630c831c8943 0x16922b8c60d0ae1 0x17dc01545a58c1a)) (q (w 0x15d62eb85748057 0x2122afc58d0abd 0x18142a540858b1a 0x156630385588a97) (w 0x15922adc6010ab5 0x18042d045658c02 0x5962f681648b1b 0xa2b4c5cb0ad1))))) (q (q (q (q (w 0x172c2b040038b96 0x15762c3855c8ac3 0x15b22b3c5870acd 0xbac008456d8b0e) (w 0xaa6154801085d7 0x422c3c6850021 0xa7c00845a18dfa 0xaae1558010853f)) (q (w 0x42157c2af0021 0xbc400842e585ca 0x169e34f801085e3 0x422d4c6e90021) (w 0x1b4400845c38dda 0x171e38280108b8b 0x422e5c7090021 0x1bc400845d78e02))) (q (q (w 0x177637c80108bb7 0x422f6c6f50021 0x193c00845f78d72 0x3e00782f48023) (w 0xbd2004c00905e9 0x4b41e8400d801a 0xf46096858c85eb 0x20ea18bc4bb062d)) (q (w 0xa2446e458d821a 0x11fe20c847e8513 0x962241c5310905 0x7e41ed81e50872) (w 0x105c09c88c903fa 0x221c12c81f68bfb 0x7e2272c4ab09ca 0x1b0a2ffc13903ce)))) (q (q (q (w 0x1b0a300c6bb057e 0x1922302c6c9088e 0x180a303c22b045e 0xa64293852902f2) (w 0x1836139829a8c07 0xf22144c8d90512 0x68403a46198702 0x7c0fa464f832a)) (q (w 0xd3c1a6881c803f 0x1a7e19d82de8d0b 0x141c281817d0f89 0x1ae626f85268a0f) (w 0x72e0e581bf02dd 0x1fe2368c2690ce1 0x79443c46e9874e 0x11141d185228ddb))) (q (q (w 0x15842f584348de3 0x1bd63d683c68bd7 0x1ba61c183a70dd2 0x1ed43c3876f06b9) (w 0x1be61e385cf0b9a 0xfb237ec30700bd 0xec42894701828a 0xc24281470584d2)) (q (w 0x3400785c48e13 0x342e5476f8012 0x11c23e2c7590012 0x111c1f447f9885a) (w 0x8de2c18236903b 0x84413581650b09 0x9ae21184f082cb 0x8a42c1c4d909e9))))))) (q (q (q (q (q (q (w 0xa9415083588b0b 0x62c0c685129077 0x21e629887c6831b 0x221e213819f0481) (w 0x160a135c41d04d5 0x107c2854225844a 0x1b7c3b745838846 0x237626e850c8edf)) (q (w 0x94e129843b0f8d 0x3c004800d0bb5 0x206c1e6443b8e62 0x23a61a683589037) (w 0x144628984930a21 0x1402289c2670aed 0x1bd43b348eb89c2 0x23b626a88548deb))) (q (q (w 0x115c29184a907f5 0xfe2477c40f0a66 0x115c01e85230952 0x23be299840f11de) (w 0x23c61d783a70ac1 0x1f163ac800f0f89 0x126a479c52f0f8d 0x21d40d383f30346)) (q (w 0x7040b741a78242 0x148c3ac41cd839a 0x9ba47ac4270856 0x12ac0fc425384a6) (w 0x19c40d3863491ef 0x75c14e48f98e46 0x3c00685d691f7 0x67c0a848fd8ea2)))) (q (q (q (w 0x238247fc3fd07f2 0x1edc1ae41b38366 0x7da480c3c711c3 0x68c231401f803e) (w 0x1c2638488f288c7 0x240e1e387ad0a15 0x1492482c4d50a15 0x70c42d816f04ee)) (q (w 0x1b9a0e1c487039e 0x73e15182a105ae 0x5603e801500f5 0xfea483c14302c1) (w 0x1424078c3f901e2 0xcec1e14909898a 0x12542e684150d5e 0xb9c1cf490b8ed6))) (q (q (w 0xeb4332439f8742 0x163e088858e8743 0x243622384d50f25 0x5ba487c20b0d35) (w 0x6542a881d90436 0x86e3568249053a 0x22c2488c6210a21 0x80c1f648b1805e)) (q (w 0xd941b3849d0407 0xda2489c4950fee 0x21e248ac3c70f56 0x116446c829708fa) (w 0x13544624879913a 0x20a430d489d8762 0x8cc3b384d51053 0xe8435248c58722))))) (q (q (q (q (w 0x245e02685a68743 0x12543c3820106d1 0x7bc1ae42018986 0x80430485ab09ea) (w 0xd2c25a838d09aa 0xa643fa85009233 0xf0a3fac85d049e 0x245248dc62b067a)) (q (w 0x247635288ad0696 0xf3248fc4470a21 0xa62440c4771102 0xe82490c8e704de) (w 0x213c35843a18172 0x1f7a491c2230492 0x1bc41f447df8146 0xf72378c2bf0ec2))) (q (q (w 0x1ddc27d49259192 0x10b442386b28eef 0xf4c26883d90a6a 0x1d8415886a90816) (w 0x1ed43ba849506b2 0xe341e185cf0b9a 0x1d82423c34b0962 0x180c1b048339066)) (q (w 0x47c13a84c50a6a 0x1a9c35283ad0cca 0x4f41ed46038746 0x180c45649278872) (w 0x17c03d46038d4e 0x3741718321000e 0x40407c837b077e 0x1ee0df879d00ca)))) (q (q (q (w 0x12c410086091245 0x180c35286a30696 0x1a9c12386470722 0x6fe12486b109aa) (w 0xfcc315833d108d 0x131429a86a50d46 0x6fc359826f0d5a 0x1ab412482450d62)) (q (w 0x6fe30186a10d4e 0x61405a890b0911 0xa6c1b0826f0cca 0xcec31586af03ae) (w 0x130c356832f067a 0x1314423838d0a6a 0x248c14486b09247 0xa2635684c50a6a))) (q (q (w 0x1ec315833d100d 0x2bc05a85cf0cca 0x26c424856f0f6a 0x8f41278647071e) (w 0x2464358824d11b2 0xd2c25a82890d66 0x1a6435286a30986 0x1a8435386ad037e)) (q (w 0x26c2b7407b8c06 0x2d425a81bf871e 0x180c35386a50d46 0x47c33281250c8e) (w 0x248e05a876a8513 0x1a92494c6a50d46 0x1254494492b8986 0x1ac41c883c50b9a)))))) (q (q (q (q (q (w 0xcf414486990492 0x47c323862b0cca 0x1ec0828125024e 0x24ac30186a10d4e) (w 0x1a9442386a280f7 0x9d414c4929898a 0x242c05a8665023e 0x131435286a309a2)) (q (w 0x1aba485c92b0a6a 0x3140fe492d886e 0x137c280848307aa 0x242c353492f8a62) (w 0x242e03d86030d42 0x19942e681a71235 0x1ab426a88850402 0x1acc30186a10d4e))) (q (q (w 0x1a94351834b1216 0x1abc09388fa9237 0x23ee19e833b0c56 0x2d432381091239) (w 0x21d445b86650152 0x247635286ad024e 0x1daa10dc21b0531 0x19942e680b5092a)) (q (w 0x86c082811f078a 0x1a8c48d86b1123a 0x242c49586030d4a 0x1a9c350807b11f6) (w 0x1abc19d88468437 0x14fc26586a50d46 0x242e29d86b1108f 0x180c35086a70436)))) (q (q (q (w 0x242e48586a08437 0x12ac1c7836d0c8d 0x246e1c085030d46 0x246c358838d0d45) (w 0x180c353821b1216 0x23ec494421b80f6 0x1a9c48c88470d66 0x1a9403d86030d42)) (q (w 0x211e10d86990d46 0x1acc269880f0a1d 0x5bc0be88f30a02 0x1ab429d85070702) (w 0x246e2e683c29217 0x199405a831506d1 0x141c1c0890b04da 0xa6414e825d032a))) (q (q (w 0x211c358853b11f6 0xa2435286a30696 0x24ac03d821b0d32 0x1a8435386ad0c06) (w 0x1d8420586a880f7 0x12ec287861d102a 0x134c26f84d10d66 0x1aa210dc34b0946)) (q (w 0x173424a87611012 0xcec496426d8696 0x103c26842898786 0xa22423c4c70c07) (w 0x1404281838104da 0x86c13086b284db 0x1a94351826d09be 0x1ec34d86a10d4e))))) (q (q (q (q (w 0x9b61ea85008437 0x199413b82790fd9 0x137c26288f30a4e 0x1ab435288ad075a) (w 0x86e353821b0746 0x18aa144c1110fd1 0x41408980c900a6 0xfe401e83fa8fd3)) (q (w 0x1fa448b80c88fdb 0x44c323862b0152 0x1aa23f4c1050222 0x1d844228511112e) (w 0xf2c2e684950f0e 0xd2c25681e70fd2 0x1234100489784c2 0xe3c1e586f90b9a))) (q (q (w 0x2a405186470fd2 0x1a9c44b81f70126 0x1a64130834b0d42 0x80603d869b0416) (w 0x111422383fb0d51 0x188410485110286 0x21040ee84ad10d6 0x2fc1b481f70b82)) (q (w 0x98434c8201015e 0xd2c03d869b0416 0x1a9c350833b0976 0x111c420891083bb) (w 0x77435742018ec2 0x1a9435186b3115a 0x14bc26784cb0a72 0x243a0eec6a70436)))) (q (q (q (w 0x80c1b5421b80f6 0x1aa425f82bf0806 0x173424a87f707a6 0x191c1c78111079a) (w 0xf3c10d869904aa 0xcec03d869b03ba 0x149a101c6a70d42 0x14bc332889784f2)) (q (w 0x22b41d684df098a 0xaec44f48f38746 0x117c0cf83fd0d66 0x1aa4263840b0fda) (w 0x173424a88f30ec2 0x44434c83cd0482 0x23ee356838f1092 0x954485c20b0d31))) (q (q (w 0x77447d890f8c8e 0x1a8419d807b0d36 0x80e3da82030d4e 0x7741e1838f121d) (w 0x1a8419d82030b9e 0x80e353807b0d36 0x95c34c82890c8d 0xcec10188f30482)) (q (w 0x1a6c35086a70d5a 0x215a101c1dd00f6 0x131435486b3057e 0x44420a84d1098e) (w 0x1a6412a8647071e 0x80c35785390436 0x1ec34d86a10d4e 0x1a8a0eec6a303ba))))))))) (q (q (q (q (q (q (q (q (w 0x77635281dd0696 0xa02101c49506d1 0x1aa43598289857e 0xb82479c4c7098a) (w 0x27c26b83310ace 0x13d415982b50786 0x21fc2e6807f06ba 0x4443f487b50eea)) (q (w 0x21442dc8495050a 0x1a6c355869d0ec2 0xe341a584b100f6 0x77435886a70d46) (w 0x1a9435082bf097e 0x9e443d456783d6 0x79c06881f701fa 0x1fa432380a311f7))) (q (q (w 0x1fa635681050222 0x169c296801711ed 0x9e40808069034a 0x7f40f2860a921f) (w 0x23ec487887b03ee 0x1ab405481170192 0x21dc05b85468c17 0xacc15a836b012a)) (q (w 0x1ed443f84950b5e 0xd2c25885cf0b9a 0x235a04ac2bf097e 0xcec35788fb8a66) (w 0x191c1178095079a 0xe9433287e90c16 0x159c1d183ad0752 0xe34355869d0cfe)))) (q (q (q (w 0xafc14086b311e6 0x1a6c35386a50d42 0x1a8c0ee86b100f6 0x15740a3804a812b) (w 0x44c14182e1093e 0xf3416e83a9074a 0x1abc19d84030786 0xd6415982b511f6)) (q (w 0x12543da888d0b9a 0x2bc1b585b90b7a 0x12c4355869d012a 0x12fc479838d0696) (w 0x1a8415f82810d66 0x1ec34d86a70d4a 0x25635181dd0d62 0xf0c24b82d107d9))) (q (q (w 0x21fc2f285cd09ea 0x16e42de84950eea 0xe341a584b10ec2 0x242a2aec2bf097e) (w 0x1ec34d86a9012a 0x102c1e983d8812b 0x182e158842d0acf 0x12c43ba887f09f6)) (q (w 0x1940c980749217 0xaec3c2415182a2 0xdac2d3805b02a2 0x2bc06183a10176) (w 0x44c3f486470c56 0x173c1e681050222 0x19941c6834b0b72 0x23bc357833b075a))))) (q (q (q (q (w 0x23cc1d18095115a 0x77435886a50d46 0x24ac350807b0d36 0x16e353821b0d32) (w 0x79409e818902dd 0x24c0fb81fd0fba 0x894111822d0566 0x1dd4485835906ba)) (q (w 0x86c34c805b0f6a 0x19fc35683a9074a 0x1a6c35086ab0d3a 0x1a941a584b100f6) (w 0x1ac435386a3071a 0x1aca02dc09503ba 0x1d9c3f6816f08be 0x794495840b027a))) (q (q (w 0x7dc0fe8787095a 0x191c1e380a90b9a 0x88c13f822f050a 0x1a8c479838d0d5a) (w 0x1a6c0ee86b10d4a 0x25435386a100f6 0x12ec3b3415180b6 0x134429986b30437)) (q (w 0xcec14186af082a 0x173c30d83c3078e 0x23cc1c681511216 0x77435886a50d46) (w 0x1a9c350807b0d36 0x70a0a8c05b012a 0x86c35984570a66 0x18ac3578665082a)))) (q (q (q (w 0xcf419d810d0506 0x186c1e183c7065e 0x1a64115890b0b9e 0x23cc04a805b02a2) (w 0x1ac435286a3071a 0x1a8403d869b03ba 0x1daa02dc6ad0d4e 0x14e446b407b897e)) (q (w 0x173424c8202812b 0x54625d83cb0b1a 0x77611d81cb10b9 0x1fb2101c839078d) (w 0x8b6263840b07a6 0x113415e83170639 0xfa213fc787092a 0x12e42c442838f66))) (q (q (w 0x10dc3cd8094862f 0x7760ee8874863b 0xa6429481991015 0xe8642e811b04ea) (w 0x115e09081cb0529 0xe6a2c4c5350a4d 0xb721cdc4950fee 0xdcc1ae458d8b2a)) (q (w 0x8643f2437186e2 0x12ba1b9c29d0532 0x14d4268462b87a6 0xe34258883a8c8f) (w 0x1bdc380869c8ccb 0xcec37f840f0836 0xa84151840105ae 0x1aae2f2888d054e)))))) (q (q (q (q (q (w 0x1b9c26185bd09a2 0x1c1c44b866a8f37 0x1e6c1b58831016a 0x140c0c2821502de) (w 0xa9437d82a309fe 0x130c1bc837b06fe 0x1bac2d8866486f7 0x1b9c3cdc4d10d56)) (q (w 0x1bbc1bd87030986 0xf3419d86e686f7 0x1b3c37f864d0222 0x19ac29a853301aa) (w 0xdac41880b50e0e 0x16ac3da84950b9e 0xa941518665071a 0x111411647e98986))) (q (q (w 0x1bdc41dc5111073 0x225e42082010c42 0x1c1c41883ab04c2 0x14e429786cf0dfe) (w 0xdec3f487030a76 0xa9415186f30dce 0x1ada1bdc6eb0dde 0x227c37947e98416)) (q (w 0xeac2c748ad8546 0x12542e686f30b1f 0x22b606a864d115a 0x15ac07b810d0de5) (w 0x2d41db836f0b82 0xa9415188ad0cd6 0x1bac13084c30196 0x3de29d831a8197)))) (q (q (q (w 0x93c35b88530c99 0x1c0c29d850301ee 0x20c42dc87b50cca 0x32c36786eb0de6) (w 0x1bbc1bd84c50e0e 0xde41bf82a50546 0x3de22c85288197 0xa7a1bcc10b10bd)) (q (w 0x7dc0fe81e7027e 0xeb4084891486f7 0xa8c3c7437f816a 0x4fc0fd456b854a) (w 0x22b609c81fc8f1f 0x23ce10a824701b9 0x366092811f01b1 0x1932485c1d31005))) (q (q (w 0xa8c380490f81a2 0xdcc0fe4701854e 0x137c126850086e7 0x243c3354911887e) (w 0x82c00f86b6921f 0x245e36780dd042a 0x1e3e12a80ad0f1d 0x1bbc2d58495113d)) (q (w 0xa8415282a306b2 0x1b3c3c787e8923b 0xcec37f478f922e 0x223420a86e7039e) (w 0xa8415283590b62 0xa7a48bc401096a 0xdea3c7c0cb0f1e 0x87406e8255015a))))) (q (q (q (q (w 0xa7c065878f08ca 0x2b40748372843b 0x14ec25584650636 0x245c26840ad849e) (w 0x86406f87f50946 0x3a437986eb0532 0x93c29d86fb0702 0xa640ca850681d3)) (q (w 0x138406f811b10ba 0x14ec37d80e90a06 0x2b400f86b7049e 0xa7c06586fb049e) (w 0x36414c401f843a 0x7c06e82150432 0x7e065821d0a76 0x2b618480d70739))) (q (q (w 0xa6414e81950fe5 0x47c06d40d78df6 0xdaa06bc0d7024a 0x36615282a30986) (w 0x140c28080ad01ad 0x7dc3f440ad8a76 0x35e367808f010e 0x243a074c10501e5)) (q (w 0x35a079c10d0222 0x214c37540ad815a 0x1bcc15181f70d6e 0x193437784df0e0e) (w 0x1baa06bc087011e 0xdbc2dc85a5096a 0x19ac37780b5076e 0x1adc0ef80d701a2)))) (q (q (q (w 0x137c38384bd03ee 0xa9415180ad09a6 0x23e0478087054e 0x3240e581bb00b1) (w 0x36c3ce811f0536 0x14ec127824d11b2 0x322056c2150df6 0x215a06bc11d00ae)) (q (w 0x1a7210ec2a50546 0x1344107831b8832 0x87438384c50a5e 0x1bcc37580f3071e) (w 0x3ce36780d10c9a 0x3cc06d82550fd1 0x2b437786cf042a 0x23c0448087000e))) (q (q (w 0x191a003c0cb003e 0x101c380401f898a 0x1bec3d840898982 0x100c47d86fe811f) (w 0xab431540ad898a 0x11fc28b808708ca 0xf4c116879b0192 0xb6434e81050082)) (q (w 0x1bfc19d8409079a 0x1bec05686f711de 0x130c1c680cb0542 0x1ed42e785b1111a) (w 0x36405788450746 0xa8c44f8707098a 0x19942d584950dce 0x1bac00387030de6))))))) (q (q (q (q (q (q (w 0x11141f440878dde 0x23bc0e186f70197 0xcf437f86310a66 0x21c0e7832f0676) (w 0x19ac26286e70d56 0x227c2b583a30e0e 0x12543fb888d108a 0x130c33285ab0b62)) (q (w 0xa8c37986eb0dde 0x1c38182a70df6 0x87c10c8526800f 0x36e26a87c8810f) (w 0x3ce201884b0ded 0xa940ef84b30941 0x70e26a84bd054e 0xd5210ec4b50d6d))) (q (q (w 0xff41fc814f0656 0xdbe21b83da843f 0xdce21e82b907b9 0xdee36782611075) (w 0xab2326c0db0d9d 0x145c315837d86fa 0x2024263800b045a 0x1c0c29d837a8e03)) (q (w 0x20c442086210386 0x119438087070756 0x1bbc15282a303d6 0x1c0a0e1c0071012) (w 0xdee29c853f0c9a 0x10434e814d0f3d 0x193616b82d90812 0x18841bd86ff0676)))) (q (q (q (w 0x20c42de8841111a 0xa8415282a30756 0x1c0633286ea86f7 0x1e7e2dc878f8f6a) (w 0x1ec615282a306ca 0x193615082a30c99 0xcec326878f0b2d 0x14cc29786ff0e06)) (q (w 0x70c35b837b0e0e 0x1c40484cf0dde 0x149a0e1c6f30dce 0xdee262852308c6) (w 0x1f4043817b011d 0x1314031811d00ee 0x19ac38386310dfe 0xcf419d80410746))) (q (q (w 0x1d842b58831065e 0x167442082d705b6 0xa8c20380890bce 0x21e26182a1054a) (w 0x1bfc0ea8063044d 0xcbc19e833b0c62 0x1004268408f80a2 0x137c3cd870282f7)) (q (w 0xb5c2ca87f70de2 0x1c1c262808f02f6 0xa8c2b588310cd6 0x130c15382a1054a) (w 0x1bfc0ea8486811f 0xcf419d84450c62 0xa8c16b83e9065e 0xfc2113c2a70542))))) (q (q (q (q (w 0x13c2438445120e 0xcbc19e863103aa 0x100c37f82a70546 0x22342f286ab044e) (w 0xfc6261808f0b7a 0x2b438383ab0795 0x74c31886cf0226 0x2b620186ff03aa)) (q (w 0x86410582970d9d 0x4d40b786b7042a 0x5840b181490272 0xb6402080ad0df6) (w 0x1aac2e6822707e2 0x16f424a888d0bca 0x1b9c043869d011e 0x130c00382a10546))) (q (q (w 0x1bcc0e186f70dde 0x21e1d580da800f 0x14cc29f87070d9e 0x1c1c3818831102e) (w 0xa9415185330a72 0x14bc3808702811f 0x2b44188706815b 0x165c2ca87b5092a)) (q (w 0xa8c201833b05ae 0x23c37f82a1054a 0x1c0c29d86ce815b 0xc5c28884d504c2) (w 0x1b9a113c3ab088e 0x1bdc3798007015a 0x582003c6ef0386 0x77c2d240ad80a2)))) (q (q (q (w 0x5740cd829a8387 0xfc621b88ea85b3 0xf720c3c1870885 0xc8c294446387a6) (w 0xcfc23b45278642 0x131c315456b8372 0x1bdc201881c8c57 0xa8c26284c70e0e)) (q (w 0x16740e74631854e 0x102c37b80890bce 0x1bcc373833b0802 0x18c4268431b8636) (w 0x18c6261831b0fee 0x18c42ca80f3039d 0xc6c37986e70676 0x20e437b40f38dde))) (q (q (w 0x210431082270a16 0x130c15282a306ca 0x1c1c26a86f30756 0x3cc29d87030a6a) (w 0xd9444b86e6839f 0x9841d582a50546 0x73c36784c30de6 0x1bcc26187b0839f)) (q (w 0x73c383852f0e06 0x147c116422781e6 0x100c08286f701fa 0x22342e782d7079a) (w 0xe3433285b10f6a 0x1c0c00382a10546 0x3cc0e787070a5e 0x89c1d6866b0746)))))) (q (q (q (q (q (w 0x1bac37986e70676 0x1c0c3cf80d9015e 0x1bcc0e787070a5e 0x7f2003c6ef01e6) (w 0x10f415c84fd0042 0x144206cc3dd07b6 0x23c26840f38f5e 0x1bcc00386ff0dde)) (q (w 0x73e00386ff082a 0xf6c48e81390439 0x1a7418e84370702 0x179433280890e06) (w 0x20c42dc85bd0f6a 0x131c26687070dee 0x23c0e784a5098a 0xa9415186ef0dd6))) (q (q (w 0x1b9c00386ff0de6 0x12241918480800f 0x23e22d84808113 0x3be09280a901dd) (w 0x22220e7c0a30bfd 0x3c2e1421d881e 0x89e391800d0012 0xd52152c2770dd9)) (q (w 0x7940fa431b8332 0x6ec3e8440f8272 0x99413387dc887b 0xe3426a877a88b7) (w 0x8c0a046318962 0x199626a89028c9b 0x2742a6466b871a 0xe3443f469d812e)))) (q (q (q (w 0x86610c80dc8d57 0x1b9e3a8800911f9 0x22da10cc21901f5 0x8cc40246eb8a76) (w 0x17ec48d46ed89aa 0x12ec1d584b1071a 0x1a2c344833b0696 0x1354096812b0d0e)) (q (w 0x18a402b867e8de3 0x19fa0dac1b9036a 0x17fc2c346f78832 0x21522c3c05100aa) (w 0xd9a2ffc391045e 0x207c1f646fb8576 0x1c0619d881a8dff 0x12fc383c2bf07d9))) (q (q (w 0x1342391c12d0252 0xdbc349477b8832 0x179439184030272 0xeac15f88450b7a) (w 0x1a5c34786890d0e 0x134425284c5098e 0xdbe346868b0832 0x179c420889f0d11)) (q (w 0x1a1c20382bf0e46 0x131c34b868b0d1e 0x1a343c7c4d1098a 0xa623cdc36f0cfe) (w 0x15443ce479f823e 0x1a4408f829d0532 0x24bc34b47b18492 0x9243cd869104d2))))) (q (q (q (q (w 0x83c34187b10cc6 0x1a223cdc36f0cfe 0x8242bf88410ed6 0x198c05a83ad0f36) (w 0x130c10786830f62 0x19fc346812b0252 0x14bc1b7c68b06de 0x14441d5868a8aff)) (q (w 0xfac2f2879b8c3e 0x98429c8693088e 0x4b4094853b0d06 0x1e6e130879a8f63) (w 0x11dc0d481b50fb5 0x19fc20986870676 0x14ec341868d041e 0x17d41b785390d26))) (q (q (w 0x14ec341868d0f36 0x1a3c346883906de 0x1a342bf86970f62 0x14ec1b741b586de) (w 0xf4c09c80d88aff 0x1a1a06cc36f0802 0x1a4c06c868f0806 0xdbc107867f0a72)) (q (w 0x3662bf8683036a 0x1a5a0dac20f0d05 0xdbc06c84bd0a5e 0xdbe261868a81b3) (w 0x15fe20d853309a1 0x16923cdc3050571 0x4b409584b10696 0x179c2ce88728f63)))) (q (q (q (w 0x21b23e8c723057e 0x49c22386970a6a 0x5642f8862908ee 0x1c8c3e887f70092) (w 0x1a4c19d840b0d1e 0x1a343458691082a 0x1bdc0da86870802 0x13541d5831682b3)) (q (w 0x131426386970d1e 0x24c15889248def 0x11fa3e8c35d06b2 0x44c1e9862900ae) (w 0xcec39183cd0d1e 0x1a5c29a86830d0e 0x173c37b84d509a2 0x1ed43fb87870bf6))) (q (q (w 0xe341a587d10b56 0x4b4348812b0962 0x1a540ac868b06de 0x18a609c868d01b2) (w 0x142c18b88390d1d 0x18a631486888e47 0x1a5c26a87b10d11 0x83c341878f0a6a)) (q (w 0xdbc06c86950c36 0x19fc0ac868d0d16 0xeac285478f8c52 0x191c0da47d189aa) (w 0xdbc3e881b58d2e 0x1bdc314867f02b2 0x1a54345868d0f1e 0x111c0da47db81b2)))))))) (q (q (q (q (q (q (q (w 0x1bdc314867f02b2 0x1a54345868d0f1e 0x1a3a0dac7db01b2 0x1f6c22281b5045a) (w 0x1bc434a41b58d1a 0x161a314c68d01b2 0x13441e9847f018e 0x1024201867f0d1e)) (q (w 0x13140da80d90d22 0x1a1c0ac86290d2e 0x1ec42dc8844836b 0x13541d582bf0d12) (w 0x131426386970d1e 0x36434a853f09a2 0x6d4349815906de 0x161e345868d0d0e))) (q (q (w 0x131c34b82890d1d 0x186c3e44289898a 0x1a5c26a83ab0f62 0xdbc14484d10a66) (w 0x6d434981590d16 0x1a342c386830d0e 0x36634480d90d2a 0x20920acc38d0f05)) (q (w 0x6d61ed83dd060a 0x2132144c239081d 0x2484473849b04de 0x161e193885886df) (w 0xeac391462987f6 0x1c8e0a688588de3 0x1a34331889d0c89 0x364340811f024a)))) (q (q (q (w 0x1f2610586828f1f 0x1bdc34647db8a7e 0x1a5c26a85a50c36 0x12cc096812b098a) (w 0x1a241a580d90d02 0x186c26a86f08def 0x1fa632386968de3 0x1a02378c68d0de2)) (q (w 0x1fa23f9c0d90416 0x1a0c37887b109aa 0x1bc637b86890fe6 0x1bde06c87db0d01) (w 0x1ec6378869309a2 0x1e3c27a82230c2d 0x17ec34186630c12 0x1a5c26a820b110a))) (q (q (w 0x4ac1c687b1098a 0x1a04259812d0d22 0x1bdc344834b01b2 0x4b634686f10d26) (w 0x1a0420c820d0cfd 0x4b6096867f81b2 0x1342323c4190c8d 0x47c3fa46938a7e)) (q (w 0xc7c42986630c8a 0x1a3c3468687057e 0x128c26284c70d2e 0x4ac094867f09a2) (w 0xd2c06c86810d22 0x1a0a094c12d0d2a 0x1f22094c1290fe6 0x36434081290a76))))) (q (q (q (q (w 0x366344812d0d2a 0x180a094c4db0b49 0x130c06c412b8a66 0xc8c23340d98d16) (w 0xae2096c4810912 0x93c45040238046 0x35427384ae88cf 0xf42240c82f08ca)) (q (w 0xa9c17a43d1854e 0x61e1868186854f 0x4aa17ac5311221 0x131c3f6412b8992) (w 0x139e26285888993 0x3ba18ec5390639 0x12f438240ef848e 0x139626f84e48b13))) (q (q (w 0x1bb2301c4df0e11 0x10742f546458966 0xdbe29b836e8bd7 0x2462129c53704a5) (w 0x6ec16c45378756 0xe6e25f839a85b3 0x9fa331c4c11225 0xeac0a8427f876a)) (q (w 0x19fe298887882a3 0xd1e1a482e3068d 0x180a1a4c4c511f5 0x12ec3e846038a5e) (w 0x8061d582008d03 0x9fa341c4b31189 0xe2c170427f8666 0x114c1e843338706)))) (q (q (q (w 0x5d40c882110ae6 0x9ac278821b0a16 0x1dd42d285710c42 0x20c3b585b91082) (w 0x12f400381e30162 0x20e06c834b0962 0x5d40c882110ae5 0x9ac278821b0a16)) (q (w 0x16e442087750c42 0x151416080b706d6 0x12f400385630aca 0x84428941e381b2) (w 0x9ac278821b02ea 0x16e442087750c42 0x5d42b9445381b2 0x186c304858309e2))) (q (q (w 0x84413385a50bf6 0x144e06c84bd040a 0xb8404f80e30ae9 0x1dd42d2826b03da) (w 0x144c287861b0c42 0xd9415e82bf054e 0x151c001854d08a6 0x78c25e8007016e)) (q (w 0x38c067400381b2 0x10cc226856106ea 0x844133854b0bd2 0x13c410d850b02ea) (w 0x1dd4310856904d6 0x16e4420881508a6 0x1c04180030ed6 0x22141a584b1097a)))))) (q (q (q (q (q (w 0xe06c82b3056a 0x8142a682a70bf5 0x86c16082bf0162 0x12543c3836506d2) (w 0x20e06c84bd000e 0x16ac27a800306b9 0x12c415a80830c12 0x15e415340038696)) (q (w 0x84413381750942 0x13c427a82bf040a 0xd941b4821b0b06 0x16cc24a87870c26) (w 0x12f400183590b56 0xe06c834b0962 0x150a041c7bf06b1 0xc0c01140cf81b2))) (q (q (w 0x10dc18e83d907b6 0x105426884a501c7 0xafc1f441e38a72 0x15642e483b883db) (w 0x12fc15f836a840b 0x40c08b80dc86eb 0xbec1ac40dd8202 0xbee3ba87b50726)) (q (w 0x3642a28563013d 0xec41d687368773 0x19cc1d5867c87d3 0xcf441e43e987d2) (w 0x146c28b84ae8867 0x2ec05c85ec88a7 0x189c08786428943 0x42408586248a27)))) (q (q (q (w 0xcf438b45138a26 0x1eac3b5451b8682 0xee22a1c38d0786 0x1a122a2c0b1016e) (w 0x10bc1ae835b056a 0x17aa277c0d909de 0x1566238847702e6 0x14422b0c7af062d)) (q (w 0x164c16445638baa 0xecc1da87dc8593 0x36417c456981b2 0x153606c854c85f3) (w 0x15da2a3c0d90a8d 0x3642bc457181b2 0x15ce06c85728aeb 0x1f722a5c0d90a95))) (q (q (w 0x3640b2457781b2 0x116e06c845a82cb 0x16a06cc0d90d39 0xcf431f45798832) (w 0x36417045938e32 0xcec2b145c986be 0x17ae19d84768bab 0x1a1626284c70e99)) (q (w 0x3c004800d0bd9 0x153417046878e7a 0xcc415e82d68d13 0xb0406c82a68d17) (w 0xe9443b468d857e 0xacc344468f8752 0x12a425682208d23 0x109421585008443))))) (q (q (q (q (w 0xf6401183da8953 0x8e214842505d2 0x21da018c03110b1 0x2d424f42e987a2) (w 0x13541d5800287a3 0x23d413a83c08007 0xbbe17982ef0eb2 0x15da179c4d50efd)) (q (w 0x131429244258862 0x1ecc3b044298a6a 0x1d542db84a88d2b 0xafc16b416d82da) (w 0xb262a682c88953 0x16de1ed864d07b1 0x372326c0b106d1 0x1a5e005803b006e))) (q (q (w 0x20ca34ec4c50fd5 0x2e406b46ed857e 0x14843e946f18142 0x1dc06480eb01f2) (w 0x7d2075c0630176 0x1fdc3764521894e 0xe341e346ed892a 0x1bde18a8844878f)) (q (w 0x8a382c49506e9 0xbbc21447098816 0xbbe213842b0eb2 0x178c3b0849d03d9) (w 0xeac340861d102a 0x10543a844278972 0x106401144298046 0x5b410686c68857)))) (q (q (q (w 0xbba0b6c42b0d5a 0x1cc2177c759098a 0xbbc2238715084e 0x1c243a380230802) (w 0x5b60b6873d0852 0x5b60b684cf0045 0xcec177c3ab0785 0x8c20c86ac8853)) (q (w 0x8e0b686df041e 0xc5a0b6c2bf05f1 0x7b217cc4b91032 0xbe430e849d0bc6) (w 0xafc22384b9062e 0xebc228850a8857 0x1ab61c388e8893b 0xc5a2f4c54b0bd1))) (q (q (w 0xd2c17d46c789aa 0x1b7e0a1870685f7 0xb72383c3810851 0x2dc2a347098092) (w 0x1cc60ba84788e2b 0x11da39ec09d0a8d 0xd62189c3190626 0x11c43a740cf819e)) (q (w 0x1d460dc84788e8f 0x1d5615a82bd0d11 0x17ea3acc4db05c1 0xacc3aa868d09b6) (w 0xfa346c0970696 0xafc174477f80c6 0xe1c43b42e9857a 0x5141f7478f8726))))))) (q (q (q (q (q (w 0x9be011826e8f5f 0x1e720b7c02302dd 0x8c42e479d8046 0x11fe011847e8f63) (w 0x21ea12bc02304ad 0x8c41147b38046 0x126e011849a8f7f 0x120a3e4c0231015)) (q (w 0x8c30b44838046 0x1f4601187e48c2f 0x23623e9c02310e9 0x8c12047db8046) (w 0xfce01183f28483 0x1462004c0230011 0x8c28345198046 0x72e01181ca8a0f))) (q (q (w 0x3a006c0230019 0x8c33f400f8046 0x69e01181a68cff 0xdba0e6c0230399) (w 0x8c129436f8046 0x115e011845684a7 0xe820eec02303b9 0x8c21e43a18046)) (q (w 0x8e0118870887b 0x171a3eec10f0799 0x49432b47e58172 0x8de2a582368fd3) (w 0x9ba042c0cd0109 0xa6c14e80cd848a 0x1fae13782988a97 0x152c0dd81c50936)))) (q (q (q (w 0xa740e2826e8a97 0x10e41ed47ed8532 0x1fa221cc417026a 0x5523f4c6c10136) (w 0xb6424d47f380a2 0x10f414a47f58272 0x10f414d48058f3a 0x8f440bc26f1017)) (q (w 0x206629887ed049a 0x5ba3e5c11f0f95 0x864080481d84f2 0x18ca035c0bb00d6) (w 0x1034231421980ae 0x207e160836a88c7 0x207a411c32f0a09 0x1fc432b481f816e))) (q (q (w 0x45c08e8624905f 0x190c09186268c4b 0x4e423146258c4a 0x8ec125881688c7) (w 0x29c2f6423b8fda 0x7240b740a18142 0x11142ac40a7837a 0x1f2c08b86688ab3)) (q (w 0x205e06c835e8fdb 0xfa3b7c3970edd 0x4201fc14900d2 0x46004800f001a) (w 0x11da042c1e10109 0xcc07e41e18896 0x34c402403381fe 0x34c3ce803281a7))))) (q (q (q (q (w 0x14405d80c88067 0x20ce0588374900b 0xa7441dc1c50f39 0x2d43e5479f8f3e) (w 0x1540e785c6909b 0x105c0b0485580a2 0x1a4615a869090bb 0x16a2227c44f0a19)) (q (w 0x125c447486d80aa 0x534206815e90e3 0x21d640285a8881b 0x322094c2a70251) (w 0xa9e049809b105e 0x25c04e85470f1d 0x242a3c7c35f06b2 0x1c6438b86510a7a))) (q (q (w 0x1442d4482f8da6 0x1a442a6812890f3 0x6ec3e44129856a 0xe5411984f890f7) (w 0x18a41fe44f991b6 0x5d411b46298826 0x13c41088191046f 0xe343b3890509ea)) (q (w 0xe3c470487f89aa 0x85a444c34b0b1e 0xd7a10bc4d5045e 0x219244bc7b50d22) (w 0x212a44ec497079e 0x20e436148b78826 0x224a462c3170a16 0x39443f48d9826a)))) (w 0x1dd431084f501b6 0x1dac48a85b91082 0xd2c1d5838d0ade 0xdb89aa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,38388006895682650913808457),(3,67),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(10,7674638256168252850309),(15,17114661057),(17,1040433780048076967),(21,128450951049373550557331463),(24,13826056329),(25,4503172833691694953947636771823751),(30,127006949040225),(31,59848285192545700758487175),(45,1376296),(53,549711271537550549223010877575),(55,113260906021007),(61,12618036868861838139414),(65,2353017033360195295243216618029064),(66,1072080858955935917306779172883),(67,14093884498192760496193),(68,9445818463007429746864),(70,139650057355329),(71,77380144848956864486310063),(74,16980558065),(80,86321663098976),(82,103366241001619),(83,132503634845865),(86,1044931881915957383),(94,10604437637),(101,108207678930658481849253958),(102,1148524020670898357),(103,462803294684607349718762296454018997731332),(105,477901681024119831346986328219),(107,761195758267564177),(108,15089819494550180372486),(109,21104030026474907972416140235361386518),(110,549711270910478344306795102350),(113,139104396050658),(116,8117414155483744403489),(117,5213210680428561137117608421687431),(119,990898033041580186),(120,9076870068535266394238),(121,38387453493361538668937248),(123,9445881516150320775343),(148,2556297605626636583206672871215691214237691234469913182214),(149,17114734823),(150,633902075796053850299794063534),(168,314466089639706037113791438870),(172,102763306875732796166021140),(173,103669226170917107970375688),(178,311992928795602618697247981598),(182,21104030014092485154287792777045868585),(183,12483674284),(189,17181884521),(192,8892267485169968095374),(195,138554573168781),(198,14093884494344268161071),(211,1153027619626934417),(217,1080969466973855761),(218,76171182117836388297900168),(223,2393611564639930823650067513319446),(225,126035018231867610875183157),(229,106115355779217),(230,132504104681649),(231,12148088979),(238,1153027618150523025),(240,111225344837137533896097839),(241,2072817),(246,886400735498763035597200875593),(249,38388006850641155605127190),(256,314470925933356879280844906558),(257,314473646569853338256736239648),(258,2555846082366163931527589801771038),(267,314474553190377023139368640532),(268,92917927051280),(269,14093884498192559169598),(270,139104731668711),(271,5152341178370962201361577613508743),(272,1022421581635739802),(274,14020088509750529499195),(275,119860593524820),(278,15973802081),(280,114852565098911132782338093),(283,269902967459890680502558244892),(285,9445881489758484693149),(288,139100905971886),(297,9408979020801700782261),(299,139100905914525),(301,1135011022027219100),(309,1711436585663029340),(310,9445872513899606540453),(311,140200686117036),(317,628940642424295230179183345806),(319,15237582624165011775561),(320,38388006895679902000398401),(321,103669742959008987713650758),(324,106115422920873),(335,80273342496835),(338,77078245219249011094184093),(339,45339736182328940078284821),(340,108311694327940),(341,109411205955716),(342,14631461010),(343,124804368744580),(347,1459208065542299652),(348,13691822212),(356,252563344724350999821138575364),(357,4612235505416387600413),(364,77379812613877415105822880),(368,15053020595190753755202),(370,112709740839044),(372,262473212563341868572330221634),(373,113809252466820),(375,12987079838376689066064),(376,120406322233476),(377,115457101809206640602046526),(378,140204712665261),(380,314473646385412919117069566022),(381,126035128930346450903801933),(383,1080991469086056654),(393,13577312602189103489072),(394,1544788004811014224),(395,14093884496544566927454),(397,1144046262788145329),(398,16980517084),(399,38386604875566957466009631),(402,7748766872050519959116362566647870),(404,108203214782563847118676038),(409,123314344747336099095494722),(419,16107839632),(420,2089201),(426,1144046262788145326),(429,1531274456545656852),(432,1153061705292841119),(435,1540282755446259734),(438,106115020243101),(439,1148550409084117152),(440,12544308439912179998740),(441,1139538264241504388),(442,12618036865013211799574),(444,12987016787982039638033),(445,77380661420845722727334094),(446,14161240210),(447,35666890761360860283920413),(461,124825649627337670324174870),(463,16913244316),(464,9445881505703013900445),(476,19949194611137382822494212),(483,12987070831177568526368),(488,257522661221316976362240917535),(500,139648580722783),(504,1153060609002537147),(505,9445602264933125587089),(506,102763306875727298473205780),(507,77380587633865576779522226),(518,1040424433662099591),(519,103366643851433),(530,20771479616327491572077834781940203566),(531,314474552969101674194794111049),(532,106390158108042179981795401),(533,314473646385417427664969064521),(537,38388006895682649973841937),(538,1639378441399271468),(540,132506319167657),(541,119860593524822),(542,106115355779241),(544,1044959372122628260),(545,1135039063399170220),(551,115457101795695841719599151),(553,9482775003198496850098),(554,13503521126143398363182),(555,7121298999747663880337),(557,314468809833471633322033012780),(561,127006747828393),(562,12081062043),(563,9445872513900143452317),(575,9482761485249768923272),(576,5152356035464600899817050412916891),(577,1148557006153883808),(586,3383639),(589,106115557138606),(590,115457101795695841048797263),(591,257522661221316976362240917526),(592,87421308928096),(596,99135754595085519656919108),(612,1071984270166999137),(626,9408969986663605567636),(627,1148555358832697534),(631,31058303747766390983575673440235903327308032933894),(633,11274993729),(636,309521886338974375509729124381),(642,12101681162682389569606),(643,9445872497403912134830),(648,1720444884026638398),(649,711654512695975969),(652,9445881489759759761553),(653,131947905556497),(656,135802303979684),(659,1153061706366836926),(660,1153061708313116862),(661,1035914782559625239),(667,4686035998007800537141),(673,309520676712115436784521445398),(674,26296571781038489540403204),(675,1787965337157812228),(676,314471832406338143370275766292),(677,9445881489759290073248),(678,1842008532686258180),(679,109413085282471),(680,1153060604975915181),(681,37783433354950489835978772),(682,3547445),(683,29319919505397767626555423),(684,61149335609044688637313004898871771202),(685,3252489),(686,2535556245424471096730552237522982),(687,3547409),(688,314473646385412920766806753312),(689,314470926191642825358326612016),(690,3252501),(691,15839584452),(692,2576128491667288936085707345477676),(693,111225344864159680946511889),(694,3350817),(695,292188911588520833979833827348),(696,1819512527466643500),(697,1783483730447679532),(698,1842030525603495980),(699,262470492037476332793191841836),(700,1908776),(701,103669668946824670403133460),(702,99136086640974748803276808),(703,140204243296425),(704,38388006841633956014825492),(705,1720444884563615838),(706,14020088509750529450013),(707,16040648838),(708,1720444884026662943),(709,3547457),(710,15200585535083281694728),(711,106390158035979087915786269),(713,1134986279256858705),(716,3449161),(717,12138480068640899743812),(718,3514697),(719,277331515939624790701357154348),(720,80273342496875),(721,141295700901941),(722,126035018231867610875183154),(723,756685010740740136),(724,80273342496840),(726,864753257372328000),(727,12544348966810663755796),(729,3514709),(731,8707908162161353261224),(733,936835043887792261),(735,3137895),(737,80273342496852),(738,864771401797632064),(739,1134987379439861884),(740,3791284592382553820997175614332801686924861446),(741,1143994578694602878),(746,2576145827361938038853907807453232),(747,1080944183911415920),(749,80273342496854),(750,1035908187637710950),(751,287233222348656069942127542292),(753,3449191),(754,3481959),(756,1643872141999194156),(757,111225344864159682557190192),(758,80273342496864),(762,3481969),(763,810728206269186100),(765,124826092412252981700476978),(766,76171218831155811610493076),(767,309521886338924840860489351197),(768,1035926876180766772),(769,140204712763580),(770,8855473082259450224692),(771,810733703222796349),(773,15503040581),(774,9445881489758954578080),(779,9445818439364976574623),(780,12987503176741796053024),(786,88512699531280),(788,9076838540035178676358),(789,137454457340082),(792,38388006945224996063715360),(802,14020097521897922011165),(803,140204242903209),(806,12618104422856248672275),(807,7047444454062500708488),(817,15237479035876493942854),(818,314474553264276597673174990880),(821,314474553264276597673174933536),(822,711649014467035166),(831,9408979023553701093566),(832,14093884498193632993367),(833,314474553264218049226603929629),(834,16576921702),(835,119860593524832),(836,262470492037476332790507159556),(837,99135754568063921825587268),(838,2531777676972782361470447016266904513563188129192325849094),(839,119687567288493311217205314),(840,2150158272886700121074969509773318),(841,135256105353409),(842,13245226167367962869833),(843,67103426665348848495616135),(846,17114833128),(847,99136086640987943144554504),(853,126035128903314407644758076),(854,12544348983853698424900),(860,9445881522749001416894),(867,14093884498193834369118),(872,86869942108223),(879,886415545135201219983943852105),(883,1080983771162443888),(884,38387748641265069089865760),(885,1139516820744831124),(886,1022574139598789428403421913126),(888,761195758737318033),(890,314474553264218049228617269280),(891,29319919527919615061131334),(892,2576153251072795879983591515750420),(893,1540340480276619286),(894,887303695062114436),(895,2393581855892524277896355246293014),(896,279805884528888644087987830792),(898,15237474523479968129046),(899,106393626158987228589252681),(900,99135754491495030974652433),(906,14647106643978392584196),(913,1040444776976294055),(920,111225344837124888237309997),(926,119989023840511190087385094),(931,111230030337156604477898832),(936,111225344855152482161532945),(938,144294679154210597108698960016868626284550),(940,123315119627687931564097602),(944,12618036868861838114889),(945,12618036870511105556559),(946,846776247090651269),(947,14093884498194169839678),(948,1720444885033271327),(949,12618104422856248696854),(950,940937193163764747767149928516),(951,76472712479359561232523328),(952,2810185),(953,1720444885033295903),(954,3416445),(955,309520072655047512638869700640),(956,309521886338974382107604516944),(957,17181884585),(958,131401304367238),(959,59847953106111429574983815),(960,1153060609606951132),(961,12544308438262644121620),(962,15503769766),(963,3383679),(964,3137917),(965,38388006981251043833643039),(966,633897844481704544924962390160),(967,462804790552932432625325142045798500311046),(968,1540278907021344799),(969,2535603292889062664220725840937040),(970,1067452076055724084),(971,141304223498304),(972,141295566454848),(973,15906414724),(974,106115691282591),(975,9445602263832808652959),(976,1148557007965921468),(977,1720444885033213983),(978,141304357945408),(979,141295700901952),(980,106113677393950),(981,2892119),(982,3137889),(983,108203214782563847118569513),(984,1153027619291390109),(985,103915996954781),(986,3416405),(987,2892117),(988,128105990062120),(989,15200554017583746646048),(990,12654903335411828523040),(991,9298240004618700030148),(992,3514721),(993,3449173),(994,1144034165945630846),(995,1153061709319864508),(996,106115557081245),(997,106113676853276),(998,7010478906672380297358),(999,135802303979668),(1000,105015844151461),(1001,1153027620096696465),(1002,16576921686),(1003,8560329678483520290951),(1004,1153060609002799292),(1005,139101174472878),(1006,12986944727638283100177),(1007,12617949331),(1008,314474552489441286233616810015),(1009,81919253839900),(1010,9297875168512487489660),(1011,257522661221316978011508359190),(1012,7121253948901942796309),(1013,9445881489759759859872),(1014,725165855964643356),(1015,88521222914112),(1016,88521222914078),(1017,1035923583149596809),(1018,77379812613885112492564640),(1019,3383655),(1020,13577871053491706593360),(1021,9445818439365110866080),(1022,8560158541147924643976),(1023,83021986971678),(1024,83021986955294),(1025,1153060605781213341),(1026,761196308627357831),(1027,106389051217826614903808017),(1028,2097383),(1029,9445602264933461205152),(1030,141295700574272),(1031,1724931989905834064),(1032,139652943691931),(1033,76774132205442189797539982),(1034,3449175),(1035,8296347362182232346630691140050950),(1036,1148557006153785504),(1037,257520848017045989606123896840),(1038,1148522920823586975),(1039,12618104419007622356999),(1040,272378244514514778272773226518),(1041,12102005439999112716358),(1042,76171182140357687318487176),(1043,1144046262788087982),(1044,14130768977492932526140),(1045,13023964333070359429180),(1046,309521886338924839761984585760),(1047,6235558004845105905692),(1048,12618144956902162448454),(1049,12618036865013211799571),(1050,2793801),(1051,12581147876616525365316),(1052,15503056993),(1053,869299743322611871),(1054,4686035998008136040479),(1055,12654934849062871531528),(1056,3514711),(1057,103366241058973),(1058,1540282755446382662),(1059,17181843687),(1060,12544222866021097578525),(1061,17181769959),(1062,869283244607242263),(1063,14020097521899197399100),(1064,292183169190877664491053039648),(1065,38386973832974677473402909),(1066,1135006623242199164),(1067,38386973855493775927328800),(1068,13826056326),(1069,140204578291884),(1070,1085464278562291848),(1071,12987016787982039646225),(1072,1873612350461542432),(1073,9445602264932722991264),(1074,574472488588319747308102787092),(1075,940937193163764738970586939412),(1076,67101286662874168734933134),(1077,3547447),(1078,761188610569453640),(1079,7121298999746992791697),(1080,14093884491596093481022),(1081,99136086609449551411879944),(1082,51083019552975384099192904),(1083,14610298737421724516418),(1084,761188610569437256),(1085,869298643810984093),(1086,14020088509750529646652),(1088,279807698175895011507852148768),(1089,279807093712985204193264795680),(1090,572025877991956511),(1091,1139542110049312935),(1092,314471832406315624271284772884),(1093,139104731594945),(1094,3481929),(1095,14093884496544566927422),(1096,79172421296209),(1097,1139538264241578148),(1098,102762974748764479068676164),(1099,4649863282525982811946300767816251703424073734),(1100,9297861642867715055701),(1101,6896643234174050055772321172045844),(1102,70123748632709054287486996),(1103,12618144956902162473030),(1104,1153060609606951100),(1105,1080990362929848404),(1106,131948912369735),(1107,1544788004810915872),(1108,549711270910478344857154977934),(1109,103366241132692),(1110,103366241099924),(1111,105564391079989),(1112,9076843046387410083975),(1113,138551351017525),(1114,12885606441),(1115,17181761705),(1116,139649252048961),(1117,279803768798001336046537932822),(1118,12886278230),(1119,67102393539577835217404039),(1120,124807187701924),(1121,864777995712725015),(1122,7748326165396977148652160050511924),(1123,99136086640974748669059080),(1124,124806717800596),(1125,77380661420849018577494191),(1126,1017921279804940452),(1127,76771438593466517657272342),(1128,1080950779504418839),(1129,14130737436900431904790),(1130,314470925933311840535187865622),(1131,17181884657),(1132,1139538264241578153),(1133,12544348966810663952413),(1134,14093884494345342009403),(1135,99136086640974748803473425),(1137,1134993975838171159),(1138,1134992872836702269),(1139,9445818439364506919072),(1142,314474553190431072933779046432),(1144,122408425186410819356295234),(1145,8043649714781443809426),(1147,138000857333908),(1148,9445602259978812637200),(1151,74357498236005667501834374),(1152,287231409033736142291944603668),(1156,1148548762434330850),(1158,2576175539736601708340871393149008),(1162,292183169190877664491052728342),(1167,14093884491596093440062),(1169,12618104422856248696863),(1171,1085495068713197741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2582557,get4 s2582557 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2582557 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x396446804105b5 0xa960b7885b0549 0x216e05a83ad0ed5 0x245243fc1bd02c5) (w 0x238605a83ad021a 0x163613f82bd0b19 0xf6a421c2551085 0x402474c437082e)) (q (w 0x224c0b748eb832a 0xc0e18182b89127 0x90420788c11125 0x103e0af81630326) (w 0x21b2449c0b10d21 0x106c43f486d83ce 0xe1c6800290ff 0x7e4402886d0191))) (q (q (w 0x58c02885ca90db 0x23be20d857f014e 0x23d602a80510b8d 0x129c02a847f09a1) (w 0x201446481f90bda 0x19d420c8139039e 0x21b23f8c0a90fe2 0x19bc0578139022e)) (q (w 0x22143f8800301b6 0x110a3f8c4c30152 0x21b61ee83db060a 0x23be477805510fd) (w 0x79c477841910d9 0x1ecc11f8251094e 0x2a40fe88c903f2 0x110a128c7f10272)))) (q (q (q (w 0xc1426882590a7e 0xf6c25381e5030a 0x22b446481f907ba 0xf6a3f8c1390832) (w 0xa443fa486d8f36 0x1b640b188c10f52 0xe5410b805110ca 0x1fd626a86570bda)) (q (w 0x14401f849b0da5 0x2bc15d88c1042e 0x219432885a90cde 0xe3400180db0a92) (w 0xd2c26a88850fea 0xf3c1f6403f8986 0x1ce40a1847f057e 0x10340af84d10fee))) (q (q (w 0x16bc02884c50b56 0x1c3c32b85ed0e86 0x1d3206dc4190696 0x144206815f0dbe) (w 0xbf403b42178b96 0x10b41f082b90dfa 0x88c0bc84fb03b6 0x23041578149006a)) (q (w 0x31423f816302be 0xd2400f84d1018e 0x106405580a3098a 0xbf410b871a85fb) (w 0x16cc3fb8613113a 0x36c1c6835d0b56 0x28c0558419007e 0x130c1a587f10126))))) (q (q (q (q (w 0x7f201fc13904a2 0x11fa06dc0a90f66 0x1fdc26883ed079e 0xd743af85ab098a) (w 0xafc3a0838f0a92 0x2ac2e3840d0e96 0x36c32f87f10126 0x58c0af81430326)) (q (w 0x106409c81cf11ea 0xd2c01f87190986 0x2c42a3868e807f 0xdd442282b3056a) (w 0x179c3da884106b6 0x1d2c15f83ed0bc2 0x2ac2e38025081a 0x197c3f8838f0126))) (q (q (w 0x50c0c9874101b6 0x73c47a816302be 0x12c438c84190272 0xd2c01f848b091e) (w 0x1443144025800e 0x224a01fc14b02be 0x1d8c1ba82d7074a 0x130c40f82bf0ec2)) (q (w 0x130c1bf42178696 0xbf63db842884a3 0xdfe21487ab1061 0x7f446484fd07b5) (w 0x103609c840e879f 0x15402882af06e5 0xdce09c81cf081a 0x21e2012c0250832)))) (q (q (q (w 0x843cd440f80aa 0x7e4010c3dd07b6 0x127a27ec4a5094e 0x5722f3c2c7028e) (w 0x132412088870332 0x5ba36fc8c903fa 0x7dc0fe81e50262 0x14d43a647638f66)) (q (w 0x10bc212479b8db6 0x1eae05c85f6884b 0x17ac23881ad0849 0x1b0c1d2822d088a) (w 0x1a2c10b83c3044a 0x22342fa85cf0c26 0x16c43da85b3092a 0x12c41a583590b56))) (q (q (w 0x12a112c33b071a 0x444089809f0002 0x156c2b282dd079a 0x1254347888d0b9a) (w 0xdd42a185df0b7a 0x61c684b10696 0x2dc2a3868f0ded 0x1b0c30080010162)) (q (w 0x61c686bb0986 0x24c11180e90c0d 0x1f043c184fb079a 0x17cc2fc87b50eea) (w 0x10b40c3830908e2 0xf4c2b384450f7e 0xacc15a8001045a 0xcec35a82250562)))))) (q (q (q (q (q (w 0xd2426886c90a6a 0xe3400186cd098a 0x12c400381570d82 0x9420c86bb0d96) (w 0x52c1aa83f88003 0x12e263862910b2 0x27e333827509cd 0x3a613f85950d15)) (q (w 0x23a41ec813b0605 0x1e5418e8095094a 0x61e20c84e90d92 0xe2c1c185590459) (w 0x173416b84290c02 0x16f424a888d0bea 0x3a635d80e90676 0x175408e81b90c59))) (q (q (w 0xcac196826104f6 0x111429d83550d6a 0x8b445b86670296 0x180405780b50f0a) (w 0x130c44f876b0576 0xeac0c384690d76 0x18140f642258d9a 0x11143fc43038d86)) (q (w 0xc0c184c22d0ace 0x188415888c5092e 0x210407485e50bea 0x1b341d582250b7a) (w 0x11a427484c3000e 0x1a7435d81870676 0x9436080010832 0x207c160883e8003)))) (q (q (q (w 0xae43df40258986 0x89644682dc81d3 0x21042f286210649 0xed422883650b7a) (w 0x13f42684303858a 0xfea228c4190272 0x13142bf45598e46 0x217441184868ab7)) (q (w 0x159614d81a30336 0x27e1d183ad013d 0x140414c843f0f39 0x175605d87e48aff) (w 0x1daa2f9c20b0001 0xccc347868b0ee2 0x25c04e80d90a8e 0x64c0aa46058716))) (q (q (w 0x18a60b1815f0c0f 0x24c44685050191 0xd2c1ba85df0b7a 0xab43154505857e) (w 0x3f423280d501a2 0x223410b40d1822e 0x3562d585b1092a 0x147428b851f01a1)) (q (w 0x85e165865681a3 0x1884118845b0a19 0xed41d9860905f6 0xafc1cd85b91082) (w 0xd2c22383750856 0x1432118c4d5096a 0x1fdc3c383ef040e 0x2c4348835f0b56))))) (q (q (q (q (w 0xafc11883b50766 0x12d41a584470856 0xa4401942fb89aa 0xf4c0da4033838a) (w 0x1ce4267813b036b 0x130c05780070462 0x17b402a853f0e7e 0x221433a80bb0172)) (q (w 0x17cc36c85350e86 0x16c21cdc70f0002 0xbec3c782a701ca 0xecc05880b70d22) (w 0x10ac15f8231076a 0x130c00384b50696 0x1e3a072c88509aa 0xd2c01288c7106a))) (q (q (w 0xb8c0254025896a 0x9415883d30f7e 0x10431c833f0b1a 0x1c06480d7100a) (w 0x39439c88850cea 0x9600087430e7e 0x8843e68037043d 0xa44146803301a6)) (q (w 0x5340b081c5087a 0x133c01280a1018e 0x22143d486750996 0x1ce426a82cb0cae) (w 0x1d0c29f873f01ca 0x17cc1cd86d90a6a 0x17cc3cc870f0002 0xce29b8000804b)))) (q (q (q (w 0x942f986e30dca 0x2862d685428097 0x34e09d81b50c51 0x2e42e28055099e) (w 0x2841d686690176 0x53637086e3015e 0x141436d80d10459 0x1fb4317851b0da6)) (q (w 0x24c04d80d70c96 0xe3400084b503d6 0x15da0dac6690a66 0x10bc218818b0b0a) (w 0x11c423b864b0412 0x1e1422280d10286 0xcec2ef86db045a 0x14cc37086cf03d6))) (q (q (w 0x17d42da886b03be 0xaec2d986130b62 0xd742d5849506d6 0x1b4c1a584b5071a) (w 0xea41d28669036a 0x1b8400080a1075a 0xc543b040a18a66 0x20dc3c7418b8676)) (q (w 0xea41d283630d22 0x192a0dac4b50696 0x8b43da80d111b6 0x62c1e186db0b9e) (w 0x7ac1a5833b036a 0x14cc370838d0d9e 0x2d433480b70162 0x40a680a10da6))))))) (q (q (q (q (q (q (w 0x12c29986e3004a 0x11b4278404b8be6 0x322050c4d50d02 0x113416440d18432) (w 0x2cc42b866b0ac2 0x344337851b0216 0x53626a838d0696 0x1354340846d0aa5)) (q (w 0x1d720e2c38d0696 0x106406942198a6e 0x2ec05c85cb00aa 0x1c6a069c3ab07d2) (w 0xcec3ba86210142 0x1dac2a185b91082 0x286057838d01a6 0x14d429f8219096a))) (q (q (w 0x34e00080250096 0x1543be88690b95 0x32406b88050cc2 0x7c210fc0930136) (w 0xba409785fb09d6 0x11c4216842f07b6 0x155424a85f506d6 0xd742da85ab0b62)) (q (w 0x8b41e98445043e 0xcec282879b0832 0xe3400084b50696 0x6d605b81b4843f) (w 0x1c6c19d821f0162 0xe941f4811f03be 0x14d400083a30756 0xcec1a080d0843f)))) (q (q (q (w 0x24542a18093020a 0x8861c6834b0ade 0x8b43c384450d01 0x10bc3da80ce854f) (w 0x146c1e187790b9e 0x12d4049809d01a2 0x7141e140cf871a 0x16ac3da87870b9e)) (q (w 0x3461c6834b06ba 0xd2c08f80b7019d 0x21340a640cf812e 0x25c04d809d019e) (w 0x135400180d10126 0x11c2067c4b50442 0x11141ac814d8c16 0x174c11687b50bea))) (q (q (w 0x62c1e1879b0b9e 0x87c067871b0676 0x17cc00084b50696 0xe34025853f0a6a) (w 0x410c80d3004a 0x12c29f8535004a 0x9a448f40cf800e 0x1d8424b828281a7)) (q (w 0xeac0e2c42b057e 0x13742f44219888e 0x142c0b9818d086a 0x11141c585eb08e2) (w 0x1734310822d0852 0x16f424a88410bea 0x8643a5833b0756 0x11408a41738696))))) (q (q (q (q (w 0x22342e7869f0796 0x15341af85b10f6a 0xccc3aa856d01b2 0xd2c1c7838b0706) (w 0xaf419d8007096a 0x1ed40948358808b 0xaf402283c30b9e 0xd9440f80b1016a)) (q (w 0xcec10c81730ed6 0xeac00384b50696 0x1d6c38c817383be 0x17cc00080cf0f4e) (w 0x96025853f004a 0x92025c3ab01a1 0x1e2404340258986 0x13143bd4087909e))) (q (q (w 0x131400186e4819f 0x55c36987b909a2 0x3462f986d9004a 0x34606885f30dc5) (w 0x55e09287c90539 0x16f4020832f0449 0x6363c88161090e 0x15541ed812f03e1)) (q (w 0x8cc27c85b5085a 0x63433a421f91b6 0x55c3d881a30336 0x26c3f486570536) (w 0x1e420c6c1d303d6 0x19d4111812f0af6 0x55c3d8829d05b2 0x77c13e84b50fde)))) (q (q (q (w 0x88410f86568443 0x1ce40ef82bf031a 0x1c3c0e984b50696 0x106c26884a5116e) (w 0x63426a8742831b 0xcbc282418d8692 0x58405a84870186 0xa6c0cd867d0346)) (q (w 0x74c09281570f62 0x4bc02b8162843f 0x155419e81f10c82 0x212411985b501aa) (w 0x77c10f86610136 0x12d41a583490e9a 0x106c1c681d30002 0x1c6a10fc02501a2))) (q (q (w 0x14dc45b821f0692 0x3440128001031a 0x2bc072418d800e 0x12ec39f87390462) (w 0x940c68007116e 0x13143a140e58002 0x39410fc41909a2 0xcc072c0250e1e)) (q (w 0x25c0da85048067 0xeb446d835d0f96 0xcec050818b01aa 0x130c26286850eba) (w 0x12d41a5841909a2 0x1c06880250002 0xcc072838d031a 0x1344262871a8143)))))) (q (q (q (q (q (w 0x9401980a10832 0x28625d81728067 0x2234092856502ad 0x1d8442985bd0cbe) (w 0x74c45b874b057e 0xeac050875b0836 0x41a587190e82 0xcc068827d004a)) (q (w 0x346092823a8143 0x28406ac0cf0ebd 0xffa012c0250066 0x9c16b403390b2) (w 0xcca013c60505be 0x1e7440540a181b2 0x47c3cf824d047a 0x93c0dd850681cb))) (q (q (w 0x29c04741739006 0x222047c24304ae 0x10dc04783f1014e 0x136c3484089882e) (w 0x41058798811f 0x168a0c6c02509d2 0x9427480010756 0x44c42f41b5831a)) (q (w 0x10a41ab80268443 0xd62013c6d30676 0x1c01340a18142 0x14e437085bd111a) (w 0x82c0c684950b9a 0x426181b50ed6 0x1712013c0250a76 0x1b6a112c0b90176)))) (q (q (q (w 0x1b4c19d82190612 0x1b84013835f0562 0x16f43da85f50416 0x12d41a5876b0b72) (w 0x63401285390a76 0x9e00084c3036a 0xdfc041868d0b99 0x1042c683330852)) (q (w 0x1fb41a080c90da6 0x36406b864b0c5e 0x12d41a580930136 0x77c2618007031a) (w 0x1b8405b80af0002 0x2d42f986690a72 0x35e012853b004e 0x173c42280450851))) (q (q (w 0x1162d587b5092a 0x10b413f85f108e1 0x8b42b38691088a 0xd7c1ae82b10706) (w 0xcec10c86db008a 0x130c00384b50696 0x17cc37080d70da6 0x9c05a80b70162)) (q (w 0x9429c853b0002 0x42d181b5031a 0x1ce2012c02509d2 0x111c0e24027916e) (w 0x26c33040458976 0x63620c869c81af 0x2241cb83990f89 0x23c1ac41b58f02))))) (q (q (q (q (w 0x3641f383330b4a 0x9a40a383250606 0x77c26184b5063e 0x17942dc87b50756) (w 0x20c442086210b7a 0x71604b82bf0696 0x8c633484670cf1 0xc7404483990edd)) (q (w 0x1b82044c0e50dc2 0x15bc1c0831d02e6 0x22411880b5038a 0x128c1d58007096a) (w 0x4261877b0432 0x7c2044c34b004a 0x190c111812f038a 0x197407288a111d2))) (q (q (w 0x129410c80890c96 0x17042aa877b0946 0x941a588531062 0x77c2618007096a) (w 0xf12044c2bf0002 0xcec32081c58216 0x5cc3ae81d10702 0x212433081b51006)) (q (w 0x16e424a87b50b9a 0x39433e83e90f22 0x1dec25184c50dca 0x9415f80890696) (w 0xde43a440898002 0x200c0e881d30c76 0x1ed42e688490cb2 0xeb41b485b9092a)))) (q (q (q (w 0x1b6c072852b0cee 0x22dc000834b0112 0x1c6a044c4c3004a 0x194441780d101a6) (w 0x21043da86211092 0x2d41d683690b72 0xd2c36980e50cde 0x1622068c4c309d2)) (q (w 0xeac26180b511a6 0x224068871081a7 0x22601288b70002 0x16e41c48085112d) (w 0x177c2f383030b82 0x19d405a82690f22 0xd2c32b80e50136 0x1c00084b5004a))) (q (q (w 0x1c3c36c82bf0986 0x17d423a40858112 0x111c28085bd085a 0x1cfc2708791067e) (w 0x39421e86750c72 0x7440d4824f057e 0x21436c880303a6 0x9c01280890e1e)) (q (w 0x22410f8089004a 0x20ec14c4027804a 0x16a042c11b0f62 0x6d60138089841a) (w 0x196210fc8090e71 0xcb413d42319012 0x1e1211dc4610656 0x67c0d181a51026)))))))) (q (q (q (q (q (q (q (w 0xbf41ae423d86aa 0x102c36d42438696 0xa0e09287ea84af 0x194415dc2f5049e) (w 0x117c29242cb8e36 0x93c32c87db04de 0x8c216fc4df049a 0xb7c3e3843f0506)) (q (w 0x9bc1bb86b88463 0x1e8417a8283073a 0x12443942838c06 0x148c23d837a85bf) (w 0x1e841ce82ed06ee 0x102c26f87c70c06 0xa6c08283c485d3 0x149435c81990746))) (q (q (w 0x1d243ed826f0676 0xe3c3da85cf0816 0x134420a821f1092 0x384174824d09be) (w 0x8c6268834b0462 0x7f40fb84ab04d9 0x134435d824904db 0xbee0fb86ba85eb)) (q (w 0x111c17ec0d30cdd 0x154438b87110f3a 0xa6414e80950816 0x1c3c062871b0492) (w 0xd2c26882f50d76 0x3142bf82fc85eb 0x1c4438b84470e1e 0x131c251834b1142)))) (q (q (q (w 0xbd425382fb0e36 0xbd412486ba85eb 0x86436442f5836a 0xbf636182fb8d82) (w 0x12ec04a840b04da 0x1b32184c4d10696 0xc26268830904da 0x102c36482190d85)) (q (w 0x1b3436084bb012a 0x134418483158492 0x86436043098696 0x140436686c30f2a) (w 0x128c274834b0f9e 0xc7618484c7096e 0x1b0410c87950b6d 0xccc20a82fa8667))) (q (q (w 0x93412486cd0d86 0x129425b84c7063a 0xbee274834b0612 0xfda17ec4bb05f9) (w 0x15440b784e103ca 0xbf617e86cc8613 0x65404a840b0612 0x13441a58299053a)) (q (w 0xd2c26880c5062a 0xbf645082fc8613 0xc5632c82510ced 0x51424f431d843e) (w 0x23521abc6af11a2 0x1a9c33a8145016a 0xc7415f83570432 0x51405a88ce863b))))) (q (q (q (q (w 0xc7435986850cfa 0x3142bf829904ba 0xe0445082fd0152 0x12dc251834b0a06) (w 0xcca17ec309098e 0x92436686c3099a 0x12dc26382fd049a 0xbd417d8309094a)) (q (w 0x6d401384e90696 0x38412482e885eb 0x131428482cb0d76 0x131414142cb8d3a) (w 0x1d8408287bc85d3 0x1b24361829b0676 0x149433f845f0332 0x1f6c137809f071e))) (q (q (w 0x93c12486c10c92 0x131416582e9049a 0x6d41a582f509be 0x12ec10c8256813f) (w 0x1b4c0f186e10696 0xdea126c6d909a2 0x2a41ce82ed06ee 0x137c301850304da)) (q (w 0x1a543d7424f8816 0x149435c84450746 0x95e15f84bf09be 0x97413c88c3093d) (w 0x93c120814504ae 0x1b9420586db057e 0x1a6c1a584d1049a 0x1b62120c6d303c6)))) (q (q (q (w 0x131c37286db0432 0x1b4c12084b7098a 0x27c35a81e30dc2 0x27e013834b036a) (w 0x23fa0dac23b0479 0x67c3c2423b8b0e 0x90a11ec35510b2 0x90625a809b071e)) (q (w 0x27c29d88af0d69 0x17d42f54243804e 0x6ce31785d30366 0x2fc112813f079d) (w 0x14e40698669036a 0x13a43d287a70a76 0x1e5c11684450816 0xf2c08e81b2849b))) (q (q (w 0x93406981050cd2 0x1b4c19d822d088a 0x1a6c29c86e10696 0x1e9c3cb83ab0a76) (w 0x86436941b389d2 0xd2c12181b30db6 0x9c29d85390dc2 0x27c3d384bb0f2e)) (q (w 0xa84348402789d2 0x1d1410c874e813f 0x25625d840b012a 0x12fc0f641b38696) (w 0x16ac3fb823103db 0xaec389865b1092 0x14ec210841f0696 0x1d5a118c0270dba)))))) (q (q (q (q (q (w 0xd2c1188713012a 0x9c36e853b09a2 0x6cc1748756812b 0x92429d84d10e26) (w 0x9c36e80950d8a 0x145204ac0270e76 0x186c1b483eb040e 0x70a0d9c5b90bc2)) (q (w 0xbf438941c3896a 0x129c0fb85210272 0x70c3628249098a 0xd2c2118421096e) (w 0xd2c1d581b30a76 0x12dc210841f0846 0x131c3a284c50eae 0x9c36e80950e76))) (q (q (w 0x9c200888a804f 0x5ee0bd8026812b 0x9c34d84090da5 0x76a0d9c5390dc2) (w 0xfc191832d0b76 0x2ec09d823d02c6 0x1fb40da80c3044a 0x192c28480d30cd2)) (q (w 0x2364116844507a6 0x6cc369824107a6 0x1b8401384010696 0x100c369403f8a72) (w 0x1b8401f81b38db6 0x254013817b0a72 0xf4c01086de807f 0x100c34d86db0272)))) (q (q (q (w 0x78c37086d30812 0x1e9c268417b8802 0x13a40bd86b5007e 0xfe04a80270802) (w 0x100401f879709a1 0x1734383403f804e 0x1dac32c849502e6 0x394361852b0482)) (q (w 0x1d2420486a908a2 0x1a141d5871101c6 0x131c25b84a50802 0x38c38b40958a76) (w 0x10042528405080e 0x100c07186ae82f7 0x1aea103c4010d42 0x25c04740d181a2))) (q (q (w 0x15241ac83110386 0xe04373814707ca 0x5cc1cc8397063e 0x16e432e86790f6a) (w 0x12d40ef885301ca 0xafc0c3875d1062 0x114407180d10806 0xd2c04a817b040e)) (q (w 0x12dc25280270802 0x14ec01f8007098a 0x100c071873e811f 0x100404787390e1e) (w 0xfc26384a5004e 0x38c20186e0811f 0x129401384010da6 0xfc04784c70db6))))) (q (q (q (q (w 0x100c071874e807f 0x212c25287450e26 0x1b7429d840109a2 0x732013c027007e) (w 0x10f40b0403f87e2 0x25613b881c811f 0x9a068c1b50459 0x83c01340e38416)) (q (w 0x246048837c82e7 0x1b403481a50065 0x7600e86fc8067 0xee2036c0e10fd9) (w 0x12e4179417b800e 0x6d615182c8830f 0x1272103c4c10f5d 0x1ecc15242318972))) (q (q (w 0x906261881e847b 0x1aaa0a8c10d02a1 0x12fc37642438962 0x1ae005806a849b) (w 0x1092127c11f0f3d 0x2dc2f34257883a 0x9de25c830284db 0x10aa019c19d0065)) (q (w 0x12fc10c419d8806 0x11620180448433 0x3aa13cc4c311c1 0x13b427740eb8232) (w 0x4a615081288233 0x3aa035c2ed00d5 0x107408c40eb809a 0x876263821c8233)))) (q (q (q (w 0x24020b9c17300b5 0x97c1e842a18696 0xcdc02386888547 0x10242038748808f) (w 0x100438985f2854b 0x23634e808c8577 0x103a071c0e30d75 0x9c15d840d039e)) (q (w 0x9a071c17301c6 0x2360b98419011a 0x9c0f1820b0d91 0x2bc31280d08577) (w 0x1f043b582210b1e 0x199c30e8621102a 0x8b422280d30a22 0xd2c1d5820b0d86))) (q (q (w 0x98425d850904fa 0x82c36040d188d2 0x9c15d840301a2 0x160a068c0e3011a) (w 0x1cec0e183ab0c36 0x17cc21184210d8a 0x12ec013834b01a2 0x10641b98173011a)) (q (w 0x1fdc103402782e6 0x113422381b4811b 0xb5c02382da81a3 0x83c02d40478812) (w 0x5ce24783ec81c7 0xf4c205845d1211 0x51420387e6836b 0x194404d86ba840f))))))) (q (q (q (q (q (q (w 0x886475827a8137 0x1eaa13dc88d11bd 0xc8403e42bb8176 0x5ba033c0670202) (w 0x14ec45b42c9832a 0xb8c17383c08597 0xba61a9864c85af 0x1c42179c20b0db1)) (q (w 0x40217ac63b067a 0x19403380f91022 0x7dc25588a080cf 0x1c5c202871085f7) (w 0x6cc37042a5854a 0x7560ea81608367 0x11217ec21501f1 0x1152022c19d0932))) (q (q (w 0x1c520cec50b0322 0x107c3a343038162 0x14c40724309883a 0x1e1c43881ec8623) (w 0x21ba0f6c4470fee 0xcec184431d83a2 0x153c1fc43098e9e 0xedc491432387f6)) (q (w 0x8e40e64333897a 0x66e0cd8862866f 0x1afa1a9c0490c69 0x89a1abc6bd004e) (w 0xa62113c43b004e 0x123427d43638fa2 0x100c254436989ee 0x5a40b581d886e7)))) (q (q (q (w 0xde629788b686ef 0x95a1bdc3ab0089 0x161427a837d89ae 0x13641be437f8722) (w 0xe2600c882486fb 0x1cf21cbc2bf1175 0xb0c1f74097812e 0x191a1ccc4c1028e)) (q (w 0x14fc46b439b898a 0x99613288dc873b 0x1db2133c26704ad 0x13d21dac2b3085e) (w 0xe4c1da4387870e 0xfe40cf83548727 0x1f4414e419f87fa 0x110c1ef43b58532))) (q (q (w 0xf0623185a68773 0x17721e7c40b11fd 0xaa420184090782 0x42e143c18b52) (w 0x10ec1e081eb0b42 0xf7e17882e505d6 0xf7c15582af079d 0xe3434342ab898e)) (q (w 0xb942e182270b8e 0x14a21e7c2f105d6 0x208412e8445099e 0xfae0a282bf040e) (w 0x32404f80410105 0xfac05780b70162 0xeb41d2866d022e 0x62c2e583a30752))))) (q (q (q (q (w 0x2a4343833b0432 0x171c258834b0b42 0x17741e787bf0782 0xf7c2d3843b0556) (w 0x89c15485a90b86 0x11a415782eb05e2 0x166c023408385ca 0xd2c05b80b1013e)) (q (w 0x24c29a84e4808f 0x974222852d0a52 0x11c2ef82071042 0xe8c1d483a5098a) (w 0x168410c818b0b96 0x171c258834b053e 0x169c15f8145044e 0xf0415585dd07be))) (q (q (w 0xb942d4843b0b86 0x20c1e782f105d6 0xbc417282eb0d0e 0x2c60a083b88107) (w 0x1efc20c80470b4d 0xa7c2d082af08d2 0x20c2fb84b50552 0x62c1d283a9057e)) (q (w 0x16a401385c7071a 0xb94175843b0696 0x1efa023c5ed05e2 0x11a402385dd0816) (w 0x10ec01382a9055e 0x11e17882e505d6 0x172a0a0c1771199 0x14d412e86870402)))) (q (q (q (w 0x10ec0928157052a 0x16a417882e505d6 0x1712100c1670496 0x440a082010416) (w 0xdd42dc87b511b6 0x102c20c85dd0162 0xaa415784690f7e 0x16a404185f70696)) (q (w 0xbac21d80270b8e 0x170c02382f105ca 0xd6441a83728023 0x9cc12c40478696) (w 0x176a041c21302ce 0x176a058c0a30156 0x176a029c053009a 0x13d20a0c05100aa))) (q (q (w 0xe343af4201892e 0x13c3eb4219804e 0x5dc0c1812c809f 0xeb41cb412d82ce) (w 0x89e10586e482ef 0x74414d817f0f39 0x212090c1210fa6 0xc72042c7b110f6)) (q (w 0x1d43ce80650f92 0x74400b801b0266 0x6e03c8640802f 0x1dfa099c1d302b9) (w 0x18c40980670326 0xf4c34280f080cf 0x7418683e081e3 0x23c42b8401d80be)))))) (q (q (q (q (q (w 0x92e1d588ec82ff 0xd5401e80310ff9 0x131c28e819f0a82 0x1e34292403d8656) (w 0x9ce1ab86ca84b3 0xd6214ac1a302dd 0x123424c85770566 0x1ed43c3888f11ba)) (q (w 0x6c40d685cf0b9a 0x1ba42018881079a 0x111c07983af0972 0x14ec3bd41ad8676) (w 0xa7e10786b48363 0x122424381850529 0x131c1ce41858426 0x1afc00186bc852b))) (q (q (w 0xe22154c2730d82 0x4ec1ed83dd060a 0xaa41cd86cc8557 0x51412686be855f) (w 0xe8c1e185cd0d32 0x1b2419d86990812 0xe3411686c30692 0xb9613986c10d7a)) (q (w 0x1afc300834b07a1 0x97413a8667028a 0x1b0c35e82e50a52 0x102429a86c1045a) (w 0xb9634c83490d92 0xad4175c3030d1d 0x11c410818b0566 0x1afc0a286010696)))) (q (q (q (w 0xe3425888090d86 0x102436286b70d7a 0x1114139833b0d32 0x14d41a486c905ca) (w 0xaa436642e58d82 0xa82154c2af05ca 0x1aea150c38d0962 0x20ac1e142a98552)) (q (w 0x55a157c4b1071a 0x1f22172c1250c1a 0x11e2178c6170382 0x67a195c409035e) (w 0x244240435785c6 0x7043ed803e86e7 0xe261d887e0807f 0xfa1dcc341100d))) (q (q (w 0xacc44a403f8a7a 0x6760ce850e8783 0x19421aac1a306a9 0xb221e7c6bb0152) (w 0x17fa164c21302f2 0x15c0ea43d18222 0xf7e00885d683ab 0xc1e18683070acd)) (q (w 0x22a211bc211046d 0x7661bb81d9032e 0xc3617182e7077d 0x17f41fd814b0f65) (w 0x4e401084fd115a 0x170a1dfc41107a6 0x2a43b28805014a 0x102c07843e1822e))))) (q (q (q (q (w 0x7dc0f3801081e3 0x14b2008c1fd027e 0x32e26984970196 0x2012078c3e301e1) (w 0x130c17443e3823e 0x99625e826485d3 0x6120eac41b03a9 0x107411b41858592)) (q (w 0x7b620181ec846f 0x4ca1f5c7630bf9 0x249c09c82890046 0x241ef402387a6) (w 0x118c09c886c8013 0xecc0ce413387a6 0x58a0cec5ef05c2 0xefc1ed801908fa))) (q (q (w 0xf4c23181390266 0x1d640ce40198046 0x67620d86928047 0xd64009820b0a89) (w 0x240448a85cf0f6a 0xa261c6834b078e 0x1ea401388850e81 0x63c0c883ee877f)) (q (w 0x223404f82da831f 0xfbe10786e2878f 0x1c621f8c0890d95 0x14fc404874b080e) (w 0x1ac43ad820f0dc6 0xfdc204871887ef 0xec40943f78d62 0xc9c01981a310b2)))) (q (q (q (w 0x140744033904e 0xf4c0cf88ff05c6 0x68e42c88fe8077 0xfba1ffc53f0c2d) (w 0x1d2c35888470a7e 0x101e404874a87df 0xca207c20f0d61 0xec33d8411823e)) (q (w 0x1b8c3d387a501a6 0xfbc263834b081e 0x11141e9840b080e 0xfbe3a0874b045a) (w 0x107e04980a91135 0x130c16380b70dfd 0x108e24682028843 0x2a432f88890222))) (q (q (w 0x2a444c87410126 0x164c29f81a6884b 0x10443982dd0eb6 0x1b8c215c11f0192) (w 0xfb4247841f041e 0x16542d585bd0bca 0x1c6415f824d0ec2 0x1d041a580af11c6)) (q (w 0xfbc0a284c307ee 0x1c62057c3f10d62 0x49c064424d8856 0x21cc16f80410c7e) (w 0x9a43af83490eb6 0x93638c824d0cf6 0x30416f83f30c7d 0x1d7c3d383490eb6))))))))) (q (q (q (q (q (q (q (q (w 0x4fc27e40c18dc6 0x19ec20a839d0baa 0x3041bd831f0eb6 0x81c12e81ff049a) (w 0xfdc1a58719057e 0x22341f886b1028a 0xfbc057807b0b7a 0x107a060c6e30e82)) (q (w 0x1c6406082bf02e6 0x51426183f70696 0x16e43da83f10d62 0x2bc03d85bd0bca) (w 0x1ac4107874107de 0x138c0bc81d8815f 0xd841d0836f0532 0x47c13a84e7034e))) (q (q (w 0x1d7c20786e30f4e 0xe8c1d683ab0cf6 0x2be3a083f1015e 0x352060c3490ebd) (w 0x1d4c012871906f6 0x101c06ac741015e 0x5ce0578753004a 0x76638c8403080d)) (q (w 0x9fc16680a106bd 0x21143b580b70e32 0x173c2e687b5092a 0x130c3d383ab0796) (w 0xd2c381875304fa 0x76445984b50e82 0xcec38c40a182e6 0x22ca050c7410142)))) (q (q (q (w 0x5ce050875b0a7e 0xaf416688170045 0x1e1c1e0889f0ec2 0x173c2e687b5092a) (w 0x12d41a5833d0796 0xf1a011c3ab0976 0x1fc15f827704da 0x10447a874b0b7a)) (q (w 0x19ec04788470666 0x197c0ab87b10336 0x106c1a58383071e 0xa74109825d0e32) (w 0x17cc37187fb03a6 0x23e05787410ea6 0x1d8417482bd0251 0x12541ac889f0482))) (q (q (w 0xf142e785cd0f6a 0xa740c2832f011e 0x17cc37181d30ff6 0x1c6420d834b0ea6) (w 0x1d041d584bb015e 0x227c16783c4811f 0x16ac3da84950b9e 0x1ef444f41298756)) (q (w 0x4a41ac82cd05a2 0xaa094c3ab0696 0x18406c8143016e 0x604170835f03aa) (w 0xcc416a82d10b26 0x1c0c3a988a7065e 0x4a41c583830696 0x1c641d581df011e))))) (q (q (q (q (w 0x2843ad80af02e6 0x1ed42de8741096a 0xb342e4402b8b72 0x1ed401582c1057a) (w 0xd2c38187530b72 0x23c094838b0706 0x1d6c0b9871903be 0xae3a084b50142)) (q (w 0xeac0158761080d 0x5cc38c87410696 0xae050875b0182 0x18605083490eb5) (w 0x47c32f88e3037d 0x1d4c2f986e3024a 0x12ec01580af096a 0x1d04030875f0756))) (q (q (w 0x5440598022811f 0x1b8c31f85930cf6 0x197c0928123022e 0x1d4c38c8129071e) (w 0x23c25a87410e06 0x28401580610ebe 0xae20c80ae8047 0x1e9c29f84290eb5)) (q (w 0x74401581630242 0x19ec31f85cf00ae 0x42408786e30f6a 0xd2c1c781111092) (w 0x1d0405780230e32 0x100c027874a8057 0x1bc400b80250b8e 0x2bc0e8875303ba)))) (q (q (q (w 0x1d2c41c80d2802f 0x1d4c01287a70806 0x9f405787410696 0x13c0cd8156809f) (w 0x5840b180170cf6 0x3ea00bc0af03a2 0x67c1b985d5065a 0xf4c155803d0066)) (q (w 0x100c3a584c7045a 0x1d4c04280250f4a 0x1d6c38c80af0e82 0x15c00b404f84fa) (w 0x13c33d810b0c7e 0x1d040578719020a 0xbfc07540178eb6 0x6d41e982ab0b8e))) (q (q (w 0x19ec2a0874b0de2 0x4340ec84030c7e 0x5c37185f30226 0x2bc38c87530eb6) (w 0x75431f40178e82 0x55c33d819b0216 0x1b8c29f81d3010a 0x7ac3a080170416)) (q (w 0x197c0118105015e 0x3543a540178056 0x100420d84130eb6 0x114200bc0af002e) (w 0x2bc00b82730a7e 0xf4c15581328047 0x1c64201874b0057 0x8c027c75b0802)))))) (q (q (q (q (q (w 0x2bc00b800104e6 0x13c13940238ea6 0x1d4c05780170002 0x2bc42a8272809f) (w 0x12ec2124061802e 0x156c3af82610756 0x5c0578273009e 0x23e01186e30e82)) (q (w 0x23c1f5813910fd 0x9cc011804f00c2 0x40200bc0af002e 0xd3c04f4023861a) (w 0x13e1ad835d069a 0x18639380170e69 0x98c08683b10405 0x28618580ec811f))) (q (q (w 0x1aea059c2a9053d 0x1af436082730006 0xb3442240b78d7e 0x17343da849506b2) (w 0x3061a583c30b9e 0x2460488465095d 0x1df4037803707f9 0x24407e8103023a)) (q (w 0x145c13c86670576 0x8b4155803d0a3e 0x100c36181b507a6 0x426785330d92) (w 0x1b340598699019e 0x1af41c6834b016e 0x1b0427486c50d7e 0x1aec15486b504e6)))) (q (q (q (w 0xe941a88850807b 0x131405b86cc80df 0x10c4195403d807a 0xd0c190806a8167) (w 0x13403e80750602 0x324054806b80c6 0xa2c3ef80530bb6 0x69c29f811f051a)) (q (w 0x54a05bc0f50ffe 0x126c3bf831d0076 0x19c26784cb1026 0x20f433987ff00c6) (w 0x14d439b871d071a 0x1ccc19d853b00c2 0x1cac09383f30a7e 0x13602680050e1a))) (q (q (w 0x7da033c38d1079 0xd0a067c45703ca 0x1d4479830105da 0x1ffc06180b9002a) (w 0x1941d180ff0202 0x88c24d8291055e 0x13540338673019e 0x14fc399833b0e3a)) (q (w 0x1cdc29d80610e1a 0x1cac09383f30a6a 0x17a00ac04d0162 0x684327807d0602) (w 0x13624d82450592 0xfa403084b10df1 0x24c29a853b0e6e 0x19cc084871d071e))))) (q (q (q (q (w 0x1be202fc0a90caa 0xfa425e8203091a 0x24c02f85190e6e 0x28c029804d04ba) (w 0x42438e838f024e 0x1cac05580b70ce6 0x5600a80a90caa 0x136124853b0531)) (q (w 0x14fc14c83370535 0x1be404982fa80a7 0xfa439b810504ba 0x94c395829d023e) (w 0x14f4124803f052e 0x122c211405f8e3a 0x1cdc082825d00be 0x1cac14e811f07d2))) (q (q (w 0xe0401f829704a6 0xfe124853d0fb2 0x4e420b814102c5 0xf202fc1d3039e) (w 0x126c01e406586de 0x1d6124803c80cf 0x9c43ce849b1155 0x2c61c7872680fb)) (q (w 0xc642bb844f0b3d 0x20b205bc7670a1a 0x12c411988490932 0xe341e685cf0f6a) (w 0x7043e4809a819f 0x47c30b829b00a6 0xbc43d8409b8a7e 0x3561ce871681a7)))) (q (q (q (w 0x1f0c0c2809b06b9 0x13d4157860f065e 0x19bc08f86170446 0x1c6c1d584d5110a) (w 0xd2c06a84c5099a 0xe3425887170a7e 0x1c3c3868027002e 0xe341ae409b8e16)) (q (w 0x3ae1d582a081ab 0x3b61c683910ca5 0xae41ed813f0b6d 0x216417187bf0886) (w 0xfec1fc8167029e 0x1a7a07dc3d30646 0x111419d8409029a 0x3fe20583d30992))) (q (q (w 0x187430f85990bea 0x42e013872a8207 0x1952089c535116d 0x342090c653004e) (w 0x227c340876b0052 0x12a068c3ab0976 0x20541b3404b8962 0x9c01541238c3a)) (q (w 0x104c39b80270032 0xb8c019819e8253 0xfa415580e9023e 0xcec06083d301e2) (w 0x82c372853f0eba 0x1d0c10c88b7004a 0x131c38d8129007a 0x9c00b84b10eae))))))) (q (q (q (q (q (q (w 0x22e4094c4130e6e 0x102c1ce87be8267 0x131c1ac82b107a6 0x9c00b84b10696) (w 0x3c4019803a829b 0xfa408283d30816 0x1d7419d83c3079a 0x1c6c0948027098e)) (q (w 0x53e39b87430432 0xbfc18d81a50035 0x209c0188049060e 0xec07f814d064e) (w 0x17d41e9840b01e2 0x17442e987b50b32 0x1c6c10c814f0b9e 0x1cdc01384c70e86))) (q (q (w 0xa543ae81290d66 0x56200dc1330dca 0xc601380170962 0xf200dc01b0e51) (w 0x82c37040f18416 0xae209802a81ff 0x22dc29980ff007a 0x34207fc11309d2)) (q (w 0x1f0c17483590026 0x182430784950f0e 0x13a400c802a81a3 0x4a6105803d0826) (w 0x98419d883901e5 0x9541f040f38756 0x444338812101e2 0x1c7c38e80f3021a)))) (q (q (q (w 0xde438587250036 0x3ce0948727043a 0xaac019835701d1 0x104c26383d3045a) (w 0x494042853f0243 0x1b54165871f0226 0x1bec3c2412981e6 0x21ac40a82090286)) (q (w 0x2d413486230c3a 0xeac09486710ed2 0x1c7426181130036 0x1b5438f82cb0e4e) (w 0x4a601e81df01e6 0x52c0dd80ad0b85 0x91c3b180a50eca 0x1b5420981290152))) (q (q (w 0x67401540ad81e6 0x1822094c2cb098e 0x4a401e8645054e 0x194c38e81130036) (w 0x1c7c1658727015a 0x342056c0f30daa 0x12c1a5838d0962 0x1a02068c0030756)) (q (w 0x11bc23582ef0f5a 0x9ac27888b7004a 0x44c00d84d501a2 0x3ce056838d0962) (w 0x20f4339811f0241 0xe3400d870d0676 0x44c23482cb00c2 0x2b4165806101e6))))) (q (q (q (q (w 0xc1ce873281e7 0x3cc04d81130036 0x2b41658061098e 0x131c1ce873e81e7) (w 0x67c01985588243 0x22141df82e30cea 0x11a41e982ab01d2 0x184263801b0242)) (q (w 0x3cc39580ad0596 0xf2079c1130826 0x1cfc36c820b0032 0x44e27480f30826) (w 0x13a436c802b01e1 0x44e089846901e6 0x2b4089810b0e81 0x6c095802a8227))) (q (q (w 0x12c427480870243 0x82c01e80ad071a 0xc09041298226 0x21d2090c0ad09d2) (w 0x239408b8765014a 0x8bc09083cf0cde 0x82c01e81290446 0x44c1c684e904f2)) (q (w 0x192a052c0ad0696 0x3f4082806d019e 0x2441d68669044a 0x9401580c1007a) (w 0xaac28f851d0a2e 0xcec1e9822d1012 0xc00d812b01fe 0x131c05286dd0da6)))) (q (q (q (w 0x12c427480f30826 0x1b608980ad071a 0xaa048c0f10dad 0x1b4048801909d2) (w 0x66079841309d2 0x9c20681cf0281 0x18401386d701e2 0x3cc05684130032)) (q (w 0x21c14282888033 0x12c426180070756 0xcc33a402b871a 0x6c01d83bf110a) (w 0xe7440480fb0a6a 0x6426383d30816 0xce38f872b09d2 0x1d04036c10b0e3d))) (q (q (w 0x83c36c40338066 0x643538033010f 0x246044803c8067 0x7940b7813d0881) (w 0xab440484530122 0x2c00280e905ce 0x8b40da81a308be 0xc00d83d30816)) (q (w 0x1b4c36a8027015e 0xcc00c84c70dae 0xc095801a8123 0x1b4c36a80270dc6) (w 0x24636b80910066 0xec413481090405 0x14ec40440a5897a 0x19ca056c09100c2)))))) (q (q (q (q (q (w 0x6c01d883d0822 0xf4c205822d003e 0x131c14a87330676 0x1c741c6801909d2) (w 0x3341f940af8066 0x1e41a940c18a32 0x1c94081831b05fe 0xc9c01b83070d46)) (q (w 0xec07480030d02 0x14d400288b10036 0xe7440484450476 0x2bc1e9840b045a) (w 0x2440198019098e 0x1a5a01bc0ad09d2 0xc34337835502d6 0x2214193882705ce))) (q (q (w 0x1400d803b01d2 0x8b4404823b0a6a 0x6426383d30816 0xcc04d846909d2) (w 0xce261885a8037 0xdc385801b0e19 0xf200dc0ad0122 0x1354047403783ee)) (q (w 0x6c00c80e28077 0x3c00680088033 0x1b5401386d68013 0x3e28d863c801b) (w 0x188427882670a19 0x135425e80070c26 0x16ac3c385b304ca 0x46c29f80d28037)))) (q (q (q (w 0x23e15580e880f3 0x2461a5838d06b1 0x2b601383f5002d 0xe72057c2470079) (w 0x4b41ed40cd898a 0x235c20a84a50b6e 0x203c36340cf8032 0xcd41d483c281a7)) (q (w 0x1be1c2806e81c7 0xea054c0a90079 0x79c01e403b8972 0xdd400982ea81e3) (w 0x125404881590782 0xd2c2e785cd0f6a 0x185443340f38962 0xf207dc4b10b6a))) (q (q (w 0x7ac0f440fd8262 0x40e1b6803c81ff 0xf2085c1f50079 0x8e401e411383f2) (w 0x46e122803c822f 0xf2090c1fb0079 0x28c01e412983fa 0x2ae055803c8147)) (q (w 0xf2095c1370079 0x8fc01e412d83ca 0x4ce09c803c8263 0xf209bc13d0079) (w 0x11fc01e4139827e 0x4fe241803c827b 0xf20a5c8e70079 0xfcc01e414d8aa2))))) (q (q (q (q (w 0x546460803c829f 0x96a0a9c8c90079 0x23e401e415983d6 0x5ae0d3803c82c3) (w 0xf20b9c8ad0079 0x1bac01e418191e6 0x3be077803c833b 0xf20cfc1cf0079)) (q (w 0x8f401e41a18f9e 0x6962a5803c8347 0xf206dc0db0079 0x210c01e41a789fa) (w 0x6ee228803c836b 0xf2008c0110079 0x14c01e41bf91ee 0xfe01f803c80a7))) (q (q (w 0xf200ac0150079 0x1f401e405f80be 0x136026803c80fb 0xf20e7c7df0079) (w 0x7ac067403d8182 0x33e00c87208183 0x14ec39b87d50505 0x1b1c132817e83a3)) (q (w 0x9c396417f888e 0x4c409041d9819e 0x54c1ee4121825a 0x8bc25884f48263) (w 0x124424c83d083bb 0x79e093806483cb 0x44a00bc027002d 0x1fcc0ae4027894e)))) (q (q (q (w 0x50409e41e982c6 0x7ae274820b033e 0x31405f803505f9 0x18a40af82c9014e) (w 0x5040b181130216 0x19cc105819f0266 0x12b438e838d0076 0x1cac00c872d03d6)) (q (w 0x13a436b85410836 0x82c0dd403b8a12 0x19ca01dc6d70076 0x44407c828704be) (w 0x3ec32a82150b16 0x24c06280a902de 0x52411181790592 0xd40a881530352))) (q (q (w 0x4f40b1815f0072 0x67c09981410c52 0x13a400c838d0832 0x82c38e872b0ef6) (w 0xee36b803b0faa 0x1cda053c2610359 0x1cbc08880a7031a 0x29e00c872d0dde)) (q (w 0x3ee32a81330369 0x78c399870d014e 0xe3c07d40a78e56 0x1b5c105872b014e) (w 0xee38e803b0e6a 0x13c0c385bf0731 0xe9c1d7801b08b6 0x24340698431085e)))))))) (q (q (q (q (q (w 0x1cdc19d8403088e 0x1dec1ce85350e66 0x1c7438684b1071a 0x1cb4377872f0126) (w 0x29e01d872b0032 0x88c02781ef02e5 0x1dd42f184f50732 0x116c0c3861b0c3a)) (q (w 0x10bc1d383af0036 0x111c48680d30862 0x100c258838d09aa 0x1c7438687370676) (w 0x1dec1ce85350e66 0xec39586ef0e5e 0x6e05380190e5a 0x1cd2027c2d903d1))) (q (q (w 0x6e01d801b0362 0x10b4084861909fd 0x1f0440184710caa 0x187c31081a90bea) (w 0x111c19d891f0ac6 0x128c00c872d0806 0x1cac26283e90e1a 0x14ec072867304d2)) (q (w 0x29e00d87d50076 0x29e05381e30e65 0xcbc3ce883d0ce5 0x1c740c28135071a) (w 0x106c3fd829d009e 0x1cac00c81d30a7e 0x1cd400d87d50076 0x90c30d404f814e)))) (q (q (q (w 0x93c15881870446 0xe9c1d783d908b6 0x34c21684310ce6 0xe3417b8793107a) (w 0x106438e808f0962 0x1cbc38684030676 0x1354252803b0dde 0x111c39580a70e6a)) (q (w 0x64396804f0e66 0x6c265801b0faa 0x17c1a08732809f 0x9a41c886830712) (w 0x17c053873480bf 0x195431b867307d2 0x4140928127023e 0x12dc3ea84c5009e))) (q (q (w 0x6e395803b0036 0x6c01f84370181 0x6dc2b1403b8a76 0x13e20284470682) (w 0x13c399803b1169 0x6c35285090e56 0x22d201dc0190e5a 0x9a401d8637024e)) (q (w 0x1cac1d8801b0d4a 0x74404480748077 0x6c45e404f8036 0x1cd401d804f00bf) (w 0x1cc07381188077 0x1ed43ba837f0586 0x112c224881b0abe 0x220c02485d90b9e))))) (q (q (q (q (w 0x12c438683cd1102 0x13e0db8341080a 0x3b406680738e66 0x49c32a86370e3a) (w 0x6439686ef024a 0x41400d86a50e56 0x29e00d84f2811f 0x23e01d808f00bd)) (q (w 0xee41e4833d0135 0x49c32a86370722 0x3d41f48105024a 0xec3b986210f82) (w 0x22f4395808f0e6e 0x47c02f403b8036 0x1c7201dc03b0ce6 0x5ba02fc72b071a))) (q (q (w 0xa740a6819506ee 0x13401f8075002a 0xec00d819d0a76 0x1ca01fc0a70dae) (w 0x1a9400c872d0dde 0xfc39a805f0036 0x5431b810f0e3a 0x13605386d70e56)) (q (w 0x26c39b84330ce5 0x134234806507fe 0x1cd402f803b0e56 0x1b5c00a8637007e) (w 0x1a406e4015814e 0x1ffc173830d00fa 0x133c05280e90ce6 0x4409c813702de)))) (q (q (q (w 0x4a40e7805f0e56 0x5401b812d095a 0x1cdc26a853f0e66 0x1cd405386d70a6a) (w 0x4a409683b5007e 0x1b5c01d8015006e 0x20a43b94015814e 0x1e7439b867309aa)) (q (w 0x13611187350106 0x1ccc31b810f009d 0x12c40268053029e 0x6439686ef0e3a) (w 0xec00d86a50e56 0xfc39a805f01c2 0x1b5c00a811b00ce 0x6bc0bf404d814e))) (q (q (w 0x95c48684730672 0x1b1c11883a704ca 0x182430887870bea 0x1cac377872f09ea) (w 0xfc39a84d500be 0x1a942028737088e 0x13e00c872d0036 0x1ccc02784b10e39)) (q (w 0x62402685350a7e 0x1cd400a822300ce 0x22405386d7007e 0x73414e40158036) (w 0x14fc08180af025a 0xec00d87330112 0x5432a80a70dae 0x9b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530676),(1,4686035998007800537161),(3,67),(4,131956026753228),(6,16980115520),(7,1080943082923106385),(8,846758102799622196),(10,704541),(11,8322211925),(12,231),(13,1384534),(14,8560063959507563290756),(15,17114661057),(16,127558516768917),(17,76774353566371074312159374),(18,9482387620504831451221),(19,135800693096500),(21,38388006895679902000357404),(24,1531277205459083284),(25,1540284404713824287),(27,103366039601204),(29,1318998),(30,9445881489757880590388),(31,16979247156),(34,4685981958111276752969),(35,2353039319605706712966174352154692),(37,38388006967742993730805780),(38,917590),(41,1085473625820364852),(45,1376296),(47,8389369942),(48,2064508),(50,1148550409083945012),(51,106115557081140),(53,72542043151455058268397703),(54,2072672),(55,37783285731457754636795936),(58,139101174472756),(60,132504104460445),(61,12618036868861838139414),(62,869299742114480180),(66,1153027618821628061),(67,12885688361),(68,1376309),(70,15237506058024617820201),(72,102763306875732796166021188),(74,140200551743647),(75,14647097636781151133702),(77,12952928328),(79,262470492295739760873408970758),(80,66800715545543184231907476),(81,10000425012),(82,4686022487209253527581),(83,704577),(84,10537312308),(85,10000310324),(86,12544308435513730375700),(87,106115556941876),(88,1134975282328608797),(89,111225787599515054718165033),(91,34894767858756870447681650797276955995298635137068),(94,10604437637),(101,59488125434957518210115935308151054406),(102,17114734785),(103,835668),(104,115154870354300233455427669),(105,314474553079777631738687881296),(106,102763306875732796031778836),(107,9371648620261259255829),(108,15089819494550180372486),(109,95668518756404),(113,12987016787981905879119),(116,9298240004618700030084),(117,38388006895679902000087060),(118,85770296369245),(119,990898031430942772),(120,12013690932),(121,58654720877684291098135415019857846338),(123,9445881516150320775343),(126,95119098552372),(127,102266595065909),(129,106114818744372),(133,103366039732276),(137,97867541938228),(139,106115557187636),(141,106115557072948),(144,842263300809064500),(145,1724930340168450070),(148,103365100077108),(149,92919806599220),(150,12550823988),(152,1044942876696543284),(153,11342749748),(155,11611185204),(156,11074052148),(159,1148557006153711668),(165,9445818439363969941556),(167,9445602264931716177972),(168,124807187562548),(171,1153027619291512989),(172,1135011021691519029),(173,103669226170917107970375688),(176,9445602206650351206416),(178,311992928795602618697247981598),(181,1153027618150424628),(182,21104030014092485154287792777045868585),(183,12483674284),(187,279805582297411222430007156758),(189,1918587496001439842308),(192,8043649714779698905140),(194,9445818460806795747517),(197,279805582297442758076450619465),(199,108203214755541697383882799),(205,1153027619224346784),(207,11342602292),(208,135802303709236),(209,9408623198495705374772),(210,9445881489758484693044),(211,135805256630324),(217,1080990367291875392),(221,17181253684),(223,137999716352052),(225,126035018231857714398117941),(226,106389051217826614903824401),(229,106115355779217),(230,132504104681649),(231,12617670708),(234,132502493905041),(236,16980426854),(238,114852565098897936763854877),(240,111225344837137533896097839),(241,2072817),(242,4612122919273859915805),(243,1148550409083822132),(244,8560325174884228735140),(246,124826276857168573095288894),(249,38388006850641155605127190),(256,14020088509750999482428),(257,314473646569853338256736239648),(258,2555846082366163931527589801771038),(259,31133049957880832490545174),(267,47152719200480902137946165),(268,9371513496330056687701),(269,14093884498192559169598),(271,17180704864),(272,628940642424308740978065457294),(275,139650862661685),(283,32945590051500394952376348),(288,1540278906820042759),(289,15385147560759206117436),(293,314474553190431071833931874336),(296,3579082729299630088221),(300,42540468498610616544782824195403022480),(311,140200686117036),(316,3579082729299630366751),(317,128452537766629506290098193),(320,38388006895679902000398401),(337,257522661221316976362442244127),(338,131956831232041),(343,37783433305411993446514748),(347,1459208065542299652),(356,12819341489),(363,14966956190),(368,15053020595190753755202),(370,1153061705292841117),(377,12885688373),(378,1035907085978312785),(380,314473646385412919117069566022),(382,57430950143215849929097358),(385,1787976885251268612),(388,13577884560991651110985),(392,1148557006153785503),(393,13577312602189103489072),(394,569500176396993275797858607186),(395,14093884496544566927454),(399,38386604875566957466009631),(402,7748766872050519959116362566647870),(404,108203214782563847118676038),(409,1540300897388240927),(419,16107839632),(420,2089201),(432,1153061705292841119),(433,77378373745327715474776224),(436,1711436585126035516),(440,12544308439912179998740),(442,12618036865013211799574),(445,4685981958111478079561),(446,37783470270965980770877486),(447,517249969260299925194123394567616422330397),(451,114852565098911131306205244),(457,940937193163764750515459170377),(459,279805582297442755326731616278),(461,17114341545),(462,16510755009),(463,16913244316),(474,9445602263833949544608),(476,106389641527148872808505361),(487,81918448533532),(495,131951194325124),(497,869287647486574727),(500,139648580722783),(528,31435871780660140451348487),(531,314474552969101674194794111049),(532,106390158108042179981795401),(540,132506319167657),(542,106115355779241),(586,3383639),(592,87421308928096),(649,711654512695975969),(659,1153061706366836926),(660,1153061708313116862),(675,1787965337157812228),(676,314471832406338143370275766292),(681,37783433354950489835978772),(682,3547445),(683,29319919505397767626555423),(686,2535556245424471096730552237522982),(692,2576128491667288936085707345477676),(693,111225344864159680946511889),(694,3350817),(697,1783483730447679532),(698,1842030525603495980),(700,1908776),(702,99136086640974748803276808),(704,38388006841633956014825492),(706,14020088509750529450013),(718,3514697),(724,80273342496840),(727,12544348966810663755796),(729,3514709),(737,80273342496852),(738,864771401797632064),(741,1143994578694602878),(749,80273342496854),(750,1035908187637710950),(751,287233222348656069942127542292),(754,3481959),(758,80273342496864),(762,3481969),(771,126455716831366),(779,9445818439364976574623),(792,38388006945224996063715360),(817,15237479035876493942854),(818,314474553264276597673174990880),(821,314474553264276597673174933536),(839,119687567288493311217205314),(854,12544348983853698424900),(872,86869942108223),(890,314474553264218049228617269280),(896,279805884528888644087987830792),(898,15237474523479968129046),(900,99135754491495030974652433),(920,111225344837124888237309997),(936,111225344855152482161532945),(944,12618036868861838114889),(954,3416445),(955,309520072655047512638869700640),(957,17181884585),(963,3383679),(965,38388006981251043833643039),(968,1540278907021344799),(973,1157551556527964224),(974,106115691282591),(977,1720444885033213983),(980,106113677393950),(986,3416405),(989,15200554017583746646048),(992,3514721),(1000,105015844151461),(1006,12986944727638283100177),(1009,81919253839900),(1019,3383655),(1021,9445818439365110866080),(1023,83021986971678),(1024,83021986955294),(1030,141295700574272),(1036,1148557006153785504),(1040,272378244514514778272773226518),(1044,14130768977492932526140),(1046,309521886338924839761984585760),(1049,12618036865013211799571),(1054,4686035998008136040479),(1056,3514711),(1058,1540282755446382662),(1060,12544222866021097578525),(1064,292183169190877664491053039648),(1067,38386973855493775927328800),(1072,1873612350461542432),(1081,99136086609449551411879944),(1083,14610298737421724516418),(1086,14020088509750529646652),(1094,3481929),(1096,79172421296209),(1105,1080990362929848404),(1106,131948912369735),(1119,67102393539577835217404039),(1125,77380661420849018577494191),(1162,292183169190877664491052728342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2582557 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x22fa00dc01b0111 0x19cc3ff83a300fa 0x1c3419d883d01a6 0x4409c813702de) (w 0xec39580190e5a 0x4a4081812d009a 0x5432a80af0152 0x1cd402f80a70dae)) (q (w 0xb92008c01b007e 0x4439b853506c6 0x2bc054812d0252 0x5432a801b0206) (w 0x4601d80a70dae 0x560df802704b1 0x199200dc1ab03c1 0xd9201dc3ab088e))) (q (q (w 0xb1424a87f70652 0x77201fc3a90892 0xac00b404d872a 0x13e08e806a8057) (w 0xe1a02fc003002d 0x2c432f406989ae 0xd043ee406b81da 0x20e022870e80e7)) (q (w 0x1d42047c13300b5 0x58c02d40a7867e 0x2ac09c81288163 0x30605781288157) (w 0xda06ec1bf0a49 0x2a406040e1895a 0x28c07881128183 0x3e448800e8147)))) (q (q (q (w 0x197433c80a50eb9 0x1c2c1c7865081cb 0xa6409687d081cf 0x4940608103053a) (w 0x3ee1a582508183 0xda081c4b10495 0x232c14b41198956 0x14d409b826f02de)) (q (w 0x4a408c81a1025a 0xeb43384119806e 0xdec38541338e3e 0x44067871f026b) (w 0x5c08c8729026f 0x4400b87250022 0x13541c880e4827b 0x3963ae873f0cba))) (q (q (w 0x50600c87a30ced 0x18843e080ed0851 0x506008837b0282 0xea0a6c0190e21) (w 0x19bc32881090722 0x50400884bb029a 0xedc04187388077 0x4401d86750032)) (q (w 0x198410c80fa8077 0xec39487430cfa 0x4f408c801101ca 0x37c05080ee8077) (w 0x2ac26780e905ce 0x38401b81cf025a 0x14ec01d80c1024a 0x3a201dc03b0182))))) (q (q (q (q (w 0x324016807d0046 0x133c05583df0176 0x4b407883b50a76 0x38401d811f006e) (w 0x80a011c1190252 0xb626a83e900d6 0x8e01181a10739 0xa42b980990a8d)) (q (w 0x5d40c88211046e 0x215c48a8081083a 0x3ac318866b0206 0xa61c6834b0dea) (w 0xde24a833d0f75 0x194433780e704a1 0xaba01dc34b0e1e 0x56c03d407d801e))) (q (q (w 0x87c05a8049028a 0xec03e86750c72 0x1741878009077a 0x134c27183d50746) (w 0x14a4097813907ae 0x66400a8259068e 0x6a414781c10396 0x1d41cf81170446)) (q (w 0x7c20084c5015e 0x16c08d826f00ce 0x22342be873e8013 0xafc1ba85bd0692) (w 0x18e439c80b50092 0x64008834b0cea 0x176093801f0802 0xafc1d686630f75)))) (q (q (q (w 0x189c024870080f7 0xc5415f807b0cf2 0x2bc02e80ed001e 0x641a5807500c2) (w 0x41400f84010022 0xa6c066803b024e 0x4402d800906c2 0x9bc03a8061015e)) (q (w 0x260dd80230236 0xee16b85270689 0x12141ea802701b9 0x79c22c80f70076) (w 0x8c08d806704de 0x45c0e68361003e 0xe5c38540278046 0x1c9405a8011019e))) (q (q (w 0x4438f81330ce2 0xd8414d81050077 0x24013811b04de 0x41c31c405d8046) (w 0x1ee28986750cae 0x72c01380af0076 0x8c004805d022e 0xda4071837e8077)) (q (w 0x2c02c407d8722 0x200406480f90302 0xec07a83bb0272 0x6640cb80150a52) (w 0x174147843d0396 0x24033826f004e 0x2601181170236 0x17343c38317019d)))))) (q (q (q (q (q (w 0x3b426a83ab0772 0x4432987290c6a 0x1c7c03a8061015e 0x1ce40b6870e802b) (w 0x6a421e805b0032 0x19d43d4879d0536 0x1cec32b83950f16 0x88c00880070e86)) (q (w 0x12c408b811b015e 0x1d40308009002a 0x34427a40278046 0x12c402cc4d50077) (w 0xc0c48a405d871a 0xc400985730752 0x13641be84c30862 0x20b43bb87b50486))) (q (q (w 0x1cc1a0810f0b9e 0x1743ab86610c82 0xd2c2588027071a 0x88c0088007002a) (w 0x2403a8061015e 0x5601180670312 0x9e33082510cf9 0x9c26a88290435)) (q (w 0x12c41a5838d07d2 0x19d41ca878a80bb 0x12c402e87430cae 0x424261802c80bb) (w 0x206329872902c2 0x53c12e805d0e3e 0x54038812702d6 0x18405782230022)))) (q (q (q (w 0x56004802300ea 0x53c38f825d0101 0x184057801102d6 0x1c4004802300ea) (w 0x97402e4071824e 0x88c07281d70536 0x8c03a8061015e 0x1c409380150012)) (q (w 0x1cfa038c16b0022 0x1e74029875d00be 0x46c00880818136 0x47c00a80090046) (w 0xa6c0e087248107 0x47c04180670f3a 0x20e00a80230236 0xfa401486d10059))) (q (q (w 0x19f401b80328053 0x3b401487290c82 0x6ec02d402987d2 0xd2c13480b5040e) (w 0x1d0c38f86750e72 0x6404d84c30052 0x54038808300f6 0x44003827d0012)) (q (w 0x8c03a8061015e 0x88c02e871e8013 0x142403a8061015e 0x8c008867504d2) (w 0x5429a8742802b 0x14d400440158012 0x19c426a80a48053 0xb607687290ca6))))) (q (q (q (q (w 0xd2c2588059004d 0x2bc11180ed005a 0xa4011807500c2 0x39200ac011002a) (w 0x18405780150a7e 0xa4004802300ea 0x33c213870a802b 0xec04040279146)) (q (w 0x88c15280270962 0x4426a82930236 0x16c004853f0032 0x2bc03a806101da) (w 0x9e0118509002a 0x30c1ef812b02c5 0x67c1ef40298172 0x133c01480c900aa))) (q (q (w 0xa4429f802707c6 0x5401180090526 0x1c6c2018000802b 0x20343cd87570eba) (w 0x9f400c85350a7e 0x1c12013c0090022 0x1f434786090606 0x11c07982b3056a)) (q (w 0x62438d833b0aba 0x19c0a2834b0962 0x1d5c33087290eba 0x14d429f80ed0f36) (w 0x54013805b0032 0x88c008800704fa 0x2403a8061015e 0x23430440158046)))) (q (q (q (w 0xe5400084f500b6 0x100c15f871f0962 0x1cfc22384d50e1e 0x14d429f87390e86) (w 0x18411180110032 0x195c39d800900ea 0x2601180af002a 0x43c029825d0de9)) (q (w 0x2943388161023e 0x78c030806b09aa 0xdec1d587250a7e 0x1c2c3f184bf0152) (w 0x5600480110e3e 0x12409f806b0e01 0x1c9431a805b021e 0x314032803d034a))) (q (q (w 0x1ca4406801f0802 0x1c7c38582bf002a 0x2a4008827d0fc6 0xc0c43b40158012) (w 0xe9415982b50612 0x11c2ef803f0bea 0xcec2d585b10316 0xd2c25f803101da)) (q (w 0x100c23480170962 0x16c413d86388047 0x4056803d00b6 0x8c39d86570e86) (w 0x24c00382bf0806 0x5400b84b10152 0x1ca000c0090022 0xf43da86330b9e))))))) (q (q (q (q (q (q (w 0x1c6c38780e70b5e 0x2a40498001079e 0x541a580170012 0x97405b40018022) (w 0xecc21782990f0e 0x88c11a82290b56 0x160405680450aa6 0x1cec32b870f072a)) (q (w 0x1c00084d50096 0x12fc00480a90126 0x5400b84b10696 0x63c05b40018022) (w 0x10bc2b487f70f0e 0x8d411485ab0766 0xafc02284030aa6 0x1c3c1ca8581015a))) (q (q (w 0x1354025873b0cae 0x5c258834b097e 0x6c2c285748047 0xacc170805b0166) (w 0xea401285f50c26 0x16c42d98047074a 0xc419d818b0806 0x1d5c33082190e36)) (q (w 0xd2c29a80230e86 0x200dc0170962 0x24c003801b018a 0x4400a80090152) (w 0x6e07685488003 0x1e72011c0170962 0x1ea4013c0530296 0x12543b083b70cea)))) (q (q (q (w 0x195c39f80ad0b56 0x2405480930046 0x5400b84b10696 0x44000809b057e) (w 0x1d0c06280648047 0xa600080090e7e 0x1c22016c0c50011 0x100402d863d001e)) (q (w 0x7c0d2803d00ca 0xb42d8888d057e 0x26c00480930062 0xa400880150002) (w 0x9c3ae400f8046 0xeb4016800f0cfa 0xc42d584950ec2 0x2404980230052))) (q (q (w 0x26c00880150696 0x6c3ae400f8002 0x3c29f85350e7e 0x24c000809b057e) (w 0x5c25880090152 0x16a000c011002a 0xc388400f80a2 0x76403087210007)) (q (w 0x6400087390022 0xbd43ee863a802b 0x1e6c3a680c5007a 0x1ed42e78739002a) (w 0x1842588395015a 0x640ec87210cb2 0x2404980a90002 0x224000c27d0022))))) (q (q (q (q (w 0xadc04840098736 0xce406c87b50b22 0xc5c06982c70c36 0xd2c25a837b05f2) (w 0x2741d584d5071a 0x21406b40158096 0xc0c04485df004a 0x11c15982b510ee)) (q (w 0xcec1d283a907d2 0x12d4003818b0806 0x1c6c3ab834b0002 0x240008007002a) (w 0xc3a64015871a 0xe0048019002a 0x614320832f0389 0x66c3fd829d03aa))) (q (q (w 0x74c06b8157024a 0x2242ef85cd082a 0x19f43b080b5092a 0xd2c00084b507d2) (w 0x14fc00c805f0e9a 0x7c409781e8802b 0x2242aa841b03a6 0x88c0ac88490b6a)) (q (w 0x1e430b866101ae 0x1d7429f8015023e 0xe34001809b00be 0xd2c27484b50032) (w 0xe00081df0012 0xc92004c0090e86 0x179431083e707ca 0x16e42de88410386)))) (q (q (q (w 0xccc1db8269063e 0xafc26181df0696 0x94201873e802b 0x6439c808500f2) (w 0x5433a82170e76 0xc00080190e72 0xc387800909aa 0xe00880010112)) (q (w 0xc004c0170021 0x33c09a80108007 0x6e0018136802b 0x19c409981050aad) (w 0x33c15f83111032 0x1ca4385833b0022 0xc030871f0036 0x1c9200dc0010112))) (q (q (w 0xc030801b03c6 0x47c3ce829a8037 0x2d409187a2803f 0x10e40e9801f0ce2) (w 0x1c7c1d5820d00b6 0xe741a484a50e52 0x1c9429f8011057e 0x33c00d80010136)) (q (w 0xdec394401b8006 0x33c3bd870b098a 0xc38f80110036 0x7c09a880c803f) (w 0x33c13e80110e3e 0x4044801b0006 0x6e0af805a8007 0x7e088810d0c85)))))) (q (q (q (q (q (w 0x1841a5822f0b01 0x8e38f806d0e56 0x1ab2012c281002d 0x12c403440278962) (w 0xb625880d48053 0xe4a018c1470841 0x124c06540338962 0xee20d805a806f)) (q (w 0x16a01ec1c700b5 0x3f402d403f8392 0x12e0de805a808b 0x16a028c05700b5) (w 0x52402d405380aa 0x15e09d805a80ab 0xf7202cc15d00b5 0xd242e5405b811e))) (q (q (w 0x16a42e182bf004a 0x17741ef85db0bda 0x9600185c50032 0x17600c80030db5) (w 0x19601f804b02dd 0x19e05d80b90049 0x44a034c003010d 0xc179406b811e)) (q (w 0x2a4011865680e3 0x181c00d40238126 0x128402b80738162 0x82c03540758176) (w 0x82c047406b8116 0x1ac01280390036 0x2fc2bc8075017a 0xc36c80190186)))) (q (q (q (w 0xb6c158813080d7 0x50c00d8041018e 0x1cfc04784030546 0x22342bc83490416) (w 0x1e440f985bd0e86 0xafc00186d9016a 0x5c00c87390e1e 0x1d633a871f0696)) (q (w 0x1e601d803f0161 0xf6c02d830501d1 0x5a425680ff0af2 0x2e00780790016) (w 0x2c40bc820b0215 0x554007800b0af2 0x1b400186d90032 0xfc02c400b82ce))) (q (q (w 0x4c0bd403f8076 0x9c1b8804d0456 0x814225837d0052 0x9042b580a70626) (w 0x12542fc8033108a 0x16542ce87b50eea 0x6e419f82dd0b2e 0x1442f6863900fe)) (q (w 0x1cec3798041001e 0x3d4258834b057e 0x1ce4387840300ea 0x5c00186d90032) (w 0x15e400d40138e3e 0xfc39f8013004f 0x195a009c5090016 0x7b406d8609009a))))) (q (q (q (q (w 0x98401f873f0416 0x1b6400c87390016 0x13540b3870f0006 0x1c7c00b80130e86) (w 0x4e2bc84d08017 0x3c40b780550049 0x1b640118113025a 0xc36c820b0006)) (q (w 0x31417e40238016 0x5bc09681130216 0x17b2014c055006a 0x25410580290146) (w 0xc36c80230e86 0x2e005807500d6 0x28c012800f004d 0x23a005c0710016))) (q (q (w 0x15c005c00b00e2 0x8c2bc80728047 0x64005800500a6 0x114058400b80d2) (w 0x16402a802f02de 0x9e02980248047 0xa60be81830161 0x1cc2005c00b0e55)) (q (w 0x11406d402f82e2 0x8c01380b08067 0x2a406d81210096 0x8e04780a30076) (w 0xb2013c0330345 0xe343da877510fa 0xbe0178164805b 0xf32010c1510041)))) (q (q (q (w 0xce1698049022a 0x7c32581090cd1 0x1b641c686e2803f 0xe34392403b8daa) (w 0x27c023403f8eb6 0x40401e80948083 0xf608e8063009e 0x4441c881e510a1)) (q (w 0x1260018226808b 0x1b92025c0030db9 0xc36a404d8006 0x14600186e0809f) (w 0x82c0088017009d 0xe00186d280ab 0xc43ba81ef0401 0x177c1b580970b72))) (q (q (w 0xd2c15f84b30606 0xacc15a868f097e 0x100c1a580470316 0x12c02e833b071a) (w 0x2c0088003009e 0x82c02a84b3000e 0x13a018c20b00a2 0x17c02440558416)) (q (w 0xc41a480550022 0xc610580030016 0x5da024c15107b5 0x1ca02ac0b5021a) (w 0x1bd2012c02500a6 0xeac130802b0222 0x122015c017071a 0x23c05881790052)))))))) (q (q (q (q (q (w 0x2439240298062 0x194a024c06103c6 0xafc1d58023008a 0x13c3858729041e) (w 0xc41a48011019e 0x17c015800280a7 0x88406281128057 0x6c0328035025a)) (q (w 0x3c05d83a30162 0x28c3308025008a 0x130c000808f0046 0x1054008871b057e) (w 0xc400c83490e9a 0x13413c867d041e 0xd2c1c683490056 0x4402484c300a6))) (q (q (w 0xf41d180448047 0x9c0ed865d007b 0x2c4014801b0326 0x3c2a0867900ce) (w 0x13441a58279000a 0x69c00888a5004a 0xfc04785790146 0x124028827d09d2)) (q (w 0x1c9400c87490982 0x14410780310046 0x8409440238046 0x33c1bd871c8043) (w 0x14bc1078012807f 0x1c2c01f8729098a 0x194a009c04f00c2 0x64c01381db007a)))) (q (q (q (w 0x2c4014801b0ce2 0x3c15f80551002 0x28c0128011000a 0x11a400c808f0af2) (w 0x13c13e80cf0982 0xc438580230026 0x13c00a8729041e 0xc401040138046)) (q (w 0x260048012802b 0x314016886100ed 0x7409681130126 0xd406d816f03b6) (w 0x2c4014801b0326 0x28c0128005001e 0x8c13e84690032 0x15e4047838d0962))) (q (q (w 0x15e400a82230062 0x241078031011e 0x15e400a40058026 0x7a004c031011e) (w 0xe406d816f05fa 0x6c1648193006a 0x9400780b10052 0x23c2bc80090146)) (q (w 0x5601881050032 0x16002827d041e 0x20b41d187f7006d 0x12c442882c90b9a) (w 0xafc01d80b1079a 0x3c2a080170696 0x1344008800d0446 0x240d380a3004a))))) (q (q (q (w 0x174260808f0af2 0x4c00c80010366 0x1423480030676 0x20ca004c0310046) (w 0x10c2e68041092a 0x1bc38083cd0752 0xafc01d84b110a2 0x4400680170696)) (q (w 0x174260804b0012 0x4c00c80010366 0x1423480030676 0xca004c0310046) (w 0x1734439802f00fa 0x6443ba888d0bea 0x20842dc85bd092a 0x15b41818375040e))) (q (q (w 0xad415982e10d1e 0x11c1d483ad074a 0xafc01d84b10316 0x3400b834b0056) (w 0x2400a81450022 0x400181b30676 0x8c2348019000e 0x174260804b0026)) (w 0x58031000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h76 h81 h91 h108 h114 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u76 Z2259 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2265 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2268 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2269 76) 108) 124)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2582557 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u28 (R u27 Z1347 27) 28),Z2647,Z3854⟩,⟨(R u1 Z408 1),Z1609,Z2907,Z3983⟩,⟨Z775,(R u101 Z1935 101),(R Z3206 u122 122),Z4096⟩,⟨(R u85 Z1108 85),Z2329,Z3579,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1496,(R u37 (R u21 Z2719 21) 37),Z3885⟩,⟨(R u76 Z486 76),(R u37 (R u1 Z1666 1) 37),(R u57 Z2929 57),(R Z4022 u100 100)⟩,⟨Z811,(R u101 Z1986 101),Z3247,(R Z4117 u106 106)⟩,⟨(R u85 Z1169 85),(R (R Z2381 u106 106) u112 112),Z3663,(R u85 Z1169 85)⟩⟩,⟨⟨Z141,Z1533,(R u114 Z2798 114),Z3917⟩,⟨(R u108 (R u76 Z598 76) 108),Z1774,(R u57 (R u27 Z3014 27) 57),(R Z4041 u112 112)⟩,⟨(R Z930 u81 81),Z2031,(R Z3314 u112 112),(R Z4139 u112 112)⟩,⟨Z1217,(R (R Z2430 u107 107) u112 112),Z3724,Z1217⟩⟩,⟨⟨Z300,(R u27 Z1560 27),Z2851,Z3960⟩,⟨Z671,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z4075⟩,⟨(R Z1040 u92 92),(R Z2143 u44 44),Z3410,(R Z1040 u92 92)⟩,⟨(R u57 Z1245 57),(R (R u114 Z2593 114) u122 122),Z3786,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1367 27),Z2666,Z3873⟩,⟨(R u65 Z443 65),Z1634,Z2911,(R Z3995 u106 106)⟩,⟨Z781,(R u101 Z1939 101),Z3211,Z4102⟩,⟨Z1129,Z2336,Z3618,Z1129⟩⟩,⟨⟨(R u1 Z103 1),Z1510,(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨(R u76 Z497 76),(R u101 (R u65 Z1692 65) 101),(R u121 Z2939 121),Z4027⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1997 101),Z3261,(R Z4123 u106 106)⟩,⟨Z1182,Z2387,Z3680,Z1182⟩⟩,⟨⟨Z160,Z1539,Z2812,Z3944⟩,⟨(R (R u76 Z612 76) u92 92),Z1788,(R u121 Z3036 121),Z4046⟩,⟨Z968,(R (R Z2063 u100 100) u112 112),Z3322,Z4150⟩,⟨Z1221,(R Z2459 u64 64),Z3752,Z1221⟩⟩,⟨⟨Z343,(R u27 Z1572 27),Z2859,Z3966⟩,⟨Z701,(R u101 Z1892 101),Z3158,(R Z4080 u100 100)⟩,⟨(R u85 Z1062 85),(R Z2193 u44 44),Z3447,(R u85 Z1062 85)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2615,Z3810,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1449 21),Z2680,Z3877⟩,⟨(R u65 Z450 65),Z1647,(R u57 Z2917 57),Z4006⟩,⟨Z793,Z1958,(R Z3235 u64 64),(R Z4107 u100 100)⟩,⟨(R u21 Z1144 21),Z2345,Z3641,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1518,Z2768,Z3904⟩,⟨(R u27 Z528 27),Z1712,(R u57 Z2952 57),Z4032⟩,⟨Z920,Z2016,Z3294,(R Z4128 u107 107)⟩,⟨Z1197,Z2392,Z3712,Z1197⟩⟩,⟨⟨(R u76 Z175 76),Z1543,Z2823,(R Z3949 u100 100)⟩,⟨Z645,Z1830,(R u124 (R (R Z3100 u92 92) u122 122) 124),Z4066⟩,⟨(R (R Z983 u81 81) u91 91),(R u57 Z2076 57),Z3331,Z4155⟩,⟨Z1225,(R Z2511 u50 50),Z3760,Z1225⟩⟩,⟨⟨Z353,Z1587,(R Z2880 u64 64),(R Z3970 u106 106)⟩,⟨Z722,(R u101 Z1898 101),(R Z3179 u64 64),(R Z4084 u107 107)⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3517,(R u21 Z1078 21)⟩,⟨Z1313,Z2620,Z3826,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1487 85),(R u124 (R u114 Z2688 114) 124),Z3881⟩,⟨Z477,(R Z1655 u92 92),(R u57 Z2924 57),Z4017⟩,⟨Z805,(R u37 Z1972 37),Z3241,(R Z4112 u100 100)⟩,⟨(R u85 Z1159 85),Z2375,Z3654,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1527,(R u114 Z2792 114),(R Z3909 u112 112)⟩,⟨(R u76 Z539 76),(R (R Z1760 u100 100) u106 106),(R u57 Z3010 57),Z4037⟩,⟨(R u114 Z924 114),Z2025,(R u124 Z3301 124),(R Z4134 u112 112)⟩,⟨Z1202,Z2406,Z3718,Z1202⟩⟩,⟨⟨(R Z190 u100 100),Z1550,Z2841,Z3954⟩,⟨(R Z666 u69 69),(R Z1840 u44 44),(R u57 Z3112 57),(R Z4070 u112 112)⟩,⟨(R u28 Z1006 28),(R Z2138 u44 44),Z3345,Z4161⟩,⟨Z1231,(R (R u114 Z2588 114) u122 122),Z3764,Z1231⟩⟩,⟨⟨Z402,Z1599,(R Z2885 u64 64),Z3977⟩,⟨Z771,(R u37 Z1908 37),Z3183,Z4090⟩,⟨(R u85 Z1104 85),(R u101 Z2311 101),Z3525,(R u85 Z1104 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2641,Z3831,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 (R u27 Z1349 27) 28),Z2653,Z3861⟩,⟨(R u1 Z411 1),(R u28 Z1612 28),Z2908,Z3987⟩,⟨Z776,(R u101 Z1936 101),(R Z3207 u122 122),Z4099⟩,⟨(R u85 Z1109 85),Z2330,Z3598,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,(R u37 (R u21 Z2720 21) 37),Z3886⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1672 1) 37),(R u121 Z2935 121),(R Z4023 u106 106)⟩,⟨(R u76 Z814 76),(R u101 Z1987 101),Z3258,(R Z4119 u106 106)⟩,⟨(R u85 Z1170 85),Z2382,Z3665,(R u85 Z1170 85)⟩⟩,⟨⟨Z151,Z1536,Z2803,Z3940⟩,⟨(R u108 (R u76 Z600 76) 108),Z1775,(R u57 (R u27 Z3015 27) 57),Z4043⟩,⟨Z936,(R (R Z2058 u100 100) u112 112),Z3317,(R Z4140 u112 112)⟩,⟨Z1218,(R (R Z2456 u44 44) u64 64),Z3735,Z1218⟩⟩,⟨⟨Z331,Z1563,Z2855,Z3961⟩,⟨Z677,(R u101 Z1889 101),(R u121 Z3143 121),Z4077⟩,⟨(R Z1041 u92 92),Z2188,Z3412,(R Z1041 u92 92)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2594,Z3787,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 (R u27 Z1395 27) 28),(R u124 (R u114 Z2675 114) 124),Z3874⟩,⟨(R u65 Z446 65),Z1636,(R u57 Z2914 57),(R Z3997 u107 107)⟩,⟨Z786,(R u101 Z1940 101),(R Z3232 u64 64),(R (R Z4103 u100 100) u106 106)⟩,⟨(R u21 Z1131 21),Z2340,Z3619,(R u21 Z1131 21)⟩⟩,⟨⟨Z113,Z1513,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),Z4028⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1998 101),Z3262,(R (R Z4124 u107 107) u112 112)⟩,⟨Z1189,Z2388,Z3707,Z1189⟩⟩,⟨⟨(R Z162 u12 12),Z1540,Z2813,Z3946⟩,⟨Z618,(R (R Z1813 u100 100) u107 107),(R u124 (R u108 Z3084 108) 124),Z4048⟩,⟨Z969,(R u57 Z2067 57),Z3325,Z4152⟩,⟨Z1222,(R (R Z2460 u44 44) u64 64),Z3756,Z1222⟩⟩,⟨⟨Z344,Z1577,Z2860,Z3967⟩,⟨Z702,(R u101 Z1894 101),Z3167,(R Z4081 u106 106)⟩,⟨(R u85 Z1066 85),(R Z2194 u44 44),Z3467,(R u85 Z1066 85)⟩,⟨Z1288,Z2616,Z3816,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1475 85),(R u124 Z2682 124),Z3878⟩,⟨Z459,Z1648,(R u57 Z2919 57),Z4009⟩,⟨Z797,(R u37 Z1960 37),(R Z3236 u64 64),(R Z4108 u100 100)⟩,⟨(R u85 Z1156 85),Z2346,Z3651,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1519,(R Z2776 u50 50),(R Z3906 u100 100)⟩,⟨Z530,Z1723,(R u57 Z2953 57),Z4033⟩,⟨Z921,Z2017,(R u124 Z3295 124),(R Z4129 u107 107)⟩,⟨Z1199,Z2394,Z3713,Z1199⟩⟩,⟨⟨(R u76 Z178 76),Z1544,Z2824,(R Z3950 u106 106)⟩,⟨Z647,Z1831,Z3105,(R Z4067 u100 100)⟩,⟨(R (R Z984 u81 81) u91 91),(R u57 Z2080 57),Z3333,Z4158⟩,⟨Z1226,(R u121 (R u114 Z2516 114) 121),Z3761,Z1226⟩⟩,⟨⟨Z379,Z1588,(R Z2881 u64 64),(R Z3971 u107 107)⟩,⟨Z723,(R u101 Z1901 101),(R Z3180 u64 64),(R Z4085 u112 112)⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3521,(R u21 Z1080 21)⟩,⟨Z1319,Z2630,Z3827,Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1488 85),(R u124 Z2691 124),Z3882⟩,⟨Z478,(R Z1657 u92 92),(R u57 Z2925 57),Z4019⟩,⟨Z806,(R u37 Z1974 37),Z3242,(R Z4113 u100 100)⟩,⟨(R u85 Z1166 85),(R (R Z2376 u106 106) u112 112),Z3656,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1529,Z2794,Z3911⟩,⟨(R u76 Z543 76),Z1765,(R u57 Z3011 57),(R Z4038 u100 100)⟩,⟨(R u114 Z925 114),Z2028,(R u124 Z3303 124),(R Z4135 u112 112)⟩,⟨Z1213,Z2424,Z3719,Z1213⟩⟩,⟨⟨Z284,Z1551,Z2842,Z3955⟩,⟨(R Z668 u69 69),(R Z1842 u44 44),(R u57 Z3117 57),Z4072⟩,⟨Z1012,(R Z2139 u44 44),Z3353,Z4163⟩,⟨Z1232,(R (R u114 Z2589 114) u122 122),Z3769,Z1232⟩⟩,⟨⟨Z403,(R Z1601 u91 91),Z2886,Z3979⟩,⟨Z772,(R u37 Z1911 37),(R Z3184 u64 64),Z4092⟩,⟨(R u85 Z1105 85),(R u101 Z2317 101),Z3563,(R u85 Z1105 85)⟩,⟨(R Z1339 u122 122),Z2642,Z3833,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1353 27),Z2654,Z3866⟩,⟨Z429,(R u28 Z1618 28),Z2909,Z3990⟩,⟨Z777,(R u101 Z1937 101),(R Z3209 u122 122),Z4100⟩,⟨(R u85 Z1111 85),Z2332,Z3610,(R u85 Z1111 85)⟩⟩,⟨⟨Z88,Z1504,(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨Z491,(R u37 (R u1 Z1677 1) 37),(R u121 Z2936 121),(R Z4024 u107 107)⟩,⟨(R u76 Z815 76),(R u101 Z1995 101),Z3259,(R Z4120 u106 106)⟩,⟨(R u85 Z1171 85),Z2383,Z3668,(R u85 Z1171 85)⟩⟩,⟨⟨Z154,Z1537,Z2806,Z3941⟩,⟨(R u108 (R u76 Z604 76) 108),Z1782,(R u124 (R u121 Z3026 121) 124),Z4044⟩,⟨(R u27 Z945 27),(R (R Z2059 u100 100) u112 112),Z3318,Z4148⟩,⟨Z1219,(R Z2457 u44 44),Z3737,Z1219⟩⟩,⟨⟨Z334,(R u27 Z1566 27),Z2856,Z3963⟩,⟨Z683,(R u101 Z1890 101),(R u121 Z3144 121),Z4078⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2191 u44 44),Z3415,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1268 121),Z2598,Z3789,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u28 (R u27 Z1396 27) 28),(R u114 Z2677 114),Z3875⟩,⟨(R u65 Z447 65),Z1641,(R u57 Z2915 57),(R Z3999 u112 112)⟩,⟨Z787,(R u101 Z1941 101),(R Z3233 u64 64),(R (R Z4104 u100 100) u107 107)⟩,⟨(R u21 Z1133 21),Z2341,Z3620,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1515,Z2753,Z3901⟩,⟨Z502,(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),Z4029⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),Z3263,(R Z4126 u107 107)⟩,⟨Z1191,Z2389,Z3708,Z1191⟩⟩,⟨⟨(R u76 Z172 76),Z1541,Z2814,Z3947⟩,⟨Z619,Z1821,(R u124 (R u108 Z3086 108) 124),Z4049⟩,⟨Z972,(R u57 Z2070 57),Z3327,Z4153⟩,⟨Z1223,(R (R Z2461 u44 44) u64 64),Z3758,Z1223⟩⟩,⟨⟨Z346,Z1582,Z2862,Z3968⟩,⟨Z718,(R u101 Z1895 101),Z3176,(R Z4082 u106 106)⟩,⟨(R u85 Z1068 85),(R Z2195 u44 44),Z3475,(R u85 Z1068 85)⟩,⟨Z1294,Z2618,Z3823,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1481 85),(R u124 (R u114 Z2684 114) 124),Z3879⟩,⟨Z466,(R Z1653 u92 92),(R u57 Z2921 57),Z4013⟩,⟨(R Z798 u12 12),(R u37 Z1961 37),Z3237,(R Z4109 u100 100)⟩,⟨(R u85 Z1157 85),Z2348,Z3652,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1520,(R Z2778 u50 50),(R Z3907 u106 106)⟩,⟨(R u27 Z531 27),Z1727,(R u57 Z2956 57),Z4035⟩,⟨(R u114 Z922 114),Z2019,(R u124 Z3297 124),(R Z4131 u107 107)⟩,⟨Z1200,Z2399,Z3715,Z1200⟩⟩,⟨⟨(R u76 Z181 76),Z1545,Z2829,(R Z3951 u107 107)⟩,⟨Z648,Z1837,(R u57 Z3106 57),(R Z4068 u106 106)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2112 u106 106) u107 107),Z3339,Z4159⟩,⟨Z1227,(R u114 Z2580 114),Z3762,Z1227⟩⟩,⟨⟨Z400,Z1589,Z2882,(R Z3972 u112 112)⟩,⟨Z724,(R u101 (R Z1904 u69 69) 101),(R Z3181 u64 64),(R Z4086 u112 112)⟩,⟨(R u21 Z1085 21),Z2299,Z3522,(R u21 Z1085 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2636,Z3829,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1490 85),(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨Z479,(R Z1658 u92 92),(R u57 Z2926 57),Z4020⟩,⟨(R u76 Z808 76),Z1983,Z3245,(R (R Z4114 u106 106) u107 107)⟩,⟨(R u85 Z1167 85),(R (R Z2377 u106 106) u112 112),Z3658,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1530,(R u114 Z2796 114),Z3914⟩,⟨(R (R Z564 u91 91) u107 107),Z1770,(R u57 (R u27 Z3012 27) 57),(R Z4039 u106 106)⟩,⟨(R u114 Z927 114),Z2029,Z3305,(R Z4136 u112 112)⟩,⟨Z1215,Z2428,Z3721,Z1215⟩⟩,⟨⟨(R Z294 u69 69),Z1553,Z2849,Z3957⟩,⟨(R Z669 u69 69),(R Z1843 u44 44),(R u57 Z3118 57),Z4073⟩,⟨(R Z1037 u92 92),(R Z2140 u44 44),Z3359,Z4164⟩,⟨Z1235,(R (R u114 Z2591 114) u122 122),Z3774,Z1235⟩⟩,⟨⟨Z404,Z1606,Z2889,Z3980⟩,⟨Z773,(R u101 Z1932 101),Z3199,Z4093⟩,⟨(R u85 Z1106 85),(R u101 Z2320 101),Z3570,(R u85 Z1106 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2644,Z3835,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z1358 27),Z2657,Z3868⟩,⟨(R u65 Z437 65),(R Z1630 u64 64),Z2910,(R Z3993 u100 100)⟩,⟨Z779,(R u101 Z1938 101),(R Z3210 u122 122),Z4101⟩,⟨(R u85 Z1112 85),Z2335,Z3613,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1507,(R u101 (R u85 Z2742 85) 101),Z3897⟩,⟨(R u76 Z496 76),(R u37 (R u1 Z1678 1) 37),(R u121 Z2938 121),(R Z4025 u112 112)⟩,⟨(R u76 Z820 76),(R u101 Z1996 101),Z3260,(R Z4122 u106 106)⟩,⟨Z1180,Z2385,Z3670,Z1180⟩⟩,⟨⟨Z157,Z1538,Z2811,Z3943⟩,⟨(R u108 (R u76 Z606 76) 108),Z1785,(R u124 (R u121 Z3027 121) 124),Z4045⟩,⟨(R u27 Z956 27),(R (R Z2062 u100 100) u112 112),Z3321,Z4149⟩,⟨Z1220,(R (R Z2458 u44 44) u64 64),Z3739,Z1220⟩⟩,⟨⟨Z335,(R u27 Z1571 27),Z2858,Z3964⟩,⟨Z688,(R u101 Z1891 101),Z3155,(R Z4079 u100 100)⟩,⟨(R u85 Z1060 85),(R Z2192 u44 44),Z3420,(R u85 Z1060 85)⟩,⟨(R u121 Z1271 121),Z2607,Z3791,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 (R u27 Z1399 27) 28),(R u124 Z2678 124),Z3876⟩,⟨(R u65 Z449 65),Z1646,(R u57 Z2916 57),Z4003⟩,⟨Z792,Z1957,(R Z3234 u64 64),(R (R Z4105 u100 100) u112 112)⟩,⟨(R u21 Z1140 21),Z2342,Z3632,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1516,Z2767,Z3903⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u122 122),Z4030⟩,⟨Z883,Z2011,(R u124 Z3291 124),(R Z4127 u107 107)⟩,⟨Z1195,Z2390,Z3710,Z1195⟩⟩,⟨⟨Z173,Z1542,Z2815,Z3948⟩,⟨(R Z639 u5 5),Z1824,(R u124 (R u108 Z3095 108) 124),Z4065⟩,⟨Z981,(R u57 Z2074 57),Z3328,Z4154⟩,⟨Z1224,Z2488,Z3759,Z1224⟩⟩,⟨⟨(R Z349 u69 69),Z1583,Z2871,(R Z3969 u100 100)⟩,⟨Z720,(R u101 Z1896 101),Z3178,(R Z4083 u107 107)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2196,Z3508,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u28 Z1300 28),Z2619,Z3825,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1484 85),(R u114 Z2686 114),Z3880⟩,⟨Z469,(R Z1654 u92 92),(R u57 Z2923 57),Z4015⟩,⟨(R u76 Z804 76),(R u37 Z1971 37),Z3239,(R Z4110 u100 100)⟩,⟨(R u85 Z1158 85),Z2365,Z3653,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1521,(R u114 Z2790 114),(R Z3908 u107 107)⟩,⟨(R u27 Z532 27),(R Z1735 u50 50),Z2999,Z4036⟩,⟨Z923,Z2023,Z3299,(R Z4132 u107 107)⟩,⟨Z1201,Z2401,Z3716,Z1201⟩⟩,⟨⟨(R u76 Z184 76),Z1546,Z2837,(R Z3952 u112 112)⟩,⟨Z650,(R Z1839 u44 44),(R u57 Z3111 57),(R Z4069 u107 107)⟩,⟨Z989,Z2135,Z3341,Z4160⟩,⟨Z1228,(R u114 Z2583 114),Z3763,Z1228⟩⟩,⟨⟨Z401,Z1595,(R Z2884 u64 64),Z3974⟩,⟨Z747,Z1905,(R Z3182 u64 64),Z4089⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3524,(R u85 Z1103 85)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2639,Z3830,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1493 85),(R u37 (R u21 Z2716 21) 37),Z3884⟩,⟨(R Z480 u12 12),Z1659,(R u57 Z2927 57),Z4021⟩,⟨(R u76 Z809 76),(R u101 Z1985 101),Z3246,(R (R Z4115 u106 106) u112 112)⟩,⟨(R u85 Z1168 85),(R (R Z2378 u106 106) u112 112),Z3661,(R u85 Z1168 85)⟩⟩,⟨⟨Z139,Z1532,(R u114 Z2797 114),Z3916⟩,⟨(R u108 (R u76 Z595 76) 108),Z1773,(R u57 Z3013 57),(R Z4040 u107 107)⟩,⟨(R u114 Z929 114),Z2030,(R u124 Z3308 124),(R Z4137 u112 112)⟩,⟨Z1216,(R (R Z2429 u107 107) u112 112),Z3722,Z1216⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1559 27),Z2850,Z3959⟩,⟨(R Z670 u69 69),(R Z1844 u44 44),(R u121 Z3132 121),Z4074⟩,⟨(R Z1039 u92 92),(R Z2141 u44 44),Z3399,Z4167⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R u114 Z2592 114) u122 122),Z3784,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z406,(R u28 Z1607 28),Z2900,Z3981⟩,⟨Z774,(R u101 Z1934 101),(R Z3205 u122 122),Z4095⟩,⟨(R u85 Z1107 85),(R u101 Z2322 101),Z3578,(R u85 Z1107 85)⟩,⟨(R u28 (R u27 Z1342 27) 28),Z2646,Z3840,(R u28 (R u27 Z1342 27) 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
