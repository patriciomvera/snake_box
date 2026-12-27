import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15033171996) (lf 286727) (lf 286727)) (lf 12819226767) (lf 16175079633) (lf 2023635)) (node (node (lf 7674566190327676371080) (lf 136350717116456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1107989974220161174) (lf 1826911) (lf 210014909087806)) (node (node (lf 35736342749201) (lf 126458870415456) (lf 35736342749201) (lf 35736342749201)) (lf 11806208975238779502624) (lf 13208364209916567371846) (lf 3424567)) (node (lf 1384489) (lf 1679555) (lf 139104396091621) (lf 3211631))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 62125695639569) (lf 134155184259268) (lf 16980582645)) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (lf 68723570860061) (lf 123710025162959) (lf 1157561459784024256)) (node (node (lf 123708011454609) (lf 138553901154406) (lf 123708011454609) (lf 123708011454609)) (lf 1153027620231151792) (lf 66528037642343) (lf 3227973)) (node (lf 1044931881915957384) (lf 7315628109) (lf 7584211023) (lf 3424633))) (node (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (lf 132504104607913) (lf 1108007568553853078) (lf 1153058410315284712)) (node (node (lf 50029859676187) (lf 126456722931776) (lf 50029859676187) (lf 50029859676187)) (lf 138551150198956) (lf 6510321697) (lf 3178761)) (node (lf 55528894341157) (lf 1679557) (lf 15638257833) (lf 3424599)) (node (lf 4094042157) (lf 7449862223) (lf 13577312605488242360368) (lf 3408255))) (node (node (node (lf 113809185431687) (lf 16643981347) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125476) (lf 68725987057755) (lf 14020088513050675347516)) (node (node (lf 88521357582479) (lf 1925315) (lf 88521357582479) (lf 88521357582479)) (lf 4228243487) (lf 15504023779) (lf 3195179)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 1007723) (lf 3514795)) (node (lf 1433647) (lf 53331750395921) (lf 958563) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 16107044892) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 7674638256168252833928) (lf 548916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228358203) (lf 53332690001951) (lf 141304224751857)) (node (node (lf 53328528777233) (lf 136354475212896) (lf 53328528777233) (lf 53328528777233)) (lf 1441187619047604256) (lf 13208364209366475784230) (lf 3391803)) (node (lf 10920940888539839889416) (lf 1794255) (lf 139104396091565) (lf 3408241))) (node (node (node (lf 11208351879) (lf 15771877406) (lf 11208351879) (lf 11208351879)) (lf 91882494649641645491191824) (lf 6376054855) (lf 2072821)) (node (node (lf 118208171532423) (lf 125356540198966) (lf 118208171532423) (lf 118208171532423)) (lf 35738221912093) (lf 122609976598687) (lf 3227907)) (node (node (lf 319523) (lf 16644923512) (lf 319523) (lf 319523)) (lf 1153027620096835744) (lf 62129454227497) (lf 3211591)) (node (lf 1433773) (lf 14832738501) (lf 110620845065368920025317422) (lf 3539321))) (node (node (node (lf 11342585993) (lf 14362632278) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320616) (lf 23086432352) (lf 140754200461544)) (node (node (lf 14631256219) (lf 136352327729216) (lf 14631256219) (lf 14631256219)) (lf 35738356211759) (lf 123710025212065) (lf 3490079)) (node (lf 125905692598437) (lf 1630279) (lf 16712016101) (lf 3293529)) (node (lf 7315365933) (lf 14027448463) (lf 132507057660081) (lf 3539327))) (node (node (node (lf 96217938911367) (lf 11274715176) (lf 96217938911367) (lf 96217938911367)) (lf 11363716799950764785700) (lf 53332555702301) (lf 14020088509751603462204)) (node (node (lf 122606218043535) (lf 16644595832) (lf 122606218043535) (lf 122606218043535)) (lf 106115691372719) (lf 107598678076773038304280612) (lf 3326251)) (node (lf 96218610196615) (lf 15638077639) (lf 2056427) (lf 3424613)) (node (lf 7449485359) (lf 12396716465226540220432) (lf 1007667) (lf 136349106503696)))) (node (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (lf 35737416622097) (lf 6107586579) (lf 9224480056518695862450)) (node (node (lf 47830836371475) (lf 15301640244) (lf 47830836371475) (lf 47830836371475)) (lf 12685107355) (lf 6376087639) (lf 141304224686273)) (node (node (lf 12953329823) (lf 15772450916) (lf 12953329823) (lf 12953329823)) (lf 106115691323553) (lf 8781695141208057757862) (lf 3277119)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 130307497500845) (lf 3539313))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 52232641372183) (lf 16712130743)) (node (node (lf 1319063) (lf 131953610063926) (lf 1319063) (lf 1319063)) (lf 68723570810925) (lf 1008928926440472734) (lf 3350935)) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (lf 680003) (lf 136904835916005) (lf 3195211)) (node (lf 1433763) (lf 15906480269) (lf 1080995317913796814) (lf 3391869))) (node (node (node (lf 1155085) (lf 15302156388) (lf 1155085) (lf 1155085)) (lf 3691421747) (lf 104576584825608357357961242) (lf 8389615675)) (node (node (lf 10478164998020239958028) (lf 15033172035) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 4362592303) (lf 141302345474209) (lf 3211559)) (node (lf 1368103) (lf 14430101703) (lf 136905372803241) (lf 3178845)) (node (lf 15906250925) (lf 16040845519) (lf 141303419117745) (lf 10939924496))) (node (node (node (lf 927837190414786694) (lf 13087604776) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036711974) (lf 15101305051) (lf 9445872513900345131228)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015642808479) (lf 130307766132933) (lf 3375413)) (node (lf 127004935774343) (lf 127557309087940) (lf 62129722662957) (lf 3408231)) (node (lf 4228243471) (lf 132506252353743) (lf 13651140117477859147826) (lf 1335324)))) (node (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 14698602707) (lf 8121131061)) (node (node (lf 47832446984199) (lf 16107044916) (lf 47832446984199) (lf 47832446984199)) (lf 1548349) (lf 6375989279) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 15435915366) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728433) (lf 1908841) (lf 3473729)) (node (lf 128104984289417) (lf 7315529805) (lf 1957999) (lf 3539315))) (node (node (node (lf 22541129293829) (lf 12214255651) (lf 22541129293829) (lf 22541129293829)) (lf 106114751766673) (lf 1108007568553951430) (lf 2039929)) (node (node (lf 10738647176) (lf 13087801408) (lf 10738647176) (lf 10738647176)) (lf 95509714816837451367415836) (lf 53332690051153) (lf 3482023)) (node (lf 29140078370853) (lf 1728707) (lf 16175145191) (lf 3178833)) (node (lf 1925307) (lf 6376005711) (lf 62129856946225) (lf 3506557))) (node (node (node (lf 13691617421) (lf 1335403) (lf 13691617421) (lf 13691617421)) (lf 3691405331) (lf 14967070875) (lf 16980599003)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341791) (lf 1153045214564843680) (lf 3408169)) (node (lf 56628540153895) (lf 14430036103) (lf 1925227) (lf 3375457)) (node (lf 12684992653) (lf 1712209) (lf 9445818464107209818288) (lf 105562780467216))) (node (node (node (lf 26940249612297) (lf 126455112319016) (lf 26940249612297) (lf 26940249612297)) (lf 11437260579116744491030) (lf 16980386013) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 9003056068993060733092) (lf 3506485)) (node (lf 6715398561535624495238) (lf 127557309087880) (lf 68726792429613) (lf 3539303)) (node (lf 12819243183) (lf 16174948557) (lf 2007251) (lf 12885426204))))) (node (node (node (node (node (lf 286739) (lf 15301640220) (lf 286739) (lf 286739)) (lf 16040583343) (lf 15101206673) (lf 2023603)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1107986125593821334) (lf 6510338139) (lf 210014908956734)) (node (node (lf 53328528793617) (lf 15033262176) (lf 53328528793617) (lf 53328528793617)) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3473719)) (node (lf 26940786663461) (lf 1794253) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 11208302727) (lf 125354929586206) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 1761367) (lf 16712114405)) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (lf 35738221977645) (lf 123710025162911) (lf 9482761497348356702400)) (node (node (lf 1008911880453079184) (lf 16107044971) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1153027620231151776) (lf 62129454243881) (lf 3293509)) (node (lf 1044931881915941000) (lf 14027432133) (lf 7584210991) (lf 3449251))) (node (node (node (lf 11342520455) (lf 1335363) (lf 11342520455) (lf 11342520455)) (lf 132503030800529) (lf 8120967255) (lf 140754200477940)) (node (node (lf 10404369013426366930962) (lf 12885778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1564735) (lf 6510223393) (lf 3490067)) (node (lf 55528894275589) (lf 15369609413) (lf 136905372803301) (lf 3473751)) (node (lf 7315267629) (lf 14027448519) (lf 13577312604388730732592) (lf 3441023))) (node (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 11363716799950764785700) (lf 53332555816989) (lf 14020088513050675216444)) (node (node (lf 105014166282383) (lf 16107044931) (lf 105014166282383) (lf 105014166282383)) (lf 96111964126363120197550110) (lf 1876069) (lf 3244331)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 1941739) (lf 3539297)) (node (lf 3288719399) (lf 62127843418129) (lf 958515) (lf 126453501706256)))) (node (node (node (node (lf 13020446854) (lf 16643981340) (lf 13020446854) (lf 13020446854)) (lf 35737416622121) (lf 1728595) (lf 1859795)) (node (node (lf 10109185075051814371347) (lf 1597492) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 4228341811) (lf 6510338127) (lf 141304224751841)) (node (node (lf 53330676293661) (lf 138553498501216) (lf 53330676293661) (lf 53330676293661)) (lf 1441187618913386528) (lf 128108608413863) (lf 3522875)) (node (lf 10920940892388331929608) (lf 1925327) (lf 132507057627309) (lf 3441009))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 6376054807) (lf 2007269)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311917) (lf 1008928926708973774) (lf 3252619)) (node (node (lf 417827) (lf 16912449643) (lf 417827) (lf 417827)) (lf 1597507) (lf 66527500738601) (lf 3227975)) (node (lf 1417379) (lf 15906480325) (lf 132507192058063) (lf 3187075))) (node (node (node (lf 1187977) (lf 15033172003) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 1794139) (lf 2056315)) (node (node (lf 51131384569883) (lf 138551351017536) (lf 51131384569883) (lf 51131384569883)) (lf 35738356211743) (lf 141302345490641) (lf 3522847)) (node (lf 94569275629730) (lf 56630687948871) (lf 136904835899561) (lf 3342681)) (node (lf 11879686309) (lf 14966972615) (lf 141303419314385) (lf 9663905808))) (node (node (node (lf 113810124955783) (lf 100066832859176) (lf 113810124955783) (lf 113810124955783)) (lf 1387172460931489828) (lf 68725987057693) (lf 141304224768221)) (node (node (lf 122608365592719) (lf 16912449603) (lf 122608365592719) (lf 122608365592719)) (lf 106115691372703) (lf 107598678058756990325784612) (lf 3457327)) (node (lf 127005338443943) (lf 15637995657) (lf 1941613) (lf 3457381)) (node (lf 4228243495) (lf 15101206735) (lf 811091) (lf 138548129792016)))) (node (node (node (node (lf 9592613182895642705925) (lf 92369580261406) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 35737416605737) (lf 12470404365078690807826) (lf 2007157)) (node (node (lf 47832446984211) (lf 15435874356) (lf 47832446984211) (lf 47832446984211)) (lf 12819325107) (lf 6376087583) (lf 141304224555201)) (node (node (lf 15100813471) (lf 131956697071716) (lf 15100813471) (lf 15100813471)) (lf 141300197744817) (lf 9076843046387410583718) (lf 3375425)) (node (lf 128104447402149) (lf 1679437) (lf 8855504637150434525356) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 12617996332616565440534) (lf 16577781975)) (node (node (lf 1237129) (lf 136351656640566) (lf 1237129) (lf 1237129)) (lf 68723570810909) (lf 1004422578034032798) (lf 3391749)) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (lf 811075) (lf 15638257893) (lf 3244363)) (node (lf 1532079) (lf 8707854109071898083468) (lf 1080995317913600174) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 15435874339) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 14967087323) (lf 1007707)) (node (node (lf 1302559) (lf 15033983072) (lf 1302559) (lf 1302559)) (lf 4362592287) (lf 1153045214564942032) (lf 3227943)) (node (lf 30239724216359) (lf 15503843527) (lf 16175145129) (lf 3244381)) (node (lf 12684992677) (lf 14966972559) (lf 9445818464107210014928) (lf 92368640737296))) (node (node (node (lf 927837191354318991) (lf 117659019165736) (lf 927837191354318991) (lf 927837191354318991)) (lf 1396149973036711958) (lf 139103322218715) (lf 9445872513900345131196)) (node (node (lf 8191210140627843104910) (lf 126458199326806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 864796144299327662) (lf 9003074085041039229124) (lf 3391797)) (node (lf 100617059360903) (lf 114362498449544) (lf 68727060930637) (lf 3424615)) (node (lf 7449600047) (lf 123709085573265) (lf 2023669) (lf 11274616860)))) (node (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 1810643) (lf 8389566565)) (node (node (lf 10671546503) (lf 16643981364) (lf 10671546503) (lf 10671546503)) (lf 35738222026805) (lf 105784551419033653416149022) (lf 141303419248833)) (node (node (lf 12953329809) (lf 15772467302) (lf 12953329809) (lf 12953329809)) (lf 141300197728417) (lf 62129454243941) (lf 3522881)) (node (lf 792726454291169416) (lf 5436448781) (lf 7584211047) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 12215148598) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132504104607917) (lf 999917328870719638) (lf 206716307144808)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 53332690051105) (lf 3514795)) (node (lf 55528357437477) (lf 1859779) (lf 132506789404841) (lf 3211601)) (node (lf 1053944579064430754) (lf 7449747535) (lf 62129856913457) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 1925283) (lf 25840603766799) (lf 25840603766799)) (lf 12550856883) (lf 16846119067) (lf 16980598971)) (node (node (lf 86441664369572614550798350) (lf 15436636262) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 34638307647519) (lf 1153045214430625952) (lf 3457321)) (node (lf 56627600613383) (lf 15503777927) (lf 893035) (lf 3408225)) (node (lf 15906349229) (lf 62128917192783) (lf 9445818464106941382832) (lf 13087408144))) (node (node (node (lf 44533509398537) (lf 11275165736) (lf 44533509398537) (lf 44533509398537)) (lf 105015642841239) (lf 139103322218701) (lf 9445872510601273245884)) (node (node (lf 18144022470673) (lf 136353804124246) (lf 18144022470673) (lf 18144022470673)) (lf 35738356260913) (lf 9003074083391570215076) (lf 3522869)) (node (lf 8486322024707362447522) (lf 127557309071496) (lf 110016382146554406048989228) (lf 3178861)) (node (lf 11879702671) (lf 14027432081) (lf 2007219) (lf 548892))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874332) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452239) (lf 16174948497) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 12214255668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1107989974220062870) (lf 53332690001999) (lf 210014103650366)) (node (node (lf 53330676293663) (lf 15772418144) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047702560) (lf 13208337187768711561254) (lf 3506487)) (node (lf 26940786663433) (lf 1925325) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 91880723694654925561987088) (lf 5839151175) (lf 2040053)) (node (node (lf 14429905047) (lf 117659958689846) (lf 14429905047) (lf 14429905047)) (lf 35738221977629) (lf 123710025097375) (lf 3162371)) (node (node (lf 1335331) (lf 16108052592) (lf 1335331) (lf 1335331)) (lf 9445602264933595480224) (lf 66527500754985) (lf 3342661)) (node (lf 385069) (lf 14832771277) (lf 7449927759) (lf 3473785))) (node (node (node (lf 1122439) (lf 1597603) (lf 1122439) (lf 1122439)) (lf 132504104607889) (lf 23086432342) (lf 136905708437736)) (node (node (lf 12483543195) (lf 15772155968) (lf 12483543195) (lf 12483543195)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3244315)) (node (lf 88255274378863047984037892) (lf 1876165) (lf 16175145189) (lf 3490135)) (node (lf 4094009381) (lf 14966989007) (lf 132507192107217) (lf 3473791))) (node (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 1387172460931489842) (lf 68725718605853) (lf 14020088513050138345532)) (node (node (lf 122608365609119) (lf 16107724912) (lf 122608365609119) (lf 122608365609119)) (lf 106115691405495) (lf 59930430971941) (lf 3260715)) (node (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 1958123) (lf 3375461)) (node (lf 4228259887) (lf 62128917192721) (lf 1007715) (lf 15771762704)))) (node (node (node (node (lf 2483101701) (lf 16912449564) (lf 2483101701) (lf 2483101701)) (lf 26941189333009) (lf 6107619411) (lf 1859763)) (node (node (lf 1237015) (lf 14362001460) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 53332689936415) (lf 141304224751809)) (node (node (lf 53330676293649) (lf 126459138850916) (lf 53330676293649) (lf 53330676293649)) (lf 106115691421873) (lf 9076870068535266394310) (lf 3277117)) (node (lf 10920940892388331913224) (lf 1794243) (lf 139104127590605) (lf 3457393))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 5839052823) (lf 16712130791)) (node (node (lf 118209782145159) (lf 12214689846) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311901) (lf 1008928926708973726) (lf 3293443)) (node (node (lf 811043) (lf 16913358972) (lf 811043) (lf 811043)) (lf 565315) (lf 66528037642281) (lf 3293511)) (node (lf 1532077) (lf 15906611405) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 11342585993) (lf 15033720928) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320592) (lf 6376104027) (lf 1024123)) (node (node (lf 51131384602653) (lf 14362001475) (lf 51131384602653) (lf 51131384602653)) (lf 4362592311) (lf 141302345490593) (lf 3178789)) (node (lf 125355601207458) (lf 56630687883271) (lf 15638241449) (lf 3440987)) (node (lf 12685025453) (lf 16040714439) (lf 141303419314353) (lf 86871082516496))) (node (node (node (lf 113811198828687) (lf 105564391079976) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 68725718491165) (lf 139104664395965)) (node (node (lf 7010483411371519295630) (lf 16913031292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691307167) (lf 107598678076771388835266596) (lf 3178801)) (node (lf 100616656707719) (lf 15638077637) (lf 68727060930661) (lf 3539301)) (node (lf 3154436111) (lf 16174948559) (lf 811059) (lf 10603446300)))) (node (node (node (node (lf 1105927) (lf 10603626526) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 1761491) (lf 8389599349)) (node (node (lf 30238650327047) (lf 876596) (lf 30238650327047) (lf 30238650327047)) (lf 12819325083) (lf 6376054863) (lf 141303956250849)) (node (node (lf 106113677910161) (lf 136354743648356) (lf 106113677910161) (lf 106113677910161)) (lf 141300197744801) (lf 9076870068535266164902) (lf 3408193)) (node (lf 97318121824393) (lf 5436448837) (lf 9298240007368015970476) (lf 3391859))) (node (node (node (lf 1122313) (lf 426019) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 118211661586583) (lf 16577781943)) (node (node (lf 10805764233) (lf 138550679928886) (lf 10805764233) (lf 10805764233)) (lf 68723570745373) (lf 1843297) (lf 3416479)) (node (lf 1859747) (lf 1614019) (lf 128108608659625) (lf 3293515)) (node (lf 1925295) (lf 1695823) (lf 1076488969238724782) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 15436374118) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 14832853147) (lf 1007675)) (node (node (lf 52229017165851) (lf 15301640259) (lf 52229017165851) (lf 52229017165851)) (lf 34638576148511) (lf 1013431976714698912) (lf 3309863)) (node (lf 56628003282983) (lf 13893165191) (lf 16712016041) (lf 3211615)) (node (lf 11611185293) (lf 16040714383) (lf 9445818464107210014896) (lf 9664102416))) (node (node (node (lf 927837191354310790) (lf 123156577386536) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396146124410372118) (lf 16980353243) (lf 9445872513900345000124)) (node (node (lf 8191210140627843072142) (lf 14362173526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 864796144299262110) (lf 9003074085041039229092) (lf 3424565)) (node (lf 127005875364007) (lf 1044949476048404616) (lf 68727060930605) (lf 3457383)) (node (lf 91277957943850287122137102) (lf 132505178595473) (lf 2056437) (lf 426012)))) (node (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 1728709) (lf 8389566517)) (node (node (lf 12282224791) (lf 16912449588) (lf 12282224791) (lf 12282224791)) (lf 33539064504349) (lf 123710025195735) (lf 1157563659344281792)) (node (node (lf 15100813457) (lf 131956831289446) (lf 15100813457) (lf 15100813457)) (lf 141300197630113) (lf 66527500755045) (lf 3547567)) (node (lf 1044931881915957412) (lf 6241755205) (lf 62129856897103) (lf 3375481))) (node (node (node (lf 9731907719) (lf 12885426211) (lf 9731907719) (lf 9731907719)) (lf 132503030833297) (lf 1108007568553951382) (lf 141303956300009)) (node (node (lf 17044376608787) (lf 123158187999296) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472877) (lf 6510338081) (lf 3547567)) (node (lf 29139809902597) (lf 1613893) (lf 16712016103) (lf 3227987)) (node (lf 1417261) (lf 6375989319) (lf 13577312605488510992464) (lf 3359103))) (node (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 102266796662946) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 86441664369572614550765582) (lf 1925187) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228309039) (lf 1859683) (lf 3522857)) (node (lf 56628540203047) (lf 127008023109831) (lf 909419) (lf 3473761)) (node (lf 15906218125) (lf 53331750412305) (lf 9445818463007429755056) (lf 117657408552976))) (node (node (node (lf 114910844690577) (lf 15771959336) (lf 114910844690577) (lf 114910844690577)) (lf 855784546461073558) (lf 16980353229) (lf 7449862207)) (node (node (lf 35736342749213) (lf 138552827412566) (lf 35736342749213) (lf 35736342749213)) (lf 35738356260897) (lf 9003074085041038983332) (lf 3359031)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 110016824881924623630434348) (lf 3309933)) (node (lf 12819226791) (lf 132506252353741) (lf 2056439) (lf 1597468))))) (node (node (node (node (node (lf 1335431) (lf 1925148) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 132506252353681) (lf 2056403)) (node (node (lf 7674638256168252850312) (lf 12885426228) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9076653868811560468630) (lf 6510338135) (lf 1720442135247568958)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3522871)) (node (lf 10920940892388331929636) (lf 1695939) (lf 139104396091597) (lf 3375473))) (node (node (node (lf 10134610055) (lf 10604077086) (lf 10134610055) (lf 10134610055)) (lf 91882494582086001678942224) (lf 5839151127) (lf 16980549861)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311925) (lf 122610245099679) (lf 3187075)) (node (node (lf 303139) (lf 16643981419) (lf 303139) (lf 303139)) (lf 1153027620231053472) (lf 66528037642341) (lf 3162439)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 7449927727) (lf 3506553))) (node (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (lf 7084346957107568115856) (lf 189124053827670) (lf 140754200477928)) (node (node (lf 14631026843) (lf 131954281152576) (lf 14631026843) (lf 14631026843)) (lf 4362592315) (lf 141302345490653) (lf 3522845)) (node (lf 88255274414894044026257412) (lf 15369609413) (lf 132506789388457) (lf 3539287)) (node (lf 7315234853) (lf 16040730831) (lf 141303419363537) (lf 3506559))) (node (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 1387172460461703204) (lf 68725987057741) (lf 114852565098911132447113276)) (node (node (lf 105014032031887) (lf 16643981379) (lf 105014032031887) (lf 105014032031887)) (lf 106115691405471) (lf 107598678076773038304280644) (lf 3309867)) (node (lf 100617059377319) (lf 13356277897) (lf 1925347) (lf 3391845)) (node (lf 3288719375) (lf 12396644407632502292496) (lf 1007699) (lf 131951059927056)))) (node (node (node (node (lf 4630585349) (lf 10603487262) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 5839151123) (lf 1728691)) (node (node (lf 30238650327059) (lf 15033172020) (lf 30238650327059) (lf 30238650327059)) (lf 12819341499) (lf 6510338079) (lf 141304224686305)) (node (node (lf 10805829777) (lf 15301697636) (lf 10805829777) (lf 10805829777)) (lf 106115691421857) (lf 9076870068535266394278) (lf 3211583)) (node (lf 97318121824421) (lf 1925339) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 52232641470535) (lf 16712130775)) (node (node (lf 963870386419851398) (lf 15772074038) (lf 963870386419851398) (lf 963870386419851398)) (lf 33538661785629) (lf 1008928926708908190) (lf 3326211)) (node (node (lf 1351843) (lf 136355548954736) (lf 1351843) (lf 1351843)) (lf 581699) (lf 132506789404901) (lf 3162443)) (node (lf 1925293) (lf 14832738445) (lf 132507191861423) (lf 3375485))) (node (node (node (lf 1384585) (lf 15301640227) (lf 1384585) (lf 1384585)) (lf 1466419) (lf 6241869907) (lf 8389615707)) (node (node (lf 10478164998020239958042) (lf 14362894422) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 35738356146207) (lf 123709890896033) (lf 3227941)) (node (lf 125355869642914) (lf 12027664488512300269574) (lf 16712081641) (lf 3490139)) (node (lf 11879686285) (lf 13893165199) (lf 132506789224625) (lf 9663963152))) (node (node (node (lf 927828394321764486) (lf 11274838056) (lf 927828394321764486) (lf 927828394321764486)) (lf 34638307581975) (lf 12839366271999406604316) (lf 139104127525053)) (node (node (lf 8191075032088930599054) (lf 123159664394326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105015911309471) (lf 107598678076773038304034852) (lf 3211569)) (node (lf 127005875314855) (lf 14027366537) (lf 62129722662989) (lf 3359079)) (node (lf 7449468967) (lf 14027448465) (lf 679987) (lf 286748)))) (node (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 1794259) (lf 8121131109)) (node (node (lf 47832447049751) (lf 1925172) (lf 47832447049751) (lf 47832447049751)) (lf 9224227824150620029082) (lf 6376054815) (lf 141303956250817)) (node (node (lf 123705863954577) (lf 138553766936676) (lf 123705863954577) (lf 123705863954577)) (lf 106115557105825) (lf 9076870067985174806694) (lf 3440961)) (node (lf 128104984289447) (lf 6241787981) (lf 9298226494919463764140) (lf 3473779))) (node (node (node (lf 22541129293831) (lf 1335348) (lf 22541129293831) (lf 22541129293831)) (lf 132503030833321) (lf 135804653068487) (lf 16577650871)) (node (node (lf 1319049) (lf 12885450816) (lf 1319049) (lf 1319049)) (lf 95509714830349899919622172) (lf 6510338141) (lf 3449251)) (node (lf 1351717) (lf 1630403) (lf 136905372803303) (lf 3342667)) (node (lf 1532067) (lf 5436465223) (lf 1974385) (lf 3473789))) (node (node (node (lf 13691388045) (lf 1925155) (lf 13691388045) (lf 13691388045)) (lf 3959873587) (lf 14967070931) (lf 8255135803)) (node (node (lf 34636696870935) (lf 15302418532) (lf 34636696870935) (lf 34636696870935)) (lf 4228341815) (lf 1153045214564941984) (lf 3375401)) (node (lf 30239321546759) (lf 15503909063) (lf 9150666052579048063144) (lf 3318163)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 100065222246416))) (node (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 1396149973036613654) (lf 15101305037) (lf 9445872513899808129212)) (node (node (lf 8191210140077751713934) (lf 15772336214) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 860289795624386718) (lf 8707908163813707907236) (lf 3473717)) (node (lf 127005875298439) (lf 127556637982856) (lf 68726792429645) (lf 3506535)) (node (lf 11879702695) (lf 15101206733) (lf 2007267) (lf 12214255644)))) (node (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (lf 62126769446953) (lf 1810629) (lf 7852564533)) (node (node (lf 14429708439) (lf 105565330604086) (lf 14429708439) (lf 14429708439)) (lf 68723570860085) (lf 123710025195679) (lf 1157563658807279808)) (node (node (lf 15101075617) (lf 136354877866086) (lf 15101075617) (lf 15101075617)) (lf 869299194305052832) (lf 57731273498665) (lf 3195205)) (node (lf 1044928033423917192) (lf 7315497029) (lf 62129856897071) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 12886237248) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 1108003719927611542) (lf 1153058410315284712)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 105565801365676) (lf 6510321745) (lf 3383707)) (node (lf 55528894308389) (lf 1459208065340948484) (lf 136904835915945) (lf 3359063)) (node (lf 3288703013) (lf 7449731143) (lf 13577312605488510992432) (lf 3383707))) (node (node (node (lf 96216999387271) (lf 16107462768) (lf 96216999387271) (lf 96216999387271)) (lf 33538661834789) (lf 1810525) (lf 14020088513050675347548)) (node (node (lf 105014166282395) (lf 1597547) (lf 105014166282395) (lf 105014166282395)) (lf 4228309023) (lf 6913040483) (lf 3162411)) (node (lf 56628540137479) (lf 118211393151111) (lf 876643) (lf 3490145)) (node (lf 8707709976289488437388) (lf 62128917192781) (lf 1007733) (lf 123154966773776))) (node (node (node (lf 6493974569610265067656) (lf 131952670539816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1107989974220161190) (lf 1135030266232520908) (lf 210014909087838)) (node (node (lf 53328528793629) (lf 125359358771296) (lf 53328528793629) (lf 53328528793629)) (lf 35738356162593) (lf 1892455) (lf 3408183)) (node (lf 8486322024707295297670) (lf 1695949) (lf 110016824868412175078228012) (lf 3342701)) (node (lf 16040452263) (lf 123709085556881) (lf 2023651) (lf 14362001436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24d607e82cb0609 0x24de45d84431179 0x24e64528443114d 0x9f613e86030509) (w 0xb7c142c64d0d05 0x24f62f386829277 0x1e243b3c7b30ecd 0x19ec2fa8676927f)) (q (w 0x19de3df873e8beb 0x24ea33dc7bf0df9 0x1ecc3d8473f891e 0x13f24a1c75b1283) (w 0x9c227bc4f70bee 0x5140d382dd02a6 0x1a9c35586cd0dc6 0x13f600286a50d52))) (q (q (w 0x1a024a2c195063d 0x18404149478b36 0x9ca041c39100b2 0x252e34189498bd2) (w 0x1adc35d87c30e0a 0xe4235dc7410e8a 0x9ca4a6c4a5093e 0x254604b894f84a2)) (q (w 0x1ebc4a9c7bf0f79 0x255e331868312ab 0x2a4acc64d092e 0x1804220495b8136) (w 0x12841a8843b8876 0x25764a087888883 0x3224afc5bd0cbe 0x1ef4342496184b6)))) (q (q (q (w 0x1a2c45e49638d7e 0x1a6446549658d1a 0x20ba4b2c9651216 0x259e48588cb0232) (w 0x6ea4b4c1130171 0x2e2173c2e705da 0x137c28042ed8222 0x1ef43df879c92d7)) (q (w 0x258e4b1871292db 0x464464496f8602 0x1c524b8c909105a 0x17cc32349738f66) (w 0x1eb439846478c92 0x47c08888208c93 0x134a4bbc0b912eb 0x1efc3ac49798802))) (q (q (w 0x1e4c2f8497b8f7a 0x18b432247938d7e 0x25fe29e897d8c4a 0x18fa4c0c6210c7d) (w 0x1ef434149838c4a 0x1bd24c2c7130d7e 0x1d6c26249878f46 0x262e29085c09313)) (q (w 0x20624bbc9771179 0x2e44bb811f0226 0x26361ac803292ef 0x9c44c7c67b0de1) (w 0x264e2aa86469323 0x13ca4cac58109e5 0xd5c28949978a9a 0x1d7e3b0875e9333))))) (q (q (q (q (w 0xc044cdc9730de5 0x1d7c262499d84c2 0x26861ab843e933f 0x99a4d1c64d0cfd) (w 0x188432149919322 0x269e251843c934b 0x10824d4c4a708b9 0x1c5418549ab8682)) (q (w 0x26be1ac843a935b 0x19344d8c2cd0d05 0x26d63df87129367 0xc224dbc51d11fd) (w 0x26e63de86bf0e26 0x26ee3f682ed0ff1 0x1c4a4dec7bf0f5d 0x261c13549bf8cf6))) (q (q (w 0x267418085e30e2e 0x27062a78646933b 0x6ea4e1c4870989 0x7b413849c5846a) (w 0x1bf413841ed83e2 0x271e20084da83e3 0x9824e4c25104cd 0x1e1a130c26b0bc6)) (q (w 0x272e3b7826b8f7e 0x19124e6c6211139 0x27462aa89cf8c62 0x17a434049d3939a) (w 0x275e2c085f493ab 0xdf437387570e69 0x18bc32149d9834e 0x2776318864293b7)))) (q (q (q (w 0xc824efc5550c89 0xd6400549e18482 0x2796161828093c7 0x1ba24f3c2990ce9) (w 0x2642374c1a70d62 0x17e421f499184a2 0x27a631783590c8a 0x27ae37987b30f3d)) (q (w 0x9f24f6c031033d 0x17b427549ef82da 0x27ce32d81ba93e3 0xde24fac59b0d09) (w 0x6ea4fbc3770746 0x1ecc37949f98396 0x218c474800a93f7 0x27f61ac843e91d3))) (q (q (w 0x1a124dac9b50f79 0x266c18549ff9372 0x223c08f88869403 0x278e19b89e29407) (w 0x2816477811f1175 0x67a503c2410345 0x17d2504c12f0262 0x1e8c3d04a0b8ad6)) (q (w 0x18ec507c717141b 0x1dba509c3091423 0x285e3b28a158f7e 0xa0a50cc6530d05) (w 0x1a0a50dc6010c1e 0x196422e4a1d8bd2 0x2886152899c943f 0x136a373c6e7034d)))))) (q (q (q (q (q (w 0x9ac3de4a2388be 0x166c342898b04d7 0xa3c0fe82f6944b 0x28a61358680944f) (w 0x28ae2a081710341 0x1e3431d86b90f49 0xf342da46b99316 0x28be1d585d2945b)) (q (w 0xf2c22983a90721 0x19c21d4c4d909b6 0x1dbc2804a318bf6 0x28ce26f859b0d7e) (w 0x28d62c482370bb9 0x2076408881d0015 0x207a51bc09f0146 0x28dc42488cf12b6))) (q (q (w 0x28e623580d092b7 0x4cc41d86370505 0x9040d04a3b8262 0x26fc1824a3d8aa6) (w 0x261e4c387b4947f 0x198a520c7a30f69 0x29161308a43930e 0x4fc10f8a0104c1)) (q (w 0x29261668304948f 0x99437986b50e2a 0x11ac3314a4b84a2 0x19343da8662949b) (w 0x198a35bc6f50d6e 0x42426246f58c9a 0x294602580b8949f 0x1982529c64d0cc1)))) (q (q (q (w 0x19ec3d74a5592aa 0xc14260866294af 0x1bf43df87130f5e 0xa9c32682cd04e2) (w 0x295c1384a598c3a 0x295e32682cd0cc6 0xa12335c66b0c21 0x255a3dec6bf0f7a)) (q (w 0xb3413849578c9a 0x2976389830494b7 0x9c252fc6250c89 0x94451fc2cd147e) (w 0x1ec2531c2a514c3 0x2996182897392e6 0x299e37987b30db1 0x87c2948263030e))) (q (q (w 0x1af43a34a69827e 0x25f2535c7070866 0xd1427c450b8a16 0x11ac521826292fb) (w 0x1e02521c61d0566 0x16a4536c37d0c92 0x1d063d1874094df 0x1c02538c2a50615)) (q (w 0x9c4380c7c30f46 0x1e6c3544a738d06 0x165253ac0050dc6 0x29de27984f903ae) (w 0x13a253cc25104c5 0x1afc0f84a7b8bca 0x1afe2c684f283e3 0x9c253ec5ed04e1))))) (q (q (q (q (w 0x4fc2754a7f84a2 0x1abe35886ae9503 0x61a358c7610e89 0x2a0e2948745827e) (w 0x197a542c25b0375 0xb3453f4a878c9a 0x2a2e32c86109513 0x193424782df14e5)) (q (w 0x22a42b688b0951b 0x2a465328662951f 0x994549c99b0609 0x174a54bc2a7152b) (w 0x174c2cb85db03a2 0x25ce4b986609533 0x2a6e153861d0616 0x198254ec5750cc1))) (q (q (w 0x15b454d4a9f8b72 0x1aa40024aa1843e 0x188c27946a98d56 0x7f40fb83208d57) (w 0x121c247881e9547 0x2a9e1cf865e954b 0x4c40ba8a850501 0x1b7635e86dc950b)) (q (w 0x9c4554c6bd0e0d 0x5ae0b581ba9557 0x69a35ec6bd0df5 0x15ac32f4a7594ea) (w 0x1b8e37181a6955b 0xdf2557c5e509cd 0x1e3c3c647338e66 0x2a0a558c75d0f1b)))) (q (q (q (w 0x17a44d84ab3843e 0x2ade2c784f4956b 0x1a9635386a50009 0xc7a353c78f0db5) (w 0xc1236dc2090532 0x1ec437a4ab9855a 0x292438a8abb8d6a 0x2afe12d8296957b)) (q (w 0x9d2560c2cb04ed 0x17ec1404ac384a2 0x2b1e2f48662958b 0x1bcc3d88ac984ca) (w 0x121c43946b58d6a 0x199632686648de7 0x2b223d8c5e904c9 0x2b2630e87b90df2))) (q (q (w 0x1bf4565c7bf0dad 0x2b3602480868dfb 0x9d2567c10f0171 0x9445464ad1811a) (w 0x2b561658a7e95a7 0x197a549ca9304c5 0x105421e4ad78ada 0x15d4158866095b3)) (q (w 0xdf4324875495b7 0x1d5610e830a8c93 0x2b3256ec2b30ff1 0x9ac2df4acd8486) (w 0x263c1324adf8cfe 0x2b8e25184d495c3 0x2b9627c83ab09e9 0x125c573c2d30d05))))))) (q (q (q (q (q (q (w 0x2bae04e828095d3 0x99c576c5ed09d1 0x1e8c37d876915df 0x1bee3dd87b50e3a) (w 0x1702514ca290b7d 0x18c0434af18b36 0x2bce2cd867e80c7 0x2bd605f80c113b1)) (q (w 0x155a57bc26b0b81 0x2be61b983770802 0x1f0a57dcaf70cfd 0x18943214afd8f46) (w 0xbd2580c69915ff 0x276a581c1a9035a 0x29043b44b058d32 0x10e2584c661160f))) (q (q (w 0x127421c4b0b8942 0x26f43b74b0d8832 0x137c2b685030cc2 0x1c7e3d6871e937b) (w 0xa0a4dec61b1379 0x16ca587c02f0062 0x169c4ec4b11879a 0x14f43224b138b4a)) (q (w 0x2c5e3d1878a962b 0x5f258cc7730b7e 0x183c50d828103fa 0xb7424889d89637) (w 0xee41cc857505ae 0x17042df86810cfe 0x1efc3d187870f86 0x564283876f0ee6)))) (q (q (q (w 0x140a3dfc59b0c9a 0x2c762b68b199632 0x26f258fc0230171 0x2c724dec64d0b36) (w 0x24ea58ec4df0b36 0x17bc2194b21892e 0x17be381874304f2 0x1c0c34385e904f1)) (q (w 0x1dd43d1878f0f86 0x24fc2df4b238ee6 0x2c9e2cd8500964b 0x1402594c59b0b7d) (w 0x125c2f74b2b8bca 0x9e22f7c2df012e 0x140c38e85ed0e0e 0x125c5908b230f92))) (q (q (w 0x136a383c2df012e 0x2cb623d8b2387ee 0x13a23b4c7a30ed1 0x15e409d8667160e) (w 0x153c49246678c36 0x2cc62b58672965f 0x136257ecafd0ee5 0x193457d4b338902)) (q (w 0x225c4a6881495f7 0x8ec173494d9116 0x1dd259ac3230652 0xfc426c47758f1e) (w 0x2ce625184d8966f 0x28ea333c2b50ccd 0x128426c4b3b814a 0x2b2c3b74b3d87e2))))) (q (q (q (q (w 0x2b2e2b686608edf 0x2cfe47e8497105d 0x19123b5c78f0ed5 0x18b42988b418c46) (w 0xba411d81ba9687 0x2d16191832905ca 0x1e825a3c17504fd 0xb940dd4a419482)) (q (w 0x2d2e2c086729693 0x140a5a6c6731259 0x7e44fc4b4f8b36 0x27e6012851283f3) (w 0x1625a8c6330a2d 0x1abc00243b18762 0x3440298af48d5f 0x10ea029c0fb019e))) (q (q (w 0xb0c1914b53893a 0x14ac4894b558532 0x5dc1414b578a5a 0x2d6e11087e896b3) (w 0x2562383c59b0e0d 0xf6426c4b5d85a6 0x2d8628c837a96bf 0x25ba5b1c1ff04fd)) (q (w 0x137c281496f8b36 0x2d1e31a8b4696cb 0x1e825b3c35b06f1 0x1ac421947a1962e) (w 0xb4c4b746b18f8e 0xb0c13e4b17892e 0x1f9a5b5c15116d3 0x1c6a5b6c21f043a)))) (q (q (q (w 0x1f24183871b8e3a 0x2dbe0fb827c860f 0x24c25b8c4df0a09 0xde25b9c7eb0442) (w 0x1a125bac4010a72 0x1e8c3b94b7795fa 0x1e8e1368b3a8ee7 0x2cee15e82bb0375)) (q (w 0x2de60d481b30581 0x2dbe1748b6f064d 0x231a5bdc5990a2d 0x2ba25bec7d90442) (w 0xc1e169864d060e 0xa12365c71d0d95 0x13c43384a5594aa 0x2e061ad8b7496ff))) (q (q (w 0x26e25c1c64d15d1 0x22d24dccb8305a6 0x13ea5c2c82f012e 0xa125c3c6710c0a) (w 0x4c40bd4b89892e 0x976099825c82f7 0x16c22dac5650b69 0xcdc1b245b18aca)) (q (w 0x5e6098817886cb 0x5f20bfc13102fd 0x15942d9417d8262 0x164e2b185928b67) (w 0x165a2cac5630b29 0x4bc0a545978ac6 0x536097814c8297 0x28b20a7c12f029d)))))) (q (q (q (q (q (w 0x18bc4c14a2d8aca 0x2e363178a5e9717 0x2c420fcc12f03f1 0x1a544e04b118aca) (w 0x15fe2ad857e971f 0x15ea2bec55b0af9 0x4a40b0457b8ab6 0x596094816482c3)) (q (w 0x104a0b1c12902c5 0xcbc1a744138662 0xcfe196833e869f 0x5122d4c55d0b51) (w 0x49c0a34145824e 0x272630c89c8828f 0x25f2515c0471455 0x189c55b497d8c56))) (q (q (w 0x2bae3188aea956f 0x2c52562c6311589 0x18644c84b918c5a 0x2b0604b8ac09323) (w 0xea25c3c627170d 0x18d454243a9866a 0x1bee30f86fa950b 0x26f258ec51b1639)) (q (w 0x180458d49bd8a36 0x2c4e2ae8b129637 0x1efa041c0090105 0x49c27e47bf8a46) (w 0x16356800489fb 0x22a009c6b30025 0x1b7c0d3408b8d86 0x1ace37081a68d5b)))) (q (q (q (w 0x7d20d3c6e5034d 0x1c2414641f58dd6 0xa36385828c8d87 0xdf236fc72f06f9) (w 0x1cd41be46e18e62 0xdf639b837c8dcb 0x1142209c73d0825 0x1d3422846eb8e9e)) (q (w 0x1c263ca85f088a3 0x17c2385c7990be1 0x1ecc00945f18f2e 0x1b0e3d986c28027) (w 0x7d2384c7b30e11 0x1d8436441f58f1e 0x22e3b0808a8d93 0x1b1a375c7610dd5))) (q (q (w 0x1c7414646c78e3a 0x1c763d58726851b 0x1b7a356c7ab0d59 0x1eb435946df8f56) (w 0x1b863d686e08d67 0x1b4a367c79b0d9d 0x1e6c39046d38f36 0x1c9e3cd872a8e43)) (q (w 0x69a209c79b0825 0x1d5c39141a78f06 0x1cae3ab872c8e47 0x12396c7570e91) (w 0x1d5c37240058eae 0x1cbe470800a8dcb 0x2a1c3c3870015 0xcd400543398672))))) (q (q (q (q (w 0x1cc6420800a866b 0x2a39ac8df0015 0xcdc005432b8656 0xcee19d800a866f) (w 0x2a1c0c3810015 0x21c4005438d871a 0x1cf646b800a8e6f 0x2a3a4c8b90015)) (q (w 0x2394005474d91da 0x1d5e467800a8e9f 0x2a3b0c8a30015 0x234c005478391b6) (w 0x1e56445800a8f1f 0x2a3cbc7db0015 0x21141c8400b8ffa 0x2600483908f33))) (q (q (w 0x1cba1c8c85b0f31 0x494398472f90b6 0x1cd642c87348e63 0xcea195c8430655) (w 0x20cc39b433b826a 0x1cf6428873c8e6f 0x1d323a4c83f0e91 0x217c3a7474d90ce)) (q (w 0x1d5e42487568e9f 0x1e0a3b0c83b0ec1 0x21343c7478390aa 0x1e5641b87948f1f) (w 0x2a3cbc7d10f2d 0x2a1413e400b8fe2 0x1e6e30f8a688f33 0x1d223d5c13f15dd)))) (q (q (q (w 0x284418547ad8142 0x25444df83008f67 0x4fc27747d18596 0x4fc4f8826289df) (w 0x1ff61698a128fb7 0x203241dc0451701 0x29d2420c2a5054e 0x4f4422c25504a6)) (q (w 0xdea438c26104ca 0x222e2008545068a 0x187c4fd87670fb5 0x24a400488e88fb7) (w 0x1c543b384e89147 0x15b4550830b0bca 0x22e6294861f027e 0x23a2467c0a10669))) (q (q (w 0x2bb413148d38142 0x1eec3da86bd0ed2 0x14a42b6866111af 0x9ca46dc61d027e) (w 0x2b2a46fc2cb012e 0x13c44548e18c36 0x5bc31a851291cb 0x1f24554827291db)) (q (w 0x25c12882df1642 0x164c0ed867493e3 0x2384065865e9427 0x1f04365894101b2) (w 0x125c16f8b210f92 0x53a534c56d0c9a 0x2a860cf8a858396 0x28ae0b885411456)))))))) (q (q (q (q (q (q (q (w 0x992565c2df12a1 0x27ae128863b13d6 0x1eca507ca0f0609 0x283c31d4aef854a) (w 0xde25c9c2d3141f 0x224a5cac4010aa6 0x237a5cbc8990b36 0x284449a4b9984a2)) (q (w 0x233c19b83769423 0x149c4484b9b8142 0x149c4584b9d9132 0x149c4984b9f9152) (w 0x149c48e4ba1922e 0xab43fa4ba38a3a 0x5b419c4ba5854e 0x284c3384ba79436))) (q (q (w 0x185430b89169427 0x185c30c88909753 0x29a630d8a689757 0x25423e8c2a50fa1) (w 0xb2c570c25115c2 0x2ebe0508736975b 0x170a5d8c0a10f29 0xa9449a47a18f42)) (q (w 0x2ed60b7850e9767 0x2ede37b876b09d1 0x14a446d82630bca 0x2ee62b6813f0c3e) (w 0x2d22500ca0104c5 0xca4191822f0472 0x2eee17483269693 0x22e610f82a71171)))) (q (q (q (w 0x236e46d85e91771 0x145c5dcc5990d01 0x27ca5dec6050c96 0x7462fa867503a2) (w 0x29d24f9c62f15fd 0x61a53ac15502b6 0xbe43504bbf82a2 0x2f06161831e8d43)) (q (w 0x137c2cd81590a05 0x2f162418a189787 0x2f1e1ed83df06f9 0x10fa5e4c56f0b79) (w 0x5645b24bcb8c0e 0x2f3e10f830a979b 0x2f462ad855d0b7d 0x2f4e0948127030d))) (q (q (w 0x15fe372877d0afd 0x24525eac25904e5 0x282a5ebc52d0a52 0x69c3864bd988be) (w 0x8e402c42b98572 0x192c24086828473 0x5642824bdb887a 0xb7c247868497bb)) (q (w 0x2f861aa837297bf 0x228a5f1c47d1355 0x10f45f2c4a9094e 0x10545f186370156) (w 0x2fa626f8b2697cf 0x9c25f5c0090e91 0x55c13a4bed8bd2 0x2fc632a82e297df))))) (q (q (q (q (w 0x213a5f9c2d90d05 0x2fd6093812d09d2 0x3624d7c0a9135d 0x254c4a54bf78d96) (w 0x13143b187591552 0x23ac2b684e697f3 0x2fee196833311aa 0x156c2b086611255)) (q (w 0x2ffe32688e097fb 0x10ea600c0a913f9 0x19443314c038952 0x15b45434c058542) (w 0x2a44744c078c36 0x7940f486808153 0x302e055843e9813 0x7940f18bed1811))) (q (q (w 0x8a435686ec981b 0xfa436f87388453 0x18cc1ab8438981f 0x15f60e1857c9823) (w 0x1abe19f86af0e49 0x1412392c55f09d1 0x78c5b24c138bda 0x1dac3d24c1583d2)) (q (w 0x30661ca833e982f 0x36a60dc4df09cd 0x1a4445840c38186 0x22da06dc8b5113e) (w 0x307647588e30d22 0x156c2be86e90efd 0x15842ae867e8eff 0xb1c32a8682983f)))) (q (q (q (w 0x308e1ab850c9843 0x1c92612c56b0ce1 0x2abc33047258ab6 0x30e0f380c2984f) (w 0x26820f3c0090e79 0xb0c3414c29882a 0x30b609783349857 0x10ea617c08d0875)) (q (w 0x23145f54c318902 0x30c61a48c3097d7 0x122c3414c33811a 0x30de32a8680986b) (w 0xa1a61cc7750f49 0x1df42bd4c3b82a2 0x1e142d44c3d8dca 0x82c10986e68f0b))) (q (q (w 0x16b40ba850e987f 0x23dc00487569883 0xd64056843e9887 0xd041b94c458c6e) (w 0x312638d8304988f 0x27624c2c9850609 0x2ddc5e64c4b9842 0x37636480dc989b)) (q (w 0x2a60548be50875 0x19ec4a98ab504e5 0x197c58384e6956b 0x2c1e30d8577072a) (w 0x1412192c1150649 0x137c28f8bcd077e 0x10546084be582b2 0x313e3b885049823)))))) (q (q (q (q (q (w 0x10ea628c35706f1 0x14e46284c538692 0x1a1e2cc868698ab 0x315e1f683f91145) (w 0x19ca532ca650de9 0x123c4174c598cb6 0x30b60048c2c98b7 0x2a4262ecaa90ef1)) (q (w 0xc12548c46b055a 0x120c372497392e6 0x120c3994c5f8916 0x7c436b44838916) (w 0x129c2548bea83e3 0x8ec11881ba98c3 0x2494004874e98c7 0x1c4c33d827298cb))) (q (q (w 0x2ac655884c498cf 0xd5c21d4c698b86 0x4cc545839098d7 0x2ad2545c33b066e) (w 0x7fc0bc4ab5859a 0xde2636c5130a1a 0x1022637c041080a 0xde2638c37913ee)) (q (w 0x123c4ff4c73878a 0x28ec58d4c7585a6 0xdca21ac26d086a 0xa645984a3b8042) (w 0x2d940c185be9637 0x27fa598c78d09d2 0x1dcc38b4c7785a6 0x25ec14247178612)))) (q (q (q (w 0x31e6346864292f7 0x9c263dc01d069d 0x1402164c2c902ba 0x19821dbc3bb076e) (w 0x147431d4c7d854e 0x320634b864698ff 0x2640b14c838a9e 0x321e02c8084990b)) (q (w 0x1362644c0590111 0x32362528c8b87d6 0x323e2cd864d12bd 0x1c243e04c918ada) (w 0x166c3268ade9927 0x325634589a495bf 0x1f0464bc94111c1 0x29a604b8a689933))) (q (q (w 0x326e1e9802700e9 0x21c0e783af00b1 0xf2c1b243af8102 0x15b43268a28993b) (w 0x327e34786709453 0x3252650c0230e6d 0x16043384ca38c62 0x2dbc59d8322994b)) (q (w 0x2eea653c09d05d6 0x2d1415d8b3b18c6 0x2d6631a8b58968b 0x27e24d3c09f134d) (w 0x2dec34249f98046 0x250e4a184c496f7 0x2eee3f9846b1105 0x806100825b05e9))))) (q (q (q (q (w 0x21fa654c0a50879 0x9f2655c8770a4e 0xacc4ab4cad82e6 0x1a445a2495788d6) (w 0x31e63108c78995f 0x32c631086890c85 0x32ce0528a1b087d 0x1cda650cca10171)) (q (w 0x11419c4cb5804a 0x32e62a48b40996f 0x43c65dc09b0171 0x28c05c4cbd807a) (w 0x33063168640997f 0x142e286850b0a1d 0x13d2661c2f115d5 0x80c5b14cc589c2))) (q (q (w 0x331e20a843e96c7 0x142a664c02d02f9 0x332e316853109c2 0x166c579826b0b79) (w 0x333620a842084d7 0xca2667c3450841 0x11e42fa4cd18232 0x335620085dc99a7)) (q (w 0x331a66bcafd0d01 0x146c2744cd9815a 0x100426c4cdb89be 0x4a4095827099bb) (w 0x338633d879c99bf 0x236a671c2cd04e5 0x19343844ce5854e 0x33a634c84d699cf)))) (q (q (q (w 0xb7c06c4ceb823e 0x1cfc24787c90d96 0x125c35d843299db 0x2a7e54f86808d77) (w 0x1c543e087af0606 0x94415387090f26 0xb3432683330662 0x332e2cc8cca99df)) (q (w 0x25c5c184970d61 0x1e7a358c331065e 0x42c5244ce799ce 0x139a678c2a51493) (w 0x149c679c63b182e 0x33d6199832d0c2e 0x33d267bc40309a9 0x1e4c52e4cf98ada))) (q (q (w 0x135407c864d059a 0xa9c12883330662 0x33f622188cc99f7 0x13aa67fc3530a19) (w 0x2fdc3a34d018a56 0x2fde673863a8e8f 0x1352673c4810509 0x18cc6114d0387b2)) (q (w 0xcc419786ba9a0b 0x1d1c21946bb812e 0x1d1e24b8331065e 0x2aee31d8abb0f3d) (w 0x341e26c83c901e9 0x31a684c64d0f25 0x18cc21f4d0b8222 0xcb409f8d009a1b))))))) (q (q (q (q (q (q (w 0x18ea680c6190666 0x34463b38d0f8f3e 0x75c0a54d139a02 0x25f468bc4f31a2b) (w 0x138431583451a33 0x149429588d911aa 0x268268dc86f0a32 0xcbc5ee49a18c66)) (q (w 0x18644444d1d8666 0x1a6c67c88e29a3f 0x99468486f09a43 0x14f446c4d098566) (w 0xccc1968a809a47 0xcc432587929503 0x1af43b64d258666 0x34a61a8843e9a4f))) (q (q (w 0x992695c62f0879 0x14f46604d2d8de2 0x34c63dd86f49a5f 0xc22633cc670609) (w 0x40c6764d33843a 0x34d634c864699db 0x34de3268c931365 0x94419983310902)) (q (w 0x2bf42804d398c3a 0xcbc2cd89471a77 0x186c5fd4d3d8666 0xa9c4704d3f91aa) (w 0x34ec5794d419112 0x1934199832f0b36 0x350e5c788e29a77 0x33023a3c2df0e8d)))) (q (q (q (w 0x285c68e4cc18a62 0xbc21e4d4597f6 0x28cc3b24d478872 0xd7e1af843a9467) (w 0x352616581050611 0x352e31784151a8d 0x1c1269ec5231a79 0x28c4fe46c98d92)) (q (w 0x14026a6c4150c5e 0x22dc2cd82cd16ee 0xcbc344868d11c6 0x35341954d4f8666) (w 0x354e1e885b29aa3 0x355631786950c7d 0x13d26abc62f198d 0xb421f4d598b02))) (q (q (w 0x139c49f85bc9ab7 0x33be30e8cee927f 0x3576316853d1305 0x1a5c47589b3116d) (w 0x12042694d5f8d12 0xf142594d6187b2 0x358e26b84db08b2 0x1d1a358c6b1116d)) (q (w 0x234405d8d6301f2 0x1d1e466881b012e 0x1d1e3a38455018d 0x1a2c34c86b111d5) (w 0x2344466881b0e8e 0x22dc67788888d63 0x1a643a3c8eb11c6 0x350a6b1c68b0d2a))))) (q (q (q (q (w 0x19344c9886f1a7a 0x153c69a4d65859a 0x35a628c86469acf 0x359c471859b0a02) (w 0x94430e85f10eea 0x19341998331065e 0x35966b288b71112 0x17a43bc8aa914b5)) (q (w 0xcbc2cd8d3d0a12 0x34f616681590666 0x22844688d630c8d 0x116422a8ce89acf) (w 0x4646468b2d0012 0x238c69e886e99d3 0x22dc6b3854f0aaa 0x23746b288eb19d2))) (q (q (w 0x23644688d630d62 0x22841958d5112fe 0x21bc30d8d448d63 0x153c2aa88d511c6) (w 0x33a647585190a92 0x22226a2c34509e5 0x26c17688b71566 0x34743bc86dd008a)) (q (w 0x2354471886f02b2 0x14642a4854f0aaa 0x2364450832b0c8e 0x35a468e4d6592fe) (w 0x122421987430eea 0x1d0e04b832f0662 0x1d0c6b3c99310dd 0x35444668d651036)))) (q (q (q (w 0x1ac44bf88d91142 0x359624389b28e87 0xb34475868d116d 0x166c57986850c9a) (w 0x27fc45b4d69890e 0x68407c81110412 0x54413780b91036 0x10cc284808d012e)) (q (w 0x35a43e187410ee6 0xccc198832f0b36 0x1874132426f890e 0x1d065d2850984a2) (w 0x22dc3e486bd1112 0x1a2434b8d5f11d6 0x1554243826f11c6 0x29fc4444d6b808a))) (q (q (w 0x22dc3e482cd1552 0x121c0ac86971abe 0x35a457e8d1c9abf 0x21bc6af88e30a46) (w 0x236435887431ad6 0x22846a888cd12fe 0x10c0d046b18656 0x354615282648e87)) (q (w 0x226afc44311cd 0x18a45f14d698952 0x3226b5c41517c7 0x31a22dc65b08b6) (w 0x35ac21d84591ad2 0x992063c0a306b2 0x342c05c4d698566 0xd64022843b08b2)))))) (q (q (q (q (q (w 0x9444444d6d8146 0x19344d987c10e12 0x10ec47584810c2a 0xcc446e8359018e) (w 0x35b445b80a30666 0x228435888e70656 0x31e35888e719fa 0x19c414881db057d)) (q (w 0x18a423c845b0cea 0x347c4734d6d85f2 0xd6c1bb4d1f8d62 0x235446c83451adf) (w 0x27ac28c85270a42 0x347c0228889054a 0xcac6b6868f11c6 0x1fec45086b111ce))) (q (q (w 0x135a68fc0c711a2 0x32406284590232 0x22dc34986750522 0x234423c86291a3e) (w 0x3292062c45b018e 0x30e428040c78c4e 0x9ca22dc59b0c76 0x18ea364c0d90d92)) (q (w 0x30e616689470bbe 0x3296349811f09ad 0x1fec49a89bf11bd 0x26ba68fc1131036) (w 0x9441324d6d8946 0x1fec1288d089ae3 0x185419983311112 0x1ac447380c511d6)))) (q (q (q (w 0x105466740c59142 0x34263ce863a8d63 0x241954d73942a 0x31662c08c589aeb) (w 0x2aea6bac8dd1ae9 0x13c5ca4d77855a 0xd7e051835e9af3 0x2d2a6bdc4a509a9)) (q (w 0x12846ba4b4b8c4e 0xb341814d7d893a 0x36064fd82649aff 0x360e252849f1ae9) (w 0x2fde199833117ed 0x11e4475861904a2 0xd141a983709b0b 0x361428c852111b2))) (q (q (w 0x11e44758cf911aa 0x361623b84711aea 0x149446a88e510dd 0x23961a988d90a3a) (w 0x2354295804f10dd 0x23941b88379068a 0x146423b84711aea 0x23ac6c288e317ee)) (q (w 0x239630c825108f2 0x11c46c2c3eb1ae9 0xde2472c8e5074a 0x346c1a88d87809e) (w 0x347c50888cd0a32 0x1fec45b881b054a 0x1864128811f0226 0x23941f584d51112))))) (q (q (q (q (w 0x29ac5654d1b9112 0x206c4668a6b812e 0x346c24084a50942 0x346e4448331065e) (w 0x29ae198832f14d5 0x1146c4c09b12d1 0x29ac40d4d8b8656 0x120445088891b16)) (q (w 0x1934649893a94d7 0x23aa6c5c3330662 0x206c6ba8d8b1ad6 0x29ac46684a3093a) (w 0x222430c82510902 0x19c2535c8a11a36 0xe8c1d384210c0e 0x105c50f4d8b8c52))) (q (q (w 0x363e6c58d8d9aea 0x1bc413282b30ff5 0x105c22e864b0f26 0x364630c83330662) (w 0x33ec2698d21116d 0x186467c88e307fa 0x1145b089ea99f3 0xce43fd82b307ee)) (q (w 0x235431583471356 0x210c6c88d7519f2 0x18644728d1b14d6 0x314450888904a2) (w 0x22dc1528d1e99f3 0xfdc65284d50ff6 0x233267dc8e504a2 0x23ac6c68cfb1ad6)))) (q (q (q (w 0x31468d8a6b19f2 0x2396450888911ca 0x1d1a535c04506c9 0x134c675868b0d2a) (w 0x44c259474788ee 0x238c67788b699f3 0x1a2c34a869911d6 0x33ee31089da99df)) (q (w 0x22dc69c88eb0966 0x33bc26d811f0226 0xdfc3a384771112 0x228447288e70706) (w 0x2a761558a9c8e8f 0x239c4508d1d1a45 0x33be28c8a1511ca 0x152c46c8be911a9))) (q (q (w 0xcbc677886f0a7e 0x146450a88e511ce 0x346e1288ce299df 0x191a68fc51b17d1) (w 0x33be47288e719de 0x3486472864711cd 0x188c5fd851b11a9 0x1362309c6130c42)) (q (w 0x17bc40d81191b06 0xcbc69e8159116e 0x1dd44ed88cd1ace 0xcbc309859b0a02) (w 0x239447388a10666 0x146467787650e8e 0x239c6908d231a42 0x23944738d4311ca))))))))) (q (q (q (q (q (q (q (q (w 0x17bc6b188a08bdf 0x11722f7c8e511ce 0x33a4691461388e2 0x1d1c6b1863e8e8f) (w 0x239447388a10cba 0x17f430086128e8f 0x18943a34613818a 0x23944738d850c26)) (q (w 0xe246c746138bde 0x17bc06284791b0a 0x239c30988eb0d16 0xb7c35d461391ca) (w 0x23346ba849f1036 0x22843098d7d078a 0x14fc32246138bde 0x1d1e1d28d8a8d77))) (q (q (w 0x184a472cd3f11d5 0x2a022f7c5ef07ee 0x2a0644486138c3e 0x235468e87710ece) (w 0x14f42a4886f11b2 0x191c28c88a10aaa 0x33be10f85c099d3 0x146429e8d3b11b1)) (q (w 0x33a4243868d11d6 0x9ba68ec5ef11a2 0x9be291886f009e 0x191431688d91a76) (w 0x23ac24386251a3a 0x33a42f788d10d1a 0x9bc6a74d1d9142 0x1a7c243862d11b2)))) (q (q (q (w 0x17bc46885b71a3a 0x9be52f88a119d2 0x146429e8d4f11b1 0x2344243869f04de) (w 0x228467485b70bde 0xa9c131426f9a3a 0x18943178b149a3b 0x9ca58ac26f119a)) (q (w 0x12045548d2b011a 0x146c5f48d4f0ef2 0x22dc1668415065e 0x152c3224d218d1a) (w 0x34f44378d2111aa 0x1a3445b8b1511b2 0x2284128862f19d2 0x2c5613788cd0c4a))) (q (q (w 0x1dd428085190c89 0xcbc326859b0be2 0x233431783330662 0x1894450825104de) (w 0x17c658a88eb0c3a 0x19145a1851917f5 0xcc432687930eca 0x9bc466862f0666)) (q (w 0x18742f888d911d6 0x9443128b1511d6 0x992137c8891142 0x187438585f18d7a) (w 0x22dc475864d054e 0x9445c586970d12 0x228419983311112 0x2c5613788e30a9e))))) (q (q (q (q (w 0xccc19884871a6d 0x228412885ef11a2 0x222458a88cd0c3a 0x2fee34489c0962b) (w 0x2c54475826f11c6 0x2c5464088b6962b 0x9be13788e30a9e 0x2c562ee83c70ba9)) (q (w 0x1514640c34506e1 0x1752674c35107da 0x42c1824d218b5e 0x1141e283729a57) (w 0xe1c69bc0a30876 0xcaa69cc351083e 0x34e44664d3b8146 0x11d423e8d750886))) (q (q (w 0x239c2f788d11086 0x14641bb4d3984de 0xacc022835913d6 0x107c444832b0ff6) (w 0x34e447586151142 0x17bc4688443119a 0x2fda69cc26f11ce 0x9bc47386150a3a)) (q (w 0xcaa5fbc8a104a2 0x27f620a8d3b13fa 0x23641a28bf711a9 0x27f42f986330842) (w 0x23ac4448d39082a 0x239c2f788d119fa 0x110c46849fd84de 0x2fde13788e70bde)))) (q (q (q (w 0xccc196851d09cd 0x31542e481a29a77 0x146429388e3009e 0x139c43788d9026e) (w 0x1d9c6808d3b09da 0x2fdc4668333065a 0x15ac13788e70c2e 0x54456889a08b93)) (q (w 0x35d428a841915a3 0xd5c62a83ed0b8a 0x149c4718587009e 0x3404273886f0a32) (w 0x185c4fe8333065a 0x9bc47388a104a2 0x18cc2e486ff0ad6 0x2b42680cbf7119a))) (q (q (w 0xd5c28685150c16 0x18cc45082510a32 0x185c31d8bf7119a 0x1e7c37f826f11ce) (w 0x10644d4881a95a3 0x16642d58d7517be 0x2344062858715a2 0x2fdc4668d390bde)) (q (w 0x1d9469285c90f82 0x185c4fe82511a02 0x316450826f11ce 0x26a61378cf511cd) (w 0x238c0628c7f11b1 0x15ac2e4879f1352 0x31613788e70c2e 0x3494152810b14b9)))))) (q (q (q (q (q (w 0x234431486790ff6 0x9444fe8d390bde 0x185c06282cd1142 0x1726450826f11ce) (w 0xa643fd810b1529 0x17bc46882cd0b92 0x239c30b88a104a2 0x349469645c984de)) (q (w 0x17d414c86290ce2 0x34e42db85c9183a 0x94430b89fd0cba 0x31413788e71142) (w 0x239c14c89ea8b93 0x19e22f7c8a104de 0x349469c85ef0c52 0x9bc473863b0f3a))) (q (q (w 0x149c45089fd04a2 0x185c06285c911c6 0x2354444826f11ce 0x233469c86b0818b) (w 0x27f4062862717ee 0x9be622832a818b 0x17261bb83590655 0xcaa2f7c1010ff9)) (q (w 0x10f22e4c5c9008a 0x29456c48a18832 0x18ac21049a98c6e 0x17e43058d1893fb) (w 0x2b46200837a94bb 0x172646885c919f9 0x333c0588ba714b9 0x2fde31580c51086)))) (q (q (q (w 0x2fdc26780b706f5 0x2fde02280b8899f 0x133c1958c1d8142 0x2d02267c0c50b92) (w 0x133c47385c98c62 0x31fe2a484cf818a 0x314137c41504dd 0xcbc30c845a99eb)) (q (w 0x116e46c88890666 0x116a67ec0a10655 0x151447185330a32 0x116e63f88e7099e) (w 0x133e33c856b0b85 0x21ba63fc2c30605 0x1dc44ef87671502 0x189446a832f17d2))) (q (q (w 0x3143188a5f0a32 0x18c452f8d2308b6 0x297a540cd5f018a 0x3145f4c6310a9e) (w 0x238c22188e71a03 0x33d44664a819502 0x114c2574a819502 0x23640b7886e99eb)) (q (w 0x3466062851d0a56 0x3502309ca330c25 0x1934472876b0f6e 0x1a6428c88e3116e) (w 0x235432186450d2a 0x328c475863108b6 0x18940628a8111a2 0x23ae027837a91cb))))) (q (q (q (q (w 0x14ac471886f0802 0x234422d88d50a4e 0x28ce47288e71502 0x185c0278d1310dd) (w 0x116c46a88e511ce 0x348e30782809a27 0x2e4a519c5191465 0x22dc3fd8d25854a)) (q (w 0x2a0446880f9023e 0x235447288e70c2e 0x28cc689445b88b6 0x11e4314842091cb) (w 0x25a422d881a9a27 0x2a0446888e50172 0x116e0628cfd1466 0x2682472c16f0505))) (q (q (w 0x116c4444a338bf2 0x8c0128cb288b7 0x8040194a818c6e 0x313a100c28304fa) (w 0x346443788d90fb6 0xcbc0a8816d02ee 0xcb60628333065a 0x313e46c851d1725)) (q (w 0x313a659c0c50c6a 0xcb4659820106b6 0x206c45b87fb054a 0x30744b480f9023e) (w 0xd1446a8619008a 0x116c42180c5119e 0x2332100c8890656 0x804468844304de)))) (q (q (q (w 0x184c4444201818a 0x14f446a886f11b2 0x297c1a289df0a32 0xcbc68088e30c4a) (w 0x804473863108b6 0x18c452f4201818a 0xcae31b8ad884df 0x2e2196c6311971)) (q (w 0xcbc593445b809e 0x1b4c0b246138666 0x7560ea814a8ff7 0xce2309c61311c5) (w 0x18cc21d843d06c6 0x22de11589c49037 0x29aa467c63504fd 0xf361b8837b079a))) (q (q (w 0x276246ac6331851 0x58246cc2d705ba 0x238e280850503de 0x271608681050f99) (w 0x322535c5e304e5 0xfdc0044b27852a 0x21141324c2987d6 0x1ac631586b0908b)) (q (w 0x2932593cb2701dd 0x198a526c64d0566 0x29421d4c4f8562 0x26ae23b89aa9967) (w 0x1b3c04c8bef0289 0x51637386e3000a 0x87c52d86fd17a5 0x4ac68e46cf90ba))))))) (q (q (q (q (q (q (w 0x2a2441e4bef824e 0x34063178ad899fb 0x31e25f7c61d17dd 0x15540d04d198c62) (w 0x34b6055880e9a3b 0x217269cc56d09d1 0x29421f4d3b8a9e 0x34fe02287309a7b)) (q (w 0x21746a0cb4f10a5 0x4b409485450a66 0x1e9431d4d438a32 0x3f41824d4f8d4e) (w 0x358e20085d69abf 0x2352556c45f1559 0x4740434d67814a 0x2e26bec4071aeb))) (q (q (w 0x4a452d4d839502 0x19ec6844d858256 0x140c2cd8d3a9b1b 0x34ee28c812d0252) (w 0x214a6c7c0090e61 0x203a6c8c53d1a76 0xa6433c4d9385be 0x13846114d958ad6)) (q (w 0x1a24367883c9847 0x1b3e09581290d1a 0x1a025bbcb770a05 0x12a46c74d978e02) (w 0x2bca6ccc857094e 0x47c1934d9b8902 0x19342438af29b3b 0x214a6cfc62d10a6)))) (q (q (q (w 0x368633f8af31996 0x2d3e0968129169d 0x368e32684870cfd 0x269a6d2c44310c1) (w 0x226d3c633082a 0x305c5fa4da987a2 0x15b45fa4c178c76 0x28545a74bf5909e)) (q (w 0x1fba6d5c63b0f3a 0x49c09582690566 0x27ec6d6c8350c3a 0x2fbe5f788349b5f) (w 0x2fd641a861d17e9 0x1a5c4258d9f10b9 0x36c6296863a9b3f 0x52a6d9c4431095))) (q (q (w 0xd144be84f30b0a 0x214c42784e10c56 0x146441885250a56 0x36de13a88389b6b) (w 0x14744298a2b0e61 0x36d4027888b109e 0x187431d84431096 0x36d66d7879f106a)) (q (w 0x29dc27983a706f5 0x18ac1a284e1009e 0x1484418884f10a6 0x18ec6d885190a4e) (w 0x20d430e865d10ae 0x36d442e8daf0f3e 0x18b45a788529b6b 0x2d3c6c88a5e969f))))) (q (q (q (q (w 0x36d44308daf0ee2 0x18b429b8a5e969f 0x1a5c67e88389b23 0x34ec32286470c62) (w 0x2d3c42e8d9110a6 0x1dc437f88350252 0x36d443086251b5e 0x20f469a8d9e969f)) (q (w 0x191c31888391512 0x21845a7851914be 0x36bc37f87c11b6a 0x282a5a7c8350252) (w 0x34d441e4a0b8532 0x984378867b1512 0x18c433a88390532 0x1a2c23c89830bfa))) (q (q (w 0x18a441a81270252 0x191a4c1cb4f10ca 0x36465a788650d1a 0x367e13182a50fdd) (w 0x29cc4fd85df04cd 0x4a452d82cd0dfe 0x36be41a81270256 0x121c6d7826f1071)) (q (w 0x364441e89831096 0x99c35e87789307 0x213c429861f1a76 0x49c095854b0a7e) (w 0x213a69dc983106a 0x99c2ef861f1b42 0x1b6436b89fb12a6 0x34ec418821f17a6)))) (q (q (q (w 0x31e442e883d090e 0x4ac651884b1962 0x2d3c4328835024e 0x364631889830a32) (w 0xc9a6d0c6bd04cd 0x203c6c2883d0222 0x2f4c16180970412 0x19ec3538cdf04ea)) (q (w 0x4a413386f10dee 0x20c436781270256 0x21946c888391a76 0x187c4c18519169e) (w 0x152442746cf906a 0x363a367c9830d9e 0x135c6c584a5093e 0x260e42b847909b6))) (q (q (w 0x361441e81111b66 0x1b3c4308b4f10ca 0x4a413a8097101e 0x1a4c6d94cdf8256) (w 0x1b3c4308b4f10ca 0x20d40948cdf19fa 0x1bfc4fd89c899bf 0x1b3c430812719be)) (q (w 0x1b3c6d24cdf906a 0x34ee1e284da99fb 0x20f4004811f194a 0x1fbc68982a50756) (w 0x19d430386590e62 0x20d442b829919a6 0x284a6c8c4790c52 0x105c32c8da5999e)))))) (q (q (q (q (q (w 0x2d146c583c50966 0x47c6528ca709b6 0x11e43148857024a 0x329e1698304968b) (w 0x1f3a4c1c1131305 0x3e408084db0806 0x20f44c1880f194e 0x98c4fd8715168a)) (q (w 0x33f442584791b22 0x219421181270256 0x1b3c4308619169e 0x260e66f8839106a) (w 0x28025a2cc1d0e61 0x1fbc3e782a50446 0x21745a280f9023a 0x4ac349868f107a))) (q (q (w 0x18645a78865024e 0x20e441a86cf10c2 0x21846d9898319be 0x1d0c39846cf8d9e) (w 0x1d0e120853b02de 0x19344c1ca430fdd 0x1a2434a88651096 0x2d1641a81270256)) (q (w 0x2d145a7c54f1715 0x2d3a5a2c6cf108e 0x1af41344b4f8d2e 0x166c15285030ef2) (w 0x213c429883d0c3e 0x276c2a5853f0d1a 0x4b4093812b0252 0x18945a2885d106a)))) (q (q (q (w 0x1b3c42387ef0a32 0x14c62988d409717 0x1e6c36b884f142a 0x20f410f82a517a6) (w 0x1fbc5c5883118f2 0x20d4096812b0252 0x211c5a2885d0c5e 0x2fd23cdc5190d9e)) (q (w 0x1bdc50a876b0a62 0x217409681290de2 0x21946d68519168a 0x211c3178a5f0f36) (w 0x46c19445318d9e 0x2d1642b8d8e8f37 0x2e2e04680a51b6d 0x10ec4fb84191b51))) (q (q (w 0x1cc405189f91342 0x18cc27083570a1a 0x2f4e367884710ae 0x148441a86191b55) (w 0x214c5fac53110c2 0x6244184cdf97a6 0x49c0948035009e 0x4ac0948b8a99fb)) (q (w 0x2d125c5c6cf108e 0x268421d8419078a 0x33f41bc89f71716 0x211c1ab8aa90dba) (w 0x34fc1bb4cfd8d9e 0x33f43b684eb067a 0x149c5fa885306ae 0x4b40938cdf109e))))) (q (q (q (q (w 0x218430c86cf108e 0x337e42e88350a62 0x17542ee83c70b69 0xb940dd858919fb) (w 0x34fe42b812505d2 0xc8413e81671675 0x215c09282411a7e 0x34fe6d087a890af)) (q (w 0x20c42928d418c76 0x49c095885310ae 0x218466f88350c32 0x2f4c42748578a62) (w 0x2f4e29888610a56 0x99c4fd879f0c76 0x215c3a188311b17 0x218430c81270256))) (q (q (w 0x1d0e66f88350a62 0x362a42bc1111b25 0x20d430c81270256 0xc9a6c5c53110c2) (w 0x9044c882c310ae 0x4a46c5883110af 0x14c44308835024e 0x362e3a1883919be)) (q (w 0x20d4093812910ad 0x20e466f853110c2 0x4ac6a047438e86 0x218441a8619024e) (w 0x218429288578a62 0x214c3a188310a62 0x4ac6cf47439b16 0x14c44308619024e)))) (q (q (q (w 0xa946954d41906a 0x2ce26c5c8350fde 0x3f43e7880f080e 0xa9418280f9020e) (w 0x1f3e3678847106a 0x1c546c5884b0fde 0x1d0c41e8d4113f6 0x42c4d64d4199be)) (q (w 0x17743f789fb0412 0x19c414c83a504c6 0x1864093812b0ce6 0x161c41a853110c2) (w 0x1fbc30482808fdf 0x128c6cc86371096 0xb4c166880f1072 0x337c31486cf108e))) (q (q (w 0x1d0c41e8d410586 0xb3419588388fdf 0x1d0c41e8d410fde 0x1cc2195c6cf108e) (w 0x211c19587438146 0x186460b432b8d9e 0x1fbe41a853110c2 0x1d0c36788d5108d)) (q (w 0x21723a1c6cf108e 0x1d0e3a1885317ea 0x26b6210836d09a5 0x1dec1df871d069d) (w 0xe7c2be85050a06 0x1fbc429818709d6 0x151429c8831109e 0x1b743b38a150aa6)))))))) (q (q (q (q (q (q (q (w 0x18ec3d4879f0f3a 0x4b409380010252 0x14c443086190d9e 0x16dc1958519106a) (w 0x1752000c8650e86 0x19fc18585990412 0x12dc26085190ad6 0x193437a863b0cc2)) (q (w 0x254c41a82a70c32 0x27ec3cf87150de2 0x21845f786bd0f76 0x1ac2195c0010a62) (w 0x147442786f508be 0x186436788470c76 0x27ec3cf8835054e 0x21845f786bd0f76))) (q (q (w 0x23521dfc0010a62 0x11bc3e782d31a5a 0xe8422784130ea6 0x1bd433087931072) (w 0xc095864d1b0a 0x18643678847025a 0x1bc433d8835054e 0x1af43dd89fb0e2a)) (q (w 0x4298886117de 0xefc429832b1096 0x49c09589828007 0x6000864d106a) (w 0x4b623b84711689 0x136c24e83fd1689 0x1b3c4238b3d09ae 0x1b3c4238b3d025a)))) (q (q (q (w 0x212c08f80011096 0xe001883d0002 0xcae10482990651 0x34fa1d6c3ad0b29) (w 0x218430c81270256 0x18ea1dfc8350a62 0x20d430c884f0a4e 0x14c4430800310ba)) (q (w 0xdc450a8d428007 0x99c1f583510de2 0xc1a286b1025a 0x1864093812b077e) (w 0x212c41a853110c2 0x636788470002 0x9f2001cafd15e5 0xc5605c812d862a))) (q (q (w 0x10fc398802502da 0x211c31b8415014a 0xbb2000c0010d9e 0x19ec407804f1716) (w 0x27244c886f105be 0x441c81270252 0x641a853110c2 0x2e2c37f89fb1b3d)) (q (w 0x20d430c81270256 0x211a1dfc53110c2 0x20e439886cf188a 0x99c378867b14b6) (w 0x4a409581270c32 0x218441a8001107a 0x20e41df8ba70a62 0x99c378867b14b6))))) (q (q (q (q (w 0x4ac0948001107a 0x218430c8127024a 0x214a000c8350a62 0x218428c852517a6) (w 0x215c00088310a62 0x3a60748c9a8003 0x2d92092c51d16e1 0x18b428541278a3a)) (q (w 0x4ae3158cce8253 0x33621dfc62718b1 0x148c5e144138c6e 0x13be30f84ee889f) (w 0x2932285c0fd0fa1 0x18a45f345318c3a 0x15fe2ad857e8afb 0x2c1a367c10b1521))) (q (q (w 0x41463a471d872e 0x1d0e2908c388e63 0x1eaa3a9c61915dd 0x17f45de47ab8c3e) (w 0x1f4630d8c268f9f 0x12c23f7c51f1899 0x1452256c4ad0712 0x2f32258c5110bfe)) (q (w 0x11c51545118a3e 0x203e30c89ea8a2b 0x2432418c61d12ad 0x13aa41ac5250a56) (w 0x20e626f813f0c3e 0x61a41ec2511b41 0x147c60a81f303e2 0x99a0f8c51102b2)))) (q (q (q (w 0x94430f86d913f6 0xe7c19f4847827e 0x1db427584e9001e 0x1c8c4238189107a) (w 0x56428f861f0dce 0x4fc12881f109be 0x7c600085110aba 0x104632b84110e15)) (q (w 0xcfe3998721067d 0x10443574657873e 0xe7c0e181f10cae 0x20f43b684eb09d2) (w 0x2f9413680c50c3e 0x640c385110aba 0x56428f85050312 0x99a00cc00109be))) (q (q (w 0x8f42ee44118286 0x1a244c046578b12 0x99c69384ea8d5f 0x29f4281470b8c3e) (w 0x211e0f481e50e43 0x67a0f3c91103cd 0x3da425c04302da 0x96413a484f8192)) (q (w 0x121c47d42598126 0x1f3408487ec90a7 0x3fc08187ca90af 0x94452c485790ae) (w 0x1f94004879690bb 0x219669d84d690c3 0x17024abc2eb04f9 0x1eaa4c0c1e303de)))))) (q (q (q (q (q (w 0xc421d49838ece 0x9421d49eb805a 0x25b431d4a2b8042 0x1a1252cc93b149b) (w 0x15c44ec4a7d95ee 0x427584e9073e 0x18cc1ab8b0c9523 0xb7c04b827695df)) (q (w 0x194c248867e95ef 0x124424a89d8960f 0x1c6c1814b458002 0x18bc3574b718f76) (w 0x2bd60008af48d5f 0x1efa029c00100a5 0x458947bf8002 0x21c600088709627))) (q (q (w 0x1a9253ac00114e9 0x435446a58002 0x1600080048d53 0x1ba2373c0010dcd) (w 0x437146e98002 0x1ab600086ac8dc7 0x69a359c0010d65 0x462541a78002)) (q (w 0x276600089d89717 0x8a25dec001187d 0x415c42298002 0x1dfe000877e8573) (w 0x211246cc00111b1 0x40a248458002 0x5162a589ce8003 0x6825e1c62f1961)))) (q (q (q (w 0x22aa5e6c04302da 0x2f4e4e786450c5a 0x177c50e81051529 0x2f9e169848f0d06) (w 0x1b5600286d502c5 0x2fbe454851d1155 0x191a5fac5331845 0x308e3448c178aa2)) (q (w 0x13840b785350a1d 0x23c409f88728a6b 0x155402781a2984f 0x30fe62487c89873) (w 0x2f9e08282d317ce 0x31260eb81cb0bad 0x137c2cd851b16ed 0x1a9635286c09897))) (q (q (w 0x1aa437386c50185 0x1b4c0b04005800a 0x121c34240c38dc6 0x2414004878e8d83) (w 0x31362f685028d8b 0x169c16e8d9714fd 0x4fc1334c5982ba 0x28c63048a3098eb)) (q (w 0x183430185410a1d 0x5ae098816a9937 0x28c4f58a2b1319 0x1804052828099b3) (w 0x1d442374cdf8c1e 0xee42de4d2d8dbe 0x1e744a985a10cfe 0xafa69dc7a50f1a))))) (q (q (q (q (w 0x16a20d9c1a90366 0x26fc49a4d3f83d2 0x23926a0c2cb04e6 0x18c465848e58c6a) (w 0x36161898d5c9a87 0x362e492824110f9 0x19ca6c7c5270a56 0x36462b185690c4e)) (q (w 0x351229ac6350a69 0x158c3158d458a66 0x23446a4d938ace 0x1ea455482731b2f) (w 0x366630c82510c76 0xe2c17584af1821 0x36644574d9f871e 0xb0c2218c431b3e))) (q (q (w 0xe2c3628d851252 0x19ca6ccc38f070a 0x367e2b185690c52 0x1e744a98ce71821) (w 0x339e30c82c30c76 0x198c6d0c2b3100d 0x135c3e0845f1282 0x20a4259864d1712)) (q (w 0xb0c1c7838b05d6 0xdac28b4da991ee 0x54404689690a1e 0x254453f82731052) (w 0x94431d87a91552 0x339c47b8da9115e 0xb0c2b385650be6 0x36844074ce78c32)))) (q (q (q (w 0x18642118da9115e 0x9760dc825c9b53 0x184412e827b11a9 0x36a46218633082a) (w 0xe2c1c2856919ce 0xc446cc8567071e 0x367c4968d851252 0x244212ec313061a)) (q (w 0x24a412e8d8f1b26 0x18d45da425d9b0a 0xbac5c4882884f7 0x143c018850c976b) (w 0x225a673c5670aca 0x294141425d84ba 0x36446d0892c9b0b 0x4fc4fd891104ca))) (q (q (w 0x56413889910dfe 0x22ba6c7c61904a2 0x363e1618d8f183a 0x9446c8cd8d04e5) (w 0x148404680a1115e 0x90402189250172 0xc441618d8f10fa 0x97448d830d0626)) (q (w 0xc3639788970c32 0x56453f86fd0315 0x82401a819910fa 0x26c17b46fd8a32) (w 0x9b437e80b90e5e 0xc4416181b9036a 0x191c44b825d1236 0x1bf6189830d1252))))))) (q (q (q (q (q (q (w 0x5f26c7c0a10e5d 0x2e414180230332 0x18c432185fb1b1e 0x24a432386fd115e) (w 0xc4c18881b5061a 0x1884339425d84ba 0x1bf60ac8a7e861b 0x362e29085251b15)) (q (w 0x254c6ccc64d128d 0x36ae506863a9b53 0x158c1a2862b09e5 0x166c5144dad8ace) (w 0x158c2b4830c9453 0x36be2a18646861b 0x6326d9c619112d 0x29644574db59a9e))) (q (q (w 0x36e616f8d989b6f 0x2e46ddc0a30e5d 0x36fe1a284fa9b7b 0x18ea6e0cd8f04f9) (w 0x18bc65c4dc39b66 0x314e62985069b8b 0x18ac2b385631b7d 0x371c0d7814a9b8f)) (q (w 0x15246d64dc79222 0x372e2ba89d89b93 0x36da6e6c5490c8d 0x12bc496848f1352) (w 0xc5c0888d9f1052 0x12d41c7838b063a 0x36f4022872e9b3f 0x185c43e851f1b3e)))) (q (q (q (w 0xe2c1c78c431b8e 0x4fc44b4d9f870a 0x36f26dbc51f031a 0x36da6dec035023e) (w 0x367c4828dbd1a9e 0x310c43e851f0412 0x185c1c2838b071e 0x7240f84d4f9b8e)) (q (w 0x94437e826305ae 0x1b5c50a867b13f6 0x4fc36c876709d2 0xc326cfc51f09be) (w 0x2d3c4924db78d1a 0xa646db892d0ada 0x9fc6648280969f 0x2d3c131824f1993))) (q (q (w 0x1d9c2748d9f115e 0x9740da86d913f6 0x18bc28f84df09fe 0xe141c5838f1886) (w 0x21f409f8d4f1252 0x29413e4b4f9b8e 0x61c0a88159115e 0x974104813f169e)) (q (w 0x310c43e8dc70a3e 0x187c1c2838b071e 0x37025a7cdc7112e 0x241408f8c1d02fa) (w 0x13fc12e81b50886 0x121c56f4d4f969e 0x1a6449286c50ada 0xe3c1c583850d2e))))) (q (q (q (q (w 0x17ec63c8643125a 0x353c49486311992 0x13fc12e81b50412 0x371c43e8b4f0a3e) (w 0x353e6cf8186969f 0x4fc5a788af02b2 0x147c10488970c3e 0x36b25a7c87d1b8e)) (q (w 0x19b426d4db78a9a 0xf94482811f0646 0x19b66d986b907b2 0x262c1f284791209) (w 0x19c431d87a50f1a 0x15a41048db30cda 0x8fc430825d0ac6 0x166c1c2838f0716))) (q (q (w 0x9044928d8b125a 0x251405c466d969e 0x370a35ccd8f04fa 0xf944c5878b141a) (w 0x362c33686930d8a 0xe2c11f88610412 0x24942cd8385071e 0x19b64968b4f0482)) (q (w 0x24a44a2c68d1325 0x19b65a7892d0cda 0x15b44c5cdb71221 0x18ec3d2878d1652) (w 0x264c49486151b16 0x8245a78241124a 0x27c6214d8b8cda 0x15cc2ba8829168a)))) (q (q (q (w 0x2ca416f82d705ba 0x254c3c68af30d02 0x2e431d879d0f4a 0x82435c88af009e) (w 0xe2c12e88dd0ab2 0x19342cd8385071e 0x2d3c12089250cda 0x9766c5831d0632)) (q (w 0x15b4488854b1719 0x121c25b8c43191e 0x1a6436283e515f6 0x2184104825d1252) (w 0xe141c7838b047e 0x2d3c12089250b36 0x244212ecd8b0cda 0x146428d86b99b5a))) (q (q (w 0x362e30e889690c3 0x904492886104b9 0x9765a7866d1b16 0x9440c68a6704c5) (w 0x92a336c61f027e 0x13d2430c5410a72 0x52c27a4b4f826e 0x159c2b181af1b17)) (q (w 0xbc015884e9b1f 0x36de42d8336909f 0x97448d8dbd86b6 0xb408d80b89b83) (w 0x6bc673851710c2 0x246c2b381b50aca 0x21860228dc104ba 0x16412584030101)))))) (q (q (q (q (q (w 0x2e0405c80270a2a 0x24a42218905023e 0x6bc02288610c5a 0x246c6c98385036a) (w 0x5e2125c72f04ba 0x10fc0cb80a5005a 0x18cc20a85170a1a 0x6d42b2824b11ee)) (q (w 0x370412e891b0ace 0x9760168b1e8497 0x6bc29c85410491 0x1ff21c2c24b036a) (w 0x339c6db486181fa 0x159c2b283850a1a 0xa1430a8a4c963f 0x20ec6db837899cf))) (q (q (w 0x91c12484030096 0x241412581b5035e 0x18cc47b83850886 0x9326c9c929163e) (w 0x36f45ba83790806 0x24141c28d93009e 0x2c7c31988f70886 0x92c0da81af1252)) (q (w 0x159429f8128870b 0x4a258fc3850ace 0xe1458f82490a6e 0x159c0da8565035e) (w 0x18a433843858496 0x9ea29bc5630ad2 0x9c213dc5670aca 0x2aa458fc953143a)))) (q (q (q (w 0x201a6c9c7a90f3a 0x36f644b8db7854a 0x10f26e0c4151a25 0x2744b4443d9436) (w 0x9f26e3c04f1b87 0x10c413b4dcf813a 0x7140e484e89ba3 0x36b40a7819e8393)) (q (w 0x1ae26e9c1af009e 0x2ac13e4dd58a3a 0xa6c15186e89baf 0x376e4cd83029bb3) (w 0x1b02514c51b1451 0x1a2c49289050b36 0x27ec284892d0d12 0xc0c389871512a6))) (q (q (w 0x22bc16688971b6e 0x18945c689cf11ee 0xe1448d88c50412 0x9fa6eec6470496) (w 0x22bc31889cf0bf6 0x363a6efc2c3059a 0x187c6a74d8f8c46 0x353e28f8159027e)) (q (w 0x363c4888de1912e 0x21f41c2891b0412 0x378e02583789b1f 0x956129825514e9) (w 0x374c6c7826f115d 0x5646098a5a9b1f 0x1e7450a87a91552 0x120457388289827))))) (q (q (q (q (w 0x105431b89a9134e 0xdc4637833495cf 0x37941ac872e9bcb 0x924123840710b6) (w 0x374c48281b5035e 0xd946f1485b8496 0x225a6f1c3850716 0xcf46d689111072)) (q (w 0x216c6f1804115a2 0x185431d879f0ece 0x101c2e9868f125a 0x91c2b18565120a) (w 0x14940da81af0492 0xe1448d8dd310fa 0x216e1258d8f1252 0x225a6f1c44311ed))) (q (q (w 0x2314104810b0ea6 0x21f429288070496 0x363c49483851236 0x1ae242dcdd310b6) (w 0x1a9401d46b98c2e 0x1a9630b863a8077 0xf9c39d871f1831 0x170c0088395076e)) (q (w 0x28543c684e909ce 0x1e7c3ce87a50ece 0xe1448d84df0412 0x1534488863b0ada) (w 0x24b430a80770a32 0x1c7e3188afe80ef 0x6bc12485b7165d 0x155442d824b036a)))) (q (q (q (w 0x375c4574d8f90b6 0xb0c16982cd1052 0x375e04f843a9ba7 0x18ec2a286171221) (w 0x379e31b843c9bcb 0x2d326f4c10b100d 0x158c2b48299054e 0x37ae6de88c4969b)) (q (w 0x1c6c6e983030496 0x92c46282090f52 0x36cc42d85190c76 0xc0a6f6cd8f1252) (w 0x1c6c10482c31b6e 0x225c30c863b0f52 0x23146c789290a32 0xc0a6f7c85b0496))) (q (q (w 0x2744148db705a6 0x18ec3d4871b0412 0x24a442d85190c32 0x37c612588c51b1e) (w 0x225c6f88def050d 0x2d345b483029bdf 0x17346f88def0be6 0x18ec3d4871b0412)) (q (w 0x216c28c88970c32 0x92c4628d8f1252 0x9f456782f4969b 0x92c0dc81b51be2) (w 0x934124885b0332 0x6d40d78897169a 0xafc33c41998496 0x1dc23c8629159f)))))))))) (q (q (w 0x9341248443120a 0x6d42b481af124a 0x24a442d85630372 0x92c6f688f71b1e) (w 0x2d342a9885a969b 0x37465548dd09bdf 0xb343d48c131b26 0x21f46f28c1382b2)) (w 0x6644578b4d1bde 0xe1448d885b0a32 0x92c4628d8f1252 0xcccded11ee)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835092882556359134184931999748),(1,1616859344019447902),(2,1753254225954763819422961832527388271059811970501207703556),(4,1053962173398220935),(5,1097756),(9,15384890822040441913349),(12,59488956659663841706005026728650768388),(29,2435051291319650533380),(41,386578382959305069783817540949021254983697),(49,62870636662092569238446216),(59,5111749122365144976706212260094048),(65,4746623651983288989274405549965447),(69,15827675737901775372307),(84,9150553446643297149048),(97,262460819745340580137078677510),(98,1491011),(99,9445872513900143747292),(109,9482446177196128600118),(110,129660762420795607546511374),(116,122607224676495),(146,13208413748962578186278),(147,13208413752811003355174),(148,1121527164670107874),(149,15369732306),(150,9482495749231247368342),(162,1121530463003271337),(163,10773348927599370608644),(165,11544101029),(166,15302197413),(167,15302230181),(176,10846928735012546469894),(177,10847144907794660253702),(178,10847144912193109417990),(181,8634116660276118233255),(188,819750800968704134),(189,1035927981531660455),(190,1035923583082487942),(191,1035927981531652230),(204,129204563091622),(211,1806001728584532012),(217,12886450351),(228,107598678058756990325727277),(232,5192923329947815094563755007525026),(234,11275640973),(243,1026940575633997924),(246,1396146124410445839),(248,886396201694690895436865437737),(250,128452426897000134244352014),(252,1053947328648847525),(256,67),(276,277330607695589446404865884176),(284,918840438735118477),(293,15772164273),(298,2150190453584401461496005454520324),(300,1396163716931960851),(302,11208491143),(304,169328817643556),(309,36876406948852789460844624),(311,16712007863),(317,1058473471284535465),(318,104465886920854),(322,210015110283326),(326,130870721258093759498174490),(348,307041168527758110209454997532),(356,11437445232199360462895),(371,8633945526239057166495),(374,106113543618696),(387,37782141889192951520952351),(390,1153060609539793084),(394,9482495749231247278216),(402,77378373754336014173986961),(405,1153027618216845361),(406,16711983287),(410,13221773446),(411,13355991174),(412,14161297542),(413,1859718),(415,32039854985043497856811012),(423,1468220762757849094),(431,122060220784775),(434,1035945575865442438),(446,15053020595190753755202),(448,13758644358),(450,15772475569),(451,13892862086),(454,14698168454),(456,119860593524899),(468,77379886544987041975279776),(470,1135039063399309484),(471,8154397717272777048200),(472,15906209933),(475,13208337187768711651407),(479,9445872508951535780027),(486,8818588628804915822788),(520,11363716822490753155077),(521,118210789040263),(538,69521167678161807717236870),(541,122060220711062),(542,9076798001592157913238),(544,123709488226454),(551,13208377720165559099433),(552,126941712488478997090025498),(557,11342708886),(577,14610298741271156064322),(598,123160269340830),(600,1071984270166769830),(615,61149619874779626261293144548225712176),(631,107598382910851808959569961),(635,1062977070777794724),(638,3456759802112509794809503356636015011421011972),(644,1387177408733831221),(645,26296534901074886576562205),(648,13208364209366676987945),(650,127008895213703),(664,1711436584387518493),(666,1071983720276615337),(667,140754468823260),(701,13429734148748914294828),(702,9335169512214403211384),(703,307042076661112988414421516332),(713,1080994217999302828),(714,1135039063399170220),(715,1135037413527748780),(724,13503521126143398363182),(728,131957436235982),(729,131957436039342),(730,131407076245678),(740,136904768790711),(759,36574286156377731746750481),(760,1950122414352801842),(762,1153060608667254972),(777,1612420614974136387),(803,17181909224),(804,12950091770787864870978),(811,77380587593332631719485585),(818,1711436585126035516),(819,2535603289261842429467073706270749),(821,636377653827673173427274530994),(822,257522055762161382530610438152),(827,3383639),(829,3383607),(835,1720506457483100222),(848,1157561459784024129),(850,206716307046501),(851,3481897),(852,1787965337157812228),(853,9187541525778134745284),(854,1751958533056086060),(855,1139547611097530583),(856,15369732311),(857,1769972931565568044),(858,15385147571205036277813),(859,1391681012119601212),(860,129208186511477),(861,1121531563521925289),(862,3547445),(863,76473561146694288360972484),(864,1720435537305329726),(865,126035017979635242799349786),(866,1008926177124515936),(867,3547421),(868,232751467765222564116929134614),(869,3547423),(871,37783433390982034291671069),(873,3252519),(874,252559716987521837668862312452),(877,869299192425062449),(878,3547433),(879,14352044320389790793794),(880,14499618272979467206722),(881,1783483730447679532),(882,14942340130748496445506),(883,1819512527466643500),(884,1842030525603495980),(885,129661795582611912733114394),(889,963862685744357416),(890,1711436585662906428),(893,14056905430107817418788),(894,11437445230550093045801),(896,3137847),(899,309519165813135867924619509791),(900,15385134060406556999730),(901,31435797993673398306619428),(907,1616828004515053600),(909,3547457),(910,37783433336941040001228877),(911,17181909175),(912,886458763938104537795170590758),(913,3318085),(914,13134604256868827963428),(915,3252551),(917,3318087),(918,3318105),(919,1925254),(920,495449289687171103),(921,14610298737421724516418),(922,1097835),(923,11275386920),(926,15301918820),(927,1720443783642275871),(928,1387177409069375541),(929,115466288269738199998799927),(930,89464348029142593159110694),(931,140754468610253),(932,12885999680),(934,16912531580),(935,16107225200),(937,36573843258872980180303901),(938,11806208974137992675345),(939,14362394710),(943,3514721),(944,12214911030),(947,3416421),(948,3449189),(949,3481957),(951,2941225),(953,3449191),(954,3481959),(959,307042983687456031321362907180),(961,15436136550),(962,15053047628335000698926),(966,3481969),(967,15033483360),(969,15237560107816880586802),(970,1097780),(971,9664774160),(972,8634116662475879710870),(973,1153027620096835729),(976,13909353997715502661680),(977,14429905059),(981,107605761626497342771732521),(982,105565398425664),(984,1387176312980340789),(985,36574286156377732552196128),(990,227057540513854),(991,20771479608898944531284343423091736617),(999,14094443002827449352254),(1000,940942028867007175288410374204),(1005,126034354072493372836585513),(1015,33249260523596730044178473),(1021,14647174191377277050886),(1022,36574286156377731746758687),(1031,544992733543456821),(1037,1040453574143000726),(1038,10604298270),(1048,4612122919272450531357),(1050,1035953266741813289),(1052,107598235332395619655786537),(1053,132506655137927),(1054,1950122414017257508),(1056,138542827675701),(1058,51177630859696522518938014279056539652),(1059,886458763716739078921877053478),(1061,1044935730206638215),(1063,67103426665348848495616135),(1065,1117010363385913439),(1067,86871083065377),(1069,129208186970278),(1070,4612122903329062166566),(1072,36574286156377731746750493),(1074,1153045214430617760),(1080,51177630859696522518938014279056826374),(1093,132506520920200),(1104,1108007568822427798),(1105,1117012568181407864),(1115,8633945523490613698722),(1116,37783101282017120117661728),(1127,1040435979809603750),(1129,136351724003448),(1130,15503909014),(1131,943345372769193743531072987172),(1132,262470492037476332793527459884),(1133,4612194980714644938793),(1135,11437373174605322534943),(1136,14020088513050473963580),(1137,7261830578286269596025549368918022),(1138,1040432131183288470),(1140,16644096120),(1141,127557309071529),(1142,8560329705973257527465),(1178,11806208974138932191261),(1179,1008923977161056320),(1180,1008923976489967670),(1181,1720443783440949279),(1182,210013029818430),(1183,2353039321721917269672125079879748),(1184,3416445),(1185,14056855885013754445856),(1186,139104932602025),(1187,1720442135448969278),(1188,1396183508611162134),(1189,14094708639879789994006),(1190,1013432525395492894),(1191,1396149973036736534),(1192,11437373172956055117855),(1193,3383679),(1194,3137917),(1195,869295344537821334),(1196,37783211921961260960677919),(1197,10134143006),(1198,3121521),(1199,2535603292889062664220725840937040),(1200,119859049816219),(1201,176478999003198),(1202,1157562001754161216),(1203,9297884160865784561694),(1204,123705729663112),(1205,13208364209916567396422),(1206,3137913),(1207,279805582186631672750512930848),(1208,9150310206077084893214),(1209,309521886338974364513270726688),(1210,106113677393950),(1211,675614717339238430),(1212,1153054010859307228),(1213,194072191680574),(1214,127558718603428),(1215,2040039),(1216,13577312602188096593959),(1217,126041880375620437686001705),(1218,4501428928088392564768),(1219,3121461),(1220,15348127970173423058976),(1221,15771967588),(1222,7932847631706153353351),(1223,2548021),(1224,4464391319254735306788),(1225,17181909161),(1226,76473561187228334476247236),(1227,9003074083391570215081),(1228,9076843046387410722982),(1229,2629941),(1230,19647332235247981995261984),(1231,15827743316089871400992),(1232,127008023134358),(1233,210015110414430),(1234,140754468937974),(1235,1108009217821393055),(1236,14899929271),(1237,134155519803597),(1238,77380255515906660577804498),(1239,122060220391559),(1240,1720442134173589559),(1241,1720443783441031223),(1242,3137857),(1243,8412724170455587283040),(1244,4612077867332318527519),(1245,675614715191476252),(1246,4612194981816908087334),(1247,2629943),(1248,17181909233),(1249,12986944727638753280032),(1250,711647912471830561),(1251,1153054010859290784),(1252,1387175209375014948),(1253,3023207),(1254,136905640345652),(1255,136905574121655),(1256,136905573720233),(1257,1121496923871608884),(1258,210014103388211),(1259,9445872508951536042172),(1260,262470492037476332793191841836),(1261,140754200461527),(1262,140754200461495),(1263,136905708437673),(1264,9445818439365111021737),(1265,14430036130),(1266,1107986125593690175),(1267,9445872513900344999997),(1268,1121523864993710215),(1269,122060220457095),(1270,8560185559446818193543),(1271,855784545856962695),(1272,562997785868541983),(1273,17181909207),(1274,1720437186975481918),(1275,127557107761288),(1276,9076843046387410083975),(1277,3416373),(1278,125908847050948),(1279,4058707070319363227680),(1280,287221736372624968617094840352),(1281,88517129011252),(1282,963858837386477632),(1283,8892375584755768656008),(1284,127554691555464),(1285,1153060607592603709),(1286,3449209),(1287,36574286156377732686512160),(1288,299616552193046385068060434461),(1289,633901773896676373164203933900),(1290,3383655),(1291,2941285),(1292,210013029883966),(1293,116010759012502),(1294,210013029646387),(1295,9335052421375286984858),(1296,19647332203720035019259933),(1297,1153045213624926301),(1298,36574175471425634928410672),(1299,860291444891771038),(1300,4612194981816908103728),(1301,122060220211335),(1302,131407076188334),(1303,77380144857964063808397509),(1304,1153060608667254963),(1305,134705678311574),(1306,77380587593332631719485609),(1307,14429642782),(1308,85838345315539250143535116),(1309,936857587298787463),(1310,1085473624411127944),(1311,2398346975799809458208),(1312,3121529),(1313,37783433305389451108974621),(1314,37783433390979285176983588),(1315,34155880939183128199897120),(1316,11806353092076122857501),(1317,4279937392065435312160),(1318,210564597842024),(1319,106389051217826614903808017),(1320,10738647185),(1321,1711436585663037500),(1322,37783433390988083551780924),(1323,309520072064607569498224345126),(1324,37783396497497737109364767),(1325,1396151622304153638),(1326,1044961021792911528),(1327,16712122600),(1328,2398346975800010784800),(1329,2398324456701355622429),(1330,37783211921949166332772384),(1331,2531625),(1332,309519165702383328294594666525),(1333,1396180210076278806),(1334,13540387581146570522690),(1335,2271904730338006202848682145497134),(1336,11806208970290171740189),(1337,4501428926438655279142),(1338,2150190453584585897409895756611588),(1339,5111771407403575510474127448834244),(1340,11363716799950899028004),(1341,107598936367221066481573924),(1342,34156213156235533949059120),(1343,1396149973036736550),(1344,118209782030471),(1345,89464680070535919931039782),(1346,15302271141),(1347,1711436585663037532),(1348,1396151622304178214),(1349,626472017819265695948599779462),(1350,4612122897831168360479),(1351,8855464076159572877366),(1352,32519705027659348935003224510071125509804759826468),(1353,287221736446443471758726299680),(1354,35061247124809994111172640),(1355,37783211800350326522265632),(1356,5192920853161189796119410466488524),(1357,37783433354935644281241632),(1358,114852565098911132782436397),(1359,7748821340808228381947603509018673),(1360,8560316168234394239112),(1361,1153027620096827559),(1362,117658348167263),(1363,114852565098911131373248581),(1364,3547447),(1365,1950092727203282982),(1366,14020592970635370512500),(1367,107598936367221066481573956),(1368,13614134027244725207072),(1369,89464680070542517336350758),(1370,1860038327513047062),(1371,9335097462319832473764),(1372,11806479192865823260701),(1373,4612231017760954220604),(1374,37783211921949166198513696),(1375,9224227824150620070042),(1376,11437373174605322436639),(1377,1396146124611698710),(1378,1121531010141839510),(1379,14020088509750529458227),(1380,1927609366165815349),(1381,1396163716932083743),(1382,8892267485169968095374),(1383,626473226745202411863862100140),(1384,1085495068646211720),(1385,4612122897831369687071),(1386,11437274089915827929119),(1387,114852565098911132782731356),(1388,135254830145686),(1389,114852565098911132782338093),(1390,864759852227338293),(1391,37783101313563761341874224),(1392,35062058781549237465686047),(1393,8302025743298779676831),(1394,9003056068993060806820),(1395,115461086756339855613968449),(1396,1720442133703827487),(1397,1121500773102272671),(1398,107598678076773038303895588),(1399,127008694296791),(1400,13577312602189640368176),(1401,1720442135448969310),(1402,2150128559605231334346751075393563),(1403,1396163716931960863),(1404,614087781132905173920030982280),(1405,37783101322570959992520752),(1406,3137895),(1407,17181909238),(1408,136905708282049),(1409,105565935476894),(1410,1121530462735098049),(1411,210014103625815),(1412,13171538285660035973180),(1413,9076811512392852299974),(1414,1108009218089869510),(1415,1107994922022486151),(1416,131957435981998),(1417,33551491928950896100589612),(1418,9445818463007429746864),(1419,279805581928377254618262143007),(1420,279807698323500495343442067494),(1421,9445872513900344090685),(1422,4612194981816907989030),(1423,15238406772449782194214),(1424,1720443782971187231),(1425,1153045214430601376),(1426,13171484235866900856880),(1427,67103426629303556990222478),(1428,13577312604388730921008),(1429,13208422760010325221446),(1430,1153060607928934560),(1431,136904970150000),(1432,4739395698190187053206497946864706519367958569),(1433,1153045213624926303),(1434,633898146528692006745246269599),(1435,9445818456959444705440),(1436,9445746393866908729503),(1437,9335106449725394895010),(1438,9445818456958974943392),(1439,1135024764445753439),(1440,136905708339429),(1441,16711999717),(1442,262472003526792244406432153644),(1443,1040435979809603759),(1444,633896029395852146353091379345),(1445,9445872513900143747260),(1447,9003074085041039228965),(1448,8781690634858913120422),(1449,1013430327111630998),(1450,1153027618216861757),(1451,1080989263015518249),(1452,1040432131183132807),(1453,9150233644884560322601),(1454,37783211921961261162004511),(1455,1153045214564450385),(1456,114362363740265),(1457,1108016912255041711),(1458,13208364209916567396390),(1459,1044962121102721159),(1460,100616455241791),(1461,100615380787239),(1462,1080943079768596521),(1463,9445602261084432236694),(1464,1715907196317302832),(1465,9298239956233342033961),(1466,1085494518890414216),(1467,33249297426094277888819238),(1468,16912982191),(1469,945860547475350514149565907006),(1470,8855301925678172479529),(1471,633901773896676369315980345541),(1472,1085494518889906311),(1473,1720443782971269151),(1474,9297978755151536250903),(1475,77380587570812985120686244),(1476,1720443782971244575),(1477,63472786966907651102848931733105393708),(1478,16712007895),(1479,16712081633),(1480,16712106215),(1481,36574286156377732552065055),(1482,1085491218543353992),(1483,131956831281204),(1484,11437373174605322559519),(1485,1044935729736769672),(1486,1080989263015518260),(1487,8855464076159304409142),(1488,9298240002412830990441),(1489,1080990362527146085),(1490,8389140541),(1491,950360138031841430),(1492,138553766912117),(1493,15301812341),(1494,35062058795060036347797535),(1495,100616589467688),(1496,12282159156),(1497,11806208971390018904093),(1498,945857221527236390081362845758),(1499,93393799696301145501483044),(1500,210022760923198),(1501,1134999471584419880),(1502,14905446628855839596585),(1503,10921224649951651635236),(1504,869298093987987519),(1505,139104932995287),(1506,210013231210558),(1507,123314603042287727034376258),(1508,111225344864159682825683021),(1509,1130538760830238870),(1510,1044935730676441223),(1511,11806425149670160670752),(1512,1657386792460812336),(1513,1121530463203934262),(1514,1396149973036482579),(1515,1117018059497611305),(1516,1153060605445120093),(1517,115461677146725808306569278),(1518,108202698242201285109932073),(1519,1720435537305067551),(1520,936862535100989575),(1521,16980263117),(1522,13208332683068297371689),(1523,436884902009806879),(1524,16712081591),(1525,981897982156210240),(1526,1396183508611162150),(1527,8486529194685113376822),(1528,96114140846670166331080734),(1529,1720442134173540383),(1530,1108016365720871127),(1531,10738647175),(1532,240188780772685948737334542358),(1533,16980582641),(1534,1711506404651393084),(1535,1711436585461653564),(1536,1108003719927292039),(1537,968387732626989206),(1538,14020088509750529450013),(1539,1711436585461653596),(1540,210014908588079),(1541,9076766473646994022559),(1542,1720545485649223727),(1543,277330608654923736974124138512),(1544,15503966423),(1545,113945095885364726040289321),(1546,13208337187768912715823),(1547,140754200436905),(1548,178126320082948),(1549,107598678076773038438522948),(1550,12282232967),(1551,25636462686),(1552,210013029670971),(1553,139104932995241),(1554,9445872513900345000045),(1555,8412679160296561352741),(1556,1053966022494265479),(1557,210019539697758),(1558,8634058124478226407589),(1559,122060220710935),(1560,118207567093831),(1561,118203875909655),(1562,1720442134375030846),(1563,210014103388219),(1564,136901010202788),(1565,9076653868811560337447),(1566,2271899778577775274351287710793772),(1567,1724914395572043808),(1568,74357830281905344559374511),(1569,981902380337037398),(1570,118211594346631),(1571,114362968227976),(1572,8892402627796626940069),(1573,4169428086951623770150),(1574,13208364209916566986790),(1575,114852565098911131373051949),(1576,1044962121573073032),(1577,886432171444096440866301599782),(1578,1085494518219407496),(1579,1117025213370474616),(1580,549495783079452719),(1581,1134993975838253151),(1582,2941239),(1583,14942340134597927993410),(1584,8228216242957416915008),(1585,8892384591956164354210),(1586,1080983771162443888),(1587,19647332235249081641074710),(1588,2292179711696774801765023678332960),(1589,127008492937366),(1590,609136625549358428175966994566),(1591,1085495066833854599),(1592,72544109475047531231707272),(1593,1044957722989609096),(1594,11363716822490753155113),(1595,4058707070318423572511),(1596,139104933036225),(1597,1468220762757849127),(1598,114852565098911132446892085),(1599,1441256888481579056),(1600,127558718456006),(1601,16712081601),(1602,727939573918184966781059522583),(1603,62871669684270893737582734),(1604,62871669684270893737582728),(1605,1153045214564835488),(1606,1153045213557817503),(1607,309520072839564499570479824976),(1608,309520072839546484622080311376),(1609,14130755463394307489842),(1610,139104933036257),(1611,15385147574504980783164),(1612,14130768977492731273276),(1613,1071983716921057446),(1614,1035950524204638342),(1615,76473782561672966145056988),(1616,756696557357809704),(1617,139104932864183),(1618,1139534415682830529),(1619,1441187618913255455),(1620,1108007568553951415),(1621,8855464068462723014696),(1622,855784546259615879),(1623,76473450475217251263070368),(1624,139104933036273),(1625,122060220711095),(1626,109412682375208),(1627,14161297545),(1628,16712122597),(1629,87971601645703),(1630,10671497351),(1631,118208238518407),(1632,1153058410180960485),(1633,1121496924476006559),(1634,9003074085041173471396),(1635,135254360244374),(1636,74357424264358147099312296),(1637,136904701681775),(1638,134155184300228),(1639,134155788320978),(1640,9445746381770938777759),(1641,1153060608667295932),(1642,9445818463007429894320),(1643,197370525368382),(1644,122060220252295),(1645,107598678099293235598630948),(1646,1153054010859307168),(1647,118211661512887),(1648,3088695),(1649,1396151622304153622),(1650,4612194980714980483113),(1651,563016480854884414),(1652,132506520838351),(1653,1121520017173348545),(1654,37782510779022485043200017),(1655,111225344864159681416273961),(1656,11806353092075787296797),(1657,36574286174413574290292804),(1658,1008928926910234782),(1659,1013431976714305681),(1660,8302039255747332260001),(1661,140754468937943),(1662,77380144848956866029813934),(1663,9076870068535266394319),(1664,136904097587350),(1665,1013431976714305617),(1666,1071984270166999255),(1667,633893310382754741953678794902),(1668,226507516444776),(1669,119859720757403),(1670,1040449725517054102),(1671,228706539700328),(1672,196270946680936),(1673,139103322128580),(1674,15906177189),(1675,73753035317191153525522597),(1676,139104932602039),(1677,1396151622304178198),(1678,1121493075581255816),(1679,1612350795918647366),(1680,77380144848956864486310063),(1681,1108001519562055830),(1682,299616552193046381218226233373),(1683,2924853),(1684,1108003719927685270),(1685,11806353092076257116189),(1686,262472305979671133941301526556),(1687,140754200461543),(1688,1945623766286172220),(1689,11806208975237504303121),(1690,136904768757953),(1691,968387732627292295),(1692,881451091183207301929778298916),(1693,13909394532861196697679),(1694,1108003719927611575),(1695,13503521126143398363185),(1696,19647258425752038611853334),(1697,139104932995255),(1698,1099008066954502370),(1699,1108007568553951367),(1700,11806353092075787255839),(1701,136904097587335),(1702,16711868551),(1703,3800484172986658979881),(1704,11363716802699543855133),(1705,131957436178606),(1706,9187577559523157352663),(1707,136903627686038),(1708,76473561187228334476247204),(1709,9076766473646993891463),(1710,17181909223),(1711,11806208975238779363357),(1712,1153045214429700177),(1713,8892402629997261234352),(1714,14093875475599671697463),(1715,15503909047),(1716,11363757363133736697885),(1717,16980304077),(1718,123709487833223),(1719,1044962120297414791),(1720,1387172460931506229),(1721,197370458308712),(1722,8301971678658546483336),(1723,37783396497497736975228957),(1724,132506252263593),(1725,8302025739450421870751),(1726,8892344050210917433480),(1727,1441187618913443888),(1728,1878064820314873906),(1729,968374535937245319),(1730,1108003718115508390),(1731,127557309087913),(1732,123705729548423),(1733,73753182904656193364787368),(1734,170982179242088),(1735,136904969691302),(1736,36574286156376082949226518),(1737,1697908740726382630),(1738,9335178535359059173437),(1739,15503908887),(1740,1720443784716410942),(1741,1720497661390233703),(1742,1153045212618539184),(1743,89767022214937607485693993),(1744,129201005371445),(1745,1720443784515035223),(1746,633901773896676373163666981068),(1747,127008694263967),(1748,1860055373164896318),(1749,231455318769768),(1750,15772483813),(1751,140754200436965),(1752,1693419988130340905),(1753,15771574389),(1754,36574286156368385428193288),(1755,129196978839605),(1756,14093875484396838379551),(1757,15772344471),(1758,15771115581),(1759,1099008066820260004),(1760,139103322169540),(1761,123707340349576),(1762,16711983319),(1763,123707340431519),(1764,16712032485),(1765,20771479616327491572077834781940203566),(1766,17181909221),(1767,104465886920863),(1768,130869725246509817381969958),(1769,1058464121072656447),(1770,1058473463901921383),(1771,122060220711071),(1772,15089914069593136472110),(1773,1391648023146627120),(1774,136904970141873),(1775,9187537022174278197311),(1776,8670433640934137004073),(1777,129206978551905),(1779,999917327058518166),(1780,129199126356001),(1781,15772155965),(1782,129207046119590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201c4968ba91aed 0x136c2a2845f08f2 0x14642218905023a 0x9242e685cf169b) (w 0x216c0da81af048e 0x92c4628d8f1252 0x2b3a2e7cded11ee 0x2494126807708f2)) (q (w 0x173c22189050aa6 0x37b447b81990bf6 0x6bc42d8d8f1252 0x158c0dc81b50ad2) (w 0x2940bf40778496 0x24420ccc0b904ba 0x1e746d68a1516ca 0x1dc0a886b90c76))) (q (q (w 0x166c0cb83851236 0x6bc49282490a42 0x1dc1c2891b036a 0x36dc3d945698496) (w 0x2d3420988f68b9f 0x15a42028c6f0b9a 0x92c46281af048e 0x6d40be803102f6)) (q (w 0x225a123c077070a 0x6d40cc80f90b9e 0x1dc12588c50412 0xc41b24199870a) (w 0x23dc2218905172a 0x6542b483850716 0x6622b4c077048e 0x1ae41c2891b1baa)))) (q (q (q (w 0x91c0cb81950ad2 0x6540be419980ee 0xc420941958046 0x356a123c17d02f6) (w 0x65c6ee44138062 0x65e0cc892900ee 0x66449485cd04dd 0x5ec12581af0492)) (q (w 0xe1403b81b5032e 0x5ec318863e8ad3 0xe1403b81b5032e 0x15a40cc89290c4a) (w 0x6bc12485b7165e 0x24a40da81970496 0x1dbc5b240778332 0x285c0f841978e8a))) (q (q (w 0xac414f813f19b6 0x66630e856d11b6 0x201a125c62f0c89 0x1f044a088970a62) (w 0x24b412588f71b46 0x4a448d859b0d1a 0x159c2b28699120a 0x18943238697124a)) (q (w 0x1c6c6de8304870b 0x1a1440387c90216 0x231413788af059a 0x4a448d859b070a) (w 0x1a2449285670aca 0x188412588f7090e 0x15a6323868b120a 0x21f413181370339))))) (q (q (q (q (w 0x1f240a881590d7a 0x1dc4d9825110ba 0x22ba2e7c2a70c3a 0x23dc24385cf139e) (w 0x24b41c288c50496 0x1594094891b0ad2 0x173e31288970ace 0x1d0235cc15910b9)) (q (w 0x36643e4876f8d7a 0x22bc44b885b859a 0x231431686311236 0x241434a8925070a) (w 0x15a449686470b9e 0x22bc0a88a88942f 0x159c2b2827b0a1e 0x36640a88dde84f7))) (q (q (w 0x2aa413d891b137a 0x23843d789530f76 0x285c44b82a70c9a 0x1a544928385118a) (w 0x15a449685cf120a 0x236c43e427b8c8e 0x191c34a892504f6 0x173c4828897054e)) (q (w 0xe144628569125a 0x9ec5a0891084f7 0x1184589427b942e 0x15a609b8260870b) (w 0x1bc450a844f165d 0x264c43e813f04c6 0x244430f825104f6 0x31e431888af1b92)))) (q (q (q (w 0xa6444b8d2f1236 0x173e310868d061a 0x140a50bc53d04f5 0x1da45984acf8306) (w 0x1ebc3da87b7142a 0x11ac4034b3189be 0x155443e8b310cbe 0x193413d861b0a32)) (q (w 0x1a5c492859b0ada 0x24b450b86431236 0x155443e4b418b9e 0x2d063128b40969b) (w 0x2d065a08b011209 0x2d32597cb2f04f5 0x2bcc3e187730a22 0x9ec2438b2f0b36))) (q (q (w 0x18c4457862d1236 0x2d04326862f11ee 0x20a25cac5cf125a 0x26f4383829919a2) (w 0x264c43e470780ee 0x2414597870702b2 0x246c45788f7172a 0x18b431e86310c5e)) (q (w 0x24b413d85191682 0x152448845cf8b9e 0x29ca2e7c27b0b9e 0xc7c37382c318be) (w 0x251a383c299053e 0x1f1447085bf05f6 0x28543ba89410f0e 0x19342cd856d0ee2)))))) (q (q (q (q (q (w 0x2d0623f842085f7 0x27fa5a6cb4d04f5 0x10f66e9843d0902 0x373a45cc8b9112d) (w 0x5444148b958586 0x65c39889ff115e 0x166c24388971a9e 0x2d3410f85191bd2)) (q (w 0x246c59785cf118a 0x9ec2a489110a7a 0xb3438b844e9753 0x54421e4717843e) (w 0x22bc0528897032e 0x18bc6f4859b0e2e 0x246c4888ba911ee 0x9ec28c853d0a92))) (q (q (w 0x173c4628b4d043e 0x15bc4ec443d965e 0x285422747178ae2 0x18c418588af0e26) (w 0x1a2c1868c950532 0x173c4628b2f043e 0xc365a6843d120a 0x246c18688b91259)) (q (w 0x2d342e788c5165e 0x2cc417e88e0861b 0x246c186859b1452 0x246c6f088ae861b) (w 0x2cbc10f862d0c62 0x24445a685cf118a 0x193450b830c9173 0x3254496861b0ada)))) (q (q (q (w 0x9ec28c89111172 0x173c4628b2f043e 0xc3621e8905169a 0xc3221ec03d0171) (w 0x98a13dc27b0a92 0x2382186c13f0c3e 0x26d418145cf96e2 0x4fc69c48b99b32)) (q (w 0x20a250bc61d09be 0x4dc27d4b2f891e 0x2dc61298262969b 0x122e24585a50cfd) (w 0x30da3bdc6ad0ef5 0x16842e04ba9858e 0x113432f43b98772 0xa7c3304c6f8c9e))) (q (q (w 0x11e429b4cd18ca2 0x2762697c6930a6f 0x19345794d398382 0x158c31384fa9ab7) (w 0x1acc3684d778ace 0x197c1cb85bc9b1f 0x1e343cf89410ae6 0x363c0b143978f4a)) (q (w 0xb4416386e69b5b 0x372659589469b7b 0x2ed229bc68f0a6d 0x14dc4964bb58586) (w 0x374e60e872e8a6f 0x20a43f282230ff9 0x186407c8113023a 0x1f9613d8929112e))))) (q (q (q (q (w 0x1ff613d880f1251 0x374c45788971b6e 0x231429b89250fca 0x2a043974537920a) (w 0x4e443847e58172 0x186446e855904c2 0xb442acc27b1252 0x156246ec0150606)) (q (w 0x1cbc00a88dd1812 0xa9c32686bd10fa 0x1ea438d879d12a6 0x24a444b86190c76) (w 0x1566462853704f6 0x156405c80430e5d 0x2e0c414809d0226 0x186431d879d12a6))) (q (q (w 0x225c462827b1252 0x23da2acc9050a6e 0x1e744a9855915ce 0x225c30c863b0c9a) (w 0x231413d8929120a 0x203c45745598a6e 0x14dc153855911bb 0x9ec4948897118a)) (q (w 0x2ed4160831e8a6f 0x47c03b81b9035e 0x24b431d879d12a6 0x24a444b86191a5e) (w 0x2943f2455984f6 0x156608f855911ee 0x156445787fd112d 0x1566697892d1b42)))) (q (q (q (w 0x27c13982df1051 0x156429b47e5811a 0x176229bc905112e 0x15946b14559880e) (w 0x146448280770ac6 0x358c49247fd8a6e 0x1dc2b185650a5a 0x1464482827b1252)) (q (w 0x149c4c540778a6e 0x1dc43e827b1252 0x1ff449240778a6e 0x110c494407780ee) (w 0x1d4a29bc07704f6 0x17942814563843a 0x23162cd8af30ffb 0x1aa2482c10b0ea5))) (q (q (w 0x7cc28149258132 0x93c61d498b83d6 0xa04127826495cf 0xb0c31d87a90d7a) (w 0x23dc31b80a51b66 0x9ec49488970a6e 0x29fc0c18262976b 0x1c6c55486bd0606)) (q (w 0x1f963f288ae9877 0x24a444b8bb511b9 0x287413248dd84f6 0x1e7435e8953176b) (w 0x186446e863b0f52 0x237613d8929112e 0x2372697c2cd0df9 0xbac2574d639bd6))))))) (q (q (q (q (q (q (w 0xe3c1c589a904fa 0x20f26d0c077096a 0xd146bb483d827e 0x4fc1598911125a) (w 0x6bc4e4814b100e 0x21f444b827b1252 0x18ec45787a90d7a 0x6d44d082471b42)) (q (w 0x225c30c8d6311ba 0x23dc20a827b1252 0x2943f241af8a6e 0x29445782511b1a) (w 0x186429b88f7035e 0x6be13d8929112e 0x46c03984af19b1 0x13c22d82ed0e5e))) (q (q (w 0x12d41c7838b036a 0x6bc29b88f700ee 0x14dc47b8dbb1ac6 0x91e0868d32835f) (w 0x1cba1c5c111063d 0x6e40da82f3109e 0x23dc24089a9071e 0x6bc24788290a6e)) (q (w 0xac07741b580ee 0x44439780c905e7 0x10ec2478829036a 0x23dc03b838f0372) (w 0x6d60d784810a6e 0x6be0d78b2f00ed 0x6ba0dcc62709e9 0x14dc47b81b5013e)))) (q (q (q (w 0x24a46f18076835f 0x375448d8d0504f6 0x9ec49481af0a32 0x198203bc5650ace) (w 0x16f449141af8af2 0x9ee1668680836b 0x9821c7c1591581 0x159609f8537854a)) (q (w 0xade15b81a70e19 0x159e151814104c1 0x271a0d7c2ab035d 0x60c5b2470d8d1e) (w 0x14e420083708e5f 0x201e022874c8fcb 0xf9a414c5450bb9 0x87c5e843e78442))) (q (q (w 0xd2c0aa89d8909f 0x1fee3fd86e290fb 0x231444bcb6b13e9 0x23760bb8512915f) (w 0x17f43258c2b0501 0xba409881ba91ef 0x1dc140828305ca 0x44c08e87cc9223)) (q (w 0x83610686e29237 0x24a609c82a304c1 0xc8a496c65517e5 0x168c3424b2f85d6) (w 0x94409c84fc96d7 0x17401944fd827e 0x83610a820c97a3 0x8562c0854509ed))))) (q (q (q (q (w 0x8340f1803b0311 0xee10086a90dc6 0x16f2106c29f16e1 0xec0c343e787ce) (w 0x197a01dc20114ea 0x15a45c34a758bd2 0x15a62c089d70532 0x22f25b8c1130fd9)) (q (w 0x13ea5c3c68f0d22 0x4c413f41d583aa 0xabc1304bf38266 0x94c3c94c2b8272) (w 0x141e0ac85069a0b 0x22e05e80910115 0x246447868f1131 0x13ca05ec0a10e99))) (q (q (w 0x14bc2794d638c0a 0x2f560498bd49aef 0x35da6d0c58f0295 0x1dc0dd4d7789c2) (w 0x20e03b80828377 0xb9a1d4c0770751 0x1dc3cc42e780ee 0x29de03b8a768f33)) (q (w 0x2cd254cc0771531 0x1dc0fc4b3580ee 0x2cee03b8b3a83f3 0x7425a4c0771691) (w 0x1dc00441d180ee 0x318e03b8c628013 0x22da657c077195d 0x1dc61448b780ee)))) (q (q (q (w 0x30b603b8c2c9853 0x51a03bc07702d5 0x87c2e14147838e 0x33be2cd8cee82d7) (w 0xdca6d9c0090f05 0x15041b84db7809a 0x13c2a98ad09b77 0x375600487949ba7)) (q (w 0x151c0a4858509ed 0x377608887ec8b0b 0x3d26efc4df09d1 0x2c9e04d806b164e) (w 0x19a26f0c04f0335 0x17a41314669854e 0x3796004874c9bc7 0x37a614d82a30dcd))) (q (q (w 0x198a6f5c2ad0fe5 0x137c2754de39bc6 0x2dc65b888009bdb 0x1fb46f7c10f0f95) (w 0x33562a98cd49be3 0x6ea4f7c0a113dd 0x1fe26f9c22d046e 0x33dc3e94df5823e)) (q (w 0xbc417781ba99ef 0xbc62a9837685df 0x37de0b480690065 0x17d26fcc0090015) (w 0x2f445a4dfb83a6 0xa8c0a08262817b 0x37fe00487369bfb 0x6ea700c0090ec1)))))) (q (q (q (q (q (w 0x18344764e0385ca 0x1d4a702c54111ca 0xba47014e078446 0x5a4021819a9c07) (w 0x6842a3814e9c13 0x2e4c4094e0b8336 0x383e2d186809c1b 0x37526e7c2ef1b9d)) (q (w 0xc0a708c49f094a 0xc0a709c6811a7e 0x168c2df4e159812 0x16043138d629c2f) (w 0x20726b1c0c70a8e 0x255e003813112ae 0x5860b086d30e65 0x2c42399cb110a1d))) (q (q (w 0x239464d827d0406 0x224a101c16f1c0a 0x326e579867f1996 0x2382665c149156d) (w 0x26c474495d92ba 0xfcc1ff88a29c0b 0x8b40b481a09c33 0x386e20384da82d3)) (q (w 0x176270ec4a51145 0x1a3c0634e1f8b5e 0x2cae2cd8b2a9c43 0x388e2c0854709e9) (w 0x13c6bc855313d9 0x36260218d8893db 0x1544712c6950c8d 0x2abe5578ad69c4f)))) (q (q (q (w 0x25da6d4cda90f5d 0x33e42694e298136 0xdfc1c183a709b6 0x2c5a67cca130ce2) (w 0x302470b4e2b8446 0x1aee31686ba9c2f 0x30da716c1bf0b7d 0x38be32a82571926)) (q (w 0x140a4eac9d504e5 0x372a718c59f02ba 0x1a2c4c94dcb8ae6 0x38d62bc8b449c67) (w 0x2a42550caa10341 0xbc1794e378bca 0x38e61f287e885e7 0x13da71dcaa914d5))) (q (q (w 0x375227bc5830686 0x385271ec47308f6 0x10ac4d94e1585a2 0x38fe37f87c104e6) (w 0xddc1bd83c306c9 0x390e2cc84b09c83 0x13e2722c42915e5 0x1d82723c5f30bfe)) (q (w 0x335c5b24e498136 0x393658783369c97 0x67c0bfc1f702fd 0x8242e04e4f8346) (w 0x1dec2bd4e5187b2 0x35e41d48dd28ef7 0x25546b24e538802 0xff426d4e558dea))))) (q (q (q (q (w 0x39661fc85dc9caf 0x396e05c80a10e79 0x2762320c6230c81 0x152c3234e5d8282) (w 0x398630685169cbf 0x390a588cb1111d9 0xf942e04e438692 0x28544a988ae9cc7)) (q (w 0x43411183089ccb 0x39a63c685c29ccf 0x25ba735c2d313e9 0x71415b4e6d8446) (w 0x26c3a441c58512 0x22ac6518900856f 0x4bc711885e9cdf 0x13f609e84fc9c47))) (q (q (w 0x363a738c5491151 0x33226c7c1630282 0x21c2739c27f1546 0x282c3d54e759856) (w 0x152431f4e7784c2 0x39ee2d584b09cf3 0x226273ec1191025 0x3a064478e7f971e)) (q (w 0x176a741c1d30295 0x4445974e858b56 0x168c2d08e36965f 0x38de49686850d06) (w 0x189c2798da109f1 0x3a1e02288e89b43 0x30b2744c02d0a25 0x19646318343162a)))) (q (q (q (w 0x23fa616c4f509e6 0x3562745c8750a56 0x14ac4288d598c4e 0x146409781351066) (w 0x32ae5ab8caa9d1b 0x682467c25b119d 0x30b2747ca09116e 0x189c5a583bf0c0a)) (q (w 0x149c47f4c2d8b02 0x13c5044e91920e 0x224429588689413 0x21e4296891c9d27) (w 0x13c03b8e8e9d2b 0x3a5e3e488c480ef 0x3a6650a89531189 0x3a6e0a881371321))) (q (q (w 0x2dbe088809d16dd 0x14e068805500a5 0x258202ac7330a25 0x258607a80ed093e) (w 0x23fc616c5451859 0x3a3442f4e9d920e 0x2432746c52d0302 0x341a74fc9130a42)) (q (w 0xd4c73d4d07894a 0x1afe1a186be9cf7 0x6ea742c3ed1d09 0x8cc0314ea18b12) (w 0x33fe2d58cfe80c7 0x28726efc51f1bbd 0x3a961828ea3936a 0x13d2753c2cd147e)))))))) (q (q (q (q (q (q (q (w 0x17fc5a58d8b03a6 0x1a242c086270bfa 0x2741434b4b8a86 0x19fc1638b129d53) (w 0x254c4d84eab8d06 0x33162978cc49d5b 0x2e2592cb2519b5 0x1b946de4eaf813a)) (q (w 0x19c43028d8a9d63 0x3ad616888709d67 0x3ade37e870113e9 0xafa75cc3a71425) (w 0x3ae43384ebb851e 0x3af632589e69d73 0x2ade2c78dfb156d 0x136c26c847b1c21))) (q (q (w 0x98a6fdc1130d16 0x376c1304ebf8272 0x3a8e7518a949d83 0x1c544a989fb1769) (w 0x2d325dac3030e26 0xb0c1778ec10b1e 0x376c1324ec18c4e 0x652761c251059a)) (q (w 0x18cc5fa419583ee 0x2fd604e8e4883ef 0x39ea27bc54509ed 0x188c6604e498a72) (w 0x20e628f88389983 0x213a543c615150d 0x188c73c484f8a5a 0x388e09a8e229cf3)))) (q (q (q (w 0x310273dc6191ae1 0x14e467f4c418c6a 0x1dfe0e1877e99ff 0x36c2627c61d189d) (w 0x187c2084db18c2a 0x2ca62908b288823 0x2b6a17dc51b05f5 0x146c50b4adb8c3a)) (q (w 0x22e207808a942f 0x31f2207c61f1bf9 0x18743344c7d8c3a 0x2b5e30d8ad68cd3) (w 0x372a03bc54100ed 0x156c38b4dcb8ab6 0x296630c8a588e2f 0x65a423c15d108d))) (q (q (w 0x182447b41978a3e 0x37f616b8e2e91ef 0x62592c51b1649 0x148c5984019827e) (w 0xcbe197887c9663 0x164a43ec7251521 0x13c433a81db1382 0x180421083ab0c8e)) (q (w 0x2bfc2fe84790ce2 0x388a278c68b0c42 0x187c6cf45938c4e 0x2c9e1c48b269523) (w 0x2aaa6cfc1131919 0x27d45bb87c90bda 0x196c7504aab8b36 0x176a5bbc6750bea))))) (q (q (q (q (w 0x39aa711c3ed0b5e 0xf342e94e2f892e 0x19642398cf8879b 0x285435380189cd7) (w 0x9d421685068033 0x3a860ac86ff0ee2 0x39c644f8e711a69 0x9dc282c42d0a09)) (q (w 0x3872762c6ff0ee2 0xf242d94e1d893e 0xcc6fb83790962 0x26526fbc35b02e2) (w 0x1141bc49958a8a 0x3b2620f83729d8f 0x347a751cea30609 0x2aa43b98d1b085a))) (q (q (w 0x346a765c7c90f86 0x10a4215850118ba 0x166c28d8ecb13ea 0x2c7a765c2cd09be) (w 0x1ff44a34b1f8cf6 0x157c64986809d9b 0x21e2649c5610aba 0x3b3e41a88770a3a)) (q (w 0x3b4643a85251201 0x3b4e290852510fd 0x3b5643a852d120d 0x135a746ce8d1065) (w 0x35ea76bc473093e 0x18341404d7b87d6 0x74c6c54ed98bfe 0xcda662c4e1198a)))) (q (q (q (w 0x14744494edb86b6 0x26dc4804edd9122 0x3b7e0898e52936f 0x3b86428851d10a9) (w 0x19d25d1cba31d3d 0x202274fc6050bee 0x2142771c8030a4e 0x224a772c85f0a4e)) (q (w 0x1e52773c8990a42 0x23468d4ee98136 0x27ec3b38e769dd7 0x50c4224e77827e) (w 0x159e30f856704c2 0x5924c1c9fb1305 0x1acc3688017802e 0xc2414d82a303d6))) (q (q (w 0x284a0b2c21f148e 0x19643384eed8cb2 0x3bc61a28da09ddf 0x37fa779c4e10a66) (w 0x2f4277ac47508fa 0x387426b4ef78082 0x1a4c4b8882d165a 0xa0a4b8c8c91212)) (q (w 0x3bda77cc1330262 0x260a77bc17706b6 0xb447074efb8a56 0x3bfe77988029dfb) (w 0x3c06252806501e9 0x3c0e270853312f9 0x18a42c6834709f5 0x11d423e88a29e0b)))))) (q (q (q (q (q (w 0x19645f188a29e0f 0x192c5744f098c0e 0x13a41cf8b449e17 0x97c50e8e0f09d6) (w 0x143a786c5e90bda 0xcdc4764b119622 0x6c458848ed8676 0x2c460b78635026a)) (q (w 0x98413382531e19 0x103432984509e1f 0x181c64f44518922 0x2f422c3c58717c6) (w 0x96c143403f807e 0x3c4e12982649e23 0x3c561a2840306f5 0xa8c13081bf0615))) (q (q (w 0x31d630f8c749e2f 0x3c6643287471ba9 0x321668d8c851511 0xcd278dc6070255) (w 0xd1e1a383910012 0x609f81390001 0xc2c18282c71779 0x3141288000977b)) (q (w 0x11f46ea400184da 0x1b4c6424f1d88ea 0x54c53f4c858dc6 0x87c4824f1f85ba) (w 0x11a623489d8920b 0x2ed64948eb51769 0x3bf24b0c05d12c1 0x88c3e94eb58bd2)))) (q (q (q (w 0x2db443f4f21843e 0x3e408e87531e42 0x145c1ea80329e47 0xa9473d436186c2) (w 0x3c9e3b0800b1e4b 0x22c2794c5411bed 0x2dc2795c8091e4a 0x3e4415891b1c0e)) (q (w 0xf1c004491b8226 0xa944004f2d8746 0x3c92798ce7b1e5f 0x1af47984f258d7a) (w 0x19d47858b709e67 0x344a785c299054a 0x3cd61c88339066a 0x11e44e34f378012))) (q (q (w 0x2bb41864f398d1e 0x4fc2744aed827e 0x15ac2c088ff1e77 0x3cfe09f82609e7b) (w 0x1e127a0c87511fe 0x380c3cc47858dd2 0x63453382609e87 0x3c3a533c0b9006a)) (q (w 0x2a0c0c6816505fa 0x87c1518201027e 0x6366ed830c82cb 0x31d217ec2510619) (w 0x25446edc6ff13f6 0x15040d14f0f84a2 0x32b27a2c881009e 0x387a656cb3b061e))))) (q (q (q (q (w 0x3d1e59d866f062e 0x11d47a4c4170841 0x9446ed4f4b8c52 0x3d3e14c8e7a9e9b) (w 0x32ba7a8c04f1479 0x14bc6624f538222 0x6b417b452f8b02 0xa943fb41ad8352)) (q (w 0x3d3437e42f7913e 0x3d5635e8c74998b 0x187c09f8ddf0eda 0xa64339476d84a2) (w 0x1db458d830c9eaf 0x2d2c31f4f5984a2 0x358c32c83469eb7 0x47c79c4d63818e))) (q (q (w 0x3d7e19e84ee9ebb 0x39da7b0ce770f3d 0x263c5654f6388f2 0xb9c128882104c6) (w 0xa646578327114e 0x213415d8c63057a 0x3d963038420931f 0x21344c783ed1e8d)) (q (w 0x2b2c410498f827e 0x21346578b35114e 0x3d1c7a688a69e8f 0x3c3a7a3c84d195e) (w 0x33fa787c8a705be 0xb0c3434f678c6a 0x33fc6318e730bb2 0x1814304864b0cb6)))) (q (q (q (w 0x2402343c6730bfa 0x3cf46ef84dd1ece 0xfb4343813f0ad6 0x1e7c3ce876712a6) (w 0x3c3c24b8e8b109a 0x24245d58f4712ea 0x1a1e447887511fe 0x982787cf630f3d)) (q (w 0x15147594d279a4e 0x1762759c2bd0b02 0x11f436285af07da 0x2cec6318eb308ea) (w 0x160442686290576 0x138c2db884d1d3a 0x3ace1e885d89d3b 0x387a79ec14b09f5))) (q (q (w 0x387e15d8b3b18c6 0x8742ec83f50fbd 0x154c7114f478412 0x2dde59d8b769c47) (w 0x9043c7814f1c11 0x18a44268b770352 0x1b141208e229ed3 0x176a711c47d08ea)) (q (w 0xfb47428379145a 0x1b147118553009e 0x28b6120847d08ea 0x13c711c3ed06f1) (w 0x3dae28c89b706a6 0x3db623a847d0d89 0x332c6f98d210375 0x151c2c086050cb6))))))) (q (q (q (q (q (q (w 0x53c4f683368cb7 0x196c6b149ed9af2 0x332e19a84208cb7 0x181c3a383910012) (w 0x47c67c84db1cd6 0x4aa67cc4790c52 0x136c3a38c65082e 0x21923a3c479023e)) (q (w 0x358e23c8d21823e 0x33e26f9c3eb09a5 0x134a735c4791a42 0x3d744604f6f87ee) (w 0x3dce10e850a9ee3 0x3d2a7bac5b50bb1 0x2dfe314865916fe 0x13627bbc3910671))) (q (q (w 0x6827bcc3f1094a 0x8c459d4f7b8486 0x3dfe08f8e529efb 0x321a7c0c11b195d) (w 0xc22119c1a90466 0x60c0934f838416 0x3a12093c6171bbe 0xb447c14e858a72)) (q (w 0x3e167b0888e9f07 0x3d847b6898f0d0d 0x18e4314863b111e 0x23fc30b8e8b10ea) (w 0x1af42b246878886 0x263e30b863b0f52 0x3a2c43a8801111e 0x110c34388bd11fe)))) (q (q (q (w 0x2140ec8c868d0f 0x3aec14880ec990f 0x3a743434ebb857e 0xd142b44e9d8886) (w 0x3b4431d87a90d7a 0x110c31486190a5e 0x15a6221888f0d0e 0x8247a383c71051)) (q (w 0x3d1e40087531053 0x27464381cd1d75 0x1f7c41083f500ca 0x3d1c07c810701fa) (w 0x3b4431d8c13114e 0x223c29786191202 0x200445e88750b02 0x14641f685d29d77))) (q (q (w 0x11f475d8f6c9e8f 0x3a7434386290ad2 0x20a43d945698886 0x16ac7a348298c32) (w 0x151432b4ebb9da2 0xfd403282330376 0x41c07e87df1042 0x1604152882901f2)) (q (w 0x3aec4478801109a 0xefc4eb847d1eda 0x21d474e88bd0ad2 0x8ce34385810886) (w 0x49a00bc017030d 0x1e7c3b38b290b36 0x1e943c6879d142a 0xefe58386e4824f))))) (q (q (q (q (w 0x2bca0e6c1cd0491 0xc9a124c9f517e2 0x3092117c22f0236 0x15ac27945698c96) (w 0x18a47b286748d0f 0x275e0ac8e989053 0x1c425f8c1511d31 0x2d1c48041a7834e)) (q (w 0x229c5a28e0315e6 0x17a412882530ae2 0xc34576839f049e 0x213448188d10fb6) (w 0x2ca2388c76703c2 0x1e744a98af30ad2 0x3cf22b4c7a50f1a 0x15ac3388605068a))) (q (q (w 0x3c0a3edc6291652 0xb0c1174aed8296 0xc9a117c49713ea 0x8bc41082e7022a) (w 0x1f6c10482210fbe 0x1e943c68aed1202 0x1e744a9871111fe 0x18ec3cf87a90d7a)) (q (w 0x213459d888f0c32 0x3b544838299057a 0x2d1e22188750466 0x17041cc8c2b0afd) (w 0x1af42cd8b29160e 0x1e343ce89530f52 0x15fe30c863b0f4a 0x18a427085331b15)))) (q (q (q (w 0x4541f78c86984b 0x1f7c11780671042 0x24042bf82090442 0x3db433783b5184a) (w 0x1c4447f8b4708fa 0x1e7c3ce86bd12a6 0x223c30c863b0f52 0x197415e8b3b1002)) (q (w 0x3b5443a884d11a2 0xa641198443120e 0x185c7c2863a80cf 0x15fa08ac87511fe) (w 0x18ec32e8569092a 0x14cc55b422f8c32 0x8bc48084e115da 0x87c4688629111e))) (q (q (w 0x22f408a84e310ea 0x8cc76a890700ce 0x8be22188010886 0x6cc1e281cd190d) (w 0x229c161809d01ea 0x1c6c0328d7f0606 0x3f43d487df1042 0x1ecc31d80f9020e)) (q (w 0xa6476a88ff0c2e 0x21d448388bd043e 0x74c78141b39002 0x223c2bf8901184a) (w 0x87c76a88d10cba 0x19bc43a8907117a 0x6cc27183b51002 0x19c117847d1eda)))))) (q (q (q (q (q (w 0x452033c2330886 0x45611984431daa 0x18ec3d486bd04c1 0x21f20d9c13f0c2e) (w 0x166c26f8155160e 0x9fc16187ce839b 0x18240e6890106a6 0x1eac2b586730bfa)) (q (w 0x6cc4e4829d114e 0x23443148a8302a2 0x1d9c3d486bd0dba 0x18ec3ce89530f3e) (w 0x73609f83b50c2e 0x824110879b0fbd 0x223c45e81cd045f 0x21d447f81151eda))) (q (q (w 0x19c11989071daa 0xc9441041158886 0x88424b82c30fbe 0x1f6c57986810412) (w 0x192c57689010b36 0x18a42fa86750b1e 0x8cc221890710ea 0x8bc2bf41cd80ce)) (q (w 0x3db41da8ef31202 0x1e944a9878d039a 0x197430c863b0f3a 0x241c76a887511a2) (w 0x138c03382330886 0x110c45e8115111e 0x6ca08ac4431002 0x3b5443a81151e5e)))) (q (q (q (w 0x23fc44782330886 0x2bb448041b38886 0x87c2b5858f1652 0x6cc43a8907022a) (w 0x186431d87a50f1a 0x73611984431daa 0xed4779857f1201 0x19740e685f51eda)) (q (w 0x87c0338ed511a2 0x21d41198907022a 0x223c0d984e30886 0x19e22188010886) (w 0x4562ce834b12d5 0xc2a0d9c84f1245 0x9220e6c2a90426 0x254c74c89f503d6))) (q (q (w 0x21b4348887e845f 0xfec1f78dfe8493 0x3c5c10588708553 0x5430c82a50ea6) (w 0x248c100874f1132 0xfee0bb8032864b 0x203a2cec1311ea1 0x166c583466f819a)) (q (w 0x1e6e17086848e23 0xd14027854d06f5 0x24e04989248f9f 0x6d62ad855d0369) (w 0x27ba3edc60b0d7d 0xd141ba484f8586 0x10bc28043758a9a 0x15344be442f8bd6))))) (q (q (q (q (w 0xd1476d8376924b 0x149c45f8a83809e 0xcd255bc83f0a32 0x13c1bc837b06b6) (w 0x13ca576c5191dca 0x2a0a1d1c3a70746 0x231a5a3cf03025e 0x1f6c5f14ab7956e)) (q (w 0xddc1e183650012 0x18a402787cf1e96 0x14645d187db868a 0x212c11b814e984b) (w 0x373c0914c87979a 0x3a3c17288ce9b9f 0x21b478788be919f 0x2e1c79c8f5d1406))) (q (q (w 0x223a74ecbab0c76 0x21d445388ff107a 0x2e1c74e82329d77 0x204a119cecf0886) (w 0x3b5643487f31766 0x3c3c12888df1045 0x3b6e34787a91552 0x3b6c449838f1029)) (q (w 0x1ea4554871b1daa 0x22a47b18884871f 0xe3a779c68f10d6 0x11e434789c70226) (w 0x1ea43cf8ebb1de6 0x3b3c2218bab0c76 0x364c31d438f8466 0x18ec30c888e9d77)))) (q (q (q (w 0x3b444538b871826 0x110c480806710ea 0x11e478d8c9e9827 0x18a41c785811826) (w 0x110c7978f3e871f 0x186431d87a90d7a 0x4dc29b88009827 0x304c47f8345042a)) (q (w 0x186431d87a90d7a 0x19c5c38875111e 0x8562218ed10886 0x1a3c3ea8f630fc1) (w 0x304e73e886c8a6f 0x16041a285450799 0x1a3c2008233079b 0x3832119c423042a))) (q (q (w 0x254c07c81131e16 0x18a4434863b0f3a 0x11e434789c70886 0x2c41404c9f9756) (w 0xb0c33a85fd0c12 0x8743d983090532 0x11e4314811d0a6e 0x1c6c3cf80f90d1e)) (q (w 0x327c5d5863b0f52 0x327e23c868f138e 0x161e23c86290b0d 0x2ba66538ebd15d1) (w 0xf347678c9f0465 0xe3c10a868f0802 0x85c0d342158846 0x15a411781550caa))))))))) (q (q (q (q (q (q (q (q (w 0x1e744a98e9915e6 0x21fc68f8876834f 0x8ce5d4832e845f 0x28544a98e450a01) (w 0xe3e2f085df0b36 0x243423c8e771125 0x33e41a28f4a879b 0x47c6908b2d1bfe)) (q (w 0x99267cc4790d26 0xa94706c5671d6a 0xd343f988691c8b 0x1af450a8953045e) (w 0x185c31d87a90f3a 0x21ec4378ed310ee 0x21d467c886d10fe 0x8be21182150886))) (q (q (w 0x254c14382c313e9 0xbc018886b0902 0xdcc40784d50f3a 0x1141528f230c76) (w 0xce461487f30c32 0x3d2c43486010c1e 0x21b411783450256 0x20cc769842319f2)) (q (w 0x21d423c821510fe 0xa2479f422f8886 0x15bc197888f186e 0x347c5b28b070ae2) (w 0x241c481859b024e 0x28544a987a90d7a 0x3b4c221863b0f3a 0x23fc1178617042a)))) (q (q (q (w 0x17945794cf98886 0x15fc2e08495076e 0x1e343ce8953142a 0x166c30c863b0f4a) (w 0x16f41ec80828aff 0x19e42b5858d0b1e 0x83c3ef8e750532 0x166c2bf82090442)) (q (w 0x138c48188d10cba 0x1ea435e80151002 0x186431d87a50f1a 0x1e3c4478607008a) (w 0x3d2c2218629199e 0xf3c0434083868a 0x12c08d83ef06e6 0x15fc10482210fbe))) (q (q (w 0x234432e88bd111e 0x3db440086a10886 0x33e427183450106 0x19c1178ed30c72) (w 0x20e2218215120e 0x231c2c7c6931cd5 0x39ac45f46a18846 0x108c7354cf98846)) (q (w 0x18ec3cf8e77110e 0x11e47698cf90c2e 0xa2479f888699f3 0x2d94583832f186e) (w 0x254c2b8856f1a3e 0x1e7409386bd142a 0x166c30b863b0f52 0x33e434988c3117e))))) (q (q (q (q (w 0x202267cced30d42 0x1ea435e88990aca 0x3b4c48986170c76 0x15bc1194e6b99f2) (w 0x347c5b28b070ae2 0x1e340d9859b1652 0x1e743d28a1512a6 0x85476986170c76)) (q (w 0x200a119c22f043e 0x8cc448821f0afe 0x19741008cf91cd6 0x854041822f1da6) (w 0x15a46b085c08467 0x15a62cd87a50f1a 0x33e61bd802506e1 0x231c3498d630e8d))) (q (q (w 0x17b456785688e8f 0x1af450a826104ca 0x186431d87a90f3a 0xe3c3c34acf8b36) (w 0x15a62b48b290c76 0xec1cd83950025 0x195404583b713b2 0x60c0c285e90bca)) (q (w 0x231457981a702b6 0x134c2408c1f13ae 0x1e3458385bd07b2 0x1e9436e8a1512a6) (w 0x1ea43cf879d0f4e 0x83c10b859b0402 0x2dc1b940138ad2 0x1f0c3b985010692)))) (q (q (q (w 0x134c26d848115e6 0xe3c3c385bd07b2 0x4c31d85df0bc2 0x15ac2cd8acf0fea) (w 0x18a441486710532 0x4ac30383451da6 0x1f62009c74708f2 0x824110802b1aea)) (q (w 0x114614857f06e6 0x1a4c3a488870ff2 0x197410087470026 0xd147a584e31da6) (w 0x2ed417f8a1c8027 0x254c240832504ca 0x1e7426a871b0d7a 0x30a41528f230f52))) (q (q (w 0x1d3c404863b002a 0x80449188990c32 0x22e74186788077 0x1e34594856b09f6) (w 0x18a430c863b0f4a 0x56e10f83451da6 0x242c6808b1e09 0x114614837306aa)) (q (w 0xd147a586290f2a 0x11e4095860b0c0e 0x3b4c01d815b0117 0x182c30383451e96) (w 0x4e00984790256 0x8ca01dc0a7050d 0x85411780830026 0x21e434983cc8027)))))) (q (q (q (q (q (w 0x243430b863b0f3e 0x4c48082151d2a 0x159444940838886 0x1af404188c1100a) (w 0x243430b863b0f52 0x4c10a88791d2a 0x16346908db28107 0x3d2c31486930ce2)) (q (w 0x20c0958607068a 0x110c009890108f2 0x22ac760828682b7 0x203c0178031104a) (w 0x1d4c152837301fa 0xce440280451852 0xd147a588550116 0x4ac305860f0c02))) (q (q (w 0x56c460821f08f2 0x3a5443c891d0106 0x110c10a80131202 0x2e1c5168f688027) (w 0x27d2041c443117a 0x2b2c24b88a7109e 0x22c71488208117 0x1e7455489530f1e)) (q (w 0x20c483888f0f52 0x23fc30b863b0886 0x21f2041c04f0886 0xd340f580c30282) (w 0x2d9458389f5125a 0x166c24b8acb1a3e 0x1ea455484df0c2e 0x254c50a879f0ece)))) (q (q (q (w 0x26dc041408b8f3a 0x27b2041c0130886 0x20fc2a98401146a 0x56e2218b871eba) (w 0x16f20c1c0830026 0x276438b87d907c6 0x1d240a0829d007e 0x944718826704ca)) (q (w 0x371c15b889f0ff2 0x22c1a481511032 0x45468f8b65160e 0x1af450a89530f1a) (w 0x18ec3d4879d0f4a 0x137c30b88c30302 0x163c45f88c70b36 0x108c2c788870846))) (q (q (w 0x2e8c04182010026 0x15bc0b0403f8306 0x1e3a041c5bd1302 0x3cc44538553190e) (w 0x223c31d87a90d7a 0x22e22188ff0c2e 0x3cca0b0c2a51abd 0x18ec3d481838886)) (q (w 0x110c47f888f0c2e 0x10a404e8896830b 0x166c68f882116ca 0x1e7450a89531c5e) (w 0x110c48386170c76 0x23fc0458185114e 0xfc0098443136e 0x254c78583048117))))) (q (q (q (q (w 0x18ec3d4879d0e36 0x1f220c2c0f90c32 0x1e74574863b1c76 0x125c04b8ab50e26) (w 0x44c1668185102a 0x18a43478f3901f2 0x3caa0c2c4790886 0x254c68d842b13ea)) (q (w 0x1ea43ce8aa90d7a 0xb3413686190c76 0x125c04b8ab4834f 0x347c21489f4841f) (w 0x28544a98899042b 0xb3430b863b0f3a 0xfc0c281a71122 0x32746bc41858116))) (q (q (w 0x1c4f641a792f2 0x154c20081a7146a 0x108c0d3c68f08f2 0x2ca210bc08b0026) (w 0x1c5c43e80c3037e 0x4545b28b07069a 0x22c4456859b1a3e 0x1e7c3b384df0c2e)) (q (w 0x1e343ce8953142a 0x371c40e422f8f4a 0xb44169822f13de 0x8be0c082c3058e) (w 0xd342408d030105 0x4540898b65160e 0x205c2cd8d1f13ea 0x18ea041c8b1115a)))) (q (q (q (w 0x2022117c617045e 0x254c10a889902c2 0x1ea43ce871b142a 0x20aa119c6170c76) (w 0x1e3410a80831b8e 0x1e743d28a1512a6 0x8bc119863b0302 0x2242041c4790c2e)) (q (w 0x47440187e11c0e 0x22a40278e5b01f2 0x852041c0831226 0x20a10aca1512a6) (w 0xfc0098185042e 0x2e8a01fc08b0402 0x108c045803f034e 0x196c710403f8026))) (q (q (w 0x20e2db859308f2 0x108c045c54d0fb5 0x20a01fc03f0026 0x22c2c740838d1e) (w 0x4c21188c11ee2 0x61601f84431202 0x61401f8f251009 0x20941698160842f)) (q (w 0x85c4558dc7100a 0x61431d87a90e36 0x110c480890d0c2e 0xfc449803f0026) (w 0x22e21180130116 0x108c6128083034d 0xfc22189010026 0x28409640138116))))))) (q (q (q (q (q (q (w 0x229c3c78177183a 0x18ec3d486bd1392 0x23fc30b8013027e 0x223c221806710ea) (w 0xfe22188bd0886 0x1e3a033c2e5157d 0xfc22180130a2a 0x72407e82b8807f)) (q (w 0x95c0a983090606 0x237c56082cb0bda 0x22e09f89c88107 0x1af44478f2f1e81) (w 0x23fc30b863b0f52 0x23b2096c443007e 0x54e2a0884d0a2a 0x223c0a98183114d))) (q (q (w 0x1ea4096803f0026 0x110c47f86170c76 0x171c2e28eee807f 0x27dc1bc84b10d8a) (w 0x3db43c7835b02e2 0x14643148f6b009e 0x110c01f8e911d16 0x22c443403f8026)) (q (w 0x108c01f858f117e 0x15c41618f0c8117 0x93c1298177050e 0x31d477d82610e92) (w 0x22c44f86350f5a 0x230c45f8887027e 0x3a742c786a110da 0x4c10084430846)))) (q (q (q (w 0x1e7c3b387a90d7a 0xfc31d879d12a6 0x20c4a6408b9756 0x307c76d821d1122) (w 0x161c2408ed50a6e 0x3ce44bc8113023a 0x254c23c865d0d1e 0x1e7c3b3808b0f3a)) (q (w 0x18ec3d4871b1552 0x3c9a041c03f1756 0x246c04680b9008a 0x1f52096c26d1a36) (w 0x1fd40838795197a 0x226440a821f0612 0xb34107812d10d2 0x1c6c3ce84430106))) (q (q (w 0x18ec3d486bd1552 0x20e0458bab007e 0x18ec3cf8c9f1de5 0x20c0458bab007e) (w 0x1fcc00a8e44825b 0x21ec43b887f0e6e 0x59440441538402 0x1c6c09f856504c2)) (q (w 0x1d9c3d486bd0dba 0x6cc3ce89530f3e 0x58631d87a50f1a 0x39d40b2c2d10605) (w 0x3bfc10f8015054a 0x6cc0b089130e7a 0x1c6c10084ff02a6 0x4b43d2878d12a6))))) (q (q (q (q (w 0x1af4045879d0106 0x4c5d5863b0f52 0x35ec2d98e6082a7 0xc2416182870226) (w 0x3bdc03487d5020e 0xd6c0198861102a 0x1fd43ca8177008a 0x221410f86351762)) (q (w 0x4b40a988691132 0x1ea438d808b0106 0x4c5d584790c76 0x37dc3a44083807e) (w 0x15045658819056e 0x22e0098887009e 0x13c2a08b9b0405 0x18ec670808a825b))) (q (q (w 0x163c41f812d113e 0x4c5d5842302b6 0x279a045c083007e 0xb3425983050cb2) (w 0x3b7c6bc80f90796 0x108c3478f3912f2 0x54e01f84790c52 0x7bc40782a31909)) (q (w 0x10ac6498c210d0a 0x94468d8a89084e 0xb344a987a91552 0x3ca20adc63b0f3a) (w 0x56c40a87950136 0x1c6c0278153041e 0x13fc31d87a90f3a 0x20c0c080131756)))) (q (q (q (w 0x6dc15f41538116 0x28d432c89ed0cea 0x10046bc83cb0966 0x18a434789791dbe) (w 0x54706415b88f2 0x22b4454876105ee 0x4b20b0c2f91162 0x582096c5411622)) (q (w 0x1ea43ce86bd12a6 0x56c09688850c76 0x22c17c81530a82 0x108c5d582010106) (w 0xea041c03f0026 0xcdc5ba403b82ee 0x1a3c4e3883b016e 0x22e23c8e8d1956))) (q (q (w 0x14642118f5d02b5 0x4c01f80830116 0x1f9c29387e082a7 0x3b8c1528a95020e) (w 0x4b45cf82cd04a2 0x2e742c78403156e 0x2eac045815315da 0xfc04180130846)) (q (w 0x2d1c2708ef0807f 0x4e01f80130a66 0xfe34486911191 0x20e152810b1525) (w 0x21f2045c6ad0dd9 0x4343e5412d8caa 0x266c18641538216 0x56e08582a50616)))))) (q (q (q (q (q (w 0x21aa0b0ca191c6d 0x32f43a74183859a 0x1acc14d8262830b 0x58c36a86d10286) (w 0x9cc04c840f0c3e 0x2aa435e8a7f17aa 0x2944d0409984a2 0x69e79d890e82c7)) (q (w 0x6ce1ab85410a25 0x10e2101ca410c75 0x31f44614217882a 0x1204342422f912a) (w 0x8ce13e8de70586 0x22b420a8c450e69 0xafe2fc84388573 0x23d217fc0ab15b1))) (q (q (w 0x16d462442b98572 0xc960d4837f07f2 0x13121c7c21f10d5 0x2fc36143cd891a) (w 0x242c34a8930817f 0x127c23884d487c7 0x123652e84208853 0x1bd228ac21f02b5)) (q (w 0x254c3dd89b30976 0xa1a29bc6f10d7a 0x222c48b4569814a 0x8f40dd457f9216) (w 0x1940778d7d052a 0x4741f880631e02 0x15b429485be80c7 0xb740ae8e4a847b)))) (q (q (q (w 0x17cc2ff8a76852b 0x10040958eb88b1f 0x18a420b84730cb2 0x171623984d30b27) (w 0x158a2e3c0131175 0x4d43084563820e 0xaf42fa45e18266 0x12742e245f58b12)) (q (w 0x184600988488b8b 0x1a4c239859309b5 0xd4421c4593823e 0x1a862508df28cb7) (w 0x31d2361c7671835 0x128432d46d5976e 0x1bb62508c8a8cb7 0x36cc19a89e30fc9))) (q (q (w 0x23c239ac00918ca 0x1d1e43988fb0a56 0x3cd23e5c6371a79 0x3074596847910ca) (w 0x164e08f85930d26 0x18cc21c860b0a2d 0x213e19a8dc0907f 0x3cda15fc5f3057d)) (q (w 0x47c37685c5165a 0x17f45e548618d26 0x178e2f18a74912f 0x299418289bf14d5) (w 0xf4c03948df859a 0x2e94420889c87a7 0x1cbc274490f8f66 0x1f043e187670ee6))))) (q (q (q (q (w 0x137c6ad859b15be 0x1f52397c56d0c36 0xaf4173491b8096 0x266e1588ebe85cf) (w 0x26fe2fe860717b5 0x279e19b83390871 0x173a4f6c48119cd 0x36aa2e7c2cd0c9a)) (q (w 0x34443e84a198c2e 0x1f4650c87b50c2e 0x2f9a516c3df1791 0xacc46d4a35854a) (w 0x29961538be69483 0x372a535c25b18c5 0xc0a328c6510c9e 0x87c63b4a75854e))) (q (q (w 0x2afe10f88b8956f 0x23b2560c69713b9 0x2d3413048ed9096 0x117c2b58ccf0c16) (w 0xd1431586630cc2 0xc4403e8dce959f 0x212c5e68c1d0292 0xddc720803113de)) (q (w 0x15341a28a830f9e 0x4d4289484b809e 0x18cc1ab89ef8262 0x4c4464a839092) (w 0x1aae68a86aa95d3 0x2bb62a1862309f2 0xa9c18685371525 0xb34128813f0c3e)))) (q (q (q (w 0x19062a186408a6f 0x1dc42f859b0f05 0x6dc00381ab0b3a 0x4d40988b5080ef) (w 0x393c024824c9623 0x4bc00381ab033a 0xbd2126c1b10262 0x18c45f98ef917ea)) (q (w 0x6dc0d880070ec2 0x1cdc29b8866836f 0x2e3c5048689109a 0x6dc2a780071382) (w 0x218c00387950e92 0x19842f887ba8a6f 0xa9c0db864d04a2 0x15ac2c088670c3a))) (q (q (w 0x2144311854309ea 0x1d2409a812f0a6e 0x14de00388630f2a 0x9b427f85550499) (w 0x93629b8863036e 0x2aa43ba87c91d99 0x56437e85230e06 0x6dc166824d0e6e)) (q (w 0x1c3ca87490b36 0x6de431853710be 0x4d4098853d00a9 0x6dc42a862d0362) (w 0x17820dbc8630a6e 0x1d82126c4150c52 0xb0c2b48537859a 0x1a022f0c0070266)))))))) (q (q (q (q (q (q (q (w 0x2d3630a864d149a 0x20da5a8cba50de9 0x192424d4b87854e 0x178609885e08937) (w 0x87c11e8a190f15 0x150439e885f0e6e 0x192600385330a72 0xb4433083a11c69)) (q (w 0x193437a89a3058e 0x1e744a08953169a 0x3c0c31d873d0f3e 0x1c3248a83170e) (w 0x185442c8843025e 0x14ac50488328c93 0x1c3c5cf030e7a 0x19263248519025e))) (q (q (w 0x1d8440886351d51 0x4cc16182cd05a6 0x215250cc131000e 0x1c3a486498c92) (w 0x1c2f08756976b 0x254c4ea8760976f 0x1e7404680a51552 0xf4431d843b0f52)) (q (w 0x1cf430b8bb70b66 0xd5c28c85330a72 0x4c3ab8a830c66 0x6c42cc8bb510ce) (w 0x275642a80070e92 0x173a588c3571621 0x217c39b8b87043e 0x14cc29c85410e7a)))) (q (q (q (w 0x173e003801310ce 0x238469f857714d9 0x250439e83030cc2 0x1ea43cf8f030e36) (w 0x18ec5c384950922 0x2164421812f19ce 0x215450c86490c2a 0x1c00988670c9a)) (q (w 0x4bc2e7878b0c93 0x21540038b111092 0x192628c86488b9f 0x143c31a85cf0ec1) (w 0x4d409880070c92 0x275442a8b111092 0x1d3a2e7c0070e92 0x4fc47088330aa6))) (q (q (w 0x9842f48acf0e7a 0x2504003879504ca 0x2e1c3d4879f0d7a 0x219c30a85190c76) (w 0x3cfc41b46498026 0x1ea435e873d0e6e 0x185427f8ee10c76 0x1c0098867170e)) (q (w 0x4d4097897d1412 0x1c2e787490c92 0x1e8c3b04649836e 0x1d5c5c38007101e) (w 0x1d823c5c51d000e 0x210e0038637101e 0x216600383511515 0x3a8c04089c51099))))) (q (q (q (q (w 0x12a41e280b30162 0x10fc24080e90942 0x216421c83910bc2 0xa94421824d0cb2) (w 0x35ac31480590016 0x6ac28e878b10ce 0x10543a485cf0362 0x2c630c80070eae)) (q (w 0x4d4097851912f9 0x1c35e8f2681d3 0x2144074863b0f52 0xa9463f424d8c32) (w 0x2c10f86370ad2 0x151439b885f049a 0x1ea438d892512fa 0x2c442880e90c76))) (q (q (w 0x4c409781330c32 0x1c3a48757026a 0x2c60db8649106e 0x10fa0dbc3bd13b1) (w 0x3a4770424d86d6 0x12a41c840e989fe 0xdac4be4569894e 0x219c78285690876)) (q (w 0x2e400582650566 0x44409a812f000e 0x15144be436b8162 0xdaa2e7c135025e) (w 0x35a4005436b84a2 0x1926159800a8bc3 0x28222f0c0070bc1 0xb7c37e478b8aaa)))) (q (q (q (w 0x20cc03b8bde9087 0xb7c2478d9302b2 0x21663ce89530162 0x20f44b580771065) (w 0xdac21d873d0692 0x2164408895b0ad2 0x1ea43ce86bd142a 0x21340748d6b0c76)) (q (w 0x1c009875710c2 0x178203bc6190162 0x3a431d87a90d7a 0x1dc433861904a2) (w 0xdae23b8b2280ef 0x15a623b869b138d 0x25f22f0c9531b71 0x4bc0cc88510a92))) (q (q (w 0x1c3c58737026a 0x20f60588c8310be 0x1cf475089fb1eb1 0x31e46e688490bfa) (w 0x219c310868d19f6 0x217c2cd8523107a 0x1c3c587371906 0x1dc43180b104a2)) (q (w 0x20f628f872e80ef 0x1cdc42f873d10ce 0x1e2c641832d18f2 0x24445fa881d092e) (w 0x212409981ab0c62 0x1c3b080b10f46 0x207424b8ce68f17 0x24445f98bf50586)))))) (q (q (q (q (q (w 0x4c43381330356 0x1d8405887a31092 0x8246f04133800e 0x15b43978adf1066) (w 0x3cfa42cc131025e 0x18ec3d486bd0c92 0x4c43386190e6e 0x255a324c00701d2)) (q (w 0x216424b881117ea 0x219c324859d10be 0x1e8c42480e90026 0x1c3c588e90ec2) (w 0xeb427d459d8162 0x21442e78345199e 0x4cc2f986010b3a 0x4c09a812f0356))) (q (q (w 0x1d843d1884901d2 0x3a6003878b11d2 0x3a2099cb891039 0x2b9203bc83700ee) (w 0x13d42ca8135025e 0xeb62b68e6881d3 0x4d409781ab01d1 0x22e045822481d3)) (q (w 0x152112c2d7186d 0x1dc42a853d0c5a 0x1560d881350262 0x21545888d531821) (w 0x23a422180770eae 0x6c400385b700aa 0x19262cd87308b3b 0x140202ac5b700a9)))) (q (q (q (w 0x1bda3c5c50318f6 0x6612886f10032 0x356a408c6991325 0x46459c48598902) (w 0x255e16f8eb690c7 0x16fa4bec4a1042d 0x146c2cd864d12ba 0x3a4772495d8ada)) (q (w 0x11c426b40e98a32 0x2a1a504c49d13ab 0x18cc0d94a198ad6 0x148429688551066) (w 0x15447481350262 0x2a7c6bf41b3800e 0x2a2e30a864d059a 0x21542f9873313dd))) (q (q (w 0x16dc28c852101d2 0x23a40d881350262 0x36fa074c00700aa 0x1984428856b0c56) (w 0x18ec3cf894111c2 0x1e5430c8135025e 0x4c07488670c9a 0x3a6003805511d2)) (q (w 0x1e5407482b30fe1 0x154474801310ce 0x11c41c840e9800e 0xb7c6c841b188ee) (w 0x26a4046876104a2 0x269c40e861915b2 0x296440e4733882a 0x1ccc4d384810fe3))))) (q (q (q (q (w 0x128c3f84733882a 0x1ccc3b047f18902 0x215443386330f46 0x1674426807710c2) (w 0x3a43ab81b30f2a 0x156003805511d2 0x2c2074c4710255 0x18bc21c405580aa)) (q (w 0x167602a884e8367 0x2d32399c6330f05 0x1e0c427c5210b36 0x6cc47484390c66) (w 0x1d3402a8339066e 0x14846d541b38b3a 0x23a43c187c30c2a 0x21463178633050a))) (q (q (w 0x1f245548d1b0f29 0x23405287611366 0x6cc2408851087e 0xce419b859d0e9a) (w 0xcdc21f41b380aa 0x37e22cec0550672 0xe340d986c50216 0x6ce02a8381070e)) (q (w 0x207229bc6370a6d 0xb3416987611816 0x14dc02a8339066e 0xa943ca41b38366) (w 0xa9c63348518016 0x15cc32f49ef84a2 0x197e25789e68ae7 0x36da54fc48113cd)))) (q (q (q (w 0x87c3cb87370806 0x2ad438983090446 0x6cc02a8337066a 0x27c05284af0ec2) (w 0xce419b843f011a 0x120402a838d070e 0x1c6c42883048f2f 0x1e0c4fa88518f92)) (q (w 0x6cc24087970c66 0x2b9661782728f2f 0x251c3d485e91552 0x6cc19b88510e86) (w 0x228a0d9c79700aa 0x1d843c181b30c5e 0x1e5c4f386370c66 0x1541c683870702))) (q (q (w 0xb4c4ad843e8367 0xce419b81b30a6e 0x1d820d9c42300aa 0x108c052895b05be) (w 0x18ec30c87948a6f 0x275c22d87368e87 0x207408887430f3a 0x23a43c182df0a42)) (q (w 0x18dc31786330ec2 0x2fac19c8337087e 0xe041c683870366 0x10ec240853700aa) (w 0x14de02a83370a6e 0x16ca3cbcd130e99 0x1436289850d03fe 0x3a5a428c52313ad))))))) (q (q (q (q (w 0x279e3818aa90eea 0xe1c1c680ab0cbd 0x10fc25a862f00aa 0x1543178339066e) (w 0x197c58086c48cbf 0xe341c381b317d6 0x197e31780550702 0x2c461428c790e99)) (q (w 0x1f24554894f0f29 0xcdc21f808d1622 0x14dc0d98beb0672 0xe1c32f87610c5e) (w 0x2a7c02a838d0702 0x1e0a0d9c0550c5e 0x16dc28c85210a1a 0x1541c383370676))) (q (q (w 0x6cc47485210e66 0x12042f48ae48cbf 0x2aa44a989f50d02 0x166c3a187a90f3a) (w 0x18dc31987610f06 0x23a429b8055066e 0x1672399c65f0366 0x54453f87610156)) (q (w 0x1e543c185990a2e 0x2aa44a989f50d0a 0x37043d4879d095e 0x1204673874d0e86) (w 0xe1c19b83350676 0x23a432f8733071a 0x10e402a85370366 0x15419c83370e66)))) (w 0x367 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1616859344019447902),(2,1753254225954763819422961832527388271059811970501207703556),(4,119860593524871),(5,1097756),(9,16979533911),(11,49187399129987718660769329979488239625),(12,93393320049403090404974596),(29,74357461157846294518292615),(31,1157564208629350464),(41,386578382959305066761281567925472439017489),(42,1335409),(49,4888617854600751663623987992338568),(51,9224241334949502181530),(59,1335399),(65,287231407963689860433635999773),(69,262462633281657466569179332624),(72,1157564199972110388),(73,14647106643980540108804),(76,4828255632155160073100154185134072239816556584),(84,9150553446643297149048),(88,1573027),(94,138548599554102),(95,1032478867289171909012273487901),(97,262460819745340580137078677510),(98,1491011),(99,9445872513900143747292),(109,9482446177196128600118),(110,129660762420795607546511374),(116,125909182669010),(138,108203030288100962368938063),(146,13208413748962578186278),(147,113945723119710775861354537),(148,1121527164670107874),(149,15369732306),(150,3969700083539074129605931792972945056082542628),(153,14094024114730890354750),(162,1121530463003271337),(163,10773389486384832880644),(165,11544101029),(166,15302197413),(167,15302230181),(169,79171347292193),(173,250093206785087918140614320157),(176,4259926914285942550046510957856204478539399199),(177,127008023134391),(178,1441187618913386543),(180,8892375574860163776647),(181,111225344855152482161532969),(188,819750800968704134),(189,1035927981531660455),(190,1035923583082487942),(191,1035927981732978822),(193,819747495520755752),(194,131952066830448),(198,250083535267882063511752671273),(202,126455716831369),(203,33249260523574189116170278),(204,37783101291044110716018729),(211,7221102354620742551817084098486313),(214,105015575683230),(215,114852565098911131977130029),(216,123709890871459),(217,14429503601),(218,1657456611449176144),(219,2150170653798176453410861072367660),(220,9335115478367811158180),(221,102266259734690),(226,307041168638461097597651427356),(228,107598678058756990325727277),(230,11806208965891655467037),(232,633901773675207329297907171490),(234,73753182891143743201935501),(243,1026940575633997924),(246,1396146124410445839),(248,886396201694690895436865437737),(250,128452426897000134244352014),(251,130857387729111),(252,105015844151461),(256,67),(257,209465086214248),(262,11363757363134139375652),(263,1860034479222349855),(266,15237519568273610039358),(267,135254830145734),(274,210014103363639),(276,277330607695589446404865884176),(279,14020390255875379265643),(281,14094280846850437333102),(284,918840438735118477),(286,111225787599531549271654441),(291,11806353092076256960529),(292,9482765956958927716392),(293,136905574121687),(294,9076847541189870796937),(298,2150190453584401461496005454520324),(300,1396163716931960851),(302,11208491143),(304,169328817643556),(309,36876406948852789460844624),(311,16712007863),(317,1720442135247331383),(318,104465886920854),(322,210015110283326),(326,130870721258093759498174490),(330,36876296250373398803701807),(340,981899629007347752),(347,105563787812928),(348,7181353014),(351,134705074331846),(356,11437445232199360462895),(371,9334921801041160978591),(374,106113543618696),(375,860288145685758111),(376,1085476375002161288),(377,8191250673024489439367),(379,864791188107345973),(381,13245325257006199382081),(382,11363649245956488470569),(383,1108007568553730207),(387,37782141889192951520952351),(390,11363649245956354228265),(394,9482495749231247278216),(402,8892375605099149762725),(405,1153027618216845361),(406,16711983287),(407,17614360255194815450199064448174727207),(410,13221773446),(411,13355991174),(412,14161297542),(413,1859718),(415,32039854985043497856811012),(419,125908712800453),(423,1468220762757849094),(431,122060220784775),(432,609136323133350497794323972231),(434,1035945575865442438),(437,140752589529248),(442,1031438677166071944),(446,15053020595190753755202),(448,13758644358),(450,2535576054278599099717986134999084),(451,13892862086),(453,869299194305052831),(454,14698168454),(455,6715371509694444519473),(456,119860593524899),(459,933444573054567718107344601165),(465,9003056068993060839629),(468,9445746390018014355616),(470,128452980529036716476596272),(471,8154397717272777048200),(472,15906209933),(475,13208337187768711651407),(476,13577312602189103489072),(479,1002846888295692345365068611650),(486,106389051208812818512216095),(489,1004398385019617423),(497,9482761497890326970464),(499,500951473975629049350865408353381369913385),(509,69822771817639228533178503),(519,11363649248705133297709),(520,1387164214124494853),(521,1108003719927357575),(532,1013430326641557663),(535,108202919607636519708975187),(538,69521167678161807717236870),(541,122060220711062),(542,87970997739655),(544,123709488226454),(551,13208377720165559099433),(552,1891562427138105370),(557,11342708886),(564,17614238568165740544017971682778382365),(577,14610298741271156064322),(581,1720442134777831503),(582,9003056068992658079912),(589,2150173131189928875084353894891550),(598,123160269340830),(600,1071984270166769830),(615,61149619874779626261293144548225712176),(631,107598382910851808959569961),(632,16980582625),(635,132506520756388),(638,51509734935509093791522631834990166022),(642,108202698242201286250643479),(643,108202919607636518030991401),(644,1387177408733831221),(645,26296534901074886576562205),(646,74357793388417197140459718),(648,13208364209366676987945),(650,279804977834402324929709416477),(663,76473561187227784720130216),(664,1711436584387518493),(666,1071983720276615337),(684,77380144857966263972266129),(689,36573843258872979710517265),(690,11363649248705133223965),(691,6247244631740855199448113017634822),(692,1085491219013312672),(697,114852565098911132782657613),(701,13429734148748914294828),(702,9335169512214403211384),(703,9298244455434923311200),(706,1085493417432424617),(707,139104395993293),(711,76171440408285519812329668),(713,139103321989303),(714,1135039063399170220),(715,1135037413527748780),(724,13503521126143398363182),(728,131957436235982),(729,131957436039342),(730,131407076245678),(738,1153060607929049303),(739,1139528366354800704),(740,136904768790711),(743,16175112355),(752,15237573616966830579743),(753,1711436585126035507),(759,36574286156377731746750481),(760,1950122414352801842),(762,9445872508950931841197),(776,139102583545977),(777,1612420614974136387),(800,1153058410315260133),(803,17181909224),(804,4169428084750654242847),(808,37783470270965980770877486),(811,77380587593332631719485585),(813,1108009217821393103),(818,1711436585126035516),(819,2535603289261842429467073706270749),(820,14020088505352482988085),(821,636377653827673173427274530994),(822,257522055762161382530610438152),(823,36573843384974869593858077),(827,3383639),(829,3383607),(835,9003056068993060733037),(848,1153045214430683343),(850,206716307046501),(851,3481897),(852,1787965337157812228),(853,75264192591709439993905317),(854,1751958533056086060),(855,1139547611097530583),(856,15369732311),(857,1769972931565568044),(858,15385147571205036277813),(859,1391681012119601212),(860,37782732329121247551463465),(861,136905574113449),(862,3547445),(863,9335151507164830122189),(864,1720435537305329726),(865,126034796825896133352792132),(866,1008926177124515936),(867,3547421),(868,232751467765222564116929134614),(869,3547423),(871,37783433390982034291671069),(873,3252519),(874,2353026940507877404982411128021028),(877,869299192425062449),(878,3547433),(879,14352044320389790793794),(880,14499618272979467206722),(881,1783483730447679532),(882,14942340130748496445506),(883,1819512527466643500),(884,1842030525603495980),(885,129661795582611912733114394),(886,1153045214095073440),(889,963862685744357416),(890,1711436585662906428),(893,14056905430107817418788),(894,11437445230550093045801),(896,3137847),(899,9692924076035438157297710836407643538693910505767021798850598),(900,15385134060406556999730),(901,31435797993673398306619428),(902,1139543211977179296),(904,1720437186975457367),(907,279807395833728110513388732462),(909,3547457),(910,37783433336941040001228877),(911,17181909175),(912,886458763938104537795170590758),(913,3318085),(914,13134604256868827963428),(915,3252551),(917,3318087),(918,3318105),(919,37783101295548812942360617),(920,495449289687171103),(922,557138912068617926374031491174),(923,11275386920),(926,15301918820),(927,1720443783642275871),(928,1387177409069375541),(930,89464348029142593159110694),(931,9150611998933997396054),(932,12885999680),(934,16912531580),(935,16107225200),(937,36573843258872980180303901),(938,11806208974137992675345),(939,14362394710),(943,3514721),(944,12214911030),(947,3416421),(948,3449189),(949,3481957),(950,3984960646211910934569),(951,1950127362490687541),(953,3449191),(954,3481959),(957,277331515939669825596911108140),(959,37480832969660160073408558),(961,15436136550),(962,277332120402588641210264829996),(965,886463599641382996314285588558),(966,3481969),(967,15033483360),(969,15237560107816880586802),(970,1097780),(971,1013425378033713276),(972,1040435979809554582),(973,1720435537103675423),(976,13909353997715502661680),(977,14429905059),(981,107605761626497342771732521),(982,105565398425664),(984,1387176312980340789),(985,36574286156377732552196128),(990,227057540513854),(991,20771479608898944531284343423091736617),(997,118211594469559),(999,15369633961),(1000,37783396461468940560269372),(1005,9335097462869789950121),(1010,1085494518890414276),(1015,33249260523596730044178473),(1016,4564094347063854219705289703612469),(1021,262474118076966323544475885574),(1022,13208422760010325221414),(1027,16912556156),(1031,544992733543456821),(1032,136904298733737),(1037,1040453574143000726),(1038,10604298270),(1044,1153060607593316540),(1048,4612122919272450531357),(1050,1035953266741813289),(1052,13134545706772720951337),(1053,132506655137927),(1054,4612194981816908365865),(1055,8781690632659889864870),(1056,138542827675701),(1057,11437445226701668032543),(1058,51177630859696522518938014279056539652),(1059,108210298305266000844955695),(1061,8449617709735532109986),(1063,563016481458937918),(1064,15237519568273140015145),(1065,1117010363385913439),(1067,86871083065377),(1068,1720497661591560295),(1069,4612194981814492127285),(1070,4612122903329062166566),(1072,139103322169537),(1073,9445746393866908999839),(1074,1153045214430617760),(1080,51177630859696522518938014279056826374),(1086,3969690555134157295794631275832246199942234148),(1093,132506520920200),(1099,138003139313814),(1104,1108007568822427798),(1105,1117012568181407864),(1111,945894395627069972385255710814),(1115,869296994543542434),(1116,37783101291024319976538160),(1122,115465624150917801633890342),(1127,70126220802705890685010056),(1129,136351724003448),(1130,15503909014),(1131,943345372769193743531072987172),(1132,262470492037476332793527459884),(1133,4612194980714644938793),(1134,74357498236005667501957255),(1135,37782326356633689086230550),(1136,14020088513050473963580),(1137,7261830578286269596025549368918022),(1138,1040432131183288470),(1140,16644096120),(1141,127557309071529),(1142,8560329682331811217570),(1147,1720513058646966366),(1154,299615645498825792032900194333),(1159,76166791270262211460071456),(1160,9076667379610442629270),(1165,9194340368),(1170,125909249368228),(1172,1387144422915153961),(1174,210013029621791),(1178,11806208974138932191261),(1179,1008923977161056320),(1180,1008923976489967670),(1181,1720443783440949279),(1182,210013029818430),(1183,2353039321721917269672125079879748),(1184,3416445),(1185,14056855885013754445856),(1186,139104932602025),(1187,1720442135448969278),(1188,1396183508611162134),(1189,14094708639879789994006),(1190,1013432525395492894),(1191,1396149973036736534),(1192,11437373172956055117855),(1193,3383679),(1194,3137917),(1195,34155954856761063452778527),(1196,37783211921961260960677919),(1197,10134143006),(1198,4612194981816908087344),(1199,2535603292889062664220725840937040),(1200,4564012633351515192303627590049927),(1201,176478999003198),(1202,1157562001754161216),(1203,9297884160865784561694),(1204,123705729663112),(1205,13208364209916567396422),(1206,3137913),(1207,279805582186631672750512930848),(1208,76473708666543750399918110),(1209,309521886338974364513270726688),(1210,106113677393950),(1211,675614717339238430),(1212,1153054010859307228),(1213,194072191680574),(1214,1108009217821368518),(1215,2040039),(1216,13577312602188096593959),(1217,15385071003414905135145),(1218,4501428928088392564768),(1219,3121461),(1220,15348127970173423058976),(1221,13208337187768711503919),(1222,7932847631706153353351),(1223,36573843421009164171026461),(1224,4464391319254735306788),(1225,17181909161),(1226,9335151512112632447172),(1227,9003074083391570215081),(1228,9076843046387410722982),(1229,93091900318791571029205033),(1230,19647332235247981995261984),(1231,15827743316089871400992),(1232,127008023134358),(1233,210015110414430),(1234,140754468937974),(1235,1108009217821393055),(1236,14899929271),(1237,134155519803597),(1238,77380255515906660577804498),(1239,122060220391559),(1240,1720442134173589559),(1241,1720443783441031223),(1242,3137857),(1243,8486529217774857560160),(1244,4612077867332318527519),(1245,675614715191476252),(1246,4612194981816908087334),(1247,1720513060794449982),(1248,17181909233),(1249,12986944727638753280032),(1250,711647912471830561),(1251,1153054010859290784),(1252,1387175209375014948),(1253,3023207),(1254,136905640345652),(1255,136905574121655),(1256,136905573720233),(1257,1121496923871608884),(1258,1153045214564933792),(1259,124825760307802113051123753),(1260,262470492037476332793191841836),(1261,140754200461527),(1262,140754200461495),(1263,136905708437673),(1264,9445818439365111021737),(1265,14430036130),(1266,1107986125593690175),(1267,11474383777786751598630),(1268,1121523864993710215),(1269,122060220457095),(1270,1004371444501381182),(1271,37781330218940160975044630),(1272,562997785868541983),(1273,17181909207),(1274,1720437186975481918),(1275,127557107761288),(1276,9076843046387410083975),(1277,3416373),(1278,125908847050948),(1279,4058707070319363227680),(1280,287221736372624968617094840352),(1281,88517129011252),(1282,963858837386477632),(1283,8892375584755768656008),(1284,1153045214363574432),(1285,1153060607592603709),(1286,3449209),(1287,36574286156377732686512160),(1288,299616552193046385068060434461),(1289,633901773896676373164203933900),(1290,3383655),(1291,107599010140683813456879657),(1292,1711498158918279260),(1293,116010759012502),(1294,210013029646387),(1295,9335052421375286984858),(1296,19647332203720035019259933),(1297,1153045213624926301),(1298,36574175471425634928410672),(1299,860291444891771038),(1300,4612194981816908103728),(1301,122060220211335),(1302,111225344864159682825822285),(1303,77380144857964063808397509),(1304,1153060608667254963),(1305,134705678311574),(1306,436884901539864605),(1307,14429642782),(1308,85838345315539250143535116),(1309,936857587298787463),(1310,1085473624411127944),(1311,2398346975799809458208),(1312,4612194980714175078429),(1313,37783433305389451108974621),(1314,37783433390979285176983588),(1315,34155880939183128199897120),(1316,11806353092076122857501),(1317,4279937392065435312160),(1318,210564597842024),(1319,106389051217826614903808017),(1320,10738647185),(1321,1711436585663037500),(1322,37783433390988083551780924),(1323,309520072064607569498224345126),(1324,37783396443449041405517855),(1325,1396151622304153638),(1326,1044961021792911528),(1327,16712122600),(1328,2398346975800010784800),(1329,2398324456701355622429),(1330,563003284097769503),(1331,396186151126750249011279896612),(1332,309519165702383328294594666525),(1333,8892199938873414262946),(1334,13540387581146570522690),(1335,2271904730338006202848682145497134),(1336,11806208970290171740189),(1337,4501428926438655279142),(1338,11806479192865823432752),(1339,623995533130310267332200071364),(1340,11363716799950899028004),(1341,107598936367221066481573924),(1342,34156213156235533949059120),(1343,1396149973036736550),(1344,118209782030471),(1345,127558852304982),(1346,15302271141),(1347,1711436585998581852),(1348,1396151622304178214),(1349,7748821399743472791143216371433527),(1350,4612122897831168360479),(1351,8855464076159572877366),(1352,10957829906074121445417),(1353,287221736446443471758726299680),(1354,35061247124809994111172640),(1355,37783211800350326522265632),(1356,633901471333153050184327495884),(1357,37783433354935644281241632),(1358,114852565098911132782436397),(1360,1044960469218279560),(1361,1153027620096827559),(1362,117658348167263),(1363,114852565098911131373248581),(1364,3547447),(1365,34155991790803048599052326),(1366,14020592970635370512500),(1367,63145550647122476797166260155119796292),(1368,13614134027244725207072),(1369,89464680070542517336350758),(1370,1860038327513047062),(1371,34156213111183592139259935),(1372,11806479192865823260701),(1373,4612231017760954220604),(1374,37783211921949166198513696),(1375,37783101291024319976538153),(1376,1121530463808659639),(1377,1396146124611698710),(1378,1121531010141839510),(1379,14020088509750529458227),(1380,1927609366165815349),(1381,1396163716932083743),(1382,8892267485169968095374),(1383,940927525594171138160177152053),(1384,1085495068646211720),(1385,4612122897831369687071),(1386,11437274089915827929119),(1387,14020088513050473963612),(1388,135254830145686),(1389,14020088513050473570349),(1390,864759852227338293),(1391,37783101313563761341874224),(1392,35062058781549237465686047),(1393,8302025743298779676831),(1395,9076653868809680478247),(1396,139102583201844),(1397,1121500773102272671),(1398,9187564042126802583720),(1399,127008694296791),(1400,13577312602189640368176),(1401,1720442135448969310),(1402,2150128559605231334346751075393563),(1403,1396163716931960863),(1404,614087781132905173920030982280),(1405,37783101322570959992520752),(1406,3137895),(1407,17181909238),(1408,136905708282049),(1409,105565935476894),(1410,1121530462735098049),(1411,210014103625815),(1412,13171538285660035973180),(1413,9076811512392852299974),(1414,1108009218089869510),(1415,1107994922022486151),(1417,33551491928950896100589612),(1418,9445818463007429746864),(1419,279805581928377254618262143007),(1420,279807698323500495343442067494),(1421,9445872513900344090685),(1422,4612194981816907989030),(1423,1860038327311720486),(1424,1720443782971187231),(1426,287236245327382478658266857508),(1427,999912927468445831),(1428,13577348635934797389872),(1429,13208422761659592663110),(1430,1153060607928934560),(1431,1153027620096893087),(1432,943345372953688209717109497897),(1433,1153045213624926303),(1434,77380144655277888233537695),(1435,9445818456959444705440),(1437,1139516821281816738),(1438,9445818456958974943392),(1439,1135024764445753439),(1440,76171329655755785660629188),(1441,16711999717),(1442,262472003526792244406432153644),(1443,127558852845737),(1444,77378373745326065200660625),(1445,9335174033410109513896),(1446,563016481257619518),(1447,9003074085041039228965),(1448,1711436585662906433),(1449,1013430327111630998),(1450,1153027618216861757),(1451,1080989263015518249),(1452,1040432131183132807),(1453,9150233644884560322601),(1454,37783211921961261162004511),(1455,1153045214564450385),(1456,114362363740265),(1457,1108016912255041711),(1458,13208364209916567396390),(1459,1044962121102721159),(1460,100616455241791),(1461,1720437186371239983),(1462,1080943079768596521),(1463,1153027619761283231),(1464,88517128732700),(1465,9298239956233342033961),(1466,1085494518890414216),(1467,633901773675301922483341738146),(1468,16912982191),(1469,945860547475350514149565907006),(1470,8855301925678172479529),(1471,9445872504553489531099),(1472,1085494518889906311),(1473,1720443782971269151),(1474,9297978755151536250903),(1476,1720443782971244575),(1477,63472786966907651102848931733105393708),(1478,16712007895),(1479,16712081633),(1480,16712106215),(1481,36574286156377732552065055),(1482,100616455315519),(1483,131956831281204),(1484,11437373174605322559519),(1485,1044935729736769672),(1486,1080989263015518260),(1487,8855464076159304409142),(1488,9298240002412830990441),(1489,1080990369707925609),(1490,8389140541),(1491,950360138031841430),(1492,210014103412795),(1493,15301812341),(1494,35062058795060036347797535),(1495,100616589467688),(1496,12282159156),(1497,11806208971390018904093),(1500,210022760923198),(1501,1134999471584419880),(1502,122113314174702019414401056),(1503,10921224649951651635236),(1504,869298093987987519),(1505,139104932995287),(1506,210013231210558),(1507,123314603042287727034376258),(1511,11806425149670160670752),(1512,59847953106111429574983815),(1513,1121530463203934262),(1515,1117018059497611305),(1516,1153060605445120093),(1518,108202698242201285109932073),(1519,1720435537305067551),(1520,936862535100989575),(1521,16980263117),(1522,13208332683068297371689),(1523,436884902009806879),(1524,16712081591),(1525,981897982156210240),(1526,1396183508611162150),(1527,8486529194685113376822),(1528,15237762768151247642718),(1530,10671546422),(1531,10738647175),(1532,240188780772685948737334542358),(1533,16980582641),(1534,1711506404651393084),(1535,1711436585461653564),(1536,1108003719927292039),(1537,968387732626989206),(1538,14020088509750529450013),(1539,1711436585461653596),(1540,210014908588079),(1542,1720545485649223727),(1543,277330608654923736974124138512),(1544,15503966423),(1545,8301791526421677801502),(1546,13208337187768912715823),(1547,140754200436905),(1548,178126320082948),(1549,107598678076773038438522948),(1550,12282232967),(1551,25636462686),(1552,210013029670971),(1553,139104932995241),(1555,8412679160296561352741),(1556,123709689569415),(1557,1387137825308483613),(1558,77380587593330981445533858),(1560,118207567093831),(1561,118203875909655),(1562,1720442134375030846),(1564,136901010202788),(1565,8782570580117619737042018246213673),(1566,2271899778577775274351287710793772),(1567,1724914395572043808),(1568,8892375605650314944687),(1569,981902380337037398),(1570,118211594346631),(1571,114362968227976),(1572,8892402627796626940069),(1573,4169428086951623770150),(1574,13208364209916566986790),(1575,14020088513049064284205),(1576,1044962121573073032),(1577,886432171444096440866301599782),(1578,1085494518219407496),(1579,1117025213370474616),(1580,549495783079452719),(1581,1134993975838253151),(1582,2941239),(1583,14942340134597927993410),(1584,8228216242957416915008),(1585,1085473625552068770),(1586,1080983771162443888),(1587,19647332235249081641074710),(1588,2292179711696774801765023678332960),(1589,127008492937366),(1590,609136625549358428175966994566),(1591,14020088509751603486811),(1592,72544109475047531231707272),(1593,1044957722989609096),(1594,1387164214124494889),(1596,139104933036225),(1598,14020088513050138124341),(1600,127558718456006),(1601,16712081601),(1604,62871669684270893737582728),(1606,1153045213557817503),(1607,309520072839564499570479824976),(1608,309520072839546484622080311376),(1610,139104933036257),(1611,15385147574504980783164),(1612,14130768977492731273276),(1613,115461603283137186002354228),(1616,756696557357809704),(1617,139104932864183),(1618,1139534415682830529),(1619,1441187618913255455),(1620,1108007568553951415),(1621,1080989266169765993),(1622,626455997522892332621903347847),(1623,9335137974922383736992),(1624,139104933036273),(1625,122060220711095),(1626,109412682375208),(1627,14161297545),(1628,16712122597),(1629,87971601645703),(1630,10671497351),(1631,118208238518407),(1632,140754200355045),(1633,1121496924476006559),(1634,3800484176835083935785),(1635,135254360244374),(1636,74357424264358147099312296),(1637,1098999269451645062),(1638,134155184300228),(1640,14020088509751603191861),(1641,1153060608667295932),(1642,9445818463006959730857),(1643,197370525368382),(1644,122060220252295),(1645,107598678099293235598630948),(1646,1153054010859307168),(1647,118211661512887),(1649,1396151622304153622),(1650,4612194980714980483113),(1651,563016480854884414),(1652,132506520838351),(1653,1121520017173348545),(1654,37782510779022485043200017),(1655,111225344837137533896237097),(1656,11806353092075787296797),(1657,36574286174413574290292804),(1658,1008928926910234782),(1659,68010268698575905854128144),(1660,127557309071495),(1661,140754468937943),(1662,77380144848956866029813934),(1663,1108018014988288207),(1664,136904097587350),(1666,124826092403235885767155765),(1667,77379554422519023688474774),(1668,226507516444776),(1669,119859720757403),(1670,1040449725517054102),(1671,228706539700328),(1673,139103322128580),(1675,73753035317191153525522597),(1676,139104932602039),(1677,1396151622304178198),(1678,1121493075581255816),(1679,1612350795918647366),(1680,1153045214430617793),(1681,1108001519562055830),(1682,299616552193046381218226233373),(1683,196266852524068),(1684,1108003719927685270),(1685,11806353092076257116189),(1686,262472305979671133941301526556),(1687,11437445232199360487465),(1688,1945623766286172220),(1689,11806208975237504303121),(1690,136904768757953),(1691,968387732627292295),(1692,2150158270771006118243477641109550),(1693,13909394532861196697679),(1696,19647258425752038611853334),(1697,139104932995255),(1698,1099008066954502370),(1699,1108007568553951367),(1700,11806353092075787255839),(1701,136904097587335),(1702,16711868551),(1703,3800484172986658979881),(1704,11363716802699543855133),(1706,9187577559523157352663),(1707,136903627686038),(1708,9335137996365948010660),(1709,1720443784716410974),(1710,17181909223),(1714,14093875475599671697463),(1715,15503909047),(1717,16980304077),(1718,123709487833223),(1719,1044962120297414791),(1720,1387172460931506229),(1721,197370458308712),(1723,9003096605238333579460),(1724,132506252263593),(1725,1013430876330262687),(1726,8892344050210917433480),(1727,1441187618913443888),(1728,1878064820314873906),(1729,968374535937245319),(1730,1108003718115508390),(1731,127557309087913),(1732,123706400825479),(1733,73753182904656193364787368),(1734,170982179242088),(1735,17614340000011127101951973209923690502),(1737,1697908740726382630),(1738,9335178535359059173437),(1739,15503908887),(1740,1720443784716410942),(1741,1720497661390233703),(1742,1153045212618539184),(1743,140752589545631),(1744,9335097462319832662184),(1745,1720443784515035223),(1746,633901773896676373163666981068),(1747,127008694263967),(1748,1715940185089040446),(1750,262474118076930293647676858374),(1751,140754200436965),(1752,1693422187489140777),(1753,1035947774888738918),(1754,36574286156368385428193288),(1757,1040445876421034153),(1758,1819512527936544812),(1760,139103322169540),(1761,123707340349576),(1762,16711983319),(1763,123707340431519),(1764,945894393044345653132953960510),(1765,309519165997544756919495245870),(1766,17181909221),(1768,130869725246509817381969958),(1769,132506252247209),(1770,119860593524788),(1771,122060220711071),(1772,15089914069593136472110),(1773,1400675013006606377),(1774,106113676853276),(1775,107598678076772488547999780),(1777,940927521757207821935511511076),(1778,1135026966690889852),(1779,999917327058518166),(1780,14905446628856040955950),(1781,756673461237555240),(1782,107598678058758090038738980),(1783,88521356574736),(1784,88512699531280),(1786,123705863176220),(1788,119860593524764),(1789,9335174021313266442292),(1790,4280140074941199900727),(1791,981897982156013608),(1792,981897982156128310),(1793,869299743725289634),(1794,136350113390712),(1796,792729753027379335),(1797,8892123371631763832968),(1799,1720442135448633391),(1800,1013432525396369460),(1801,63478060952963170955203656505872597052),(1802,14094753691269427855407),(1803,115465993126336620609208367),(1804,9150598490336890331256),(1805,9445818456959310102673),(1806,9150598493085333971064),(1807,5192923329041194462796328870584482),(1809,1085495067438268552),(1810,136905372795105),(1811,136905372737705),(1813,279805581928377254617188392977),(1814,111225344864161882049978405),(1815,14093821435702678134815),(1816,108203030288100962167349295),(1817,139104932864169),(1820,9150233644884560715857),(1822,1139534415615606836),(1823,125732897317788767427682354),(1825,1044962118283944007),(1827,1112516666678870180),(1828,132506654990502),(1830,1107994922022486178),(1832,13577744987886713684072),(1833,1153054010858872992),(1834,309520072249196622269337010231),(1835,9445818456959310471328),(1836,9445818463007429730480),(1838,17614319690372888063741565640496234533),(1839,140754200338601),(1841,111225344864159682556985361),(1842,124828343059143513477013598),(1843,11806425167262682431505),(1846,279805582186631672750512799761),(1847,9335174024054931456054),(1848,9187491958685784604726),(1849,5192905994554511962466671706652840),(1850,51177630859696522518938014278855401478),(1852,140754200477925),(1853,1387175209710575669),(1855,136904298070068),(1856,136896714637364),(1857,12684951717),(1858,1153054011261837488),(1859,16644120696),(1860,74357498236005667501695111),(1863,8560158547195238596744),(1864,8855464099249048592480),(1865,1026913082138239028),(1866,8855473075661977755750),(1868,15237519568823500128294),(1869,6161955681082121052213),(1871,1153060608063275196),(1873,35062317049478168128692256),(1874,3468280653922062196768),(1875,3468280652822214918176),(1877,7748182557097831983063236356874284),(1878,1860053722622074935),(1879,100616052662408),(1880,262470492037476332793661743148),(1881,77380144848951916751347888),(1883,34155954856764911877791785),(1885,36574286156393675605073958),(1889,4279937392065435312176),(1890,1029997548557217048855180664870),(1891,127557309087879),(1892,121509995135112),(1893,34155954888303853835837493),(1895,1035953269896061033),(1896,8486511172590022500448),(1897,1080956277666685031),(1899,9445872500154771439775),(1900,124807321936022),(1902,1035953266741813300),(1907,1080990362527146036),(1908,10671546420),(1909,1396198901975277621),(1910,633901773675297423283573186764),(1914,1139532215585407016),(1915,8523220008206863573127),(1917,15385129552409084207145),(1918,1720442135448657967),(1921,15504023716),(1923,1139547059999326328),(1924,1139548711078707320),(1928,9076653871010919268502),(1929,1387172460931538997),(1930,1044961022732017800),(1931,11807303351597028188192),(1932,633901772974231070991765995572),(1934,139103053660212),(1935,1396146124611772457),(1936,756683909819277361),(1938,15975425339125202853917),(1942,1076480171736342663),(1948,139104395993248),(1951,1387164214594281513),(1953,8523265057398753345686),(1954,9150625488841890267176),(1956,134155184332996),(1957,16980336836),(1958,1400675013140848681),(1959,1387212597199560757),(1960,132504104542374),(1961,9335137974922383736991),(1962,1950114167545806889),(1963,9445872513900345131069),(1965,633901773859782885566809153704),(1967,107601666449312979251273769),(1971,1085494518957596855),(1975,1153045214564942029),(1977,215421213909605466986906886161),(1978,633898146602645627224366383278),(1979,981900731069595782),(1980,9445818456958437687455),(1981,8892375571561427640456),(1982,9335137974922786513058),(1983,1153054010859069609),(1984,9335137974922383736977),(1985,1441187618040913952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c59782c30265 0x1d843b2829912a6 0x1cf40cc8a1711b6 0x1a6429e85490f06) (w 0x6cc621811f1a6a 0x1541c68381070e 0x32e42a4858e8267 0x4cc3a48ce503ce)) (q (w 0xe1c19a838d0b6e 0x4ce32e80550702 0x2c15987b1159d 0x15b477d45378c3a) (w 0x1af44a085370e7a 0x14de6d887a90f3e 0x16762a4862314ed 0xe3429b81331145))) (q (q (w 0x1e5c02a8381070e 0x4ce02a8339066a 0x2b5c2f185e50da9 0x15b4294813f0df6) (w 0x197430e859d0e7a 0x117c1c0833b0b6e 0xcd419c86250842 0x34643b0453780aa)) (q (w 0x31d42b2825117d6 0x18c433589dc8bc7 0xcec12782510ec2 0x1e0c22787608cbf) (w 0x2fac63c862d0c62 0x178c3788a150a2a 0x1541c683870702 0x79c2a48da08bc7)))) (q (q (q (w 0x1d34005865f0bc6 0xcec31284210a6e 0x1b140c08339066a 0xe341c083870266) (w 0x110c474453780aa 0x4cc36285370bc7 0xe1c1c681b31886 0x2762099c0550702)) (q (w 0x125c1354485890a 0x1b146e3881d0c9a 0x1e0c40787610886 0x2c1ec85410566) (w 0x15b4027837306ee 0x18a4474874d0a4e 0x27f439e84210c4a 0x310c19c8337066a))) (q (q (w 0xe041c3838d0366 0x14de099873700aa 0xdc41bb804d0811 0x23a4009847e809b) (w 0xcd42db804d0aaa 0xe340d98c43066e 0x1cdc02a8381070e 0x1cf2026c5370266)) (q (w 0xf6428c854d1922 0x1874027837306ee 0xcd40268d130e9a 0x4cc39b8339066e) (w 0x13602a853708be 0x1e0c2a0804f06ed 0x15419b8335009a 0x1363ca81330e6e))))) (q (q (q (q (w 0x297a099c941180d 0x2d020d9c62d0a7e 0x385c4ec45378c4a 0x11b423282a1056a) (w 0x12940898b268543 0x197e2508d468a7f 0x26e2335c49d1a8d 0x16844d146d58202)) (q (w 0xad433043b98772 0xcea399c6e91b96 0x1d0e30585ff1a8e 0x2a1c69d82a111c1) (w 0x1e7c4a0856d0c9a 0x1e943c6879d12a6 0x1e5e05087568543 0xc023d8c0430ead))) (q (q (w 0x1c6c26f898b182a 0x27f63ce8a150f52 0x2a7e38a89410cc9 0x27ec4a08ac70619) (w 0x1d560868754958f 0x2b3e4fd89411bc5 0x6a40e581d719f9 0x2c460ac8ac295cb)) (q (w 0x2a4a591c4a71141 0x29d2549c61d054e 0x1eec3344a75843e 0x2ce62aa8a5e8cd3) (w 0x2446488825b0375 0x2c2a5a0ce8918d9 0x1c2a585c63306ba 0x11dc72b4b8789be)))) (q (q (q (w 0xab4083830a976b 0x2f2634a8dae976f 0xd1a5c3c13f170d 0xd5c3f24bcb894e) (w 0x150c3448f5a979b 0xab430e8a4a97ab 0x245c523888297b7 0x2fae318832d13be)) (q (w 0x2fce2788c1d0e99 0x21045f980f917d5 0x12d44ee83e312ca 0x27fa1f1c4f1113a) (w 0x2484498859b0446 0x1fac1668b91171e 0x44c08e88cb167e 0x108c27880f9023e))) (q (q (w 0x2d0c37e8920967f 0x4fc38989170cf6 0x874083899d0602 0xc0640682cd1082) (w 0x13c459f88070171 0x3d346e68916900f 0xb7c128888304e6 0x23404d882f1022)) (q (w 0x25944ed88fd100e 0x1d3444e84b51196 0x32f44174b3f89e2 0x2a5411180fd0fd6) (w 0x2e3e16682511d86 0x346c47e808d100d 0x1f242a58aa9171a 0x177c30f8681122e)))))) (q (q (q (q (q (w 0x2484498859b171e 0x20343a686bb1c4e 0x227459f8841059a 0x2346a046bb89e2) (w 0x47401e882f0172 0x220c18087eb197a 0x203459f88410d76 0x13c444e874d04a2)) (q (w 0x1aee31789de8603 0x13c418083e31169 0xf8e0808d328603 0x11fa403c58b1cb1) (w 0x1f5259fc37f0712 0xe946ea4b8f87de 0x1fd25f5c453078a 0x2c044434bf388d6))) (q (q (w 0xb0c57588149603 0x26c43418b83110a 0x11c46ea49b18c9a 0x384426c84d707e2) (w 0x3b5c78c4aeb976a 0x44c34584791bf6 0x25745aa8a289817 0xb0c6d4866096ab)) (q (w 0x82419483270532 0x193430d856d16aa 0x1a540898aea96ab 0x3056397889295d7) (w 0x30961ff83f31ba9 0x22345c1870115ed 0x2bac2a188151aaa 0x221472f886902b2)))) (q (q (q (w 0x3304449862313ba 0x1efc6e887c8985f 0x148c10f8d991556 0x22544448c2f1132) (w 0x224c72f886902b2 0x18fc317888d1982 0x188c4ee8885059a 0x1efe2a48d35110e)) (q (w 0x148c40a84971555 0x22745ea88991816 0x221c44682cd0f7e 0x152431f8d350c5e) (w 0x224c442886902b2 0x188c66089dd1cbe 0x148c6268a5a8f7f 0x1672605c59b02b2))) (q (q (w 0x17fc31189ab068a 0x152c322859d8c02 0x1f0c3b98c0b10d2 0xb346cc87c91552) (w 0x1a64443868b113a 0x188c3df86951132 0x269e30789a68f7f 0x1efe3df832d1109)) (q (w 0x1efe3df8b431125 0x1d2183c223060d 0x335c2884075840a 0x302e54f8bb69687) (w 0x193449d895515ad 0x85e3178216985f 0x1cbc7404c37911a 0x3f4443472f896a))))) (q (q (q (q (w 0x389c44c8a6916aa 0x18b4449872f10d2 0x1fd44a688850c86 0x11e423b89dd113a) (w 0x1efc44885190c4a 0x191c26484c70902 0x11dc6ea44c9898e 0x223422984a10e5f)) (q (w 0x2da414244c98992 0x1ebc3ca895304ba 0x2c042668ba511c2 0x22143188bb115fe) (w 0x1efc448864d0902 0x1f040668c96899b 0x336326893b14d2 0x19344d98ba51931))) (q (q (w 0x2d54316889291c3 0x221c5018b010d32 0x1efc44884b511c2 0x386a266c4cd0902) (w 0x87436a48e1823a 0x226434a89c69603 0xf8a5b4c4c9099a 0x2da450189b3136a)) (q (w 0x21a424084b505be 0x1f5457588151c4e 0x133444c869511c2 0x1c7c44243e38992) (w 0x133444c869507c6 0x13264e6830087c7 0x88c60543e387c6 0x4743ea87f5174a)))) (q (q (q (w 0x22442b684b51406 0x2d7c64744cd8f7e 0x15b430d83e3099a 0x22643df88910602) (w 0x224c31286470a32 0x26b2266caff0c5a 0x2bfc30084cd08be 0x13361f186250c8e)) (q (w 0x39fa470c6251e91 0x1e52266c4cd0b6e 0xbec68f49ad8146 0x206c1a4889315d7) (w 0x2d7e41b89ad0876 0x20543ea8ba51c55 0x2e44b480f9023a 0x3c845d2895c96d3))) (q (q (w 0x2274449804b009e 0x226434c88870d16 0x1efc44884cd0d2a 0x21a41048d1c9817) (w 0x221416681591452 0x5446058b691762 0x2e5c28d82fb16ca 0x22745af888d1126)) (q (w 0x226434c88870d16 0x1efc44883e30d2a 0x312a1f1c97f099a 0x1a344ed44cd859a) (w 0x2bca3dfc89d139a 0x1c9c37084830ca6 0x2fb45a144838e52 0x14443bc8aa902b2))))))) (q (q (q (q (q (q (w 0x1c9e09d887c8a23 0x1054394c9e3087d 0x23624edc0ab10fb 0x2bcc58385df0e4e) (w 0xb5c1da8a2d0f8a 0x1d943c3877505ba 0x137c2278c4b1e3a 0x121c4488a1313ae)) (q (w 0x22645cb8be302b2 0x221444685190a92 0x191c4e085fd0c02 0x1a3463c89dd0f7e) (w 0x21a44e688951112 0x224c44e84f1111e 0x564555472792fe 0xefa3dfc523059a))) (q (q (w 0x17043e28dbd07b6 0x1e1c3ba856f0ae2 0x3a646258b651632 0xefe26f859b090e) (w 0xb4c13e809d1029 0x17c17a456f8586 0x1e54149810f0066 0x2ec413e82830172)) (q (w 0x1dcc68f83491236 0xf943ea89f50f86 0xefc0a8856f14fa 0x15244488889112a) (w 0x22144e686310c8a 0x166c29184870f7e 0x13c4447897f1126 0x1c9c443821f113a)))) (q (q (q (w 0x1cc440a405f90d2 0x21a410f883713b6 0x221416685108527 0x18bc6e288910526) (w 0x22645cb805f111a 0x224c393888717f6 0x21a4278897f111e 0x273435d405f913a)) (q (w 0x2ad4389429380be 0x17c611889c85eb 0x13340a88aa0877f 0x221c02787db1122) (w 0xefc44c89930d1a 0x224c264888f090e 0x2214149888d0366 0x227402f89d30aaa))) (q (q (w 0x2aa43b9872080bf 0x38f472b8dd48367 0x3752149c5c5167a 0x49a1dfc3f107fa) (w 0x8843ea41278ada 0xf6423885c1184a 0x356c24084d909ae 0x1e744a98899172e)) (q (w 0x149431d87a50f1a 0x2ba444e86151126 0x2ccc4d143fd8846 0x16642118ae9113a) (w 0x18ec3ce89530ba6 0x108c574889d0c2a 0x2a1a264c8690a4a 0x1004264856b1446))))) (q (q (q (q (w 0x1e7c4a0811f07fa 0x224c43485250c76 0x108c574889d0c2a 0x3dfc1fec3e31136) (w 0x2ba45a6889c8993 0xf2403844cd8846 0x205407980f1004e 0xa4457d8481092e)) (q (w 0x824115823f116e 0xf6441b83270646 0x2504511866280e3 0x136424089a30f82) (w 0xb0c19180710532 0x22645cb8ee7099a 0x227430a864d0992 0xf8c44d842315d2))) (q (q (w 0x53a038c11f07fa 0x67c1a280f1846a 0xbc01683770342 0x13c50180b90f2a) (w 0xcba079c4b505f2 0x140428187090516 0x15ac2ba84f309ba 0xa2c1f38b288517)) (q (w 0x18ac30a864d068a 0x1b8439d81271122 0x2c1c6ad8495085e 0xe5c50a89530f1a) (w 0x2d343cf879d0f4a 0x3b9c07988691b62 0x1c434d8899172e 0x2ba444e864d0c2a)))) (q (q (q (w 0x224c44a88890846 0x1c61f1889b096a 0x3752145c63705fd 0x2242148c4790d42) (w 0x25044a98ad71936 0x221217fc75b0eb2 0x114026432f8156 0x2e421f3c2ed0793)) (q (w 0x20542478c151466 0x2264294805f07ce 0xf9e6e288911906 0x26b41f38b3910d1) (w 0xbfc26243e78c5e 0x1fd43ea846b07ca 0x17c32680f90236 0xf261e480b887fb))) (q (q (w 0xbfe02f864d05fd 0xf9426281090fe9 0x3fc77488148993 0xd0411c44cd8fea) (w 0x9c1b980870102 0x131402683d9005e 0x13243ea891b099a 0x121c1fe83c905fe)) (q (w 0x320c44c83e7111a 0x306a11cc05f17e6 0x347c44942ff8a36 0xc821e4c34906ae) (w 0x6cc3e143e794d6 0x226a0d9c6810f92 0x17dc32242398472 0x1e2a094c62d0252)))))) (q (q (q (q (q (w 0x28544a983fd8906 0x8e41f1888e8907 0xb9478842399136 0x110c11c44c98c6e) (w 0x15be4d689a0899b 0xdc22c1c5831aed 0x17de608835717d6 0x11e1bb80470f29)) (q (w 0x20dc1fc838d1ba9 0xd14023835919d2 0x3b9c29288690f9e 0xd1435885f71126) (w 0x15bc76e40478a32 0x1d2023c415008e 0x375c40a407587aa 0x17de4d6843a87ab))) (q (q (w 0x1aee1e18ae917d6 0x3c72390c6371951 0xfac6ea46bb8d76 0x29da393c3a508e2) (w 0x2e741a2862b09c2 0xe9423f47318a32 0xe323c5c4b50e77 0x1aec3c5883706b2)) (q (w 0x2fac221888d0bee 0x1aee393888e8bef 0x17407745f78bee 0xb4c4bd84c481df) (w 0x17ec4ee4727891e 0x121c6b289b1110a 0x1e2e3ac895300be 0x228404f87271029)))) (q (q (q (w 0x13123dfc05f0c5e 0x1efc44684870f16 0x18bc04f88a08f7f 0x22de08587f49143) (w 0x2fac22f83d90f7e 0x8e4443889b0d76 0x1e2c44347bf8bee 0x17dc44d86bb0472)) (q (w 0x117c1ec810d1386 0x17dc35d8239110e 0xe943df8dd5171e 0x17dc44d8beb186e) (w 0xe943df8dd50786 0x18c46b288848f17 0x15b40b547bf80be 0x172c2a488991122))) (q (q (w 0x226c02f83d90a32 0x1e2c2fb8239110e 0x199443487b70f1a 0x15b45d2826f1672) (w 0x117c44c832d1122 0x18c411c888700be 0x9ba0b5c5f71136 0x226c442816b0b96)) (q (w 0x13120b5c78b0bee 0x35943e3875f116e 0x1aec1ec845f090e 0x8e4443889b00be) (w 0x20520b5c16b0bee 0x42c39388df065e 0x34043fa8ba5011a 0x22341ec805f08be))))) (q (q (q (q (w 0x8e444386bb02d6 0x5ae5f585f71136 0x17ba197c4431119 0x254c6e445cb8446) (w 0x2aea2f7c59b142a 0x123c1ea46bb8c2a 0xf9452743d58902 0x8240d088688e4f)) (q (w 0x312c51287ef02a2 0x224c1ec8899172e 0x1d943de889c8f17 0x75c2ea84eb0d22) (w 0x68c2da8137029e 0x224444984df02d2 0x13ae0ac8eba82d3 0x2e4091824102d1))) (q (q (w 0x1e2c20284eb10d2 0x1274253881505be 0x11c5d587951baa 0xcf41a0836f06da) (w 0x18dc210889b110a 0x12041e285f30c5e 0x268421d843f1126 0x5ac35889ad1122)) (q (w 0x29344fa4123882a 0xde42a9889902d3 0x2eac023804f0246 0xb7c21b878b9126) (w 0x1a4459d8c2c886f 0x129c2548dd48f7b 0x223c04885c48f8f 0x197402f889b15d2)))) (q (q (q (w 0x226c0238ae8916f 0x3c72023c65d00be 0x226c57486b119d2 0x140246fc65d00be) (w 0x17ac21c897b8692 0x7fc28945eb8816 0x18cc1ab84e10a66 0xdca0ffc5b10b66)) (q (w 0x278c0268513808a 0x20dc35883450bee 0x197402f889b15d2 0x2ba22d8c8df1132) (w 0x197402f889b1966 0x17de4a4827a8b67 0x254c2d98885059a 0x2ba421d808d0cf6))) (q (q (w 0x342432e805f1136 0x226c2d88bab008e 0x16ce240865d00be 0x16cc1e4cd730791) (w 0x2eac448804715d2 0x197402f889b0b62 0x11c1e48ae88b67 0x226c2d88bab1122)) (q (w 0x276a1e4c65d00be 0xb4c40a8637106e 0x18ec3ce89530d0a 0x16cc2d88bab008e) (w 0x197402f889b15d2 0x252605588d491bf 0xb3431d896d0d09 0x11c2d988df110a)))))))) (q (q (q (q (q (q (q (w 0x17c44d85b11756 0x365c55a45b38cba 0x221457485b3172e 0x16dc023863b0f3a) (w 0x17c44d85b11756 0x31ac5cb48df8cba 0x226c2db8ae90b66 0x237c240865d00be)) (q (w 0x9dc0a8883e92db 0x237c240896d011a 0xb3431d87a91552 0x16c45d58047110a) (w 0x16cc5cb83570b32 0x17c44d8ae90b6e 0x23545cb483f8cba 0x226c2db8ae90b66))) (q (q (w 0x20fc052865d00be 0x197402f889b15d2 0x226c20a8ae88b67 0x2ba241fc65d00be) (w 0x197402f889b1ad6 0x226c4308ae891bf 0x16cc443865d00be 0x27c3e3843a8b67)) (q (w 0x10dc3f7886892db 0x10fc31b888505be 0x26b44498b970876 0x16c44488ae90ade) (w 0x226c247883f0b6e 0x16cc447865d00be 0x1fbe1ac87948b67 0x17c44d8ae90b66)))) (q (q (q (w 0x35ac4b645b38cba 0x197402f889b15d2 0xf261e485b3102a 0x17c44d87ef15d1) (w 0x237c14845b38cba 0x223c1e48091116e 0x197402f889b15d2 0x13ac3c588688123)) (q (w 0x21a416f84ea8523 0x224c6228553110a 0x15bc3ca88151d8e 0x35ac4b683d50246) (w 0x2eac0238ae9082a 0x16cc1e488990b62 0x24432e805f1136 0xbe4501825c808f))) (q (q (w 0xf260ec80588123 0x104c2408375086d 0x223420a8cd90246 0xc401482390886) (w 0x24412e8111102a 0x10c0b8816d110a 0x24674c87588053 0x3c60d080f1033d)) (q (w 0x332197c32f0471 0x125c61740cd892e 0x153444880cd06eb 0xa451e889901e6) (w 0x20544468ae9113a 0x2e45d888851dd2 0x1fd465f832f111e 0x135a066c0430472))))) (q (q (q (q (w 0x2212079c4d902d6 0x8242648a2505be 0x5ae11c81a11d1e 0xb7c1ac854d0f15) (w 0xf940b58c45110a 0x10542b788930472 0x123c266888d0146 0x46c3ea8111102a)) (q (w 0xa406682f91406 0x28f444c40cd8086 0xa60148043019a 0x1562066c3631a19) (w 0xa420b5c2450d36 0x1f1c30a881505be 0xd141a085191136 0xdcc763862f0902))) (q (q (w 0x48c449843f0876 0x2214022856f0146 0x11c44e8c4506b2 0xb7c6734123882a) (w 0x48e09187948523 0x16f2197c6c30f11 0x11c44e43639396 0x275c618850687ab)) (q (w 0x85c6a583368827 0x10de30a8a52842f 0x1082264ced909e5 0x11c439744cd8c4a) (w 0x91e16682468ab3 0x166c28d832f0b7d 0x1141ad83fa865f 0x2ca436d843687f7)))) (q (q (q (w 0x16c604f82ec8adf 0x16ce1598521101d 0x3dea0eac1d50765 0xb1435643b38092) (w 0xd6c46e42c5859e 0x110c3c742cf8c6a 0x1542e7885e8d5b 0x1b0e026874e8b9f)) (q (w 0x19e236dc05510bd 0x18d401d472f88fa 0x1e2624b89fe8077 0x2df23c5c0a116b1) (w 0x40441047c796da 0x151c26447ef8fbe 0x3412264c3450c56 0x1b8435983310666))) (q (q (w 0xe840e185a90f02 0xf0422681e90b76 0x18ec37a8c7d17fa 0x1eec34186810606) (w 0x1af44a987150f3e 0x185432e86f113f6 0x29ba198c2a70c9a 0x7a42dc83c1089a)) (q (w 0x1c6c18186830d02 0x2ff43ce89530f52 0x193463e83a10cba 0x250430a82a70dea) (w 0x14f413741e98f3e 0x11c423b8dfe8667 0x16ee22188748b53 0x15b443482a70fa1)))))) (q (q (q (q (q (w 0xcf41a288771956 0xeb43d246e190fe 0x1464299863b10ee 0x1b841b9837707b2) (w 0x220430a887f1e42 0x20ec2dd43ad8666 0xd6c77b8045075a 0x235443980131106)) (q (w 0x204c39b83331102 0x7e612d81f8875b 0x13c472827d0342 0x9f2370c54111da) (w 0x5dc1fd8c1d01c6 0xccc41688e901c7 0xcd43f286ac8667 0x1e0619986c3066e))) (q (q (w 0x93c40a82c3152d 0x2d64071827d01f2 0x18543c08177183a 0x3ac22e40e38666) (w 0x3cb420f803b01ce 0xddc302860d0c16 0xd6c1678ec70962 0x10a201dc04502ee)) (q (w 0x14e41bb40e78226 0x3ae19b83350d86 0xb3e1a083f906f5 0x2c404e80d301c5) (w 0xec1fd40e385f2 0x339447c85390eae 0x2354071888d11e2 0xd1468b403b813a)))) (q (q (q (w 0x18ac27085331e06 0xee0c0803b01c7 0xeb4199c16f0dc1 0x2c404e80d30076) (w 0xe0c255403b85f2 0xe8453643ad86fe 0x185435d86611c26 0x1934331844d0c9a)) (q (w 0x1e7c4a087a90e36 0x185431d879d12a6 0xfee5a68ce70782 0x4bc2c085450371) (w 0x15602a885f026a 0xaac18181c30cc1 0xa140f989a2826b 0x11c423b88a28373))) (q (q (w 0x10a607e89b883e7 0x33ea22eced31d29 0x2943cb44ab8d1a 0xa2e251828a8dc3) (w 0x1afa3c0c4a71141 0x11dc7b746bf8c4e 0x1f4634d8f7e8f2f 0x334241fc54d168d)) (q (w 0x1894180485f8c3a 0x19ae20c866a8603 0x1cba1d9c5510765 0x444757472f8c52) (w 0x22de3488c2c9143 0x2dda297c6270a5d 0x11d45bf48dd8d22 0x239630e899a91bf))))) (q (q (q (q (w 0x1e124b6c0a11b05 0x1a4470f47858aba 0x26b60038cac9337 0x1cd23edc83f0fb5) (w 0x187456747358722 0x26c628f8b86907f 0x1232053c0a712c1 0x1294031448d8c56)) (q (w 0x258630d8ac680c7 0x14a150c5270541 0x27ec79f405381f6 0x13ae29284ea9373) (w 0x208a0b0c72502c1 0x245a392c8250a3a 0x33724e0c9210a3a 0x272e34d89c3823e))) (q (q (w 0x160a117c55b045d 0x114c4e345838686 0x2a624e6c11f1396 0xfc41eb49d3945e) (w 0x1ccc2378a8693af 0xdf432686151b96 0x34b2237c6df0ea2 0xad65438437056a)) (q (w 0x1d82399c46b12b1 0x1d4619b83390f96 0x124421b8efd1b95 0x1e7c4a0864d092a) (w 0x198a3e5c79d12a6 0x329a4acc64f089a 0x26c02642f585ea 0x320c08880b9123a)))) (q (q (q (w 0x1cfc511c8c1104a 0x4a43128bd31aca 0x4a60278da30b32 0x288e16f82cd1445) (w 0x224c49085311009 0x224a512c8c10d1a 0x28be22d808d1a36 0x2672519c2a51009)) (q (w 0x6840cf8209026e 0x224c5198ea702a2 0x273c4558a23090e 0x277c31788f3009e) (w 0x29a4486499d8c4a 0x4ac4028825123a 0x134408983011c4e 0x22ac07c899d1202))) (q (q (w 0x18bc4798601139e 0x2092268c62513be 0x201444987131766 0x28bc3c1867b0136) (w 0x273c45584d108b6 0x255451244d18c4a 0x204449089010252 0x23cc26888c10d1a)) (q (w 0x15544c989df0c5e 0x28c3c741298c4a 0x1384299899889a3 0x3c38549998c66) (w 0x2a4453c81890032 0x4fc26f825102b2 0x26763478cd28e17 0x15ac4a98bb90bad))))))) (q (q (q (q (q (q (w 0x283c4b987130a32 0x288e30a864d060a 0x356a2b9c39d0ae5 0xb1c3ce87cb12a6) (w 0x1f2e30a88b90c76 0x220a3c4c2d30f11 0x127c4ea4a258026 0x28be2a78d5493ab)) (q (w 0x28ce26b83a509b1 0x2b42527c59b0a21 0x105c07443a98752 0x294e5bc8aa281d3) (w 0x34aa534c4431215 0x28c5fb4a6b8586 0x252e16f894a94db 0x33ca53bc35506f1))) (q (q (w 0x2a5e30b851d09be 0xc2a467c16f119d 0x84c1558579153e 0x2a86091888c953f) (w 0x15dc5898af508a1 0x2a1c4d181b90cce 0x253460283b50c9a 0x1fd422f85590902)) (q (w 0x47c4e380f30ad2 0x225434d8123111a 0x1464023889d1112 0x137c11c855310d2) (w 0x250450685391126 0x11463ce89530f3e 0x2a82551c4870371 0x88c4874aab8886)))) (q (q (q (w 0x134c07c84030faa 0x88c5db490f81e6 0x2b1e1f1889a9577 0x18b429e8bbf0a1d) (w 0x13742cc863b1136 0x1e3444984e9047a 0x257436e8a0d0ed2 0xaac3dd87b50f6e)) (q (w 0x186c2948a9d0276 0x294209dc64d0ada 0x2aac447423d8236 0x1376555889a8557) (w 0x36c4287c2a10fe9 0xf54316c889112a 0x2b1c34f8d5c8ed3 0x224c1ea865d0b6e))) (q (q (w 0x1da63b4889b05f2 0x143e44488950a1d 0x1da4443862d0471 0x49c6d8462d87aa) (w 0x49e31683d50472 0x1c8e37387231831 0x167e2cf81550a05 0x31bc1de85730dc9)) (q (w 0x28a441e8b311b7a 0x193409d8d1f172e 0x186c2db8889112a 0xf5431684ff0ada) (w 0x186c19782fb043e 0x87c31683d50ada 0x2244093c127110e 0xbee44c85490277))))) (q (q (q (q (w 0x512197cb631991 0x153c17d41458c46 0xbee32289df10d2 0x29221dec7cf10d1) (w 0x18c43e488850e36 0x223431282fb0f7e 0x8e444382ad0246 0x223c02f87f50c72)) (q (w 0x4644e3405f87c6 0x246c78a42398d36 0x2c0467387d50a32 0x17c44d849705a6) (w 0xbec01d881485f7 0x1e5217dc047113a 0x274175827d02ee 0x280c60e879487c7))) (q (q (w 0x223c091888d05f6 0x8ec5d88f4285f7 0x280c161869b064e 0x20dc5c18b89110e) (w 0x15ce091888d111e 0x221a316c45f0d75 0x15cc40a83e30076 0x254c44881271132)) (q (w 0xbec749863b0f3a 0x11c44e86150302 0x226c555805f1136 0x17c26e42fb80be) (w 0x21a441b833287c7 0x52a17dcbb105f6 0x13dc1a183251ba6 0xf8c44743338a8a)))) (q (q (q (w 0x2e94316890e8687 0x48c574889d0c2a 0x2bca26ec05f1136 0x224c26e8481149a) (w 0x226444e864d0c2a 0x48c574869d1dce 0x223c17c805f1136 0xef476e44dd87c6)) (q (w 0x224c200863b0a4a 0x2ba444e861505f6 0xef602f889b0246 0x4ac264845f1431) (w 0x224c2928edd10d2 0x48c574889d05f6 0x1c22264c05f1136 0x1e7c26f8b6515ce))) (q (q (w 0x2d422b9c79d142a 0x2244095862d88be 0x1854264842f0ae6 0x223450a879f1282) (w 0x254c34082c31346 0x224c26e83bd0f3a 0x2ba444e864d05f6 0x10be02f889b0246)) (q (w 0x1204089862d09a9 0x2e0c40a8615050a 0x17c44d8ae9113a 0x2242264c123111a) (w 0x11b40958b8b035e 0x2e9437a845f08ca 0x185444488950fea 0x48c574889d0c9a)))))) (q (q (q (q (q (w 0x132433e805f1136 0x10bc2d385a50802 0x1e7c3ce894112a6 0xbec26e8893077a) (w 0x6bc2f989aa835f 0x13520d7c3e3111e 0x6bc4a6842f8802 0xab437a845f0226)) (q (w 0x254c5c188150fea 0xef43cf879d1282 0xbec26e83e3111e 0x2ba444e8615111a) (w 0x2ec402f889b0246 0x20dc5d38868835f 0x2e943e543bd835e 0x22344498889043e))) (q (q (w 0x6bc20a8ae9113a 0x226c17d8ee71132 0x2ec41de44dd80be 0x10741b944dd89ba) (w 0xefc41b8349196e 0x10760d7841709ba 0x54414382c30991 0x32dc4458891024a)) (q (w 0xefc3078601106e 0x250420e841709ba 0x1e744a98a150f3e 0x224c1de85250c76) (w 0x2ba444e861505f6 0x17c44d81af082a 0x17c44d82ab1762 0x6be66f8720824b)))) (q (q (q (w 0x21a409287d1110d 0x226c17d88930a4a 0x65413e42ab80be 0xbac04e8969064e) (w 0x11442a28890832b 0x185417d863b00e2 0x4944438593113a 0x223c155805f1136)) (q (w 0x116a038caa107c6 0x21a4155ca031762 0x4940958891024e 0xef6038889907c6) (w 0xaae1f181250555 0x164408f8e030add 0x7544a0878d0ad6 0x18ec448879f0f4a))) (q (q (w 0x224c41b8869024e 0x221c2c9889d0c2a 0x1c47738899024a 0x17e402f889b05f6) (w 0x37541a083f70c16 0x223c2ac83bd082e 0x13521dec2ab07c6 0x227417d889310b2)) (q (w 0x226409288870b26 0x223c1de83eb00e2 0x340a343bf87c6 0x30240f5818b030e) (w 0x301436f89d90d9a 0x2a1c3fa83970aea 0x19345cb8b071b32 0x254c08f83bf08be))))) (q (q (q (q (w 0x1e7c3ce86dd1282 0x21a4093863b0f52 0x22341de83b50556 0x1c444c8ee70246) (w 0x223c2c9889d0c2a 0x224c444889507c6 0x221c02f889b05f6 0x7741d8400d824a)) (q (w 0x22745d282f480e3 0x22345748097092e 0x3e408988150246 0x226c0068343110a) (w 0x10ba092c88700be 0x1c4c4a982850902 0xd0c55e830508be 0x18540068885059a))) (q (q (w 0x49e5d2805f1136 0x101c566805d0f29 0x3f408388150faa 0x49e3fa8343024e) (w 0x226c574868f0525 0x22720a3c34300be 0x221c0928147024e 0x224c41d8794824b)) (q (w 0x21a41a1863b0a4a 0x49e02f889b0c2a 0xb341a184010991 0x25044a9800d110a) (w 0x2274093879f0f3a 0x221c092812315d2 0x49a092c05f1136 0x2c843e18a0d1ca6)))) (q (q (q (w 0x48c2b4888d129a 0x1a6c079800d110a 0xbe45018147113a 0x3ce1a184b5024a) (w 0x16f42e081c30115 0x21a4071813a8117 0xd0c1fb83411b76 0x226a092c0f31132)) (q (w 0x3cc44c805f0a1e 0x1e5401480e2824f 0xa409388908053 0x221c1ea86150c76) (w 0x1cc2014c05f1136 0x226c01480e3824a 0xf5432e80f300be 0xf5432e80e28053))) (q (q (w 0x38e079805f1136 0x2c1c24a85750569 0x2254091888d168a 0xe5c1a184b51112) (w 0x2d3416e82d70c9a 0x254c4d1879f1282 0x1854773863b0f3a 0x22140798b971132)) (q (w 0x48e02f889b001a 0x2d32014c3d50052 0x17c44d8b971dce 0xa416683d501e6) (w 0x2a2a092c00d110a 0x1c6c4a08953174a 0x18ec3d4879f0f3a 0x1854014812501c6))))))))) (q (q (q (q (q (q (q (q (w 0x226c006888507aa 0x36079889900be 0x36006835b0f29 0x3402381231139) (w 0xa64cd8672801b 0x310a023c2b31cf5 0x2a9a02fc47308f6 0x2ab42e940e3873a)) (q (w 0x3ce1f8886507a2 0x2a9422d810f0fb9 0x9cc477808d1cce 0x27d447e85e90d16) (w 0x1c0c3e28d99128e 0xde2091c2cd0e32 0xd240d081259ca2 0x1e342818d1f02a2))) (q (q (w 0x264c2aa81230eea 0xb342888873009e 0x48e26f851b0b36 0x22093c03106ed) (w 0x79a09dc66b0cbe 0x1b0a0a3c49f094a 0x2cac5794187819a 0x79e2b684ee83bb)) (q (w 0x20aa149c0a30199 0x3d3453f42ab9906 0xa6410483210586 0x187c0ac870b1a9e) (w 0x14f4489887f123a 0x191c6e689930a32 0x15dc38342b59906 0x1c2c62c82090386)))) (q (q (q (w 0x353c28f81590eda 0xbd630e864d04a2 0x202424782df1061 0xd0e0228cba85f7) (w 0xe763dd86bd1ae1 0x187440482b30a62 0x1a6434689071262 0xad664188b1056a)) (q (w 0x321d8c3430d85 0xb8402942b5856a 0xf7441889230402 0x1ee4363875f098a) (w 0x3415985310f76 0xaac404846b091e 0x46c08889070fce 0x346449880f9023e))) (q (q (w 0x1b0a155cc83056a 0xad41558c1d1906 0xad634c871e8557 0x29521dec33d1071) (w 0x261c62743bf8c9a 0x142445243d591ca 0x1076159880e87c7 0x169c0ae884703e9)) (q (w 0x7d2228c2dd03da 0x7b42d3815d181a 0x11417641ed85ba 0x20aa0fac09f0e9e) (w 0x110c47c81f505f6 0xd643a741f59262 0x24ba17dc415087e 0x1b0a0fac2ab03ea))))) (q (q (q (q (w 0x1d3a21fc3570a26 0x3654407445b8146 0x107c4898ba3152e 0x2474314833d068a) (w 0xdcc1e28c6488e7 0x10ec44b84731e96 0x23543a7804506b2 0x4c47c8d6b08b6)) (q (w 0x7d6155892f03ea 0x2e8a1e2c6db13c5 0x3a43a7880f06b6 0xe1a239c8090566) (w 0x2d8223dc6db0a7e 0xd043a7880f008a 0x11cc23d8c6507ee 0x27c441588090566))) (q (q (w 0xf1447c80131262 0x26c17643c5920e 0x11ee3a78473808a 0x27c447c845b16a5) (w 0x3294498847b1056 0x27c4498447b88e2 0x20ac47c80130993 0x11ee23d849f093a)) (q (w 0x23e441584790991 0x13263768d9f10ca 0x47c2528b270e9d 0x23e422d844089bb) (w 0x24c426e882b13e2 0x116e08f84c90d26 0xd041b980450e9d 0x11ec22d8c6507ee)))) (q (q (q (w 0x24bc0fa8907078a 0xdc20fac00d0556 0x18dc17d43c586aa 0xbee22188f9014a) (w 0x116e20a8c450d85 0x22c415582fb125d 0x1b0a17dc90703ea 0x30743a7447b94da)) (q (w 0xc401183728993 0x13be05686c289bb 0x22c417d811f0991 0x294c48841f583ea) (w 0x1326701863704fa 0x10da1f3c3e71ce5 0x12841eb450f8406 0xacc28743d786a2))) (q (q (w 0xd444be45118c32 0x11dc11c84b28a7b 0xd4c3f242398f2e 0x136422984da8a7f) (w 0x272c0ca84b28ab3 0xcdc3f2869b023e 0x6561c88009066a 0x15be011802104f9)) (q (w 0x15ce54c85ab1d9d 0x250433182990645 0x339c31d82c30f3e 0x15ca2bac64d0c2a) (w 0xe1a2b9c5191902 0x15cc2ba8867183a 0x136422f84810796 0x1a6c2c9811f138e)))))) (q (q (q (q (q (w 0x27340ca87d10802 0x220cac1f50d36 0x18dc056866b0882 0x15cc13687508ae7) (w 0x6c424e89788ae7 0x15cc20a865b0722 0x7d434d81950c6e 0x15ce29c8a82832b)) (q (w 0xba4631858b1ee9 0x15d61bf82e51c06 0x201c2c585391ee9 0x164c26481a90476) (w 0x1e8c1bf84010d36 0x132405683808993 0xdfc1c182390f46 0x2b60fa869b032a))) (q (q (w 0x27620cac1c704c1 0x15d211cc2d905c2 0x13261fc88070a72 0x5340ef811b00ad) (w 0xb946318e030992 0x162417487bd195e 0x3aca264c6911c06 0x7d22bac4af07da)) (q (w 0x13c46744c98992 0x1624264855319fa 0x7d43488e0318c6 0x2122172c2e905ca) (w 0xb92264c0130f46 0xb9617484c91676 0x23ba174c01311e5 0x18dc4ed45918026)))) (q (q (q (w 0x237422a8d0a8bf3 0x318c2f985fd00ce 0x2784657832107ce 0x19e0fa869105ca) (w 0x8ec3cc80b51735 0x14e43488caf0642 0x19e0fa82e500ce 0x384013840500dd)) (q (w 0x183410385db050e 0x31042d681751d0a 0xc82037c5390c6a 0x7d434880670462) (w 0x1bc657406785ca 0x377a037c2310d22 0x110c43988f1184e 0x164431d879f0ece))) (q (q (w 0x386767861905d2 0x18dc0bac0a50e51 0xa042298a30840f 0x337c10343e78aea) (w 0x38659d806f01c2 0x2dbc0d780a507cd 0x6be31b82310d22 0xdb42218f4b1885)) (q (w 0x17542ec83ed07f2 0x4c47842078b22 0x19fc2f4830c86db 0x16641b6844310e6) (w 0x1e7435e8953040e 0x1644552863b0f52 0x3842b58b6f035e 0x1864056806f1d9e))))) (q (q (q (q (w 0x8c414c82e50d22 0x340fa80671676 0x17fc306832e80df 0x16042978d8b0baa) (w 0x1a4403785450c4e 0x2cec11882bd05ca 0x3d42037c1f500ce 0x19c59d806f02ce)) (q (w 0xe12033c4c903ea 0x1c3c171406f88ce 0x35ec70040e18d66 0x3e0c6f48bbc835f) (w 0x1c542f48d80840f 0x187410f8bcf1536 0xb8e2f48c7c8463 0x159a172c3011215))) (q (q (w 0xb8c132430d802a 0xcbe1a08dfe85c7 0xe164018ce50ff1 0x23f20c3c4ef030d) (w 0x3aba1f3c8bb19ca 0xea2264c04b021e 0xd7425843a98802 0x94428a435d8b56)) (q (w 0x1d9c4a08aae8a2b 0x3332297c56d0c36 0x34d447745758c4a 0x176605186c28b5b) (w 0x15ea2edc2511875 0x1df40d2820b031a 0xe841e086e514de 0x31f44d98681089a)))) (q (q (q (w 0x1eec3e486f517fa 0x9b4062864d0bb6 0x69630e82a704a2 0x3d52226c5d91035) (w 0x27c601457b84a2 0x69616681a48bb3 0x1992316c9f916cd 0x11ac334465b8f76)) (q (w 0xa9c13287f30d7a 0x186c53d8c7c8cbf 0x69632e81a48cd3 0x42c335c2a51d45) (w 0x19f661483388ce7 0x1b364368deb1105 0x1b7e45d82ad0ffd 0x21c04081cf00b1))) (q (q (w 0x73e00486c280b3 0x36b2376c0091eed 0x11f40e747078536 0xfdc0e7470f88ea) (w 0x1dac3dd86688e53 0x187413186f70d7a 0x15ac5a74669854e 0xa9c30e89731526)) (q (w 0x1da616589ee8e63 0x356c3bec95517fd 0xab615685088f2b 0xbfc42f81430e45) (w 0x15b466d829504d6 0x2b6c30e87670b36 0x356c3e089410c9a 0x1c8e5f18a128287))))))) (q (q (q (q (q (q (w 0x1e6634c811f16a9 0xddc1ec833d127d 0xd243dbc04f1b0e 0x186c2b6851b15d6) (w 0x1ef62cd855509be 0x22a43dfc85b0019 0x4a43de862513a2 0x167465c412992fe)) (q (w 0x4a62db865d0252 0x4a4172868b0c8d 0x2d12094c555096a 0x356c11280e3037e) (w 0x1f1417f8cdb0b7e 0x1dd43b389410f0e 0xd2468f8771142a 0x15b428d82950f6e))) (q (q (w 0x22ec45f84df0c36 0x297c5c6889f0b3a 0x38cc4b2864d04de 0x230446186470b36) (w 0x12d44bf85b70252 0x4a610088110aaa 0x1d3a14ace27118d 0x322cece271b12)) (q (w 0x2c843e48aa91732 0x22c447c859d1056 0x389c2aa826f171a 0x204409482950602) (w 0xa5623888e08253 0xdea2cec85b1151 0xd14074812b0cfa 0x73c6148a768e9f)))) (q (q (q (w 0x1ebc1ef84828f6f 0x15b428d8ad712be 0x120e32684df0b36 0x119c25c836307f9) (w 0x137c6ad848b0906 0x166c2b6864d0a36 0xdec19e82fe86c7 0x9ac3e083d90ece)) (q (w 0x15b4326851b1ab6 0x4dc1048c3887fb 0x1d9c3c68cdb0b7e 0x119e28d87c10f8a) (w 0x67c10481511639 0x120e02785551872 0x86c2b881411649 0x21d453580f68973))) (q (q (w 0x16a438a845308aa 0xac40989fb0012 0x9941d283c3005e 0x1fcc1bd8377175a) (w 0xa9c30e8251091a 0x21ac39b8869008a 0x1ef62a4832d068a 0x15e4262864f0909)) (q (w 0x11ac60286630aee 0x21ec437865f0216 0x1eec37c875f0fe6 0xa9c30d82650d7a) (w 0x21d414a8c28890b 0x1141bd83d9090a 0x1bc433d82c90e6e 0x21e4153861b04ca))))) (q (q (q (q (w 0x9bc435825112fe 0x1f4c55d887e8593 0x37fa242c4030802 0x11745a6464f893a) (w 0x362c57284f48cbf 0x188c32085430bfe 0x3de46ff44f592fe 0x204c60989d50ad2)) (q (w 0xbcc1b2464185f2 0x1f2e6e6887685e7 0x32344ea836b1bfd 0x12ca3e8c6990232) (w 0x37fc4d58797082a 0x1f5631287d10d32 0x320c43f83750f95 0x21ac3e888130d32))) (q (q (w 0x117c23c8883056a 0x14f6317853c86eb 0x21cc08f837509b5 0xdd634c83eb0a7a) (w 0x1d921c1c3831dd9 0x15b430d82ff0bc2 0xcf443b83831106 0x16a43ea829501d2)) (q (w 0x21fc4bf887906ea 0x1f4440986991906 0xa5615a886b0c4a 0x186c1b18955180d) (w 0x12dc0a18bf285ff 0x21bc22d82ff10d6 0x146c14a887510f6 0x21fc4bf887910ee)))) (q (q (q (w 0x4ca0a1c4231906 0x368c13587c1097e 0x21cc379859b0c9a 0x21dc28d856d0286) (w 0xa5443a897f10f2 0x1fca099cc8310fe 0x250443481438a62 0x37144398da30f82)) (q (w 0x21d44bf88790b36 0x4cc641887f052a 0x9ae23a83828267 0xd8e09984ab1105) (w 0x18847a583450705 0x2f8c300864286eb 0x320c38783751bfe 0x4cc441868d0c42))) (q (q (w 0xe0e4d2888286eb 0xe0c2fe86011b49 0x107c1c1c8830c42 0x1a34641837506fe) (w 0x236225bc1331106 0x7243608b07145a 0x1d9c4a9878d04ca 0x1d6c3ac875d0d7a)) (q (w 0xaa43e987270ec6 0x1cdc022835506e6 0xe24128887b10de 0x137c30f8487076a) (w 0x12dc6e6851910ee 0xe0c22f87f30c8e 0x21d4641887f0b36 0x21ac346800d052a)))))) (q (q (q (q (q (w 0x21cc4bf88791a32 0xdfc099888306c6 0xd64289413386ea 0x10542108737074a) (w 0x1ac476741c98682 0x3a46ff42958c76 0x220465583f707d6 0x273407984b28553)) (q (w 0x250428c811f1396 0x2c8416f87c119ce 0x193432080d3092e 0x1a6c4398a250c2a) (w 0x22042db80ad10d6 0xcbc5e640f38266 0x4ac4bc8ecf093a 0x3cc34d84150b52))) (q (q (w 0x220a197c1331102 0xb7c2c3879713da 0x16dc056886b065e 0x218c40981331102) (w 0xcbe079869b0802 0x16a4197864f12f1 0x2cf2197c0f30d36 0x1a6c079832f023e)) (q (w 0xcbe221887281e7 0x21d21b1c1331102 0x4cc44080f3065e 0xdd41af873686eb) (w 0xde4022873686eb 0xdd41e5851907da 0x19d47a7800c86eb 0x924033862910d6)))) (q (q (q (w 0xa1434188830c96 0x4cc44085b705f2 0x1e744a987a90d7a 0x21ac0338bba8707) (w 0x220422f838305be 0x21d424785b70266 0xb7c4a743cb81e6 0x441ca833e896f)) (q (w 0x15ac26284e909ce 0x18a43f9802901fe 0x220c32585e50492 0x21bc1428683178a) (w 0x16dc17c883310f6 0x185c24783ed076a 0x1e744a9879f0ece 0xdd435287a70ebe))) (q (q (w 0x4cc44080f310ea 0x29431b8cc68493 0xf2c12482df10d6 0xd4467488770d4a) (w 0x3cc43a844310e6 0x9261ba81331102 0xcbc19fc3510bb1 0x3cc43a82491026)) (q (w 0x1cda124c1331102 0xa541bac8d50146 0x1ac443b86170796 0xe56099888108be) (w 0xb7c4358c450e6d 0x123c1ba82950706 0x185c20a80f310ea 0x4cc44086b110ee))))) (q (q (q (q (w 0x1d0c3438a86852b 0x3b3c4a0862b068a 0x1cfc67387c10a32 0x1c84608886b05be) (w 0xa5477a888319ea 0x4cc4408415072a 0x21d424780d30492 0x4cc440832f01e6)) (q (w 0xc8a14ac0f310ea 0x332a1c1c3271efa 0x35ac6ff84a7135e 0x3bd43148873082a) (w 0xe564198883144a 0x21aa1e5c9410a61 0x1af439b804712da 0x3408885310f76))) (q (q (w 0x204c1ca844310e6 0x4cc4408249052a 0x3ce3f980f310ea 0x3446a85b310f1) (w 0x2204079887f013e 0x4cc440832f0266 0x307439b42498fe6 0x444124886b052b)) (q (w 0xb7c41888688493 0x123c1b1845b10d6 0x3cc3f982491026 0x21d408f82948493) (w 0x166c32f42958492 0x21fc099888110f2 0x37fc0108c46865f 0x2bbc58588d51852)))) (q (q (q (w 0xd6440982df065e 0x92443a80f31ada 0x1cdc20a829510d6 0x2c846bd8812865f) (w 0x1e74297895308be 0xd1431d88770f3e 0x1edc1b98519067a 0xdfc1c483eb06aa)) (q (w 0x220430a80f310fe 0x21cc14a886b0266 0x92443a811f065e 0x32aa1b1c737008a) (w 0x204a1c4c5190e9e 0x1e744a98b210686 0xd8c2d483890c76 0x20cc08f8737008a))) (q (q (w 0x4cc440861501e6 0xa54435824910ea 0x37fa124c32f10e6 0x11e434986a10b8a) (w 0x220451288731ad6 0xa5612488830266 0x27d42d18d8f10d1 0xb7c5ef8d9302c2)) (q (w 0x1cdc00a8c4510d6 0xe54409848f125a 0x21d420a887b10de 0x1e7c3b38617052a) (w 0x21dc352879d12a6 0x92451288730d62 0x4cc44080f310fe 0xd7c2ab8c72852b)))))))) (q (q (q (q (q (q (w 0x3cc1a88375008a 0x22041248a2510e6 0xa5439b832f8266 0x92451288730d62) (w 0x34da14ac1331102 0xcbc1a2834386a2 0x220c14a8ef50e6e 0x22041248a2510e6)) (q (w 0x13bc5a042958266 0x23541ab863309c2 0xa5428c8cab08ba 0x22041248a2510e6) (w 0x13a2079c0f30266 0xdea124c5711c5a 0xa561a28371196a 0x21d408985a9085d))) (q (q (w 0x1cdc1868876865f 0xec366800d0666 0x1ea40c182d10d7a 0x339c2b4863b10da) (w 0xcbc240849f1bfe 0x220c30a887b10de 0xc3643a81131e72 0x12344fb835b1d9d)) (q (w 0x14641a08737008a 0xcce1a2848c865f 0x21dc31584e11a89 0x17da1afc56b0ada) (w 0x1ea43ce8aa912a6 0x3b3c3524363859a 0x1974366438990ee 0x10ec0188434872b)))) (q (q (q (w 0x10be05287211bce 0x1ad20e4c6250391 0x15b432d44358c3a 0x153c2b3887f0d7a) (w 0x79439b82c9002a 0x10d438a83050616 0xd04153887b10de 0x4cc43687bd10ee)) (q (w 0xb2643987f308d6 0x21a4164810b0fe5 0x724099886d1106 0x79435b85668393) (w 0x10d438a83050616 0x1fcc43b846b0216 0x1cdc30e87bd002a 0x21ec4378869072a))) (q (q (w 0x796099886d1106 0x37fc2538a651025 0x1cdc6a380a31a52 0x21cc3178869082a) (w 0x4cc43681c903ca 0x12a46ff41c99106 0x356c4aa853083cb 0x274650827c8593)) (q (w 0x17a454a448d8226 0x187415286cf0216 0x12fe009892a893f 0x32277c6910be9) (w 0xffc3ee81070ea6 0x144c1f58c428a27 0x11e426a844b0ffe 0x23e410f852d0902))))) (q (q (q (q (w 0x124c40f81131e72 0x144e24888bb0922 0x1ffc297c2b30019 0x14fc621457191fa) (w 0x18ac47983450b06 0x18ec47c87470a4a 0x25643da8a0d1b62 0x112c47e86150ae2)) (q (w 0x15c624886390302 0x15c423c8ca50a25 0x28c46a45138902 0x160e04b87688ae3) (w 0x271a2d9c69909b1 0x47c200869b1d92 0x126424982388b8b 0x1e744a983b88473))) (q (q (w 0x13f21dcc7a50f1a 0x9741c345e185ae 0x17d642486e104fa 0x117c33182b30ffd) (w 0x23c415087fe8bef 0x233447a85350543 0x23cc2cc859311fa 0x1ffa29ac0ad0b36)) (q (w 0x16844668dcb0a22 0xa7c78945a18b46 0x1ea435e85a10c83 0x2b430a863b001a) (w 0x1686477859311fa 0xd1c21086e11a45 0x144c14282c30bea 0x342fb85a10896)))) (q (q (q (w 0x193417c8a050c56 0x1e744a9879f1282 0x185431d853510e6 0x23cc31a859311fa) (w 0xa8447780ad0b36 0x18ec05688cd11ea 0x23bc2c988fd0c2a 0xa246048d388543)) (q (w 0x143c69d85bf18de 0x1e943c6879f1282 0x1e744a989a3169a 0x193430a863b072e) (w 0xb64170846e8513 0x7c3ab43478936 0x112e04e88a101ea 0x207c2498499068d))) (q (q (w 0xe5c16184810896 0x254c1508b4d1346 0x18ec3cf879d1282 0x281446688f50c9a) (w 0x23f430a80ad05f2 0x1d5a150c8ef0b26 0x1b8413e834784ba 0x21cc29682a08897)) (q (w 0x2b437080b90f62 0xa8617c8a0511de 0x23bc15082b511f5 0x11be30c8d248543) (w 0x126e5e784350e29 0x3a62289c3eb0e51 0xe944514535890e 0x250c29845a188a6)))))) (q (q (q (w 0x3a0c27d45f588d6 0x36f22fbc4210c16 0x250417141cd839a 0x2a4a171c61d13f6) (w 0xb34128897309ca 0x190e153864d0c36 0x192e28c88eb1d9d 0xa262cd856d0511)) (q (w 0x3114474804d0159 0x28ba327c2b5082a 0x2c43a8465b8c4a 0x193c20a8c4504da) (w 0x1cd42db81ce8c9f 0x4ec19b8b0c8cbf 0x1a1e5778855082a 0x332c1ac80a30875))) (q (q (w 0x127442a86870be6 0x248224ec41515de 0xd8c5a688c110c2 0xb7c28c85990d4a) (w 0x9c412837907ae 0x22ac3c18d6d1456 0xd4448f808d121a 0x11041f584a11616)) (w 0x193c35884150a7a 0x6c7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1616859344019447902),(2,1753254225954763819422961832527388271059811970501207703556),(4,119860593524871),(5,1097756),(6,52),(9,16979533911),(11,49187399129987718660769329979488239625),(12,93393320049403090404974596),(20,42540427933790804815619321815931297954),(29,1040432129907859521),(31,1157564208629350464),(35,11363757365882650009629),(38,1097841),(41,47189744013587044282383003897085272081),(42,16980418723),(44,7674764356957819224200),(47,9335065932723589333078),(49,596755108650588332469085413512),(51,1139516820878729328),(55,309518561313305554164122075180),(56,1941645),(58,131402243891334),(59,1335399),(65,287231407963689860433635999773),(69,500914421684389411279827512961182669799440),(72,13023910279978353934374),(73,14647106643980540108804),(76,4828255632155160073100154185134072239816556584),(83,557130448407167381873001373831),(84,9150553446643297149048),(86,1013416031312355440),(88,1573027),(94,138548599554102),(95,1032478867289171909012273487901),(97,262460819745340580137078677510),(98,1491011),(99,9445872513900143747292),(102,1040449725516660871),(109,9482446177196128600118),(110,129660762420795607546511374),(112,262462633466165444101101944862),(113,14020088513050675093573),(115,123709756670111),(116,15369773275),(117,127004465758342),(119,67101286662872519467475079),(120,8560316177030487261320),(121,12953387048),(138,108203030288100962368938063),(145,616558821264896846511697567799),(146,911193993917285395915290296424),(147,1044942876897771655),(148,16711950505),(149,15369732306),(150,3969700083539074129605931792972945056082542628),(153,136902151045160),(154,940931148534693700615275003949),(157,9076811512392852275335),(161,14020282169482644201512),(162,136904567087273),(163,8412728730136951906404),(165,11544101029),(166,15302197413),(167,15302230181),(169,79171347292193),(173,250093206785087918140614320157),(176,520010609654045720836650860347833543065631),(177,127008023134391),(178,1441187618913386543),(180,36574286196931572561330238),(181,8892402629996791210129),(186,1108003719927488674),(188,819750800968704134),(189,1035927981531660455),(190,1035923583082487942),(191,1035927981732978822),(193,819747495520755752),(194,131952066830448),(195,1080990918592053431),(198,250083535267882063511752671273),(202,1387168612640792621),(203,33249260523574189116170278),(204,37783101291044110716018729),(210,37783064393032572460245033),(211,7221102354620742551817084098486313),(214,105015575683230),(215,557139516642199178836859674678),(216,123709890871459),(217,36876296250373396186456102),(218,1657456611449176144),(219,2150170653798176453410861072367660),(220,210015110283311),(221,102266259734690),(226,307041168638461097597651427356),(228,1135044006570106920),(230,1000352269719158944692040892445),(231,131956026753228),(232,633901773675207329297907171490),(234,4949492320208892375097999659401384),(238,115465624150917801633890374),(242,67405658192317795200655400),(243,881451091072486303439392251945),(244,933444573017611153723598815285),(246,128462463042699176935047215),(248,886396201694690895436865437737),(249,1117016417478754424),(250,16107708528),(251,130857387729111),(252,860288146155643045),(255,1080995317578129614),(256,67),(257,209465086214248),(259,122113314174702018944639008),(262,11363757363134139375652),(263,1860034479222349855),(266,15237519568273610039358),(267,136904097587362),(274,210014103363639),(276,277330607695589446404865884176),(279,1711473419906662507),(280,309519165960538668884914675744),(281,14094280846850437333102),(284,32040039443471537736613919),(286,12953239697),(291,11806353092075787198481),(292,7464808182514804135206361469042733),(293,136905574121687),(294,9076847541189870796937),(298,2150190453584401461496005454520324),(300,1396163716931960851),(302,11208491143),(304,169328817643556),(309,9445872510601541746907),(311,16712007863),(317,1720442135247331383),(318,104465886920854),(322,210015110283326),(324,309521583996830010657693540418),(325,123709488029855),(326,130870721258093759498174490),(328,4612231011163213062175),(329,127008023134343),(330,1044961021591355432),(336,963876435411075158),(340,74962256266687215815172136),(341,16711688304),(342,11363757335096324431901),(346,136904298733751),(347,105563787812928),(348,7181353014),(351,134705074331846),(354,14352044306644888551455),(356,37783101291041914310008861),(359,132506722082952),(369,15385147566805177827381),(370,138555176222816),(371,9334921801041160978591),(372,1139537163924217958),(374,106113543618696),(375,860288145685758111),(376,1085476375002161288),(377,569519521350397852855865434266),(378,262724574358443866989537110955257699409961),(379,864791188107345973),(381,131956429299824),(382,11363649245956488470569),(383,2535581006945672002919285763260482),(384,16711950460),(387,309519165185775417787704139793),(390,596749364814085593538470084648),(394,9482495749231247278216),(402,8892375605099149762725),(405,1153027618216845361),(406,16711983287),(407,8117490722722911428648),(408,93394131796240165501386805),(409,127558718554280),(410,13221773446),(411,13355991174),(412,14161297542),(413,1859718),(415,14430101663),(417,118211393126535),(419,117658952663126),(423,1468220762757849094),(430,8892375605649576943782),(431,8523152435518272020520),(432,609136323133350497794323972231),(433,1013430876867518566),(434,1035945575865442438),(437,140752589529248),(438,1139536064412590180),(442,127008022790184),(446,15053020595190753755202),(448,13758644358),(449,77380587593311190034694304),(450,68915855830770246811459612),(451,13892862086),(452,13872987496699478876200),(453,869299194305052831),(454,14698168454),(455,6715371509694444519473),(456,119860593524899),(458,864783495820976168),(459,933444573054567718107344601165),(462,1715935233729552437),(465,9003056068993060839629),(468,77380144830938617149128840),(470,123160269340877),(471,8154397717272777048200),(472,16107438239),(473,1121528809709158545),(475,13208337187768711651407),(476,13909408043659810168880),(478,13134969046239419998249),(479,4612208495364099522620),(482,1044949476652384391),(484,13691756685),(485,1878069770600226845),(486,106389051208812818512216095),(489,1004398385019617423),(490,37783433282871452972195881),(497,93095184136513851570487349),(499,623986464415239727803475075113),(509,20771641883031961537770422966644359228),(510,574445286318491843058616541278),(519,11363649248705133297709),(520,1387164214124494853),(521,68628656917393945017079493202494808105),(526,4612231011160595800093),(532,4612077867332318519325),(535,1035949974515802280),(538,1878069770264739893),(539,1711436585998581820),(541,122060220711062),(542,87970997739655),(543,1080990918592037060),(544,123709488226454),(549,963874786144157782),(550,1080990919061856418),(551,13208377720165559099433),(552,1052357243690878499665100554287),(557,16107888823),(558,1080990365681393769),(563,7768779423419549924059118534713445),(564,17614238568165740544017971682778382365),(567,36573843258872979106553885),(569,12953313415),(573,16107888800),(577,75261868009166645903548517),(578,792349634931492395098346684445),(581,1720442134777831503),(582,8301890617715088154664),(589,309519165370242858526209024032),(590,8302025745498273054822),(591,4612122903329531928605),(597,139104932782273),(598,123160269340830),(600,1071984270166769830),(603,1396146124611641366),(604,287236245327359959558202499117),(607,68177841971287),(612,12282224785),(614,136903963328708),(615,61149619874779626261293144548225712176),(616,123159731953760),(622,114362363994247),(629,36574286151890075977703465),(631,1139543211641413805),(632,16980582625),(634,9445854494553496395944),(635,132506520756388),(638,51509734935509093791522631834990166022),(642,108202698242201286250643479),(643,108202919607636518030991401),(644,1387177408733831221),(645,26296534901074886576562205),(646,74357793388417197140459718),(647,4612231017761222754364),(648,4612231013362907389981),(649,131956496613585),(650,279804977834402326029422370845),(663,8389107741),(664,1711436584387518493),(666,124825760307802113252712486),(667,76171514123196522756145348),(671,1085494518890488004),(684,1153045214363517088),(689,36573843258872979710517265),(690,11363649248705133223965),(691,6247244631740855199448113017634822),(692,1085491219013312672),(695,104465886683271),(696,15503908999),(697,132506654629974),(698,136903963369668),(701,1950114167680049193),(702,9335169512214403211384),(703,9298244455434923311200),(705,37782141889190203077427231),(706,1085493417432424617),(707,139104395993293),(711,76171440408285519812329668),(712,1139533865389334624),(713,139103321989303),(714,1135039063399170220),(715,1135037413527748780),(718,564555668651120852798290796597),(719,108203030288100962167283753),(720,9150589484786903531640),(724,1013431426019033128),(726,9187523501481603629142),(728,118210453299336),(729,9187491980683265974432),(730,131407076245678),(733,1008898683628609576),(738,1085491218543550600),(739,1139528366354800704),(740,136904768790711),(741,36574286196931570010677265),(743,1876131),(748,118211393142943),(749,1072091135268264128056886992937),(752,51509734935510604948797150121458548742),(753,136348435226711),(757,886439425257561279649062641747),(759,15237519568823499931710),(760,1950122414352801842),(762,37782510954689810357551133),(763,73753182891140444667224232),(764,118209782235295),(776,139102583545977),(777,1612420614974136387),(790,9076843046387410665607),(800,1387177412491960373),(801,37782806134111940899151904),(803,17181909224),(804,4169428084750654242847),(805,8486529208983797833833),(807,15101255863),(808,37783470270965980770877486),(811,77380587593332631719485585),(813,136905372737751),(815,8302016736099391078502),(818,1711436585126035516),(819,2535603289261842429467073706270749),(820,309517654655852330344134361124),(821,35062317049478167658758173),(822,257522055762161382530610438152),(823,36573843384974869593858077),(825,35062427860548648981405725),(827,3383639),(829,3383607),(830,1013429777087471778),(850,206716307046501),(851,3481897),(852,1787965337157812228),(853,75264192591709439993905317),(854,123154295890007),(855,1139547611097530583),(856,15369732311),(857,1769972931565568044),(860,37782732329121247551463465),(861,563016480854868028),(862,3547445),(863,1139538264443338957),(864,1720435537305329726),(865,1966214),(866,1008926177124515936),(867,3547421),(868,232751467765222564116929134614),(869,3547423),(870,1135012670488420392),(873,3252519),(874,4612077867332318519313),(877,1966243),(878,3547433),(879,963875881762865213),(880,12282159190),(881,1783483730447679532),(882,14942340130748496445506),(883,1819512527466643500),(884,1842030525603495980),(885,129661795582611912733114394),(886,119860929085644),(889,963862685744357416),(890,1711436585662906428),(893,14056905430107817418788),(894,11437445230550093045801),(896,3137847),(899,17614339910880350967769306588158156806),(900,15385134060406556999730),(901,287233524986002379870711488553),(902,1139543211977179296),(903,139104328851662),(904,1720437186975457367),(907,279807395833728110513388732462),(909,3547457),(910,37783433336941040001228877),(911,17181909175),(912,122060220809399),(913,633901773896676373164203933906),(914,8486529181490973843486),(915,106389641527148872808505361),(917,3318087),(918,3318105),(919,1139548160517578940),(920,332154142371945088817990507505539889905696),(921,309520072249174090526969028637),(923,11275386920),(925,1135030266232520913),(926,15301918820),(927,1720443783642275871),(928,1387177409069375541),(929,15235530967),(930,89464348029142593159110694),(931,9150611998933997396054),(932,12885999680),(934,16912531580),(936,118208372719670),(938,11806353092076122742801),(939,14362394710),(943,3514721),(944,12214911030),(947,3416421),(949,3481957),(950,3984960646211910934569),(951,1950127362490687541),(953,3449191),(954,3481959),(957,277331515939669825596911108140),(958,1724947384343765052),(959,37480832969660160073408558),(960,136903896260767),(961,15436136550),(962,33854018585804027250196524),(964,4058675545121031979039),(965,127005875388551),(966,3481969),(967,15033483360),(969,15237560107816880586802),(970,4612194981816908365884),(972,75263934175107290567073893),(973,1720435537103675423),(976,13909353997715502661680),(977,14429905059),(981,107605761626497342771732521),(982,105565398425664),(984,117659086692438),(985,36574286156377732552196128),(991,563012082741026871),(995,1080969473349263401),(999,15369633961),(1005,1139538264443240617),(1015,8264852992934283845665),(1016,4564094347063854219705289703612469),(1021,262474118076966323544475885574),(1022,13208422760010325221414),(1031,544992733543456821),(1032,136904298733737),(1037,1040453574143000726),(1038,10604298270),(1044,1153060607593316540),(1048,4612122919272450531357),(1050,1035953266741813289),(1052,13134545706772720951337),(1053,132506655137927),(1054,4612194981816908365865),(1055,15385147558008749203492),(1056,138542827675701),(1057,11437445226701668032543),(1058,51177630859696522518938014279056539652),(1061,8449617709735532109986),(1063,563016481458937918),(1064,15237519568273140015145),(1065,1117010363385913439),(1067,86871083065377),(1069,4612194981814492127285),(1070,4612122903329062166566),(1072,139103322169537),(1080,51177630859696522518938014279056826374),(1086,135254359949462),(1099,138003139313814),(1104,106115154305160),(1105,1117012568181407864),(1111,945894395627069972385255710814),(1115,9335137994714264338594),(1116,37783101291024319976538160),(1122,115465624150917801633890342),(1129,136351724003448),(1130,15503909014),(1131,943345372769193743531072987172),(1133,4612194980714644938793),(1134,76473561187221734990135458),(1135,1153060608466002139),(1137,7261830578286269596025549368918022),(1140,16644096120),(1142,8560329682331811217570),(1147,1720513058646966366),(1154,299615645498825792032900194333),(1170,125909249368228),(1172,1387144422915153961),(1174,210013029621791),(1178,11806208974138932191261),(1179,1008923977161056320),(1180,1008923976489967670),(1181,1720443783440949279),(1182,210013029818430),(1184,3416445),(1185,14056855885013754445856),(1186,139104932602025),(1188,127008022913183),(1189,14094708639879320035350),(1191,1396149973036736534),(1192,11437373172956055117855),(1193,3383679),(1195,34155954856761063452778527),(1196,14020088509750731038780),(1197,10134143006),(1200,126035128835757662777286697),(1201,176478999003198),(1203,9297884160865784561694),(1204,123705729663112),(1205,13208364209916567396422),(1206,118209782218887),(1207,279805582186631672750512930848),(1208,76473708666543750399918110),(1210,106113677393950),(1211,675614717339238430),(1212,1153054010859307228),(1213,13208765033582005379170),(1215,2040039),(1216,13577312602188096593959),(1217,15385071003414905135145),(1218,4501428928088392564768),(1220,15348127970173423058976),(1221,13208337187768711503919),(1222,7932847631706153353351),(1223,36573843421009164171026461),(1224,4464391319254735306788),(1225,17181909161),(1226,9335151512112632447172),(1227,9003074083391570215081),(1228,127008962699430),(1230,1139543212715417788),(1231,15827743316089871400992),(1232,127008023134358),(1233,210015110414430),(1235,1108009217821139103),(1236,14899929271),(1237,134155519803597),(1238,76471679385118692879810695),(1239,122060220391559),(1240,3800484180133484576809),(1241,1720443783441031223),(1242,3137857),(1243,8486529217774857560160),(1244,1878056573977665577),(1245,675614715191476252),(1246,4612194981816908087334),(1247,1720513060794449982),(1248,9298194966416557285481),(1249,1153054010859307201),(1250,711647912471830561),(1251,1153054010859290784),(1252,1387175209375014948),(1253,132506252460225),(1255,136905574121655),(1256,136905573720233),(1257,633901471333153050184327495877),(1258,1153045214363123871),(1259,72846562295392469364818062),(1260,262470492037476332793191841836),(1262,140754200461495),(1263,136905708437673),(1265,14430036130),(1266,1107986125593690175),(1267,11474383777786751598630),(1268,1121523864993710215),(1269,122060220457095),(1272,562997785868541983),(1273,17181909207),(1274,1720437186975481918),(1275,127557107761288),(1277,3416373),(1278,933438225492970886117168898080),(1279,4058707070319363227680),(1280,287221736372624968617094840352),(1282,963858837386477632),(1283,8892375584755768656008),(1284,1153045214363574432),(1285,1153060607592603709),(1286,3449209),(1287,36574286156377732686512160),(1288,299616552193046385068060434461),(1290,3383655),(1291,107599010140683813456879657),(1293,116010759012502),(1294,210013029646387),(1295,9335052421375286984858),(1296,19647332203720035019259933),(1297,4888575750733743584399049871556640),(1298,756672915240050728),(1299,860291444891771038),(1301,122060220211335),(1302,111225344864159682825822285),(1305,1153045214564819104),(1306,436884901539864605),(1307,14429642782),(1308,85838345315539250143535116),(1309,936857587298787463),(1310,1085473624411127944),(1311,2398346975799809458208),(1312,4612194980714175078429),(1313,37783433305389451108974621),(1314,37783433390979285176983588),(1315,34155880939183128199897120),(1316,11806353092076122857501),(1317,4279937392065435312160),(1319,4169428086949476229161),(1323,309520072064607569498224345126),(1324,37783396443449041405517855),(1325,1396151622304153638),(1326,1044961021792911528),(1327,16712122600),(1328,2398346975800010784800),(1329,2398324456701355622429),(1330,563003284097769503),(1331,396186151126750249011279896612),(1332,1135030259722166359),(1335,2271904730338006202848682145497134),(1336,11806208970290171740189),(1337,4501428926438655279142),(1338,96718677764131257546350633),(1340,11363716799950899028004),(1342,34156213156235533949059120),(1343,1396149973036736550),(1344,118209782030471),(1346,15302271141),(1348,1396151622304178214),(1350,4612122897831168360479),(1351,8855464076159572877366),(1352,10957829906074121445417),(1354,35061247124809994111172640),(1355,544994935452770372),(1356,633901471333153050184327495884),(1359,37782658519626953905217568),(1361,1720443783642538031),(1362,117658348167263),(1364,3547447),(1368,13614134027244725207072),(1369,89464680070542517336350758),(1370,1860038327513047062),(1371,34156213111183592139259935),(1372,11806479192865823260701),(1375,37783101291024319976538153),(1376,1121530463808659639),(1377,1396146124611698710),(1378,1121531010141839510),(1380,1927609366165815349),(1381,1396163716932083743),(1384,1085495068646211720),(1385,4612122897831369687071),(1386,11437274089915827929119),(1388,135254830145686),(1389,14020088513050473570349),(1390,864759852227338293),(1391,37783101313563761341874224),(1392,35062058781549237465686047),(1393,8302025743298779676831),(1394,9445818460808271995045),(1398,9187564042126802583720),(1399,127008694296791),(1400,13577312602189640368176),(1401,1720442135448969310),(1402,2150128559605231334346751075393563),(1403,1396163716931960863),(1404,614087781132905173920030982280),(1406,3137895),(1407,17181909238),(1408,4612077867331848757265),(1409,105565935476894),(1410,1121530462735098049),(1412,13171538285660035973180),(1413,1040455223410835663),(1415,1107994922022486151),(1416,11437445226701668032534),(1417,33551491928950896100589612),(1418,9445818463007429746864),(1419,279805581928377254618262143007),(1421,9445872513900344090685),(1423,1860038327311720486),(1424,1720443782971187231),(1425,1108005919286091926),(1430,1153060607928934560),(1431,1153027620096893087),(1434,77380144655277888233537695),(1435,9445818456959444705440),(1436,16712122537),(1437,1139516821281816738),(1438,9445818456958974943392),(1439,138553499295951),(1442,262472003526792244406432153644),(1444,77378373745326065200660625),(1445,9335174033410109513896),(1446,563016481257619518),(1449,1013430327111630998),(1450,77378373619193386508279909),(1451,1080989263015518249),(1453,9150233644884560322601),(1454,37783211921961261162004511),(1458,13208364209916567396390),(1461,1720437186371239983),(1462,1080943079768596521),(1464,88517128732700),(1465,9298239956233342033961),(1466,1085494518890414216),(1469,945860547475350514149565907006),(1472,1085494518889906311),(1473,1720443782971269151),(1474,9297978755151536250903),(1477,63472786966907651102848931733105393708),(1478,16712007895),(1481,36574286156377732552065055),(1482,100616455315519),(1487,8855464076159304409142),(1488,9298240002412830990441),(1489,1080990369707925609),(1490,8389140541),(1492,210014103412795),(1495,100616589467688),(1498,1153054010859167904),(1499,11806479192864883712017),(1504,869298093987987519),(1505,139104932995287),(1506,210013231210558),(1507,123314603042287727034376258),(1508,136905372770529),(1509,8449613206687204286623),(1510,1085494518890553540),(1511,11806425149670160670752),(1512,59847953106111429574983815),(1514,9335174031760842072232),(1515,1117018059497611305),(1516,1153060605445120093),(1517,4611978782643293782045),(1518,108202698242201285109932073),(1519,1720435537305067551),(1520,936862535100989575),(1521,16980263117),(1522,13208332683068297371689),(1523,436884902009806879),(1524,16712081591),(1527,8486529194685113376822),(1528,15237762768151247642718),(1529,68725987057716),(1530,10671546422),(1532,240188780772685948737334542358),(1533,16980582641),(1535,1711436585461653564),(1536,1108003719927292039),(1539,1711436585461653596),(1540,210014908588079),(1543,277330608654923736974124138512),(1547,140754200436905),(1550,12282232967),(1551,25636462686),(1552,210013029670971),(1553,139104932995241),(1555,8412679160296561352741),(1556,123709689569415),(1557,1387137825308483613),(1560,118207567093831),(1561,118203875909655),(1562,1720442134375030846),(1566,2271899778577775274351287710793772),(1567,1724914395572043808),(1569,981902380337037398),(1572,8892402627796626940069),(1573,4169428086951623770150),(1576,1044962121573073032),(1577,886432171444096440866301599782),(1578,1085494518219407496),(1579,1117025213370474616),(1580,549495783079452719),(1581,1134993975838253151),(1582,2941239),(1583,14942340134597927993410),(1584,8228216242957416915008),(1587,19647332235249081641074710),(1588,2292179711696774801765023678332960),(1589,127008492937366),(1592,72544109475047531231707272),(1594,1387164214124494889),(1596,139104933036225),(1598,14020088513050138124341),(1601,16712081601),(1604,62871669684270893737582728),(1607,309520072839564499570479824976),(1610,139104933036257),(1617,139104932864183),(1619,1441187618913255455),(1621,1080989266169765993),(1623,9335137974922383736992),(1624,139104933036273),(1627,14161297545),(1628,16712122597),(1630,10671497351),(1633,1121496924476006559),(1634,3800484176835083935785),(1635,135254360244374),(1636,74357424264358147099312296),(1638,134155184300228),(1642,9445818463006959730857),(1649,1396151622304153622),(1650,4612194980714980483113),(1651,563016480854884414),(1653,1121520017173348545),(1654,37782510779022485043200017),(1655,111225344837137533896237097),(1656,11806353092075787296797),(1659,68010268698575905854128144),(1660,127557309071495),(1663,1108018014988288207),(1667,77379554422519023688474774),(1668,226507516444776),(1671,228706539700328),(1676,139104932602039),(1677,1396151622304178198),(1679,1612350795918647366),(1680,1153045214430617793),(1683,196266852524068),(1685,11806353092076257116189),(1686,262472305979671133941301526556),(1687,11437445232199360487465),(1688,1945623766286172220),(1697,139104932995255),(1700,11806353092075787255839),(1702,16711868551),(1703,3800484172986658979881),(1704,11363716802699543855133),(1707,136903627686038),(1708,9335137996365948010660),(1709,1720443784716410974),(1715,15503909047),(1717,16980304077),(1719,1044962120297414791),(1724,132506252263593),(1726,8892344050210917433480),(1727,1441187618913443888),(1730,1108003718115508390),(1734,170982179242088),(1735,17614340000011127101951973209923690502),(1737,1697908740726382630),(1740,1720443784716410942),(1741,1720497661390233703),(1742,1153045212618539184),(1743,140752589545631),(1744,9335097462319832662184),(1745,1720443784515035223),(1747,127008694263967),(1750,262474118076930293647676858374),(1752,1693422187489140777),(1753,1035947774888738918),(1754,36574286156368385428193288),(1758,1819512527936544812),(1760,139103322169540),(1761,123707340349576),(1762,16711983319),(1763,123707340431519),(1765,309519165997544756919495245870),(1766,17181909221),(1769,132506252247209),(1772,15089914069593136472110),(1773,1400675013006606377),(1774,106113676853276),(1775,107598678076772488547999780),(1778,1135026966690889852),(1782,107598678058758090038738980),(1783,88521356574736),(1784,88512699531280),(1786,123705863176220),(1788,119860593524764),(1790,4280140074941199900727),(1791,981897982156013608),(1793,869299743725289634),(1794,136350113390712),(1796,792729753027379335),(1797,8892123371631763832968),(1799,1720442135448633391),(1802,14094753691269427855407),(1804,9150598490336890331256),(1806,9150598493085333971064),(1809,1085495067438268552),(1810,136905372795105),(1811,136905372737705),(1815,14093821435702678134815),(1816,108203030288100962167349295),(1820,9150233644884560715857),(1823,125732897317788767427682354),(1825,1044962118283944007),(1827,1112516666678870180),(1828,132506654990502),(1830,1107994922022486178),(1834,309520072249196622269337010231),(1838,17614319690372888063741565640496234533),(1839,140754200338601),(1841,111225344864159682556985361),(1842,124828343059143513477013598),(1846,279805582186631672750512799761),(1847,9335174024054931456054),(1848,9187491958685784604726),(1850,51177630859696522518938014278855401478),(1852,140754200477925),(1853,1387175209710575669),(1858,1153054011261837488),(1859,16644120696),(1863,8560158547195238596744),(1864,8855464099249048592480),(1869,6161955681082121052213),(1871,1153060608063275196),(1873,35062317049478168128692256),(1874,3468280653922062196768),(1875,3468280652822214918176),(1877,7748182557097831983063236356874284),(1878,1860053722622074935),(1879,100616052662408),(1880,262470492037476332793661743148),(1883,34155954856764911877791785),(1889,4279937392065435312176),(1890,1029997548557217048855180664870),(1892,121509995135112),(1893,34155954888303853835837493),(1895,1035953269896061033),(1896,8486511172590022500448),(1900,124807321936022),(1909,1396198901975277621),(1923,1139547059999326328),(1924,1139548711078707320),(1931,11807303351597028188192),(1935,1396146124611772457),(1936,756683909819277361),(1938,15975425339125202853917),(1948,139104395993248),(1951,1387164214594281513),(1953,8523265057398753345686),(1954,9150625488841890267176),(1957,16980336836),(1958,1400675013140848681),(1960,132504104542374),(1961,9335137974922383736991),(1962,1950114167545806889),(1963,9445872513900345131069),(1967,107601666449312979251273769),(1971,1085494518957596855),(1977,215421213909605466986906886161),(1984,9335137974922383736977),(1985,1441187618040913952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc4fd80471009 0x209408c8ae287af 0x253c68d82df1182 0x20943258a588233) (w 0x23456c84810946 0x22ac35883d70232 0x35ac49083f70c9e 0x26ac2f98341001a)) (q (w 0x127432f4119882a 0x46448f436386c6 0x10541b18341099a 0x4645e6843e8233) (w 0x4661b183f70682 0xd8e1ac8a3b198d 0xe021ebc077066d 0x26ac2f9836300ee))) (q (q (w 0x46420a83f70682 0x11045a9800886c7 0x2cc57c43eb86b2 0xcd46638d790cb6) (w 0x105409d83d70d86 0x1dc1b184ff0d62 0x28c1f540b38232 0x2cc2f98421066a)) (q (w 0xd8c08c841500ee 0x18ec21a879e8167 0xd3c5ee41198566 0x1a6c1208cd48277) (w 0xdcc515838686c7 0x7d446343d7883e 0x278c25083d687d7 0x11c436d81cf0a26)))) (q (q (q (w 0xf5a1fbc0b308ee 0xfdc20080b310aa 0x10541a884a11616 0x1dc1a883d68883) (w 0x100405984a10882 0x14bc331435187ee 0x193431d879f1282 0xcd430a83710a32)) (q (w 0x6c46f28df9066e 0x196c1a881f30012 0x11c423b83f70802 0x2ce059845f08f2) (w 0x1e7a0d8cf4d1511 0x1854159863b107e 0x25d42e3896686a3 0x9f40bb874c87af))) (q (q (w 0x9740be88b517ea 0x20bc45a809d04fa 0xf5e21183d70026 0x20bc47e828b1169) (w 0xa2c2e343f79216 0x2292145c5931032 0x17e2145c28b0166 0x23bc41088a7109a)) (q (w 0xf5c145c3f70516 0x22d4417890b1b8e 0xb8416e828b0026 0xa2e16181e105a2) (w 0xf5e24782df1895 0x55e0ab809504e9 0x272412982550ff5 0x1b7435e874518ea))))) (q (q (q (q (w 0x36d43d48039006e 0x4fc29586190d4a 0x9441528c66806f 0xfde30f8a4a84ab) (w 0x42c3ff444191e2 0x391a220c441093b 0x1ffa250c5ff0d56 0xb3452744cd854a)) (q (w 0x1a541f388f88a5f 0x273c452453d8d16 0x23e22c9c8730d72 0x197417c83e70a9e) (w 0xf9c2a488f087cf 0xf9e43986250b26 0x81c25d89291715 0x254c70a848b0dca))) (q (q (w 0xe84230871b0d7a 0x143c35d87a90f3a 0xf9c47d85250c76 0x187443988cd11ea) (w 0x2292103c64d054e 0x207c43981a50076 0xf9e10388f314ca 0xb4416384611b95)) (q (w 0xee40f4850f0d76 0x187410f8db10a5a 0x25fc47d83e7054e 0x21cc466820711e6) (w 0xe0c1738b34840f 0x27ec15642e78d22 0x6240078838855b 0x1bdc00c86a70ed6)))) (q (q (q (w 0x147c0ac84cd05fa 0x3c38f88a4801f 0x23cc4398c270a7a 0x4a417c88f112fe) (w 0x3662007c00d11f6 0xcac6a740198efa 0xcae30f88730e16 0x389c47c87990601)) (q (w 0x25fc479800d0656 0x229434c8a0511e2 0x22ec2d685190542 0x3e47d84b5001e) (w 0x12042e083d90b65 0x1b5c36e88510f22 0x8244b480350316 0xb7c193881f12b6))) (q (q (w 0x47c32681b30586 0x5642d685190d32 0x21cc25a82a1114a 0xc044bf88f30b36) (w 0x23ec0078bc911f2 0x6cc3ba87fc8317 0x2a242cd832b8e06 0xb340d943e7859a)) (q (w 0x44c1a3446182b2 0xb0c169827d103e 0x229437086df1172 0x148c10f859b08c2) (w 0x1a5447e88f90c9a 0x62c45d8dcd0d16 0x3c4bf88f310e6 0x1efc47e418b91f6)))))) (q (q (q (q (q (w 0x191c45288bb0d16 0x152c0a288f90b5a 0x12d4007818b1c4e 0x3e47d897f11e6) (w 0x54408683b30fb9 0x23bc128885d0e62 0x154432682cd001e 0x43600688fb0c46)) (q (w 0x188c08685ff0c89 0x1102086c8fb0aa2 0x1a7c086800d054e 0x197445d800f11de) (w 0x23c2086c8fb1326 0x23e42aa87db0246 0x23cc08688fd1846 0x43645d88fb12fe))) (q (q (w 0x43445286311671 0x3fc2fa410d91f6 0x51659c88fa8247 0x4320c5c697182d) (w 0x4321a3c8fb128a 0x23c20c5c8fb0316 0x23f40868b551cbe 0x23cc0c588f9068e)) (q (w 0xbb20c5c8fb12fe 0x34c4ad810d0f62 0x11063d880b88767 0xa5c3ee80bb19d9) (w 0x3a3c1898319047e 0x13c3ab825d0342 0xecc40f8441011a 0xd1c47e818b0c7a)))) (q (q (q (w 0x17f4086800f11de 0x51431888a50c06 0x20c400640bb91f6 0xd1c47e418b85be) (w 0x1ffc40f8aa50316 0x18c445280bb0222 0x23bc47d810d028a 0x160427a40bb801e)) (q (w 0x3437e8f4d11e2 0x2ec439897f11e6 0x29f2086c8fb0d1a 0x148c2cd83e50442) (w 0x91c58f8712828b 0x51447c810d1176 0x21cc0ac800f11de 0x23ec4bf88f30176))) (q (q (w 0x91e51a800c8317 0x1f7408d88bb0ffe 0x23bc24782df0316 0x350c452418b801e) (w 0x22ea12ec8fb0316 0x2ec439848f156e 0x23ec4bf88f30b36 0x346414bc00f11de)) (q (w 0x62c452825d11f2 0x62e47e80f911f6 0x1f742fa83e50555 0x81c45d811b0ffe) (w 0x62c07c80bb11f6 0x3c47780d3154a 0x81c006418b801a 0x23bc08888bb0176))))) (q (q (q (q (w 0x9760c5881f001e 0x25fc479815914c5 0x14641f28cee8627 0x350c4e7878d11f2) (w 0xc4c18588a50e32 0x23f4314800d054a 0x1ffc3ee821d04ba 0x207c088810f1176)) (q (w 0x25fc47980f90316 0x21cc00788ef11f6 0x1334533418b8176 0x23e414b881f013a) (w 0x21cc1968cb1184e 0x18c405d82f90316 0x32c447c425d91f6 0x2ec439825d043e))) (q (q (w 0x23bc24e88fb0c62 0x94463a425d801e 0xa5c5ea88f0852f 0xf9c37f88f913f6) (w 0x97445281591512 0x21cc47d897f11e6 0x23f212ec6290176 0x23bc12e8207840e)) (q (w 0x81a12ec0bb001e 0x23c431186451696 0x1464291851f11f2 0x23ec4bf88f304ba) (w 0x2ec439800f11de 0x56451f4207801a 0xb0c22583e284bb 0x62c4bf88f31b32)))) (q (q (q (w 0xbd4478431391f6 0x2b0432388a50a86 0x254c18988f90d2e 0x14c43dd87af0d7a) (w 0x23cc46688f50566 0x21cc00788ef12fe 0x1894006818b0176 0x3e47d82071176)) (q (w 0x212408682c30705 0x3464452868d0316 0x81c45d800f11fa 0xcac37e410d91f6) (w 0x237c06442f582b2 0x299c0fd8c2701da 0x82414c8b3b0576 0xc9c191881f12b6))) (q (q (w 0x166c17a82c305be 0x229428c810d11f2 0x23f43468d190c8e 0x25fc4798849001e) (w 0x22ec0c580bb10e6 0x1ffc00688fb040e 0x3c02387fe801f 0x3260ac8a608177)) (q (w 0x14d2086c4cd1175 0xd541c3418b82a2 0xd142e78cb706e6 0x81e587836483f7) (w 0x220449782311265 0x1ecc1c788b08463 0x3e41188619101e 0xbc42082070172))))))) (q (q (q (q (q (q (w 0x17a4330420786ca 0x203c13288b50463 0xacc45a42bb8c32 0x25c56143138fee) (w 0x20143f989bb02b2 0x1af455480bb0566 0x5645c28ac28177 0x232c44189210222)) (q (w 0xaec18980bb11fa 0x1ea435e8aa90506 0x186431d879f1282 0x105430786010172) (w 0xaee08f80b88177 0x1af414185091165 0x242423586650f76 0x202c49982b30576))) (q (q (w 0x163410380bb1192 0x3420d81d50ad6 0x1bb41b284dd005e 0x15242a2853303f6) (w 0x1f3c1bd83730a32 0x183c30083450c56 0x32dc20a84170c16 0x187464740bb8b9e)) (q (w 0x1dc42f28bdc83ab 0x22cc12884351486 0x1cca0fdc46b0566 0x2284664882d0586) (w 0xaee085849a840f 0x6a40fd82071192 0x15ac27d81370296 0x1874159846b03aa)))) (q (q (q (w 0x2424405891f125e 0x15242a288811266 0x18041a2862b14ba 0xf6465b860b0c1e) (w 0x105c2e780bb0cfa 0x2b220fdc415001e 0x20b407f8489133e 0xc6623582b31c0a)) (q (w 0x1dc42f28e310ca1 0x22cc12884351486 0xaea195c46b0566 0x81a15dc46b0566) (w 0x4dc0a5832b0352 0x23242b5834b09f6 0x14cc48f81d503f6 0x1874159846b0576))) (q (q (w 0x24cc484880b125e 0xccc2a485451102 0x180410083450c56 0xf6465b860b0c1e) (w 0x19f439d8415001e 0x7562e784170176 0x52462b83a70b29 0x18ac49289df132e)) (q (w 0x105c3058601068a 0x7560ea81498176 0x5240ea851914b9 0x29a447e4149868a) (w 0x1e943c68af083ab 0x21c42f6859e83f7 0x1af450a8c2b04ca 0x36c415987a90f3a))))) (q (q (q (q (w 0x240448388011206 0x2112103c61910ea 0x4e409e85ed0b3e 0x1ffa09cc26104ca) (w 0x1af409c82b30886 0x18ec3ce8a150f52 0x20143f988090c32 0x1e943c681b50796)) (q (w 0xf64103863b0f3e 0x118c23441398c32 0x5409c81d4836b 0xce428c85450a66) (w 0x1054100841b0666 0x105c2e780bb0cfa 0xf0c37641398292 0x15344cb8377074e))) (q (q (w 0x105c30583450c56 0x52605d85cf196e 0x1c3c1d385f70e5d 0x105c303862b0dda) (w 0x18ac2fb867883ab 0x18ec11081fa8657 0x17020fdc8f90fba 0x8842cd84871562)) (q (w 0x1fa440581090667 0x2204484892f123e 0x7ec4394347801e 0xd1c30c801305d2) (w 0x1054303832b08be 0x18ec11087a083f7 0x4c43988f90fba 0x9fc459432b8c32)))) (q (q (q (w 0x1b040a881590586 0x183c300859b0a6a 0x8842e1878712a6 0x2424497891f0fd2) (w 0x15ac195800f1102 0x14cc0ea83ef03f6 0x297428c85490a8a 0xf6420a83450272)) (q (w 0x105c2e780bb0cfa 0x2bc205dc00d0292 0x21cc47c87dd0442 0x102459f801305d2) (w 0x1e943c683d9074a 0x23f209cc6190c76 0x52647787ff0796 0x52422182071215))) (q (q (w 0xdcc1aa81d58e1e 0x18ec3cf80150272 0x2f840e741398c32 0xd1407484771852) (w 0x2ec36180450256 0x7ee1f78be081d3 0x81e1b9802b075d 0x18ec3cf81fb03a9)) (q (w 0x11400a82010272 0x14cc6b741398c32 0x1c3c229873a83ab 0xd641a1843b06e6) (w 0x4e213fc0450146 0x68209cc27f08ba 0xc420480b900fa 0xddc59f83a5005e)))))) (q (q (q (q (q (w 0x1f62a687db0f9e 0x1140ea800d0272 0x4ac36180e904fe 0x1f209cc3450176) (w 0x1b0c074827f008a 0x1f61a280bb0256 0x24cc4168aa50245 0x48e73c89091016)) (q (w 0xf2c07f84891311 0x24244058933105a 0x32f435181228657 0x10242c78cb9047a) (w 0xda41e1802f0e1e 0x1b0c074827f001a 0xe941ec8139068a 0xcaa091c0bb0256))) (q (q (w 0xc64464811b01de 0x168449984550576 0x117c3878409039e 0x24bc48483a507b2) (w 0xd1a077c8811016 0x14642a480ef07de 0x341ec812306ee 0x3c02281d508be)) (q (w 0x1b0c074827f0272 0x1f41a280bb0256 0x9d421584c481df 0x1bfc3ad83e50212) (w 0xf2c12881590fd2 0x228408888b3040e 0x24ca091c04508be 0x122440580ff0bea)))) (q (q (q (w 0x81a18cc909105a 0xc641f287e90236 0x24cc15d88c90246 0x247c40588810e1e) (w 0x15241aa8909125e 0x1f4077837b06e6 0x75413f8139001e 0x34361804501d2)) (q (w 0x1f605d812b068a 0xdec1b88045066d 0xddc0278aec81df 0x173c19b88e90676) (w 0x48e03e8545068a 0x16144c985d11c15 0x4e425086448273 0xc42e7862b01de))) (q (q (w 0x1f42a2804506ee 0x12242fa4139868a 0x24243f48109105a 0xb0c24f42079016) (w 0x81c17680f71192 0x24cc007880b1212 0xd64017802b0272 0xddc229845508ea)) (q (w 0x3409180450012 0x100409583a507b2 0x151407783ed080a 0x1f42e783450176) (w 0x1ffc51088ba8247 0x200451089768273 0x82409b81390886 0xb0c07c81a1033e))))) (q (q (q (q (w 0x3de06980f705e6 0x208445381070b05 0x15fc40087df117a 0x1c5449a413991de) (w 0x1ffc0a4810d103e 0x4e422189371272 0x138c4258f5101ee 0x114c2028401001a)) (q (w 0xe94004847508aa 0x4ac2e780ef07da 0xac018802f0176 0x1f42a2837706b2) (w 0x48c1a2804503aa 0x5242928d0e8057 0x1864221887311e6 0x15fc08c880081ef))) (q (q (w 0xd6401580f71da2 0x240ea837708ea 0xe9422f84e3008a 0x3bc1f684010256) (w 0x186403e85cf0a8a 0xd1405d800d0246 0x11fc0278da08057 0xcdc1c6833b06ee)) (q (w 0x3bc1d284010056 0x2ec095807d0a8a 0x1642015c3450b9e 0xfb41e2407d88f2) (w 0xfe467c40bb8012 0x1040fd40bb8176 0x3be152800c8083 0x21b40858183060a)))) (q (q (q (w 0x3de00988810266 0x13240068f2114e1 0x2204099886d0216 0x21b2086c0f70026) (w 0x4c4408133048e 0xac76741199026 0x4ae08b84d48247 0x47401e806100b1)) (q (w 0xfcc1bf8833070e 0x11b42328eb0807b 0x2edc18282190d76 0x21ec43686cd020e) (w 0x3cc3f983b510de 0x18ec3d4871b0026 0x2cc4398a250c2a 0x288a01ec03d0fa6))) (q (q (w 0x18621482d30412 0x3e403081131025 0x3f40304139944a 0x4e426a84a51026) (w 0xfc4079886d0d9a 0x2cc4398013144a 0xaa414a41398fe6 0x18e409c81499956)) (q (w 0x52209cc03d0a32 0x5e20a4c5190c72 0x275c409806d0076 0x274c01184c716ba) (w 0x2dd4724886d0d9a 0x3cc01583530a7e 0x21cc51286150026 0x4e422f85190166)))))))) (q (q (q (q (q (q (q (w 0x52409185ab07e2 0x1b3437a403d807a 0x3f4200806080db 0x1fcc0598873144a) (w 0x184073881280c3 0x2cc43980130d9a 0xc3209cc0f310da 0x12d409c8dff065e)) (q (w 0x184409803d0b52 0x2cc43980130d9a 0x18620080f310da 0xd7c2408d5b10f1) (w 0x18e434e850f09a6 0x1e744a985a90026 0x52430a863b072a 0x3cc01e806110fe))) (q (q (w 0xf60598873144a 0x21b401e84850fe5 0x18ec3d4871b01e6 0x289430a80610292) (w 0x16ec01ec0b310e6 0x4e625381e480c3 0x21d20a4c48f1259 0x1b20a1c03d0286)) (q (w 0x50c5f986150cba 0x1b6079803d10ea 0x21cc01583750711 0x1b43da8a0d00c2) (w 0x50e30c8d5080db 0x21b401e824710e9 0x1cda01ec7f301e6 0xf44098139135e)))) (q (q (q (w 0x1054036888317c6 0x10e201ec06110e6 0x2f8c6008139066e 0x220431784151066) (w 0x28d43f94061807a 0x2204099886d001a 0x204c0598875007a 0x2cc43a406180c2)) (q (w 0xf444080610392 0x9bc3df886a80c3 0x4cc436897f10f2 0x21da036c03d1102) (w 0x60c00c80f38a92 0x25fc43c813310da 0x123200cc03d1102 0x166c32686810586))) (q (q (w 0xf4440897f10f2 0x3ca00cc06d0032 0x643e0894117fe 0x6601e888100da) (w 0xf4440869512f1 0x3ce08984d880db 0x1a5403685a907e2 0xf4440801910fe)) (q (w 0xf44408133072a 0x6601e88810602 0x1b6165809704a9 0x220c34a830710fd) (w 0x1b44358ca30e3e 0x343e987f3054a 0x4cc43680f9023a 0xf4440806110e6))))) (q (q (q (q (w 0xc1209cc0191026 0x1f2438d82d3072a 0x220c03088731706 0xf4440813310da) (w 0x5e40808cf682f3 0x21b409c84d70d16 0x204c01e88810266 0xb4c61f41398032)) (q (w 0x75607e81799706 0x11e444187f30d9a 0x21b400c88130272 0x21cc01e88810266) (w 0x43408c401980c2 0x18c4658887f0e26 0x21cc01e88810392 0x43600c887500c2))) (q (q (w 0x38bc457809d1025 0x21fc0868a1512a6 0x18c44e78cb10a32 0x21b44bf88790c4a) (w 0x22040e488730266 0x21d403086f3007a 0x1c6c07b410d8032 0x25fc43c89f50f92)) (q (w 0x18437981c910e6 0x4340c1801910ea 0xf4440813310da 0xa941fb887681ef) (w 0x21fc658800d1696 0x42c086886b01ee 0x21d40e4813310da 0x1fcc01e88810032)))) (q (q (q (w 0xf427888808033 0x1fcc0778d2a81ef 0xb344fa87c90e36 0x4cc436897f10f2) (w 0xf444080190902 0x3de07b887510d6 0x54418585350e25 0x394087827d1e42)) (q (w 0x1cdc5d78c1d095a 0x21b43f9810b054a 0x6403088730266 0x21e401588770a36) (w 0x3dc01e888112fe 0x21d2030c00d096a 0x220407b80611946 0x2fec43f4061807a))) (q (q (w 0x18601e888100c2 0x9444d985f10f91 0x34435861d054e 0x2204099886d0e3e) (w 0x220c00c8481007a 0x152414a40f780c2 0x72443a80f70996 0x6401e888100c2)) (q (w 0x21fc1ca8794821b 0x21d407b86950266 0x220c00c84810392 0x22044bf887900c2) (w 0x43443b4019807a 0x71c2df40198032 0xf6151821b04c6 0x2daa00ec01d0185)))))) (q (q (q (q (q (w 0x6fc53c406185a2 0x1dec1e08ba881ef 0x12641be410d987a 0x6c4a741198926) (w 0x1ac019413394fe 0x179c6cd85ea80d7 0x9244ec41398b36 0x9ac0e74183945a)) (q (w 0x11e40158d211e72 0x18a4349811f165a 0x228c4bf8db2837f 0x7260898f38838f) (w 0xf2403886590cf1 0x21c03f83ff1c32 0x1b607e806c80e3 0x1fe38985df1d59))) (q (q (w 0x7a20f2c0031a3d 0xacc33141fb859a 0x1c54524420788be 0x103c006421b93f6) (w 0x1a1400d81ef1b5a 0x2ad44fd8c21143a 0x1c54295851d12a6 0xc145078ea70e26)) (q (w 0x22ec16688f50532 0x6e4788617037e 0x310c54b8cff05d1 0x15ac2fe8659067a) (w 0x267474f86751052 0x25e407c84810036 0x11e447889c70b0e 0xac452868f0c52)))) (q (q (q (w 0x1ffc1528ca68037 0x91e089881f01f2 0x956174851d0d49 0x3ce438a82470019) (w 0x34240866a848f 0xb4c07e807d12f2 0x1a3c25a8d9f103e 0x1ffc01588f10c2e)) (q (w 0x23b400d407d801e 0x174c2b584ed026e 0x1a1419e85e50b32 0x254c1748dd30d06) (w 0x1c4c28c851d0e8e 0x18e44248ca71726 0x3c01588f10c2e 0x120407c82470ece))) (q (q (w 0xb4c200868f09a6 0x3bc3868113103e 0x6e03e87ff00be 0x1ca02fc1a30031) (w 0xcc1b08517040a 0x1fb414887f680e7 0x1de03b885480fb 0x3ae07585730d85)) (q (w 0x10f2077c0a311d1 0xfd445141a38236 0x91e1158e08840b 0x245213fc02b11fd) (w 0x125c3ca42918056 0x10e0218018852b 0x148c6ad8afd0a0d 0x123c2fa42a98b36))))) (q (q (q (q (w 0x27c12685b08577 0x255c45a424d8c5e 0x316c59c801908b6 0x1a5c498824d105e) (w 0xb9420a89f3171a 0x3431784ab1242 0xa641c542f392fe 0x1c2c41782c30412)) (q (w 0x644ab8eb71a9e 0xc1e28d800d0c3e 0x20bc186c1110761 0x13c078815107ae) (w 0x245c24383070aaa 0x3c34b89310056 0xb944bf89210c72 0x2fc413e431985e6))) (q (q (w 0x5142e082c30f0e 0x8f43f58b7307ca 0x6405e89310b36 0x146c18c88b513a2) (w 0x1a5c498802b122e 0x1894243897f1242 0xb9431c82f3001e 0xaac1838916817b)) (q (w 0x25fc490802b1326 0xb9431c800f090e 0xbcc05e871f116a 0x1f5c1ec8332817b) (w 0x1141aa804106e6 0xc1e4bf88ab0ec2 0x1d8407f8473102d 0x229c3fb841f060e)))) (q (q (q (w 0x146438f8301001e 0x264c00c82ab0c8e 0x117c1358be3039e 0x1804641802b0e46) (w 0x18a43468c790bfa 0xc1e05e82f30c72 0x215c1ec80910989 0xd540208aa506e6)) (q (w 0x1464361804508e6 0x2f8c0e782ab0c8e 0xac391845f04d6 0x31e42fe86011906) (w 0xc1c0ac82f30c52 0x2f434689930032 0x320c0158723083e 0x18a463c85fd0c02))) (q (q (w 0x1de2020c0bd0d1a 0x23fc048c44f0af6 0xac180800d0082 0x1a344c980190556) (w 0x3b22020c307017a 0x12c1f78059079e 0x1d8c39387e30236 0x243440284870af6)) (q (w 0x117c18380411202 0x9ac3918019039e 0xac4c98be30556 0x31e42fe86011906) (w 0x18a44bf800d0602 0x1a3431c82f3001e 0x17841334041817a 0x279c378834d04b2))))))) (q (q (q (q (q (q (w 0x80424385350552 0x19340d982510c3a 0x64291859b02b2 0xa644ba8bc0817b) (w 0x63c24384971b32 0x120c1fe8467137a 0x3c2cd80410c3a 0x3c40a88639171a)) (q (w 0x34015804f0aaa 0x25042988802831f 0x6ce47f8da30f82 0x166c020800d031e) (w 0x2e3400788110056 0x6ca0c7c6390aaa 0x2e34007818f0ada 0x3401585551022))) (q (q (w 0x63e2cd80410c72 0x25fc582842f114d 0x15bc3c741b38c4a 0x9ae45388211d5e) (w 0x11c40e78bf51a0d 0xad46758a33102e 0x125c4ba826b0d32 0xb0c24081b3001e)) (q (w 0x10431c8d991ab6 0x39c20d9c18f0b6e 0x285c17c827f056a 0x1f040c780190ece) (w 0x6ce00680410366 0x10545c6824d1041 0x14220e7c625160a 0x10c46ad426b93f6)))) (q (q (q (w 0x1dc43e082750a0e 0x564291859b0dfe 0xc8c14c826b0553 0x73c007827f0d32) (w 0xbd416182df12ea 0x18e40d982510332 0x148c2cd8041001a 0x2b7a0d9c18f0032)) (q (w 0x148c24380bd0ab6 0x9343f641cf8032 0x8240e7800f171a 0x18e41358299063e) (w 0x148c2cd82f50586 0x2b4c4a085311bba 0x1040c7801902b2 0x2f20e7c00d0366))) (q (q (w 0x1054384800f0abe 0x187431c81cf0816 0x6cc0c780410c9a 0x355a05ec00d04a2) (w 0x141c007808d0692 0x1bfc3b882a904ea 0x341288159017a 0x148c2cd80410c72)) (q (w 0x205a05ec18f0032 0x73e240848f085e 0x116c154c02b1151 0x2e3412681cf107a) (w 0x16dc020897f082a 0x2f40d9818f0032 0x73e0158802817b 0x1f0441e89410a62))))) (q (q (q (q (w 0x2f40078da3090e 0x166c0c780190366 0x2f60208639001a 0x120424389a9001d) (w 0xacc46b8530831f 0x642b6813f100a 0x24040158555121a 0x25fc13782b50a32)) (q (w 0x2f4020800d0c3a 0x25fc18688248367 0x4a446d801885e7 0x254c49d82f28253) (w 0x341598bff0f5e 0x6cc45580410b6e 0x25fc05e802b121a 0x6ce4bf80bd100a))) (q (q (w 0x125c4808b05001d 0x189431c897f091e 0x10541268b8c85e7 0x4a44808487001e) (w 0x201415982f3104a 0x34015890d0366 0x2f4020863912fe 0x11ac33240418556)) (q (w 0x28c43e40bd8566 0x1dfa0d9c0770ea2 0xe7c2f4803715e6 0x20e44c18c751856) (w 0x7840a782470032 0x1d9c00682010352 0x11d420f80ba806f 0xbec05dc8dd0aa6)))) (q (q (q (w 0x26340a8817b118a 0x24b445a803707a6 0x250450a89530a62 0x1ea43cf879d0d7a) (w 0x1fdc45584230572 0x10ec0158bef0552 0x1f5c006848f13c6 0x229c2d888170346)) (q (w 0x10445980b9023e 0x5ee03b87510146 0x6a60d4814f048d 0xac5f7817b0c75) (w 0x6cc31b88b30c32 0x1d420bdc041001a 0x21f20d9c7610f46 0xa4c0bd81e18be6))) (q (q (w 0x5ee0d980070146 0x786051800703c1 0x91e338831b0cf1 0x220cfc19f0031) (w 0xf4a126c47d08ea 0x13f401980190352 0x252c6c9808f02a2 0x54006820105be)) (q (w 0x254c3d48aa90902 0x2fc41f542f38f3a 0x641e980bb131a 0x1f3441181f1006e) (w 0x272460f82f3104a 0x1e7435e8a1512a6 0xabc14e87a90f3e 0x16c417c880f0c76)))))) (q (q (q (q (q (w 0x3430c802b0346 0x1c4f1843b0902 0x6201bc65d0146 0x13ac0a88809147a) (w 0xb7c31d8d9302d2 0x3430c88051bba 0xbee35e89c885eb 0x1ea4417892b05e6)) (q (w 0x203c31d82b3053a 0x68c2d882f5006e 0x120400686190056 0x2e400389e30876) (w 0xb7c74d40378146 0x1c945d180f1140e 0x3401b85190246 0xf5a01bc02b0b62))) (q (q (w 0xf4c497898d02a2 0x24540d181a90176 0xb7c41889330056 0x47c48485b1105a) (w 0x1204006880b0172 0x28c00389e30876 0x331400c40bb8082 0x20b448a82df0176)) (q (w 0x7840158037123e 0x16c4020800d0526 0x1dfc3a2403782f6 0x1bdc16a82db0d4e) (w 0x31d44c8865d073e 0x944210847f1362 0x5643b6813f0a3a 0x2ec25782be8177)))) (q (q (q (w 0xe341bb85530032 0xcd41c383370702 0x207407580770f06 0xdc39e804d0d86) (w 0x108c006802b0166 0x108c07540bb8b62 0xcd419b82f081d7 0x266448040f18d86)) (q (w 0x48e48385211d22 0x32dc67f89f70d89 0x14e4426860b08ae 0x137c5f2813a8347) (w 0x12a425386c48277 0xb1c10986e88353 0x3e0c6ec83050616 0x25c06e870483c3))) (q (q (w 0x77a06ec48912a2 0x3c2433a41df8476 0xa2c70742139e0e 0x5e00b8db48477) (w 0xa2e08581050fd9 0x2bfa15fc9c50fdd 0x4c3ff42d58d2a 0xbc64e8801885b7)) (q (w 0x3c2179c0131149 0x1e7c35240f1809e 0x1d441288c7513f6 0x1cf429580130eae) (w 0x189c4ca42f58032 0xc362e78334860f 0x1d843d4857b0019 0x23a429580ad0d4a))))) (q (q (q (q (w 0x165c1b182ab0032 0x1b0c0df830d0e7a 0xd0419a81ab009a 0x1da026c3350162) (w 0x6ae19a86c30ae6 0xcd405880410bc5 0x1360d5804d0f1e 0x6ae361853900ed)) (q (w 0x18441ae8f4b0721 0x1b0c03b804111d2 0x1842186c131009a 0xc34474847d199a) (w 0x13431481ab0082 0xbd20d5c0b10e9a 0x23a43a681ab01e2 0x1b0c183800d0082))) (q (q (w 0x3c63a6804d0676 0x13419d83070d85 0x187c10d826485eb 0x94415282f50e7a) (w 0x37043c787510016 0x1d243a681ab009a 0x5640d8421b81e2 0x6457687610e7a)) (q (w 0x71c3448c230e3e 0x86c3ab80131146 0xe1c026833b0d86 0x1d340d58381071a) (w 0x3c600680f10e92 0x144a0d5c5530031 0x128c0d441b18802 0x71e4bf8e6e8353)))) (q (q (q (w 0x45202ac055116d 0x158411741158a36 0x83630e820c8437 0x1132117c5230b3d) (w 0x156c3bd42f58db6 0xc364bf8f44860f 0x29ba053c117014d 0x187c25c41178aba)) (q (w 0xc6e07e846e8633 0x1c2a171c2a705c5 0x193470a43238a3e 0xa634880288657) (w 0x3c2000c13d0001 0x154400c413d8fe2 0x8d611a8018865f 0x6211bc2370031))) (q (q (w 0x8fc00c422b8456 0x9061208018847f 0x62199c54b0031 0x151c00c43358aaa) (w 0xd0e29d80188677 0x621a2c5410031 0x8b400c42438486 0x1260248018845b)) (q (w 0x62027c04f0031 0x5c400c416782ce 0x5be0b7801882e3 0x620c8c1910031) (w 0x5b400c41938326 0x6760ce801882db 0x620cdc19b0031 0x6040be40198342))))))))) (q (q (q (q (q (q (q (q (w 0x52e0c0814a82fb 0x155a0a6c1810299 0x75c0a541818302 0x620d0c4f909e6) (w 0x188c12541d78482 0xd1e01588be8497 0xd3644f816d0e91 0xd4e02781ab06ed)) (q (w 0x4c403b83430339 0x64c1bb4131825e 0x13409783370322 0x6467128536825f) (w 0x2c605882410261 0x1b0c058833706a5 0x3d543d440b1809a 0x1854015873d0c76))) (q (q (w 0x6cc12880b101e2 0xac39e41318eae 0x26e43cf41938a56 0xa9c015863b0e7a) (w 0x64c09841b38e92 0x18540d941318162 0x6ce058819301e2 0x2c4e3845f06a1)) (q (w 0x1b0c078811f0d36 0x1cf409f81b30326 0x4c435680b10056 0xcbc712400b801a) (w 0x1340c886c28263 0xe0419c80f10cba 0x23a44bf8077071a 0xb5429b41918016)))) (q (q (q (w 0x13419187610c62 0xe0419c87830cba 0x186c4bf8077071a 0x1b0c0c885430e7a) (w 0x2c400680f1054e 0x2c47480410e92 0x136027819e8017 0x361203bc40118a1)) (q (w 0x2f0c45d40b18c6e 0x6461f582ab1196 0x64e4bf80411181 0x6ce11b822d0375) (w 0xde2116c3db0799 0x21216ac04f0356 0x372a00fc089003e 0x284005408988ca))) (q (q (w 0x2a19bc0b90143 0xcda19cc3370ade 0x15b44c14351809e 0x17944bd843a86a7) (w 0x5a4340808d0902 0x1ea455482df129e 0x18ec3ce8953142a 0xda0b4c59b0c32)) (q (w 0x12405c435d8086 0x24040b880ea86bf 0x14b42908123009e 0x18b400541238b6e) (w 0x14cc27081ff078e 0x229a0fbc63303ee 0x363404680a5096e 0x241c09188d50c32))))) (q (q (q (q (w 0x26840d1881a83ff 0x18cc1ab81ff09a2 0x134466341a3909a 0xc6c01b88bc83ff) (w 0x18040d189b71002 0x4ea0ffc04503fe 0x2854005872b002a 0xb74333879d0dce)) (q (w 0x339c326863b05ae 0x23bc4818637114e 0x4ee26f890b0c2e 0x4ec66380210015) (w 0xdcc1b888010356 0x117c22986c5074a 0x23fc47784150842 0x2a010c4810056))) (q (q (w 0x26e4687409b8136 0x4ee2958617054e 0x92a1b0c9eb02f9 0x5b4026424b8666) (w 0x203c13088a7026e 0x5c425843338f1e 0xd04010436386b6 0x254c09c87928043)) (q (w 0x31d41a24139942a 0x23fc4d0860b0a1a 0x20840fb85d9013e 0x9440d183570c66) (w 0x48c31d87a90d7a 0x2424483800d0c32 0x25da1a0c8bd0082 0x27c2098369809e)))) (q (q (q (w 0x24042cd81691042 0x18ec3ce8a150682 0x241c091800d0c32 0xd0645e80411212) (w 0x8cc240815118a5 0x166c50a8953115e 0x68c4808d090467 0x229c052847b12ea)) (q (w 0x186448381230682 0x22f40208909001a 0x105454080368247 0x68e20a835c806f) (w 0xcfc0d48d6b0041 0x26dc48085f31042 0xac46a8cc703fe 0x242400681230846))) (q (q (w 0xd6421d88bd0082 0x17a010c00b0146 0xc940a541238482 0x1143c7414b89ee) (w 0x2084239878e8353 0x1644485800d13e2 0x104484802111de 0x5bc0eb41ff917a)) (q (w 0x14642958e91136e 0x8d40a7432591fe 0x5bc11ac019033e 0x5b43c74341868a) (w 0xa2448381ab03ae 0x240c46883411202 0xc9447f85911216 0xac0d481ff114e)))))) (q (q (q (q (q (w 0x22f402089090042 0x26e415988008513 0xc94144863b0f3e 0x23fc0d481ff114e) (w 0x842c8802b1216 0x3402089090c32 0x6ac1994021917a 0x1ea42b686bd120e)) (q (w 0xa9c30b863b0a1e 0x84009890b0276 0x5e412182be8353 0xec0b788210032) (w 0x6a428c8e91136e 0x4c48582a70276 0x286a0d4c02111fe 0x26dc0b1c16302de))) (q (q (w 0x7fe05288ff0a56 0x6ca0b1c0a502c5 0x2c6058801904b6 0x3934400824f0285) (w 0x18ec3d486bd198e 0x23bc31b80a503fe 0x185c010884d0352 0x6a6015800d11fe)) (q (w 0x388a0a1c1431001 0x6ce42686c513c6 0x254c4fa8c310bdd 0x106426889a083ff) (w 0x26dc62a83f90366 0x6ce01585191d22 0x1a943d486bd0285 0x8401588ff0366)))) (q (q (q (w 0x340d488a704a2 0x15dc07184e68287 0x17b412b81ef168a 0x25046718277026a) (w 0x10ac38d8aa90ece 0x339c5a687a90f3e 0x193430b82cd0d4a 0x6ce198874081c7)) (q (w 0x242c071851d001a 0x23fc0a188ef0b22 0x6a445382cd0056 0x38e010890311a2) (w 0x1f24590809b1041 0x24245c688ee8287 0x3e455c8b708353 0x6a459081430172))) (q (q (w 0x19ec55487130f92 0x50e01082cd01c6 0x2e407c86430019 0x191c344890b0042) (w 0x240428d89070a32 0x6a6071890912fe 0x174416a802f0015 0x23413b81510032)) (q (w 0x8416681430352 0x147c32386891216 0x240428d89070a32 0x50e071890912fe) (w 0x24240a1826f114d 0x1bfa0a1c51901c6 0x50c13f41a984d6 0x20040e683088287))))) (q (q (q (q (w 0x111c38980f90e5a 0x108c052823308f6 0x87c4bf89011206 0x7364848021120e) (w 0x240c6de83190019 0xcda12bc59b0042 0x854389830901f2 0x23bc224872d04ae)) (q (w 0x23fc29788a7039a 0x84483821f0056 0x38c484897f1202 0x24244858bfb0286) (w 0xcbc32341cd81c6 0x3b2c00642578d12 0x18bc477802b11fe 0xcd44e78645114e))) (q (q (w 0x18840e68257120e 0x25fc48080211216 0x191a0e6c0e31212 0x9fe34f8277866a) (w 0x8417c865d0b6e 0x38c31289088513 0xc26135800c857f 0xc0c0a882090031)) (q (w 0x2e9418487151d8a 0x229c31782cd11de 0xcbc01089cf0c8a 0x137c0a18289120e) (w 0x38c484897f1202 0x38fa15fc2bf039a 0x2e94006826b04a2 0x172447788a7059a)))) (q (q (q (w 0x8415f88ff0496 0x7341448907065e 0x2422125c0e31212 0x2772135c0e304de) (w 0xa262a186230d3e 0x23fc672854f120d 0x8417c826b0512 0x73432e80e31212)) (q (w 0x432135c00d0496 0x1c4c63e81350742 0x19ec3dd87c912b2 0xc8c2ed8a7314ae) (w 0xa9c30e82510dfa 0x11842d3859b001a 0x9ac45382cd02b2 0x50c0e6864d0496))) (q (q (w 0x2404010890311a2 0x86071890912fe 0x5f2071c78f008a 0x13c010410d83fa) (w 0x50e31282f08043 0x5f602f817f033d 0x9f414181f90031 0x5bc1a1801882ff)) (q (w 0x7e62958744839b 0x27220fec137033d 0xcd452f40118022 0x5fe0bf819e8497) (w 0x9ae291815907cd 0x25ac4d1898b036d 0x193426f8b130d02 0x15e40a084e8836f))))))) (q (q (q (q (q (q (w 0xac42bc8b090c3a 0x5b40eb42898c3a 0x53a021c0430356 0xac4e041d383a6) (w 0xc8408881ac857f 0x2ea15ec2bd0652 0xca205dc415009e 0x2400542f1823e)) (q (w 0x22d4421882e8013 0x2ed400443099242 0xc9608f83508643 0xc8659e8a090641) (w 0xca64ea84a50011 0xc940ce8a271b39 0xca41a1824105e2 0x67608f89c3176a))) (q (q (w 0x136426b84710361 0xca41e884b28667 0x15a426c85591532 0xdc60838a0e86bb) (w 0xb8a1bac2231cc5 0x5f2183c641060e 0x1712018c19f0062 0x6ac027811f0752)) (q (w 0x4cc0e0870682fb 0xb2c6a481e3060a 0x1afa0cfcad5020a 0x1ea20e0c4e10a66) (w 0x78e30c863b05f6 0x2842165c2a70bb5 0x18644158809054a 0x39ec14c872e85f7)))) (q (q (q (w 0x18a423e84210756 0x5d620a8174860b 0x66a003c0070015 0x3fc3fc419b829e) (w 0x13c1674105820a 0xa9c56e437b8356 0x1fe407f881886fb 0x444173428b8516)) (q (w 0x9ec15c42e7800e 0x276213dc5610aba 0x99a1bfcb130f36 0x3c5a0e2c265038a) (w 0x221c0c71b0d7a 0x175430285af0746 0x278c05443838bba 0x202c51a882d1ad6))) (q (q (w 0x146c1484389800e 0xa4c005438b923e 0x1fc5254293882a 0x92a03fc2a51492) (w 0xe261c4824b8c5e 0x24cc1c6c46b1015 0x96c14043898712 0x6ee00382ef0376)) (q (w 0x20e212dc24b0711 0x2f2a177c13f1a4e 0x29943f683898952 0xcf440282ef1006) (w 0x25fc15382170aea 0x117c235880b000e 0x324459421784b6 0x28d441683890e42))))) (q (q (q (q (w 0xbbc48a810b082a 0x247c40582a5067a 0x18a420a84210526 0x85c499825b08be) (w 0x85e6a6800a8193 0xac48b40c98192 0xbbe05980e284b7 0x3bac0ff40c98192)) (q (w 0xd7a0ffc2cd0cf6 0x16041c1435f823a 0x282c1914383818e 0x6da1c4c61f0eda) (w 0xe0a1c7ca1512a6 0x904063833b0cb2 0x31e003803f11ba 0x960b6802503ad))) (q (q (w 0x2a0ebc8db1229 0x2a1400c41a38346 0x68e0d188c88707 0x26c414843918192) (w 0x247c01b88b304a2 0x1084149833d0016 0x232422f8629082a 0xe341c889330192)) (q (w 0x1a6c19040c99212 0x85c05980c88643 0x160458a8f068193 0xfc12080c70676) (w 0x303a063c62905f2 0x122c060839b00a6 0x254c17080cf01a2 0x1ebc2fa88310d8e)))) (q (q (q (w 0x14c4326848f0f76 0x5b414140538566 0xa7c15886e28183 0x3465918008819f) (w 0x2cea10bc0071669 0x1c5a44391800e 0x74600381d0872b 0x32ba1cdc0071c05)) (q (w 0x1c46e439f800e 0xe960038f528747 0x3d0a1d3c0071f01 0x1c03143a9800e) (w 0xe1e003838680c7 0xa21d5c0070bf1 0x1c4f14029800e 0x2c600380b0875f))) (q (q (w 0x5aa003c00702e9 0x76c00f808500ea 0xc9c175839b03b2 0x1a6c2038121072a) (w 0x1d607f82ba803f 0x170445982330f0d 0x8f43f482211a9e 0x247c11e8e390b36)) (q (w 0x24545eb80ef1342 0x68c49784150056 0x2a042c9091192 0x1c4c52440ef88e6) (w 0x24bc1c582a503fe 0x1e1c1ba4121923e 0x20b20b5c59b0466 0x4844598a350756)))))) (q (q (q (q (q (w 0x48648480851016 0x27dc51a80a91059 0x2a61ab804f068a 0x22ca0bac5150521) (w 0x48405481751ace 0x24bc4058909010a 0x279450e40858166 0x47c19040a9849e)) (q (w 0x4dc3a18d588243 0x42c03f82610902 0xa94524871513f6 0x27ec2b389150676) (w 0x28fc38a815f02ba 0x21447389271492 0x202c0858251054a 0x5d60858bda82bf))) (q (q (w 0x5d4499825d02bd 0x202c0858251054a 0x1e31b800682bf 0x3c1c16f833f1059) (w 0x24547a683890dfa 0x21434888b30056 0x5d60d1891f1192 0xacc30e83230521)) (q (w 0x202c45981751266 0x23a20bac1a3123e 0x5d64648175006e 0x16d42c582370bad) (w 0x13c05881670376 0x18dc19f809f0356 0x1d2c38a81e08163 0x2454222893312c2)))) (q (q (q (w 0x324211802b0afa 0x2f9c416810b124e 0x52a0b3c80b054a 0x59c058414b8a8a) (w 0x18dc5918c571146 0x27c19f815f1166 0x247c0428be7105a 0x24240ba880b054a)) (q (w 0x2142b888e8810b 0x23c35440858166 0x123c5fc4095812a 0x1d9c3e481608163) (w 0x57e13986ff1552 0x34c2058c2df0161 0x187416682a70596 0x301c09c87ae82cf))) (q (q (w 0x4e6326851b09be 0xae406282ff1151 0x68e34c827682eb 0x245c4548d19117d) (w 0x76605988a68377 0x241a0edc0b31179 0x97c37d41e18166 0x4e460381290ada)) (q (w 0xfac0c988bf0a36 0x2441f541398c5e 0x1f643e38e628123 0x19543e2837e83ff) (w 0x347c0f287750ca6 0x13141ec83730692 0x132440c848f045a 0x28b419e81ff0096))))) (q (q (q (q (w 0x1d943c388390492 0x328c45e82330eb2 0x166c29188c30402 0x29426f861f07d6) (w 0x24444f847b01f2 0x92c0c98dc5117e 0xbfc45e40918082 0x187c04888cb0272)) (q (w 0x8042118dc5117e 0x104461819307d6 0x240404188048123 0x4fc12880b3059a) (w 0x25fc048824b0c3e 0x209451a88048273 0x4e445581c70756 0x24744868ce51242))) (q (q (w 0x4e6125809112fe 0x108c0ba8d6b1169 0x8cc389417584d6 0x148c10f81c78616) (w 0x27c0b58dee83cb 0x7fc15281c683ff 0x240ba847b01f2 0x87c04f833f0f02)) (q (w 0x24412581390a46 0x71e324881682eb 0x294324816b1be1 0x11ec07c81e5054a) (w 0x87c0ba81c7014a 0x92c09c826b0a46 0x9ac0ec416b8122 0x5ac12580910272)))) (q (q (q (w 0x5d606480850056 0xa941728c951001 0x11ec07c81e5054e 0x18bc0b58175014a) (w 0xac09c80910496 0x202209cc0c9010a 0x4fc12882cd0106 0x3941b040838c3e)) (q (w 0x93c14082831986 0x13245b6880902b6 0x11ec052862f12fe 0x20ac51a880882b7) (w 0x24404188b102b6 0x4e448981e10496 0x20e01580c9010a 0x27ec2a18297117d))) (q (q (w 0x9c446586ff0d5e 0x9440ac82df151a 0x2482048c97f1182 0x317c4cf4139834a) (w 0x1b9c03c807b0eee 0xa7c114818903e2 0x147c1918d4f1522 0xe4c0a588bf027e)) (q (w 0x206419f87810012 0x2440ac8c5907aa 0x2304125820104a2 0x193430e88c312fe) (w 0x108c2db81910082 0x2b14086828280f3 0x2944e789e90bf6 0x1ee2a7862f12fe)))))))) (q (q (q (q (q (w 0x1ec0208079113d 0x33c440640798496 0x564544867b0e26 0x2f0c4bf81671242) (w 0x22a2048c24b00f2 0x1af4004814b1e7e 0x205c3dd833f0f02 0x299430e82a70cc6)) (q (w 0x1e404888b50c9a 0x2f0c4bf824b00f6 0x24602081da80f3 0x2445e1816705c9) (w 0x1ec0ec824b00f2 0x21404180790496 0x387409540798192 0x1004015835c80f7))) (q (q (w 0xd5403540838d36 0x21670282ec80d7 0x36408a8af51015 0x1b2c3b98a2d0492) (w 0x1f0c0ae87650f0e 0x166c62582150f92 0x247c1c584df13ea 0x24616f892711ce)) (q (w 0x1a140a88e430865 0x19dc4a98279127a 0xc5c0e840c98cf6 0x4ba06cc31d0456) (w 0x364186801902e2 0x202c3f4872708be 0x121c02786290236 0x1e447d88c91266)))) (q (q (q (w 0x7f413440d9868a 0x32437888e902e2 0xac48a861f068a 0xb7c12888fb090e) (w 0x1e40278085105a 0x37f4045410d9192 0x24421284c30206 0x5743b9878d1a3e)) (q (w 0x166c62587c30f8a 0x247c1c584df13ea 0x24bc49382df021a 0x121c01589150c3e) (w 0x13c042882d11f6 0x22ba045c8c900f2 0x43650a895311a6 0x182478480c1070d))) (q (q (w 0x15ac12388d30bfa 0xf9439385bd08be 0x1d6408d880b0fd2 0x166c08680c18f0e) (w 0x13c4598337090e 0x22cc1a0891f0716 0x2324027808b021b 0xac49788fb0c52)) (q (w 0x133a045c0791266 0x3c241f282210722 0xcc03587e900d2 0x3814474835b17a2) (w 0xce01589150a52 0x1fa4032c06500b1 0x11f4262872707b2 0x444019845f1e0e))))) (q (q (q (q (w 0x2d6c33640699016 0x245429480350096 0x1fa41f78064806b 0x1a4783847d0212) (w 0x20b4088880b0066 0x54401a848705be 0x2c441398275123e 0x1be433d878d0ebe)) (q (w 0x94417e86f10dee 0x24bc47d86291192 0x1e4499802b122a 0x62c13e40338116) (w 0x5142e082c30f0e 0x234c3f483e50442 0x14a447d83370236 0x166c0c7802b122a))) (q (q (w 0x1143614065923e 0x1e4497806500d3 0x5dc306807280cb 0x234c474878b06b6) (w 0xcdc08d80738c6a 0x1a603280691142 0x232404580331166 0x22e15e814e8067)) (q (w 0x22c0e68ae5029d 0xfc02781ab00be 0x31e46480c70482 0x254c4a582e71059) (w 0x245417e86f10cf6 0xfb45f0412b8056 0x26b433a8213083e 0x254c46988f70016)))) (q (w 0xd54109412f873e 0xdcc469800b135a 0x20e419e8f4b18ae 0xac48a812f0eca) (w 0xe7c05b891f073e 0x25f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,1616859344019447902),(2,1753254225954763819422961832527388271059811970501207703556),(3,1761463),(4,14631420108),(5,134),(6,52),(7,14362280022),(8,11363739322896838205445),(9,16979533911),(11,402943174017695031965765768622239402762276),(12,1044931881714384936),(13,9335137992516649533505),(14,262464748901864310168371920935),(15,8892344059559316684945),(16,15033172008),(18,72846340817354050008834088),(20,626473226745224938659165888705),(21,229),(24,70126183936238790938525736),(25,5030631830405599311186416860831766),(26,5030602123773665447862758778773545),(27,118210453495943),(29,1040432129907859521),(30,61150735075500300195430143892107182125),(31,1157564208629350464),(32,2040001),(33,1085473625350397992),(35,11363757365882650009629),(36,9731907624),(38,127554490236968),(39,1122344),(41,170159794802600683508923434120800542908445),(42,1139543212245393596),(44,7674764356957819224200),(47,1044931881580167208),(48,1720437186371264559),(49,72846082598947121181892744),(50,5030631862444827142949208347549737),(51,1139516820878729328),(52,614090802155992931261351370793),(53,7637699731475139723399),(54,3210026233041367851037),(55,309518561313305554164122075180),(56,344406966341324140223095178680866914238584),(57,74961924036114665536815224),(58,4612122911575264976925),(59,8892375605650248097928),(60,14429388853),(61,614086269680406192556596142200),(62,55011954526609400522326044),(63,29319919406304830788206621),(65,76171219011323988981325984),(66,1116998821131387000),(68,2535581007851997329148947311476765),(69,77380587534764394342121637),(72,22655840127681638473970113677774568241453148135446),(73,14647106643980540108804),(74,14647012062339440762884),(76,4828255632155160073100154185134072239816556584),(77,1302679),(80,1499287),(83,68009087940328049477820551),(84,14094420458437811617843),(86,1013416031312355440),(88,29319845686882528951263254),(89,1843415),(93,968380030877360168),(94,14020088505352818434077),(95,1032478867289171909012273487901),(96,308318114145394832359201772531218534381228443787051048),(97,262460819745340580137078677510),(98,1491011),(99,9335169526503825735720),(100,8377209640305302764015716342841366),(102,1040449725516660871),(103,14610384314609596538926),(104,9076766471448373223574),(108,479158783378185961565805361254414107975720),(109,9482446177196128600118),(110,240186664045584383773675610126),(112,262462633466165444101101944862),(113,1835104),(115,123709756670111),(116,16108003553),(117,127008022528134),(119,1581215),(120,1097852),(121,1153045214564843679),(123,93091568025197764837515309),(130,105559626096671),(134,2821381868268188137075553803274586639756083240),(138,13208377720165559361615),(139,277332120254960645426268094510),(140,15053020597939398524959),(144,132506252402881),(145,8892375584755432882216),(146,911193993917285395915290296424),(147,1044942876897771655),(148,75263933868855918030454837),(149,344406966280397653023454696268167148544022),(150,3969700083539074129605931792972945056082542628),(151,2854839792378261125873899233051744059825496105),(152,136905372737576),(153,1396149973036736519),(154,940931148534693700615275003949),(156,623991297166989575137454891049),(157,4612231009511999447081),(158,557140423225568139853703864373),(161,16711606312),(163,8412728730136951906404),(164,210013230948383),(165,1085493969403093033),(166,15302172713),(167,15302230181),(169,79171347292193),(171,11437229051169969790983),(175,1293597046426637107721109220917598254717460502),(176,520010609654045720836650860347833543065631),(177,127008022913064),(178,1441187618913386543),(180,532350791068189452387303727135),(182,100616522227752),(183,127005875298344),(184,127004801294376),(188,4612077867333123833887),(189,968389381558698038),(190,1153054010859069480),(191,74357498019799896817729576),(192,9150666052579048063017),(193,2256099837578174990334812608969062135072627134058098802734),(194,131952066830448),(195,1080990918592053431),(198,250083535267882063511752671273),(201,16710942784),(202,1387168612640792621),(203,33249260523574189116170278),(204,37783101291044110716018729),(205,8412508025715113918504),(206,77380144826435017119137832),(207,53175407640847886449845611897240748063),(208,9003056068993060732969),(209,136904298733608),(210,37783064393032572460245033),(211,7221102354620742551817084098486313),(212,1400688207615942709),(213,16175145000),(214,105015575683230),(215,557139516642199178836859674678),(216,15101280465),(217,37783396434425899701952565),(218,2150175606465101724096830399414301),(219,4259929638040117430992961071562445587168575532),(220,210015110283311),(221,9187505437598829510710),(223,16980385985),(224,139103724937421),(226,51177793143744241923824150081440170012),(228,139104395993247),(231,819228),(233,15302369445),(234,4612077867333123825693),(235,614087172869493162722030166057),(238,115465624150917801633890374),(239,72846488364282292471103628),(240,131955824656480),(241,544992733207896100),(243,881451091072486303439392251945),(244,933444573017611153723598815285),(246,128462463042699176935047215),(248,886396201694690895436865437737),(249,1117016417478754424),(250,16107708528),(251,131956899356887),(252,89464975218441099283865638),(253,933444573017611153723598757941),(256,67),(257,209465086214248),(258,74962293128650168258928760),(259,114856106887287382634569757),(262,1387177408666705956),(263,1860034479222349855),(265,77380587624864426046750840),(267,9445818439364976574623),(269,208920095203435),(274,210014103363639),(276,277330607695589446404865884176),(279,13208377720165357707305),(280,14020088509751603200051),(282,8560316177030285688872),(284,32040039443471537736613919),(285,115456991115233048730009647),(286,12953239697),(287,106114751537192),(288,132504104607784),(289,132503030603816),(294,139103053660295),(298,13873091080593507033189),(299,139104932995112),(300,1396163716931960851),(301,16912449636),(304,169328817643556),(309,4169428067157797150761),(311,16712007863),(317,210013902258241),(318,104465886920854),(319,9298280541413258559528),(322,210015110283326),(324,37783433336941040000999469),(325,105563720261665),(326,130870721258093759498174490),(329,1892567),(330,37783101291044112863559711),(331,1387164214258737193),(336,963876435411075158),(340,12214632502),(341,16711688304),(342,15385147543165006684189),(346,136904298733751),(347,105563787812928),(351,1135033558257049705),(354,14352044306644888551455),(356,37783101291041914310008861),(359,132506722082952),(362,132505111412776),(365,139102583201820),(369,1878069771338522677),(370,138555176222816),(372,1139537163924217958),(375,1761376),(376,1153045212618522800),(377,1139528365683712054),(378,131956899299543),(379,864791188107345973),(381,594258975891473835978924679221),(382,11363649245956488470569),(384,16711950460),(386,762647537982202780117746769973),(387,567642165837551512717201293318861344849964),(388,767598995169893507983779209257),(393,1135007165749575733),(394,9482495749231247278216),(396,34156213151735781605679149),(397,4464580475936642949149),(401,35062649252999981638787113),(402,123708011634728),(404,9445746398264686805151),(405,14094753692918695297071),(406,16711983287),(407,136905372803112),(408,93394131796240165501386805),(409,140752589668512),(410,16712015912),(411,12282232968),(412,12752183456),(415,14430101663),(416,8523422688884007436328),(417,132506789404712),(418,15638257704),(419,12885721152),(422,864782941971464232),(423,1468220762757849094),(424,12282232872),(425,126035128889807458126962729),(431,123705125642280),(433,1071984270166253608),(434,1035945575865442438),(436,675592724959002654),(437,140752589529248),(438,1139536064412590180),(440,299616552193046386167907590161),(442,111225344864159682557124625),(445,16174915624),(446,105561505374261),(448,1950094376336465952),(449,8560316162186811605032),(450,68915855830770246811459612),(451,1695878),(453,1117019159479066729),(454,1116961435118477405),(455,562167241491017421600823900243528532836396),(459,933444573054567718107344601165),(461,106115691372716),(462,1715935233729552437),(463,1139543209829392544),(465,9335151512112028197038),(466,1139543209829392543),(467,1139543209829392529),(468,1040437629076996246),(470,123160269340877),(471,1761479),(472,16107438239),(475,13208337187768711651407),(476,13909408043659810168880),(478,13134969046239419998249),(479,4612208495364099522620),(501,16107044928),(509,20771641883031961537770422966644359228),(520,1387164214124494853),(526,4612231011160595800093),(539,1711436585998581820),(541,122060220711062),(543,1080990918592037060),(552,1052357243690878499665100554287),(569,12953313415),(589,309519165370242858526209024032),(607,68177841971287),(612,12282224785),(631,1139543211641413805),(638,51509734935509093791522631834990166022),(642,108202698242201286250643479),(643,108202919607636518030991401),(645,26296534901074886576562205),(647,4612231017761222754364),(648,4612231013362907389981),(664,1711436584387518493),(666,124825760307802113252712486),(689,36573843258872979710517265),(690,11363649248705133223965),(692,1085491219013312672),(695,104465886683271),(696,15503908999),(701,1950114167680049193),(718,564555668651120852798290796597),(728,118210453299336),(741,36574286196931570010677265),(762,37782510954689810357551133),(777,1612420614974136387),(801,37782806134111940899151904),(803,17181909224),(811,77380587593332631719485585),(820,309517654655852330344134361124),(823,36573843384974869593858077),(825,35062427860548648981405725),(829,3383607),(857,1769972931565568044),(860,37782732329121247551463465),(861,563016480854868028),(862,3547445),(867,3547421),(868,232751467765222564116929134614),(869,3547423),(873,3252519),(874,4612077867332318519313),(878,3547433),(880,12282159190),(881,1783483730447679532),(882,14942340130748496445506),(883,1819512527466643500),(884,1842030525603495980),(885,129661795582611912733114394),(894,11437445230550093045801),(896,3137847),(903,139104328851662),(904,1720437186975457367),(907,279807395833728110513388732462),(909,3547457),(910,37783433336941040001228877),(911,17181909175),(914,8486529181490973843486),(915,106389641527148872808505361),(917,3318087),(927,1720443783642275871),(928,1387177409069375541),(938,11806353092076122742801),(943,3514721),(947,3416421),(949,3481957),(950,3984960646211910934569),(951,1950127362490687541),(953,3449191),(954,3481959),(958,1724947384343765052),(962,33854018585804027250196524),(964,4058675545121031979039),(966,3481969),(969,15237560107816880586802),(970,4612194981816908365884),(981,107605761626497342771732521),(982,105565398425664),(985,36574286156377732552196128),(995,1080969473349263401),(1022,13208422760010325221414),(1031,544992733543456821),(1048,4612122919272450531357),(1050,1035953266741813289),(1052,13134545706772720951337),(1053,132506655137927),(1056,138542827675701),(1057,11437445226701668032543),(1063,563016481458937918),(1064,15237519568273140015145),(1065,1117010363385913439),(1067,86871083065377),(1069,4612194981814492127285),(1072,139103322169537),(1099,138003139313814),(1104,106115154305160),(1105,1117012568181407864),(1129,136351724003448),(1130,15503909014),(1137,7261830578286269596025549368918022),(1140,16644096120),(1147,1720513058646966366),(1154,299615645498825792032900194333),(1174,210013029621791),(1184,3416445),(1185,14056855885013754445856),(1188,127008022913183),(1189,14094708639879320035350),(1191,1396149973036736534),(1193,3383679),(1200,126035128835757662777286697),(1201,176478999003198),(1206,118209782218887),(1207,279805582186631672750512930848),(1208,76473708666543750399918110),(1210,106113677393950),(1215,2040039),(1216,13577312602188096593959),(1217,15385071003414905135145),(1218,4501428928088392564768),(1223,36573843421009164171026461),(1232,127008023134358),(1233,210015110414430),(1235,1108009217821139103),(1238,76471679385118692879810695),(1239,122060220391559),(1242,3137857),(1244,1878056573977665577),(1247,1720513060794449982),(1249,1153054010859307201),(1251,1153054010859290784),(1252,1387175209375014948),(1253,132506252460225),(1255,136905574121655),(1258,1153045214363123871),(1260,262470492037476332793191841836),(1267,11474383777786751598630),(1272,562997785868541983),(1274,1720437186975481918),(1277,3416373),(1278,933438225492970886117168898080),(1279,4058707070319363227680),(1280,287221736372624968617094840352),(1287,36574286156377732686512160),(1290,3383655),(1293,116010759012502),(1295,9335052421375286984858),(1306,436884901539864605),(1307,14429642782),(1308,85838345315539250143535116),(1312,4612194980714175078429),(1313,37783433305389451108974621),(1314,37783433390979285176983588),(1315,34155880939183128199897120),(1317,4279937392065435312160),(1324,37783396443449041405517855),(1325,1396151622304153638),(1338,96718677764131257546350633),(1340,11363716799950899028004),(1343,1396149973036736550),(1348,1396151622304178214),(1351,8855464076159572877366),(1352,10957829906074121445417),(1354,35061247124809994111172640),(1355,544994935452770372),(1359,37782658519626953905217568),(1361,1720443783642538031),(1362,117658348167263),(1364,3547447),(1369,89464680070542517336350758),(1375,37783101291024319976538153),(1381,1396163716932083743),(1384,1085495068646211720),(1388,135254830145686),(1389,14020088513050473570349),(1392,35062058781549237465686047),(1399,127008694296791),(1401,1720442135448969310),(1402,2150128559605231334346751075393563),(1403,1396163716931960863),(1408,4612077867331848757265),(1409,105565935476894),(1416,11437445226701668032534),(1417,33551491928950896100589612),(1419,279805581928377254618262143007),(1421,9445872513900344090685),(1424,1720443782971187231),(1431,1153027620096893087),(1435,9445818456959444705440),(1442,262472003526792244406432153644),(1446,563016481257619518),(1451,1080989263015518249),(1458,13208364209916567396390),(1462,1080943079768596521),(1469,945860547475350514149565907006),(1472,1085494518889906311),(1473,1720443782971269151),(1481,36574286156377732552065055),(1482,100616455315519),(1487,8855464076159304409142),(1488,9298240002412830990441),(1489,1080990369707925609),(1498,1153054010859167904),(1506,210013231210558),(1507,123314603042287727034376258),(1511,11806425149670160670752),(1515,1117018059497611305),(1516,1153060605445120093),(1517,4611978782643293782045),(1519,1720435537305067551),(1521,16980263117),(1524,16712081591),(1527,8486529194685113376822),(1530,10671546422),(1533,16980582641),(1536,1108003719927292039),(1540,210014908588079),(1550,12282232967),(1551,25636462686),(1557,1387137825308483613),(1561,118203875909655),(1562,1720442134375030846),(1572,8892402627796626940069),(1576,1044962121573073032),(1582,2941239),(1584,8228216242957416915008),(1588,2292179711696774801765023678332960),(1589,127008492937366),(1592,72544109475047531231707272),(1594,1387164214124494889),(1598,14020088513050138124341),(1604,62871669684270893737582728),(1624,139104933036273),(1628,16712122597),(1630,10671497351),(1635,135254360244374),(1649,1396151622304153622),(1650,4612194980714980483113),(1651,563016480854884414),(1656,11806353092075787296797),(1663,1108018014988288207),(1671,228706539700328),(1676,139104932602039),(1677,1396151622304178198),(1685,11806353092076257116189),(1686,262472305979671133941301526556),(1687,11437445232199360487465),(1700,11806353092075787255839),(1703,3800484172986658979881),(1717,16980304077),(1726,8892344050210917433480),(1727,1441187618913443888),(1734,170982179242088),(1735,17614340000011127101951973209923690502),(1737,1697908740726382630),(1742,1153045212618539184),(1743,140752589545631),(1745,1720443784515035223),(1747,127008694263967),(1761,123707340349576),(1773,1400675013006606377),(1775,107598678076772488547999780),(1782,107598678058758090038738980),(1786,123705863176220),(1788,119860593524764),(1794,136350113390712),(1806,9150598493085333971064),(1816,108203030288100962167349295),(1834,309520072249196622269337010231),(1838,17614319690372888063741565640496234533),(1842,124828343059143513477013598),(1846,279805582186631672750512799761),(1850,51177630859696522518938014278855401478),(1858,1153054011261837488),(1859,16644120696),(1864,8855464099249048592480),(1873,35062317049478168128692256),(1874,3468280653922062196768),(1877,7748182557097831983063236356874284),(1883,34155954856764911877791785),(1889,4279937392065435312176),(1893,34155954888303853835837493),(1900,124807321936022),(1923,1139547059999326328),(1935,1396146124611772457),(1938,15975425339125202853917),(1948,139104395993248),(1957,16980336836),(1963,9445872513900345131069),(1967,107601666449312979251273769),(1971,1085494518957596855),(1977,215421213909605466986906886161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506352 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c09780b700e5 0x4ac45983a5073e 0x31c03c88fb090e 0x24cc3148033007e) (w 0xf944a140339192 0x202c3f4846b017a 0x1fa205bc0f90236 0x1c9c02883d90102)) (q (w 0x1b1c3af8a39098a 0x3fc05e87bb0f72 0x2bc405802708d6 0x122405b83370172) (w 0x21448a882d0ada 0x13c03c88fb0056 0x2324019892f004f 0x941c3836480a3))) (q (q (w 0xac16a88b30682 0x1d441883d905be 0x12240d5804f1016 0x214416807911f6) (w 0x2324028804f004b 0xac0eb40518066 0x2060288033125e 0x23a205bc07910a5)) (q (w 0x103437540bd88e6 0x254c1db81b715ea 0x1ee417082d9142a 0x14c4418871d0f5e) (w 0xa24244846b00ea 0x147c405864d09be 0xac48a892711ce 0x1e447d80bd105a)))) (q (q (q (w 0xb7c06486f081ff 0xea2095c25105fa 0xeec3c281bd11a6 0xb8416c89531346) (w 0x1d429888310f5e 0x23ec05e882d0912 0x22cc405891f00f2 0x3fc48f85390256)) (q (w 0x122401589150b6e 0x1e447d80bd105a 0x232401980510102 0x27d44a980c08067) (w 0x247c1c582c30b36 0x10c1a0827d125e 0x25c47488b302da 0x21401580b9105a))) (q (q (w 0x23ec4998629090e 0x10e027808d00f2 0x944974027804e 0x23240278043004e) (w 0x3a1c03940258066 0x20b404b88b300ca 0x23ec046823d017a 0x9401988c900f2)) (q (w 0x9f40b988e8804f 0x14627783a30736 0x377c47b856b0051 0x1dc43ba87670f8a) (w 0xc3c2c481de8053 0xa428240658736 0x121c04684df0a3e 0xa47b3891e8053))))) (q (q (q (q (w 0x19476c827d02a2 0x3c1c23e83ed00ae 0x25c459839f00a2 0x534416861f027e) (w 0xac11e80bd122a 0x23ec04689330c52 0x1bac08b402980f2 0x109c07f83dd07c2)) (q (w 0x215c41684c501ae 0x239c11e80bd0fd2 0x268c14287b90ebe 0x198c3d789530372) (w 0x1874326808d071a 0xa403c88fb090e 0xcc46480270b6e 0x1c0478f4025804a))) (q (q (w 0x2f446440279546 0x36406487588053 0x94416f8091068a 0xa441680b7125e) (w 0x23ec01589150c3e 0xce464804300f2 0xac47d86290219 0x232402780791266)) (q (w 0x31c41e3837880a3 0xd14057802f06c6 0x40c01980910172 0x20b405b84b50fd2) (w 0x245430f88fb0052 0x10c02780790056 0x24bc028826d1192 0x6b4016819a805f)))) (q (q (q (w 0x8fc11e831f015e 0x144136802f0236 0x9414c88c9009e 0x1e40158029125e) (w 0x2c406586c8805b 0xbe128809705be 0xce01680691191 0x94404b82df02bd)) (q (w 0x2f5c09f80331166 0x23ec49788e7005a 0x187c014882d016e 0xa603c802b122a) (w 0xa4016c2b31015 0x24cc0638029804a 0xf8402d8af48067 0xabc01786c901ba))) (q (q (w 0x202c3f4809705be 0x3e4088811b105a 0xed4464892711ce 0xa64014803f0426) (w 0x121c4998629004a 0xbe128807911f6 0x25c16f8ddb04e5 0x245401f8217105a)) (q (w 0x9414c893300aa 0x1e447d80291192 0xbe017803304a2 0x33fc18880b51db1) (w 0x4bc31a8e8500e6 0x22cc1cf83a7165e 0xa641098487005e 0x23ec0198629004a)))))) (q (q (q (q (q (w 0x24cc03c8029007e 0x317458840299192 0x3a1c19b402f83e2 0x9401680288067) (w 0x187c1668672804b 0x9401589151016 0xa603c88fb090e 0x2612016c10b00fd)) (q (w 0xa9c3268e550982 0x13c0bf403f8c3a 0x10e31a834302de 0x162028c05d0015) (w 0x3b41d68459040a 0x43c474805d01ea 0x2f8c50f88a280ab 0x37c4188933049a))) (q (q (w 0x9f450d82c301ca 0x2e4474816d00d6 0x1e447d8487009e 0x9451a882d013a) (w 0x159202bc0291166 0xa943aa871513f6 0xac48a8057004a 0x24bc161805480b3)) (q (w 0x1fa40258a471d46 0x20b404e805700b2 0x12d408582a5146a 0xa44598487004a) (w 0x23ec01589150c3e 0x2a012c80b00f2 0xa945234029997a 0x14404340558216)))) (q (q (q (w 0x38141b44057821e 0x1df4590405981a6 0x16441680e9122a 0x24bc459807911f6) (w 0x23240df89330566 0x16e40580251212 0xa3c16080590359 0x90417881bf1b3a)) (q (w 0x94484805b0d36 0xdac45140599192 0x16e08989d51b3e 0x88c3f4805d00e1) (w 0x11e40058ec30412 0x187c02d869d0c52 0xa9449780e9122a 0x202c036882d0226))) (q (q (w 0x242403c82f911f6 0x164027805b804a 0x1446be405d9166 0x41c3f482430092) (w 0x22cc0e4893317b6 0x94484805d00b2 0x144036882c80a3 0x22cc02c807911f6)) (q (w 0x44c1a840519016 0x2c5c039891e80b3 0x1fa411180f9105a 0x23241528337023a) (w 0x1e447d832500b2 0x2424405804f125e 0x5f202ec051004a 0x2c0c0a740658d36))))) (q (q (q (q (w 0x2c0b6804d04fa 0x1440328dc30056 0x6ac0128909009e 0x14602888d300ba) (w 0x387441682df15c1 0x24cc4e1861d0566 0x47c0df869b0ad2 0x94484807911f6)) (q (w 0x3dcc3f4405d9016 0x23ec089811d105a 0x144012890900f2 0x1bfc156893280d3) (w 0x23240348ce31e72 0x94484880b00ba 0x91400f406984a2 0x1ae0748914803f))) (q (q (w 0x9448480511a9e 0x1ce520806a80e3 0x24bc012890900a2 0x3d2c1b7805a80eb) (w 0x6c403a893312e2 0x2424069811309aa 0x2322040c80b004a 0x27c42858933037e)) (q (w 0x24240408085905a 0x202c03c88fb004a 0x41c523806a8103 0x3a1c45088c9054a) (w 0x1fa4012890900a2 0x47c019406b925e 0x2452043c0251212 0x26142f480e9031a)))) (q (q (q (w 0x21c46482a505a6 0x20b424b808781f6 0x242404088b300d6 0x88403c88fb004a) (w 0x202c02887e9125e 0xa9401a805a8103 0x1d449989710382 0x34c70e8071123e)) (q (w 0x24bc012890900a2 0x9448480851016 0xd6405807911f6 0x2452038c2eb0671) (w 0x21c41640858aca 0x120401a88b300d6 0x88401289090102 0x202c02887e9125e))) (q (q (w 0x11e403a8932806b 0x94484880b006a 0x1ae0838bda806b 0x1fa4035805d1191) (w 0x44c79c89331016 0x1d60128909006a 0x1c544fd802b0109 0x232410e81070616)) (q (w 0xacc03a88b300e2 0x1440898f391266 0xd43f480251212 0x3a940c640759016) (w 0x2454152821d05a6 0x1440df802b1192 0x23ec24b80251212 0x1d441680fb00f2))))))) (q (q (q (q (q (q (w 0x22ca040c7e91016 0x232408f803300ba 0x20b404089331602 0x94484805100ea) (w 0xd43f4807911f6 0x1ec3008be28067 0x2c41680a7050e 0x2acc07e82c302a2)) (q (w 0x1b644698bcf0606 0x16c4dc88b30e2a 0x232448a821f054a 0x1440df847901d2) (w 0x2424019804b0806 0xd6405892f004a 0x202c01a80731265 0x24bc012890900a2))) (q (q (w 0x1460148032806b 0x144416809700d1 0xd403c88fb1166 0x27403181f280a3) (w 0x7c46481d5105a 0xd479c89330566 0x14403c88fb1016 0x2424019811d0096)) (q (w 0x173402b405b804a 0x16c26d807b059e 0x7c46481d5105a 0x23ec40582b300a2) (w 0x3ce4499804b0806 0x2424019811d006a 0x3a00fc079004a 0xb40c9402580f2)))) (q (q (q (w 0x258c6784033803e 0x230a01ac59b059a 0x8940c140518082 0x1e3422881150e22) (w 0x19ec50a89530ed6 0x94413286f10dee 0x137c28d861f0b36 0xc4092805e80af)) (q (w 0x15e062805680b7 0x645e3820918d1 0x5440da86e90e2e 0x14d471881150e22) (w 0x137c28d8a1512a6 0xcf4093801880bb 0x4dc0a78ded0396 0x1743b2878700b6))) (q (q (w 0x2c02b829d055e 0x13c1a3861f0a36 0x191c2cd868d0056 0x25fc01280c500a2) (w 0x6601a801f066a 0x99c28385df0005 0x9d412c8001085a 0x279c37882dd05ae)) (q (w 0x166c000c8511d6e 0x564291825100a2 0x1a7c323400384d6 0xc19a80190082) (w 0x9400f84870066 0x1e1c06185348007 0x39b41ba82c705a2 0x2c08780150fae))))) (q (q (q (q (w 0x205c0278bf50172 0x146c18c8a3500aa 0x104154889f05ee 0xc45688ab0b36) (w 0x7c012848712fe 0xfac03f88b08007 0xe01284870006 0x1a3414580290fb1)) (q (w 0xd602088ca8033 0x6619a80190c8d 0x166c12881590001 0x10444f40018a46) (w 0x121c01a80190002 0x4240c983eb00a2 0x7c01280030216 0x1c440968af28003))) (q (q (w 0x254c3b58115045e 0x148c37886f7142a 0x284141401989be 0x1f0c3b98b6502a2) (w 0x31d412785e915e6 0x166c291801f0c62 0x80430f813f0032 0xfac65c81bb090e)) (q (w 0x50c318826d0326 0xac4864019803e 0xf7c01e89d880af 0xb1c2f485df0696) (w 0x1c4457981dd0b82 0x15c291896f0b36 0x1e342438c1f00c2 0x1c6450a895313f6)))) (q (q (q (w 0x87c5e787130e2a 0xa94100897f00aa 0x26d4054403d8286 0x1f9c3e38a010eaa) (w 0x61404e861f027e 0x28d4015882b1226 0xbe4152803d090e 0x7c31881430032)) (q (w 0xa2c26487d88033 0x42c08480351a32 0x9400f80010032 0x64c24382c88003) (w 0xf600f801987d6 0xc00cc10b0031 0xe0008025003e 0x11ac159849b0285))) (q (q (w 0xe642f4866880ab 0x1ce41db83e90e3a 0x20ac24482c5098a 0xc2c3aa8b6d0992) (w 0x1c543ad87711a56 0x4fc28f8a9f12c2 0xcb448984df04fe 0xbe402a891d1246)) (q (w 0x9400f897f007a 0x423582b30cba 0x9400080190006 0x3b2c3fc4001803e) (w 0x1ffc01588030082 0x7c4bf880500f2 0x1fb40a88b948007 0x166c3c4819713fe)))))) (q (q (q (q (q (w 0x20140a1821f090e 0x200c02087f912fe 0x7c00187f7065a 0x440480790ffe) (w 0x132400187f68033 0x1043fc828b02a6 0x7c00088090032 0x12419b400181c6)) (q (w 0x93c54a4003823a 0xf608983388033 0x8c16180190505 0x1f9c00581070ade) (w 0x20ac6e1809d030a 0x18c430e82a503aa 0x4180801e8033 0xacc09483468047))) (q (q (w 0x1261f5801f0346 0x1240208a41068d 0x8c00083eb003e 0x15c074859c8093) (w 0xacc000897f0252 0x1560248023003e 0x1ac41580290fcd 0x15447c88b100da)) (q (w 0x156024802300f2 0x15a02dc01f0286 0x208a02ecce512fe 0x754161832d007a) (w 0x17467282b3157e 0x154000801f004a 0x9602d80230092 0x154012801911f1)))) (q (q (q (w 0x7c03c80230092 0x6640e740198002 0x201415a87f70346 0x7c0df880d12fe) (w 0x50c42d87f6804b 0x1fe400f897f100a 0x20240008023004a 0x3a41c2403d8032)) (q (w 0xf40118001004a 0x2062000c0191012 0x1a5c46540198082 0x2cdc00440238d12) (w 0x965da89d50652 0x1fda01ecbfb05c9 0x1a2438f8817146a 0xc8a024c01f0002))) (q (q (w 0x187c3b685fd1636 0xd41a3854f0c7e 0x16dc15581930046 0x2012011c01f0002) (w 0xce00f897f0066 0x8a401780390125 0x70c0c4829f019e 0xc8c09f851f0eda)) (q (w 0x5646a78a91004e 0x8040288193068e 0xaac03c861d001e 0x9e00f80010b6e) (w 0x16dc00f897f0271 0x9c35c802f8002 0x2fa444f40358cba 0x22aa01cc5b70556))))) (q (q (q (q (w 0xaa202ac97f17d2 0x44c012405b97d2 0x17638f889e804b 0x38a012c6950049) (w 0x18e00f80010262 0xa9c12881a914b5 0x18c32e802f02b2 0x2e0c4dc87c0805f)) (q (w 0x103472e4063854e 0x1e4c1f083dd04d2 0xb742fa87d90d7a 0x43c3dd87af05ae) (w 0x2e4298883101f2 0x80415b87f906fa 0x193430e848700a2 0xd1c26f82571196))) (q (q (w 0x94402781930082 0x3c09880e30072 0x14600f800100f2 0x6416f88310ff1) (w 0x121c465803900a2 0x409880e304ae 0x7c0208079001e 0xe4013802280a3)) (q (w 0x144000801f0c4a 0x27ec14b83468047 0x56400c8af70dfe 0x64c007805d004a) (w 0x400f86950082 0x14403c802301c6 0x95c016880c8033 0x7c09880e3090e)))) (q (q (q (w 0x6403c800f0002 0x121c00c82cd007e 0x400f813101c6 0x53a011c079001e) (w 0x368c01885991892 0x1ebc1ec895305aa 0x1fdc08585310bea 0x16c45a84e3009e)) (q (w 0x95c243802304de 0x25fc197813101c6 0x1e40078001003e 0x1bc52240238032) (w 0x1f046d18285058e 0x73a013c9b90512 0x27ec389829719e2 0xcc37e86ff0cf6))) (q (q (w 0x1e400784870046 0x3222016c019059a 0x12c2028657021e 0x1d5418587d70412) (w 0x1fdc08589b90e2a 0x1243008be305ee 0x273c45a86891962 0xbe4016805b0a9e)) (q (w 0x189400c80010046 0x147c013402d803e 0x15402d813f09be 0x18743268035054e) (w 0x400f8487005a 0x8c03c800f0402 0x401e80278032 0x9c017402d803e)))))))) (q (q (q (q (q (q (q (w 0x205a017c019005a 0xbc02d802500c6 0x38c34a871f005a 0x3c000801f004e) (w 0x600c802300f2 0x186412881c50df9 0xba4490400f8002 0x7e16d880c8033)) (q (w 0xa32011c1bf1175 0x94c49682d901aa 0x1e744a987a9053e 0x7428140258c9a) (w 0x8c47e401d8a02 0x39d42f4823a8047 0x9e000861904ca 0x430c823104c9))) (q (q (w 0x156c2af81a6805b 0x10da017c0010c32 0xc600082b10af2 0xb2019c2f31169) (w 0x35fa016c2b1032a 0xa8c000861901ee 0xe626f8288806b 0x2d3201ec4430001)) (q (w 0x30240fc81ef03d6 0x1e744a987a90dba 0x193400086190c76 0x10601188ee807f) (w 0x2bbc024c1b118a1 0x22ec03388a48097 0x1561de842080a3 0x7447185a5069d)))) (q (q (q (w 0x1acc36886e70e56 0x5543fe867e803b 0xdac194405b8b4e 0x1af4016405d8666) (w 0xb63cf89410f52 0x42b685270a21 0x184c11c8af280c7 0x250450a895315b6)) (q (w 0x18ec3cf879d072e 0x16dc2cd8521109e 0x19e32680010c32 0x11b43ce82c7071d) (w 0x18ec507803908ca 0xa9c30c851d0d76 0x22a201cc64d0002 0x14ac41a88231292))) (q (q (w 0xa1410680e080d3 0x200c240813f007e 0x1ea435e80ab15b2 0x4034879d12a6) (w 0x30d4372406b8c6e 0x3843738577178a 0x4fc01f8983041a 0x19340358823007f)) (q (w 0x254c3d486bd0f3e 0x1ae00080690f3a 0x1934035803f1151 0x254c3d486bd0f3e) (w 0xfe00080690f3a 0x430c802d060d 0xb63d486bd0f3e 0x2a034c0950dc5))))) (q (q (q (q (w 0x20a035c04f1702 0x15b4171406d92ea 0x2c44619850680df 0x1b840bf407390a2) (w 0x1d60b78635009e 0x1e648080b311e5 0x3aa035c06b01c5 0x10203dc04f0ae2)) (q (w 0x6e07188fd0036 0x1e403581e111f1 0x1fe09088c080f3 0x3a44478804f0095) (w 0x429385b70a32 0x15a025c0790056 0x12c00080790a4e 0x22940fd863a8097))) (q (q (w 0xfec169881e80f3 0x8040008043013a 0xa9c47c88f311ea 0x804000861900f2) (w 0xbc40e9819c8087 0x10c45d82410d36 0x38c47988f90036 0x13c03b40438096)) (q (w 0x3c943d440778686 0x1e600086190c76 0x20645a8861113d 0x5bc0528a1b030d) (w 0x13c1a280488107 0x22c403c88088093 0x25b400540838106 0x296424082f4810b)))) (q (q (q (w 0x369c41580851162 0x231c430811f1262 0x12c00080770106 0x269c41240778086) (w 0x29416182d30502 0xa941b840838c6e 0xd7c3f18083100a 0x20e0008619014a)) (q (w 0x20c45580791009 0x247403f80838096 0x10e071804300ee 0x207a03bc0630ffd) (w 0x1ffc000831b00b2 0x38c47880770082 0x229403c87fe80ff 0x23c403b804100fe))) (q (q (w 0x122025c0430096 0x12c041804995de 0x1fe35e804680ef 0x12a041c41d0001) (w 0x18c40240498092 0x243446088611242 0x12c02180770092 0x5e2021c02b01c6)) (q (w 0xa9c3f3882b0202 0x22c4498800300b2 0x10c071801300d6 0xc9446340498002) (w 0x124071806b1162 0x13941ce8c7c8093 0xa9c00086191046 0x38c41d800a8097)))))) (q (q (q (q (q (w 0x15a419489c280d7 0x17203bc11f0d36 0x431c82f90d3a 0x20ac1f5805d8226) (w 0x4c035893113e2 0x4024804301c6 0x208c11186d48093 0x149c00180590fc2)) (q (w 0x1ae00085b7173e 0x2a3c16980591045 0x18ec28781e90ada 0x80430c82a700d6) (w 0x42db804301c6 0x1fac2e5882e80d7 0x2e8445a800300b2 0x4c2db861900d6))) (q (q (w 0x1ae000804301c6 0xcc431d804b14f1 0x27c40fd82a700ba 0x38c10086190c9a) (w 0xb3400080430026 0xf6424080f28097 0x2a244c08061105e 0x2644a9820f0f1a)) (q (w 0x1ea43ce87a51552 0x2e8448b84bf0c76 0x1a7403582cd0096 0x80430c863905f2) (w 0x38c00080130b6e 0x16440c404b8086 0x2fd41b4405d864a 0x5fa030c05d102e)))) (q (q (q (w 0x18d40b783250f5a 0x8d2035c345009e 0x1ac44f800b02e2 0x1ae071804f068a) (w 0x38c2db81130761 0x20bc03187ec810b 0x10c00980851046 0x2e846c640858002)) (q (w 0x1ac04289f11596 0x10c30c80130096 0x12602485b70002 0x22a45cf806f1a1d) (w 0x421186190066 0x2104407404b8b6e 0xac024406b8002 0x1be02780b88093))) (q (q (w 0x11e00080470ff1 0x16441281d51009 0x12400c82a701c6 0x21600080430846) (w 0x400c82cd0365 0x10c02488ab0846 0x27c44124085810a 0xc9403788ab0136)) (q (w 0x6404288c1023e 0x10c21180e30092 0x1d445240198002 0x64221807b068a) (w 0x62021c00109fe 0x18641324049833e 0x12f41df406f8002 0x292a03ac64309ca))))) (q (q (q (q (w 0x430c810b054a 0x21e00f8000810b 0xcc413180750c75 0x21404382a703d2) (w 0x64100861911e2 0xac000825109fe 0x110c02182cd00f6 0x10e27f80190002)) (q (w 0x427f84430031 0x10c03d88ba80eb 0x48c0fa408780ea 0x1ffc5218063026e) (w 0x1ec027834511e2 0x6432680870056 0x18e128807509fe 0x904348808b00bd))) (q (q (w 0x364c2d18d8e80bf 0x2f7c0a481610266 0x3bc40f8aa505be 0x1e74554876712a6) (w 0x149c31d87a90f3e 0x23d447e805f03ea 0x1ec027834511e2 0x9b403180870056)) (q (w 0x13fc00c82010c32 0x227a02fc0750002 0x2292031c8bb02c6 0xac03d804f0682) (w 0x10c03a805f00c6 0x27c19f80d08087 0x12443378d2c80bf 0x283c2ad83a1092a)))) (q (q (q (w 0x186428786bb19ce 0xb3415382010002 0x1ea435e804680c7 0x186431d806300eb) (w 0x1352031c001007a 0x10040a38113083e 0x1c9428e8ad106f6 0x27c403185191746)) (q (w 0xf40718019009e 0x18e00080430056 0x205c08980e7035d 0x1e7422f89531706) (w 0x18ec35d837b0802 0x12c5f782a71162 0xf40718063113e 0xac00080430c32))) (q (q (w 0x27c404187ec8097 0xaa4189829480c7 0x2e8c0fa806300c2 0xf400c80e300ca) (w 0x10c02582f901de 0x12e01580010026 0x4c019806b1195 0x2b2c41780ef0002)) (q (w 0xcc31d87a91552 0x10c30c804b057e 0x132025c0010026 0x231c0d5834d0706) (w 0x1741a384970f2a 0x64027802b04da 0x12c01e80e306fa 0x2d144a98eaa809b))))))) (q (q (q (q (q (q (w 0xb1c3ce857708ca 0x143c35d82110432 0x18643d98a0f0c76 0x1c94000864d0402) (w 0x209c3f687cd1046 0x1641be804d02f2 0xf400c80e30006 0x10c015835101f2)) (q (w 0x38a001c04b0002 0x13619280198886 0xe02580010006 0x164406831b105d) (w 0x12c465803d01c6 0x4c0218003057e 0x4025804d0002 0x23c428e880e8007))) (q (q (w 0x12e15380010056 0x23c407c80390ffd 0x12c452802b06a2 0xc47988f50402) (w 0x147420e40398086 0x401588f10ffe 0x12e001804311e6 0x2a94164846b00a5)) (q (w 0x22843ff80f9103e 0x2294150804f06a2 0x80401c88bb0096 0x10c00188f311ea) (w 0x147403c801e8073 0xe401588f111e6 0x12e02180010006 0x5244a5814100d1)))) (q (q (q (w 0x207c55289c90822 0x12c45d804101de 0x2aa435e895303da 0x9543d4879d0f4a) (w 0x804128802b11e2 0x10c47988f50002 0x12e001803911fa 0x27413e816d01e1)) (q (w 0xc6c507881f0586 0x3e43ff8619054a 0xe4025803306a2 0x401588f10a3a) (w 0x136021800311e6 0x1c9c2de831517b1 0x1d643c3816d135a 0x166c1a88e650016))) (q (q (w 0x2a943ee86e107ca 0x10402888a10236 0x1ffc28e804d1176 0xac027835111e2) (w 0xe447e804b0066 0x10c000800311e6 0x9409a86e88007 0x18641698b930232)) (q (w 0xa9c000864d0402 0x1e7c4a087a90e36 0x31841d7843a804b 0x2c00a801c8073) (w 0x10603a889e803b 0x2f8c40c8a370071 0x1a44a54039882a 0x50401c848f0292))))) (q (q (q (q (w 0x10446584111392 0x227c1a3825103da 0x1e9410088c11186 0x254c3d486bd1552) (w 0xc30c863b0f3a 0x1fda01cc0010086 0x1af43a080418a62 0xe43cf89410f52)) (q (w 0x12e00086190c76 0x37e400584a7135d 0x1ac18287ed067e 0x26fc03c84150d7a) (w 0x1ea45548d1b011a 0x1e744a98039059a 0xc00086190c76 0xbec2c08802809b))) (q (q (w 0x2a5c12d86290cf2 0xf84262845f0742 0x1acc00886ef044e 0x23c0f680051626) (w 0x5a46a4848f17be 0x13406981050092 0x1bc4df82990536 0x346c0998bc5011a)) (q (w 0x9441668079006a 0x2aa438d87a50402 0x1d7c3d486bd0d96 0x254c01c827b0f4e) (w 0x108c30c863b0f3a 0x1602580010006 0x27f416383810039 0x1fdc17b810b1a56)))) (q (q (q (w 0x1445582a909be 0x1c6c211803904f6 0x1e744a98a150f52 0x402186190c76) (w 0x9467340058006 0xa9c33183a105a6 0x43268c7d0c32 0xbba008c79f1282)) (q (w 0x73a002c003000a 0x201404280010a3a 0x760028043010a 0x7400180b30041) (w 0x140158bee803b 0x7600e80430002 0x10c460851d068d 0x16002801d0002))) (q (q (w 0x1400180bb0001 0x13c20a817a803b 0x1c001801d000a 0xc6c00040038006) (w 0x1fe46978804800b 0xd1a00ec0030fee 0x1ea415282f70af6 0x400186190c76)) (q (w 0x98409f82a88043 0x2aa400e8021101e 0x186431d87a90d7a 0x7646a80010006) (w 0x1c00e80a30015 0xc1058164800f 0x14008880c803b 0x1ea438d8841003a)))))) (q (q (q (q (q (w 0x1600086190c76 0x4600185630001 0x13f432a829d017d 0x55c13981e3011e) (w 0x1e7c100825105be 0x186431d87a91552 0x15a00ec0010006 0x14942958415019a)) (q (w 0x2c05180030002 0x15a003c0070043 0x2082012c5250a56 0xc48088a71086) (w 0x1cfc00e800e806b 0x1ea435e8aa90006 0x3d5a007c79d12a6 0x39d42b5830901b6))) (q (q (w 0x1fdc09f8ddf0a62 0xc10086191152 0xe600382f90002 0xe42bd800f1045) (w 0x1c17c8cc70be6 0x1e7c4a087670d7a 0x543d48aa9006a 0x16c0158c1f112e)) (q (w 0x18ec3ce8a1512a6 0x10ec24080030c32 0x16dc00083590146 0x7600e8804801f) (w 0x3c01ac8251156 0x28c21d8481183e 0x18ec3ce895306b2 0x22a2007c0010c32)))) (q (q (q (w 0xd4001883910a2 0x7d40c08377067a 0x120460f802b001e 0x28c02283590876) (w 0x1e7c3b380070c72 0x186431d879d12a6 0x1ca007c0010006 0x1e7450a87a91552)) (q (w 0x400186190c76 0x246400e40358b36 0xa4c007800a803b 0x271c103807c801f) (w 0x25044e5869b0902 0x430c863b0f3e 0xe6003800f023e 0x7d401a801d1049))) (q (q (w 0x2aa4184864d0072 0x430c863b0f52 0x1c00788610006 0x205c03388aa803b) (w 0xe40fa801d115a 0x1ea455483090c9a 0xc00086190c76 0x76003800f10c2)) (q (w 0x44e5883b0279 0x182c5bd4043800e 0x23463589a10902 0x18cc53f894f02a2) (w 0x79c417404586ae 0xcf402282df1046 0x10c0fa81f7087e 0x1e7c3b387a91552))))) (q (q (q (q (w 0x186431d879d12a6 0x1c43080010006 0x3c00e8aef0362 0x22a45478f5e8087) (w 0x193401c81f7087e 0x1c17c80430102 0x186431d879f0ece 0x2bbc0d880010006)) (q (w 0x2a007c00f003a 0x940078007006e 0x3e14980010006 0x2463a830504b5) (w 0x30044d785fd094e 0x3c19f80010006 0x245a00ec41504a2 0x963d480030af6))) (q (q (w 0x1ea435e801d0015 0x14c42bd8802803b 0x1ea4001802b003a 0x16c200ec79f1282) (w 0x129c21d81a106ce 0x17c00485f30bfe 0x27c001814b0a8a 0xde007833f000e)) (q (w 0x430c801d0c75 0x3d2c6b580088073 0xfa004c00f067e 0x2445a85310062) (w 0x22a44558839067a 0x1c17c82010072 0xbc4a0800f01a6 0x18ec3cf8767006e)))) (q (q (q (w 0x2600180010c32 0x24453857b11fd 0x186431d87a9006e 0x2402004c0010006) (w 0x186431d8035003a 0x7600381f50002 0xaa4387862900a9 0x3c19f8003082a)) (q (w 0x18ec3cf8767116a 0x229c02080010c32 0x2504004801d1156 0x430c863b0f3e) (w 0x2cc007809f11aa 0x3c088802100e2 0x4c4174007800e 0x260038001103e))) (q (q (w 0xc012857b06d9 0xac3d480070002 0x1864003863b0066 0x1c00f400f8002) (w 0x1dbc3d4401d8002 0x11c00086190c76 0x186431d87a90d7a 0x1200fc001001e)) (q (w 0xa440b40058cba 0x1fdc00887d7000a 0x250410d801f113e 0x430c863b0f3e) (w 0x14c43ff4005801e 0x18ec003879f1282 0x208a008c0010c32 0xf4008401f8056))))))))) (q (q (q (q (q (w 0xac2bd88f08023 0xc30c863b0f52 0x7a010c0070002 0x1ea40fa80770af6) (w 0x400186190c76 0x2aa4565801101c6 0x8430c863b0f52 0x1fc00040118002)) (q (w 0x1e7c1a981cf0f52 0x186431d80110006 0x16002800f0002 0x1e7c15483131371) (w 0x400186190c76 0x16002800f0cba 0x3e003801b11f1 0x9b402885650ffd))) (q (q (w 0x1af400388fd000a 0xc30c863b0f52 0x4015836d0002 0x5a008c00711fa) (w 0x2bcc33f86d30b72 0x30ac3d585e90dc6 0x1b74002826d18ea 0x1e7c3b387a90d7a)) (q (w 0x186431d879d12a6 0xb84001813f0002 0x8040a4848f02c2 0x254c3cf876711ea) (w 0x4fc30c863b0f3a 0x5e00380010006 0x2417581110671 0x1ffc48288bb002e)))) (q (q (q (w 0x14001802b06da 0x400380e311fa 0x5e015836c8013 0x9a004c0090021) (w 0x1af44a9800b002a 0x186431d87a90f3a 0x23d400080030402 0x1ffc15284b5001e)) (q (w 0x2600380090046 0x23c2007c0070ffd 0x4001802b0276 0x14c2008c009000e) (w 0x2400086190406 0x1445d82a1001e 0x64004c011000e 0x4ec0e7400f8002))) (q (q (w 0x4600e80030002 0x37d4005cc1d0015 0x460028011001e 0x1af4465856504b5) (w 0xc30c863b0f52 0x2b400880090026 0x5600780050002 0x1aec195846d0059)) (q (w 0x1e744a987a90e36 0xacc00086190c76 0x3c4dc80ad068e 0x1e7c00880150566) (w 0x400186190c76 0x263c0004015800a 0x47c00540198006 0x96c00c88cb0017))))) (q (q (q (w 0x40048013000a 0x222004c00f0022 0x1aec19583b9058e 0x1e744a982010a22) (w 0x1ea438d8a750566 0x87c00086190c76 0x4400480150006 0x4c00583468027)) (q (w 0x1400482b31372 0xc30c863b0f3e 0x1600780110002 0x142958007002d) (w 0x23c2004c0030002 0x1429580070056 0x110c005c0030002 0x1b41a3400f8002))) (q (q (w 0xac5ab81a513e2 0x96c292852d0a32 0x4002852b0012 0x3c071800b0006) (w 0x7544014007800e 0xac41a803b003e 0xaa40568347054e 0x2c00780e3000e)) (q (w 0x14ac296800904b6 0x340018001000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h63 h64 h74 h76 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3952 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1169 85),(R u100 Z2054 100),(R u121 Z2937 121)⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,(R Z1390 u92 92),Z2382,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z785,Z4134,Z785,Z785⟩,(R Z1627 u28 28),(R Z2615 u59 59),Z3575⟩,⟨Z989,(R u101 Z1890 101),Z2790,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,(R (R u106 Z2164 106) u108 108),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z546 76),Z4051,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1510,Z2413,(R Z3315 u127 127)⟩,⟨⟨Z823,Z4152,Z823,Z823⟩,(R Z1654 u92 92),Z2652,Z3635⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),(R u63 Z2814 63),Z3860⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3990,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1226,(R Z2221 u108 108),(R Z3100 u92 92)⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,(R (R Z1551 u78 78) u90 90),(R u44 Z2448 44),Z3351⟩,⟨Z901,(R u106 (R u100 Z1749 100) 106),(R u100 Z2683 100),Z3719⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),(R Z2884 u64 64),Z3882⟩⟩,⟨⟨⟨Z333,Z4011,Z333,Z333⟩,(R (R Z1309 u10 10) u28 28),Z2332,(R Z3180 u64 64)⟩,⟨⟨Z755,Z4094,Z755,Z755⟩,(R u63 Z1573 63),(R u121 Z2516 121),Z3519⟩,⟨Z957,Z1810,(R u37 (R u21 Z2720 21) 37),Z3763⟩,⟨Z1129,Z2026,(R u57 Z2916 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3957 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,Z2061,(R u121 Z2941 121)⟩,⟨⟨Z405,(R Z4036 u90 90),Z405,Z405⟩,(R u21 Z1449 21),Z2389,Z3301⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,(R (R Z1631 u28 28) u64 64),(R Z2620 u59 59),Z3591⟩,⟨(R Z1013 u28 28),(R u101 Z1895 101),Z2794,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1206,(R u44 Z2175 44),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,Z1514,Z2426,Z3321⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4157,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1658 u92 92),Z2660,Z3644⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),Z2829,Z3864⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3998,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1230,(R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4076,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,Z1558,Z2465,Z3465⟩,⟨Z922,Z1765,(R u100 Z2687 100),Z3730⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),Z2901,Z3886⟩⟩,⟨⟨⟨Z343,(R Z4017 u90 90),Z343,Z343⟩,(R Z1313 u10 10),Z2344,(R Z3184 u64 64)⟩,⟨⟨Z768,Z4098,Z768,Z768⟩,Z1584,Z2563,Z3525⟩,⟨Z968,(R u100 Z1850 100),(R u101 (R u85 Z2746 85) 101),Z3778⟩,⟨(R u21 Z1133 21),(R Z2034 u36 36),(R u57 Z2925 57),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3962,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1190,(R u57 Z2083 57),(R u121 Z2945 121)⟩,⟨⟨Z525,(R Z4042 u90 90),Z525,Z525⟩,(R u85 Z1481 85),(R u63 Z2394 63),Z3305⟩,⟨⟨(R u76 Z809 76),Z4143,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1640,Z2643,Z3610⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),Z2798,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,Z2188,(R u121 Z3029 121)⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4061,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,Z1518,(R Z2433 u127 127),Z3328⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4163,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2675,Z3663⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),(R Z2853 u127 127),Z3874⟩⟩,⟨⟨⟨Z247,Z4002,Z247,Z247⟩,(R u57 Z1239 57),Z2299,(R u57 Z3112 57)⟩,⟨⟨(R Z697 u10 10),Z4085,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u63 Z1562 63),Z2477,Z3500⟩,⟨Z936,(R u100 Z1796 100),Z2691,Z3742⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z2905,Z3899⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4021,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2356 106),Z3205⟩,⟨⟨Z773,Z4125,Z773,Z773⟩,Z1596,Z2579,Z3563⟩,⟨Z972,(R (R u100 Z1865 100) u108 108),Z2766,Z3786⟩,⟨(R u21 Z1143 21),Z2045,(R (R u57 Z2929 57) u59 59),(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3966,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,(R u121 Z2102 121),(R u57 Z2950 57)⟩,⟨⟨Z532,(R Z4046 u90 90),Z532,Z532⟩,Z1500,(R u63 Z2402 63),Z3309⟩,⟨⟨Z813,Z4148,Z813,Z813⟩,Z1647,Z2647,Z3617⟩,⟨Z1034,(R u37 Z1908 37),Z2806,Z3841⟩⟩,⟨⟨⟨Z153,Z3985,Z153,Z153⟩,Z1222,(R Z2217 u108 108),Z3052⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4066,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1525,Z2437,Z3335⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u100 Z2679 100),Z3689⟩,⟨(R u85 Z1073 85),(R u37 Z1960 37),Z2863,Z3878⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4007,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u57 Z1251 57),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨Z747,Z4089,Z747,Z747⟩,(R u63 Z1569 63),(R Z2486 u108 108),Z3509⟩,⟨Z945,(R u100 Z1800 100),Z2700,Z3758⟩,⟨(R u85 Z1110 85),Z2011,Z2909,Z3903⟩⟩,⟨⟨⟨Z370,Z4027,Z370,Z370⟩,(R Z1367 u59 59),(R u106 Z2367 106),Z3209⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1606,Z2591,Z3569⟩,⟨Z983,(R (R u100 Z1869 100) u108 108),Z2771,Z3792⟩,⟨(R u85 Z1157 85),(R u100 Z2049 100),(R u121 Z2933 121),(R Z3946 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3953 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1170 85),(R u100 Z2055 100),(R u121 Z2938 121)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R Z1391 u92 92),(R u63 Z2385 63),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z786,Z4135,Z786,Z786⟩,(R (R Z1628 u28 28) u64 64),(R Z2616 u59 59),Z3577⟩,⟨Z990,(R u101 Z1891 101),Z2791,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2170,(R u121 Z2974 121)⟩,⟨⟨(R u76 Z547 76),Z4052,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1511,Z2415,Z3316⟩,⟨⟨(R Z827 u78 78),Z4154,(R Z827 u78 78),(R Z827 u78 78)⟩,(R Z1655 u92 92),Z2654,Z3639⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),(R u63 Z2815 63),Z3861⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3991,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1227,(R u44 Z2229 44),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R Z643 u5 5),Z4073,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1553,(R u44 Z2453 44),Z3408⟩,⟨Z903,(R u100 Z1750 100),Z2684,Z3721⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R Z2885 u64 64),Z3883⟩⟩,⟨⟨⟨Z334,Z4012,Z334,Z334⟩,(R Z1310 u28 28),Z2333,(R Z3181 u64 64)⟩,⟨⟨Z758,Z4095,Z758,Z758⟩,Z1574,Z2541,Z3521⟩,⟨Z959,Z1811,(R u101 (R u85 Z2736 85) 101),Z3764⟩,⟨(R u21 Z1130 21),Z2027,(R u57 Z2918 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z3958 u78 78),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1187,Z2064,(R u121 Z2942 121)⟩,⟨⟨(R Z429 u10 10),(R Z4037 u90 90),(R Z429 u10 10),(R Z429 u10 10)⟩,(R u21 Z1458 21),(R u63 Z2390 63),Z3302⟩,⟨⟨Z793,Z4139,Z793,Z793⟩,(R (R Z1632 u28 28) u64 64),Z2630,Z3596⟩,⟨(R Z1014 u28 28),(R u101 Z1896 101),Z2795,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,(R u44 Z2177 44),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,Z1515,(R Z2429 u127 127),Z3322⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4158,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1659,Z2662,Z3645⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),Z2838,Z3866⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3999,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1231,Z2276,Z3105⟩,⟨⟨Z681,Z4077,Z681,Z681⟩,Z1559,Z2469,Z3467⟩,⟨(R (R Z930 u66 66) u90 90),Z1782,Z2688,Z3732⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z2902,(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z344,Z4018,Z344,Z344⟩,(R (R Z1314 u10 10) u28 28),Z2345,Z3187⟩,⟨⟨Z770,Z4099,Z770,Z770⟩,Z1585,Z2565,Z3540⟩,⟨Z969,(R u100 Z1854 100),Z2753,Z3780⟩,⟨(R u21 Z1140 21),(R u100 Z2042 100),(R u57 Z2926 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3963,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1193,(R Z2086 u42 42),Z2946⟩,⟨⟨Z528,(R Z4043 u90 90),Z528,Z528⟩,(R u85 Z1484 85),(R u63 Z2398 63),Z3306⟩,⟨⟨(R u76 Z810 76),Z4144,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1641,Z2644,Z3614⟩,⟨Z1019,Z1905,Z2802,Z3833⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,Z1218,(R Z2196 u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4062,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,Z1519,(R Z2434 u127 127),Z3330⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4165,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100),Z3665⟩,⟨(R u85 Z1066 85),Z1957,(R Z2856 u127 127),Z3875⟩⟩,⟨⟨⟨Z261,Z4003,Z261,Z261⟩,(R u57 Z1242 57),(R u101 Z2304 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z724,Z4086,Z724,Z724⟩,(R u63 Z1563 63),(R Z2482 u108 108),Z3501⟩,⟨Z941,(R u100 Z1797 100),(R u100 Z2692 100),Z3745⟩,⟨(R u85 Z1107 85),(R u101 Z1999 101),Z2906,Z3900⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4024,(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R Z1364 u28 28) u59 59),Z2358,Z3206⟩,⟨⟨Z774,Z4126,Z774,Z774⟩,(R Z1601 u127 127),Z2588,Z3564⟩,⟨Z979,(R (R u100 Z1866 100) u108 108),Z2767,Z3787⟩,⟨(R u21 Z1144 21),Z2046,(R u121 Z2930 121),(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3967,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,(R u106 (R u74 Z2150 74) 106),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z543 76),(R Z4047 u90 90),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1501,Z2404,Z3310⟩,⟨⟨(R u76 Z820 76),Z4149,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1648,Z2648,Z3619⟩,⟨(R Z1036 u92 92),(R u37 Z1909 37),(R u63 Z2811 63),Z3854⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3986,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1223,(R Z2218 u108 108),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,Z1530,Z2439,Z3337⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2680,Z3690⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z2866,Z3879⟩⟩,⟨⟨⟨Z308,Z4008,Z308,Z308⟩,(R u121 Z1274 121),(R u101 Z2322 101),(R u121 Z3138 121)⟩,⟨⟨Z748,Z4090,Z748,Z748⟩,Z1570,(R Z2487 u108 108),Z3512⟩,⟨Z946,(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37),Z3759⟩,⟨(R u85 Z1111 85),Z2019,Z2910,Z3905⟩⟩,⟨⟨⟨Z372,Z4028,Z372,Z372⟩,Z1379,Z2369,Z3210⟩,⟨⟨Z779,Z4130,Z779,Z779⟩,Z1608,Z2592,Z3570⟩,⟨Z984,(R (R u100 Z1870 100) u108 108),Z2776,Z3810⟩,⟨(R u85 Z1158 85),(R u100 Z2050 100),(R u121 Z2934 121),(R Z3947 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3954 u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1171 85),(R u100 Z2056 100),(R u121 Z2939 121)⟩,⟨⟨Z403,(R Z4034 u90 90),Z403,Z403⟩,(R Z1392 u92 92),Z2387,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,(R (R Z1629 u28 28) u64 64),(R Z2618 u59 59),Z3578⟩,⟨Z995,(R u101 Z1892 101),Z2792,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1203,(R u44 Z2172 44),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u76 Z548 76),Z4055,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1512,Z2417,Z3317⟩,⟨⟨Z830,Z4155,Z830,Z830⟩,Z1656,Z2656,Z3641⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R u63 Z2823 63),Z3862⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3992,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1228,(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z4074,(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,Z1556,(R Z2459 u64 64),Z3445⟩,⟨Z906,(R u106 (R u100 Z1752 100) 106),(R u100 Z2685 100),Z3722⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),Z2888,Z3884⟩⟩,⟨⟨⟨Z335,Z4013,Z335,Z335⟩,(R (R Z1311 u10 10) u28 28),Z2339,(R Z3182 u64 64)⟩,⟨⟨Z760,Z4096,Z760,Z760⟩,Z1580,Z2554,Z3522⟩,⟨Z962,Z1817,(R u101 (R u85 Z2742 85) 101),Z3775⟩,⟨(R u21 Z1131 21),Z2031,(R u57 Z2923 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3959 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1188,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨Z512,(R Z4040 u90 90),Z512,Z512⟩,Z1470,Z2391,Z3303⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,Z1634,Z2641,Z3602⟩,⟨(R Z1015 u28 28),(R u101 Z1898 101),Z2796,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R u44 Z2179 44),(R u121 Z3027 121)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,Z1516,(R Z2431 u127 127),Z3325⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4159,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2665,Z3649⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),Z2839,Z3868⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4000,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1232,(R u37 Z2278 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z687,Z4083,Z687,Z687⟩,(R u63 Z1560 63),Z2471,Z3488⟩,⟨(R (R Z933 u66 66) u90 90),Z1785,(R u100 Z2689 100),Z3737⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z2903,Z3897⟩⟩,⟨⟨⟨Z346,Z4019,Z346,Z346⟩,Z1341,Z2349,Z3203⟩,⟨⟨Z771,Z4100,Z771,Z771⟩,Z1587,Z2566,Z3545⟩,⟨Z970,(R u100 Z1856 100),Z2764,Z3783⟩,⟨(R u21 Z1141 21),(R u100 Z2043 100),(R u57 Z2927 57),(R Z3940 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3964 u90 90),Z88,Z88⟩,Z1194,(R u121 (R u106 Z2093 106) 121),(R u57 Z2947 57)⟩,⟨⟨Z529,(R Z4044 u90 90),Z529,Z529⟩,(R u85 Z1487 85),(R u63 Z2399 63),Z3307⟩,⟨⟨Z811,Z4145,Z811,Z811⟩,Z1642,Z2645,Z3615⟩,⟨Z1021,(R u37 Z1906 37),Z2803,Z3835⟩⟩,⟨⟨⟨Z141,(R Z3983 u90 90),Z141,Z141⟩,Z1219,Z2211,(R u121 Z3040 121)⟩,⟨⟨(R u76 Z596 76),Z4063,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1520,Z2435,Z3331⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2677,Z3668⟩,⟨(R u85 Z1068 85),Z1958,(R Z2858 u127 127),Z3876⟩⟩,⟨⟨⟨Z262,Z4004,Z262,Z262⟩,(R u57 Z1245 57),(R u101 Z2311 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z728,Z4087,Z728,Z728⟩,Z1565,(R Z2483 u108 108),Z3505⟩,⟨Z943,(R u100 Z1798 100),(R u100 Z2693 100),Z3752⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),Z2907,(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4025,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2361 106),Z3207⟩,⟨⟨Z775,Z4127,Z775,Z775⟩,(R Z1603 u127 127),Z2589,Z3566⟩,⟨Z980,(R u100 Z1867 100),Z2768,Z3789⟩,⟨Z1154,Z2047,(R u121 Z2931 121),(R (R Z3944 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3968,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R u106 (R u74 Z2152 74) 106),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z544 76),(R Z4048 u90 90),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1506,Z2409,(R Z3312 u127 127)⟩,⟨⟨(R u76 Z821 76),Z4150,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1652,Z2649,Z3620⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z2812,Z3858⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3987,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1224,(R Z2219 u108 108),Z3083⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1541,(R u44 Z2442 44),Z3339⟩,⟨Z897,Z1712,(R u100 Z2681 100),Z3701⟩,⟨Z1076,(R u37 Z1969 37),(R Z2880 u64 64),Z3880⟩⟩,⟨⟨⟨Z331,Z4009,Z331,Z331⟩,(R (R Z1282 u73 73) u90 90),Z2325,Z3158⟩,⟨⟨Z749,Z4092,Z749,Z749⟩,(R u63 Z1571 63),Z2488,Z3515⟩,⟨Z954,Z1808,(R u37 (R u21 Z2716 21) 37),Z3761⟩,⟨(R u85 Z1112 85),Z2020,Z2911,Z3908⟩⟩,⟨⟨⟨Z399,Z4029,Z399,Z399⟩,(R Z1388 u92 92),(R u106 Z2372 106),(R u63 Z3231 63)⟩,⟨⟨Z780,Z4131,Z780,Z780⟩,Z1609,Z2593,Z3572⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z2777,Z3816⟩,⟨(R u85 Z1166 85),Z2051,(R u121 Z2935 121),(R Z3948 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3956 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,Z2057,(R u121 Z2940 121)⟩,⟨⟨Z404,(R Z4035 u90 90),Z404,Z404⟩,Z1393,(R u63 Z2388 63),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,(R Z1630 u64 64),(R Z2619 u59 59),Z3579⟩,⟨(R Z1011 u28 28),(R u101 Z1894 101),Z2793,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1205,(R u44 Z2174 44),(R u121 Z2977 121)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,Z1513,Z2421,Z3318⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4156,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1657 u92 92),Z2658,Z3642⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u63 Z2824 63),Z3863⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3997,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1229,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z4075,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,(R u63 Z1557 63),Z2464,Z3458⟩,⟨Z908,(R u106 Z1755 106),Z2686,Z3724⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),Z2893,Z3885⟩⟩,⟨⟨⟨Z336,Z4014,Z336,Z336⟩,(R (R Z1312 u10 10) u28 28),Z2343,Z3183⟩,⟨⟨Z764,Z4097,Z764,Z764⟩,Z1582,Z2562,Z3524⟩,⟨Z967,(R u100 Z1848 100),(R u101 (R u85 Z2745 85) 101),Z3776⟩,⟨(R u21 Z1132 21),(R Z2033 u36 36),(R u57 Z2924 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3961,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨Z524,(R Z4041 u90 90),Z524,Z524⟩,(R u85 Z1475 85),(R u63 Z2392 63),Z3304⟩,⟨⟨(R u76 Z808 76),Z4142,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1635,Z2642,Z3608⟩,⟨Z1016,(R u101 Z1901 101),Z2797,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,Z2181,(R u121 Z3028 121)⟩,⟨⟨(R Z564 u73 73),Z4060,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1517,(R Z2432 u127 127),Z3327⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4162,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2674,Z3661⟩,⟨(R u85 Z1064 85),(R u101 Z1940 101),Z2842,Z3873⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4001,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1235,(R u37 Z2281 37),(R u57 Z3111 57)⟩,⟨⟨(R Z694 u10 10),Z4084,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1561,Z2476,Z3491⟩,⟨(R (R Z934 u66 66) u90 90),(R Z1787 u36 36),(R u100 Z2690 100),Z3739⟩,⟨(R u85 Z1105 85),(R u101 Z1997 101),Z2904,Z3898⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4020,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1358,(R Z2351 u42 42),Z3204⟩,⟨⟨Z772,Z4124,Z772,Z772⟩,Z1591,Z2567,Z3546⟩,⟨Z971,(R u100 Z1857 100),Z2765,Z3784⟩,⟨(R u21 Z1142 21),(R u100 Z2044 100),(R u57 Z2928 57),(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3965,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,(R u121 (R u106 Z2096 106) 121),(R u57 Z2948 57)⟩,⟨⟨Z531,(R Z4045 u90 90),Z531,Z531⟩,Z1496,(R u63 Z2401 63),Z3308⟩,⟨⟨Z812,Z4146,Z812,Z812⟩,Z1646,Z2646,Z3616⟩,⟨Z1022,(R u37 Z1907 37),Z2804,Z3839⟩⟩,⟨⟨⟨Z147,(R Z3984 u90 90),Z147,Z147⟩,Z1221,Z2213,(R u121 Z3041 121)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4065,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,Z1524,(R u44 Z2436 44),Z3333⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2678,Z3670⟩,⟨(R u85 Z1069 85),(R u37 Z1959 37),Z2859,Z3877⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4006,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R u57 Z1248 57),(R u101 Z2313 101),(R u57 Z3124 57)⟩,⟨⟨Z736,Z4088,Z736,Z736⟩,(R u63 Z1566 63),(R Z2484 u108 108),Z3508⟩,⟨Z944,(R u100 Z1799 100),Z2695,Z3756⟩,⟨(R u85 Z1109 85),Z2009,Z2908,Z3902⟩⟩,⟨⟨⟨Z353,Z4026,Z353,Z353⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2366 106),Z3208⟩,⟨⟨Z776,Z4128,Z776,Z776⟩,(R Z1605 u127 127),Z2590,Z3568⟩,⟨Z982,(R (R u100 Z1868 100) u108 108),Z2770,Z3791⟩,⟨(R u85 Z1156 85),(R u100 Z2048 100),(R u121 Z2932 121),(R Z3945 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3971,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1200,(R u106 (R u74 Z2161 74) 106),(R u57 Z2955 57)⟩,⟨⟨(R u76 Z545 76),Z4050,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1507,Z2412,(R Z3314 u127 127)⟩,⟨⟨(R u76 Z822 76),Z4151,(R u76 Z822 76),(R u76 Z822 76)⟩,(R Z1653 u92 92),Z2651,Z3633⟩,⟨(R Z1039 u92 92),(R u37 Z1911 37),Z2813,Z3859⟩⟩,⟨⟨⟨Z173,Z3988,Z173,Z173⟩,Z1225,(R Z2220 u108 108),(R Z3099 u108 108)⟩,⟨⟨Z621,Z4071,Z621,Z621⟩,(R (R Z1547 u78 78) u90 90),(R u44 Z2446 44),Z3341⟩,⟨Z898,(R (R Z1734 u36 36) u42 42),Z2682,Z3716⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R Z2881 u64 64),Z3881⟩⟩,⟨⟨⟨Z332,Z4010,Z332,Z332⟩,Z1293,Z2329,(R Z3179 u64 64)⟩,⟨⟨Z753,Z4093,Z753,Z753⟩,(R u63 Z1572 63),(R u57 Z2490 57),Z3517⟩,⟨Z956,Z1809,(R u37 (R u21 Z2719 21) 37),Z3762⟩,⟨Z1128,Z2025,(R u57 Z2915 57),Z3909⟩⟩,⟨⟨⟨Z400,Z4030,Z400,Z400⟩,(R Z1389 u92 92),(R Z2379 u78 78),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,Z1614,Z2594,Z3574⟩,⟨Z988,(R u101 Z1889 101),Z2778,Z3817⟩,⟨(R u85 Z1168 85),Z2052,(R u121 Z2936 121),(R Z3951 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
