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
private def s2693902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15369543813) (lf 141304224751809) (lf 9518817198302440767492)) (node (lf 1482901) (lf 1794259) (lf 92368640737296) (lf 1482901)) (node (lf 1351843) (lf 12986944728738600452128) (lf 98967321215016) (lf 1351843)) (node (lf 170428463505446) (lf 8855504637150434525356) (lf 126458199326806) (lf 170428463505446))) (node (node (lf 11074183301) (lf 127557309087940) (lf 3178761) (lf 11074183301)) (node (lf 14429905047) (lf 1108007568553951430) (lf 117658213859356) (lf 14429905047)) (node (lf 30239724216359) (lf 1612345848116068390) (lf 13087703092) (lf 30239724216359)) (node (lf 1116998272919437480) (lf 141303419363537) (lf 138553766936676) (lf 1116998272919437480))) (node (node (lf 9731907719) (lf 15906513101) (lf 3440961) (lf 9731907719)) (node (lf 981886983952629915) (lf 139103322218715) (lf 123155906297886) (lf 981886983952629915)) (node (lf 1925293) (lf 62129454227497) (lf 126456051843126) (lf 1925293)) (node (lf 139100905971869) (lf 1024121) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7674638256168252850312) (lf 14966972559) (lf 3457383) (lf 7674638256168252850312)) (node (lf 53330676293661) (lf 6510338079) (lf 14362001443) (lf 53330676293661)) (node (lf 8781505959783715618958) (lf 16712016041) (lf 14362894422) (lf 8781505959783715618958)) (node (lf 1441187619047604256) (lf 16980598971) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 1204359) (lf 13893165191) (lf 141303956119745) (lf 1204359)) (node (lf 1237015) (lf 14832672917) (lf 131951059927056) (lf 1237015)) (node (lf 29140078370853) (lf 1153045214564843680) (lf 13087604776) (lf 29140078370853)) (node (lf 9076653868811560468630) (lf 7584211047) (lf 138552827412566) (lf 9076653868811560468630))) (node (node (lf 9597689991) (lf 127557309071496) (lf 3424553) (lf 9597689991)) (node (lf 118208171532423) (lf 1108007568553853078) (lf 131951865233436) (lf 118208171532423)) (node (lf 6715398561535624495238) (lf 9076870068535266394310) (lf 126455917625396) (lf 6715398561535624495238)) (node (lf 35738222026805) (lf 8892402629997261095088) (lf 16108052592) (lf 35738222026805))) (node (node (lf 9731907717) (lf 15906611405) (lf 3293515) (lf 9731907717)) (node (lf 8117288054694580748428) (lf 16980386013) (lf 138549069316126) (lf 8117288054694580748428)) (node (lf 1053944579064430754) (lf 136904835916005) (lf 138550679928886) (lf 1053944579064430754)) (node (lf 4362592311) (lf 1024053) (lf 4362592311) (lf 4362592311))) (node (node (lf 10403111059) (lf 14027448465) (lf 3482023) (lf 10403111059)) (node (lf 10805829777) (lf 123710025195679) (lf 15301640227) (lf 10805829777)) (node (lf 62126769446953) (lf 1925347) (lf 15302418532) (lf 62126769446953)) (node (lf 1614019) (lf 139104127525053) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597587) (lf 127008023109831) (lf 3162371) (lf 1597587)) (node (lf 10671546515) (lf 120960373522580) (lf 10469269532) (lf 10671546515)) (node (lf 125905424130181) (lf 130307497435301) (lf 126455112319016) (lf 125905424130181)) (node (lf 1581237) (lf 131407143362735) (lf 15772418144) (lf 1581237))) (node (node (lf 10134610055) (lf 1794253) (lf 3309867) (lf 10134610055)) (node (lf 1237129) (lf 14967087323) (lf 10940039198) (lf 1237129)) (node (lf 10920940892388331929636) (lf 9076870068535266164902) (lf 136351522422836) (lf 10920940892388331929636)) (node (lf 68723839311925) (lf 2023635) (lf 136355548954736) (lf 68723839311925))) (node (node (lf 1384585) (lf 6376005711) (lf 3227993) (lf 1384585)) (node (lf 8191075032088930599054) (lf 139103322218653) (lf 12080930868) (lf 8191075032088930599054)) (node (lf 15906349229) (lf 16712016103) (lf 123158187999296) (lf 15906349229)) (node (lf 4228309039) (lf 16712130743) (lf 4228309039) (lf 4228309039))) (node (node (lf 10537312403) (lf 14027432081) (lf 3359103) (lf 10537312403)) (node (lf 15100813469) (lf 122610245099679) (lf 1925155) (lf 15100813469)) (node (lf 12148170899) (lf 68727060930605) (lf 16107044931) (lf 12148170899)) (node (lf 1679557) (lf 1139548160517701820) (lf 1679557) (lf 1679557)))) (node (node (node (lf 11074084997) (lf 8486466157489704943750) (lf 3293443) (lf 11074084997)) (node (lf 12282224791) (lf 6376054807) (lf 100066027552796) (lf 12282224791)) (node (lf 6641602578041397330052) (lf 1062975421309026468) (lf 138549740404776) (lf 6641602578041397330052)) (node (lf 2039989) (lf 13577312605488510795824) (lf 126459138850916) (lf 2039989))) (node (node (lf 13356032135) (lf 1053962173398220994) (lf 3424567) (lf 13356032135)) (node (lf 1269787) (lf 16846119067) (lf 105563719991326) (lf 1269787)) (node (lf 11342749833) (lf 57731273498665) (lf 13087719478) (lf 11342749833)) (node (lf 139100906021045) (lf 2056371) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 918828892453707908) (lf 14966972615) (lf 3514795) (lf 918828892453707908)) (node (lf 35736342749201) (lf 9298167940976811278492) (lf 12886237248) (lf 35736342749201)) (node (lf 11745419407) (lf 136904835899561) (lf 131954281152576) (lf 11745419407)) (node (lf 864796144030826654) (lf 17249018103) (lf 864796144030826654) (lf 864796144030826654))) (node (node (lf 12147925139) (lf 16174948497) (lf 3506559) (lf 12147925139)) (node (lf 8265006124671624773776) (lf 1008928926440472734) (lf 16643981347) (lf 8265006124671624773776)) (node (lf 12685058197) (lf 139104396091565) (lf 16912449603) (lf 12685058197)) (node (lf 15369543813) (lf 25636356158) (lf 15369543813) (lf 15369543813))))) (node (node (node (node (lf 1106053) (lf 1630279) (lf 141304224686305) (lf 1106053)) (node (lf 10537312389) (lf 1728659) (lf 98965710602256) (lf 10537312389)) (node (lf 1368227) (lf 1153045214564942032) (lf 100066832859176) (lf 1368227)) (node (lf 170428463505430) (lf 9298240007368015970476) (lf 15772336214) (lf 170428463505430))) (node (node (lf 13221666949) (lf 114362498449544) (lf 3522847) (lf 13221666949)) (node (lf 100615985488019) (lf 999917328870719638) (lf 123155772080156) (lf 100615985488019)) (node (lf 30239321546759) (lf 13208364209916567142438) (lf 117659824472116) (lf 30239321546759)) (node (lf 12685107355) (lf 132507057856689) (lf 15772467302) (lf 12685107355))) (node (node (lf 9731907719) (lf 14832738501) (lf 3473729) (lf 9731907719)) (node (lf 981886983818403986) (lf 16980353243) (lf 125354929586206) (lf 981886983818403986)) (node (lf 1433763) (lf 66527500738601) (lf 15772074038) (lf 1433763)) (node (lf 9298023808194401697964) (lf 991333) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 7674638256168252833928) (lf 1712209) (lf 3539303) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 6376087639) (lf 14362632278) (lf 53330676293649)) (node (lf 1450033) (lf 9150666052579048063144) (lf 15033172035) (lf 1450033)) (node (lf 1441187618913386528) (lf 2072701) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 1335431) (lf 15503909063) (lf 141303419248833) (lf 1335431)) (node (lf 47832446984211) (lf 14765670596) (lf 136349106503696) (lf 47832446984211)) (node (lf 55528894308389) (lf 1153045214430625952) (lf 117659019165736) (lf 55528894308389)) (node (lf 1499317) (lf 132507192058063) (lf 125359358771296) (lf 1499317))) (node (node (lf 10134560903) (lf 12175328519692063703106) (lf 3457321) (lf 10134560903)) (node (lf 7896026205551422750854) (lf 9076798001593970114710) (lf 136349911810076) (lf 7896026205551422750854)) (node (lf 8486322024707362447522) (lf 9076870068535266394278) (lf 12080472116) (lf 8486322024707362447522)) (node (lf 68723839311931) (lf 9445818464106941382832) (lf 16643981419) (lf 68723839311931))) (node (node (lf 1122437) (lf 14832738445) (lf 3424599) (lf 1122437)) (node (lf 8117414157133615939732) (lf 15101304989) (lf 11274616867) (lf 8117414157133615939732)) (node (lf 12684992677) (lf 15638257893) (lf 12885450816) (lf 12684992677)) (node (lf 4362592303) (lf 827445) (lf 4362592303) (lf 4362592303))) (node (node (lf 14161240211) (lf 132506252353743) (lf 3539313) (lf 14161240211)) (node (lf 15100813471) (lf 123710025162959) (lf 15302156388) (lf 15100813471)) (node (lf 62125695639569) (lf 2056427) (lf 15435874371) (lf 62125695639569)) (node (lf 1630403) (lf 1153060609606910172) (lf 1630403) (lf 1630403)))) (node (node (node (lf 873787397950718084) (lf 118211393151111) (lf 3187075) (lf 873787397950718084)) (node (lf 12282159251) (lf 14765555860) (lf 10940022812) (lf 12282159251)) (node (lf 125906229502117) (lf 1062977070778040516) (lf 15771959336) (lf 125906229502117)) (node (lf 16711688373) (lf 1080995317913600174) (lf 131956428636256) (lf 16711688373))) (node (node (lf 13355835527) (lf 1695939) (lf 3375413) (lf 13355835527)) (node (lf 1319061) (lf 14832853147) (lf 92369580261406) (lf 1319061)) (node (lf 10920940888539839889416) (lf 9076870067985174806694) (lf 138550545711156) (lf 10920940888539839889416)) (node (lf 68723839311917) (lf 2023603) (lf 138554572243056) (lf 68723839311917))) (node (node (lf 112710479093893) (lf 14027448519) (lf 3318163) (lf 112710479093893)) (node (lf 8191210140627843072142) (lf 16980353229) (lf 12214255651) (lf 8191210140627843072142)) (node (lf 15906218125) (lf 136905372803301) (lf 125357211287616) (lf 15906218125)) (node (lf 4228309023) (lf 16577781975) (lf 4228309023) (lf 4228309023))) (node (node (lf 12147925139) (lf 132506252353741) (lf 3383707) (lf 12147925139)) (node (lf 12953329809) (lf 122609976598687) (lf 1925283) (lf 12953329809)) (node (lf 1482805) (lf 139104396091621) (lf 16107724912) (lf 1482805)) (node (lf 15369609413) (lf 1153060608667254972) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 13221568645) (lf 14027382981) (lf 3449251) (lf 13221568645)) (node (lf 14429708439) (lf 5839052823) (lf 105563585773596) (lf 14429708439)) (node (lf 8412526040113757855906) (lf 1062977070777794724) (lf 100067638165556) (lf 8412526040113757855906)) (node (lf 1581225) (lf 13577312605488242360368) (lf 15772450916) (lf 1581225))) (node (node (lf 7305658333200028598407) (lf 7315529805) (lf 3473719) (lf 7305658333200028598407)) (node (lf 87421711769747) (lf 9224371956933029675162) (lf 10603749406) (lf 87421711769747)) (node (lf 10994736881380318609442) (lf 66528037642343) (lf 117659958689846) (lf 10994736881380318609442)) (node (lf 106115557138605) (lf 1859795) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 113809185431687) (lf 16040714439) (lf 3539297) (lf 113809185431687)) (node (lf 53330676293663) (lf 1826911) (lf 1597475) (lf 53330676293663)) (node (lf 16040452263) (lf 15638241449) (lf 136352327729216) (lf 16040452263)) (node (lf 1581121) (lf 17249018089) (lf 1581121) (lf 1581121))) (node (node (lf 10537312389) (lf 132506252353681) (lf 3539327) (lf 10537312389)) (node (lf 1335331) (lf 1004422578034032798) (lf 16644333688) (lf 1335331)) (node (lf 12148056213) (lf 139104127590605) (lf 16913031292) (lf 12148056213)) (node (lf 15369609413) (lf 210014103650366) (lf 15369609413) (lf 15369609413))))) (node (node (node (node (lf 1335429) (lf 14430101703) (lf 141304224555201) (lf 1335429)) (node (lf 12147990677) (lf 14698602707) (lf 105562780467216) (lf 12147990677)) (node (lf 1859747) (lf 1013431976714698912) (lf 105564391079976) (lf 1859747)) (node (lf 170427993604118) (lf 9298226494919463764140) (lf 131955757547606) (lf 170427993604118))) (node (node (lf 13221798021) (lf 127556637982856) (lf 3227941) (lf 13221798021)) (node (lf 118208171532435) (lf 1108007568553951382) (lf 125354795368476) (lf 118208171532435)) (node (lf 56628540153895) (lf 128108608413863) (lf 123157382692916) (lf 56628540153895)) (node (lf 12819325083) (lf 141303419314353) (lf 136354877866086) (lf 12819325083))) (node (node (lf 1122439) (lf 15906480325) (lf 3522881) (lf 1122439)) (node (lf 1286173) (lf 14832853149) (lf 126454441230366) (lf 1286173)) (node (lf 1532079) (lf 66528037642281) (lf 131953610063926) (lf 1532079)) (node (lf 1564735) (lf 991285) (lf 1564735) (lf 1564735))) (node (node (lf 10134659219) (lf 15101206735) (lf 3375473) (lf 10134659219)) (node (lf 10805829789) (lf 6376054815) (lf 15033172003) (lf 10805829789)) (node (lf 35737416622121) (lf 1941739) (lf 15033983072) (lf 35737416622121)) (node (lf 1597507) (lf 141304224653533) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1597575) (lf 14430036103) (lf 1157563658807279808) (lf 1597575)) (node (lf 47832447049751) (lf 14765670548) (lf 138548129792016) (lf 47832447049751)) (node (lf 88255274378863047984037892) (lf 15504023779) (lf 123156577386536) (lf 88255274378863047984037892)) (node (lf 1581239) (lf 132507192058031) (lf 126458870415456) (lf 1581239))) (node (node (lf 11208302727) (lf 1695949) (lf 3522857) (lf 11208302727)) (node (lf 1237141) (lf 8120967255) (lf 138548935098396) (lf 1237141)) (node (lf 1384489) (lf 8781695141208057757862) (lf 15772057652) (lf 1384489)) (node (lf 35738221977645) (lf 2056439) (lf 16644923512) (lf 35738221977645))) (node (node (lf 1187977) (lf 15906480269) (lf 3490135) (lf 1187977)) (node (lf 8117414157133615890572) (lf 139103322218701) (lf 11275624488) (lf 8117414157133615890572)) (node (lf 11611185293) (lf 136905372803303) (lf 13087801408) (lf 11611185293)) (node (lf 4362592287) (lf 16712130791) (lf 4362592287) (lf 4362592287))) (node (node (lf 7748434236364146507923) (lf 15101206733) (lf 3252619) (lf 7748434236364146507923)) (node (lf 123708011454623) (lf 123710025162911) (lf 15435874339) (lf 123708011454623)) (node (lf 62126769446929) (lf 1941613) (lf 15436636262) (lf 62126769446929)) (node (lf 1728707) (lf 1153060609606910140) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1089541) (lf 127007486173319) (lf 3227907) (lf 1089541)) (node (lf 14429642899) (lf 1761367) (lf 92369446043676) (lf 14429642899)) (node (lf 125905692565637) (lf 1062977070778040484) (lf 131952670539816) (lf 125905692565637)) (node (lf 1482921) (lf 1974385) (lf 136354475212896) (lf 1482921))) (node (node (lf 11208417415) (lf 1794255) (lf 3473717) (lf 11208417415)) (node (lf 1220745) (lf 14967070875) (lf 98966650126366) (lf 1220745)) (node (lf 10920940892388331929608) (lf 1908841) (lf 105565330604086) (lf 10920940892388331929608)) (node (lf 68723839311901) (lf 2056419) (lf 138555109113976) (lf 68723839311901))) (node (node (lf 918828891648401540) (lf 14966989007) (lf 3375457) (lf 918828891648401540)) (node (lf 1318945) (lf 14832738461) (lf 12215148598) (lf 1318945)) (node (lf 11879702695) (lf 16175145189) (lf 126456722931776) (lf 11879702695)) (node (lf 864796144299327662) (lf 16577650871) (lf 864796144299327662) (lf 864796144299327662))) (node (node (lf 1220755) (lf 16175079633) (lf 3441023) (lf 1220755)) (node (lf 15100813457) (lf 1008928926708973726) (lf 16107044899) (lf 15100813457)) (node (lf 1387141674136010772) (lf 132507057823949) (lf 16643981379) (lf 1387141674136010772)) (node (lf 1876165) (lf 25636487262) (lf 1876165) (lf 1876165)))) (node (node (node (lf 11074117765) (lf 13356277897) (lf 3547567) (lf 11074117765)) (node (lf 12282159239) (lf 52232641372183) (lf 10469531676) (lf 12282159239)) (node (lf 8412490009117514285188) (lf 1612349146718330950) (lf 105565196386356) (lf 8412490009117514285188)) (node (lf 2040001) (lf 13577312604388730732592) (lf 131956697071716) (lf 2040001))) (node (node (lf 1122313) (lf 14027432133) (lf 3522871) (lf 1122313)) (node (lf 837756402579759250) (lf 1810525) (lf 13087522846) (lf 837756402579759250)) (node (lf 1433773) (lf 62129454243881) (lf 123157516910646) (lf 1433773)) (node (lf 139101174472885) (lf 1859763) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 7674566190327676371080) (lf 13893165199) (lf 3359079) (lf 7674566190327676371080)) (node (lf 35736342732817) (lf 6510338135) (lf 1335363) (lf 35736342732817)) (node (lf 16040583343) (lf 16712081641) (lf 138551351017536) (lf 16040583343)) (node (lf 1441187619047702576) (lf 140754200477928) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 1286293) (lf 8855446076609906966672) (lf 9663963152) (lf 1286293)) (node (lf 303139) (lf 1843297) (lf 16912449571) (lf 303139)) (node (lf 846776247694688404) (lf 139104127590573) (lf 123159664394326) (lf 846776247694688404)) (node (lf 13758931077) (lf 141304224751857) (lf 13758931077) (lf 13758931077))))) (node (node (node (node (lf 1597573) (lf 15503843527) (lf 141303956250849) (lf 1597573)) (node (lf 12147925125) (lf 14430134419) (lf 13087408144) (lf 12147925125)) (node (lf 1351717) (lf 1153045214564941984) (lf 11274838056) (lf 1351717)) (node (lf 1396149973036613654) (lf 1957999) (lf 136353804124246) (lf 1396149973036613654))) (node (node (lf 7231862348606289805445) (lf 127557309087880) (lf 3375401) (lf 7231862348606289805445)) (node (lf 100615985488007) (lf 1108003719927611542) (lf 126454307012636) (lf 100615985488007)) (node (lf 127005338427527) (lf 131407143297191) (lf 125356405981236) (lf 127005338427527)) (node (lf 1548349) (lf 9445818464107210014928) (lf 138553901154406) (lf 1548349))) (node (node (lf 9731907717) (lf 13758931085) (lf 3547567) (lf 9731907717)) (node (lf 6936696433977169445004) (lf 15101305037) (lf 136350046027806) (lf 6936696433977169445004)) (node (lf 1925295) (lf 132506789404901) (lf 136351656640566) (lf 1925295)) (node (lf 35738356211743) (lf 1024101) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 10403094675) (lf 16174948559) (lf 3457393) (lf 10403094675)) (node (lf 123705863954589) (lf 123710025195735) (lf 15033720928) (lf 123705863954589)) (node (lf 35737416572945) (lf 1958123) (lf 15301640259) (lf 35737416572945)) (node (lf 581699) (lf 141304224522429) (lf 581699) (lf 581699)))) (node (node (node (lf 1335443) (lf 15503777927) (lf 1157561459784024256) (lf 1335443)) (node (lf 47832446984199) (lf 14094467220) (lf 86871887822876) (lf 47832446984199)) (node (lf 125905692598437) (lf 130307766132933) (lf 125355600674856) (lf 125905692598437)) (node (lf 2039991) (lf 132507191861423) (lf 15033262176) (lf 2039991))) (node (node (lf 13355786375) (lf 1679555) (lf 3244331) (lf 13355786375)) (node (lf 1319063) (lf 23086432342) (lf 10603487262) (lf 1319063)) (node (lf 10920688686960707141640) (lf 9076843046387410583718) (lf 131953475846196) (lf 10920688686960707141640)) (node (lf 35738221977629) (lf 2023651) (lf 16913358972) (lf 35738221977629))) (node (node (lf 11342585993) (lf 8707854109071898083468) (lf 3539287) (lf 11342585993)) (node (lf 86441664369572614550798358) (lf 123709890863261) (lf 12080021539) (lf 86441664369572614550798358)) (node (lf 15906218149) (lf 16175145191) (lf 117660629778496) (lf 15906218149)) (node (lf 4228341815) (lf 16712130775) (lf 4228341815) (lf 4228341815))) (node (node (lf 1220629) (lf 16174948557) (lf 3449251) (lf 1220629)) (node (lf 10805813393) (lf 123710025097375) (lf 15436374118) (lf 10805813393)) (node (lf 12282405043) (lf 68727060930661) (lf 1925187) (lf 12282405043)) (node (lf 1859779) (lf 1153060609606779068) (lf 1859779) (lf 1859779)))) (node (node (node (lf 10000343173) (lf 127008023044231) (lf 3252619) (lf 10000343173)) (node (lf 10671546503) (lf 6376054855) (lf 98966515908636) (lf 10671546503)) (node (lf 125906229436549) (lf 1044961022799544484) (lf 136350717116456) (lf 125906229436549)) (node (lf 16711590057) (lf 13577312605488510992432) (lf 138553498501216) (lf 16711590057))) (node (node (lf 13355901063) (lf 1794243) (lf 3359031) (lf 13355901063)) (node (lf 87970997764232) (lf 14698569883) (lf 100066161770526) (lf 87970997764232)) (node (lf 10920940892388331913224) (lf 62129454243941) (lf 12214362166) (lf 10920940892388331913224)) (node (lf 106115557187765) (lf 2056403) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 918828892453732493) (lf 16040730831) (lf 3473761) (lf 918828892453732493)) (node (lf 35736342749213) (lf 16980353181) (lf 12885426211) (lf 35736342749213)) (node (lf 12819226791) (lf 16712016101) (lf 15772155968) (lf 12819226791)) (node (lf 864796144299327646) (lf 2039929) (lf 864796144299327646) (lf 864796144299327646))) (node (node (lf 10537312403) (lf 15101206673) (lf 3473791) (lf 10537312403)) (node (lf 15101075617) (lf 1008928926708908190) (lf 16107462768) (lf 15101075617)) (node (lf 12685058213) (lf 139104396091597) (lf 16644595832) (lf 12685058213)) (node (lf 1613957) (lf 25636487230) (lf 1613957) (lf 1613957)))) (node (node (node (lf 13221601413) (lf 15638077639) (lf 3383707) (lf 13221601413)) (node (lf 14429642887) (lf 1540282755446259734) (lf 13087506460) (lf 14429642887)) (node (lf 1368103) (lf 1612349146718330918) (lf 12080144436) (lf 1368103)) (node (lf 2039977) (lf 132507192107241) (lf 136354743648356) (lf 2039977))) (node (node (lf 1188959098322862084) (lf 14832771277) (lf 3375425) (lf 1188959098322862084)) (node (lf 981871590655615122) (lf 15101305051) (lf 117658348077086) (lf 981871590655615122)) (node (lf 1532077) (lf 66527500754985) (lf 125356540198966) (lf 1532077)) (node (lf 139100905971885) (lf 1728691) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7674638247921714299016) (lf 16040845519) (lf 3424615) (lf 7674638247921714299016)) (node (lf 53328528777233) (lf 53332690001951) (lf 1597603) (lf 53328528777233)) (node (lf 16040452239) (lf 16175145129) (lf 14362001475) (lf 16040452239)) (node (lf 1441187619047702560) (lf 16980599003) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 1220741) (lf 1761491) (lf 10939924496) (lf 1220741)) (node (lf 319523) (lf 6510223393) (lf 16912769148) (lf 319523)) (node (lf 1499191) (lf 130307497500845) (lf 125358687682646) (lf 1499191)) (node (lf 125907840311429) (lf 141304224751841) (lf 125907840311429) (lf 125907840311429))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16de06b81c703bd 0x31a2dcc1d307f1 0x4a2ddc14b029a 0x10da2dec0450096) (w 0xb842dc45bf88e6 0x17061c483f68b73 0x8e402c805b00bd 0x106c23a83f880b7)) (q (w 0xedc146405f8896 0x60a225c3eb0837 0x11cc23845c3811a 0x24404b80128b8b) (w 0xa8c1d882a88b8f 0xaa617582050547 0x21c2e4c1f7051d 0x156c0cf85048b97))) (q (q (w 0x10041ff85508b9b 0x165c204855c8b9f 0x20414645cf8b9e 0x174e0ce85cc8ba3) (w 0x17342e9819b0a2d 0x173613a83028337 0x174e0ca81990a2d 0x175620f847107f1)) (q (w 0x83401d45d7887e 0x17661b983128077 0xd6c18945db83ea 0x177e10582a68bbb) (w 0xa2a2f0c2ed0549 0x67c29845e383e2 0xa8a2e9c5d30a02 0x7241fc45e5841a)))) (q (q (q (w 0x17a6239843e8bcf 0x11c420f843f03c1 0x17b62df843e8bd7 0xc022f7c081092d) (w 0x7c414945f185ba 0x17d621b81808be7 0xc4a2fbc2750615 0x20428045f987ca)) (q (w 0x117423984648bf7 0x17fe04085308bfb 0x1122300c37307e5 0x4ec115843108a6) (w 0x112613f828c8457 0x2da301c1c107dd 0x1f42f7460581ca 0x181e1c483fa8bdf))) (q (q (w 0x89a304c2d70519 0x4a305c225047a 0xa9a2bbc4fb0aee 0x17a4238460d841a) (w 0x17a62f583fa88e3 0x183e07880e50981 0xaea308c47308b9 0x10c409d461387be)) (q (w 0xac412182388863 0x1856184830b04b2 0x185e20f845d0639 0x25425884bd0025) (w 0x12fa258c09b013e 0x12c427185610b8e 0x12f62f681de8963 0xa4a25fc1c903bd))))) (q (q (q (q (w 0x16f40f88229047e 0x16f614082830472 0xb0c1c283a90819 0x7c40fa821b0472) (w 0x7ac2de828f051a 0x1fc03a80128437 0x2da10dc1eb0436 0x66428d4385809a)) (q (w 0x7240c043a9831e 0x10de20f84370b7b 0x12f60e484bd0301 0x171e214846f0881) (w 0x10f414f841d089d 0x40c103821a8c33 0x55419383250072 0x67c094813d028e))) (q (q (w 0x40c17e819d031e 0xc941e683dd0072 0xc960fa83168437 0xc9e06d81cd03c1) (w 0x10e623a846f0871 0xe0a30dc3f90302 0x18761898317029e 0x10a230fc1bf0291)) (q (w 0x6e430f442988de 0x187e100861c8373 0xc4a20fc41f0be9 0x6940ea45f586f6) (w 0x10320d2c0d301a2 0x116422641d583b6 0x11660248228889b 0x18861a0810b0261)))) (q (q (q (w 0x186a311c1c90c35 0x2312c2e103a6 0x10b220ac417082a 0x107421e4417883a) (w 0x4ee217813a883b 0x119a0dbc1b70291 0x10be22b842d88d2 0x221ec1690c41)) (q (w 0x10aa208c4130822 0x80418b441388d2 0x2ee05d80ca8857 0x172065c2dd0a15) (w 0x11cc213405d808e 0xeae1fe83aa88af 0xa92233c19f0a31 0x68c0e1462184fe))) (q (q (w 0x6de0dd81b68387 0xfe20ddc27f051d 0xfd2313c2e5039a 0x11bc23a46298712) (w 0xd24186832e8c57 0xbac150462d879a 0xa1417382a08c5f 0x6f42d781b68c63)) (q (w 0x18ce12d8392836f 0xc7231ac14d0199 0x8aa2fec3970bfa 0xdc40e781d105c6) (w 0xfdc1fa82510476 0x119423a839b072e 0x117422f847308de 0x8ae1c481250646)))))) (q (q (q (q (q (w 0xe5a11dc3890639 0x9b418542518712 0x18ac22f42e3859a 0xe5e234846086e3) (w 0xfd613582eb0611 0x132222bc45708b9 0xc8222ec58905ca 0xdcc1f644618406)) (q (w 0x11ce1f685ae88d3 0x34a315c02f065d 0x204147463785b6 0xa8a31dc27f0c73) (w 0x113414f463d85ce 0x59c244444d88f2 0x111c222447982d2 0x12261b883fa888b))) (q (q (w 0xa3222fc46f08bd 0xc34194446f8592 0x190600d828e8c7f 0x1216242816b0ab1) (w 0x17aa211c4470845 0x2aa223c627039a 0x4aa055c16f02e2 0x7ac10c412b8206)) (q (w 0x4a6081812882df 0xe0210cc3670725 0xd941c1438186ca 0x476080811c8707) (w 0x46a08cc1010231 0xf3c1ee411b8202 0xd9e1b386328727 0x1852086c0fd0219)))) (q (q (q (w 0x3402d45eb83d2 0x8ae19e822a80b7 0x1092000c4190001 0x11b4228441988da) (w 0x62298000884b 0x4a119c2330025 0x7a400941ed83da 0x114626d801283d3)) (q (w 0x4a0f2c1e50025 0x7bc00941eb83d6 0x8be117801283df 0x4a11bc2370025) (w 0x15a400944538a12 0x136e2a6801288db 0x4a284c57b0025 0x1584009454d8ae6))) (q (q (w 0x14e629c80128ac3 0x4a2b4c56d0025 0x148400945658aca 0x121e24380128a43) (w 0x8e2009c49f0025 0x137c11c40118022 0x1e0038238893f 0x127a006c00d0471)) (q (w 0x3ec228423989e6 0x79626e81e488a3 0x114a0f7c10503dd 0x13ac2364453899a) (w 0x127e26c84da88db 0x153226cc4ff0a11 0x138c2b044db89ee 0x138e26a853889bf))))) (q (q (q (q (w 0x1592279c4ef0ad1 0x134429044e789ce 0x11fe23f84868a13 0x16a009c4930025) (w 0x7dc0f6405b8006 0xb2414682930506 0x6bc0d884ac890f 0xd540fa82288927)) (q (w 0x442bb452184ea 0x14e62d68007001a 0xd5413a81f90451 0x15860e385c28a9b) (w 0x159623d841d0305 0x15a61c0815107dd 0xa341498245076e 0x170a2b6c2c90896))) (q (q (w 0x1fc229457383a6 0xe24294457b80ea 0x15a41f546158a5e 0xf041e185a08ad3) (w 0x174414181e88c67 0xf1429346438526 0x24c28446458786 0xe1c1fb4647813a)) (q (w 0xe060a783808c93 0xc7a325c1db081d 0x5a40f1464d824a 0x3fc07e813083c7) (w 0xd141a0859e8c9f 0x19461f083ee8683 0xc8202cc24700b1 0x8241114247824a)))) (q (q (q (w 0xb5c042828c8ca7 0x195e16985e28cab 0x196617982f10a71 0x4424f465b854a) (w 0x61232ec007001a 0x108c067465f8246 0xc042ea8454819f 0x1756054860c8847)) (q (w 0xa82330c2f30545 0x4ca331c3d30416 0xfba332c0ff01fa 0x11b21dcc17d0772) (w 0x199e0038011001a 0x6da334c27f0bbd 0x19720dbc1bd09fe 0x440f5465d8aae))) (q (q (w 0x1c00684de8cd7 0x4d2336c5830022 0x77a2e3c1e10b8e 0x175c0ef466f888a) (w 0x19c6244864c8baf 0x10fc339c5bf0305 0x198a33bc1e10ceb 0x9bc29c466384fe)) (q (w 0x1844230426f84ce 0x18461f083ec88c3 0x109a33cc41d08c5 0xeec1974437886e) (w 0x83433542ab8556 0x10bc180466b840a 0x19ee10582a2885f 0x19f610282f30541))))))) (q (q (q (q (q (q (w 0x4a2339c1c90ce5 0x19fe197832902b6 0x1a06113860b04f9 0x1a04341c255044d) (w 0x89c00d82208d03 0x19de0e486768d0b 0x1a1e0e682e10bd1 0xa3a344c1690ced)) (q (w 0x4942e3468b80f2 0x1a3614381ec8b8f 0x47210cc2570431 0x994184425783ea) (w 0x5140ec468f85de 0x100c1f541d783ae 0x1a46164829283b3 0x1782349c37307d5))) (q (q (w 0xb431545e18136 0x1a5602281ec8c57 0xcaa12bc1f704ad 0xc4a10dc3290436) (w 0xa9a34bc349061a 0x95c149469984fe 0x21c03c845284af 0xd24186821a810f)) (q (w 0x9fc145469b879a 0x1a7e0fa828a8d3b 0xa2a350c37107ed 0x7240c146a383ee) (w 0x1a9e20483068d4b 0xb9402fc05f053d 0x1aae03381e48d53 0xadc356c6a3051a)))) (q (q (q (w 0xb9422646af8566 0x11360f3808d0c4e 0xa4a355c07f0d55 0x38425f46b183ee) (w 0xab42af44bf835e 0x1ad610383288d67 0x159a067c0cf089d 0xa3c0fa844f8786)) (q (w 0x157c35586b784fe 0x1ab235cc563055a 0x79c35446ad84fe 0x33c14f46a9811a) (w 0x234067c2e503ce 0x35407584bb038e 0xa7e356855f0172 0x1a405b80510341))) (q (q (w 0x13740fb81e50c86 0xa7c1eb86ab0526 0xa7e29b854b0d72 0x1aae008800703c9) (w 0xb24356c3c10af1 0xa7e35c829f0d77 0xa9a35cc1f5051d 0x53c08c46bd87a6)) (q (w 0x177e1e985de8d7f 0x147a123c1e7048d 0xa7e14f83c50322 0xfc2148c3110521) (w 0x20c0f2431185ae 0x68c061848700ce 0xb2435183b707de 0x1b060f284dd07fe))))) (q (q (q (q (w 0x1ac603f82d70d61 0x9a361c1f703c9 0x67c074811b00ae 0x17a02bc0b70332) (w 0xf7202fc1e70112 0x17c02b83570bf2 0xb4c2af82dd0096 0xa4c1d883bb04fe)) (q (w 0x4fc0e486c3051e 0x1fc35880c3017e 0x15e0f286c10ac6 0x14da02fc3510ad5) (w 0xa7c2ba86af00ae 0xa7c2ba819d0a96 0x46e10282a680af 0xe120f2c3cf0549))) (q (q (w 0x67c28340e981d2 0x6641e5851e8bf3 0xa3c0fa86af8ace 0x147a035c06b00ce) (w 0xb4c22446b18332 0x1b0e1e683dc8d83 0x1ac02b46c586a2 0xa3a02bc29f0aea)) (q (w 0x147a035c28d0486 0x15e4121c1990792 0xa7c2ba80570d8f 0xa7e0b381e080af) (w 0x1b2610583510c15 0xe242e083710639 0x6742a546cb83ce 0xf341a683dc8d9b)))) (q (q (q (w 0x33e0e980ce869b 0x10aa367c3490d85 0xdc15246d1822e 0x84c15146d38542) (w 0x1b2a054c0a90427 0x27c30646cb867a 0xc72306c27f079e 0x152c1c481c90912)) (q (w 0x79c1fe84010ae2 0x183630680568dab 0x3236bc2550019 0xa9c1518255050a) (w 0xd41e782270c16 0x101c1ee460b805a 0xdfc08c46d9879e 0xf2c2b3437f862e))) (q (q (w 0x147c11281f50db7 0xd440cc820f008a 0x1b1e1ff86c68dbb 0x11ba36ec6dd00ad) (w 0xeb41d883ef02f2 0xc5236fc2c907ba 0xc3c1ee46e182ee 0xc3e22586910762)) (q (w 0xc2c15a825505f5 0x11342a546e3860e 0x1b8c06a80ce8dcb 0x12ec04685630172) (w 0x64c28f40b98abe 0x15e422683c90a96 0x2e415980bf05a2 0x157c25d85630012)))))) (q (q (q (q (q (w 0x2e420486e48173 0x2e62b1855f0976 0x147c36581970a0d 0x15c42a583c90392) (w 0xffc20384090af2 0x1b2e0e486ca819f 0x3ac11385eb0451 0x15c2b78275008a)) (q (w 0x15c436585f88bd7 0x158c06780b90bd6 0x15c30686dd0ad6 0xacc35345eb8a6e) (w 0x1a3c171800d056a 0x1b2c28346a781da 0x17ac1ae83610ae2 0x90c2bc86a70a96))) (q (q (w 0x158c06780b90ade 0x15c30686dd0ad6 0xf1c2b340b98a6e 0x186a067c57906ae) (w 0x141c2f5c1c9024a 0xb740ce819f0a96 0x1b8e0fa83128d4f 0x91c19c85db0acd)) (q (w 0x16f42b8843b072e 0x67c28381250d96 0xf741d7819d0a96 0x1834353855e848f) (w 0x2e436e856b0a6e 0xe5e16e85e68173 0x322edc1f50375 0x9fc32b460d85e6)))) (q (q (q (w 0xf8415c80c28d4f 0xf8603e86088573 0x183405f460984fe 0x83435382a3056a) (w 0x9fc04f83e10012 0xfba306c56f0d5a 0x183402b46dd876e 0xa32306c0b90aea)) (q (w 0x1aca372c2b70566 0x183605c85750c1a 0x51400682ef0349 0x2dc06181fb0052) (w 0x174404082b70d22 0xf0c1e285670a3e 0x2e42ba80090ade 0x18342b180eb0592))) (q (q (w 0x892014c057012e 0xa425d4145841e 0x14dc0ed81c90d52 0xad407683068053) (w 0xfbc0d180c3017a 0xb24014854b080a 0x2415c860d0ac6 0x91436b402980ae)) (q (w 0x2f61f5830b060e 0x25c061c045016d 0x152c0e486a90976 0x1a441db80bd080a) (w 0x3c403e86e5051a 0xb4429b80570ade 0xa630685630052 0x182415a82ed017d))))) (q (q (q (q (w 0x7242e040098012 0x27c00485e4817b 0x158c02b80290abe 0x17b42b040098c1a) (w 0x2435685748053 0x7d414940098172 0x1a7a05cc08100af 0x9fc2e840bf84fe)) (q (w 0x5c4143806c81db 0x113a036c09500e6 0xa0c14640738172 0xad600686aa834b) (w 0xad215bc3730c21 0x1aec03942b58ade 0x84e04f821280e7 0xe0a15cc04b0a99))) (q (q (w 0xa0c35c42d182a6 0x22401e80b685db 0xb9c17582b4889f 0x15be0e481dc8a9b) (w 0xad22f2c2070441 0xf1428f45ed84ca 0x23430c85728c1b 0x1ce039860c8ae7)) (q (w 0x90414583b707d5 0xa04309423d847a 0x5ba308c23d056a 0x1b1c1814613808a) (w 0x3ac17d4619858e 0x1aae1e485788d53 0x2cc36046b387fe 0x3ac1e4857905f6)))) (q (q (q (w 0x66428f86b30616 0x8c41168619058e 0x8ea30cc0730aea 0x1b0c2ba46b3866e) (w 0x1b2c36646bb80e6 0x15d429b819f0a0e 0x1aec2b586c180e6 0x1b0e365854a8d77)) (q (w 0x15d435d86c100bd 0x15cc25d405f80e6 0xb6c0f382e90ae7 0xad417785728d77) (w 0x157c16d81e70d76 0x39c24e45738a9a 0x113425e84bb036a 0x1b642af86df0af2))) (q (q (w 0x141c2a5812506ba 0x39e06a81970326 0x39c28f82c90d55 0x15ac2b983030612) (w 0x186402f8571069a 0x17e29b80730aea 0x17a073c1510705 0x17e03985750d8e)) (q (w 0xf720c9c2bf0575 0x15d41f180cf0d8e 0xec40c940cf80e6 0x17b40678009075a) (w 0x8d430840cf80be 0x17c00482c90bda 0x15d4067857907fe 0x1aec15a400980e6)))))))) (q (q (q (q (q (q (q (w 0x242a682550abe 0x8f2004c05f0a6e 0x9b40044073847e 0xd5c357400980be) (w 0x674361856a80bf 0x14dc02f83dd079a 0xe6202fc19f0a0e 0xdb423b82ff085a)) (q (w 0xe1c34b83fb0bd2 0x15ac36d869b03ea 0x147c28381690d96 0x72416e8199033e) (w 0x242b1819d0a96 0xa1c2ef40cf8a6e 0x19fc305832e8327 0x65e1a8820b079e))) (q (q (w 0x159c08f843d0bf1 0xfec1c3869b0662 0x19cc20e842708f6 0xd4404482db0306) (w 0x158c2ef86630416 0x157c13f83cf0012 0x10042a581c9019e 0x60a11ec53700be)) (q (w 0xb6c20e81e50112 0xcdc11d86d508c6 0x152c0e4827f03ce 0x4e411241e58802) (w 0xf9415a831b040a 0x1a9c0fa828b0586 0x141c0f2856706b2 0x152c11e856b0d96)))) (q (q (q (w 0x9fc29b805f0802 0x240ea80cf0abe 0x17e366805f072a 0x1ac2067c30d032d) (w 0xf342b5405f80be 0xd7429b83dd048e 0x15e402f857107fa 0x192434d405f8486)) (q (w 0xd540fa82208273 0x77a0eac20504ce 0x1adc2ba41e581c2 0x88a0f3c55f00be) (w 0x27c151804504aa 0x1d414482330477 0x157c0f3820500fe 0xb0c16982b5055a))) (q (q (w 0x15d4004856309ba 0x17c2ba86ad00be 0x24156856283cf 0x15d2004c05f0aea) (w 0x17e2b3805f0786 0x242af81e7017d 0x2d435c400980be 0x2d614282a480bf)) (q (w 0xc4a0f3c3bb0625 0xeec11ec3170d7e 0x91e13a82288487 0x1832142c07505d9) (w 0x240c785750316 0xbb615882f6856b 0x4621acc2c90515 0x1241114399829a))))) (q (q (q (q (w 0xa9410b868c8093 0x184a152c3d30546 0x1006110822904b6 0x462226c3d30cd1) (w 0xc4c0a58025804a 0xfac1da849d862a 0x12ee1fe83730c02 0x1376132826d0019)) (q (w 0x432283c2c70bc5 0x420c808f0cbe 0x134a000c4310276 0xf3c310410d831e) (w 0xb6c16e84e10833 0x63c26981c90c36 0x2da218c4d701fe 0x4bc0f0803d01aa))) (q (q (w 0x10ec2df8413087e 0x134c0b485bd0392 0x3fc0cf818f0996 0x674218412f81fa) (w 0x101c09784f48863 0x67426b843109ca 0x664267412f80de 0x6741cb84d68863)) (q (w 0x3fc0c2841d08f6 0x13f41e484308877 0x138421d84e507fe 0x22404c809b09a6) (w 0x13d406d86888133 0x13f41ff83fd09ca 0x63c26584d30792 0x22404c84af033e)))) (q (q (q (w 0x4bc218819d09ae 0x4be22b831e8133 0x18613d80f500c1 0x10c61a281690c9d) (w 0x3fc20184f5086e 0x10de07f84368877 0x1c006801108a1 0xc2c130824b0562)) (q (w 0x9ec03080630612 0x58c0b3847d01ea 0x199432784f5007a 0x10ec27884370862) (w 0xe3415b81488497 0xc541d381770226 0x13a413a830d06e6 0xcfc1a184f509da))) (q (q (w 0x10ec1258335068a 0x64427c84cb09ae 0x13c407d8199032a 0x13a207dc18b09a6) (w 0x138431d81f50786 0x13e407d84e5055a 0x122418f40fb8332 0x3ec1e084fc8227)) (q (w 0x133a07dc19909f2 0x135a0bbc0fb0792 0x10cc2df85bd033a 0x134c0d3806f02ea) (w 0xec41e883ef051a 0xffc16483dd075a 0x3ec26780fd01fe 0x188a037c17709fa)))))) (q (q (q (q (q (w 0x139416e810d01fe 0x1be0ce84d700de 0x43607d83cb099d 0x436086835709d1) (w 0x1b74237406f80de 0xf1427c424b8592 0x1be07d84cf00de 0x133a15bc2550615)) (q (w 0xe3627c80fb078a 0x133c1fe83c909f9 0xd741c943d181f6 0xf4603784e107a2) (w 0x13f40d783e10921 0x133c07e817702ea 0x1bc270827f01f6 0x13a406784ec81fb))) (q (q (w 0x104c327843d067a 0x132c0b480fd086a 0x67c0c784d70132 0x3fc0868393033a) (w 0x138407d84cf09e2 0x1be1e884f500de 0xe3204cc0950325 0x934168406f80de)) (q (w 0x3ee1e6821a819f 0x1a1a07ec0810c85 0xce433840ff81b6 0xbd411a82f8821b) (w 0xcb41d7833082eb 0x64e19c864c82ef 0xa4210dc3530975 0xfbc1f983b9076e)))) (q (q (q (w 0x21420d8602846b 0xff41ee424d85ae 0xb462cd86668523 0x6fe1bc81bf07e5) (w 0xc1a17ac08b0309 0x19d40ee42b7856e 0xbc15142f98392 0x2340c3402b8056)) (q (w 0x7dc024432d83a6 0xa461e782908093 0x1042115c06f0455 0x1bc20a433180de) (w 0x4ee037813a86f3 0x114a000c06f0001 0x964176406f80ee 0xb841fc4259854e))) (q (q (w 0x19bc23d438d839a 0x36c1c6c1cd071a 0xcc619884208773 0x44003800d09cd) (w 0x54406643d18b22 0x1fc149415182a6 0xd2c37143f383ee 0xfb2208c36906ca)) (q (w 0x166a20ac36506d6 0x4940c044118822 0x4d609281348837 0x16bc0a381b70829) (w 0xc540128312828f 0x961b483650282 0x19da0a0c3c30b35 0x7aa0dbc08d01b6))))) (q (q (q (q (w 0x7aa011c02300ce 0x3bc05b807b00e2 0xd941b583ea80cf 0x3be13f835880e3) (w 0x14b214ec29d030d 0x10560ca8369878a 0x105620a819f0b59 0x14b2012c1990049)) (q (w 0x942cd83cb0332 0x10860268226804b 0x16f2012c4150049 0xcc401f4415824a) (w 0x69c0d88472807f 0x2da0d8c36506d6 0x107414e433180fa 0x10c61e5859a853b))) (q (q (w 0x10c2219c07d05b1 0x16fc20d85a30692 0x7242e34435887e 0x170423881dc886f) (w 0x941a984308877 0x772218c1990a5a 0x10c42d48169086a 0x144c29681c90362)) (q (w 0x67c0cc85570a86 0x941ed819d031e 0x4ec0918378804b 0x1c616480708247) (w 0x51a0d8c4110b45 0xfc20a3c5af080a 0xdac0ee81a70592 0x654289436586ca)))) (q (q (q (w 0x16bc222836502d2 0x6c21b2c1470aae 0x16b423d80bd0786 0x150c0e48365004a) (w 0x51e0a385570316 0x51c2d4840300e1 0xf042d640718b5e 0x16441b48071004a)) (q (w 0x16b2038c0250b5a 0x1c60388025055a 0x160c31d81f50281 0xda401285ad00e2) (w 0xa7a012c0250b5a 0xcc068407181c6 0x51e02284d88283 0xc620d8c18b0a91))) (q (q (w 0x3ac247436587d2 0x7600e839886d3 0x494191436b8632 0x27604e84d88647) (w 0x60a1bcc3470625 0xdf408c408b8116 0xde6186837886fb 0x16a0a4c0250291)) (q (w 0x9430f405b804a 0x1046012861c8733 0x1a0dcc0250371 0x940064007804a) (w 0x460128010801b 0x65a218c0250cd5 0x9426e4197804a 0x10d604884d8804b))))))) (q (q (q (q (q (q (w 0x14f221ec0070a11 0x5a41ce44518316 0x1c00884e288af 0x11ce00884d888e3) (w 0x9b41328025000e 0x1226027822288fb 0x10f6008800d0879 0x123e003801108a5)) (q (w 0x11ce003800d08e5 0xda630783690945 0x1c008800d0025 0x27604e85488923) (w 0x11c2247c00d091d 0x29c2734471801a 0xbbc21e40a38146 0xd9c19540a785d2))) (q (q (w 0x12ee0678026895f 0x34e0ac815701a5 0xcaa0abc27b0615 0x2442844159870e) (w 0x50601b81408997 0x5ba21ac0970869 0x133e112822904a6 0xc2a269c3af062d)) (q (w 0x5b40f0427384e6 0x10b41ce44d781c6 0x13760e68606885b 0x5da270c35707b9) (w 0x52c08c44e58716 0x13a60cc851c89cf 0xdf6189837d062d 0x18a201ac035065d)))) (q (q (q (w 0x171431444ed88f6 0xcbe257832e89e3 0x17d2257c20709c9 0xe2c35a44e583e6) (w 0xe3e1c783a689eb 0xeb41d7849d08d1 0x11a61a983fd06e6 0x181a24ec5c50bcd)) (q (w 0xc5a27cc41b0872 0x15a200dc01b0032 0x29a1f5c3eb0482 0xffc1858309059a) (w 0x7c02c42cd81d6 0x12be1a784ae80b3 0x94227ac34f09e9 0xcfc09a42518676))) (q (q (w 0xaae1e982aa826b 0x1b1201fc2b5007d 0x3ac347433b87fe 0x44e1c4811289fb) (w 0xe9a289c2e509b9 0x10e428944018802 0x1762289c1c90b86 0x114113452d86aa)) (q (w 0x60433c83208a6f 0x150e19e81308643 0x117c352829b0d65 0x152e23d8475083a) (w 0xa6418e86790d49 0xcdc2a58607052e 0x2da14bc1c90712 0xff41a64047808e))))) (q (q (q (q (w 0x14341a28592863b 0xb041748306866f 0x152e10781ea869b 0x5260dc86510291) (w 0x1a92265c0970995 0xf7c2b4454d8112 0xf9401082568aaf 0xf74189837d029e)) (q (w 0x1a4212bc1f5064a 0x7d4192837d0042 0x123a2afc30d0696 0xc922b1c2c305a6) (w 0xc622b3c30d0696 0x10aa0fdc37b03f6 0x762088c30d0222 0xdde1bb8657076e))) (q (q (w 0x10f205dc0770175 0x5da215c2b700e6 0xedc34f456b841e 0x42c08480008ae3) (w 0x10f2000c17f0012 0x1202084c2c305a6 0x197a085c16902da 0xb242fb408f811e)) (q (w 0x79c35c44818806 0x79e1b981f506aa 0xa2a274c19d09d1 0xf722b9c2c30502) (w 0x11a41ee457586ba 0x160e07b84808af3 0x164616182d307a1 0xada2cdc1e90515)))) (q (q (q (w 0x85419945a381ee 0x1b82093c391024e 0x1a4c300821b076a 0x11ba10dc35306e6) (w 0x7b2187c2c9061e 0x6fc0a442398472 0x5960b281e08293 0xa3405b82830d29)) (q (w 0x2440f441bf87e6 0xfcc0df8293012e 0x25e03e82d70123 0x162a0b2c1cb02c9) (w 0x72e15681bf8786 0x79a199c3c50a49 0x72c0f3c3330102 0x28c0c443b5855a))) (q (q (w 0x28e0e281c90a7a 0x320c4c2ad03cd 0x6f41994127824e 0xab419941bd855a) (w 0xab40df80b9038b 0xcce2b7845083cf 0x163408f80a30b81 0x41c08b834b0262)) (q (w 0xefc1dd83650626 0x189c31c84c10762 0x11042e2842903ea 0x6fc0e28333087e) (w 0x15440b481e707d2 0xcdc28681a7037a 0x28e1da82ad0b26 0x8d20dec1910a49)))))) (q (q (q (q (q (w 0x6f42a841c58102 0x17920dec2ad078a 0x98c2c681f50696 0x79e0b4845704a2) (w 0x17140c182990bcd 0x79c2358465083a 0x60e228836d0392 0xfb41db80810d71)) (q (w 0x14940e285910306 0x6f40518337078a 0xab428683b50b26 0xfcc1be40a38396) (w 0x25a0c1c1f50172 0xd6c114409781ca 0x1392072c1f500a2 0xd6c19241c58776))) (q (q (w 0x7d42a5822483cf 0x4040888051050a 0x71432b41118ace 0x894129816f001a) (w 0x7d402880e50ae6 0x8d600381ec838b 0xbea128c3c30aa5 0x121c14085370412)) (q (w 0x9d404085d101d6 0x100c16485cd0bee 0xcce14a86450396 0xccc19bc3c309d5) (w 0x72c2c182508667 0x12f41e1853e84a3 0xbec1308161023e 0x75c0d3839f0746)))) (q (q (q (w 0x3ac125844b0502 0x35414a80810ba2 0xb24201814903b6 0x191416485cd0bee) (w 0x72c201833304a2 0x5860c48149866e 0x584164857103b1 0x10020a4c14906e6)) (q (w 0x5861b981f506aa 0x5840a4818b0c89 0xa541da840304ea 0x58616483768293) (w 0x143a0c4c07f0485 0x192c0de41d78786 0x6f60a480a307ae 0x7c429b820905a1))) (q (q (w 0x3f43488281004a 0xf1429380810ba2 0xb241e184eb07e6 0xf5c0a48363037a) (w 0x7ec27383f081fb 0x88c104800d06f6 0x2e42848045004a 0xedc0fa857307e6)) (q (w 0xb2434f82830776 0x6f407e83c50293 0x236046867281fb 0xf141e181950a4d) (w 0xd6c0e241bd81fa 0x3f60de80fd052a 0x12042e684f50d51 0x5f20dec2c90806))))) (q (q (q (q (w 0x6e20ecc3f10702 0x76419b8487024e 0xeec14081f1037a 0x1a441d883b7077e) (w 0x3f414a80810ba2 0x49e0e586450592 0x6f608b82010631 0x28e0c183e50145)) (q (w 0xc340fa83130abe 0x49c07e834b0222 0xc4c0a480a28307 0xd2c088830d03ea) (w 0x60c0b9812701fa 0x3f60e485028147 0xefc188824503b1 0x70432a8293076e))) (q (q (w 0xa82042c2d7010a 0xe2c31f412784fe 0x132424983b88293 0x47c0c041838aba) (w 0xe1c293830d0656 0x17041fb83c70a52 0x7060e384070a5e 0x17140e085b90a49)) (q (w 0x6d42db843f0b7e 0x49409c85288383 0x10fc2df85c50302 0x7241e3852703be) (w 0x67c280819d0a3a 0x6d407081990752 0x4e60cc819d0a3a 0x61c094808901a5)))) (q (q (q (w 0xca4195811f0072 0xb6c1c38527061a 0x17142f383f7078e 0x774294843f0b7e) (w 0x14bc0e481690876 0x4e4292840701d6 0xea40da81c1096a 0x125c28e85330a02)) (q (w 0xf6c0cf819d07b2 0x48a01cc199031e 0x57c31b40d38242 0xe1c1b383fb02ba) (w 0x22408f862d0656 0xc3407586a50b7a 0x16842cb84c90b4e 0xe541ed83d90792))) (q (q (w 0x16fc20d85c50796 0x124c0b481dd087e 0xe1c2f441218072 0x47c20c832b05b6) (w 0x35c35285bd0112 0x12b42d38589061a 0x170c1ed83d90b42 0x124c0ee843f0b7e)) (q (w 0x16fc20d81210792 0x5a40ee83cb087e 0x16ca090c0390926 0x4841e48597080e) (w 0xf2428c41218072 0x48601c819f0242 0x48e17482bf0609 0x57614981890515))))))))) (q (q (q (q (q (q (q (q (w 0x1522090c1c90241 0x63c090815f8792 0xf240c141218072 0x6060908039033a) (w 0x60e2cb85210b41 0xfaa0c3c3af0821 0xb041ef82750d3e 0x62616083030502)) (q (w 0x120a077c1e901dd 0x7b415041c1809a 0x7d423641cb83d6 0x6bc1dc41d98786) (w 0x92e1a4831683f7 0x8f2128c0a30a45 0xf2427f423d86a6 0x3c0c784e28583))) (q (q (w 0x142217dc00b000a 0x1400581990796 0xb02182c4fb001e 0x13ac1a9831506e6) (w 0x14240828101060a 0x1400584fb0332 0x67c27d4101801e 0x107423d85c08583)) (q (w 0x72416084530836 0x14005849f05f6 0x13ec08084f7001e 0x40c1a8832e8583) (w 0x13bc1e68143020a 0x40627d81010582 0x11b2081c1c909c5 0xf0427f4105878e)))) (q (q (q (w 0x18e20a1c1010146 0x9fc1e284d103b2 0x2c002800f09be 0x674002c1010286) (w 0x1342005c3c509f6 0x2e002800b0322 0x3fa007c36f0859 0xb2c14941018712)) (q (w 0x7660e984f88287 0xc1a160c2eb024d 0xafc34f42fb857e 0xca61e782a0860b) (w 0x15da077c00b01dd 0x7ac194832b8782 0x3bc26c800b03da 0xcae1e7832a8653))) (q (q (w 0x1a92197c63b0a11 0x138c2f3847b083a 0xcac15380890142 0x3bc26c832905b6) (w 0x3be00581ed03d6 0x2c0f681eb054d 0xf0430484d88653 0x12c419483cf0aee)) (q (w 0xf4406d80e10922 0x8bc119823701de 0x40a077c2950016 0x6bc284410387aa) (w 0x4e304863b0026 0x11fc22982770911 0x10fc0f0816d02d2 0x2c0f581e90ce6))))) (q (q (q (q (w 0x28417b84e301de 0x7ac15380890136 0x2c11b823303da 0x111400981de82db) (w 0x1364303801388f6 0x5b41e9832b09e6 0x2c07781e905b6 0x136400980bc82db)) (q (w 0x2c07781e90782 0x4c1e785388027 0xf541e984e309e6 0x8cc117816d0396) (w 0xa9a009c00b046e 0x4c08181cd0962 0xa5400581ed03d6 0x2f61e2832e8027))) (q (q (w 0x13b2077c35909b1 0x67432e4103883a 0x8bc11b82330026 0x7a405e40138016) (w 0x4e00985770016 0x11b205ec3510cfd 0xf24077416d8796 0x2c0f681e901df)) (q (w 0xb441ab837c8397 0x7bc1e484d90796 0x8cc096817303d2 0xbde0058237045e) (w 0xf4417b82ad0aed 0x8dc009866d0396 0x72e005822f0466 0xbde00581ed0b35)))) (q (q (q (w 0x884112804f04f9 0x15dc0518432809f 0x7a41ca804f06c2 0x8dc009866d03d6) (w 0x114c005822f0466 0xa3c07782f70396 0x4e00581ed03d2 0x2c0f681e90c71)) (q (w 0x2f2009c0130a12 0x52c31a404f879a 0xa3a05ec1510632 0xc3c2b640ef80fe) (w 0x6d422181e28397 0x7d412141b58826 0x5a42a1422f8d72 0xd601a867e84fb))) (q (q (w 0xbde1e982110c5d 0x31a139c2c704e5 0x1a2a032c06500d2 0x53402c40c78506) (w 0x3240e180cc80b3 0x536186824a8193 0x15e2077c1f701dd 0x50a0e1c35307fa)) (q (w 0xd74148414380fa 0xa462dd81188497 0xa9a06cc0d9053d 0x814003430f812a) (w 0x9a424143298862 0x95411f843c8657 0x63c28d432f8562 0x10f219bc5e70667)))))) (q (q (q (q (q (w 0xc24183826b057e 0x10aa053c273014e 0xffc16482cd069a 0x3ac053426b81d6) (w 0xf1c29340a7880e 0x189c21c832c84e7 0xd4c25a86d90a46 0x67c2808125014e)) (q (w 0x1b3c294818f0a36 0x8ac14e847a814f 0xcf40b485c10226 0x14ac28f80a70a5e) (w 0x14a40cf8501024a 0xf741e785230d9e 0x14740c7851b0392 0x44a053c357033a))) (q (q (w 0x9ac19e84b505ca 0x29c29981c30a5e 0xf3c28e85230392 0x4941ab83dd033a) (w 0x67c294851b0a02 0x174a053c6cf031e 0x107420a826b87ae 0x14740e485c108f6)) (q (w 0x29c203852f0812 0x2f4064429d8666 0xe62029c05303fe 0xb3c02940bd861a) (w 0x192029c30d017a 0xc5412280cf01ce 0x14240348291029a 0xd4056803700a6)))) (q (q (q (w 0x67c1e68409080e 0x3c41a4818f061a 0xffc14e85290072 0x87433f4053814e) (w 0x101c20883310c56 0x63c186819f079a 0x14a401c80f10692 0x14c05383ff053a)) (q (w 0x7cc1bf869680cb 0xc341a4819f00ca 0x2da032c29d0a52 0x14c032807b0036) (w 0xd24186803901e2 0x29c1ff829d0a52 0x14e1e385328037 0x9ca032c6a10325))) (q (q (w 0xf3c09340698036 0x14a05ec523014f 0x14e00d85270592 0x15d2073c0f502ad) (w 0x2cc14681278762 0x14cc1ff80530902 0xf7c21e414d80d2 0xc2c15b83eb00e6)) (q (w 0x14c00d81cb0166 0x534034853307fe 0x27c04a85088037 0xd401b850880a7) (w 0xe2034c3bb0506 0x135a01cc2c3058a 0x120c297845b088a 0x98c13482670602))))) (q (q (q (q (w 0xe421e8207044e 0x1a4035828d057a 0x147405881c701b6 0x67c1e6819d07ba) (w 0x148c16f86470a36 0x149426584b500a6 0x172401cc3510036 0xfcc11f822880d3)) (q (w 0x3ec12d843d03fa 0x1a41dd8281006a 0x6c292818f0162 0xd4401c819f079a) (w 0xe240e480648073 0xf5c2e984e900cb 0x118411340698752 0x10dc0f0803d087e))) (q (q (w 0x10f413383ab02c6 0x12f40d383ef0586 0x43424b838701c2 0xec416e865707c2) (w 0xff41ae8575075a 0x149427480690a5e 0x49419c85330036 0x13a40e483d70ba6)) (q (w 0x1ce1fe857480d3 0x12d4291809b0831 0x44c07f82db05ba 0x14bc30a8169067a) (w 0x49400d85250392 0x1a4293410d8a52 0x43412581c30a46 0x147428085330a52)))) (q (q (q (w 0x127421f40698752 0x125c070810d83c2 0xb740db84b5012e 0x14941d481c909a2) (w 0xc7429781690036 0x2b401c41138a66 0x1a40898523089a 0x67c0ce85010a3a)) (q (w 0x11d422f831e8073 0x674298406987ee 0x44e0fa8142815b 0x3ba0a1c37506f1) (w 0x55e029814d84fe 0x94c128832f0546 0x99421e41938212 0x14ca0e1c23f057e))) (q (q (w 0x64e0c981fd8782 0x108a0e1c1c30a49 0xcda141c2e1039a 0xa4622a85c505ba) (w 0x2d404d82830969 0xa441804283879e 0xa0e141852305ba 0xa761e7809b0169)) (q (w 0xa0c07082c5092d 0x70c19782bd04c6 0x64c056851d0a62 0x2b4148851c8507) (w 0x17c40c985310386 0x147415e826301c6 0xcac0c981c3015a 0x2f411f8283087a))))))) (q (q (q (q (q (q (w 0x94c0c98531065e 0x2f611f8283087a 0x94405f81d50211 0x4261f180390a62) (w 0x88a0e1c09b01d1 0x1fc1948013008a 0x7d416182850326 0x134405f85db0d4e)) (q (w 0xf8c01c853104a2 0x14c432281090a5e 0x1a52084c3e30072 0x85c35e41938096) (w 0x42608481fc842f 0x14a141c07f0c81 0x8740dd40538096 0xa9c017850900ea))) (q (q (w 0x42429883cf0506 0x1812017c05304fe 0xa32029c4970bde 0x4e42f7805305da) (w 0x106400d811b0a4a 0x4242988039079e 0xbe13f802f02ae 0x8e14580230575)) (q (w 0x30a029c1c900e1 0xdc43594071813e 0xdac12740c389ba 0x46e0c185b28213) (w 0x16842cb81130959 0x189a089c3c30146 0x111a09cc43f0b8a 0x28c2d9851902d2)))) (q (q (q (w 0x1e603c817c82af 0xfc2009c01309b5 0x11e4242418385a6 0x1d403f8232843b) (w 0xafc163848e849f 0xa461e085188507 0x145a15bc50b0146 0xb1c29c42bb8782)) (q (w 0xbc414e42c5857e 0x4461ad8110853b 0x72a0a4c3470291 0xa1c18741cb87fe) (w 0x44608881c4850f 0x71628c83450b65 0x74064814b0199 0x33c0a880c88297))) (q (q (w 0x33e0f981428193 0x50e2d083430a31 0x16d2166c0070025 0x86411041138226) (w 0xd4407d82070722 0x104410a8148859f 0x92414081ed001a 0xc34149828f018e)) (q (w 0x1de03b81a48293 0x166206ec0dd053d 0x28c28c41a58796 0xa7e17482fa842b) (w 0x168216fc35d0db1 0xbb61ab82e58796 0x11f217dc2c708e5 0xbea14fc0eb053e))))) (q (q (q (q (w 0xc2c18482e905de 0x46a14fc0eb053e 0xec41e585a100be 0x169c26e85b30aea) (w 0x170c20e847b0d8a 0x157417e858908ba 0xa7c26481d3033a 0x664299818f0a92)) (q (w 0x14cc176839280bf 0xb9202fc05f0332 0x3240a583bb062a 0x3c403e82cb051a) (w 0x66409083db0a66 0x17c2e784070812 0x17e233812d05fa 0x16d431982010375))) (q (q (w 0x176c31940c980be 0x46e140830481e3 0xfa090c44500a5 0xfe099813102d6) (w 0x272025c04b028d 0xab42cb40938126 0x24e0498548813b 0x136414080210d71)) (q (w 0x894133820f08e6 0x159c142804b0452 0xcfc2d380cf03ea 0xcd40e281430a32) (w 0x27c04a84d88097 0x27604e85b48287 0x2ac063805902f9 0x184031803109b2)))) (q (q (q (w 0x69c246816304f6 0x165c2db80dd03c2 0x16d4156867502ae 0x146405780b10332) (w 0x35c0a18589032a 0x24c21a84c9038e 0xe12018c0c50112 0x4e406e848d01ea)) (q (w 0x15740d88519038e 0x41c2b340598322 0x4d409b86330b4e 0x72406e40638852) (w 0x16cc0b480630882 0x2dc01e81910aba 0x16d4025808101d6 0x6c40ca85190332))) (q (q (w 0x12b416580908127 0x3ac04084ff0126 0x24c074848c8127 0x20407440938102) (w 0x13f41d280608157 0x124239824704ba 0x2c41f982c703ee 0x9ec0558123086a)) (q (w 0x113c031404981d6 0x72406e84410cea 0x13fc04882cb095a 0x124246816701d6) (w 0x14640c8855d0362 0x16d404081950096 0x12ec0de40498332 0x8a41038363022e)))))) (q (q (q (q (q (w 0xeec239847d0446 0x7dc2e582c7057e 0x2040ca84ff0122 0x2c421a80eb0332) (w 0x1742024c0490126 0x17ca030c281057e 0x162031c2c70102 0x162404080318062)) (q (w 0x6540c8855d01da 0x162408980490992 0x1662cb805f01da 0xa4c02c82010c65) (w 0x165c02f85b50102 0x16d415c863280b3 0x2040ab803100be 0x35c02f85b5032a))) (q (q (w 0x6442ae80490992 0x165c02c82cb095a 0x16609283208063 0x80c15180c90285) (w 0xbdc17585a700b2 0x71c018858904fe 0x157428c804b0992 0x6c40c881950092)) (q (w 0x11cc02f85b50102 0xc62cb806100c6 0x16d415680f10b11 0xc601880810332) (w 0x126106804d00cd 0x572025c12108f5 0x7d411480bd033e 0xe601c827306ae)))) (q (q (q (w 0xe40e0804b072d 0x2b428e85d30752 0x148c00d852507ae 0x1ec023401b805e) (w 0x14c412881fc8073 0x1a200dc02f0036 0x11e0e4802f824a 0xb42025c2ad0b3d)) (q (w 0x27c10b406184aa 0x19e0cc801a80c7 0x1ae419280210479 0x16c203dc35d03ea) (w 0x6a049c19d078a 0x24e04980ab8322 0x8ca056c2050581 0x28c2c04017802e))) (q (q (w 0x2f6051857e815f 0x1524062c3c90035 0x5ec0a48696818f 0xf342b381f50da2) (w 0x31c26a8349061a 0xb3c2b98470818f 0xff418681f509ca 0x31c1ff853d0692)) (q (w 0x1a063c18f0d9e 0x17c2cb40c983fe 0x31c1e5853e81bb 0x2c434040c78752) (w 0x82c1dd82a1054e 0x31a074c3cd032e 0x3cc02e40c7831e 0x3c61e4858880bb))))) (q (q (q (q (w 0x862079c3c70a7d 0x56c01682270742 0x31c0bf862d009e 0x5c403c402d861a) (w 0xeec31581ec809f 0xe402081ec80f3 0x47c1554039816e 0x10635285bd0112)) (q (w 0x13a207ac33b0aa1 0x72407a80dd0792 0x31207ac19d018e 0x1e405b40c58332) (w 0xb5c05d83e1002a 0x34c04484c100fa 0x1a942de85610946 0x6c0d781a9035a))) (q (q (w 0x241e6808b0332 0x69c063858f02fe 0x6bc30484a28013 0x15841b440798036) (w 0x6c0d780c70012 0xdc01a40098332 0x7c02a81ed0072 0x78406a80cd02a2)) (q (w 0x91400485bf087e 0xa4c1db83bb0622 0x1f416b807707c2 0x66400d81af0946) (w 0x14340bf83cd06a2 0x1e2004c1a7018e 0x5a4004857d0332 0x14342a8831d0b26)))) (q (q (q (w 0xf441bd86968013 0x84405a82a50192 0x15441e680410a9a 0xfea00fc349018e) (w 0xa6401ac11f02b2 0x31c1e682f90b7a 0x16f201cc349061a 0x15f400f82db006a)) (q (w 0xf3418683490072 0x77421f85c50b7e 0x2418e859302d2 0x26063850d0aa2) (w 0x162c00fc3cb00cd 0x67c06280dd0012 0x2607a819d000a 0xcec01ac3c901b9))) (q (q (w 0x7a2004c0670012 0x1a74351807500c6 0x13a201cc27f0892 0x95a020c5530796) (w 0xd24186819f079a 0x1062ae80410332 0xbf41f1840d07b9 0xd440048041079a)) (q (w 0x1561e4855c8083 0xa9a03bc31d09d2 0x82c36483bb0162 0x31c0bf83cd032e) (w 0x10603b804080f3 0xe203bc3cb0aa5 0x26c33040398562 0x1060ce80408117)))))))) (q (q (q (q (q (q (q (w 0x11ca040c0810035 0x33c20640b184ae 0xb412d80b109ca 0xf34186869b0d9e) (w 0x76c00482fd033e 0xb61a880c50082 0xeec103865705a1 0xe1c08f80fb02ee)) (q (w 0x3840d785e9097a 0x6dc2618097094a 0x7240ed800505ba 0x5a400d8009018e) (w 0x3142d0831d0b3a 0x664016850f0082 0xa82058c19f06a2 0x3a41dd842100c2))) (q (q (w 0x15fc0cb820b00f2 0xb42d0831d0162 0x5fc1e683510332 0x2417e819f018e) (w 0xe405a402d818a 0xc9c21f86730112 0x141e6829d0986 0xb400480c703b6)) (q (w 0x168418e859d02d2 0x67c2878041018a 0xe1c08f856a8073 0x1d42f484bd046e) (w 0x129414680e1035e 0x25c161801b03ee 0x66426182810ae6 0x15fc16e81b706a2)))) (q (q (q (w 0xc742ce81690072 0x76c00285a10a1e 0x31c0e480c5033e 0x1601680090082) (w 0xa0412b807b0821 0xf340cc823103ea 0xd24186802d033e 0x5a40864005800a)) (q (w 0x7c00240098392 0x9940128234800b 0x1c11c402d84da 0x4400682cc8073) (w 0xe600680388083 0x18616182d30081 0x15a203cc26d0081 0x6a03dc69f0cae))) (q (q (w 0xffc0c440b1832a 0x2ee092827c816b 0x6642678003045d 0xd5c002828f0326) (w 0x17ea062c28503ea 0xf3c31840c78792 0x336173848e8193 0x33e0ed83d70335)) (q (w 0xf7c16180230519 0x34e0a0816e8047 0x155a056c3cf0159 0x145a074c2c30462) (w 0xa4207ac0cf056e 0x3ee067851702c2 0xa0c07d80cd0b99 0xfd2066c0f50816))))) (q (q (q (q (w 0x102c07a80cd01ee 0x3d6156850a819b 0xab428581d503ad 0x33c28b80cd0a1a) (w 0x436102808a81f7 0x114a089c0bf03ad 0x2662268099013e 0x47e06781130a2d)) (q (w 0x145c08f85630521 0x145c07a80fb019e 0x336066850d019e 0x176a07ac0cf0575) (w 0x44c28540fb8bf6 0x33c28b80f5042a 0x84c1b186828227 0x3341028099008a))) (q (q (w 0x145c07a82150a16 0x2941514099819e 0x15ec2ed81d6814b 0x33c28b82150a16) (w 0x81411d40cd81ea 0xc04c81f5023f 0x14640898563019a 0x145c07a82150a16)) (q (w 0x20c0374003819e 0x20e0fa815c80df 0xf0c28783c501f5 0x7242b286068133) (w 0x22405382db0a0a 0x144400183cf0d32 0x80c04c8517000a 0xf3c05086988113)))) (q (q (q (w 0x6a04cc0990a2e 0x22428140a18ba2 0x9aa044c2030132 0x146204cc5190792) (w 0xbcc24740a7818e 0x176c1e3850e818f 0x6a053c0a70a32 0x5e400d40cd82fa)) (q (w 0x3ee0c5801a81eb 0x682089c1170035 0x5cc08c411782e6 0x48631c801a8233) (w 0x6a091c1b90035 0x2e400d4087810e 0x1b6036801a8173 0x6a09ac1730485))) (q (q (w 0x93400d40ed81da 0x4e60b98468826f 0x8f20a0c1bd0035 0x21400d414782e6) (w 0x5260b984e6810b 0x42200ec1730039 0xc400d410982e6 0x6e027801a8063)) (q (w 0x4ca027c1730105 0x20e19e8389025e 0x30203cc26500f1 0xb7427840c18566) (w 0x1fc0a48318825f 0x1fe14582930776 0x32099c27f0a0d 0x27c10682a90c7a)))))) (q (q (q (q (q (w 0x1d4005828b03d2 0xa34099827f07e6 0x254154407584fe 0x1d416382bf0022) (w 0x88c015824e8267 0xf1c2cf81f50d72 0x526005827f0b6a 0x5e111802b002d)) (q (w 0xae13f81f50d72 0x156200bc289002d 0x18cc0a4414b8126 0x2b4175800b0056) (w 0x2c02080790652 0x1d416382bf0592 0x1724119402b8266 0x2c102827f002e))) (q (q (w 0x4cc03a82eb0426 0x11ca00bc02b04ea 0xb7c00b82c50782 0xb2415f82c70056) (w 0x53c08c401780ea 0x134c189828f0042 0x3c2010c3af0762 0x153a015c3dd07fa)) (q (w 0x6742a740758156 0x7241c48068815b 0x4ce0cf858680d3 0xaa0a4c18f0b0d) (w 0xf2c2bf83530272 0x14ec09280690b0a 0x161c00285810292 0x52607881330a16)))) (q (q (q (w 0x15fc015813901e1 0xcd419e83390b0a 0x161c00285810292 0x161c03381330a16) (w 0xe0a015c587015a 0x1f435c40ad87d2 0xc640a9802681e3 0x5ac1154027822a)) (q (w 0x16942a3848b0b6a 0x1741e285ab0b0e 0xad41c18319003a 0x7613f83bb004e) (w 0xbd40478001007d 0x40c0e881cf084e 0x49416e802f025e 0x16942a385950712))) (q (q (w 0x121c1e285ab0b0e 0xcd40018093003a 0x7ac13f80150406 0x88c12e8209049e) (w 0xd5c1aa834b045a 0xa140c980e50452 0xd5c08b800b03ea 0x64c07281f50452)) (q (w 0x16d2000c00b050a 0x4bc21f40038792 0x12ac07081af03c6 0xc24382d70b2a) (w 0x169428b85b10ab6 0x15c1aa83c50b0e 0xd5c1a58209049e 0x3940fa82230452))))) (q (q (q (q (w 0x2c13f82850326 0x332000c001031a 0x40898141015a 0x93c0f58057004e) (w 0xeec1df822d0412 0x64c11483550446 0x60fa82850016 0x156c25581b50175)) (q (w 0x16942a385170b62 0x35405581070782 0x92405b80310632 0x2e404082d505a6) (w 0xd5c07283bb01f6 0xdc140803906aa 0xd2c13f800102de 0x64c0fa82230452))) (q (q (w 0x162200ac2850016 0xb4c16383c9013a 0x7d4114827f06ae 0xe400a800b0326) (w 0x7614282810002 0x4241bd83c50005 0x401c8015003a 0x7d4072822906ae)) (q (w 0x2c0c982810776 0xd5c0014001850a 0x7611f82d8802b 0xb400e8015009d) (w 0x2c14282810002 0x9bc1208382802b 0x79c0cf85dd021e 0x414083bb03ea)))) (q (q (q (w 0x1f40628002804f 0x9c13f800b002a 0x9e1298006802b 0xe200ac3c50029) (w 0x1774112824104a6 0xa041dd81f506b6 0x4142800b0326 0x4d42728026807f)) (q (w 0x60a013c3bb044a 0xe4030824100fe 0xfc2027c281076e 0x10bc1cd405780fe) (w 0x5ac02ec38905ba 0x169424584ab01be 0xac28b85950b62 0xaf416b83c500ff))) (q (q (w 0x15e13f83b700ae 0x5ac1ce812f08c9 0x16542d885a50916 0xdb41e2802b0a2e) (w 0xd2c027826900ae 0x9c19a835706aa 0x64c13f81f5002a 0x2c000802d04c6)) (q (w 0x5601f82850502 0x2ac2ad80e300b9 0x165401582bd04c6 0x16c4245816b0b4a) (w 0xf0401840278a2e 0x11c29d404f8146 0x16042c280fb0712 0x9c02780750a16))))))) (q (q (q (q (q (q (w 0x94c11283350696 0x31401c826704d2 0x5405c8081047e 0x64c000802d007e) (w 0x7d4005828104fe 0x194c0204001850a 0x7d408d82c7004a 0xa1400980450d3e)) (q (w 0x194a00ac00101de 0xd2c0a2402584d2 0x184158801c804f 0x83408f82a30446) (w 0x48200ec045013e 0xb60fa8001078a 0xd6c088819f0005 0x4c00a801d0242))) (q (q (w 0x3c434f80ef050a 0xe601681f50002 0x15201fc4e10005 0xfc001819d0302) (w 0xac415980b301a2 0xcc0308041030e 0x48410f8253006e 0x3bc14280130d72)) (q (w 0x8fc01681f501e2 0xa019c0010d3e 0x9a403f403780c2 0x89419a8357006e) (w 0xaf409082630066 0x740168045004e 0x3bc1428013002a 0x7d400080f10d3e)))) (q (q (q (w 0x82401b40158072 0x54114822306ae 0xa140098045005a 0x1a7c07781f50242) (w 0x1140f540158002 0x51a00ec2290442 0x15dc0f7822500a2 0x484142800b03d6)) (q (w 0xd5400080ef03ea 0x494312402d802a 0x14d425c85550aa2 0x2cc06981810a0a) (w 0x63c0cf802107ba 0x1ae40788121033a 0xacc158802704ea 0x99c11f800d0586))) (q (q (w 0x2c14280ef003a 0x89410680010d3e 0x7d400a8355008a 0xb400682c30006) (w 0x99c34f823f0242 0x40778355003a 0x5400581f5050a 0x7d40008121078a)) (q (w 0xf9c1c781228003 0x5602180248007 0x3f40ef81af0ba5 0x145c067850501c2) (w 0xbc4063401d8146 0x9600081d68043 0x8402080230541 0x1cc32b867d0baa))))) (q (q (q (q (w 0x145c1e7827f099a 0x7ec24a4021804a 0x33c282806f010e 0x143a011c0250a2e) (w 0xb8401180c30d72 0x5c28a850d0112 0x1414002851100e6 0x145c1e7827f019e)) (q (w 0x8e01084b3004a 0x2fc0fa80150ac5 0x30c07f850f0216 0x145428680890712) (w 0x142888073002e 0x8425980cf0a0a 0xf3c01186d305b6 0x29c13f80250a2e))) (q (q (w 0x941e485d2802b 0x940c785168043 0x145c20385cc8047 0x1e41814027804a) (w 0xffc16480b5004e 0x9428b802100be 0x11ec222801c804f 0x142c00285110c0e)) (q (w 0x143400a80cb0132 0x141401180fd004e 0x760128517019e 0x19c09c83cb0a1d) (w 0x26400e851500e6 0xf8200ec0250a2e 0x12ca013c0730762 0x14442668513012e)))) (q (q (q (w 0x14542818505000a 0x26400e8495004e 0x145c06780150a16 0x9428b818f004a) (w 0x1e4059830a803b 0xb240e5802d81d2 0x9428b839507fe 0x6bc03340338002)) (q (w 0x25c222849503ca 0x7240ba860708f6 0x14140028511099a 0x7416d8015019e) (w 0x143428180250a2e 0xe9a00ac0230066 0x86c2b1825504be 0xff400e835306e6))) (q (q (w 0x9428b80150a2a 0x1204059846e802b 0x5400f850e803b 0x146200ac0250a2e) (w 0x10200ac0150042 0x42d1848101d2 0x101407b82e30592 0x860758480803f)) (q (w 0x15fa011c3d70055 0xac012c0010786 0xde000859e8067 0xe631483710645) (w 0x14ea01fc0010a7d 0x2c0f440418146 0x7bc29680128087 0x48426c816d0086)))))) (q (q (q (w 0x11e00581ed0086 0x1e2027c35f0029 0xbcc054405584ea 0xe1f4800280af) (w 0x5202ec19f0029 0x2c400a405180a2 0x186096812a802b 0x472037c12d0251)) (q (w 0x4b408c4073825a 0x1d61898317029e 0x154a03cc06700ba 0x13c112407f8002) (w 0x4c00581eb00a2 0xf04023404f8086 0x19c03a816c80a3 0x1442bb81ef0086))) (w 0xd4c0824043809e 0x15dc02380130086 0x92c2a7401380a2 0x10e0a5819d0aba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,229),(1,5132046386948660105942762339450932),(2,2040039),(3,119860593524869),(4,4169387534761150717984),(5,163),(6,119860593524871),(7,128452980529036716476596272),(8,119860593524883),(9,9798992004),(10,426024),(11,1843415),(13,103365100068916),(14,139104395993298),(15,16980385985),(16,139104395993247),(17,16711860310),(18,14362288214),(19,139104932995229),(20,1445703313504264223),(21,14362280022),(22,77380587588826834210095253),(23,4058752127206357917737),(24,16912449588),(25,1753174),(26,138555175993397),(27,16643981412),(28,279807698175922034204456968233),(29,7932847631706153353351),(31,12214632502),(32,1139528365683712054),(33,1121464484453072960),(36,7932996257091933094033),(37,1117018058625130583),(41,11806353092075787198481),(42,15101280465),(43,118211392823431),(44,3837386676580274069545),(45,4422080338314117699579800034803847),(46,2039848),(47,138555177050236),(48,1035927981531652137),(49,127008023134343),(50,4169428086949677555753),(51,2039860),(52,4169432591648816554022),(53,14094540948),(54,118207835955252),(55,819750800901324841),(56,118208238616711),(57,1026915284114505769),(59,125357210992693),(60,9187523509730156249220),(61,9445872513900076564690),(63,12885721152),(64,1220660),(65,4169428053962516627464),(66,1139542662422175796),(69,118211393142943),(70,1860034479222349855),(72,990880989202079892),(75,139099093852317),(80,14765670452),(81,16979533911),(82,999917328065093779),(85,1581108),(87,1139537163924217958),(94,1139536064412590180),(96,995397782834741403),(100,1121520016971980998),(102,846774597487591476),(108,11806208975237504294929),(110,138555176222816),(115,1153054010859290769),(118,14765711412),(119,1720453),(121,125356540403766),(122,12684795956),(125,1499188),(128,4169428084750654242847),(129,170981642264670),(134,14430101663),(147,140754200436947),(155,140754468184116),(157,1783483730447679532),(161,1135025313731870844),(165,16107044928),(166,1761413),(175,138550679355445),(178,1441187618040913952),(205,8053588008),(210,126459138850869),(219,3579060199205053530143),(223,125359358943328),(225,118208171507857),(229,1139547611030364308),(236,4169428083100715655199),(265,122060220784775),(270,1080969473349263401),(293,139104932995287),(300,609134207402548785087855706262),(323,135254360244371),(331,4169428086951154032695),(334,136903896260767),(404,981902929958592674),(416,1117018059497611305),(454,436884902009634847),(523,3547433),(525,1396172513494884393),(527,227053312335910),(528,127557309087889),(530,3252569),(546,3547457),(548,14765711508),(556,1044949475913769093),(567,139103322128532),(599,132506654990502),(607,11806353092075787296797),(624,140754200477925),(634,1108018014988288207),(667,127557309087879),(698,140754200477937),(734,170428664832038),(735,3383607),(747,423374103261970464),(749,15369691284),(752,1108009217821393055),(755,210013029670967),(757,463922443028193321),(766,34156213174255431560249392),(767,136349442048052),(779,1860047126223708230),(781,51681207705638),(793,16913301625),(812,9150589481488032718968),(813,614092616356500735821922615416),(829,127008492937366),(834,127557309087877),(851,16980304077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2693902,get4 s2693902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2693902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x11e002819d0aa9 0x162a027c001037d 0x165403380010796 0x494034404f809e) (w 0x4a034c33d00a3 0x1e0038011001a 0x1a006c0ab0aa5 0x20403540118586)) (q (w 0xf2c2ce406b84fe 0x21e0aa806080eb 0x17f2044c0010b41 0x80c00c831b06da) (w 0x660fc86850452 0x32423282030c2d 0x6413180550736 0xb840ec401986ae))) (q (q (w 0xde1e5803680ab 0x25a047c00b0651 0x2c04840938016 0x12600580488123) (w 0x4ea001c00b0005 0xf1c2cf400b884a 0x26600b853c812f 0x6410e827708b1)) (q (w 0x661ab833d03f2 0x4c411482710439 0x118c0418417007a 0xdec18d831f020e) (w 0xf60f98389067a 0x642f083bb00f1 0x1c0f9803d081a 0x74c25c810d053a)))) (q (q (q (w 0xd5c29a8125005e 0xcf41e7818f09c2 0x11c0a5819d0712 0x660ce805d00ee) (w 0xbe17080db0011 0x152201ec0050349 0x63c03480f30d4e 0xf4086829d000e)) (q (w 0x12da03bc01900ba 0x5a403b818f0202 0x6402e803d00d2 0xf4034809880ef) (w 0x403b805d0032 0x1d401b818f006e 0xf2402140198002 0x50a01ec295072a))) (q (q (w 0x1084114804903f2 0x1234256804d04f2 0xf2c02984bf0b42 0x4942de85bf087e) (w 0x92c00283c90b4e 0x57c02e803d06ba 0xd201ec24b031e 0xdc00c803d0496)) (q (w 0xd60e485d68033 0x7e2da801f0ab5 0x1ea015c0190055 0xf61ee83ad0762) (w 0xdc00280010349 0x61414d80388087 0x49419e83890206 0xb74021805d0073))))) (q (q (q (q (w 0xfa024c02b006e 0xd2024c0490796 0x1240a58545035e 0x14d201ac02b05ba) (w 0xb740cd8039033a 0xd407080470296 0xda015c0370056 0x126a015c02b031e)) (q (w 0x4252819d052e 0x1425380190942 0x63c24c4035806e 0xac2548037006a) (w 0xd5c016402b809e 0xffc16481cb007a 0xdc17e80dd005b 0xda015c3c90056))) (q (q (w 0x67401b403580ba 0x12e402a85348073 0x15542ae8093031e 0xdc00280390aa2) (w 0xe60a5819b0056 0x63c26281b70a81 0x5a401b80050126 0xaa01ec02b009e)) (q (w 0x63c25b40478126 0x5a40348101008e 0xe401a803d009e 0x6600c80370046) (w 0x6600c83cb0111 0x6600c800100e9 0x6402f807d0395 0x661e4802b006e)))) (q (q (q (w 0x15d2011c18f007d 0xae000858b080e 0xdc0ce83cb00fd 0x22401384a48073) (w 0x10fc1e584bf0002 0xdc021841b0b7e 0x6401c81c9006a 0x9c1e58022804f)) (q (w 0x72011c3c9006e 0x13c20380dd024e 0xf2401b80190046 0x7605785a68033) (w 0x62011c0410a91 0xb4c0084019878a 0x742ed85988023 0x15c0528012803b))) (q (q (w 0x440fb808f05e6 0x9fc224828f0586 0x426140278d4e 0xd4170861a806b) (w 0x49402c82030116 0x20401f801d0392 0x6401880ed0022 0x8441438012803b)) (q (w 0x19a01ac3d300c6 0x6405540378032 0xf600c80fa8073 0x28201fc01901e9) (w 0x642ff40418032 0x11e00c806c8087 0x4da024c01901d9 0x64042404d8032)))))) (q (q (q (q (q (w 0x15e00c808080ab 0x6a018c0190061 0x64001401b8032 0x5600c80148007) (w 0x3202cc0190199 0x64035400d8032 0x17e092841e8033 0x782031c0dd0b69)) (q (w 0x16a033c1c701ae 0x3e40308087027a 0xee03880450076 0x4fc0d180730035) (w 0x402480470182 0x84c130803a8037 0x99c00d8013013e 0x6e00c8057029a))) (q (q (w 0xf042d5800b055d 0x6ac23d844502ca 0xb841c683f90366 0x130a005c0db039a) (w 0x2e0058001078e 0xee2a983c30ab5 0x2e00580458002 0x5416b80478062)) (q (w 0x53401a405b8092 0xb0c00a827f0036 0x16c02380490022 0xf0c2d8401b802a) (w 0x6e000801b0b3a 0xca003c4f5000d 0x18ca00dc04f0036 0x15c01340358002)))) (q (q (q (w 0x70c2454027806a 0x169402f843f00a6 0x26c32c80150cf6 0x151c0e480570032) (w 0x401d8033004e 0x6e01e804f0036 0x27c04a814d0025 0x2c1e1801c8027)) (q (w 0x19ea005c0010682 0x12413f83d304b2 0x4c00d80150016 0x26c32d400b804e) (w 0x16941e9802f098e 0x9fc00c801500ca 0x2c000859f0a8e 0x942c3400b8036))) (q (q (w 0xf4022804f0016 0x12a005c0370072 0xb742f540138002 0x16409e80728033) (w 0xe29b800300de 0x44257820704ce 0xec41d9828d01de 0x7c4003401b8002)) (q (w 0x10414983bb0502 0xef43428002800f 0x12bc10384f504ce 0x400d80070022) (w 0x16c400c85a5069e 0x5fc00580a30086 0x1e01e85468007 0xc4051855b0006))))) (q (q (q (q (w 0x1572001c00b002a 0x25a008c55b0146 0xc000800b055a 0x8c2a34003806e) (w 0xe01c80028033 0x13425580e10011 0x4401880150146 0xe54207800b05ba)) (q (w 0x2f42d040118006 0x6200dc0010b3e 0x2c14a8011007a 0x1e15680068023) (w 0x2423b82ff001d 0xab42ad85e702d2 0x4c000834105ba 0xc00a80110016))) (q (q (w 0xe401b800b000e 0x15fc00b8003809e 0xfc23740078002 0xac1d683b107de) (w 0x1c14a801b0592 0xc17e85a10806 0x1e1e080010b3a 0x400380370b3d)) (q (w 0xca004c3c3000f 0xc2005c003002e 0x151a007c00b0146 0xf40e680d90052) (w 0x8407384c70916 0x156c00184030592 0xf1c01840118072 0x1c00580150022)))) (q (q (q (w 0x16c2003c0370012 0x1e01b80070012 0x15c048400980a2 0x1662008c0eb0592) (w 0x26000853f0012 0x22007c3c1001d 0x142cc8007067a 0x16000800f0b3e)) (q (w 0x4007805d0b3d 0x10fc0334005800a 0x4425584c7011a 0x2c1ca854700aa) (w 0x540b48003001e 0x18a004c001000e 0x3c17e8009078e 0x1601b8003000a))) (w 0xbf4031802d003d 0x3c00383950006 0xf1c0064003800a 0xf40008003000a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h76 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u106 Z1758 106),Z3303,(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 (R u76 Z501 76) 106),(R u121 (R u106 Z2096 106) 121),Z3900,(R u106 (R u76 Z501 76) 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2459 u64 64),Z4017,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2802,Z4126,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u100 Z1865 100) u108 108),Z3351,(R u65 Z69 65)⟩,⟨(R u76 Z548 76),(R Z2217 u108 108),Z3951,(R u76 Z548 76)⟩,⟨Z941,(R (R Z2618 u49 49) u59 59),Z4037,Z941⟩,⟨(R u92 Z1442 92),Z2893,Z4146,(R u92 Z1442 92)⟩⟩,⟨⟨(R u76 Z172 76),(R u101 Z1934 101),Z3616,(R u76 Z172 76)⟩,⟨(R Z668 u69 69),Z2358,Z3972,(R Z668 u69 69)⟩,⟨(R u85 Z1064 85),Z2660,Z4058,(R u85 Z1064 85)⟩,⟨Z1545,(R u58 (R u57 Z2947 57) 58),Z1545,Z1545⟩⟩,⟨⟨Z404,(R u101 Z1999 101),Z3789,Z404⟩,⟨Z793,(R u63 Z2392 63),Z3997,Z793⟩,⟨Z1180,(R u100 Z2693 100),Z4084,Z1180⟩,⟨(R (R Z1631 u28 28) u64 64),(R u121 Z3138 121),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1798 100),Z3309,(R u65 Z25 65)⟩,⟨Z512,(R u106 Z2161 106),Z3914,Z512⟩,⟨Z894,(R Z2486 u108 108),Z4021,Z894⟩,⟨Z1393,(R u63 Z2811 63),Z4131,Z1393⟩⟩,⟨⟨(R u65 Z115 65),(R (R u100 Z1870 100) u108 108),Z3510,(R u65 Z115 65)⟩,⟨Z556,(R Z2221 u108 108),Z3957,Z556⟩,⟨Z983,Z2641,Z4043,Z983⟩,⟨Z1501,Z2908,Z4155,Z1501⟩⟩,⟨⟨(R u100 Z180 100),(R u101 Z1939 101),Z3668,(R u100 Z180 100)⟩,⟨Z719,(R u106 Z2367 106),Z3979,Z719⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2675,Z4063,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u63 Z1560 63),(R u58 (R u57 Z2953 57) 58),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z2044 100),Z3830,(R u65 Z443 65)⟩,⟨(R u76 Z808 76),Z2412,Z4001,(R u76 Z808 76)⟩,⟨Z1200,(R u101 (R u85 Z2745 85) 101),Z4088,Z1200⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3204,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1808,Z3317,(R u65 Z32 65)⟩,⟨(R u76 Z539 76),(R (R u106 Z2168 106) u122 122),Z3941,(R u76 Z539 76)⟩,⟨Z925,Z2586,Z4027,Z925⟩,⟨(R u92 (R u76 Z1432 76) 92),Z2851,Z4136,(R u92 (R u76 Z1432 76) 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u101 Z1891 101),Z3524,(R u65 Z125 65)⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 Z2304 101),Z3962,(R u92 (R u76 Z599 76) 92)⟩,⟨(R Z1011 u28 28),Z2645,Z4047,(R Z1011 u28 28)⟩,⟨Z1513,(R u121 Z2937 121),Z4162,Z1513⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u37 Z1960 37),Z3727,(R u100 (R u76 Z187 76) 100)⟩,⟨Z772,Z2371,Z3984,Z772⟩,⟨(R u85 Z1111 85),(R u100 Z2681 100),Z4070,(R u85 Z1111 85)⟩,⟨(R u63 Z1571 63),(R u121 Z3029 121),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u76 Z486 76),(R u100 Z2050 100),Z3880,(R u76 Z486 76)⟩,⟨(R u76 Z816 76),Z2421,Z4006,(R u76 Z816 76)⟩,⟨(R u121 Z1271 121),Z2768,Z4095,(R u121 Z1271 121)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z3209 u122 122),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1817,Z3325,(R u65 Z64 65)⟩,⟨(R u76 Z544 76),(R u44 Z2177 44),Z3945,(R u76 Z544 76)⟩,⟨Z930,(R Z2592 u122 122),Z4032,Z930⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z2883 u64 64),Z4141,(R u92 (R u76 Z1436 76) 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R Z1904 u69 69) 101),Z3575,(R u65 Z130 65)⟩,⟨Z618,(R u101 Z2322 101),Z3966,Z618⟩,⟨(R u92 Z1029 92),Z2651,Z4052,(R u92 Z1029 92)⟩,⟨Z1533,(R u121 Z2941 121),Z1533,Z1533⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1995 101),Z3763,(R Z298 u69 69)⟩,⟨Z785,Z2379,Z3988,Z785⟩,⟨(R u85 Z1167 85),Z2688,Z4075,(R u85 Z1167 85)⟩,⟨(R Z1604 u127 127),(R u92 Z3085 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩⟩,⟨⟨(R u106 Z495 106),(R u100 Z2056 100),Z3885,(R u106 Z495 106)⟩,⟨Z827,(R Z2433 u127 127),Z4011,Z827⟩,⟨(R u92 Z1326 92),Z2794,Z4099,(R u92 Z1326 92)⟩,⟨(R u100 Z1754 100),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1765,Z3304,(R u65 Z19 65)⟩,⟨(R u106 Z503 106),(R u121 (R u106 Z2100 106) 121),Z3901,(R u106 Z503 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2482 u108 108),Z4018,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2803,Z4128,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u100 Z1866 100) u108 108),Z3467,(R u65 Z70 65)⟩,⟨Z550,(R Z2218 u108 108),Z3952,Z550⟩,⟨Z944,(R Z2619 u59 59),Z4040,Z944⟩,⟨(R u85 Z1481 85),Z2898,Z4149,(R u85 Z1481 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u101 Z1936 101),Z3617,(R u100 Z174 100)⟩,⟨(R Z669 u69 69),(R u106 Z2361 106),Z3973,(R Z669 u69 69)⟩,⟨(R u85 Z1065 85),Z2662,Z4060,(R u85 Z1065 85)⟩,⟨Z1548,(R u58 (R u57 Z2948 57) 58),Z1548,Z1548⟩⟩,⟨⟨Z405,Z2011,Z3792,Z405⟩,⟨Z797,(R u63 Z2394 63),Z3998,Z797⟩,⟨Z1182,Z2695,Z4085,Z1182⟩,⟨(R (R Z1632 u28 28) u64 64),Z3158,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u100 Z1799 100),Z3310,(R u65 Z26 65)⟩,⟨Z528,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3915,Z528⟩,⟨Z898,(R Z2487 u108 108),Z4024,Z898⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2838,Z4133,(R u92 (R u76 Z1423 76) 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R Z1888 u5 5) 37),Z3512,(R u65 Z116 65)⟩,⟨Z564,Z2222,Z3958,Z564⟩,⟨Z984,Z2642,Z4044,Z984⟩,⟨Z1504,Z2910,Z4156,Z1504⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u101 Z1940 101),Z3719,(R u100 (R u76 Z182 76) 100)⟩,⟨Z720,(R u106 Z2368 106),Z3981,Z720⟩,⟨(R u85 Z1107 85),(R u100 Z2676 100),Z4065,(R u85 Z1107 85)⟩,⟨(R u63 Z1562 63),(R u58 (R u57 Z2955 57) 58),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z450 65),Z2045,Z3832,(R u65 Z450 65)⟩,⟨(R u76 Z810 76),Z2413,Z4002,(R u76 Z810 76)⟩,⟨Z1201,(R u101 (R u85 Z2746 85) 101),Z4089,Z1201⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z3205 u122 122),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1809,Z3318,(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z541 76),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3942,(R u76 Z541 76)⟩,⟨Z927,(R Z2588 u122 122),Z4029,Z927⟩,⟨(R u92 Z1433 92),(R Z2856 u127 127),Z4137,(R u92 Z1433 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1894 101),Z3563,(R u65 Z127 65)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 Z2311 101),Z3963,(R u92 (R u76 Z603 76) 92)⟩,⟨(R Z1013 u28 28),Z2646,Z4048,(R Z1013 u28 28)⟩,⟨Z1515,(R u121 Z2938 121),Z4163,Z1515⟩⟩,⟨⟨Z291,(R u101 Z1985 101),Z3756,Z291⟩,⟨Z775,(R u106 Z2372 106),Z3985,Z775⟩,⟨(R u85 Z1112 85),Z2684,Z4071,(R u85 Z1112 85)⟩,⟨(R u63 Z1572 63),(R u121 Z3039 121),(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R u76 Z488 76),Z2051,Z3881,(R u76 Z488 76)⟩,⟨(R u76 Z820 76),Z2426,Z4008,(R u76 Z820 76)⟩,⟨Z1288,Z2790,Z4096,Z1288⟩,⟨(R u100 Z1750 100),(R Z3210 u122 122),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z1845 100),Z3333,(R u65 Z65 65)⟩,⟨(R u76 Z545 76),(R u44 Z2179 44),Z3946,(R u76 Z545 76)⟩,⟨Z931,(R Z2593 u122 122),Z4034,Z931⟩,⟨(R u92 (R u76 Z1437 76) 92),(R Z2884 u64 64),Z4143,(R u92 (R u76 Z1437 76) 92)⟩⟩,⟨⟨Z139,(R u37 Z1908 37),Z3577,Z139⟩,⟨Z645,Z2325,Z3967,Z645⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2652,Z4055,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1537,(R u121 Z2942 121),Z1537,Z1537⟩⟩,⟨⟨Z333,(R u101 Z1996 101),Z3764,Z333⟩,⟨Z787,Z2382,Z3990,Z787⟩,⟨(R u85 Z1168 85),(R u100 Z2689 100),Z4076,(R u85 Z1168 85)⟩,⟨Z1606,(R u92 Z3096 92),Z1606,Z1606⟩⟩,⟨⟨(R u76 Z496 76),Z2057,Z3886,(R u76 Z496 76)⟩,⟨Z830,(R Z2434 u127 127),Z4012,Z830⟩,⟨(R u92 Z1328 92),Z2796,Z4100,(R u92 Z1328 92)⟩,⟨(R u106 Z1755 106),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z1796 100),Z3306,(R u65 Z22 65)⟩,⟨(R u106 Z504 106),(R u121 Z2102 121),Z3903,(R u106 Z504 106)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2483 u108 108),Z4019,(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2804,Z4129,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u100 Z1868 100) u108 108),Z3491,(R u65 Z71 65)⟩,⟨Z551,(R Z2219 u108 108),Z3953,Z551⟩,⟨Z945,Z2630,Z4041,Z945⟩,⟨(R u85 Z1487 85),Z2903,Z4151,(R u85 Z1487 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u101 Z1937 101),Z3619,(R u100 (R u76 Z176 76) 100)⟩,⟨Z671,(R u106 Z2362 106),Z3974,Z671⟩,⟨(R u85 Z1066 85),Z2665,Z4061,(R u85 Z1066 85)⟩,⟨Z1553,(R u58 (R u57 Z2950 57) 58),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z2042 100),Z3826,(R u65 Z434 65)⟩,⟨(R u76 Z804 76),(R u63 Z2401 63),Z3999,(R u76 Z804 76)⟩,⟨Z1187,(R u101 (R u85 Z2736 85) 101),Z4086,Z1187⟩,⟨Z1659,Z3198,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z1800 100),(R Z3314 u127 127),(R u65 Z27 65)⟩,⟨Z531,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3916,Z531⟩,⟨Z906,(R u121 Z2516 121),Z4025,Z906⟩,⟨(R u92 (R u76 Z1426 76) 92),Z2839,Z4134,(R u92 (R u76 Z1426 76) 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1889 101),Z3515,(R u65 Z117 65)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u44 Z2229 44),Z3959,(R u92 (R u76 Z594 76) 92)⟩,⟨Z989,Z2643,Z4045,Z989⟩,⟨Z1511,(R u121 Z2935 121),Z4157,Z1511⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u101 Z1941 101),Z3722,(R u100 (R u76 Z185 76) 100)⟩,⟨Z723,Z2369,Z3982,Z723⟩,⟨(R u85 Z1108 85),Z2678,Z4066,(R u85 Z1108 85)⟩,⟨(R u63 Z1563 63),(R u121 Z3027 121),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z455,(R u100 Z2048 100),Z3854,Z455⟩,⟨Z813,Z2415,Z4003,Z813⟩,⟨Z1202,Z2753,Z4090,Z1202⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z3206 u122 122),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨Z35,Z1810,Z3321,Z35⟩,⟨(R u76 Z542 76),Z2170,Z3943,(R u76 Z542 76)⟩,⟨Z928,(R Z2589 u122 122),Z4030,Z928⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2859,Z4138,(R u92 (R u76 Z1434 76) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1895 101),Z3568,(R u65 Z128 65)⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z2317 101),Z3964,(R u92 (R u76 Z605 76) 92)⟩,⟨(R Z1014 u28 28),Z2647,Z4050,(R Z1014 u28 28)⟩,⟨Z1516,(R u121 Z2939 121),Z4165,Z1516⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1986 101),Z3758,(R Z296 u69 69)⟩,⟨Z777,(R u106 Z2373 106),Z3986,Z777⟩,⟨(R u85 Z1156 85),(R u100 Z2685 100),Z4072,(R u85 Z1156 85)⟩,⟨(R Z1601 u127 127),(R u121 Z3041 121),(R Z1601 u127 127),(R Z1601 u127 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R u100 Z2054 100),Z3883,(R u106 (R u76 Z489 76) 106)⟩,⟨(R u76 Z821 76),(R Z2431 u127 127),Z4009,(R u76 Z821 76)⟩,⟨(R (R Z1309 u25 25) u28 28),Z2791,Z4097,(R (R Z1309 u25 25) u28 28)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u100 Z1848 100),Z3339,(R u65 Z67 65)⟩,⟨(R u76 Z546 76),Z2188,Z3947,(R u76 Z546 76)⟩,⟨Z932,(R (R Z2615 u49 49) u59 59),Z4035,Z932⟩,⟨(R u92 (R u76 Z1439 76) 92),(R Z2885 u64 64),Z4144,(R u92 (R u76 Z1439 76) 92)⟩⟩,⟨⟨Z141,(R u101 Z1932 101),Z3579,Z141⟩,⟨(R Z665 u69 69),Z2329,Z3968,(R Z665 u69 69)⟩,⟨(R u85 Z1060 85),Z2654,Z4056,(R u85 Z1060 85)⟩,⟨Z1539,(R u121 Z2943 121),Z1539,Z1539⟩⟩,⟨⟨Z401,(R u101 Z1997 101),Z3784,Z401⟩,⟨Z791,(R u63 Z2388 63),Z3991,Z791⟩,⟨(R u85 Z1170 85),(R u100 Z2690 100),Z4077,(R u85 Z1170 85)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z3099 u108 108) u122 122),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z2061,Z3898,(R u106 (R u76 Z498 76) 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2435,Z4013,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1339 u122 122),Z2797,Z4124,(R Z1339 u122 122)⟩,⟨(R u106 Z1756 106),Z3301,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u100 Z1797 100),Z3307,(R u65 Z23 65)⟩,⟨(R u106 Z505 106),(R u121 Z2106 121),Z3905,(R u106 Z505 106)⟩,⟨Z883,(R Z2484 u108 108),Z4020,Z883⟩,⟨(R (R Z1366 u28 28) u59 59),Z2806,Z4130,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z87,(R (R u100 Z1869 100) u108 108),Z3508,Z87⟩,⟨Z555,(R Z2220 u108 108),Z3954,Z555⟩,⟨Z981,Z2639,Z4042,Z981⟩,⟨Z1500,Z2906,Z4152,Z1500⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1938 101),Z3620,(R u76 Z178 76)⟩,⟨Z718,(R u106 Z2366 106),Z3978,Z718⟩,⟨(R u85 Z1068 85),Z2674,Z4062,(R u85 Z1068 85)⟩,⟨Z1559,(R u58 (R u57 Z2951 57) 58),Z1559,Z1559⟩⟩,⟨⟨(R u65 Z437 65),(R u100 Z2043 100),Z3829,(R u65 Z437 65)⟩,⟨Z807,Z2409,Z4000,Z807⟩,⟨Z1199,(R u101 (R u85 Z2742 85) 101),Z4087,Z1199⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3200,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1801 100),(R Z3315 u127 127),(R u65 Z31 65)⟩,⟨Z532,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3940,Z532⟩,⟨Z922,Z2579,Z4026,Z922⟩,⟨(R u92 (R u76 Z1430 76) 92),Z2842,Z4135,(R u92 (R u76 Z1430 76) 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1890 101),Z3521,(R u65 Z118 65)⟩,⟨(R u92 (R u76 Z597 76) 92),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3961,(R u92 (R u76 Z597 76) 92)⟩,⟨(R Z1010 u28 28),Z2644,Z4046,(R Z1010 u28 28)⟩,⟨Z1512,(R u121 Z2936 121),Z4159,Z1512⟩⟩,⟨⟨(R u100 Z186 100),Z1957,Z3724,(R u100 Z186 100)⟩,⟨Z747,Z2370,Z3983,Z747⟩,⟨(R u85 Z1109 85),(R u100 Z2679 100),Z4069,(R u85 Z1109 85)⟩,⟨(R u63 Z1566 63),(R u121 Z3028 121),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z459,(R u100 Z2049 100),Z3861,Z459⟩,⟨(R u76 Z814 76),Z2417,Z4004,(R u76 Z814 76)⟩,⟨(R u121 Z1265 121),Z2764,Z4092,(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z3207 u122 122),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1811,Z3322,(R u65 Z63 65)⟩,⟨(R u76 Z543 76),(R u44 Z2175 44),Z3944,(R u76 Z543 76)⟩,⟨Z929,(R Z2591 u122 122),Z4031,Z929⟩,⟨(R u92 Z1435 92),(R Z2881 u64 64),Z4139,(R u92 Z1435 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1898 101),Z3572,(R u65 Z129 65)⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 Z2320 101),Z3965,(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1015 u28 28),Z2648,Z4051,(R Z1015 u28 28)⟩,⟨Z1527,(R u121 Z2940 121),Z1527,Z1527⟩⟩,⟨⟨(R Z297 u69 69),(R u101 Z1987 101),Z3761,(R Z297 u69 69)⟩,⟨Z780,(R u106 Z2374 106),Z3987,Z780⟩,⟨(R u85 Z1166 85),(R u100 Z2687 100),Z4074,(R u85 Z1166 85)⟩,⟨(R Z1602 u127 127),Z3052,(R Z1602 u127 127),(R Z1602 u127 127)⟩⟩,⟨⟨(R u106 Z492 106),(R u100 Z2055 100),Z3884,(R u106 Z492 106)⟩,⟨(R u76 Z822 76),(R Z2432 u127 127),Z4010,(R u76 Z822 76)⟩,⟨(R u92 Z1325 92),Z2793,Z4098,(R u92 Z1325 92)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z1850 100),Z3341,(R u65 Z68 65)⟩,⟨(R u76 Z547 76),(R (R Z2196 u41 41) u59 59),Z3948,(R u76 Z547 76)⟩,⟨Z936,(R (R Z2616 u49 49) u59 59),Z4036,Z936⟩,⟨(R u92 (R u76 Z1440 76) 92),Z2886,Z4145,(R u92 (R u76 Z1440 76) 92)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u101 Z1933 101),Z3614,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z666 u69 69),(R u106 Z2356 106),Z3971,(R Z666 u69 69)⟩,⟨(R u85 Z1062 85),Z2656,Z4057,(R u85 Z1062 85)⟩,⟨Z1544,(R u121 Z2944 121),Z1544,Z1544⟩⟩,⟨⟨Z402,(R u101 Z1998 101),Z3787,Z402⟩,⟨Z792,Z2389,Z3992,Z792⟩,⟨(R u85 Z1171 85),(R u100 Z2692 100),Z4083,(R u85 Z1171 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u121 Z3137 121),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R u121 (R u106 Z2093 106) 121),Z3899,(R u106 (R u76 Z500 76) 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u44 Z2453 44),Z4014,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1341,Z2798,Z4125,Z1341⟩,⟨Z1757,Z3302,Z1757,Z1757⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
